#!/usr/bin/env python3
"""Portable bounded-RAM Lean 4 topological verifier for `kepler-conjecture-lean4`.

Replaces raw `lake build` (which spawns unrestricted parallel processes and can
OOM 16-36 GB machines) with a cross-platform (macOS + Linux) topological DAG
scheduler enforcing explicit `--max-jobs` and `--max-ram-gb` budgets.

Features:
  - Pure static import-graph traversal from `--root` (default: `Kepler.Final`).
  - Optional pre-build materialization (`--materialize`) via `scripts/materialize_certs.py`.
  - Bounded-RAM scheduler using single-threaded `lean --threads=1` with live RSS
    and OS memory-pressure monitoring (macOS `sysctl`/`ps`, Linux `/proc`).
  - Incremental mtime-aware rebuilds (skips up-to-date `.olean` files; atomic
    `.olean` writes).
  - Final `#print axioms` audit (`--check-axioms`) asserting exact Standard Three
    `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `native_decide`).
  - `--dry-run` mode prints the exact DAG plan without invoking `lean`.

Usage:
  python3 scripts/verify.py --dry-run
  python3 scripts/verify.py --materialize --max-jobs 4 --max-ram-gb 24 --check-axioms
  python3 scripts/verify.py --root Kepler.Text.Capstone --max-jobs 4 --max-ram-gb 16
"""
from __future__ import annotations

import argparse
import os
import platform
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from collections import deque
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
STD3_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

IMPORT_RE = re.compile(
    r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)"
)
LAKE_PKGS = (
    "mathlib",
    "batteries",
    "Qq",
    "aesop",
    "proofwidgets",
    "importGraph",
    "LeanSearchClient",
    "plausible",
    "Cli",
)


def parse_imports(lean_file: Path) -> list[str]:
    """Fast Lean 4 header parser: reads only the leading import section (handles nested `/- ... -/` and `--`)."""
    imports: list[str] = []
    block_depth = 0
    with lean_file.open("r", encoding="utf-8", errors="replace") as f:
        for line in f:
            s = line.strip()
            # Track nested block comments in the header (before/between imports)
            if block_depth > 0 or "/-" in s:
                i = 0
                n = len(line)
                clean: list[str] = []
                while i < n:
                    ch = line[i]
                    nxt = line[i + 1] if i + 1 < n else ""
                    if block_depth > 0:
                        if ch == "/" and nxt == "-":
                            block_depth += 1
                            i += 2
                        elif ch == "-" and nxt == "/":
                            block_depth -= 1
                            i += 2
                        else:
                            i += 1
                    else:
                        if ch == "/" and nxt == "-":
                            block_depth = 1
                            i += 2
                        elif ch == "-" and nxt == "-":
                            break
                        else:
                            clean.append(ch)
                            i += 1
                s = "".join(clean).strip()
            elif s.startswith("--"):
                continue
            elif "--" in s:
                s = s.split("--", 1)[0].strip()

            if not s:
                continue
            if s == "prelude" or s == "module":
                continue
            m = IMPORT_RE.match(s)
            if m:
                imports.append(m.group(1))
                continue
            # First non-comment, non-import token ends the Lean 4 import header!
            break
    return imports


def mod_to_src(lean_dir: Path, mod: str) -> Path:
    return lean_dir / (mod.replace(".", "/") + ".lean")


def mod_to_olean(olean_root: Path, mod: str) -> Path:
    return olean_root / (mod.replace(".", "/") + ".olean")


def discover_local_modules(lean_dir: Path) -> set[str]:
    mods: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(lean_dir):
        dirnames[:] = [
            d for d in dirnames
            if not d.startswith(".lake") and d not in (".git", "_distfiles", "legacy")
        ]
        for fn in filenames:
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dirpath, fn), lean_dir)
                mods.add(rel[:-5].replace(os.sep, "."))
    return mods


def build_import_dag(lean_dir: Path, roots: list[str]) -> tuple[dict[str, list[str]], list[str], list[str]]:
    """Walk ALL local imports (`Kepler.*` and top-level `lean/*.lean`) reachable from `roots`.

    Returns `(deps_map, topo_order, missing_local_modules)`.
    """
    all_local = discover_local_modules(lean_dir)
    deps: dict[str, list[str]] = {}
    missing: list[str] = []
    seen: set[str] = set()
    q: deque[str] = deque(roots)

    while q:
        mod = q.popleft()
        if mod in seen:
            continue
        seen.add(mod)
        src = mod_to_src(lean_dir, mod)
        if not src.is_file():
            missing.append(mod)
            deps[mod] = []
            continue
        local_deps: list[str] = []
        for imp in parse_imports(src):
            if imp in all_local or imp == "Kepler" or imp.startswith("Kepler."):
                local_deps.append(imp)
                if imp not in seen:
                    q.append(imp)
        deps[mod] = sorted(set(local_deps))

    # Kahn's topological sort
    indeg: dict[str, int] = {m: 0 for m in deps}
    rev: dict[str, list[str]] = {m: [] for m in deps}
    for m, ds in deps.items():
        for d in ds:
            if d in deps:
                indeg[m] += 1
                rev[d].append(m)

    ready = deque(sorted(m for m, deg in indeg.items() if deg == 0))
    order: list[str] = []
    while ready:
        u = ready.popleft()
        order.append(u)
        for v in sorted(rev[u]):
            indeg[v] -= 1
            if indeg[v] == 0:
                ready.append(v)

    if len(order) != len(deps):
        cyc = sorted(m for m, deg in indeg.items() if deg > 0)
        raise RuntimeError(f"Import cycle detected among {len(cyc)} modules: {cyc[:10]}")

    return deps, order, sorted(set(missing))


def compute_dag_depth(deps: dict[str, list[str]], order: list[str]) -> int:
    depth: dict[str, int] = {}
    for m in order:
        ds = deps.get(m, [])
        depth[m] = 1 + max((depth.get(d, 0) for d in ds), default=0)
    return max(depth.values(), default=0)


def resolve_lean_bin(repo_root: Path, explicit: str | None) -> str:
    if explicit:
        return explicit
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin:
        return env_bin
    tc_path = repo_root / "lean" / "lean-toolchain"
    if tc_path.is_file():
        tc = tc_path.read_text(encoding="utf-8").strip()
        # e.g. leanprover/lean4:v4.36.0 -> leanprover--lean4---v4.36.0
        elan_dir_name = tc.replace("/", "--").replace(":", "---")
        cand = Path.home() / ".elan" / "toolchains" / elan_dir_name / "bin" / "lean"
        if cand.is_file():
            return str(cand)
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError(
        "Could not locate `lean` binary. Install elan (https://github.com/leanprover/elan) "
        "or pass --lean-bin /path/to/lean."
    )


def build_lean_path(repo_root: Path, olean_root: Path) -> str:
    lean_dir = repo_root / "lean"
    entries = [str(olean_root)]
    pkg_base = lean_dir / ".lake" / "packages"
    for pkg in LAKE_PKGS:
        p = pkg_base / pkg / ".lake" / "build" / "lib" / "lean"
        if p.is_dir():
            entries.append(str(p))
    # Also include any additional lake packages discovered dynamically
    if pkg_base.is_dir():
        for d in sorted(pkg_base.iterdir()):
            p = d / ".lake" / "build" / "lib" / "lean"
            if p.is_dir() and str(p) not in entries:
                entries.append(str(p))
    existing = os.environ.get("LEAN_PATH")
    if existing:
        entries.append(existing)
    return os.pathsep.join(entries)


def system_memory_stats() -> tuple[int, int, float, float | None]:
    """Return `(pressure_level, lean_proc_count, lean_rss_gb, avail_ram_gb_or_None)`."""
    sys_name = platform.system()
    pressure = 0
    avail_gb: float | None = None

    if sys_name == "Darwin":
        try:
            pressure = int(
                subprocess.check_output(
                    ["sysctl", "-n", "kern.memorystatus_vm_pressure_level"],
                    text=True,
                    stderr=subprocess.DEVNULL,
                ).strip()
            )
        except Exception:
            pressure = 0
    elif sys_name == "Linux":
        try:
            for line in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
                if line.startswith("MemAvailable:"):
                    kb = int(line.split()[1])
                    avail_gb = kb / (1024.0 * 1024.0)
                    if avail_gb < 2.0:
                        pressure = 2
                    break
        except Exception:
            pass

    lean_cnt = 0
    lean_rss_kb = 0
    try:
        ps_out = subprocess.check_output(["ps", "-eo", "rss,comm"], text=True, stderr=subprocess.DEVNULL)
        for line in ps_out.splitlines()[1:]:
            parts = line.split(None, 1)
            if len(parts) == 2:
                comm = parts[1].strip()
                if comm == "lean" or comm.endswith("/lean"):
                    lean_cnt += 1
                    lean_rss_kb += int(parts[0])
    except Exception:
        pass

    return pressure, lean_cnt, lean_rss_kb / (1024.0 * 1024.0), avail_gb


def is_up_to_date(
    mod: str,
    lean_dir: Path,
    olean_root: Path,
    deps: dict[str, list[str]],
    mtime_cache: dict[str, float],
) -> bool:
    ol = mod_to_olean(olean_root, mod)
    if not ol.is_file():
        return False
    ol_mt = ol.stat().st_mtime
    src_mt = mod_to_src(lean_dir, mod).stat().st_mtime
    if ol_mt < src_mt:
        return False
    for d in deps.get(mod, []):
        d_mt = mtime_cache.get(d)
        if d_mt is None:
            dol = mod_to_olean(olean_root, d)
            if not dol.is_file():
                return False
            d_mt = dol.stat().st_mtime
            mtime_cache[d] = d_mt
        if ol_mt < d_mt:
            return False
    mtime_cache[mod] = ol_mt
    return True


@dataclass
class RunningJob:
    mod: str
    proc: subprocess.Popen
    tmp_olean: Path
    final_olean: Path
    log_path: Path
    start_ts: float


def run_dag_build(
    repo_root: Path,
    lean_dir: Path,
    olean_root: Path,
    deps: dict[str, list[str]],
    order: list[str],
    *,
    lean_bin: str,
    max_jobs: int,
    max_ram_gb: float,
    ram_headroom_gb: float,
    force: bool,
    log_dir: Path,
    log_tsv: Path | None,
    poll_sec: float,
) -> tuple[int, int, list[str]]:
    """Compile all pending modules in topological order under bounded-RAM guard."""
    env = os.environ.copy()
    env["LEAN_PATH"] = build_lean_path(repo_root, olean_root)

    mtime_cache: dict[str, float] = {}
    need_build: set[str] = set()
    for m in order:
        if (
            force
            or any(d in need_build for d in deps.get(m, []))
            or not is_up_to_date(m, lean_dir, olean_root, deps, mtime_cache)
        ):
            need_build.add(m)

    skipped = len(order) - len(need_build)
    if not need_build:
        print(f"All {len(order)} modules in DAG are already up-to-date.", flush=True)
        return 0, skipped, []

    print(
        f"Building {len(need_build)} pending modules ({skipped} up-to-date) "
        f"with max_jobs={max_jobs}, max_ram_gb={max_ram_gb:.1f} ...",
        flush=True,
    )

    rem_deps: dict[str, int] = {}
    dependents: dict[str, list[str]] = {m: [] for m in need_build}
    for m in need_build:
        cnt = 0
        for d in deps.get(m, []):
            if d in need_build:
                cnt += 1
                dependents[d].append(m)
        rem_deps[m] = cnt

    ready = deque(sorted(m for m, c in rem_deps.items() if c == 0))
    running: dict[str, RunningJob] = {}
    built = 0
    failed: list[str] = []
    stop_requested = False

    def _handle_sig(_signum, _frame):
        nonlocal stop_requested
        stop_requested = True

    old_int = signal.signal(signal.SIGINT, _handle_sig)
    old_term = signal.signal(signal.SIGTERM, _handle_sig)

    tsv_fp = None
    if log_tsv is not None:
        log_tsv.parent.mkdir(parents=True, exist_ok=True)
        tsv_fp = log_tsv.open("w", encoding="utf-8")
        tsv_fp.write("module\trc\twall_s\tolean_bytes\n")

    try:
        while (ready or running) and not stop_requested:
            # Reap finished jobs
            for mod in list(running.keys()):
                job = running[mod]
                rc = job.proc.poll()
                if rc is None:
                    continue
                del running[mod]
                dt = time.monotonic() - job.start_ts
                if rc == 0 and job.tmp_olean.is_file():
                    shutil.move(str(job.tmp_olean), str(job.final_olean))
                    for ext in (".server", ".private"):
                        tmp_sib = Path(str(job.tmp_olean) + ext)
                        fin_sib = Path(str(job.final_olean) + ext)
                        if tmp_sib.is_file():
                            shutil.move(str(tmp_sib), str(fin_sib))
                    sz = job.final_olean.stat().st_size
                    built += 1
                    if tsv_fp:
                        tsv_fp.write(f"{mod}\t0\t{dt:.2f}\t{sz}\n")
                        tsv_fp.flush()
                    if built % 25 == 0 or dt >= 10.0 or built == len(need_build):
                        print(
                            f"  [{built}/{len(need_build)}] OK   {mod} ({dt:.1f}s, {sz/1024:.0f} KB)",
                            flush=True,
                        )
                    for v in dependents[mod]:
                        rem_deps[v] -= 1
                        if rem_deps[v] == 0:
                            ready.append(v)
                else:
                    job.tmp_olean.unlink(missing_ok=True)
                    for ext in (".server", ".private"):
                        Path(str(job.tmp_olean) + ext).unlink(missing_ok=True)
                    failed.append(mod)
                    if tsv_fp:
                        tsv_fp.write(f"{mod}\t{rc}\t{dt:.2f}\t0\n")
                        tsv_fp.flush()
                    print(f"  [FAIL] {mod} (rc={rc}, {dt:.1f}s) -> see {job.log_path}", flush=True)
                    stop_requested = True

            if stop_requested:
                break

            # Launch new jobs within concurrency & RAM limits
            while ready and len(running) < max_jobs:
                pressure, lean_cnt, rss_gb, avail_gb = system_memory_stats()
                allow_launch = False
                if len(running) == 0 and lean_cnt == 0:
                    # Always allow 1 job to make forward progress when idle
                    allow_launch = True
                else:
                    ram_ok = (rss_gb + ram_headroom_gb <= max_ram_gb) and (pressure < 2)
                    if avail_gb is not None and avail_gb < ram_headroom_gb:
                        ram_ok = False
                    allow_launch = ram_ok and (lean_cnt < max_jobs)

                if not allow_launch:
                    break

                mod = ready.popleft()
                src = mod_to_src(lean_dir, mod)
                final_ol = mod_to_olean(olean_root, mod)
                final_ol.parent.mkdir(parents=True, exist_ok=True)
                tmp_ol = final_ol.parent / f".{final_ol.stem}.tmp.{os.getpid()}.olean"
                lpath = log_dir / (mod.replace(".", "_") + ".log")
                lpath.parent.mkdir(parents=True, exist_ok=True)
                lf = lpath.open("wb")
                cmd = [lean_bin, "--threads=1", "-o", str(tmp_ol), str(src)]
                if shutil.which("nice"):
                    cmd = ["nice", "-n", "19"] + cmd
                proc = subprocess.Popen(cmd, cwd=str(lean_dir), env=env, stdout=lf, stderr=subprocess.STDOUT)
                lf.close()
                running[mod] = RunningJob(
                    mod=mod,
                    proc=proc,
                    tmp_olean=tmp_ol,
                    final_olean=final_ol,
                    log_path=lpath,
                    start_ts=time.monotonic(),
                )

            if running:
                time.sleep(poll_sec)
    finally:
        for job in running.values():
            try:
                job.proc.terminate()
                job.proc.wait(timeout=5)
            except Exception:
                try:
                    job.proc.kill()
                except Exception:
                    pass
            job.tmp_olean.unlink(missing_ok=True)
            for ext in (".server", ".private"):
                Path(str(job.tmp_olean) + ext).unlink(missing_ok=True)
        if tsv_fp:
            tsv_fp.close()
        signal.signal(signal.SIGINT, old_int)
        signal.signal(signal.SIGTERM, old_term)

    return built, skipped, failed


def run_axiom_audit(
    repo_root: Path,
    lean_dir: Path,
    olean_root: Path,
    lean_bin: str,
    root_mod: str,
    theorems: list[str],
) -> bool:
    """Run `#print axioms` in a fresh `lean` invocation and enforce Standard Three."""
    env = os.environ.copy()
    env["LEAN_PATH"] = build_lean_path(repo_root, olean_root)
    lines = [f"import {root_mod}", ""]
    for thm in theorems:
        lines.append(f"#print axioms {thm}")
    probe_src = "\n".join(lines) + "\n"

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(probe_src)
        probe_path = Path(tf.name)

    try:
        proc = subprocess.run(
            [lean_bin, "--threads=1", str(probe_path)],
            cwd=str(lean_dir),
            env=env,
            capture_output=True,
            text=True,
        )
    finally:
        probe_path.unlink(missing_ok=True)

    output = (proc.stdout or "") + "\n" + (proc.stderr or "")
    print("\n=== Axiom Audit Output ===")
    print(output.strip())
    if proc.returncode != 0:
        print(f"[FAIL] Axiom audit lean process exited rc={proc.returncode}", file=sys.stderr)
        return False

    all_ok = True
    for thm in theorems:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", output)
        if not m:
            if f"'{thm}' does not depend on any axioms" in output:
                found = set()
            else:
                print(f"[FAIL] Could not find axiom output for `{thm}`", file=sys.stderr)
                all_ok = False
                continue
        else:
            found = {a.strip() for a in m.group(1).split(",") if a.strip()}
        bad = found - STD3_AXIOMS
        if bad or (found & FORBIDDEN_AXIOMS):
            print(f"[FAIL] `{thm}` has non-Standard-Three axioms: {sorted(bad)}", file=sys.stderr)
            all_ok = False
        else:
            print(f"[PASS] `{thm}` -> {sorted(found)} (Standard Three verified!)")
    return all_ok


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Portable bounded-RAM Lean 4 topological verifier for kepler-conjecture-lean4."
    )
    ap.add_argument("--root", action="append", default=[], help="Root module(s) to verify (default: Kepler.Final)")
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT, help="Repository root")
    ap.add_argument("--olean-root", type=Path, default=None, help="Output .olean root (default: lean/.lake/build/lib/lean)")
    ap.add_argument("--lean-bin", default=None, help="Explicit path to `lean` executable")
    ap.add_argument("--max-jobs", type=int, default=min(4, os.cpu_count() or 2), help="Max concurrent lean processes")
    ap.add_argument("--max-ram-gb", type=float, default=24.0, help="Global lean RSS cap in GiB")
    ap.add_argument("--ram-headroom-gb", type=float, default=4.0, help="Headroom before launching additional lean job")
    ap.add_argument("--poll-sec", type=float, default=2.0, help="Scheduler polling interval (seconds)")
    ap.add_argument("--materialize", action="store_true", help="Run scripts/materialize_certs.py --all --verify first")
    ap.add_argument("--force", action="store_true", help="Rebuild all modules even if .olean appears up-to-date")
    ap.add_argument("--dry-run", action="store_true", help="Compute DAG and report plan without invoking lean")
    ap.add_argument("--check-axioms", action="store_true", help="Run #print axioms Standard Three gate after build")
    ap.add_argument("--theorem", action="append", default=[], help="Theorem name(s) for --check-axioms")
    ap.add_argument("--log-dir", type=Path, default=None, help="Per-module build log directory")
    ap.add_argument("--log-tsv", type=Path, default=None, help="Optional build metrics TSV output")
    args = ap.parse_args()

    repo_root = args.repo_root.resolve()
    lean_dir = repo_root / "lean"
    olean_root = (args.olean_root or (lean_dir / ".lake/build/lib/lean")).resolve()
    roots = args.root or ["Kepler.Final"]
    theorems = args.theorem or ["Kepler.the_kepler_conjecture_e2e"]

    if args.materialize:
        mat_script = repo_root / "scripts/materialize_certs.py"
        rc = subprocess.call([sys.executable, str(mat_script), "--all", "--verify", "--repo-root", str(repo_root)])
        if rc != 0:
            print("[FAIL] Certificate materialization/verification failed.", file=sys.stderr)
            return rc

    t0 = time.monotonic()
    deps, order, missing = build_import_dag(lean_dir, roots)
    depth = compute_dag_depth(deps, order)
    mtime_cache: dict[str, float] = {}
    need_preview: set[str] = set()
    for m in order:
        if (
            m in missing
            or any(d in need_preview for d in deps.get(m, []))
            or not is_up_to_date(m, lean_dir, olean_root, deps, mtime_cache)
        ):
            need_preview.add(m)
    up_to_date = len(order) - len(need_preview)

    print(f"=== Kepler Bounded-RAM Verifier ({platform.system()} / {platform.machine()}) ===")
    print(f"  Repo root:       {repo_root}")
    print(f"  Roots:           {', '.join(roots)}")
    print(f"  DAG modules:     {len(order)} (critical depth={depth}, parsed in {time.monotonic()-t0:.2f}s)")
    print(f"  Missing sources: {len(missing)}")
    print(f"  Up-to-date:      {up_to_date} / {len(order)} (.olean root: {olean_root})")
    print(f"  Budget:          max_jobs={args.max_jobs}, max_ram_gb={args.max_ram_gb:.1f}, headroom={args.ram_headroom_gb:.1f}")

    if missing:
        print(
            f"[ERROR] {len(missing)} required .lean modules are missing on disk "
            f"(run `python3 scripts/materialize_certs.py --all --verify` first!):"
        )
        for m in missing[:15]:
            print(f"  - {m}")
        if len(missing) > 15:
            print(f"  ... and {len(missing) - 15} more")
        return 1

    if args.dry_run:
        print("[DRY-RUN] Static DAG check PASSED (0 missing sources, 0 cycles, 0 lean processes launched).")
        return 0

    lean_bin = resolve_lean_bin(repo_root, args.lean_bin)
    print(f"  Lean binary:     {lean_bin}")
    log_dir = args.log_dir or Path(tempfile.mkdtemp(prefix="kepler_verify_logs_"))

    built, skipped, failed = run_dag_build(
        repo_root,
        lean_dir,
        olean_root,
        deps,
        order,
        lean_bin=lean_bin,
        max_jobs=args.max_jobs,
        max_ram_gb=args.max_ram_gb,
        ram_headroom_gb=args.ram_headroom_gb,
        force=args.force,
        log_dir=log_dir,
        log_tsv=args.log_tsv,
        poll_sec=args.poll_sec,
    )
    if failed:
        print(f"[FAIL] Build stopped with {len(failed)} failed module(s): {failed}", file=sys.stderr)
        return 1

    print(f"[BUILD OK] built={built}, skipped={skipped}, total={len(order)} ({time.monotonic()-t0:.1f}s)")

    if args.check_axioms:
        ok = run_axiom_audit(repo_root, lean_dir, olean_root, lean_bin, roots[0], theorems)
        if not ok:
            return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
