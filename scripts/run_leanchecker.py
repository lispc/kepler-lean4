#!/usr/bin/env python3
"""6-slot dynamic RAM-aware module-parallel bare-kernel `.olean` verifier (`leanchecker` / `lean4lean`).

Walks the complete local import DAG reachable from `--root` (default: `Kepler.Final`,
including all surviving top-level `lean/Lp*.lean` modules) and replays every module's
compiled declarations through Lean's bare C++ kernel (`leanchecker`, or a CLI-compatible
external kernel such as `lean4lean`).

Guardrails:
  - Cooperative atomic directory locks `/tmp/lean_slot{1..N}.d` (`N = --max-workers`,
    default 5, up to 6 authorized for lightweight zero-Mathlib modules on 6P-core Apple
    Silicon; created with `os.mkdir`, released on exit/SIGINT/SIGTERM via `try/finally`
    and `atexit` — NEVER uses `exec` to spawn the checker).
  - Orphan parent self-termination guard (`os.getppid() == 1` in scheduler AND
    `[ "$PPID" = "1" ] && exit 1` in child shell wrapper with `trap`).
  - `nice -n 19` priority lowering.
  - Live global process & memory monitor counting `lean`, `leanchecker`, and `lean4lean`:
    total RSS <= 24 GiB (`--max-ram-gb`) AND macOS `kern.memorystatus_vm_pressure_level < 2`
    (Linux `/proc/meminfo` fallback) checked before dispatching every new job.
  - Automatic prefix-collision isolation: `leanchecker <M>` replays every `.olean`
    with prefix `M.*` in parallel via `IO.asTask`; modules with submodules (e.g.,
    `Kepler.Assembly`, `Kepler.Text.Fan.Fan`, `Kepler.Text.Local.TameLp.Root`) are automatically
    drained and executed exclusively so they cannot trigger an unbounded RAM spike.

Features:
  - Resumable checkpoint (`--resume`, `--state-file`, and append-only `--progress-jsonl`)
    keyed by `(module, olean_sha256)` so interrupted runs resume with zero lost work.
  - Per-module timing, peak RSS (MiB), and `.olean` size logged to TSV, JSONL & JSON.
  - `--sample N` stratified smoke mode (always includes entrypoints + evenly spaced DAG nodes).
  - `--dry-run` computes the exact DAG, checks `.olean` completeness & prefix collisions,
    and prints the execution plan without launching any checker or acquiring any lock.

Usage:
  python3 scripts/run_leanchecker.py --dry-run
  python3 scripts/run_leanchecker.py --sample 20 --dry-run
  python3 scripts/run_leanchecker.py --max-workers 6 --resume \\
      --state-file /tmp/lc_final.json --progress-jsonl /tmp/lc_final.jsonl \\
      --report-tsv /tmp/lc_final.tsv --report-json /tmp/lc_final.summary.json
"""
from __future__ import annotations

import argparse
import atexit
import hashlib
import json
import os
import platform
import re
import shlex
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
DEFAULT_WORKERS = 5
MAX_WORKERS_CAP = 6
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
TRACKED_PROCS = ("lean", "leanchecker", "lean4lean")

# Process-global registry of slots currently held by this process for crash/signal cleanup
_HELD_SLOTS: set[str] = set()


def _release_all_held_slots() -> None:
    for sp in list(_HELD_SLOTS):
        try:
            if os.path.isdir(sp):
                os.rmdir(sp)
        except OSError:
            pass
        _HELD_SLOTS.discard(sp)


atexit.register(_release_all_held_slots)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_imports(lean_file: Path) -> list[str]:
    """Read leading Lean 4 import header (supports nested `/- ... -/`, `--`, `module`, `public/meta/all`)."""
    imports: list[str] = []
    block_depth = 0
    with lean_file.open("r", encoding="utf-8", errors="replace") as f:
        for line in f:
            s = line.strip()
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
            if not s or s in ("prelude", "module"):
                continue
            m = IMPORT_RE.match(s)
            if m:
                imports.append(m.group(1))
                continue
            break
    return imports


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


def build_import_dag(
    lean_dir: Path, roots: list[str]
) -> tuple[dict[str, list[str]], list[str], list[str], set[str]]:
    """Walk ALL local modules (both `Kepler.*` and top-level `lean/*.lean`) reachable from `roots`."""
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
        src = lean_dir / (mod.replace(".", "/") + ".lean")
        if not src.is_file():
            missing.append(mod)
            deps[mod] = []
            continue
        local_deps: list[str] = []
        for imp in parse_imports(src):
            if imp in all_local:
                local_deps.append(imp)
                if imp not in seen:
                    q.append(imp)
        deps[mod] = sorted(set(local_deps))

    # Kahn topological sort (leaves first, root last)
    indeg = {m: 0 for m in deps}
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

    return deps, order, sorted(set(missing)), all_local


def detect_prefix_collisions(
    olean_root: Path, modules: list[str], all_local_mods: set[str] | None = None
) -> dict[str, int]:
    """Count strict sub-modules `m.*` present on disk (`.olean`s if available, else local `.lean`s)."""
    universe: set[str] = set()
    if olean_root.is_dir():
        for p in olean_root.rglob("*.olean"):
            rel = p.relative_to(olean_root).as_posix()
            universe.add(rel[:-6].replace("/", "."))
    if not universe and all_local_mods:
        universe = set(all_local_mods)
    elif all_local_mods:
        # Union ensures modules whose sub-oleans are about to be compiled are also isolated
        universe |= all_local_mods

    pref_counts: dict[str, int] = {}
    for om in universe:
        parts = om.split(".")
        for k in range(1, len(parts)):
            pref = ".".join(parts[:k])
            pref_counts[pref] = pref_counts.get(pref, 0) + 1
    return {m: pref_counts[m] for m in modules if pref_counts.get(m, 0) > 0}


def _toolchain_bin_dir(repo_root: Path) -> Path | None:
    tc_path = repo_root / "lean" / "lean-toolchain"
    if tc_path.is_file():
        tc = tc_path.read_text(encoding="utf-8").strip()
        elan_dir_name = tc.replace("/", "--").replace(":", "---")
        cand = Path.home() / ".elan" / "toolchains" / elan_dir_name / "bin"
        if cand.is_dir():
            return cand
    return None


def resolve_fast_replay_bin(repo_root: Path, explicit: str | None) -> str:
    if explicit:
        return explicit
    env_bin = os.environ.get("FAST_REPLAY_BIN")
    if env_bin:
        return env_bin
    src = repo_root / "lean" / "scripts" / "FastReplay.lean"
    out_dir = repo_root / "lean" / ".lake" / "build" / "bin"
    out_bin = out_dir / "fast_replay"
    if out_bin.is_file() and (not src.is_file() or out_bin.stat().st_mtime >= src.stat().st_mtime):
        return str(out_bin)
    if not src.is_file():
        raise RuntimeError(f"FastReplay source not found: {src}")
    tc_bin = _toolchain_bin_dir(repo_root)
    lean_bin = str(tc_bin / "lean") if (tc_bin and (tc_bin / "lean").is_file()) else (shutil.which("lean") or "lean")
    leanc_bin = str(tc_bin / "leanc") if (tc_bin and (tc_bin / "leanc").is_file()) else (shutil.which("leanc") or "leanc")
    libdir = tc_bin.parent / "lib" / "lean" if tc_bin else Path(subprocess.check_output([lean_bin, "--print-libdir"], text=True).strip())
    out_dir.mkdir(parents=True, exist_ok=True)
    c_path = out_dir / "FastReplay.c"
    subprocess.check_call([lean_bin, "--threads=1", "-DautoImplicit=false", "-c", str(c_path), str(src)])
    subprocess.check_call([
        leanc_bin, "-O2", "-x", "c", str(c_path),
        f"-L{libdir}", f"-Wl,-rpath,{libdir}",
        "-lInit_shared", "-lleanshared", "-lleanshared_1", "-lleanshared_2", "-lleanshared_3",
        "-o", str(out_bin),
    ])
    return str(out_bin)


def resolve_checker_bin(repo_root: Path, explicit: str | None) -> str:
    if explicit:
        return explicit
    env_bin = os.environ.get("LEANCHECKER_BIN")
    if env_bin:
        return env_bin
    tc_path = repo_root / "lean" / "lean-toolchain"
    if tc_path.is_file():
        tc = tc_path.read_text(encoding="utf-8").strip()
        elan_dir_name = tc.replace("/", "--").replace(":", "---")
        cand = Path.home() / ".elan" / "toolchains" / elan_dir_name / "bin" / "leanchecker"
        if cand.is_file():
            return str(cand)
    found = shutil.which("leanchecker")
    if found:
        return found
    raise RuntimeError(
        "Could not locate `leanchecker` binary. Install elan toolchain or pass --checker-bin."
    )


def build_lean_path(repo_root: Path, olean_root: Path) -> str:
    lean_dir = repo_root / "lean"
    entries = [str(olean_root)]
    pkg_base = lean_dir / ".lake" / "packages"
    for pkg in LAKE_PKGS:
        p = pkg_base / pkg / ".lake" / "build" / "lib" / "lean"
        if p.is_dir():
            entries.append(str(p))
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
    """Return `(vm_pressure_level, active_lean_procs, total_rss_gb, linux_avail_gb)`."""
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

    proc_cnt = 0
    rss_kb = 0
    try:
        ps_out = subprocess.check_output(["ps", "-eo", "rss,comm"], text=True, stderr=subprocess.DEVNULL)
        for line in ps_out.splitlines()[1:]:
            parts = line.split(None, 1)
            if len(parts) != 2:
                continue
            base = os.path.basename(parts[1].strip())
            if base in TRACKED_PROCS:
                proc_cnt += 1
                rss_kb += int(parts[0])
    except Exception:
        pass

    return pressure, proc_cnt, rss_kb / (1024.0 * 1024.0), avail_gb


def slot_paths_for(max_workers: int) -> list[str]:
    n = 6 if max_workers >= 6 else 5
    return [f"/tmp/lean_slot{i}.d" for i in range(1, n + 1)]


def try_acquire_slot(slot_paths: list[str]) -> str | None:
    """Attempt non-blocking atomic mkdir on `/tmp/lean_slot{1..N}.d`."""
    for sp in slot_paths:
        try:
            os.mkdir(sp)
            _HELD_SLOTS.add(sp)
            return sp
        except FileExistsError:
            continue
    return None


def release_slot(slot_path: str | None) -> None:
    if not slot_path:
        return
    try:
        if os.path.isdir(slot_path):
            os.rmdir(slot_path)
    except OSError:
        pass
    _HELD_SLOTS.discard(slot_path)


def parse_peak_rss_mib(log_text: str) -> float | None:
    """Extract peak RSS in MiB from `/usr/bin/time -l` (macOS, bytes) or `-v` (Linux, KiB)."""
    m_mac = re.search(r"(\d+)\s+maximum resident set size", log_text)
    if m_mac:
        return int(m_mac.group(1)) / (1024.0 * 1024.0)
    m_lin = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", log_text)
    if m_lin:
        return int(m_lin.group(1)) / 1024.0
    return None


def build_child_cmd(checker_bin: str, mod: str, verbose: bool, exact: bool = False) -> list[str]:
    """Build orphan-guarded, `nice -n 19`, peak-RSS-instrumented shell wrapper (NO `exec`!)."""
    checker_q = shlex.quote(checker_bin)
    mod_q = shlex.quote(mod)
    v_flag = (" -v" if verbose else "") + (" --exact" if exact else "")
    nice_prefix = "nice -n 19 " if shutil.which("nice") else ""
    time_bin = "/usr/bin/time"
    if os.path.isfile(time_bin):
        time_flag = "-l" if platform.system() == "Darwin" else "-v"
        run_part = f"{nice_prefix}{shlex.quote(time_bin)} {time_flag} {checker_q}{v_flag} {mod_q}"
    else:
        run_part = f"{nice_prefix}{checker_q}{v_flag} {mod_q}"
    # NOTE: Deliberately NO `exec` so trap/parent-check executes cleanly and child exits with rc.
    script = (
        'trap "exit 1" INT TERM HUP; '
        '[ "$PPID" = "1" ] && exit 1; '
        f"{run_part}; rc=$?; exit $rc"
    )
    return ["/bin/sh", "-c", script]


def select_sample(order: list[str], n: int) -> list[str]:
    """Deterministic stratified sample across the DAG (always includes key entrypoints)."""
    if n >= len(order):
        return list(order)
    priority = [
        "Kepler.Statement",
        "Kepler.DensityBridge",
        "Kepler.Text.Capstone",
        "Kepler.Assembly",
        "Kepler.Final",
    ]
    picked: list[str] = [m for m in priority if m in order][:n]
    picked_set = set(picked)
    rem = n - len(picked)
    if rem > 0:
        pool = [m for m in order if m not in picked_set]
        step = max(1, len(pool) // rem)
        for i in range(0, len(pool), step):
            if len(picked) >= n:
                break
            picked.append(pool[i])
            picked_set.add(pool[i])
    idx = {m: i for i, m in enumerate(order)}
    return sorted(picked, key=lambda m: idx[m])


def load_state(state_file: Path | None, progress_jsonl: Path | None) -> dict[str, dict]:
    merged: dict[str, dict] = {}
    if state_file is not None and state_file.is_file():
        try:
            data = json.loads(state_file.read_text(encoding="utf-8"))
            mods = data.get("modules", {}) if isinstance(data, dict) else {}
            if isinstance(mods, dict):
                merged.update(mods)
        except Exception:
            pass
    if progress_jsonl is not None and progress_jsonl.is_file():
        try:
            for line in progress_jsonl.read_text(encoding="utf-8").splitlines():
                line = line.strip()
                if not line:
                    continue
                rec = json.loads(line)
                if isinstance(rec, dict) and "module" in rec:
                    merged[rec["module"]] = rec
        except Exception:
            pass
    return merged


def append_progress_jsonl(progress_jsonl: Path | None, rec: dict) -> None:
    if progress_jsonl is None:
        return
    progress_jsonl.parent.mkdir(parents=True, exist_ok=True)
    with progress_jsonl.open("a", encoding="utf-8") as fp:
        fp.write(json.dumps(rec, sort_keys=True) + "\n")
        fp.flush()


def save_state_atomic(state_file: Path | None, root_mods: list[str], modules: dict[str, dict]) -> None:
    if state_file is None:
        return
    state_file.parent.mkdir(parents=True, exist_ok=True)
    tmp = state_file.with_suffix(state_file.suffix + f".tmp.{os.getpid()}")
    payload = {
        "roots": root_mods,
        "updated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "modules": modules,
    }
    tmp.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(tmp, state_file)


@dataclass
class ActiveJob:
    mod: str
    slot: str
    proc: subprocess.Popen
    log_path: Path
    olean_sha: str
    olean_bytes: int
    sub_oleans: int
    start_ts: float


def main() -> int:
    ap = argparse.ArgumentParser(
        description="6-slot dynamic RAM-aware bare-kernel checker (`leanchecker`/`lean4lean`) for Kepler.Final."
    )
    ap.add_argument("--root", action="append", default=[], help="Root module(s) (default: Kepler.Final)")
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT, help="Repository root")
    ap.add_argument("--olean-root", type=Path, default=None, help=".olean root (default: lean/.lake/build/lib/lean)")
    ap.add_argument("--checker-bin", default=None, help="Path to `leanchecker` (or CLI-compatible `lean4lean`)")
    ap.add_argument(
        "--fast-replay", action="store_true", default=False,
        help="Opt-in: use `lean/scripts/FastReplay.lean` with `--exact` (avoids per-module SearchPath full-tree walk)",
    )
    ap.add_argument(
        "--max-workers", "--max-jobs", dest="max_workers", type=int, default=DEFAULT_WORKERS,
        help=f"Max concurrent checker workers (1..{MAX_WORKERS_CAP}, default: {DEFAULT_WORKERS})",
    )
    ap.add_argument("--max-ram-gb", type=float, default=24.0, help="Global (lean + checker) RSS cap in GiB (default: 24.0)")
    ap.add_argument("--ram-headroom-gb", type=float, default=4.0, help="Free RSS headroom before launching next job (default: 4.0)")
    ap.add_argument("--poll-sec", type=float, default=1.0, help="Scheduler poll interval in seconds (default: 1.0)")
    ap.add_argument("--sample", type=int, default=0, help="Smoke mode: check a deterministic stratified sample of N modules")
    ap.add_argument("--resume", action="store_true", default=True, help="Resume from existing --state-file / --progress-jsonl (default: on)")
    ap.add_argument("--no-resume", dest="resume", action="store_false", help="Ignore prior checkpoint and re-verify all selected modules")
    ap.add_argument("--state-file", type=Path, default=None, help="Resumable JSON checkpoint path")
    ap.add_argument("--progress-jsonl", type=Path, default=None, help="Append-only JSONL progress log (crash-safe resume)")
    ap.add_argument("--report-tsv", type=Path, default=None, help="Per-module timing/RSS TSV output")
    ap.add_argument("--report-json", type=Path, default=None, help="Final attestation summary JSON output")
    ap.add_argument("--log-dir", type=Path, default=None, help="Per-module checker log directory")
    ap.add_argument("--verbose-checker", action="store_true", help="Pass `-v` to leanchecker")
    ap.add_argument("--fail-fast", action="store_true", help="Stop immediately on first module failure")
    ap.add_argument("--dry-run", action="store_true", help="Compute DAG & preflight checks without launching leanchecker")
    args = ap.parse_args()

    if not (1 <= args.max_workers <= MAX_WORKERS_CAP):
        ap.error(f"--max-workers must be between 1 and {MAX_WORKERS_CAP}")

    slot_paths = slot_paths_for(args.max_workers)
    slot_pool_n = len(slot_paths)

    repo_root = args.repo_root.resolve()
    lean_dir = repo_root / "lean"
    olean_root = (args.olean_root or (lean_dir / ".lake/build/lib/lean")).resolve()
    roots = args.root or ["Kepler.Final"]

    t0 = time.monotonic()
    _, order, missing_src, all_local = build_import_dag(lean_dir, roots)
    target_mods = select_sample(order, args.sample) if args.sample > 0 else list(order)
    prefix_cols = {} if args.fast_replay else detect_prefix_collisions(olean_root, target_mods, all_local)

    missing_oleans = [
        m for m in target_mods if not (olean_root / (m.replace(".", "/") + ".olean")).is_file()
    ]

    state_map = load_state(args.state_file, args.progress_jsonl) if args.resume else {}
    already_passed = 0
    pending: list[str] = []
    for m in target_mods:
        ol = olean_root / (m.replace(".", "/") + ".olean")
        if not ol.is_file():
            pending.append(m)
            continue
        prev = state_map.get(m)
        if prev and prev.get("status") == "PASS" and prev.get("olean_sha256") == sha256_file(ol):
            already_passed += 1
        else:
            pending.append(m)

    checker_bin = (
        resolve_fast_replay_bin(repo_root, args.checker_bin)
        if args.fast_replay and not args.dry_run
        else (args.checker_bin or str(repo_root / "lean/.lake/build/bin/fast_replay") if args.fast_replay else resolve_checker_bin(repo_root, args.checker_bin))
    )
    print(f"=== Kepler {slot_pool_n}-Slot Dynamic RAM-Aware Bare-Kernel Verifier ({platform.system()} / {platform.machine()}) ===")
    print(f"  Repo root:          {repo_root}")
    print(f"  Olean root:         {olean_root}")
    print(f"  Checker binary:     {checker_bin}")
    print(f"  Roots:              {', '.join(roots)}")
    print(f"  DAG total modules:  {len(order)} (selected={len(target_mods)}, parsed in {time.monotonic()-t0:.2f}s)")
    print(f"  Missing .lean src:  {len(missing_src)}")
    print(f"  Missing .olean:     {len(missing_oleans)}")
    print(f"  Prefix collisions:  {len(prefix_cols)} (scheduled exclusively: {sorted(prefix_cols.items())})")
    print(f"  Cached PASS:        {already_passed} / {len(target_mods)} (resume={'on' if args.resume else 'off'})")
    print(f"  Pending to check:   {len(pending)}")
    print(
        f"  Hard guards:        slots<={slot_pool_n} (/tmp/lean_slot{{1..{slot_pool_n}}}.d), "
        f"max_workers={args.max_workers}, max_ram_gb={args.max_ram_gb:.1f}, vm_pressure<2"
    )

    if missing_src:
        print(f"[ERROR] {len(missing_src)} .lean sources missing: {missing_src[:10]}", file=sys.stderr)
        return 1
    if missing_oleans:
        print(f"[WARN ] {len(missing_oleans)} .olean files missing: {missing_oleans[:10]}", file=sys.stderr)
        if not args.dry_run:
            print("[ERROR] Compile all missing .olean files before running leanchecker.", file=sys.stderr)
            return 1

    if args.dry_run:
        print("[DRY-RUN] Static preflight complete (0 locks acquired, 0 checker processes launched).")
        if missing_oleans:
            print(f"[DRY-RUN] Note: {len(missing_oleans)} missing .olean(s) must be built before live replay.")
        return 0

    if not pending:
        print(f"[PASS] All {len(target_mods)} modules already verified PASS in checkpoint.")
        return 0

    # Partition pending into normal single-module jobs and exclusive prefix-colliding modules
    normal_q: deque[str] = deque(m for m in pending if m not in prefix_cols)
    excl_q: deque[str] = deque(m for m in pending if m in prefix_cols)

    env = os.environ.copy()
    env["LEAN_PATH"] = build_lean_path(repo_root, olean_root)
    log_dir = args.log_dir or Path(tempfile.mkdtemp(prefix="kepler_leanchecker_logs_"))
    log_dir.mkdir(parents=True, exist_ok=True)

    running: dict[str, ActiveJob] = {}
    stop_requested = False
    passed_now = 0
    failed_mods: list[str] = []

    def _handle_sig(_signum, _frame):
        nonlocal stop_requested
        stop_requested = True

    old_int = signal.signal(signal.SIGINT, _handle_sig)
    old_term = signal.signal(signal.SIGTERM, _handle_sig)

    try:
        while (normal_q or excl_q or running) and not stop_requested:
            if os.getppid() == 1:
                print("[ABORT] Parent process died (PPID=1); terminating workers.", file=sys.stderr)
                stop_requested = True
                break

            # 1. Reap completed workers
            for mod in list(running.keys()):
                job = running[mod]
                rc = job.proc.poll()
                if rc is None:
                    continue
                del running[mod]
                release_slot(job.slot)
                dt = time.monotonic() - job.start_ts
                log_txt = job.log_path.read_text(encoding="utf-8", errors="replace") if job.log_path.is_file() else ""
                peak_rss = parse_peak_rss_mib(log_txt)
                rec = {
                    "module": mod,
                    "status": "PASS" if rc == 0 else "FAIL",
                    "rc": rc,
                    "wall_s": round(dt, 3),
                    "peak_rss_mib": round(peak_rss, 1) if peak_rss is not None else None,
                    "olean_bytes": job.olean_bytes,
                    "olean_sha256": job.olean_sha,
                    "sub_oleans": job.sub_oleans,
                    "checked_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                }
                state_map[mod] = rec
                append_progress_jsonl(args.progress_jsonl, rec)
                if rc == 0:
                    passed_now += 1
                    done_tot = already_passed + passed_now
                    if passed_now % 50 == 0 or dt >= 10.0 or job.sub_oleans > 0 or done_tot == len(target_mods):
                        rss_s = f"{peak_rss:.0f} MiB" if peak_rss is not None else "? MiB"
                        print(
                            f"  [{done_tot}/{len(target_mods)}] PASS {mod} ({dt:.2f}s, peak={rss_s})",
                            flush=True,
                        )
                else:
                    failed_mods.append(mod)
                    print(f"  [FAIL] {mod} (rc={rc}, {dt:.2f}s) -> {job.log_path}", file=sys.stderr, flush=True)
                    if args.fail_fast:
                        stop_requested = True
                save_state_atomic(args.state_file, roots, state_map)

            if stop_requested:
                break

            # 2. Launch new workers under dynamic slot + RAM + vm_pressure guards
            while not stop_requested:
                if normal_q and len(running) < args.max_workers:
                    next_is_excl = False
                elif not normal_q and excl_q and len(running) == 0:
                    next_is_excl = True
                else:
                    break

                pressure, proc_cnt, rss_gb, avail_gb = system_memory_stats()
                if pressure >= 2:
                    break
                if proc_cnt >= slot_pool_n:
                    break
                if rss_gb > args.max_ram_gb:
                    break
                if len(running) > 0:
                    if rss_gb + args.ram_headroom_gb > args.max_ram_gb:
                        break
                    if avail_gb is not None and avail_gb < args.ram_headroom_gb:
                        break
                elif proc_cnt > 0 and rss_gb + args.ram_headroom_gb > args.max_ram_gb:
                    break

                if not next_is_excl:
                    def _is_ultra(m: str) -> bool:
                        return "TskCell3.Shards.QPade" in m
                    def _is_heavy(m: str) -> bool:
                        return any(k in m for k in (
                            ".Fleet.M3B", ".Fleet.MxGG", ".Fleet.M25B",
                            "Has140.Cert", "GoodListShardPent", "L2T11",
                            "T11Direct.Cert", "RestCompact.Shards.SH_",
                        ))
                    if not hasattr(main, "_last_heavy_ts"):
                        main._last_heavy_ts = 0.0
                    ultra_run = sum(1 for k in running if _is_ultra(k))
                    heavy_run = sum(1 for k in running if _is_heavy(k))
                    now_ts = time.monotonic()
                    allow_ultra = (ultra_run == 0 and heavy_run == 0 and rss_gb <= 10.0)
                    allow_heavy = (
                        ultra_run == 0
                        and heavy_run < 2
                        and (now_ts - main._last_heavy_ts >= 12.0 or heavy_run == 0)
                        and (rss_gb + 7.5 <= args.max_ram_gb or heavy_run == 0)
                    )
                    pick = None
                    for cand in normal_q:
                        if _is_ultra(cand):
                            if allow_ultra:
                                pick = cand; break
                        elif _is_heavy(cand):
                            if allow_heavy:
                                pick = cand; break
                        else:
                            pick = cand; break
                    if pick is None:
                        break
                    slot = try_acquire_slot(slot_paths)
                    if slot is None:
                        break
                    normal_q.remove(pick)
                    mod = pick
                    if _is_heavy(mod) or _is_ultra(mod):
                        main._last_heavy_ts = time.monotonic()
                else:
                    slot = try_acquire_slot(slot_paths)
                    if slot is None:
                        break
                    mod = excl_q.popleft()
                ol = olean_root / (mod.replace(".", "/") + ".olean")
                ol_sha = sha256_file(ol)
                ol_bytes = ol.stat().st_size
                lpath = log_dir / (mod.replace(".", "_") + ".log")
                cmd = build_child_cmd(checker_bin, mod, args.verbose_checker, exact=args.fast_replay)
                try:
                    lf = lpath.open("wb")
                    proc = subprocess.Popen(
                        cmd,
                        cwd=str(lean_dir),
                        env=env,
                        stdout=lf,
                        stderr=subprocess.STDOUT,
                    )
                    lf.close()
                except Exception:
                    release_slot(slot)
                    raise

                running[mod] = ActiveJob(
                    mod=mod,
                    slot=slot,
                    proc=proc,
                    log_path=lpath,
                    olean_sha=ol_sha,
                    olean_bytes=ol_bytes,
                    sub_oleans=prefix_cols.get(mod, 0),
                    start_ts=time.monotonic(),
                )
                if next_is_excl:
                    break

            if running or normal_q or excl_q:
                time.sleep(args.poll_sec)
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
            release_slot(job.slot)
        _release_all_held_slots()
        save_state_atomic(args.state_file, roots, state_map)
        signal.signal(signal.SIGINT, old_int)
        signal.signal(signal.SIGTERM, old_term)

    # Write final TSV & JSON reports
    total_wall = time.monotonic() - t0
    checked_records = [state_map[m] for m in target_mods if m in state_map]
    pass_count = sum(1 for r in checked_records if r.get("status") == "PASS")
    fail_count = sum(1 for r in checked_records if r.get("status") == "FAIL")
    cpu_sum = sum(float(r.get("wall_s") or 0.0) for r in checked_records)
    max_rss = max((float(r["peak_rss_mib"]) for r in checked_records if r.get("peak_rss_mib") is not None), default=0.0)

    if args.report_tsv is not None:
        args.report_tsv.parent.mkdir(parents=True, exist_ok=True)
        with args.report_tsv.open("w", encoding="utf-8") as fp:
            fp.write("module\tstatus\trc\twall_s\tpeak_rss_mib\tolean_bytes\tsub_oleans\tolean_sha256\n")
            for m in target_mods:
                r = state_map.get(m, {})
                fp.write(
                    f"{m}\t{r.get('status', 'UNCHECKED')}\t{r.get('rc', '')}\t"
                    f"{r.get('wall_s', '')}\t{r.get('peak_rss_mib', '')}\t"
                    f"{r.get('olean_bytes', '')}\t{r.get('sub_oleans', 0)}\t{r.get('olean_sha256', '')}\n"
                )

    summary = {
        "roots": roots,
        "checker_bin": checker_bin,
        "max_workers": args.max_workers,
        "dag_total_modules": len(order),
        "selected_modules": len(target_mods),
        "sample_mode": args.sample > 0,
        "passed": pass_count,
        "failed": fail_count,
        "unchecked": len(target_mods) - pass_count - fail_count,
        "complete_100pct": (args.sample == 0 and pass_count == len(order) and fail_count == 0),
        "wall_clock_s": round(total_wall, 2),
        "sum_module_wall_s": round(cpu_sum, 2),
        "max_module_peak_rss_mib": round(max_rss, 1),
        "failed_modules": failed_mods,
    }
    if args.report_json is not None:
        args.report_json.parent.mkdir(parents=True, exist_ok=True)
        args.report_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print("\n=== Bare-Kernel Verification Summary ===")
    print(json.dumps(summary, indent=2))
    return 0 if (pass_count == len(target_mods) and fail_count == 0 and not stop_requested) else 1


if __name__ == "__main__":
    sys.exit(main())
