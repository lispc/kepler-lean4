#!/usr/bin/env python3
"""Self-contained resumable 5-slot compiler for the entire DenseCore hLP S7 stack.

Compiles in strict topological order under the global 5-slot atomic lock
(`codegen/lib/slot_compile.py`, max 1 `lean` process from this script at any time,
`vm_pressure < 2`, system RSS guard <= 21 GB), skipping up-to-date `.olean` files,
and recording per-module metrics to `compile_metrics.tsv`.
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_DEFAULT = HERE.parents[1]


def needs_compile(src: Path, out: Path) -> bool:
    if not out.is_file() or out.stat().st_size == 0:
        return True
    return out.stat().st_mtime < src.stat().st_mtime


def compile_measured(SC, repo: Path, src_root: Path, pool_lib: Path, core_pool: Path,
                     src: Path, out: Path, log_p: Path, zm: bool):
    out.parent.mkdir(parents=True, exist_ok=True)
    log_p.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(f".olean.tmp.{os.getpid()}")
    time_tmp = log_p.with_suffix(log_p.suffix + f".time.{os.getpid()}")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(core_pool) if zm else SC.default_lean_path(repo, str(pool_lib))
    slot = SC.acquire_slot(max_other_rss_gb=21.0, poll_sec=0.5)
    t0 = time.monotonic()
    active_proc: list[subprocess.Popen] = []

    def _on_sig(signum, _frame):
        for p in active_proc:
            try:
                p.terminate()
            except Exception:
                pass
        SC.release_slot(slot)
        sys.exit(128 + signum)

    old_term = signal.signal(signal.SIGTERM, _on_sig)
    old_int = signal.signal(signal.SIGINT, _on_sig)
    try:
        cmd = [
            "/usr/bin/time", "-l",
            "nice", "-n", "19",
            SC.DEFAULT_LEAN_BIN,
            "--threads=1",
            "-R", str(src_root),
            "-o", str(tmp),
            str(src),
        ]
        with open(log_p, "wb") as lf, open(time_tmp, "wb") as tf:
            p = subprocess.Popen(cmd, env=env, cwd=str(src_root), stdout=lf, stderr=tf)
            active_proc.append(p)
            rc = p.wait()
        wall = time.monotonic() - t0
        err_text = time_tmp.read_text(errors="replace")
        time_tmp.unlink(missing_ok=True)
        user_s = sys_s = 0.0
        max_rss_bytes = 0
        m_t = re.search(r"([0-9.]+)\s+real\s+([0-9.]+)\s+user\s+([0-9.]+)\s+sys", err_text)
        if m_t:
            user_s, sys_s = float(m_t.group(2)), float(m_t.group(3))
        m_r = re.search(r"(\d+)\s+maximum resident set size", err_text)
        if m_r:
            max_rss_bytes = int(m_r.group(1))
        with open(log_p, "a", encoding="utf-8") as lf:
            lf.write("\n--- STDERR & /usr/bin/time -l ---\n")
            lf.write(err_text)
        if rc == 0:
            shutil.move(str(tmp), str(out))
        else:
            tmp.unlink(missing_ok=True)
        return rc, wall, user_s, sys_s, max_rss_bytes
    finally:
        signal.signal(signal.SIGTERM, old_term)
        signal.signal(signal.SIGINT, old_int)
        SC.release_slot(slot)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=REPO_DEFAULT)
    ap.add_argument("--src-root", type=Path, required=True)
    ap.add_argument("--pool-lib", type=Path, required=True, help="Full Mathlib+Kepler .olean root")
    ap.add_argument("--core-pool", type=Path, required=True, help="Zero-Mathlib core .olean root")
    ap.add_argument("--log-dir", type=Path, required=True)
    ap.add_argument("--metrics", type=Path, required=True)
    ap.add_argument("--phase", choices=["engine", "core", "waves", "all"], default="all")
    args = ap.parse_args()

    repo = args.repo.resolve()
    src_root = args.src_root.resolve()
    pool_lib = args.pool_lib.resolve()
    core_pool = args.core_pool.resolve()
    log_dir = args.log_dir.resolve()
    log_dir.mkdir(parents=True, exist_ok=True)

    sys.path.insert(0, str(repo / "codegen/lib"))
    import slot_compile as SC  # noqa: E402

    dc_rel = Path("Kepler/Text/LP/DenseCore")
    fleet_dir = src_root / dc_rel / "Fleet"
    waves_dir = fleet_dir / "Waves"

    # Build ordered job list: (label, rel_lean_path, zero_mathlib)
    jobs: list[tuple[str, Path, bool]] = []

    if args.phase in ("engine", "all"):
        engine_jobs = [
            ("Checker", dc_rel / "Checker.lean", True),
            ("NegCtl", dc_rel / "NegCtl.lean", True),
            ("S7Filter", dc_rel / "S7Filter.lean", False),
            ("SplitMixed", dc_rel / "SplitMixed.lean", False),
            ("SoundTree", dc_rel / "SoundTree.lean", False),
            ("SoundCache", dc_rel / "SoundCache.lean", False),
            ("SoundDyn", dc_rel / "SoundDyn.lean", False),
            ("MxD3A", dc_rel / "MxD3A.lean", False),
            ("MxD3B", dc_rel / "MxD3B.lean", False),
            ("SoundAlignA", dc_rel / "SoundAlignA.lean", False),
            ("SoundAlignB", dc_rel / "SoundAlignB.lean", False),
            ("SoundAlignC", dc_rel / "SoundAlignC.lean", False),
            ("SoundAlignD", dc_rel / "SoundAlignD.lean", False),
            ("SoundAlignE", dc_rel / "SoundAlignE.lean", False),
            ("SoundAlignF", dc_rel / "SoundAlignF.lean", False),
            ("SoundMxGeo", dc_rel / "SoundMxGeo.lean", False),
            ("SoundGeo", dc_rel / "SoundGeo.lean", False),
        ]
        jobs.extend(engine_jobs)

    if args.phase in ("core", "all"):
        # Zero-Mathlib Core batches in strict topological order:
        # 1. shards (`*_S*.lean`) -> 2. batch/glue Core files -> 3. S7ListsA/B -> 4. S7CoverBase
        # -> 5. 11 zero-Mathlib S7Cover* shards -> 6. 8 zero-Mathlib W*GraphsEq -> 7. thin S7CoverCheck
        all_core = sorted(
            p for p in fleet_dir.glob("*.lean") if p.name != "S7CoverCheck.lean"
        )
        s7_lists = [p for p in all_core if p.stem in ("S7ListsA", "S7ListsB")]
        s7_base = [p for p in all_core if p.stem == "S7CoverBase"]
        s7_shards = [p for p in all_core if p.stem.startswith("S7Cover") and p.stem != "S7CoverBase"]
        w_eqs = [p for p in all_core if p.stem.endswith("GraphsEq")]
        special = set(s7_lists + s7_base + s7_shards + w_eqs)
        fleet_core = [p for p in all_core if p not in special]
        shards = [p for p in fleet_core if "_S" in p.stem]
        top_core = [p for p in fleet_core if "_S" not in p.stem]
        for p in shards + top_core + s7_lists + s7_base + s7_shards + w_eqs:
            jobs.append((f"Fleet.{p.stem}", dc_rel / "Fleet" / p.name, True))
        jobs.append(("Fleet.S7CoverCheck", dc_rel / "Fleet" / "S7CoverCheck.lean", False))

    if args.phase in ("waves", "all"):
        for p in sorted(waves_dir.glob("*.lean")):
            jobs.append((f"Waves.{p.stem}", dc_rel / "Fleet" / "Waves" / p.name, False))
        jobs.append(("AllHlpS7", dc_rel / "AllHlpS7.lean", False))

    if not args.metrics.exists():
        args.metrics.parent.mkdir(parents=True, exist_ok=True)
        args.metrics.write_text("module\tzero_mathlib\tstatus\twall_s\tuser_s\tsys_s\trss_mb\tolean_bytes\n")

    done_cnt = skip_cnt = 0
    for idx, (label, rel_p, zm) in enumerate(jobs, 1):
        src_p = src_root / rel_p
        rel_ol = rel_p.with_suffix(".olean")
        out_p = (core_pool / rel_ol) if zm else (pool_lib / rel_ol)
        mirror_p = (pool_lib / rel_ol) if zm else None
        if not needs_compile(src_p, out_p):
            if mirror_p is not None and needs_compile(src_p, mirror_p):
                mirror_p.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(out_p, mirror_p)
            skip_cnt += 1
            continue

        log_p = log_dir / f"{label.replace('.', '_')}.log"
        rc, wall_s, user_s, sys_s, max_rss_bytes = compile_measured(
            SC, repo, src_root, pool_lib, core_pool, src_p, out_p, log_p, zm
        )
        rss_mb = max_rss_bytes / (1024 * 1024)
        ol_bytes = out_p.stat().st_size if out_p.is_file() else 0
        with open(args.metrics, "a", encoding="utf-8") as mf:
            mf.write(
                f"{label}\t{int(zm)}\t{'OK' if rc == 0 else f'FAIL({rc})'}\t"
                f"{wall_s:.2f}\t{user_s:.2f}\t{sys_s:.2f}\t{rss_mb:.1f}\t{ol_bytes}\n"
            )
        if rc != 0:
            print(f"[{idx}/{len(jobs)}] FAIL {label} rc={rc} wall={wall_s:.1f}s (log: {log_p})", flush=True)
            tail = log_p.read_text(errors="replace").splitlines()[-40:]
            print("\n".join(tail), flush=True)
            return rc
        if mirror_p is not None:
            mirror_p.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(out_p, mirror_p)
        done_cnt += 1
        print(
            f"[{idx}/{len(jobs)}] OK {label:28s} zm={int(zm)} wall={wall_s:6.1f}s "
            f"user={user_s:6.1f}s rss={rss_mb:6.1f}MB olean={ol_bytes/1024:7.1f}KB",
            flush=True,
        )

    print(f"PHASE {args.phase} COMPLETE: compiled={done_cnt}, skipped={skip_cnt}, total={len(jobs)}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
