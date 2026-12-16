#!/usr/bin/env python3
"""Resumable strictly sequential (<= 1 lean process) compiler for all 962 zero-Mathlib
M3 Core batches (`B000Core.lean` .. `B961Core.lean`) under the 5-slot / 24 GB guard.
"""
from __future__ import annotations

import argparse
import os
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LANE = Path(os.environ.get("LP_M3_WORK_DIR", str(HERE)))
SRC_DIR = LANE / "src/Kepler/Text/LP/M3/Fleet"
CORE_OUT = LANE / "core_olean/Kepler/Text/LP/M3/Fleet"
LOG_DIR = LANE / "logs/batches"
TSV_PATH = LANE / "logs/m3_fleet.tsv"
FAIL_PATH = LANE / "logs/failures.tsv"

sys.path.insert(0, str(HERE))
import compile1 as C  # noqa: E402


def verify_batch_log(batch_idx: int, log_path: Path) -> bool:
    txt = log_path.read_text(errors="replace")
    expected = f"'Kepler.Text.LP.M3.Fleet.B{batch_idx:03d}Core.batch_ok' depends on axioms: [propext]"
    if expected not in txt:
        return False
    if "sorryAx" in txt or "ofReduceBool" in txt or "native_decide" in txt:
        return False
    return True


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--end", type=int, default=962, help="Exclusive end batch index")
    ap.add_argument("--max-failures", type=int, default=5)
    args = ap.parse_args()

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    CORE_OUT.mkdir(parents=True, exist_ok=True)
    if not TSV_PATH.exists():
        TSV_PATH.write_text(
            "batch\tn_recs\trc\twall_s\treal_s\tuser_s\tsys_s\tcpu_s\tmax_rss_mb\tolean_bytes\tsrc_bytes\taxioms_ok\n"
        )
    if not FAIL_PATH.exists():
        FAIL_PATH.write_text("batch\trc\taxioms_ok\tlog_path\n")

    t_start = time.monotonic()
    compiled_now = 0
    skipped = 0
    failures = 0
    sum_cpu = 0.0
    max_rss = 0.0

    for b in range(args.start, args.end):
        if os.getppid() == 1:
            print("PPID=1 detected; aborting cleanly.", flush=True)
            sys.exit(1)

        src = SRC_DIR / f"B{b:03d}Core.lean"
        out = CORE_OUT / f"B{b:03d}Core.olean"
        log = LOG_DIR / f"B{b:03d}Core.log"
        n_recs = 17 if b == 961 else 20

        if out.exists() and out.stat().st_size > 0 and log.exists() and verify_batch_log(b, log):
            skipped += 1
            continue

        res = C.compile_measured(
            src,
            out,
            log,
            zero_mathlib=True,
            max_other_rss_gb=20.0,
            poll_sec=2.0,
        )
        ax_ok = (res["rc"] == 0) and verify_batch_log(b, log)
        if not ax_ok and out.exists():
            # Do not keep an unverified olean
            out.unlink(missing_ok=True)

        row = (
            f"B{b:03d}\t{n_recs}\t{res['rc']}\t{res['wall_s']}\t{res['real_s']}\t"
            f"{res['user_s']}\t{res['sys_s']}\t{res['cpu_s']}\t{res['max_rss_mb']}\t"
            f"{res['olean_bytes']}\t{res['src_bytes']}\t{1 if ax_ok else 0}\n"
        )
        with open(TSV_PATH, "a") as tf:
            tf.write(row)
            tf.flush()

        if res["rc"] != 0 or not ax_ok:
            failures += 1
            with open(FAIL_PATH, "a") as ff:
                ff.write(f"B{b:03d}\t{res['rc']}\t{1 if ax_ok else 0}\t{log}\n")
                ff.flush()
            print(f"[FAIL] B{b:03d} rc={res['rc']} ax_ok={ax_ok} log={log}", flush=True)
            if failures >= args.max_failures:
                print(f"Reached max_failures={args.max_failures}; stopping.", flush=True)
                sys.exit(2)
        else:
            compiled_now += 1
            sum_cpu += res["cpu_s"] or 0.0
            if (res["max_rss_mb"] or 0.0) > max_rss:
                max_rss = res["max_rss_mb"] or 0.0
            if compiled_now == 1 or compiled_now % 10 == 0 or b == args.end - 1:
                elapsed = time.monotonic() - t_start
                rem = (args.end - 1 - b)
                rate = elapsed / compiled_now
                eta_h = (rem * rate) / 3600.0
                print(
                    f"[OK] B{b:03d} ({compiled_now + skipped}/{args.end - args.start}) "
                    f"wall={res['wall_s']:.1f}s cpu={res['cpu_s']:.1f}s rss={res['max_rss_mb']:.0f}MB "
                    f"olean={res['olean_bytes']/1024:.0f}KB | "
                    f"sum_cpu={sum_cpu/3600:.2f}h max_rss={max_rss:.0f}MB eta={eta_h:.2f}h",
                    flush=True,
                )

    total_wall = time.monotonic() - t_start
    print(
        f"DONE range [{args.start}, {args.end}): compiled={compiled_now}, skipped={skipped}, "
        f"failures={failures}, sum_cpu={sum_cpu/3600:.3f}h, wall={total_wall/3600:.3f}h, max_rss={max_rss:.1f}MB",
        flush=True,
    )
    sys.exit(0 if failures == 0 else 2)


if __name__ == "__main__":
    main()
