#!/usr/bin/env python3
"""Strictly single-lane (<= 1 lean at a time), resumable 5-slot-guarded build
driver for the 462-graph M2.5 face-only fleet (`Kepler.Text.LP.M25.Fleet.*`)."""
from __future__ import annotations

import argparse
import json
import os
import shutil
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LANE = Path(os.environ.get("LP_M25_WORK_DIR", str(HERE)))
SRC_ROOT = LANE / "src"
CORE_POOL = LANE / "core_pool"
MAIN_POOL = LANE / "pool/lib"
PLAN_PATH = HERE / "fleet_plan.json"
METRICS_TSV = LANE / "logs/fleet_metrics.tsv"
BATCH_LOGS = LANE / "logs/fleet"

sys.path.insert(0, str(HERE))
import compile1  # noqa: E402


def copy_atomic(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    tmp = dst.with_suffix(dst.suffix + f".cp.{os.getpid()}")
    shutil.copy2(src, tmp)
    tmp.replace(dst)


def ensure_metrics_header() -> None:
    METRICS_TSV.parent.mkdir(parents=True, exist_ok=True)
    if not METRICS_TSV.exists():
        METRICS_TSV.write_text(
            "mod\tkind\tzero_mathlib\tn_graphs\tn_leaves\tn_infeas\trc\twall_s\tcpu_s\tmax_rss_mb\tolean_bytes\n"
        )


def append_metric(item: dict, res: dict) -> None:
    with open(METRICS_TSV, "a") as f:
        f.write(
            f"{item['mod']}\t{item['kind']}\t{int(item['zero_mathlib'])}\t"
            f"{item['n_graphs']}\t{item['n_leaves']}\t{item['n_infeas']}\t"
            f"{res['rc']}\t{res['wall_s']}\t{res['cpu_s']}\t"
            f"{res['max_rss_mb']}\t{res['olean_bytes']}\n"
        )


def is_fresh(src: Path, olean: Path) -> bool:
    return olean.is_file() and olean.stat().st_size > 0 and olean.stat().st_mtime >= src.stat().st_mtime


def build_items(items: list[dict], label: str) -> None:
    BATCH_LOGS.mkdir(parents=True, exist_ok=True)
    ensure_metrics_header()
    total = len(items)
    total_leaves = sum(x["n_leaves"] for x in items)
    done_leaves = 0
    done_cpu = 0.0
    t_start = time.monotonic()

    for idx, item in enumerate(items, 1):
        src = SRC_ROOT / item["rel"]
        rel_olean = Path(item["rel"]).with_suffix(".olean")
        zm = bool(item["zero_mathlib"])
        out_primary = (CORE_POOL if zm else MAIN_POOL) / rel_olean
        out_mirror = MAIN_POOL / rel_olean

        if is_fresh(src, out_primary) and (not zm or is_fresh(src, out_mirror)):
            done_leaves += item["n_leaves"]
            print(f"[{label} {idx}/{total}] SKIP (fresh) {item['short']}", flush=True)
            continue

        # If core_pool olean is fresh but mirror missing, just copy
        if zm and is_fresh(src, out_primary) and not is_fresh(src, out_mirror):
            copy_atomic(out_primary, out_mirror)
            done_leaves += item["n_leaves"]
            print(f"[{label} {idx}/{total}] SYNC {item['short']} -> pool/lib", flush=True)
            continue

        log_path = BATCH_LOGS / f"{item['short']}.log"
        res = compile1.compile_measured(src, out_primary, log_path, zero_mathlib=zm)
        append_metric(item, res)
        if res["rc"] != 0:
            print(
                f"[{label} {idx}/{total}] FAIL rc={res['rc']} {item['short']} "
                f"(see {log_path})",
                flush=True,
            )
            sys.exit(res["rc"])

        if zm:
            copy_atomic(out_primary, out_mirror)

        done_leaves += item["n_leaves"]
        done_cpu += float(res["cpu_s"] or 0.0)
        elapsed = time.monotonic() - t_start
        eta_str = ""
        if total_leaves > 0 and done_leaves > 0:
            rem_leaves = total_leaves - done_leaves
            rate = elapsed / done_leaves
            eta_s = rem_leaves * rate
            eta_str = f" | leaves={done_leaves}/{total_leaves} ETA={eta_s/60:.1f}m"
        print(
            f"[{label} {idx}/{total}] OK {item['short']} "
            f"({item['n_graphs']}g,{item['n_leaves']}L) "
            f"wall={res['wall_s']:.1f}s cpu={res['cpu_s']:.1f}s "
            f"rss={res['max_rss_mb']:.0f}MB olean={res['olean_bytes']//1024}KB{eta_str}",
            flush=True,
        )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--core-only", action="store_true")
    ap.add_argument("--waves-only", action="store_true")
    ap.add_argument("--limit", type=int, default=0)
    args = ap.parse_args()

    plan = json.loads(PLAN_PATH.read_text())
    if not args.waves_only:
        core_items = plan["core"]
        if args.limit > 0:
            core_items = core_items[: args.limit]
        build_items(core_items, "CORE")
    if not args.core_only:
        wave_items = plan["waves"] + [plan["master"]]
        if args.limit > 0:
            wave_items = wave_items[: args.limit]
        build_items(wave_items, "SOUND")
    print("ALL REQUESTED FLEET TARGETS BUILT SUCCESSFULLY!", flush=True)


if __name__ == "__main__":
    main()
