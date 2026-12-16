#!/usr/bin/env python3
"""5-slot guarded single-file Lean 4.32.2 compiler with /usr/bin/time -l metrics
for lane `hlp-m3-fleet-w1` (STRICTLY SINGLE-LANE: <= 1 lean process at any time).
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LANE = Path(os.environ.get("LP_M3_WORK_DIR", str(HERE)))
CORE_OLEAN = LANE / "core_olean"
POOL_LIB = LANE / "pool/lib"
SRC_ROOT = LANE / "src"

sys.path.insert(0, str(REPO / "codegen" / "lib"))
import slot_compile as SC  # noqa: E402


def compile_measured(
    src_path: str | Path,
    olean_out: str | Path,
    log_path: str | Path,
    *,
    zero_mathlib: bool = False,
    max_other_rss_gb: float = 20.0,
    poll_sec: float = 2.0,
) -> dict:
    src = Path(src_path)
    out = Path(olean_out)
    log = Path(log_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    log.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(f".olean.tmp.{os.getpid()}")
    time_tmp = log.with_suffix(log.suffix + f".time.{os.getpid()}")

    env = os.environ.copy()
    if zero_mathlib:
        # Strict zero-Mathlib isolation: ONLY core_olean in LEAN_PATH!
        env["LEAN_PATH"] = str(CORE_OLEAN)
    else:
        env["LEAN_PATH"] = SC.default_lean_path(REPO, str(POOL_LIB))

    slot = SC.acquire_slot(max_other_rss_gb=max_other_rss_gb, poll_sec=poll_sec)
    t0 = time.monotonic()
    try:
        if os.getppid() == 1:
            raise RuntimeError("Parent died (PPID=1); aborting before launching lean")
        cmd = [
            "/usr/bin/time", "-l",
            "nice", "-n", "19",
            SC.DEFAULT_LEAN_BIN,
            "--threads=1",
            "-R", str(SRC_ROOT),
            "-o", str(tmp),
            str(src),
        ]
        with open(log, "wb") as lf, open(time_tmp, "wb") as tf:
            proc = subprocess.run(cmd, env=env, cwd=str(SRC_ROOT), stdout=lf, stderr=tf)
        wall = time.monotonic() - t0
        err_text = time_tmp.read_text(errors="replace")
        time_tmp.unlink(missing_ok=True)

        real_s = user_s = sys_s = None
        max_rss_bytes = None
        m_t = re.search(r"([0-9.]+)\s+real\s+([0-9.]+)\s+user\s+([0-9.]+)\s+sys", err_text)
        if m_t:
            real_s, user_s, sys_s = map(float, m_t.groups())
        m_r = re.search(r"(\d+)\s+maximum resident set size", err_text)
        if m_r:
            max_rss_bytes = int(m_r.group(1))

        with open(log, "a") as lf:
            lf.write("\n--- STDERR & /usr/bin/time -l ---\n")
            lf.write(err_text)

        if proc.returncode == 0:
            shutil.move(str(tmp), str(out))
            olean_bytes = out.stat().st_size
        else:
            tmp.unlink(missing_ok=True)
            olean_bytes = 0

        return dict(
            rc=proc.returncode,
            wall_s=round(wall, 3),
            real_s=real_s,
            user_s=user_s,
            sys_s=sys_s,
            cpu_s=round((user_s or 0.0) + (sys_s or 0.0), 3) if user_s is not None else None,
            max_rss_mb=round(max_rss_bytes / (1024 * 1024), 1) if max_rss_bytes else None,
            olean_bytes=olean_bytes,
            src_bytes=src.stat().st_size,
        )
    finally:
        SC.release_slot(slot)


if __name__ == "__main__":
    args = sys.argv[1:]
    zm = "--zero-mathlib" in args
    args = [a for a in args if a != "--zero-mathlib"]
    if len(args) != 3:
        print("Usage: compile1.py [--zero-mathlib] <src.lean> <out.olean> <log.txt>")
        sys.exit(2)
    max_other = 20.0 if zm else 16.0
    res = compile_measured(args[0], args[1], args[2], zero_mathlib=zm, max_other_rss_gb=max_other)
    print(json.dumps(res))
    sys.exit(res["rc"])
