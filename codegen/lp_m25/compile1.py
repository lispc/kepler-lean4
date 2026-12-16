#!/usr/bin/env python3
"""5-slot guarded single-file Lean 4.32.2 compiler with /usr/bin/time -l metrics."""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LANE = Path(os.environ.get("LP_M25_WORK_DIR", str(HERE)))
sys.path.insert(0, str(REPO / "codegen" / "lib"))
import slot_compile as SC  # noqa: E402

POOL_LIB = str(LANE / "pool/lib")
CORE_POOL_LIB = str(LANE / "core_pool")
SRC_DIR = str(LANE / "src")


def compile_measured(
    src_path: str | Path,
    olean_out: str | Path | None,
    log_path: str | Path,
    *,
    zero_mathlib: bool = False,
    max_other_rss_gb: float = 20.0,
) -> dict:
    src = Path(src_path)
    out = Path(olean_out) if olean_out is not None else None
    log = Path(log_path)
    if out is not None:
        out.parent.mkdir(parents=True, exist_ok=True)
    log.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(f".olean.tmp.{os.getpid()}") if out is not None else None
    time_tmp = log.with_suffix(log.suffix + f".time.{os.getpid()}")

    env = os.environ.copy()
    if zero_mathlib:
        env["LEAN_PATH"] = CORE_POOL_LIB
    else:
        # Ensure pool/lib has any compiled core oleans too
        env["LEAN_PATH"] = SC.default_lean_path(REPO, POOL_LIB)

    slot = SC.acquire_slot(max_other_rss_gb=max_other_rss_gb, poll_sec=3.0)
    t0 = time.monotonic()
    try:
        cmd = [
            "/usr/bin/time", "-l",
            "nice", "-n", "19",
            SC.DEFAULT_LEAN_BIN,
            "--threads=1",
            "-R", SRC_DIR,
        ]
        if tmp is not None:
            cmd += ["-o", str(tmp)]
        cmd.append(str(src))
        with open(log, "wb") as lf, open(time_tmp, "wb") as tf:
            proc = subprocess.run(cmd, env=env, cwd=SRC_DIR, stdout=lf, stderr=tf)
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

        olean_bytes = 0
        if proc.returncode == 0 and tmp is not None and out is not None:
            shutil.move(str(tmp), str(out))
            olean_bytes = out.stat().st_size
            # If zero_mathlib, also clone into POOL_LIB so Sound modules see it!
            if zero_mathlib and str(out).startswith(CORE_POOL_LIB):
                rel = out.relative_to(CORE_POOL_LIB)
                dst = Path(POOL_LIB) / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(str(out), str(dst))
        elif tmp is not None:
            tmp.unlink(missing_ok=True)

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
    import json
    args = sys.argv[1:]
    zm = "--zero-mathlib" in args
    args = [a for a in args if a != "--zero-mathlib"]
    if len(args) not in (2, 3):
        print("Usage: compile1.py [--zero-mathlib] <src.lean> [out.olean] <log.txt>")
        sys.exit(2)
    if len(args) == 2:
        res = compile_measured(args[0], None, args[1], zero_mathlib=zm)
    else:
        res = compile_measured(args[0], args[1], args[2], zero_mathlib=zm)
    print(json.dumps(res))
    sys.exit(res["rc"])
