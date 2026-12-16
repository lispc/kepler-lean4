"""Unified 5-slot cooperative Lean 4.32.2 single-file compiler wrapper.

Enforces AGENTS.md §4 hard guards (relaxed to 5 slots on 2026-12-10):
- Global lean process count <= 5
- Global lean RSS <= 24 GB (configurable headroom via `max_other_rss_gb`)
- macOS `kern.memorystatus_vm_pressure_level` < 2
- Cooperative atomic slot lock `/tmp/lean_slot{1,2,3,4,5}.d` released on exit
- Orphan parent guard (`os.getppid() == 1` -> abort)
- Single-threaded `--threads=1` with `nice -n 19`, atomic `.olean` swap
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

def _resolve_default_lean_bin() -> str:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin:
        return env_bin
    elan_432 = Path.home() / ".elan/toolchains/leanprover--lean4---v4.32.2/bin/lean"
    if elan_432.is_file():
        return str(elan_432)
    return shutil.which("lean") or str(elan_432)


DEFAULT_LEAN_BIN = _resolve_default_lean_bin()
MAX_LEAN_PROCS = 5
SLOT_PATHS = [f"/tmp/lean_slot{i}.d" for i in range(1, MAX_LEAN_PROCS + 1)]


def default_lean_path(repo_root: str | os.PathLike[str], pool_lib: str | None = None) -> str:
    lean_dir = Path(repo_root) / "lean"
    main_lib = Path(pool_lib) if pool_lib else (lean_dir / ".lake/build/lib/lean")
    pkgs = [
        "mathlib",
        "batteries",
        "Qq",
        "aesop",
        "proofwidgets",
        "importGraph",
        "LeanSearchClient",
        "plausible",
    ]
    entries = [str(main_lib)] + [
        str(lean_dir / ".lake/packages" / pkg / ".lake/build/lib/lean") for pkg in pkgs
    ]
    return ":".join(entries)


def _sys_stats() -> tuple[int, int, float]:
    """Return (vm_pressure_level, lean_proc_count, total_lean_rss_gb)."""
    try:
        p = int(
            subprocess.check_output(
                ["sysctl", "-n", "kern.memorystatus_vm_pressure_level"], text=True
            ).strip()
        )
    except Exception:
        p = 0
    ps_out = subprocess.check_output(["ps", "-eo", "rss,comm"], text=True)
    cnt = 0
    rss_kb = 0
    for line in ps_out.splitlines()[1:]:
        parts = line.split(None, 1)
        if len(parts) == 2 and parts[1].strip().endswith("/lean"):
            cnt += 1
            rss_kb += int(parts[0])
    return p, cnt, rss_kb / (1024.0 * 1024.0)


def acquire_slot(max_other_rss_gb: float = 16.0, poll_sec: float = 5.0) -> str:
    """Block until guard passes and one of `/tmp/lean_slot{1..5}.d` is acquired."""
    while True:
        if os.getppid() == 1:
            raise RuntimeError("Parent process died (PPID=1); aborting to prevent orphan burn")
        pressure, cnt, rss_gb = _sys_stats()
        if pressure < 2 and cnt < MAX_LEAN_PROCS and rss_gb <= max_other_rss_gb:
            for sp in SLOT_PATHS:
                try:
                    os.mkdir(sp)
                    return sp
                except FileExistsError:
                    continue
        time.sleep(poll_sec)


def release_slot(slot_path: str | None) -> None:
    if slot_path and os.path.isdir(slot_path):
        try:
            os.rmdir(slot_path)
        except OSError:
            pass


def compile_single_lean(
    src_path: str | os.PathLike[str],
    olean_out: str | os.PathLike[str],
    *,
    repo_root: str | os.PathLike[str],
    pool_lib: str | None = None,
    lean_bin: str = DEFAULT_LEAN_BIN,
    max_other_rss_gb: float = 16.0,
    log_path: str | os.PathLike[str] | None = None,
) -> tuple[int, float]:
    """Compile one `.lean` file into `olean_out` under the 5-slot guard."""
    out = Path(olean_out)
    out.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(f".olean.tmp.{os.getpid()}")
    env = os.environ.copy()
    env["LEAN_PATH"] = default_lean_path(repo_root, pool_lib)

    slot = acquire_slot(max_other_rss_gb=max_other_rss_gb)
    t0 = time.monotonic()
    try:
        cmd = ["nice", "-n", "19", lean_bin, "--threads=1", "-o", str(tmp), str(src_path)]
        if log_path is not None:
            Path(log_path).parent.mkdir(parents=True, exist_ok=True)
            with open(log_path, "wb") as lf:
                proc = subprocess.run(cmd, env=env, stdout=lf, stderr=subprocess.STDOUT)
        else:
            proc = subprocess.run(cmd, env=env)
        elapsed = time.monotonic() - t0
        if proc.returncode == 0:
            shutil.move(str(tmp), str(out))
        else:
            tmp.unlink(missing_ok=True)
        return proc.returncode, elapsed
    finally:
        release_slot(slot)
