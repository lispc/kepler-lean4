#!/usr/bin/env python3
"""Self-contained zero-Mathlib FlatCore (Flat56) certificate emitter for ALL FOUR
5-gon & 6-gon `JEJTVGB` contracts (`std5`, `pent_diag`, `pent_pro`, `std6`).

Generates gitignored shards under `lean/Kepler/Text/Local/PentHexDirect/Shards/`
and writes `codegen/penthex_direct/manifest_penthex_direct.sha256`.

Usage:
  python3 codegen/penthex_direct/emit_penthex_direct.py [--only <prefix>] [--verify]
"""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(REPO))

from codegen.lib import emit  # noqa: E402
from codegen.nli_lp_compact import emit_lp_compact as E  # noqa: E402

CODEGEN_DIR = Path(__file__).resolve().parent
_LEAN_SUBDIR = "lean" if (REPO / "lean").is_dir() else "src"
SHARD_DIR = REPO / _LEAN_SUBDIR / "Kepler" / "Text" / "Local" / "PentHexDirect" / "Shards"
MANIFEST_PATH = CODEGEN_DIR / "manifest_penthex_direct.sha256"

mk2, mkc, mks = E.mk2, E.mkc, E.mks


def ensure_dylib(dylib_override: str | None = None) -> Path:
    """Locate or build `liblp_k2t_emit.dylib` in a temp build dir (never tracked in git)."""
    if dylib_override:
        p = Path(dylib_override)
        if not p.is_file():
            raise FileNotFoundError(f"Specified dylib not found: {p}")
        return p

    c_emit = CODEGEN_DIR / "lp_k2t_emit.c"
    c_fast = CODEGEN_DIR / "lp_k2t_fast.c"
    src_hash = hashlib.sha256(c_emit.read_bytes() + c_fast.read_bytes()).hexdigest()[:16]
    out_dir = Path(tempfile.gettempdir()) / "penthex_direct_cbuild"
    out_dir.mkdir(parents=True, exist_ok=True)
    ext = ".dylib" if sys.platform == "darwin" else ".so"
    dylib = out_dir / f"liblp_k2t_emit_{src_hash}{ext}"
    if dylib.is_file():
        return dylib

    gmp_inc = []
    gmp_lib = []
    for prefix in ("/opt/homebrew", "/usr/local", "/opt/local"):
        if (Path(prefix) / "include" / "gmp.h").is_file():
            gmp_inc = [f"-I{prefix}/include"]
            gmp_lib = [f"-L{prefix}/lib"]
            break

    cmd = [
        "cc", "-O3", "-shared", "-fPIC",
        str(c_emit),
        f"-I{CODEGEN_DIR}",
        *gmp_inc, *gmp_lib,
        "-lgmp", "-lm",
        "-o", str(dylib),
    ]
    subprocess.run(cmd, check=True)
    return dylib


def compute_input_sha256() -> str:
    h = hashlib.sha256()
    for fname in ("emit_penthex_direct.py", "lp_k2t_fast.c", "lp_k2t_emit.c"):
        p = CODEGEN_DIR / fname
        h.update(fname.encode("utf-8") + b"\0" + p.read_bytes() + b"\0")
    return h.hexdigest()


# =============================================================================
# Python DAG builders (100% node-for-node identical to CertCore56.lean!)
# =============================================================================

def py_mk_lag_num1(c_dih: F):
    p0 = E.py_lp_prelude()
    bu = E.py_xrr_block(1, 2, 3, 24)
    bv = E.py_xrr_block(0, 2, 4, 31)
    bw = E.py_xrr_block(0, 1, 5, 38)
    br1 = E.py_rho_block(0, 45)
    br2 = E.py_rho_block(1, 48)
    br3 = E.py_rho_block(2, 51)
    be = [
        mkc(F(1, 2)), mkc(c_dih),
        mk2(4, 47, 54), mk2(2, 56, 55),
        mk2(4, 50, 54), mk2(3, 58, 55),
        mk2(4, 53, 54), mk2(3, 60, 55),
    ]
    body = [
        mkc(F(8)), mkc(F(16)),
        mk2(3, 63, 30), mk2(3, 62, 37), mk2(3, 62, 44),
        mk2(4, 64, 57), mk2(4, 65, 59), mk2(4, 66, 61),
        mk2(3, 67, 68), mk2(3, 70, 69), mk2(4, 30, 71),
        mk2(3, 37, 44), mk2(3, 59, 61), mk2(4, 73, 74), mk2(4, 75, 62),
        mk2(3, 72, 76), mk2(4, 77, 16),
    ]
    return p0 + bu + bv + bw + br1 + br2 + br3 + be + body


def py_mk_lag_num1_y5(c_dih: F):
    """Exact op-for-op match for `CertCore56.evPhLagNum1Y5Of` (`d/dy5` sign)."""
    p0 = E.py_lp_prelude()
    bu = E.py_xrr_block(1, 2, 3, 24)
    bv = E.py_xrr_block(0, 2, 4, 31)
    bw = E.py_xrr_block(0, 1, 5, 38)
    br0 = E.py_rho_block(0, 45)
    br1 = E.py_rho_block(1, 48)
    br2 = E.py_rho_block(2, 51)
    be = [
        mkc(F(1, 2)), mkc(c_dih),
        mk2(4, 47, 54), mk2(2, 56, 55),
        mk2(4, 50, 54), mk2(3, 58, 55),
        mk2(4, 53, 54), mk2(3, 60, 55),
    ]
    body = [
        mkc(F(8)), mkc(F(16)),
        mk2(3, 63, 37), mk2(3, 62, 44), mk2(3, 62, 30),
        mk2(4, 64, 59), mk2(4, 65, 61), mk2(4, 66, 57),
        mk2(3, 67, 68), mk2(3, 70, 69), mk2(4, 37, 71),
        mk2(3, 44, 30), mk2(3, 61, 57), mk2(4, 73, 74), mk2(4, 75, 62),
        mk2(3, 72, 76), mk2(4, 77, 16),
    ]
    return p0 + bu + bv + bw + br0 + br1 + br2 + be + body


def py_mk_lag_num1_y5_neg(c_dih: F):
    """Exact op-for-op match for `CertCore56.evPhLagNum1Y5NegOf` (`-d/dy5 > 0`)."""
    ns = py_mk_lag_num1_y5(c_dih)
    last = len(ns) - 1
    return ns + [mkc(F(0)), mk2(3, last + 1, last)]


def py_cf_dih_block(k: int, tag: int, base: int, idx_twoSqrtD: int):
    """Closed-form dihedral block using `OP_D4_CF = 22` (exact mirror of `FastJet3/4/5`)."""
    core = [
        mk2(22, k, 0),              # base+0 = d4_k
        mk2(3, 12, base),           # base+1 = -d4_k
        mk2(4, k, idx_twoSqrtD),    # base+2 = y_k * 2*sqrtD
        mk2(5, base + 2, 0),        # base+3 = inv(y_k * 2*sqrtD)
        mk2(4, base + 1, base + 3), # base+4 = t
    ]
    t = base + 4
    if tag == 0:
        return core + [mk2(11, t, 0), mk2(2, 17, base + 5)]
    if tag == 1:
        return core + [
            mk2(2, t, 13), mk2(3, 13, t), mk2(5, base + 6, 0),
            mk2(4, base + 5, base + 7), mk2(11, base + 8, 0), mk2(2, 18, base + 9),
        ]
    return core + [
        mk2(3, t, 13), mk2(2, t, 13), mk2(5, base + 6, 0),
        mk2(4, base + 5, base + 7), mk2(11, base + 8, 0), mk2(4, 18, 15), mk2(2, base + 10, base + 9),
    ]


def py_mk_lag_taum_cf(c_dih: F, r1: F, c0: F, sig: int):
    """Closed-form `FastJet3/4/5` Lagrange evaluator (`OP_DELTA_CF=20`, `OP_EULERA2_CF=21`, `OP_D4_CF=22`)."""
    t0, t1, t2 = sig % 4, (sig // 4) % 4, (sig // 16) % 4
    p0 = E.py_lp_prelude()
    bCore = [
        mk2(20, 0, 0), mks(24), mk2(4, 25, 14),
        mk2(21, 0, 0), mk2(5, 27, 0), mk2(4, 25, 28), mk2(11, 29, 0), mk2(4, 30, 14),
    ]
    b0 = 32
    d0 = py_cf_dih_block(0, t0, b0, 26); idx0 = b0 + len(d0) - 1
    b1 = b0 + len(d0)
    d1 = py_cf_dih_block(1, t1, b1, 26); idx1 = b1 + len(d1) - 1
    b2 = b1 + len(d1)
    d2 = py_cf_dih_block(2, t2, b2, 26); idx2 = b2 + len(d2) - 1
    b = b2 + len(d2)
    bTail = [
        mkc(F(1, 2)), mkc(c_dih), mk2(3, b, b+1), mk2(4, b+1, 14),
        mk2(3, 0, 14), mk2(4, b+4, 22), mk2(4, b+5, b), mk2(2, b+6, b+3),
        mk2(3, 1, 14), mk2(4, b+8, 22), mk2(4, b+9, b),
        mk2(3, 2, 14), mk2(4, b+11, 22), mk2(4, b+12, b),
        mk2(4, 31, b+2), mk2(4, idx0, b+7), mk2(4, idx1, b+10), mk2(4, idx2, b+13),
        mk2(2, b+15, b+16), mk2(2, b+18, b+17), mk2(2, b+14, b+19),
        mk2(4, 20, b), mk2(4, 19, b+1), mk2(3, b+20, b+21), mk2(3, b+23, b+22),
        mkc(c0), mk2(2, b+24, b+25),
        mk2(4, 0, 14), mk2(2, 1, 2), mk2(3, b+27, b+28), mkc(r1), mk2(4, b+29, b+30),
        mk2(2, b+26, b+31),
    ]
    return p0 + bCore + d0 + d1 + d2 + bTail


def py_mk_euler_taum_cf(c0: F, cy: list[F], sig: int):
    """Closed-form `FastJet3/4/5` Euler taum evaluator (`1AEar`, `1AMid*`, `5T1_Mid`)."""
    t0, t1, t2 = sig % 4, (sig // 4) % 4, (sig // 16) % 4
    p0 = E.py_lp_prelude()
    bCore = [
        mk2(20, 0, 0), mks(24), mk2(4, 25, 14),
        mk2(21, 0, 0), mk2(5, 27, 0), mk2(4, 25, 28), mk2(11, 29, 0), mk2(4, 30, 14),
    ]
    b0 = 32
    d0 = py_cf_dih_block(0, t0, b0, 26); idx0 = b0 + len(d0) - 1
    b1 = b0 + len(d0)
    d1 = py_cf_dih_block(1, t1, b1, 26); idx1 = b1 + len(d1) - 1
    b2 = b1 + len(d1)
    d2 = py_cf_dih_block(2, t2, b2, 26); idx2 = b2 + len(d2) - 1
    b = b2 + len(d2)
    bTail = [
        mk2(3, 0, 14), mk2(4, b, 22),
        mk2(3, 1, 14), mk2(4, b+2, 22),
        mk2(3, 2, 14), mk2(4, b+4, 22),
        mk2(4, idx0, b+1), mk2(4, idx1, b+3), mk2(4, idx2, b+5),
        mk2(2, b+6, b+7), mk2(2, b+9, b+8), mk2(2, 31, b+10),
        mk2(3, b+11, 20),
        mkc(c0), mk2(2, b+12, b+13),
    ]
    cur = b + 14
    for i in range(6):
        if cy[i] != 0:
            bTail.extend([mkc(cy[i]), mk2(4, cur + 1, i), mk2(2, cur, cur + 2)])
            cur += 3
    return p0 + bCore + d0 + d1 + d2 + bTail


def py_mk_lin3d_ear_sol(
    d3_0: F, s3_0: F, s3_1: F,
    c0: F, cy0: F, cy1: F, cy2: F, c3: F, sig: int,
):
    """Exact `sol`-factored 3D ear taum DAG (`5T1_Ear`, `6T1_Ear`, matches `FastJet3.evPh3EarSol`)."""
    t0, t1, t2 = sig % 4, (sig // 4) % 4, (sig // 16) % 4
    pre = py_lin3d_delta_prefix(d3_0, s3_0, s3_1, F(2), F(0), F(2), F(0))
    bS = [
        mks(65),
        mk2(2, 45, 6),
        mk2(2, 32, 38),
        mk2(2, 68, 44),
        mk2(2, 67, 69),
        mk2(4, 66, 14),
    ]
    b0 = 72
    d0 = py_lin3d_dih_block(0, t0, b0); idx0 = b0 + len(d0) - 1
    b1 = b0 + len(d0)
    d1 = py_lin3d_dih_block(1, t1, b1); idx1 = b1 + len(d1) - 1
    b2 = b1 + len(d1)
    d2 = py_lin3d_dih_block(2, t2, b2); idx2 = b2 + len(d2) - 1
    bs = b2 + len(d2)
    bSol = [
        mk2(4, 1, 2), mk2(4, 0, bs), mk2(4, bs + 1, 14),
        mk2(4, 0, 46), mk2(4, 1, 50), mk2(2, bs + 3, bs + 4),
        mk2(4, 2, 54), mk2(2, bs + 5, bs + 6), mk2(2, bs + 2, bs + 7),
        mk2(5, bs + 8, 0), mk2(4, 66, bs + 9), mk2(11, bs + 10, 0), mk2(4, bs + 11, 14),
    ]
    br = bs + len(bSol)
    r0 = E.py_rho_block(0, br);     ir0 = br + 2
    r1 = E.py_rho_block(1, br + 3); ir1 = br + 5
    r2 = E.py_rho_block(2, br + 6); ir2 = br + 8
    bt = br + 9
    bTail = [
        mk2(3, ir0, 13), mk2(3, ir1, 13), mk2(3, ir2, 13),
        mk2(4, bt, idx0), mk2(4, bt + 1, idx1), mk2(4, bt + 2, idx2),
        mk2(2, bt + 3, bt + 4), mk2(2, bt + 6, bt + 5),
        mk2(2, bs + 12, bt + 7),
        mk2(3, bt + 8, 20),
        mkc(c0), mk2(2, bt + 9, bt + 10),
        mkc(cy0), mk2(4, bt + 12, 0), mk2(2, bt + 11, bt + 13),
        mkc(cy1), mk2(4, bt + 15, 1), mk2(2, bt + 14, bt + 16),
        mkc(cy2), mk2(4, bt + 18, 2), mk2(2, bt + 17, bt + 19),
        mkc(c3), mk2(4, bt + 21, 31), mk2(2, bt + 20, bt + 22),
    ]
    return pre + bS + d0 + d1 + d2 + bSol + r0 + r1 + r2 + bTail


def py_mk_lag_taum(c_dih: F, r1: F, c0: F, sig: int):
    t0, t1, t2 = sig % 4, (sig // 4) % 4, (sig // 16) % 4
    p0 = E.py_lp_prelude()
    bd = E.py_lp_delta_block(24)
    bSol = [
        mk2(4, 1, 2), mk2(4, 0, 51), mk2(4, 52, 14),
        mk2(4, 0, 25), mk2(4, 1, 29), mk2(2, 54, 55),
        mk2(4, 2, 33), mk2(2, 56, 57), mk2(2, 53, 58),
        mk2(5, 59, 0), mk2(4, 45, 60), mk2(11, 61, 0), mk2(4, 62, 14),
    ]
    b0 = 64
    d0 = E.py_lp_dih_block(0, t0, b0); idx0 = b0 + len(d0) - 1
    b1 = b0 + len(d0)
    d1 = E.py_lp_dih_block(1, t1, b1); idx1 = b1 + len(d1) - 1
    b2 = b1 + len(d1)
    d2 = E.py_lp_dih_block(2, t2, b2); idx2 = b2 + len(d2) - 1
    b = b2 + len(d2)
    bTail = [
        mkc(F(1, 2)), mkc(c_dih), mk2(3, b, b+1), mk2(4, b+1, 14),
        mk2(3, 0, 14), mk2(4, b+4, 22), mk2(4, b+5, b), mk2(2, b+6, b+3),
        mk2(3, 1, 14), mk2(4, b+8, 22), mk2(4, b+9, b),
        mk2(3, 2, 14), mk2(4, b+11, 22), mk2(4, b+12, b),
        mk2(4, 63, b+2), mk2(4, idx0, b+7), mk2(4, idx1, b+10), mk2(4, idx2, b+13),
        mk2(2, b+15, b+16), mk2(2, b+18, b+17), mk2(2, b+14, b+19),
        mk2(4, 20, b), mk2(4, 19, b+1), mk2(3, b+20, b+21), mk2(3, b+23, b+22),
        mkc(c0), mk2(2, b+24, b+25),
        mk2(4, 0, 14), mk2(2, 1, 2), mk2(3, b+27, b+28), mkc(r1), mk2(4, b+29, b+30),
        mk2(2, b+26, b+31),
    ]
    return p0 + bd + bSol + d0 + d1 + d2 + bTail


def py_mk_linear56(c0: F, c1: F, c2: F, c3: F, c4: F, c5: F, c6: F):
    return [
        mk2(1, 0, 0), mk2(1, 1, 0), mk2(1, 2, 0), mk2(1, 3, 0), mk2(1, 4, 0), mk2(1, 5, 0),
        mkc(c0),
        mkc(c1), mk2(4, 7, 0), mk2(2, 6, 8),
        mkc(c2), mk2(4, 10, 1), mk2(2, 9, 11),
        mkc(c3), mk2(4, 13, 2), mk2(2, 12, 14),
        mkc(c4), mk2(4, 16, 3), mk2(2, 15, 17),
        mkc(c5), mk2(4, 19, 4), mk2(2, 18, 20),
        mkc(c6), mk2(4, 22, 5), mk2(2, 21, 23),
    ]


def py_mk_dih_ratio_poly(r_sq: F):
    """Exact op-for-op match for `CertCore56.evPhDihRatioPolyOf` (using `evalPhDeltaDirect56K`)."""
    p0 = E.py_lp_prelude()
    body = [
        mk2(2, 7, 8), mk2(3, 24, 9),                                    # 24, 25 = a1
        mk2(2, 6, 8), mk2(3, 26, 10),                                   # 26, 27 = a2
        mk2(2, 6, 7), mk2(3, 28, 11),                                   # 28, 29 = a3
        mk2(4, 25, 25), mk2(4, 6, 30),                                  # 30, 31 = xa1
        mk2(4, 27, 27), mk2(4, 7, 32),                                  # 32, 33 = xa2
        mk2(4, 29, 29), mk2(4, 8, 34),                                  # 34, 35 = xa3
        mk2(4, 6, 16), mk2(4, 7, 8), mk2(4, 36, 37),                    # 36, 37, 38 = t4x
        mk2(4, 25, 27), mk2(4, 39, 29),                                 # 39, 40 = ta123
        mk2(2, 38, 40), mk2(2, 31, 33), mk2(2, 42, 35), mk2(3, 41, 43), # 44 = delta
        mk2(2, 6, 7), mk2(2, 45, 8), mk2(2, 9, 10), mk2(2, 47, 11), mk2(2, 46, 48), # 49 = S
        mk2(3, 10, 8), mk2(3, 7, 11), mk2(4, 50, 51),                   # 52 = (x4-x2)*(x1-x5)
        mkc(F(2)), mk2(4, 6, 53), mk2(3, 49, 54),                       # 55 = S - 2*x0
        mkc(F(3)), mk2(4, 9, 56), mk2(3, 55, 57),                       # 58 = S - 2*x0 - 3*x3
        mk2(4, 6, 58), mk2(2, 52, 59),                                  # 60 = d4
        mk2(4, 60, 60),                                                 # 61 = d4^2
        mkc(4 * r_sq), mk2(4, 6, 44), mk2(4, 63, 62),                   # 64 = (x0*delta)*(4*r_sq)
        mk2(3, 61, 64),
    ]
    return p0 + body


def py_lin3d_delta_prefix(d3_0: F, s3_0: F, s3_1: F, d4_0: F, s4: F, d5_0: F, s5: F):
    p0 = E.py_lp_prelude()
    bSides = [
        mkc(d3_0), mkc(s3_0), mk2(4, 25, 0), mk2(2, 24, 26),
        mkc(s3_1), mk2(2, 1, 2), mk2(4, 28, 29), mk2(2, 27, 30), mk2(4, 31, 31),
        mkc(d4_0), mkc(s4), mk2(2, 0, 2), mk2(4, 34, 35), mk2(2, 33, 36), mk2(4, 37, 37),
        mkc(d5_0), mkc(s5), mk2(2, 0, 1), mk2(4, 40, 41), mk2(2, 39, 42), mk2(4, 43, 43),
    ]
    bDelta = [
        mk2(2, 7, 8), mk2(3, 45, 32), mk2(4, 46, 46), mk2(4, 6, 47),
        mk2(2, 6, 8), mk2(3, 49, 38), mk2(4, 50, 50), mk2(4, 7, 51),
        mk2(2, 6, 7), mk2(3, 53, 44), mk2(4, 54, 54), mk2(4, 8, 55),
        mk2(4, 6, 16), mk2(4, 7, 8), mk2(4, 57, 58),
        mk2(4, 46, 50), mk2(4, 60, 54), mk2(2, 59, 61),
        mk2(2, 48, 52), mk2(2, 63, 56),
        mk2(3, 62, 64),
    ]
    return p0 + bSides + bDelta


def py_mk_lin3d_delta(d3_0: F, s3_0: F, s3_1: F, d4_0: F, s4: F, d5_0: F, s5: F, c_thr: F, neg: bool):
    pre = py_lin3d_delta_prefix(d3_0, s3_0, s3_1, d4_0, s4, d5_0, s5)
    return pre + [mkc(c_thr), mk2(3, 66, 65) if neg else mk2(3, 65, 66)]


def py_lin3d_dih_block(k: int, tag: int, base: int):
    perms = [
        (0, 6, 7, 8, 32, 38, 44),
        (1, 7, 8, 6, 38, 44, 32),
        (2, 8, 6, 7, 44, 32, 38),
    ]
    yIdx, x1, x2, x3, x4, x5, x6 = perms[k]
    core = [
        mk2(3, x5, x3),
        mk2(3, x2, x6),
        mk2(4, base, base+1),
        mk2(4, x1, 14),
        mk2(3, 70, base+3),
        mk2(4, x4, 15),
        mk2(3, base+4, base+5),
        mk2(4, x1, base+6),
        mk2(2, base+2, base+7),
        mk2(3, 12, base+8),
        mk2(4, yIdx, 71),
        mk2(5, base+10, 0),
        mk2(4, base+9, base+11),
    ]
    if tag == 0:
        tail = [mk2(11, base+12, 0), mk2(2, 17, base+13)]
    elif tag == 1:
        tail = [
            mk2(2, base+12, 13), mk2(3, 13, base+12), mk2(5, base+14, 0),
            mk2(4, base+13, base+15), mk2(11, base+16, 0), mk2(2, 18, base+17),
        ]
    else:
        tail = [
            mk2(3, base+12, 13), mk2(2, base+12, 13), mk2(5, base+14, 0),
            mk2(4, base+13, base+15), mk2(11, base+16, 0), mk2(4, 15, 18),
            mk2(2, base+18, base+17),
        ]
    return core + tail


def py_mk_lin3d_direct_taum(
    d3_0: F, s3_0: F, s3_1: F, d4_0: F, s4: F, d5_0: F, s5: F,
    c0: F, cy0: F, cy1: F, cy2: F, c3: F, sig: int,
):
    t0, t1, t2 = sig % 4, (sig // 4) % 4, (sig // 16) % 4
    pre = py_lin3d_delta_prefix(d3_0, s3_0, s3_1, d4_0, s4, d5_0, s5)
    bS = [
        mks(65),
        mk2(2, 45, 6),
        mk2(2, 32, 38),
        mk2(2, 68, 44),
        mk2(2, 67, 69),
        mk2(4, 66, 14),
    ]
    b0 = 72
    d0 = py_lin3d_dih_block(0, t0, b0); idx0 = b0 + len(d0) - 1
    b1 = b0 + len(d0)
    d1 = py_lin3d_dih_block(1, t1, b1); idx1 = b1 + len(d1) - 1
    b2 = b1 + len(d1)
    d2 = py_lin3d_dih_block(2, t2, b2); idx2 = b2 + len(d2) - 1
    br = b2 + len(d2)
    r0 = E.py_rho_block(0, br);     ir0 = br + 2
    r1 = E.py_rho_block(1, br+3);   ir1 = br + 5
    r2 = E.py_rho_block(2, br+6);   ir2 = br + 8
    bt = br + 9
    bTail = [
        mk2(4, ir0, idx0), mk2(4, ir1, idx1), mk2(4, ir2, idx2),
        mk2(2, bt, bt+1), mk2(2, bt+3, bt+2),
        mk2(2, 19, 20), mk2(3, bt+4, bt+5),
        mkc(c0), mk2(2, bt+6, bt+7),
        mkc(cy0), mk2(4, bt+9, 0), mk2(2, bt+8, bt+10),
        mkc(cy1), mk2(4, bt+12, 1), mk2(2, bt+11, bt+13),
        mkc(cy2), mk2(4, bt+15, 2), mk2(2, bt+14, bt+16),
        mkc(c3), mk2(4, bt+18, 31), mk2(2, bt+17, bt+19),
    ]
    return pre + bS + d0 + d1 + d2 + r0 + r1 + r2 + bTail


# =============================================================================
# Tree builders (single-DAG with monoPin/concaveSplit + multi-DAG disjunctive)
# =============================================================================

def tree_eval_count(node: dict) -> int:
    k = node["kind"]
    if k in ("k2t", "quad", "dualChol", "disj"):
        return 1
    if k == "symPrune":
        return 0
    if k == "monoPin":
        return 1 + tree_eval_count(node["child"])
    if k == "concaveSplit":
        return 1 + tree_eval_count(node["lo"]) + tree_eval_count(node["hi"])
    if k == "bisect":
        return tree_eval_count(node["l"]) + tree_eval_count(node["r"])
    raise ValueError(k)


def tree_leaf_stats(node: dict) -> dict[str, int]:
    st = {"k2t": 0, "quad": 0, "dualChol": 0, "monoPin": 0, "concaveSplit": 0, "symPrune": 0, "bisect": 0}
    def walk(n):
        k = n["kind"]
        st[k] = st.get(k, 0) + 1
        if k == "disj":
            st["disj"] = st.get("disj", 0) - 0
            walk_leaf(n["leaf"])
        elif k == "monoPin":
            walk(n["child"])
        elif k == "concaveSplit":
            walk(n["lo"]); walk(n["hi"])
        elif k == "bisect":
            walk(n["l"]); walk(n["r"])
    def walk_leaf(lf):
        st[lf["kind"]] = st.get(lf["kind"], 0) + 1
    walk(node)
    return st


_SQRT_SCALE = 1 << 20  # 1048576: tight single-word outward-rounded sqrt hints


def shrink_sqrts(sqrts: list[F]) -> list[F]:
    if len(sqrts) != 4:
        return sqrts
    out: list[F] = []
    for idx, q in enumerate(sqrts):
        if q.denominator <= _SQRT_SCALE:
            out.append(q)
        elif idx in (0, 2):
            out.append(F((q.numerator * _SQRT_SCALE) // q.denominator, _SQRT_SCALE))
        else:
            out.append(F(-((-q.numerator * _SQRT_SCALE) // q.denominator), _SQRT_SCALE))
    return out


def format_tree(node: dict, indent: int = 2, direct: bool = False) -> str:
    pad = " " * indent
    k = node["kind"]
    if k == "k2t":
        sq = shrink_sqrts(node["sqrts"]) if direct else node["sqrts"]
        return f"{pad}.k2t {node['tags']} {E.qr_list_lit(sq)}"
    if k == "quad":
        sq = shrink_sqrts(node["sqrts"]) if direct else node["sqrts"]
        return f"{pad}.quad {node['tags']} {E.qr_list_lit(sq)}"
    if k == "dualChol":
        sq = shrink_sqrts(node["sqrts"]) if direct else node["sqrts"]
        lam_s = "vec6Nat " + " ".join(str(int(v)) for v in node["lam"])
        return f"{pad}.dualChol {node['tags']} {E.qr_list_lit(sq)} ({lam_s})"
    if k == "disj":
        sub = format_tree(node["leaf"], 0, direct=direct)
        return f"{pad}.disj {node['dagIdx']} ({sub})"
    if k == "symPrune":
        return f"{pad}.symPrune {node['a']} {node['b']}"
    if k == "monoPin":
        th = "true" if node["toHi"] else "false"
        sq = shrink_sqrts(node["sqrts"]) if direct else node["sqrts"]
        ch = format_tree(node["child"], indent + 1, direct=direct)
        return f"{pad}.monoPin {node['dim']} {th} {node['tags']} {E.qr_list_lit(sq)} (\n{ch})"
    if k == "concaveSplit":
        sq = shrink_sqrts(node["sqrts"]) if direct else node["sqrts"]
        lo_s = format_tree(node["lo"], indent + 1, direct=direct)
        hi_s = format_tree(node["hi"], indent + 1, direct=direct)
        return (
            f"{pad}.concaveSplit {node['dim']} {node['tags']} {E.qr_list_lit(sq)} (\n"
            f"{lo_s}) (\n{hi_s})"
        )
    if k == "bisect":
        l_s = format_tree(node["l"], indent + 1, direct=direct)
        r_s = format_tree(node["r"], indent + 1, direct=direct)
        return f"{pad}.bisect {node['dim']} {E.qr_lit(node['cut'])} (\n{l_s}) (\n{r_s})"
    raise ValueError(k)


def bind_chol_api(lib) -> None:
    if hasattr(lib, "_chol_bound"):
        return
    str_arr6 = ctypes.POINTER(ctypes.c_char_p)
    dbl_ptr = ctypes.POINTER(ctypes.c_double)
    int_ptr = ctypes.POINTER(ctypes.c_int)
    u64_ptr = ctypes.POINTER(ctypes.c_uint64)
    lib.lp_eval_ybox_emit_chol.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p,
        str_arr6, str_arr6, str_arr6, str_arr6,
        dbl_ptr, int_ptr, dbl_ptr,
        int_ptr, dbl_ptr, dbl_ptr,
        u64_ptr,
        int_ptr, int_ptr,
        dbl_ptr, dbl_ptr,
        dbl_ptr, dbl_ptr,
        ctypes.c_char_p, ctypes.c_int, int_ptr,
        int_ptr,
    ]
    lib.lp_eval_ybox_emit_chol.restype = ctypes.c_int
    lib._chol_bound = True


def eval_emit_box_chol(lib, ws, dag, box, max_sqrts: int = 2, want_chol: bool = True) -> dict:
    bind_chol_api(lib)
    ln = (ctypes.c_char_p * 6)(*[str(a.numerator).encode() for a, _ in box])
    ld = (ctypes.c_char_p * 6)(*[str(a.denominator).encode() for a, _ in box])
    hn = (ctypes.c_char_p * 6)(*[str(b.numerator).encode() for _, b in box])
    hd = (ctypes.c_char_p * 6)(*[str(b.denominator).encode() for _, b in box])
    slack = ctypes.c_double(0.0)
    quad_ok = ctypes.c_int(0)
    quad_m = ctypes.c_double(0.0)
    chol_ok = ctypes.c_int(0)
    chol_m = ctypes.c_double(0.0)
    sdp_lb = ctypes.c_double(0.0)
    lam6 = (ctypes.c_uint64 * 6)()
    mmask = ctypes.c_int(0)
    cmask = ctypes.c_int(0)
    g_lo = (ctypes.c_double * 6)()
    g_hi = (ctypes.c_double * 6)()
    e_lo = (ctypes.c_double * 21)()
    e_hi = (ctypes.c_double * 21)()
    sqrt_buf = ctypes.create_string_buffer(max(1, max_sqrts) * 4 * 64)
    n_sqrts = ctypes.c_int(0)
    fail_node = ctypes.c_int(-1)
    rc = lib.lp_eval_ybox_emit_chol(
        ws, dag, ln, ld, hn, hd,
        ctypes.byref(slack), ctypes.byref(quad_ok), ctypes.byref(quad_m),
        ctypes.byref(chol_ok) if want_chol else None,
        ctypes.byref(chol_m) if want_chol else None,
        ctypes.byref(sdp_lb) if want_chol else None,
        lam6 if want_chol else None,
        ctypes.byref(mmask), ctypes.byref(cmask),
        g_lo, g_hi, e_lo, e_hi,
        sqrt_buf, max_sqrts, ctypes.byref(n_sqrts), ctypes.byref(fail_node),
    )
    sqrts: list[F] = []
    if rc > 0:
        for s_idx in range(n_sqrts.value):
            for c in range(4):
                off = (s_idx * 4 + c) * 64
                raw = sqrt_buf.raw[off:off + 64].split(b"\x00", 1)[0].decode("ascii")
                sqrts.append(F(int(raw), E.SCALE_SQRT))
    return {
        "rc": rc,
        "slack": slack.value,
        "quad_ok": quad_ok.value,
        "quad_m": quad_m.value,
        "chol_ok": chol_ok.value,
        "chol_m": chol_m.value,
        "sdp_lb": sdp_lb.value,
        "lam": [int(v) for v in lam6],
        "mmask": mmask.value,
        "cmask": cmask.value,
        "g_lo": list(g_lo),
        "g_hi": list(g_hi),
        "e_lo": list(e_lo),
        "e_hi": list(e_hi),
        "sqrts": sqrts,
        "fail_node": fail_node.value,
    }


def _round_cut_clean(lo_k: F, hi_k: F, raw_cut: F) -> F:
    """Snap cut to a compact denominator (<= 1000 * 2^k) strictly inside (lo_k, hi_k)."""
    if raw_cut.denominator <= 512:
        return raw_cut
    w = hi_k - lo_k
    for den in (200, 256, 512, 1024, 2048, 4096, 16384):
        if F(1, den) < w / 8:
            cand = F(round(float(raw_cut) * den), den)
            if lo_k < cand < hi_k:
                return cand
    return raw_cut


_LEAF_MARGIN_EPS = 1e-12
_LEAF_COST = {"k2t": 0.1100, "quad": 0.1272, "dualChol": 0.1467}


def build_opt_lp_tree(
    lib, ws, pool, root_box, sym_pairs,
    *,
    valid_tags: list[int] | None = None,
    use_chol: bool = True,
    use_strong: bool = True,
    ratios: tuple[F, ...] = (F(3, 8), F(1, 2), F(5, 8)),
    power: float = 0.35,
    two_ply_k: int = 4,
    two_ply_gap: float = 0.06,
    max_leaves: int = 12000,
    sym_align: bool = True,
):
    stats = {"leaves": 0, "k2t": 0, "quad": 0, "dualChol": 0, "monoPin": 0, "concaveSplit": 0, "bisect": 0, "symPrune": 0}
    vt = valid_tags or []

    def closes(r: dict) -> str | None:
        if r["rc"] == 2 and r["slack"] > _LEAF_MARGIN_EPS:
            return "k2t"
        if r["rc"] == 1 and r["quad_ok"] == 1 and r["quad_m"] > _LEAF_MARGIN_EPS:
            return "quad"
        if use_chol and r["rc"] == 1 and r["chol_ok"] == 1 and r["chol_m"] > _LEAF_MARGIN_EPS:
            return "dualChol"
        return None

    def eval_best(box, try_all: bool):
        tag = pool.chooser_fn(box)
        res = eval_emit_box_chol(lib, ws, pool.get(tag), box, want_chol=use_chol)
        if res["rc"] == 0 and tag != 0:
            tag = 0
            res = eval_emit_box_chol(lib, ws, pool.get(0), box, want_chol=use_chol)
        if not try_all or not vt:
            return tag, res
        ck0 = closes(res)
        if ck0 == "k2t":
            return tag, res
        best_t, best_r, best_ck = tag, res, ck0
        for t2 in vt:
            if t2 == tag:
                continue
            r2 = eval_emit_box_chol(lib, ws, pool.get(t2), box, want_chol=use_chol)
            ck2 = closes(r2)
            if ck2 == "k2t":
                return t2, r2
            if ck2 is not None:
                if best_ck is None or _LEAF_COST[ck2] < _LEAF_COST[best_ck]:
                    best_t, best_r, best_ck = t2, r2, ck2
            elif best_ck is None and r2["rc"] == 1 and (best_r["rc"] == 0 or r2["sdp_lb"] > best_r["sdp_lb"]):
                best_t, best_r = t2, r2
        return best_t, best_r

    def leaf_score(bb, r, sp):
        for a, b in sp:
            if bb[b][1] < bb[a][0]:
                return ("sym", 0.0)
        ck = closes(r)
        if ck is not None:
            return (ck, 0.0)
        if r["rc"] == 0:
            return ("fail", -1e6)
        lb = r["sdp_lb"] if use_chol else max(r["slack"], r["quad_m"])
        return ("open", max(r["slack"], lb))

    def rec(box, depth, sp):
        for a, b in sp:
            if box[b][1] < box[a][0]:
                stats["symPrune"] += 1
                return {"kind": "symPrune", "a": a, "b": b}

        tag, res = eval_best(box, try_all=bool(vt))
        ck = closes(res)
        if ck is not None:
            stats["leaves"] += 1
            stats[ck] += 1
            if stats["leaves"] > max_leaves:
                raise RuntimeError(f"Exceeded max_leaves={max_leaves}")
            if ck == "dualChol":
                return {"kind": "dualChol", "tags": tag, "sqrts": res["sqrts"], "lam": res["lam"]}
            return {"kind": ck, "tags": tag, "sqrts": res["sqrts"]}

        rc = res["rc"]
        if rc == 1 and res["mmask"] != 0:
            best_k, best_to_hi, best_w = -1, False, -1.0
            for k in range(6):
                wk = float(box[k][1] - box[k][0])
                if wk <= 0:
                    continue
                if res["mmask"] & (1 << (2 * k)):
                    if wk > best_w:
                        best_w, best_k, best_to_hi = wk, k, False
                elif res["mmask"] & (1 << (2 * k + 1)):
                    if wk > best_w:
                        best_w, best_k, best_to_hi = wk, k, True
            if best_k >= 0:
                stats["monoPin"] += 1
                nb = list(box)
                v = box[best_k][1] if best_to_hi else box[best_k][0]
                nb[best_k] = (v, v)
                nsp = [p for p in sp if (p[0] != best_k if best_to_hi else p[1] != best_k)]
                return {
                    "kind": "monoPin", "dim": best_k, "toHi": best_to_hi,
                    "tags": tag, "sqrts": res["sqrts"], "child": rec(nb, depth + 1, nsp),
                }

        if rc == 1 and res["cmask"] != 0:
            best_c, best_w = -1, -1.0
            for k in range(6):
                wk = float(box[k][1] - box[k][0])
                if wk > 0 and (res["cmask"] & (1 << k)) and wk > best_w:
                    best_w, best_c = wk, k
            if best_c >= 0:
                stats["concaveSplit"] += 1
                blo = list(box); blo[best_c] = (box[best_c][0], box[best_c][0])
                bhi = list(box); bhi[best_c] = (box[best_c][1], box[best_c][1])
                lo_ch = rec(blo, depth + 1, [p for p in sp if p[1] != best_c])
                hi_ch = rec(bhi, depth + 1, [p for p in sp if p[0] != best_c])
                return {
                    "kind": "concaveSplit", "dim": best_c, "tags": tag,
                    "sqrts": res["sqrts"], "lo": lo_ch, "hi": hi_ch,
                }

        active = [k for k in range(6) if box[k][1] > box[k][0]]
        if not active or depth >= 45:
            raise RuntimeError(f"depth/dim fail at depth={depth}, box={box}, fail_node={res['fail_node']}")
        w = [0.5 * float(hi - lo) for lo, hi in box]
        max_w = max(w[k] for k in active)
        best_k = active[0]
        best_cut = _round_cut_clean(box[best_k][0], box[best_k][1], (box[best_k][0] + box[best_k][1]) / 2)

        if not use_strong or rc != 1:
            best_sc = -1.0
            for k in active:
                if rc == 1:
                    gk = max(abs(res["g_lo"][k]), abs(res["g_hi"][k]))
                    hc = sum(
                        max(abs(res["e_lo"][E.tri_idx(k, j)]), abs(res["e_hi"][E.tri_idx(k, j)])) * w[j]
                        for j in active
                    )
                    sc = gk * w[k] + 0.5 * w[k] * hc
                else:
                    sc = w[k]
                if sc > best_sc:
                    best_sc, best_k = sc, k
            best_cut = (box[best_k][0] + box[best_k][1]) / 2
        else:
            cands = [k for k in active if w[k] >= 0.45 * max_w] or active
            scored: list[tuple[float, int, F, list[tuple[F, F]], dict, list[tuple[F, F]], dict]] = []
            for k in cands:
                lo_k, hi_k = box[k]
                cand_cuts: list[tuple[F, bool]] = []
                seen: set[F] = set()
                for r in ratios:
                    c = _round_cut_clean(lo_k, hi_k, lo_k + (hi_k - lo_k) * r)
                    if lo_k < c < hi_k and c not in seen:
                        seen.add(c)
                        cand_cuts.append((c, r == F(1, 2)))
                if sym_align:
                    for a, b in sp:
                        for sc_pt in ((box[a][1],) if k == b else ()) + ((box[b][0],) if k == a else ()):
                            if lo_k < sc_pt < hi_k and sc_pt not in seen:
                                seen.add(sc_pt)
                                cand_cuts.append((sc_pt, True))
                for cut, is_mid in cand_cuts:
                    b1 = list(box); b1[k] = (lo_k, cut)
                    b2 = list(box); b2[k] = (cut, hi_k)
                    _, r1 = eval_best(b1, try_all=False)
                    _, r2 = eval_best(b2, try_all=False)
                    t1, v1 = leaf_score(b1, r1, sp)
                    t2, v2 = leaf_score(b2, r2, sp)
                    if t1 in ("sym", "k2t", "quad", "dualChol") and t2 in ("sym", "k2t", "quad", "dualChol"):
                        c_tot = (0.0 if t1 == "sym" else _LEAF_COST[t1]) + (0.0 if t2 == "sym" else _LEAF_COST[t2])
                        sc = 1e9 - c_tot
                    elif t1 == "fail" or t2 == "fail":
                        sc = -1e6 + min(v1, v2)
                    else:
                        g1 = 0.0 if t1 != "open" else max(0.0, -v1)
                        g2 = 0.0 if t2 != "open" else max(0.0, -v2)
                        sc = -(g1 ** power + g2 ** power) * (1.0 if is_mid else 1.01)
                    scored.append((sc, k, cut, b1, r1, b2, r2))
            scored.sort(key=lambda x: -x[0])
            best_sc, best_k, best_cut = scored[0][0], scored[0][1], scored[0][2]
            if two_ply_k > 0 and best_sc < 1e8 and res["sdp_lb"] > -two_ply_gap:
                def child_est(bb):
                    for a, b in sp:
                        if bb[b][1] < bb[a][0]:
                            return 0.0
                    act2 = [kk for kk in range(6) if bb[kk][1] > bb[kk][0]]
                    w2 = [0.5 * float(hh - ll) for ll, hh in bb]
                    mw2 = max(w2[kk] for kk in act2)
                    bc = 1e9
                    for k2 in [kk for kk in act2 if w2[kk] >= 0.45 * mw2]:
                        l2, h2 = bb[k2]
                        c2 = _round_cut_clean(l2, h2, (l2 + h2) / 2)
                        if not (l2 < c2 < h2):
                            continue
                        x1 = list(bb); x1[k2] = (l2, c2)
                        x2 = list(bb); x2[k2] = (c2, h2)
                        _, q1 = eval_best(x1, try_all=False)
                        _, q2 = eval_best(x2, try_all=False)
                        e1 = leaf_score(x1, q1, sp)
                        e2 = leaf_score(x2, q2, sp)
                        def ev(et):
                            if et[0] == "fail":
                                return 50.0
                            if et[0] != "open":
                                return 0.0
                            return max(0.0, -et[1]) ** power
                        val = ev(e1) + ev(e2)
                        if val < bc:
                            bc = val
                    return bc
                b2_sc = 1e18
                for item in scored[:two_ply_k]:
                    _, kk, cut_c, b1, r1, b2, r2 = item
                    t1_c, _ = leaf_score(b1, r1, sp)
                    t2_c, _ = leaf_score(b2, r2, sp)
                    v1_c = 0.0 if t1_c not in ("open", "fail") else (100.0 if t1_c == "fail" else child_est(b1))
                    v2_c = 0.0 if t2_c not in ("open", "fail") else (100.0 if t2_c == "fail" else child_est(b2))
                    val = v1_c + v2_c
                    if val < b2_sc:
                        b2_sc, best_k, best_cut = val, kk, cut_c

        stats["bisect"] += 1
        bL = list(box); bL[best_k] = (box[best_k][0], best_cut)
        bR = list(box); bR[best_k] = (best_cut, box[best_k][1])
        return {"kind": "bisect", "dim": best_k, "cut": best_cut, "l": rec(bL, depth + 1, sp), "r": rec(bR, depth + 1, sp)}

    tree = rec(root_box, 0, sym_pairs)
    return tree, stats


def build_disj_tree(
    lib, ws, pools: list, root_box, sym_pairs, max_leaves=4000,
    use_chol: bool = True, valid_tags_list: list[list[int]] | None = None,
    use_strong: bool = True, ratios: tuple[F, ...] = (F(3, 8), F(1, 2), F(5, 8)),
    power: float = 0.35, sym_align: bool = True,
):
    stats = {"leaves": 0, "evals": 0, "by_dag": [0] * len(pools), "symPrune": 0, "k2t": 0, "quad": 0, "dualChol": 0}

    def closes(r: dict) -> str | None:
        if r["rc"] == 2 and r["slack"] > _LEAF_MARGIN_EPS:
            return "k2t"
        if r["rc"] == 1 and r["quad_ok"] == 1 and r["quad_m"] > _LEAF_MARGIN_EPS:
            return "quad"
        if use_chol and r["rc"] == 1 and r["chol_ok"] == 1 and r["chol_m"] > _LEAF_MARGIN_EPS:
            return "dualChol"
        return None

    def eval_any(box):
        best_leaf = None
        best_ck = None
        best_lb = -1e30
        best_rc = 0
        res0 = None
        for idx, pool in enumerate(pools):
            tag = pool.chooser_fn(box)
            res = eval_emit_box_chol(lib, ws, pool.get(tag), box, want_chol=use_chol)
            if res["rc"] == 0 and tag != 0:
                tag = 0
                res = eval_emit_box_chol(lib, ws, pool.get(0), box, want_chol=use_chol)
            if idx == 0:
                res0 = res
            ck = closes(res)
            if ck == "k2t":
                return idx, tag, res, ck, res0, 0.0
            if ck is not None:
                if best_ck is None or _LEAF_COST[ck] < _LEAF_COST[best_ck]:
                    best_leaf = (idx, tag, res)
                    best_ck = ck
            elif best_ck is None and res["rc"] >= 1:
                lb = res["sdp_lb"] if use_chol else max(res["slack"], res["quad_m"])
                lb = max(res["slack"], lb)
                if best_rc == 0 or lb > best_lb:
                    best_rc = res["rc"]
                    best_lb = lb
        if best_ck is not None:
            idx, tag, res = best_leaf
            return idx, tag, res, best_ck, res0, 0.0
        return -1, -1, res0, None, res0, (best_lb if best_rc >= 1 else -1e6)

    def rec(box, depth, sp):
        for a, b in sp:
            if box[b][1] < box[a][0]:
                stats["symPrune"] += 1
                return {"kind": "symPrune", "a": a, "b": b}
        idx, tag, res, ck, res0, best_lb = eval_any(box)
        if ck is not None:
            stats["leaves"] += 1; stats["evals"] += 1; stats["by_dag"][idx] += 1; stats[ck] += 1
            if stats["leaves"] > max_leaves:
                raise RuntimeError(f"max_leaves {max_leaves}")
            if ck == "dualChol":
                return {"kind": "disj", "dagIdx": idx, "leaf": {"kind": "dualChol", "tags": tag, "sqrts": res["sqrts"], "lam": res["lam"]}}
            return {"kind": "disj", "dagIdx": idx, "leaf": {"kind": ck, "tags": tag, "sqrts": res["sqrts"]}}
        active = [k for k in range(6) if box[k][1] > box[k][0]]
        if not active or depth >= 45:
            raise RuntimeError(f"depth/dim fail at {box}")
        w = [0.5 * float(hi - lo) for lo, hi in box]
        max_w = max(w[k] for k in active)
        best_k = active[0]
        best_cut = _round_cut_clean(box[best_k][0], box[best_k][1], (box[best_k][0] + box[best_k][1]) / 2)
        if not use_strong or res0 is None or res0["rc"] == 0:
            best_sc = -1.0
            for k in active:
                if res0 is not None and res0["rc"] == 1:
                    gk = max(abs(res0["g_lo"][k]), abs(res0["g_hi"][k]))
                    hc = sum(
                        max(abs(res0["e_lo"][E.tri_idx(k, j)]), abs(res0["e_hi"][E.tri_idx(k, j)])) * w[j]
                        for j in active
                    )
                    sc = gk * w[k] + 0.5 * w[k] * hc
                else:
                    sc = w[k] * (1.5 if k >= 3 else 1.0)
                if sc > best_sc:
                    best_sc, best_k = sc, k
            best_cut = (box[best_k][0] + box[best_k][1]) / 2
        else:
            cands = [k for k in active if w[k] >= 0.45 * max_w] or active
            best_sc = -1e30
            def score_child(bb):
                for a, b in sp:
                    if bb[b][1] < bb[a][0]:
                        return ("sym", 0.0)
                _, _, _, ckc, _, lbc = eval_any(bb)
                if ckc is not None:
                    return (ckc, 0.0)
                if lbc <= -1e5:
                    return ("fail", lbc)
                return ("open", lbc)
            for k in cands:
                lo_k, hi_k = box[k]
                cand_cuts: list[tuple[F, bool]] = []
                seen: set[F] = set()
                for r in ratios:
                    c = _round_cut_clean(lo_k, hi_k, lo_k + (hi_k - lo_k) * r)
                    if lo_k < c < hi_k and c not in seen:
                        seen.add(c); cand_cuts.append((c, r == F(1, 2)))
                if sym_align:
                    for a, b in sp:
                        for sc_pt in ((box[a][1],) if k == b else ()) + ((box[b][0],) if k == a else ()):
                            if lo_k < sc_pt < hi_k and sc_pt not in seen:
                                seen.add(sc_pt); cand_cuts.append((sc_pt, True))
                for cut, is_mid in cand_cuts:
                    b1 = list(box); b1[k] = (lo_k, cut)
                    b2 = list(box); b2[k] = (cut, hi_k)
                    t1, v1 = score_child(b1)
                    t2, v2 = score_child(b2)
                    if t1 in ("sym", "k2t", "quad", "dualChol") and t2 in ("sym", "k2t", "quad", "dualChol"):
                        c_tot = (0.0 if t1 == "sym" else _LEAF_COST[t1]) + (0.0 if t2 == "sym" else _LEAF_COST[t2])
                        sc = 1e9 - c_tot
                    elif t1 == "fail" or t2 == "fail":
                        sc = -1e6 + min(v1, v2)
                    else:
                        g1 = 0.0 if t1 != "open" else max(0.0, -v1)
                        g2 = 0.0 if t2 != "open" else max(0.0, -v2)
                        sc = -(g1 ** power + g2 ** power) * (1.0 if is_mid else 1.01)
                    if sc > best_sc:
                        best_sc, best_k, best_cut = sc, k, cut
        bL = list(box); bL[best_k] = (box[best_k][0], best_cut)
        bR = list(box); bR[best_k] = (best_cut, box[best_k][1])
        return {"kind": "bisect", "dim": best_k, "cut": best_cut, "l": rec(bL, depth+1, sp), "r": rec(bR, depth+1, sp)}
    t = rec(root_box, 0, sym_pairs)
    return t, stats


# =============================================================================
# Lean emission helpers (codegen/lib/emit.py compliant!)
# =============================================================================

def mkQ_lit(f: F) -> str:
    return f"(mkQ ({f.numerator}) {f.denominator})" if f.numerator < 0 else f"(mkQ {f.numerator} {f.denominator})"


def sp_lit(sp: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in sp) + "]"


def _mode_chk_eq(mode: str, adapters_expr: str) -> tuple[str, str]:
    if mode == "direct":
        return f"checkPhTreeDirect {adapters_expr}", "checkPhTreeDirect"
    if mode == "j3":
        return f"checkPhTree3 {adapters_expr}", "checkPhTree3"
    if mode == "j4e":
        return f"checkPhTree4 false {adapters_expr}", "checkPhTree4"
    if mode == "j4p":
        return f"checkPhTree4 true {adapters_expr}", "checkPhTree4"
    if mode == "j5":
        return f"checkPhTree5 {adapters_expr}", "checkPhTree5"
    raise ValueError(f"Unknown mode: {mode}")


def _mode_import(mode: str) -> str:
    if mode == "direct":
        return "Kepler.Text.Local.PentHexDirect.CertCore56"
    if mode == "j3":
        return "Kepler.Text.Local.PentHexDirect.FastJet3"
    if mode in ("j4e", "j4p"):
        return "Kepler.Text.Local.PentHexDirect.FastJet4"
    if mode == "j5":
        return "Kepler.Text.Local.PentHexDirect.FastJet5"
    raise ValueError(f"Unknown mode: {mode}")


def emit_flat56_batched(
    prefix: str, adapters_expr: str, box_name: str, tree_name: str, thm_name: str,
    root_box: list[tuple[F, F]], tree: dict, sym_pairs: list[tuple[int, int]],
    max_batch_evals: int = 8,
    direct: bool = False,
    mode: str | None = None,
) -> str:
    decls: list[str] = []
    counter = [0]
    def fresh() -> int:
        i = counter[0]; counter[0] += 1; return i

    eff_mode = mode if mode is not None else ("direct" if direct else "flat")
    if eff_mode == "flat":
        chk_prefix, eq_prefix = f"checkLpTreeFlat56 {adapters_expr} none", "checkLpTreeFlat56"
        use_shrink = False
    else:
        chk_prefix, eq_prefix = _mode_chk_eq(eff_mode, adapters_expr)
        use_shrink = True

    def rec(cur_box: list[tuple[F, F]], node: dict, cur_sp: list[tuple[int, int]], is_root: bool):
        ev = tree_eval_count(node)
        sp_s = sp_lit(cur_sp)
        if ev <= max_batch_evals or node["kind"] in ("k2t", "quad", "dualChol", "disj", "symPrune"):
            idx = fresh()
            xname = box_name if is_root else f"{prefix}_x{idx}"
            tname = tree_name if is_root else f"{prefix}_t{idx}"
            hname = thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {E.box_lit(cur_box)}")
            decls.append(f"noncomputable def {tname} : LpTreeL2Plus :=\n{format_tree(node, direct=use_shrink)}")
            decls.append(
                f"{vis}theorem {hname} : {chk_prefix} {sp_s} {xname} {tname} = true := by decide +kernel"
            )
            return xname, tname, hname

        k = node["kind"]
        if k == "bisect":
            dim, cut = node["dim"], node["cut"]
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            xL, tL, hL = rec(bL, node["l"], cur_sp, False)
            xR, tR, hR = rec(bR, node["r"], cur_sp, False)
            idx = fresh()
            xname = box_name if is_root else f"{prefix}_x{idx}"
            tname = tree_name if is_root else f"{prefix}_t{idx}"
            hname = thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {E.box_lit(cur_box)}")
            decls.append(f"noncomputable def {tname} : LpTreeL2Plus := .bisect {dim} {E.qr_lit(cut)} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : {chk_prefix} {sp_s} {xname} {tname} = true :=\n"
                f"  {eq_prefix}_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname

        if k == "monoPin":
            dim, to_hi = node["dim"], node["toHi"]
            th = "true" if to_hi else "false"
            sq = shrink_sqrts(node["sqrts"]) if use_shrink else node["sqrts"]
            bC = list(cur_box)
            v = cur_box[dim][1] if to_hi else cur_box[dim][0]
            bC[dim] = (v, v)
            nxt_sp = [p for p in cur_sp if (p[0] != dim if to_hi else p[1] != dim)]
            xC, tC, hC = rec(bC, node["child"], nxt_sp, False)
            idx = fresh()
            xname = box_name if is_root else f"{prefix}_x{idx}"
            tname = tree_name if is_root else f"{prefix}_t{idx}"
            hname = thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {E.box_lit(cur_box)}")
            decls.append(
                f"noncomputable def {tname} : LpTreeL2Plus := "
                f".monoPin {dim} {th} {node['tags']} {E.qr_list_lit(sq)} {tC}"
            )
            decls.append(
                f"{vis}theorem {hname} : {chk_prefix} {sp_s} {xname} {tname} = true :=\n"
                f"  {eq_prefix}_monoPin_eq {xC} (by decide +kernel) {hC}"
            )
            return xname, tname, hname

        if k == "concaveSplit":
            dim = node["dim"]
            sq = shrink_sqrts(node["sqrts"]) if use_shrink else node["sqrts"]
            bLo = list(cur_box); bLo[dim] = (cur_box[dim][0], cur_box[dim][0])
            bHi = list(cur_box); bHi[dim] = (cur_box[dim][1], cur_box[dim][1])
            spLo = [p for p in cur_sp if p[1] != dim]
            spHi = [p for p in cur_sp if p[0] != dim]
            xLo, tLo, hLo = rec(bLo, node["lo"], spLo, False)
            xHi, tHi, hHi = rec(bHi, node["hi"], spHi, False)
            idx = fresh()
            xname = box_name if is_root else f"{prefix}_x{idx}"
            tname = tree_name if is_root else f"{prefix}_t{idx}"
            hname = thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {E.box_lit(cur_box)}")
            decls.append(
                f"noncomputable def {tname} : LpTreeL2Plus := "
                f".concaveSplit {dim} {node['tags']} {E.qr_list_lit(sq)} {tLo} {tHi}"
            )
            decls.append(
                f"{vis}theorem {hname} : {chk_prefix} {sp_s} {xname} {tname} = true :=\n"
                f"  {eq_prefix}_concaveSplit_eq {xLo} {xHi} (by decide +kernel) {hLo} {hHi}"
            )
            return xname, tname, hname

        raise ValueError(k)

    rec(root_box, tree, sym_pairs, True)
    return "\n".join(decls) + "\n"


class ShardEmitter:
    def __init__(self, input_sha: str):
        self.input_sha = input_sha
        self.manifest: dict[Path, str] = {}
        self.all_mods: list[str] = []

    def write_mod(self, mod_name: str, extra_imports: list[str], body: str, base_imports: list[str] | None = None) -> None:
        hdr = emit.make_header("codegen/penthex_direct/emit_penthex_direct.py", self.input_sha)
        b_imps = base_imports if base_imports is not None else ["Kepler.Text.Local.PentHexDirect.CertCore56"]
        imps = "\n".join(
            f"public import {m}" for m in b_imps + extra_imports
        )
        src = (
            f"{hdr}module\n\n"
            f"{imps}\n\n"
            f"@[expose] public section\n\n"
            f"namespace Kepler.Text.Local.PentHexDirect\n\n"
            f"open OxI\n"
            f"open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
            f"open Kepler.Nli.Engines.LpCompact\n\n"
            f"set_option autoImplicit false\n"
            f"set_option maxRecDepth 200000\n"
            f"set_option maxHeartbeats 8000000\n\n"
            f"{body}\n"
            f"end Kepler.Text.Local.PentHexDirect\n"
        )
        path = SHARD_DIR / f"{mod_name}.lean"
        sha = emit.write_lean_file(path, src, max_lines=1950, forbid_heavy_imports=True)
        self.manifest[path] = sha
        self.all_mods.append(mod_name)

    def emit_sharded(
        self, base_mod: str, prefix: str, adapters_expr: str,
        box_name: str, tree_name: str, thm_name: str,
        root_box: list[tuple[F, F]], tree: dict, sym_pairs: list[tuple[int, int]],
        max_shard_evals: int = 440,
        max_pack_evals: int = 585,
        max_pack_loc: int = 1880,
        max_batch_evals: int = 16,
        direct: bool = False,
        mode: str | None = None,
    ) -> list[str]:
        eff_mode = mode if mode is not None else ("direct" if direct else "flat")
        b_imps = ["Kepler.Text.Local.PentHexDirect.CertCore56"] if eff_mode == "flat" else [_mode_import(eff_mode)]
        if tree_eval_count(tree) <= max_pack_evals:
            body = emit_flat56_batched(
                prefix, adapters_expr, box_name, tree_name, thm_name,
                root_box, tree, sym_pairs, max_batch_evals=max_batch_evals, mode=eff_mode,
            )
            if body.count("\n") + 32 <= max_pack_loc:
                self.write_mod(base_mod, [], body, base_imports=b_imps)
                return [base_mod]

        shards: list[dict] = []
        def split_rec(cur_box, node, cur_sp):
            if tree_eval_count(node) <= max_shard_evals or node["kind"] != "bisect":
                sid = len(shards)
                shards.append({"id": sid, "box": cur_box, "node": node, "sp": cur_sp})
                return {"kind": "shardRef", "id": sid, "box": cur_box, "sp": cur_sp}
            dim, cut = node["dim"], node["cut"]
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            return {
                "kind": "bisect", "dim": dim, "cut": cut, "box": cur_box, "sp": cur_sp,
                "l": split_rec(bL, node["l"], cur_sp),
                "r": split_rec(bR, node["r"], cur_sp),
            }

        skel = split_rec(root_box, tree, sym_pairs)
        rendered: list[tuple[int, int, str]] = []
        for sh in shards:
            sid = sh["id"]
            ev = tree_eval_count(sh["node"])
            body = emit_flat56_batched(
                f"{prefix}s{sid}", adapters_expr,
                f"{prefix}_sb{sid}", f"{prefix}_st{sid}", f"{prefix}_sh{sid}",
                sh["box"], sh["node"], sh["sp"], max_batch_evals=max_batch_evals, mode=eff_mode,
            )
            rendered.append((ev, body.count("\n") + 1, body))

        if eff_mode == "flat":
            chk_prefix, eq_prefix = f"checkLpTreeFlat56 {adapters_expr} none", "checkLpTreeFlat56"
        else:
            chk_prefix, eq_prefix = _mode_chk_eq(eff_mode, adapters_expr)

        decls: list[str] = []
        cnt = [0]
        def asm(node, is_root):
            if node["kind"] == "shardRef":
                sid = node["id"]
                return f"{prefix}_sb{sid}", f"{prefix}_st{sid}", f"{prefix}_sh{sid}"
            xL, tL, hL = asm(node["l"], False)
            xR, tR, hR = asm(node["r"], False)
            idx = cnt[0]; cnt[0] += 1
            xname = box_name if is_root else f"{prefix}_ax{idx}"
            tname = tree_name if is_root else f"{prefix}_at{idx}"
            hname = thm_name if is_root else f"{prefix}_ah{idx}"
            vis = "" if is_root else "private "
            sp_s = sp_lit(node["sp"])
            decls.append(f"noncomputable def {xname} : CBox6 := {E.box_lit(node['box'])}")
            decls.append(f"noncomputable def {tname} : LpTreeL2Plus := .bisect {node['dim']} {E.qr_lit(node['cut'])} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : {chk_prefix} {sp_s} {xname} {tname} = true :=\n"
                f"  {eq_prefix}_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname

        asm(skel, True)
        asm_body = "\n".join(decls) + "\n"
        asm_loc = asm_body.count("\n") + 28

        # FFD bin-pack sibling shardRefs, folding root bisect glue into the last bin (no wrapper file!)
        items = sorted(rendered, key=lambda x: (-x[0], -x[1]))
        bins: list[dict] = []
        for ev, loc, body in items:
            placed = False
            for b in bins:
                if b["ev"] + ev <= max_pack_evals and b["loc"] + loc <= max_pack_loc:
                    b["ev"] += ev; b["loc"] += loc; b["parts"].append(body)
                    placed = True
                    break
            if not placed:
                bins.append({"ev": ev, "loc": loc, "parts": [body]})

        # Sort bins so the lightest bin carries the root bisect assembly
        bins.sort(key=lambda b: (b["ev"], b["loc"]))
        if len(bins) == 1 and bins[0]["loc"] + asm_loc <= max_pack_loc + 20:
            self.write_mod(base_mod, [], "\n".join(bins[0]["parts"]) + "\n" + asm_body, base_imports=b_imps)
            return [base_mod]

        # If lightest bin can absorb asm_body, merge into base_mod; else keep wrapper
        if bins[0]["loc"] + asm_loc <= max_pack_loc + 20:
            root_bin = bins[0]
            child_bins = bins[1:]
            emitted: list[str] = []
            for idx, b in enumerate(child_bins):
                smod = f"{base_mod}S{idx}"
                self.write_mod(smod, [], "\n".join(b["parts"]), base_imports=b_imps)
                emitted.append(smod)
            extra = [f"Kepler.Text.Local.PentHexDirect.Shards.{m}" for m in emitted]
            self.write_mod(base_mod, extra, "\n".join(root_bin["parts"]) + "\n" + asm_body, base_imports=b_imps)
            return emitted + [base_mod]

        emitted = []
        for idx, b in enumerate(bins):
            smod = f"{base_mod}S{idx}"
            self.write_mod(smod, [], "\n".join(b["parts"]), base_imports=b_imps)
            emitted.append(smod)
        extra = [f"Kepler.Text.Local.PentHexDirect.Shards.{m}" for m in emitted]
        self.write_mod(base_mod, extra, asm_body, base_imports=b_imps)
        return emitted + [base_mod]


def ch_ear56(box):
    t0 = E.pick_dih_tag(box, 0); t0 = 0 if t0 == 1 else t0
    t1 = E.pick_dih_tag(box, 1); t1 = 0 if t1 == 2 else t1
    t2 = E.pick_dih_tag(box, 2); t2 = 0 if t2 == 2 else t2
    return t0 + 4 * t1 + 16 * t2


def ch_mid5(box):
    t0 = E.pick_dih_tag(box, 0)
    return t0 if t0 <= 1 else 0


def ch_lin3_ear(d3_0: F, s3_0: F, s3_1: F):
    def f(box):
        ys = [0.5 * float(box[i][0] + box[i][1]) for i in range(3)]
        d = float(d3_0) + float(s3_0) * ys[0] + float(s3_1) * (ys[1] + ys[2])
        fb = [(F(ys[0]), F(ys[0])), (F(ys[1]), F(ys[1])), (F(ys[2]), F(ys[2])), (F(d), F(d)), (F(2), F(2)), (F(2), F(2))]
        return ch_ear56(fb)
    return f


def mk_ear_lin3_expr(d3_0: F, s3_0: F, s3_1: F, c0: F, cy0: F, cy1: F, cy2: F, c3: F, fast3: bool = False) -> str:
    args = " ".join(mkQ_lit(v) for v in (d3_0, s3_0, s3_1, c0, cy0, cy1, cy2, c3))
    fn = "evPh3EarSolQR" if fast3 else "evPhEarLin3"
    return f"({fn} {args})"


def mk_lin3_delta_expr(d3_0: F, s3_0: F, s3_1: F, d4_0: F, s4: F, d5_0: F, s5: F, c_thr: F, neg: bool) -> str:
    args = " ".join(mkQ_lit(v) for v in (d3_0, s3_0, s3_1, d4_0, s4, d5_0, s5, c_thr))
    return f"(evPhLin3DDelta {args} {'true' if neg else 'false'})"


def mk_linear_expr(c0: F, cy: list[F], direct: bool = True) -> str:
    args = " ".join(mkQ_lit(v) for v in [c0] + cy)
    fn_name = "evPhLinear" if direct else "mkPhLinear"
    return f"({fn_name} {args})"


def mk_linear3_expr(c0: F, c1: F, c2: F, c3: F) -> str:
    args = " ".join(mkQ_lit(v) for v in (c0, c1, c2, c3))
    return f"(evPh3LinearQR {args})"


def mk_linear5_expr(c0: F, cy: list[F]) -> str:
    args = " ".join(mkQ_lit(v) for v in (c0, cy[0], cy[1], cy[2], cy[4], cy[5]))
    return f"(evPh5LinearQR {args})"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dylib", default=None, help="Optional path to prebuilt liblp_k2t_emit.dylib")
    ap.add_argument("--only", default=None, help="Comma-separated module names to emit (skip pruning/manifest)")
    ap.add_argument("--verify", action="store_true", help="Verify manifest after emission")
    args = ap.parse_args()

    t0 = time.time()
    dylib = ensure_dylib(args.dylib)
    lib = E.load_c_lib(dylib)
    ws = lib.pbhr_ws_new()

    input_sha = compute_input_sha256()
    em = ShardEmitter(input_sha)

    lo, mid, hi = F(2), F(226, 100), F(252, 100)
    d28284 = F(7071, 2500)  # 2.8284 < sqrt(8)
    d300, d301, d3237 = F(3), F(301, 100), F(3237, 1000)
    cd, r1 = F(33, 200), F(-11, 100)
    ch0 = lambda _: 0

    total_evals = 0

    def solve1(fn, chooser, box, sym=None, max_leaves=8000, *, valid_tags=None, use_chol=True, use_strong=True):
        nonlocal total_evals
        pool = E.DagPool(lib, fn, chooser)
        tree, st = build_opt_lp_tree(
            lib, ws, pool, box, sym or [],
            valid_tags=valid_tags,
            use_chol=use_chol,
            use_strong=use_strong,
            max_leaves=max_leaves,
        )
        pool.free_all()
        ev = tree_eval_count(tree)
        total_evals += ev
        return tree, ev, st

    TAGS_EAR56 = [t0 + 4 * t1 + 16 * t2 for t0 in (0, 2) for t1 in (0, 1) for t2 in (0, 1)]
    TAGS_MID5 = [0, 1]
    TAGS_ZERO = [0]

    def solve_disj(fn_ch_list, box, sym=None, max_leaves=4000, *, use_chol=True):
        nonlocal total_evals
        pools = [E.DagPool(lib, f, c) for f, c in fn_ch_list]
        tree, st = build_disj_tree(lib, ws, pools, box, sym or [], max_leaves=max_leaves, use_chol=use_chol)
        for p in pools:
            p.free_all()
        ev = tree_eval_count(tree)
        total_evals += ev
        return tree, ev, st

    only_set = set(x.strip() for x in args.only.split(",")) if args.only else None
    def want(name: str) -> bool:
        return only_set is None or name in only_set

    # =========================================================================
    # 1. Shared Small / Deriv / Poly / NegCtl bundle (`CertSmall.lean`)
    #    (also folds pure-poly `5E1_L20D1`, `5E1_L20D2`, `5E2_Flat`!)
    # =========================================================================
    small_parts: list[str] = []
    if want("CertSmall"):

        b_dy5 = [(lo, hi), (lo, hi), (lo, hi), (hi, d301), (lo, hi), (lo, hi)]
        t, ev, st = solve1(lambda _: E.py_mk_clean_deriv_nodes(1, False, F(0)), ch0, b_dy5, valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
        print(f"  dy5: {ev} evals {st}")
        small_parts.append(emit_flat56_batched("dy5", "[evPhDy5]", "boxPhDy5", "treePhDy5", "certPhDy5", b_dy5, t, [], max_batch_evals=16, direct=True))

        b_dy4 = [(lo, hi), (lo, hi), (lo, hi), (lo, hi), (hi, d301), (hi, d301)]
        t, ev, st = solve1(lambda _: E.py_mk_clean_deriv_nodes(0, False, F(0)), ch0, b_dy4, [(1, 2)], valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
        print(f"  dy4: {ev} evals {st}")
        small_parts.append(emit_flat56_batched("dy4", "[evPhDy4]", "boxPhDy4", "treePhDy4", "certPhDy4", b_dy4, t, [(1, 2)], max_batch_evals=16, direct=True))

        b_dy4p = [(lo, hi), (lo, hi), (lo, hi), (hi, d301), (hi, d301), (hi, d301)]
        t, ev, st = solve1(lambda _: E.py_mk_clean_deriv_nodes(0, False, F(0)), ch0, b_dy4p, [(1, 2)], valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
        print(f"  dy4_pro: {ev} evals {st}")
        small_parts.append(emit_flat56_batched("dy4p", "[evPhDy4]", "boxPhDy4Pro", "treePhDy4Pro", "certPhDy4Pro", b_dy4p, t, [(1, 2)], max_batch_evals=16, direct=True))

        b_num1 = [(lo, hi), (lo, hi), (lo, hi), (d300, d301), (lo, d301), (lo, d301)]
        t, ev, st = solve1(lambda _: py_mk_lag_num1(cd), ch0, b_num1, [(1, 2)], valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
        print(f"  lagNum1(33/200): {ev} evals {st}")
        small_parts.append(emit_flat56_batched("lagN1", "[evPhLagNum1]", "boxPhLagNum1", "treePhLagNum1", "certPhLagNum1", b_num1, t, [(1, 2)], max_batch_evals=16, direct=True))

        d208, d210, d212, d220, d222, d224, d226, d230, d236, d240, d243, d264, d298 = (
            F(x, 100) for x in (208, 210, 212, 220, 222, 224, 226, 230, 236, 240, 243, 264, 298)
        )
        # Extra `dy5` monotonicity certificates for 1AMid/1AMidDiag/1AMidPro 5D -> 3D/4D collapse
        for tag, bnm, pfx, bx, sym in [
            ("dy5_1AMid",     "Dy51AMid",     "d5m1", [(lo, hi), (lo, hi), (lo, hi), (lo, lo), (hi, d301), (hi, d301)], [(1, 2)]),
            ("dy5_1AMidY6",   "Dy51AMidY6",   "d5m2", [(lo, hi), (lo, hi), (lo, hi), (lo, lo), (hi, d298), (hi, hi)], []),
            ("dy5_1AMidDiag", "Dy51AMidDiag", "d5md", [(lo, hi), (lo, hi), (lo, hi), (lo, lo), (d28284, d301), (d28284, d301)], []),
            ("dy5_1AMidPro",  "Dy51AMidPro",  "d5mp", [(lo, hi), (lo, hi), (lo, hi), (hi, hi), (hi, d301), (hi, d301)], []),
        ]:
            t, ev, st = solve1(lambda _: E.py_mk_clean_deriv_nodes(1, False, F(0)), ch0, bx, sym, valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
            print(f"  {tag}: {ev} evals {st}")
            small_parts.append(emit_flat56_batched(pfx, "[evPhDy5]", f"boxPh{bnm}", f"treePh{bnm}", f"certPh{bnm}", bx, t, sym, max_batch_evals=16, direct=True))

        for tag, bnm, pfx, bx, neg in [
            ("lagN1Y5PP",     "LagNum1Y5PP",     "ln5pp", [(lo, hi), (lo, hi), (lo, hi), (d301, d301), (hi, d301), (hi, d301)], False),
            ("lagN1Y5SPLo",   "LagNum1Y5SPLo",   "ln5lo", [(lo, d243), (lo, hi), (lo, hi), (d301, d301), (lo, hi), (hi, d301)], False),
            ("lagN1Y5SPHi",   "LagNum1Y5SPHi",   "ln5hi", [(d243, hi), (lo, hi), (lo, hi), (d301, d301), (lo, hi), (d264, d301)], False),
            ("lagN1Y5Cut3D",  "LagNum1Y5Cut3D",  "ln5c3", [(d226, hi), (lo, hi), (lo, hi), (d301, d301), (hi, d301), (lo, lo)], True),
            ("lagN1Y5StdB1",  "LagNum1Y5StdB1",  "ln5b1", [(lo, d210), (lo, hi), (lo, hi), (d300, d300), (lo, hi), (d212, hi)], False),
            ("lagN1Y5StdB2",  "LagNum1Y5StdB2",  "ln5b2", [(d210, d220), (lo, hi), (lo, hi), (d300, d300), (lo, hi), (d224, hi)], False),
            ("lagN1Y5StdB3P", "LagNum1Y5StdB3P", "ln5b3p",[(d220, d230), (lo, hi), (lo, hi), (d300, d300), (lo, hi), (d236, hi)], False),
            ("lagN1Y5StdB3N", "LagNum1Y5StdB3N", "ln5b3n",[(d220, d230), (lo, hi), (lo, hi), (d300, d300), (lo, d226), (lo, d208)], True),
            ("lagN1Y5StdB4",  "LagNum1Y5StdB4",  "ln5b4", [(d230, d240), (lo, hi), (lo, hi), (d300, d300), (lo, hi), (lo, d212)], True),
            ("lagN1Y5StdB5",  "LagNum1Y5StdB5",  "ln5b5", [(d240, hi), (lo, hi), (lo, hi), (d300, d300), (lo, hi), (lo, d222)], True),
        ]:
            fn_l5 = (lambda _: py_mk_lag_num1_y5_neg(cd)) if neg else (lambda _: py_mk_lag_num1_y5(cd))
            ad_l5 = "[evPhLagNum1Y5Neg]" if neg else "[evPhLagNum1Y5]"
            t, ev, st = solve1(fn_l5, ch0, bx, [], valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
            print(f"  {tag}(33/200): {ev} evals {st}")
            small_parts.append(emit_flat56_batched(pfx, ad_l5, f"boxPh{bnm}", f"treePh{bnm}", f"certPh{bnm}", bx, t, [], max_batch_evals=16, direct=True))

        b_az = [(lo, hi), (lo, hi), (lo, hi), (d301, d301), (lo, lo), (lo, lo)]
        t, ev, st = solve1(lambda _: py_mk_dih_ratio_poly(F(37, 200) ** 2), ch0, b_az, [(1, 2)], valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
        print(f"  5T1_az_ratio: {ev} evals {st}")
        small_parts.append(emit_flat56_batched("azR", "[evPh5T1AzRatio]", "boxPh5T1AzRatio", "treePh5T1AzRatio", "certPh5T1AzRatio", b_az, t, [(1, 2)], max_batch_evals=16, direct=True))

        b_md = [(lo, hi), (lo, hi), (lo, hi), (lo, lo), (d301, d3237), (d301, d3237)]
        t, ev, st = solve1(lambda _: py_mk_dih_ratio_poly(F(498, 1000) ** 2), ch0, b_md, [(1, 2)], valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
        print(f"  5T1_mid_dih_ratio: {ev} evals {st}")
        small_parts.append(emit_flat56_batched("mdR", "[evPh5T1MidDihRatio]", "boxPh5T1MidDihRatio", "treePh5T1MidDihRatio", "certPh5T1MidDihRatio", b_md, t, [(1, 2)], max_batch_evals=16, direct=True))

        # Negative controls (must evaluate to `false` by `decide +kernel`!)
        small_parts.append(
            "theorem neg_ctl_unsplit_dy5 : checkPhTreeDirect [evPhDy5] [] boxPhDy5 (.k2t 0 []) = false := by decide +kernel\n"
            "theorem neg_ctl_unsplit_lagNum1 : checkPhTreeDirect [evPhLagNum1] [] boxPhLagNum1 (.k2t 0 []) = false := by decide +kernel\n"
            "theorem neg_ctl_unsplit_azRatio : checkPhTreeDirect [evPh5T1AzRatio] [] boxPh5T1AzRatio (.k2t 0 []) = false := by decide +kernel\n"
            "theorem neg_ctl_unsplit_1AEar : checkPhTreeDirect [evPh1AEar] [] boxPhDy5 (.k2t 0 [mkQ 1 1, mkQ 20 1, mkQ 1 1, mkQ 20 1]) = false := by decide +kernel\n"
        )

    # =========================================================================
    # 2. 6T1 shared deriv + infeas + deltaY corners (`CertSmall6.lean`)
    # =========================================================================
    small6_parts: list[str] = []
    if want("CertSmall6"):
        b3d = [(lo, hi), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)]

        # 6T1_Mid_dy4 (3 quadrants covering d <= 3.51 + 0.44*(y1+y2-4) <= 3.97)
        for tag, y1r, y2r, d3hi, sym in [
            ("LL", (lo, mid), (lo, mid), F(374, 100), [(1, 2)]),
            ("LH", (lo, mid), (mid, hi), F(386, 100), []),
            ("HH", (mid, hi), (mid, hi), F(397, 100), [(1, 2)]),
        ]:
            bx = [(lo, hi), y1r, y2r, (d301, d3hi), (d301, F(397, 100)), (d301, F(397, 100))]
            t, ev, st = solve1(lambda _: E.py_mk_clean_deriv_nodes(0, False, F(0)), ch0, bx, sym, valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
            print(f"  6T1_Mid_dy4_{tag}: {ev} evals {st}")
            small6_parts.append(emit_flat56_batched(
                f"d6m{tag}", "[evPhDy4]", f"boxPh6T1Dy4{tag}", f"treePh6T1Dy4{tag}", f"certPh6T1Dy4{tag}", bx, t, sym, max_batch_evals=16, direct=True
            ))

        # lin_ear_infeas_351_044: -deltaY(y0, y1, y2, 1.75 + 0.44*(y1+y2), 2, 2) > 0
        fn_inf = lambda _: py_mk_lin3d_delta(F(7, 4), F(0), F(11, 25), F(2), F(0), F(2), F(0), F(0), True)
        t, ev, st = solve1(fn_inf, ch0, b3d, [(1, 2)], valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
        print(f"  lin_ear_infeas_351_044: {ev} evals {st}")
        ad_inf = "[" + mk_lin3_delta_expr(F(7, 4), F(0), F(11, 25), F(2), F(0), F(2), F(0), F(0), True) + "]"
        small6_parts.append(emit_flat56_batched("inf6", ad_inf, "boxPh6T1EarInfeas", "treePh6T1EarInfeas", "certPh6T1EarInfeas", b3d, t, [(1, 2)], max_batch_evals=16, direct=True))

        # 6T1_Mid deltaY corners: (3.01, 3.01, 3.01), (3.01, L, 3.01), (3.01, L, L)
        for tag, d4p, d5p, sym in [
            ("C00", (d301, F(0)), (d301, F(0)), [(1, 2)]),
            ("C10", (F(7, 4), F(11, 25)), (d301, F(0)), []),
            ("C11", (F(7, 4), F(11, 25)), (F(7, 4), F(11, 25)), [(1, 2)]),
        ]:
            fn_c = lambda _, _d4=d4p, _d5=d5p: py_mk_lin3d_delta(d301, F(0), F(0), _d4[0], _d4[1], _d5[0], _d5[1], F(0), False)
            t, ev, st = solve1(fn_c, ch0, b3d, sym, valid_tags=TAGS_ZERO, use_chol=True, use_strong=False)
            print(f"  6T1_Mid_delta_{tag}: {ev} evals {st}")
            ad_c = "[" + mk_lin3_delta_expr(d301, F(0), F(0), d4p[0], d4p[1], d5p[0], d5p[1], F(0), False) + "]"
            small6_parts.append(emit_flat56_batched(f"dc6{tag}", ad_c, f"boxPh6T1Delta{tag}", f"treePh6T1Delta{tag}", f"certPh6T1Delta{tag}", b3d, t, sym, max_batch_evals=16, direct=True))

    b3d = [(lo, hi), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)]

    # =========================================================================
    # 3. 1A Certificates — Closed-Form FastJet4 (Ear) & 3D/4D-Collapsed FastJet3/5 (Mid)!
    # =========================================================================
    ear1a_parts: list[str] = []
    for mod, pfx, ad, mode, nm, c0, box, chooser, sym, vtags in [
        ("Cert1AEar",     "c1ae",  "[evPh4_1AEar]",     "j4e", "1AEar",     F(-103, 1000),  [(lo,hi),(lo,hi),(lo,hi),(hi,d301),(lo,lo),(lo,lo)],      ch_ear56, [(1,2)], TAGS_EAR56),
        ("Cert1AEarDiag", "c1aed", "[evPh4_1AEarDiag]", "j4e", "1AEarDiag", F(-1135, 10000),[(lo,hi),(lo,hi),(lo,hi),(d28284,d301),(lo,lo),(lo,lo)],  ch_ear56, [(1,2)], TAGS_EAR56),
    ]:
        if not want(mod):
            continue
        t, ev, st = solve1(lambda sig, _c0=c0: py_mk_euler_taum_cf(_c0, [F(0)]*6, sig), chooser, box, sym, valid_tags=vtags, use_chol=True, use_strong=True)
        print(f"  {nm}: {ev} evals {st}")
        ear1a_parts.append(emit_flat56_batched(pfx, ad, f"boxPh{nm}", f"treePh{nm}", f"certPh{nm}", box, t, sym, max_batch_evals=16, mode=mode))
    if ear1a_parts:
        em.write_mod("Cert1AEar", [], "\n".join(ear1a_parts), base_imports=[_mode_import("j4e")])

    if want("Cert1AMid"):
        d298 = F(298, 100)
        mid1a_parts: list[str] = []
        for pfx, ad, mode, nm, c0, box, sym in [
            ("c1am3", "[evPh3_1AMid]",     "j3", "1AMid3D",     F(-2759, 10000), [(lo,hi),(lo,hi),(lo,hi),(lo,lo),(hi,hi),(hi,hi)],         [(1,2)]),
            ("c1amt", "[evPh5_1AMid]",     "j5", "1AMidTail",   F(-2759, 10000), [(lo,hi),(lo,hi),(lo,hi),(lo,lo),(hi,hi),(d298,d301)],     []),
            ("c1amd", "[evPh3_1AMidDiag]", "j3", "1AMidDiag3D", F(-43, 100),     [(lo,hi),(lo,hi),(lo,hi),(lo,lo),(d28284,d28284),(d28284,d28284)], [(1,2)]),
            ("c1amp", "[evPh3_1AMidPro]",  "j3", "1AMidPro3D",  F(-44, 100),     [(lo,hi),(lo,hi),(lo,hi),(hi,hi),(hi,hi),(hi,hi)],         [(1,2)]),
        ]:
            t, ev, st = solve1(lambda sig, _c0=c0: py_mk_euler_taum_cf(_c0, [F(0)]*6, sig), ch_mid5, box, sym, valid_tags=TAGS_MID5, use_chol=True, use_strong=True)
            print(f"  {nm}: {ev} evals {st}")
            mid1a_parts.append(emit_flat56_batched(pfx, ad, f"boxPh{nm}", f"treePh{nm}", f"certPh{nm}", box, t, sym, max_batch_evals=16, mode=mode))
        em.write_mod("Cert1AMid", [], "\n".join(mid1a_parts), base_imports=[_mode_import("j3"), _mode_import("j5")])

    # =========================================================================
    # 4. 1B Unified Lagrange Certificates (`cDih = 33/200, r1 = -11/100`)
    #    - `Cert1BQStd`: 5-band `num1_y5`-collapsed 4D (`j4p`) + tiny 5D (`j5`) across 4 balanced shards!
    #    - `Cert1BQCut`: 3D `PP_pin` + 3D `SP3D` (`y1>=2.26`) + 4D `SPLo` (`y1<=2.26`) + 5D `SPHiLo`!
    # =========================================================================
    if want("Cert1BQStd"):
        d208, d210, d212, d220, d222, d224, d226, d230, d236, d240 = (
            F(x, 100) for x in (208, 210, 212, 220, 222, 224, 226, 230, 236, 240)
        )
        std_specs = [
            # (shard_idx, pfx, nm, mode, box, sym)
            (0, "qsb1p",  "1BQStdB1Pin4",  "j4p", [(lo,d210),(lo,hi),(lo,hi),(d300,d300),(lo,lo),(d212,hi)], []),
            (0, "qsb1r",  "1BQStdB1Rem5",  "j5",  [(lo,d210),(lo,hi),(lo,hi),(d300,d300),(lo,d212),(lo,d212)], [(1,2)]),
            (0, "qsb2p",  "1BQStdB2Pin4",  "j4p", [(d210,d220),(lo,hi),(lo,hi),(d300,d300),(lo,lo),(d224,hi)], []),
            (1, "qsb2r",  "1BQStdB2Rem5",  "j5",  [(d210,d220),(lo,hi),(lo,hi),(d300,d300),(lo,d224),(lo,d224)], [(1,2)]),
            (1, "qsb3pp", "1BQStdB3Pin4P", "j4p", [(d220,d230),(lo,hi),(lo,hi),(d300,d300),(lo,lo),(d236,hi)], []),
            (1, "qsb3pn", "1BQStdB3Pin4N", "j4p", [(d220,d230),(lo,hi),(lo,hi),(d300,d300),(d226,d226),(lo,d208)], []),
            (1, "qsb3rb", "1BQStdB3Rem5B", "j5",  [(d220,d230),(lo,hi),(lo,hi),(d300,d300),(d226,d236),(lo,d208)], []),
            (2, "qsb3ra", "1BQStdB3Rem5A", "j5",  [(d220,d230),(lo,hi),(lo,hi),(d300,d300),(d208,d236),(d208,d236)], [(1,2)]),
            (2, "qsb4p",  "1BQStdB4Pin4",  "j4p", [(d230,d240),(lo,hi),(lo,hi),(d300,d300),(hi,hi),(lo,d212)], []),
            (2, "qsb5p",  "1BQStdB5Pin4",  "j4p", [(d240,hi),(lo,hi),(lo,hi),(d300,d300),(hi,hi),(lo,d222)], []),
            (2, "qsb5r",  "1BQStdB5Rem5",  "j5",  [(d240,hi),(lo,hi),(lo,hi),(d300,d300),(d222,hi),(d222,hi)], [(1,2)]),
            (3, "qsb4r",  "1BQStdB4Rem5",  "j5",  [(d230,d240),(lo,hi),(lo,hi),(d300,d300),(d212,hi),(d212,hi)], [(1,2)]),
        ]
        std_bins: dict[int, list[str]] = {0: [], 1: [], 2: [], 3: []}
        for sidx, pfx, nm, mode, bx, sym in std_specs:
            t, ev, st = solve1(lambda sig: py_mk_lag_taum_cf(cd, r1, F(-471, 4000), sig), ch_ear56, bx, sym, valid_tags=TAGS_EAR56, use_chol=True, use_strong=True)
            print(f"  {nm}({mode}): {ev} evals {st}")
            ad = "[evPh4_1BQStdPin4]" if mode == "j4p" else "[evPh5_1BQStd]"
            std_bins[sidx].append(emit_flat56_batched(pfx, ad, f"boxPh{nm}", f"treePh{nm}", f"certPh{nm}", bx, t, sym, max_batch_evals=16, mode=mode))
        for sidx in (0, 1, 2):
            em.write_mod(f"Cert1BQStdS{sidx}", [], "\n".join(std_bins[sidx]), base_imports=[_mode_import("j4p"), _mode_import("j5")])
        em.write_mod(
            "Cert1BQStd",
            [f"Kepler.Text.Local.PentHexDirect.Shards.Cert1BQStdS{i}" for i in (0, 1, 2)],
            "\n".join(std_bins[3]),
            base_imports=[_mode_import("j5")],
        )

    if want("Cert1BQCut"):
        d226, d243, d264 = F(226, 100), F(243, 100), F(264, 100)
        b_pp_pin   = [(lo, hi), (lo, hi), (lo, hi), (d301, d301), (hi, hi), (hi, hi)]
        b_sp_lo    = [(lo, d226), (lo, hi), (lo, hi), (d301, d301), (lo, lo), (hi, d301)]
        b_sp_3d    = [(d226, hi), (lo, hi), (lo, hi), (d301, d301), (lo, lo), (d301, d301)]
        b_sp_hi_lo = [(d243, hi), (lo, hi), (lo, hi), (d301, d301), (lo, hi), (hi, d264)]
        t_pp, ev_pp, st_pp = solve1(lambda sig: py_mk_lag_taum_cf(cd, r1, F(-267, 2000), sig), ch_ear56, b_pp_pin, [(1, 2)], valid_tags=TAGS_EAR56, use_chol=True, use_strong=True)
        print(f"  1BQCutPP_pin(3D): {ev_pp} evals {st_pp}")
        t_lo, ev_lo, st_lo = solve1(lambda sig: py_mk_lag_taum_cf(cd, r1, F(-267, 2000), sig), ch_ear56, b_sp_lo, [], valid_tags=TAGS_EAR56, use_chol=True, use_strong=True)
        print(f"  1BQCutSP_lo(4D): {ev_lo} evals {st_lo}")
        t_3d, ev_3d, st_3d = solve1(lambda sig: py_mk_lag_taum_cf(cd, r1, F(-267, 2000), sig), ch_ear56, b_sp_3d, [], valid_tags=TAGS_EAR56, use_chol=True, use_strong=True)
        print(f"  1BQCutSP_3D(3D): {ev_3d} evals {st_3d}")
        t_hl, ev_hl, st_hl = solve1(lambda sig: py_mk_lag_taum_cf(cd, r1, F(-267, 2000), sig), ch_ear56, b_sp_hi_lo, [], valid_tags=TAGS_EAR56, use_chol=True, use_strong=True)
        print(f"  1BQCutSP_hi_lo(5D): {ev_hl} evals {st_hl}")

        # Split SP_lo (501 4D leaves) into 2 balanced shards (`Cert1BQCutSPLoS0` + `Cert1BQCutSPLo`)
        em.emit_sharded(
            "Cert1BQCutSPLo", "cqslo", "[evPh4_1BQCutSP]",
            "boxPh1BQCutSPLo", "treePh1BQCutSPLo", "certPh1BQCutSPLo",
            b_sp_lo, t_lo, [], max_shard_evals=270, max_pack_evals=340, mode="j4p",
        )
        cut_body = "\n".join([
            emit_flat56_batched("cqpp", "[evPh3_1BQCutPP]",   "boxPh1BQCutPPPin",  "treePh1BQCutPPPin",  "certPh1BQCutPPPin",  b_pp_pin,   t_pp, [(1, 2)], max_batch_evals=16, mode="j3"),
            emit_flat56_batched("cq3d", "[evPh3_1BQCutSP3D]", "boxPh1BQCutSP3D",   "treePh1BQCutSP3D",   "certPh1BQCutSP3D",   b_sp_3d,    t_3d, [],       max_batch_evals=16, mode="j3"),
            emit_flat56_batched("cqhl", "[evPh5_1BQCut]",     "boxPh1BQCutSPHiLo", "treePh1BQCutSPHiLo", "certPh1BQCutSPHiLo", b_sp_hi_lo, t_hl, [],       max_batch_evals=16, mode="j5"),
        ])
        em.write_mod(
            "Cert1BQCut",
            ["Kepler.Text.Local.PentHexDirect.Shards.Cert1BQCutSPLo"],
            cut_body,
            base_imports=[_mode_import("j3"), _mode_import("j5")],
        )

    # =========================================================================
    # 5. 5T1_Ear1 & 5T1_Ear2 — `sol`-factored `FastJet3`!
    #    (pure-poly `L20D1`, `L20D2`, `FlatB2` stay `direct` inside `CertSmall`!)
    # =========================================================================
    A1_args = (F(-423, 1000), F(0), F(-7, 50), F(-7, 50), F(3, 10))
    A2_args = (F(-5397, 5000), F(0), F(-23, 50), F(-23, 50), F(47, 50))
    B1_args = (F(61, 250), F(0), F(-7, 50), F(-7, 50), F(1, 10))
    B2_args = (F(-102, 125), F(0), F(-16, 25), F(-16, 25), F(11, 10))

    def ear_dag(d3_0, s3_0, s3_1, lin_args, fast3: bool = True):
        c0, cy0, cy1, cy2, c3 = lin_args
        if fast3:
            fn = lambda sig, _p=(d3_0, s3_0, s3_1, c0, cy0, cy1, cy2, c3): py_mk_lin3d_ear_sol(
                _p[0], _p[1], _p[2], _p[3], _p[4], _p[5], _p[6], _p[7], sig
            )
        else:
            fn = lambda sig, _p=(d3_0, s3_0, s3_1, c0, cy0, cy1, cy2, c3): py_mk_lin3d_direct_taum(
                _p[0], _p[1], _p[2], F(2), F(0), F(2), F(0), _p[3], _p[4], _p[5], _p[6], _p[7], sig
            )
        ex = mk_ear_lin3_expr(d3_0, s3_0, s3_1, c0, cy0, cy1, cy2, c3, fast3=fast3)
        return fn, ch_lin3_ear(d3_0, s3_0, s3_1), ex

    def lin_dag(c0, cy, direct: bool = False):
        fn = lambda _, _c0=c0, _cy=cy: py_mk_linear56(_c0, _cy[0], _cy[1], _cy[2], _cy[3], _cy[4], _cy[5])
        ex = mk_linear_expr(c0, cy, direct=direct)
        return fn, ch0, ex

    def lin3_dag(c0, c1, c2, c3):
        fn = lambda _, _p=(c0, c1, c2, c3): py_mk_linear56(_p[0], _p[1], _p[2], _p[3], F(0), F(0), F(0))
        ex = mk_linear3_expr(c0, c1, c2, c3)
        return fn, ch0, ex

    def lin5_dag(c0, cy):
        fn = lambda _, _c0=c0, _cy=cy: py_mk_linear56(_c0, _cy[0], _cy[1], _cy[2], F(0), _cy[4], _cy[5])
        ex = mk_linear5_expr(c0, cy)
        return fn, ch0, ex

    def del_dag(d3_0, s3_0, s3_1, c_thr, neg):
        fn = lambda _, _p=(d3_0, s3_0, s3_1, c_thr, neg): py_mk_lin3d_delta(
            _p[0], _p[1], _p[2], F(2), F(0), F(2), F(0), _p[3], _p[4]
        )
        ex = mk_lin3_delta_expr(d3_0, s3_0, s3_1, F(2), F(0), F(2), F(0), c_thr, neg)
        return fn, ch0, ex

    dkA_0, dkA_1 = F(1641, 1600), F(1, 2)
    dkB_0, dkB_1 = F(53, 50), F(1, 2)
    L20_0, L20_s0, L20_s1 = F(6117, 2500), F(-37, 50), F(31, 50)
    LB2_0, LB2_s0, LB2_s1 = F(9926, 3125), F(-483, 500), F(291, 500)

    b_cor225 = [(F(225, 100), hi), (lo, F(232, 100)), (lo, F(232, 100)), (lo, lo), (lo, lo), (lo, lo)]
    b_cor234 = [(F(234, 100), hi), (lo, F(232, 100)), (lo, F(232, 100)), (lo, lo), (lo, lo), (lo, lo)]
    g_s32_gt_dir = lin_dag(F(-432, 100), [F(0), F(1), F(1), F(0), F(0), F(0)], direct=True)
    g_s32_gt_j3  = lin3_dag(F(-432, 100), F(0), F(1), F(1))
    g_s32_lt_j3  = lin3_dag(F(432, 100),  F(0), F(-1), F(-1))

    ear_jobs = [
        # 5T1_Ear1 (5 transcendental FastJet3 + 2 pure-poly direct)
        ("Cert5E1_301",  "e1_301", "5T1Ear1_301",   [ear_dag(d301, F(0), F(0), A1_args, fast3=True)], b3d, [(1, 2)], True, "j3"),
        ("Cert5E1_Kink", "e1_knk", "5T1Ear1_Kink",  [ear_dag(dkA_0, F(0), dkA_1, A1_args, fast3=True), lin3_dag(F(-4423, 1000), F(0), F(1), F(1))], b3d, [(1, 2)], False, "j3"),
        ("Cert5E1_32A",  "e1_32a", "5T1Ear1_3237A", [ear_dag(d3237, F(0), F(0), A1_args, fast3=True), ear_dag(d3237, F(0), F(0), A2_args, fast3=True)], [(lo, F(225, 100)), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)], [(1, 2)], False, "j3"),
        ("Cert5E1_32B",  "e1_32b", "5T1Ear1_3237B", [ear_dag(d3237, F(0), F(0), A1_args, fast3=True), ear_dag(d3237, F(0), F(0), A2_args, fast3=True), g_s32_lt_j3], [(F(225, 100), hi), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)], [(1, 2)], False, "j3"),
        ("Cert5E1_L20D1","e1_ld1", "5T1Ear1_L20D1", [del_dag(L20_0, L20_s0, L20_s1, F(1), False), g_s32_gt_dir], b_cor225, [(1, 2)], False, "direct"),
        ("Cert5E1_L20D2","e1_ld2", "5T1Ear1_L20D2", [del_dag(L20_0, L20_s0, L20_s1, F(20), True), g_s32_gt_dir], b_cor225, [(1, 2)], False, "direct"),
        ("Cert5E1_L20T", "e1_lt",  "5T1Ear1_L20T",  [ear_dag(L20_0, L20_s0, L20_s1, A2_args, fast3=True), ear_dag(L20_0, L20_s0, L20_s1, A1_args, fast3=True), g_s32_gt_j3], b_cor225, [(1, 2)], False, "j3"),
        # 5T1_Ear2 (4 transcendental FastJet3 + 1 pure-poly direct)
        ("Cert5E2_301",  "e2_301", "5T1Ear2_301",   [ear_dag(d301, F(0), F(0), B1_args, fast3=True)], b3d, [(1, 2)], True, "j3"),
        ("Cert5E2_Kink", "e2_knk", "5T1Ear2_Kink",  [ear_dag(dkB_0, F(0), dkB_1, B1_args, fast3=True), lin3_dag(F(-4355, 1000), F(0), F(1), F(1))], b3d, [(1, 2)], False, "j3"),
        ("Cert5E2_32A",  "e2_32a", "5T1Ear2_3237A", [ear_dag(d3237, F(0), F(0), B1_args, fast3=True), ear_dag(d3237, F(0), F(0), B2_args, fast3=True)], [(lo, F(234, 100)), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)], [(1, 2)], False, "j3"),
        ("Cert5E2_32B",  "e2_32b", "5T1Ear2_3237B", [ear_dag(d3237, F(0), F(0), B1_args, fast3=True), ear_dag(d3237, F(0), F(0), B2_args, fast3=True), g_s32_lt_j3], [(F(234, 100), hi), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)], [(1, 2)], False, "j3"),
        ("Cert5E2_Flat", "e2_flt", "5T1Ear2_FlatB2",[del_dag(LB2_0, LB2_s0, LB2_s1, F(0), False), g_s32_gt_dir], b_cor234, [(1, 2)], False, "direct"),
    ]
    ear_bundles: dict[str, list[str]] = {"Cert5E1A": [], "Cert5E1B": [], "Cert5E2A": [], "Cert5E2B": []}
    ear_target = {
        "Cert5E1_301": "Cert5E1A", "Cert5E1_32A": "Cert5E1A", "Cert5E1_Kink": "Cert5E1A",
        "Cert5E1_32B": "Cert5E1B", "Cert5E1_L20T": "Cert5E1B",
        "Cert5E2_301": "Cert5E2A", "Cert5E2_32B": "Cert5E2A",
        "Cert5E2_32A": "Cert5E2B", "Cert5E2_Kink": "Cert5E2B",
    }
    for mod, pfx, nm, dags, box, sym, single, mode in ear_jobs:
        if not want(mod):
            continue
        ad_expr = "[" + ", ".join(d[2] for d in dags) + "]"
        if single:
            t, ev, st = solve1(dags[0][0], dags[0][1], box, sym, valid_tags=TAGS_EAR56, use_chol=True, use_strong=True)
        else:
            t, ev, st = solve_disj([(d[0], d[1]) for d in dags], box, sym, use_chol=True)
        print(f"  {nm}: {ev} evals {st}")
        code = emit_flat56_batched(pfx, ad_expr, f"boxPh{nm}", f"treePh{nm}", f"certPh{nm}", box, t, sym, max_batch_evals=16, mode=mode)
        if mod in ("Cert5E1_L20D1", "Cert5E1_L20D2", "Cert5E2_Flat"):
            small_parts.append(code)
        else:
            ear_bundles[ear_target[mod]].append(code)
    if small_parts:
        em.write_mod("CertSmall", [], "\n".join(small_parts))
    for bmod, bparts in ear_bundles.items():
        if bparts:
            em.write_mod(bmod, [], "\n".join(bparts), base_imports=[_mode_import("j3")])

    # =========================================================================
    # 6. 5T1_Mid (4 cases: A1B1..A2B2) — FastJet5!
    # =========================================================================
    As = [(F(80, 1000), F(14, 100), F(-30, 100)), (F(90, 1000), F(46, 100), F(-94, 100))]
    Bs = [(F(15, 1000), F(14, 100), F(-10, 100)), (F(65, 1000), F(64, 100), F(-110, 100))]
    b5m = [(lo, hi), (lo, hi), (lo, hi), (lo, lo), (d301, d3237), (d301, d3237)]
    mid5_b2_parts: list[str] = []
    for tag, iA, iB in [("A1B1", 0, 0), ("A1B2", 0, 1), ("A2B1", 1, 0), ("A2B2", 1, 1)]:
        mod = f"Cert5Mid{tag}"
        if not want(mod):
            continue
        c0_tot = F(-616, 1000)
        cy_tot = [F(0)] * 6
        g_dags = []
        for ia, ib, idim, Ls, idx in [(0, 1, 5, As, iA), (0, 2, 4, Bs, iB)]:
            c0, a, b = Ls[idx]
            c0_tot += c0 - 4 * a - d301 * b
            cy_tot[ia] += a; cy_tot[ib] += a; cy_tot[idim] += b
            oc0, oa, ob = Ls[1 - idx]
            gc0 = (c0 - oc0) - 4 * (a - oa) - d301 * (b - ob)
            gcy = [F(0)] * 6
            gcy[ia] = a - oa; gcy[ib] = a - oa; gcy[idim] = b - ob
            g_dags.append(lin5_dag(gc0, gcy))
        cy_args = " ".join(mkQ_lit(v) for v in (cy_tot[0], cy_tot[1], cy_tot[2], cy_tot[4], cy_tot[5]))
        m_expr = f"(evPh5EulerMid5 {mkQ_lit(c0_tot)} {cy_args})"
        m_fn = lambda sig, _c=c0_tot, _cy=cy_tot: py_mk_euler_taum_cf(_c, _cy, sig)
        all_dags = [(m_fn, ch_mid5, m_expr)] + g_dags
        ad_expr = "[" + ", ".join(d[2] for d in all_dags) + "]"
        t, ev, st = solve_disj([(d[0], d[1]) for d in all_dags], b5m, [], use_chol=True)
        print(f"  5T1_Mid_{tag}: {ev} evals {st}")
        if tag in ("A1B2", "A2B2"):
            mid5_b2_parts.append(emit_flat56_batched(f"m5{tag}", ad_expr, f"boxPh5T1Mid{tag}", f"treePh5T1Mid{tag}", f"certPh5T1Mid{tag}", b5m, t, [], max_batch_evals=16, mode="j5"))
        else:
            em.emit_sharded(mod, f"m5{tag}", ad_expr, f"boxPh5T1Mid{tag}", f"treePh5T1Mid{tag}", f"certPh5T1Mid{tag}", b5m, t, [], mode="j5")
    if mid5_b2_parts:
        em.write_mod("Cert5MidB2", [], "\n".join(mid5_b2_parts), base_imports=[_mode_import("j5")])

    # =========================================================================
    # 7. 6T1_Ear (5 3D faces) — `sol`-factored `FastJet3` (493 leaves total -> 1 file!)
    # =========================================================================
    ear6_jobs = [
        ("Cert6Ear0",  "e6_0",  "6T1EarD301", d301,         F(0),       F(-40, 1000),  hi),
        ("Cert6EarB0", "e6_b0", "6T1EarB0",   F(142, 100),  F(42, 100), F(-40, 1000),  hi),
        ("Cert6EarB1", "e6_b1", "6T1EarB1",   F(154, 100),  F(42, 100), F(175, 1000),  F(236, 100)),
        ("Cert6EarB2", "e6_b2", "6T1EarB2",   F(165, 100),  F(42, 100), F(345, 1000),  F(220, 100)),
        ("Cert6EarB3", "e6_b3", "6T1EarB3",   F(173, 100),  F(42, 100), F(472, 1000),  F(208, 100)),
    ]
    ear6_all_parts: list[str] = []
    for mod, pfx, nm, d3_0, s3_1, c0, y0hi in ear6_jobs:
        if not want(mod):
            continue
        bx = [(lo, y0hi), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)]
        fn, chf, ex = ear_dag(d3_0, F(0), s3_1, (c0, F(0), F(0), F(0), F(0)), fast3=True)
        t, ev, st = solve1(fn, chf, bx, [(1, 2)], valid_tags=TAGS_EAR56, use_chol=True, use_strong=True)
        print(f"  {nm}: {ev} evals {st}")
        ear6_all_parts.append(emit_flat56_batched(pfx, f"[{ex}]", f"boxPh{nm}", f"treePh{nm}", f"certPh{nm}", bx, t, [(1, 2)], max_batch_evals=16, mode="j3"))
    if small6_parts:
        em.write_mod("CertSmall6", [], "\n".join(small6_parts))
    if ear6_all_parts:
        em.write_mod("Cert6Ear", [], "\n".join(ear6_all_parts), base_imports=[_mode_import("j3")])

    # =========================================================================
    # 8. 6T1_Mid (ALL 35 symmetric 3D buckets) — FastJet3 `nosol`!
    # =========================================================================
    if want("Cert6MidAll"):
        bks6 = [
            (F(40, 1000),   F(301, 100), F(0)),
            (F(-175, 1000), F(142, 100), F(42, 100)),
            (F(-345, 1000), F(154, 100), F(42, 100)),
            (F(-472, 1000), F(165, 100), F(42, 100)),
            (F(-552, 1000), F(173, 100), F(42, 100)),
        ]
        mid6_decls: list[tuple[int, int, str]] = []
        mid6_tot = 0
        mid6_dc = 0
        for b0 in range(5):
            for b1 in range(b0, 5):
                for b2 in range(b1, 5):
                    cg = bks6[b0][0] + bks6[b1][0] + bks6[b2][0] - F(712, 1000)
                    sym = [(0, 1), (1, 2)] if (b0 == b1 == b2) else ([(0, 1)] if b0 == b1 else ([(1, 2)] if b1 == b2 else []))
                    fn_m6 = lambda sig, _b0=b0, _b1=b1, _b2=b2, _cg=cg: py_mk_lin3d_direct_taum(
                        bks6[_b0][1], F(0), bks6[_b0][2],
                        bks6[_b1][1], bks6[_b1][2],
                        bks6[_b2][1], bks6[_b2][2],
                        _cg, F(0), F(0), F(0), F(0), 0,
                    )
                    t, ev, st = solve1(fn_m6, ch0, b3d, sym, max_leaves=1000, valid_tags=TAGS_ZERO, use_chol=True, use_strong=True)
                    mid6_tot += ev
                    mid6_dc += st.get("dualChol", 0)
                    ad_s = f"[evPh3Mid6 {b0} {b1} {b2} {mkQ_lit(cg)}]"
                    code = emit_flat56_batched(
                        f"m6_{b0}{b1}{b2}", ad_s,
                        f"boxPh6T1Mid_{b0}{b1}{b2}", f"treePh6T1Mid_{b0}{b1}{b2}", f"certPh6T1Mid_{b0}{b1}{b2}",
                        b3d, t, sym, max_batch_evals=16, mode="j3",
                    )
                    mid6_decls.append((ev, code.count("\n") + 1, code))
        print(f"  6T1_Mid (all 35 buckets): {mid6_tot} evals (dualChol={mid6_dc})")

        # FFD pack into <= 585 evals & <= 1880 LOC, folding last bin into Cert6MidAll!
        m6_bins: list[dict] = []
        for ev, cloc, code in sorted(mid6_decls, key=lambda x: (-x[0], -x[1])):
            placed = False
            for b in m6_bins:
                if b["ev"] + ev <= 585 and b["loc"] + cloc <= 1880:
                    b["ev"] += ev; b["loc"] += cloc; b["parts"].append(code)
                    placed = True
                    break
            if not placed:
                m6_bins.append({"ev": ev, "loc": cloc, "parts": [code]})
        m6_bins.sort(key=lambda b: (b["ev"], b["loc"]))
        child_bins = m6_bins[1:]
        m6_mods: list[str] = []
        for idx, b in enumerate(child_bins):
            mname = f"Cert6MidB{idx}"
            em.write_mod(mname, [], "\n".join(b["parts"]), base_imports=[_mode_import("j3")])
            m6_mods.append(mname)
        em.write_mod(
            "Cert6MidAll",
            [f"Kepler.Text.Local.PentHexDirect.Shards.{m}" for m in m6_mods],
            "\n".join(m6_bins[0]["parts"]),
            base_imports=[_mode_import("j3")],
        )

    lib.pbhr_ws_free(ws)

    if only_set is not None:
        print(f"\nDONE (--only) in {time.time() - t0:.2f}s! Emitted {len(em.all_mods)} shards, total_evals={total_evals}")
        return 0

    # Prune obsolete shards in SHARD_DIR
    expected_names = {p.name for p in em.manifest}
    if SHARD_DIR.is_dir():
        for old_p in sorted(SHARD_DIR.glob("*.lean")):
            if old_p.name not in expected_names:
                old_p.unlink()

    # Write deterministic manifest with canonical `lean/...` paths
    entries = []
    for p, sha in em.manifest.items():
        canon_rel = "lean/Kepler/Text/Local/PentHexDirect/Shards/" + p.name
        entries.append(f"{sha}  {canon_rel}\n")
    MANIFEST_PATH.parent.mkdir(parents=True, exist_ok=True)
    MANIFEST_PATH.write_text("".join(sorted(entries, key=lambda x: x.split(None, 1)[1])), encoding="utf-8")
    print(
        f"\nDONE in {time.time() - t0:.2f}s! Emitted {len(em.all_mods)} shards, "
        f"total_evals={total_evals}, manifest={MANIFEST_PATH.relative_to(REPO)}"
    )

    if args.verify:
        checked, errs = emit.verify_manifest(MANIFEST_PATH, REPO)
        if errs:
            print("MANIFEST VERIFY FAILED:", errs)
            return 1
        print(f"MANIFEST VERIFY PASS ({checked}/{checked} files 100% match)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
