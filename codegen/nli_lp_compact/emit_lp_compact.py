#!/usr/bin/env python3
"""Zero-Mathlib Compact LP Certificate Emitter (`codegen/nli_lp_compact/emit_lp_compact.py`).

Generates strictly zero-Mathlib Lean 4 certificate modules under `lean/Kepler/Nli/LpCompact/W0/`
importing ONLY `Kepler.Nli.Engines.LpCompact.Core` (zero Mathlib, zero SphereKit; verified by
`codegen/lib/emit.py`'s `forbid_heavy_imports=True` static guard).

Architecture:
- Uses bit-exact C+GMP mirror (`liblp_k2t_emit.dylib`) of `LpCompact.Core`'s 4 parametric DAGs
  (`mkCleanDerivNodes`, `mkDirtyDerivNodes`, `mkEulerTaumNodes`, `mkCosElimNodes`), 7 tag-7
  packed constants (`pPi2..pSqrt8`), pure-`Int` `pCheckQuadCert`, `pCheckMonoDir`,
  `pCheckConcave`, and `pSlackOk`.
- All emitted trees, boxes, and parameters use `noncomputable def` (zero C/IR bloat in `.olean`).
- Emits Wave W0 certificates (`Cert3862621143Side.lean`, `Cert4667071578.lean`,
  `Cert181212899S0..SK.lean`) plus `NegCtl.lean` (3 kernel-verified `= false` negative controls).
"""

from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import math
import os
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(REPO_ROOT))

from codegen.lib import emit  # noqa: E402

GENERATOR_ID = "codegen/nli_lp_compact/emit_lp_compact.py"
CORE_IMPORT = "Kepler.Nli.Engines.LpCompact.Core"

# Exact 7 pre-packed 2^-96 tag-7 LP constants matching `LpCompact/Core.lean` bit-for-bit:
LP_LIT7_PQI: list[tuple[str, str]] = [
    ("124451306655252223495945759180", "124451306656916014908745310271"),  # 0: pPi2
    ("62225653327229970935401557902",  "62225653328893762348201108992"),   # 1: pPi4
    ("248902613304308268978886080462", "248902613320153901482531229607"),  # 2: pPi
    ("43677344783738257600375648653",  "43677345116496540160285866547"),   # 3: pSol0
    ("13902930616364222288292188872",  "13902930790666179819673731579"),   # 4: pConst1
    ("26736405038783027094186302071",  "26736405359352361574978929566"),   # 5: pRhoSlope
    ("224091083891206682339687358501", "224091083907131543005054490359"),  # 6: pSqrt8
]

# Outer rational enclosure for sqrt(8) = 2.8284271247461900976...
SQRT8_LO = F(2828427124746, 10**12)
SQRT8_HI = F(2828427124747, 10**12)
SCALE_SQRT = 10**12


# =========================================================================
# C+GMP Library Binding (`liblp_k2t_emit.dylib`)
# =========================================================================

def load_c_lib(dylib_path: Path) -> ctypes.CDLL:
    lib = ctypes.CDLL(str(dylib_path))
    lib.pbhr_ws_new.restype = ctypes.c_void_p
    lib.pbhr_ws_free.argtypes = [ctypes.c_void_p]
    lib.pbhr_dag_new.argtypes = [ctypes.c_int]
    lib.pbhr_dag_new.restype = ctypes.c_void_p
    lib.pbhr_dag_free.argtypes = [ctypes.c_void_p]
    lib.pbhr_dag_set_node.argtypes = [
        ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_char_p, ctypes.c_char_p,
    ]
    lib.ox_dag_set_node_pqi.argtypes = [
        ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_char_p, ctypes.c_char_p,
    ]
    str_arr6 = ctypes.POINTER(ctypes.c_char_p)
    dbl_ptr = ctypes.POINTER(ctypes.c_double)
    int_ptr = ctypes.POINTER(ctypes.c_int)
    lib.lp_eval_ybox_emit.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p,
        str_arr6, str_arr6, str_arr6, str_arr6,
        dbl_ptr, int_ptr, dbl_ptr,
        int_ptr, int_ptr,
        dbl_ptr, dbl_ptr,
        dbl_ptr, dbl_ptr,
        ctypes.c_char_p, ctypes.c_int, int_ptr,
        int_ptr,
    ]
    lib.lp_eval_ybox_emit.restype = ctypes.c_int
    return lib


# =========================================================================
# Bit-Exact Python Mirrors of `LpCompact.Core` Parametric DAG Builders
# =========================================================================

def cyc_perm(k: int) -> tuple[int, int, int, int, int, int]:
    if k == 0:
        return (0, 1, 2, 3, 4, 5)
    if k == 1:
        return (1, 2, 0, 4, 5, 3)
    return (2, 0, 1, 5, 3, 4)


def dih_slot_perm(slot: int) -> tuple[int, int, int, int, int, int]:
    if slot == 0:
        return (0, 1, 2, 3, 4, 5)
    if slot == 1:
        return (1, 0, 2, 4, 3, 5)
    return (2, 0, 1, 5, 3, 4)


def mk2(op: int, a: int, b: int) -> tuple:
    return (op, a, b, F(0))


def mkc(q: F) -> tuple:
    return (0, 0, 0, F(q))


def mks(a: int) -> tuple:
    return (6, a, 0, F(0))


def mk7(idx: int) -> tuple:
    return (7, idx, 0, None)


def py_lp_prelude() -> list[tuple]:
    return [
        mk2(1, 0, 0), mk2(1, 1, 0), mk2(1, 2, 0), mk2(1, 3, 0), mk2(1, 4, 0), mk2(1, 5, 0),
        mk2(4, 0, 0), mk2(4, 1, 1), mk2(4, 2, 2), mk2(4, 3, 3), mk2(4, 4, 4), mk2(4, 5, 5),
        mkc(F(0)), mkc(F(1)), mkc(F(2)), mkc(F(3)), mkc(F(4)),
        mk7(0), mk7(1), mk7(2), mk7(3), mk7(4), mk7(5), mk7(6),
    ]


def py_lp_delta_block(base: int) -> list[tuple]:
    return [
        mk2(2, 7, 8),
        mk2(3, base, 9),
        mk2(4, base + 1, base + 1),
        mk2(4, 6, base + 2),
        mk2(2, 6, 8),
        mk2(3, base + 4, 10),
        mk2(4, base + 5, base + 5),
        mk2(4, 7, base + 6),
        mk2(2, 6, 7),
        mk2(3, base + 8, 11),
        mk2(4, base + 9, base + 9),
        mk2(4, 8, base + 10),
        mk2(4, 6, 16),
        mk2(4, 7, 8),
        mk2(4, base + 12, base + 13),
        mk2(3, base + 14, base + 3),
        mk2(3, base + 15, base + 7),
        mk2(3, base + 16, base + 11),
        mk2(4, base + 1, base + 5),
        mk2(4, base + 18, base + 9),
        mk2(2, base + 17, base + 19),
        mks(base + 20),
        mk2(2, 9, 10),
        mk2(2, base + 22, 11),
        mk2(2, base + 8, 8),
        mk2(2, base + 24, base + 23),
        mk2(4, base + 21, 14),
    ]


def py_lp_dih_block(k: int, tag: int, base: int) -> list[tuple]:
    i1, i2, i3, i4, i5, i6 = cyc_perm(k)
    x1, x2, x3, x4, x5, x6 = 6 + i1, 6 + i2, 6 + i3, 6 + i4, 6 + i5, 6 + i6
    core = [
        mk2(3, x5, x3),
        mk2(3, x2, x6),
        mk2(4, base, base + 1),
        mk2(4, x4, 15),
        mk2(4, x1, 14),
        mk2(3, 49, base + 4),
        mk2(3, base + 5, base + 3),
        mk2(4, x1, base + 6),
        mk2(2, base + 2, base + 7),
        mk2(3, 12, base + 8),
        mk2(4, i1, 50),
        mk2(5, base + 10, 0),
        mk2(4, base + 9, base + 11),
    ]
    if tag == 0:
        return core + [mk2(11, base + 12, 0), mk2(2, 17, base + 13)]
    if tag == 1:
        return core + [
            mk2(2, base + 12, 13),
            mk2(3, 13, base + 12),
            mk2(5, base + 14, 0),
            mk2(4, base + 13, base + 15),
            mk2(11, base + 16, 0),
            mk2(2, 18, base + 17),
        ]
    return core + [
        mk2(3, base + 12, 13),
        mk2(2, base + 12, 13),
        mk2(5, base + 14, 0),
        mk2(4, base + 13, base + 15),
        mk2(11, base + 16, 0),
        mk2(4, 18, 15),
        mk2(2, base + 18, base + 17),
    ]


def py_xrr_block(ya: int, yb: int, yc: int, base: int) -> list[tuple]:
    return [
        mk2(3, ya, yb),
        mk2(4, base, base),
        mk2(3, 6 + yc, base + 1),
        mk2(4, base + 2, 16),
        mk2(4, ya, yb),
        mk2(5, base + 4, 0),
        mk2(4, base + 3, base + 5),
    ]


def py_rho_block(yi: int, base: int) -> list[tuple]:
    return [
        mk2(3, yi, 14),
        mk2(4, base, 22),
        mk2(2, 13, base + 1),
    ]


def py_ups_block(xa: int, xb: int, xc: int, base: int) -> list[tuple]:
    return [
        mk2(2, xa, xb),
        mk2(3, base, xc),
        mk2(4, base + 1, base + 1),
        mk2(4, xa, xb),
        mk2(4, base + 3, 16),
        mk2(3, base + 4, base + 2),
    ]


def py_d4_block(x1: int, x2: int, x3: int, x4: int, x5: int, x6: int, idx_s: int, base: int) -> list[tuple]:
    return [
        mk2(3, x5, x3),
        mk2(3, x2, x6),
        mk2(4, base, base + 1),
        mk2(4, x4, 15),
        mk2(4, x1, 14),
        mk2(3, idx_s, base + 4),
        mk2(3, base + 5, base + 3),
        mk2(4, x1, base + 6),
        mk2(2, base + 2, base + 7),
    ]


def py_append_affine(cy: list[F], acc_idx: int, base: int) -> list[tuple]:
    out: list[tuple] = []
    for k in range(6):
        c = F(cy[k])
        if c == 0:
            continue
        out.extend([mkc(c), mk2(4, k, base), mk2(2, acc_idx, base + 1)])
        acc_idx = base + 2
        base += 3
    return out


def py_mk_clean_deriv_nodes(slot: int, negate: bool, a_dih: F) -> list[tuple]:
    i1, i2, i3, i4, i5, i6 = cyc_perm(slot)
    p0 = py_lp_prelude()
    bu = py_xrr_block(i2, i3, i4, 24)
    bv = py_xrr_block(i1, i3, i5, 31)
    bw = py_xrr_block(i1, i2, i6, 38)
    br1 = py_rho_block(i1, 45)
    br2 = py_rho_block(i2, 48)
    br3 = py_rho_block(i3, 51)
    r0_idx = 47 if i1 == 0 else (50 if i2 == 0 else 53)
    ba = [mkc(a_dih), mk2(2, r0_idx, 54)]
    e1 = 55 if i1 == 0 else 47
    e2 = 55 if i2 == 0 else 50
    e3 = 55 if i3 == 0 else 53
    body = [
        mkc(F(8)), mkc(F(16)),
        mk2(3, 57, 30), mk2(3, 56, 37), mk2(3, 56, 44),
        mk2(4, 58, e1), mk2(4, 59, e2), mk2(4, 60, e3),
        mk2(3, 61, 62), mk2(3, 64, 63),
        mk2(4, 30, 65), mk2(3, 37, 44), mk2(3, e2, e3),
        mk2(4, 67, 68), mk2(4, 69, 56),
        mk2(3, 66, 70), mk2(4, 71, 16),
    ]
    tail = [mk2(3, 12, 72)] if negate else []
    return p0 + bu + bv + bw + br1 + br2 + br3 + ba + body + tail


def py_mk_dirty_deriv_nodes(k_dirty: int, negate: bool, a_dih: F, tag: int) -> list[tuple]:
    i1, i2, i3, i4, i5, i6 = cyc_perm(k_dirty)
    x1, x2, x3, x4, x5, x6 = 6 + i1, 6 + i2, 6 + i3, 6 + i4, 6 + i5, 6 + i6
    p0 = py_lp_prelude()
    bd = py_lp_delta_block(24)
    bdih = py_lp_dih_block(k_dirty, tag, 51)
    dih_idx = 51 + len(bdih) - 1
    b = 51 + len(bdih)
    b_atan = [mk2(4, dih_idx, 22)]
    b1 = b + 1
    bu1 = py_ups_block(x1, x2, x6, b1)
    u126 = b1 + 5
    bu2 = py_ups_block(x1, x3, x5, b1 + 6)
    u135 = b1 + 11
    b2 = b1 + 12
    b_inv_u = [mk2(5, u126, 0), mk2(5, u135, 0)]
    inv_u126, inv_u135 = b2, b2 + 1
    b3 = b2 + 2
    bd41 = py_d4_block(x1, x2, x3, x4, x5, x6, 49, b3); d41 = b3 + 8
    bd42 = py_d4_block(x2, x3, x1, x5, x6, x4, 49, b3 + 9); d42 = b3 + 17
    bd43 = py_d4_block(x3, x1, x2, x6, x4, x5, 49, b3 + 18); d43 = b3 + 26
    b4 = b3 + 27
    b_g = [
        mk2(4, x1, 15), mk2(4, x4, 15), mk2(3, 49, b4), mk2(3, b4 + 2, b4 + 1),
        mk2(3, 12, b4 + 3), mk2(2, x2, x6), mk2(3, b4 + 5, x1), mk2(4, b4 + 6, inv_u126),
        mk2(2, x3, x5), mk2(3, b4 + 8, x1), mk2(4, b4 + 9, inv_u135),
        mk2(2, b4 + 7, b4 + 10), mk2(4, d41, b4 + 11), mk2(2, b4 + 4, b4 + 12),
        mk2(5, i2, 0), mk2(4, i1, b4 + 14), mk2(3, x2, x3), mk2(2, b4 + 16, x4),
        mk2(3, 12, b4 + 17), mk2(4, d42, b4 + 7), mk2(2, b4 + 18, b4 + 19),
        mk2(4, b4 + 15, b4 + 20), mk2(5, i3, 0), mk2(4, i1, b4 + 22),
        mk2(3, x3, x2), mk2(2, b4 + 24, x4), mk2(3, 12, b4 + 25),
        mk2(4, d43, b4 + 10), mk2(2, b4 + 26, b4 + 27), mk2(4, b4 + 23, b4 + 28),
    ]
    g1, g2, g3 = b4 + 13, b4 + 21, b4 + 29
    b5 = b4 + 30
    br1 = py_rho_block(i1, b5); r1 = b5 + 2
    br2 = py_rho_block(i2, b5 + 3); r2 = b5 + 5
    br3 = py_rho_block(i3, b5 + 6); r3 = b5 + 8
    b6 = b5 + 9
    r0_idx = r1 if i1 == 0 else (r2 if i2 == 0 else r3)
    ba = [mkc(a_dih), mk2(2, r0_idx, b6)]
    e1 = b6 + 1 if i1 == 0 else r1
    e2 = b6 + 1 if i2 == 0 else r2
    e3 = b6 + 1 if i3 == 0 else r3
    b7 = b6 + 2
    b_fin = [
        mk2(4, e1, g1), mk2(4, e2, g2), mk2(2, b7, b7 + 1),
        mk2(4, e3, g3), mk2(2, b7 + 2, b7 + 3),
        mk2(5, 45, 0), mk2(4, b7 + 4, b7 + 5), mk2(2, b, b7 + 6),
    ]
    tail = [mk2(3, 12, b7 + 7)] if negate else []
    return p0 + bd + bdih + b_atan + bu1 + bu2 + b_inv_u + bd41 + bd42 + bd43 + b_g + br1 + br2 + br3 + ba + b_fin + tail


def py_mk_euler_taum_nodes(a_dih: F, c0: F, cy: list[F], sig: int) -> list[tuple]:
    t0 = sig % 4
    t1 = (sig // 4) % 4
    t2 = (sig // 16) % 4
    p0 = py_lp_prelude()
    bd = py_lp_delta_block(24)
    b_sol = [
        mk2(4, 1, 2), mk2(4, 0, 51), mk2(4, 52, 14),
        mk2(4, 0, 25), mk2(4, 1, 29), mk2(2, 54, 55),
        mk2(4, 2, 33), mk2(2, 56, 57), mk2(2, 53, 58),
        mk2(5, 59, 0), mk2(4, 45, 60), mk2(11, 61, 0), mk2(4, 62, 14),
    ]
    b0 = 64
    d0 = py_lp_dih_block(0, t0, b0); idx0 = b0 + len(d0) - 1
    b1 = b0 + len(d0)
    d1 = py_lp_dih_block(1, t1, b1); idx1 = b1 + len(d1) - 1
    b2 = b1 + len(d1)
    d2 = py_lp_dih_block(2, t2, b2); idx2 = b2 + len(d2) - 1
    b = b2 + len(d2)
    b_tail = [
        mk2(3, 0, 14), mk2(4, b, 22), mkc(a_dih), mk2(2, b + 1, b + 2),
        mk2(3, 1, 14), mk2(4, b + 4, 22),
        mk2(3, 2, 14), mk2(4, b + 6, 22),
        mk2(4, idx0, b + 3), mk2(4, idx1, b + 5), mk2(2, b + 8, b + 9),
        mk2(4, idx2, b + 7), mk2(2, b + 10, b + 11),
        mk2(2, 63, b + 12), mk2(3, b + 13, 20), mkc(c0), mk2(2, b + 14, b + 15),
    ]
    b_aff = py_append_affine(cy, b + 16, b + 17)
    return p0 + bd + b_sol + d0 + d1 + d2 + b_tail + b_aff


def py_mk_cos_elim_nodes(dih_slot: int, neg_sign: bool, Lc0: F, Ly: list[F], rem_q: F) -> list[tuple]:
    i1, i2, i3, i4, i5, i6 = dih_slot_perm(dih_slot)
    x1, x2, x3, x4, x5, x6 = 6 + i1, 6 + i2, 6 + i3, 6 + i4, 6 + i5, 6 + i6
    p0 = py_lp_prelude()
    b_t0 = [mkc(Lc0), mk2(3, 24, 17)]
    b_t_aff = py_append_affine(Ly, 25, 26)
    t_idx = 25 + len(b_t_aff)
    b = 26 + len(b_t_aff)
    b_poly = [
        mk2(4, t_idx, t_idx),
        mkc(F(1, 39916800)), mk2(4, b, b + 1),
        mkc(F(-1, 362880)), mk2(2, b + 3, b + 2), mk2(4, b, b + 4),
        mkc(F(1, 5040)), mk2(2, b + 6, b + 5), mk2(4, b, b + 7),
        mkc(F(-1, 120)), mk2(2, b + 9, b + 8), mk2(4, b, b + 10),
        mkc(F(1, 6)), mk2(2, b + 12, b + 11), mk2(4, b, b + 13),
        mkc(F(-1)), mk2(2, b + 15, b + 14),
        mk2(4, t_idx, b + 16),
        mkc(rem_q),
        mk2(2, b + 17, b + 18) if neg_sign else mk2(3, b + 17, b + 18),
    ]
    cos_idx = b + 19
    b1 = b + 20
    bu1 = py_ups_block(x1, x2, x6, b1); u1_idx = b1 + 5
    bu2 = py_ups_block(x1, x3, x5, b1 + 6); u2_idx = b1 + 11
    b2 = b1 + 12
    b_su = [mks(u1_idx), mks(u2_idx), mk2(4, b2, b2 + 1)]
    su_idx = b2 + 2
    b3 = b2 + 3
    b_s = [
        mk2(2, 6, 7), mk2(2, b3, 8),
        mk2(2, 9, 10), mk2(2, b3 + 2, 11),
        mk2(2, b3 + 1, b3 + 3),
    ]
    idx_s = b3 + 4
    b4 = b3 + 5
    bd4 = py_d4_block(x1, x2, x3, x4, x5, x6, idx_s, b4)
    d4_idx = b4 + 8
    b5 = b4 + 9
    b_root = [
        mk2(4, cos_idx, su_idx),
        mk2(3, d4_idx, b5) if neg_sign else mk2(3, b5, d4_idx),
    ]
    return p0 + b_t0 + b_t_aff + b_poly + bu1 + bu2 + b_su + b_s + bd4 + b_root


PS = 1 << 96


def pack_q_pqi(q: F) -> tuple[str, str]:
    """Exact bit-for-bit mirror of `OxI.packQR` (`floor(q * 2^96)`, `ceil(q * 2^96)`)."""
    q = F(q)
    n, d = q.numerator, q.denominator
    lo = (n * PS) // d
    hi = -((-n * PS) // d)
    return str(lo), str(hi)


def compile_c_dag(lib: ctypes.CDLL, nodes: list[tuple]) -> ctypes.c_void_p:
    dag = lib.pbhr_dag_new(len(nodes))
    for idx, (op, a, b, val) in enumerate(nodes):
        if op == 7:
            plo, phi = LP_LIT7_PQI[a]
            lib.ox_dag_set_node_pqi(dag, idx, 7, a, 0, plo.encode(), phi.encode())
        elif op == 0:
            plo, phi = pack_q_pqi(val)
            lib.pbhr_dag_set_node(dag, idx, 0, 0, 0, plo.encode(), phi.encode())
        else:
            lib.pbhr_dag_set_node(dag, idx, op, a, b, b"0", b"0")
    return dag


# =========================================================================
# Exact Evaluator + Tree Builder (`LpTree`)
# =========================================================================

def tri_idx(i: int, j: int) -> int:
    if j > i:
        i, j = j, i
    return i * (i + 1) // 2 + j


def delta_x_f(x1: float, x2: float, x3: float, x4: float, x5: float, x6: float) -> float:
    return (
        x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6)
        + x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6)
        + x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6)
        - x1 * x2 * x6 - x1 * x3 * x5 - x2 * x3 * x4 - x4 * x5 * x6
    )


def delta_x4_f(x1: float, x2: float, x3: float, x4: float, x5: float, x6: float) -> float:
    s = x1 + x2 + x3 + x4 + x5 + x6
    return (x5 - x3) * (x2 - x6) + x1 * (s - 2.0 * x1 - 3.0 * x4)


def pick_dih_tag(box: list[tuple[F, F]], k: int) -> int:
    ym = [0.5 * (float(a) + float(b)) for a, b in box]
    xm = [v * v for v in ym]
    rot = cyc_perm(k)
    xp = [xm[i] for i in rot]
    d = delta_x_f(*xm)
    if d <= 0:
        return 0
    t = -delta_x4_f(*xp) / (2.0 * ym[rot[0]] * math.sqrt(d))
    if t > 0.7:
        return 2
    if t < -0.7:
        return 1
    return 0


def eval_emit_box(lib: ctypes.CDLL, ws: ctypes.c_void_p, dag: ctypes.c_void_p,
                  box: list[tuple[F, F]], max_sqrts: int = 2) -> dict:
    ln = (ctypes.c_char_p * 6)(*[str(a.numerator).encode() for a, _ in box])
    ld = (ctypes.c_char_p * 6)(*[str(a.denominator).encode() for a, _ in box])
    hn = (ctypes.c_char_p * 6)(*[str(b.numerator).encode() for _, b in box])
    hd = (ctypes.c_char_p * 6)(*[str(b.denominator).encode() for _, b in box])
    slack = ctypes.c_double(0.0)
    quad_ok = ctypes.c_int(0)
    quad_m = ctypes.c_double(0.0)
    mmask = ctypes.c_int(0)
    cmask = ctypes.c_int(0)
    g_lo = (ctypes.c_double * 6)()
    g_hi = (ctypes.c_double * 6)()
    e_lo = (ctypes.c_double * 21)()
    e_hi = (ctypes.c_double * 21)()
    sqrt_buf = ctypes.create_string_buffer(max(1, max_sqrts) * 4 * 64)
    n_sqrts = ctypes.c_int(0)
    fail_node = ctypes.c_int(-1)
    rc = lib.lp_eval_ybox_emit(
        ws, dag, ln, ld, hn, hd,
        ctypes.byref(slack), ctypes.byref(quad_ok), ctypes.byref(quad_m),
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
                sqrts.append(F(int(raw), SCALE_SQRT))
    return {
        "rc": rc,
        "slack": slack.value,
        "quad_ok": quad_ok.value,
        "quad_m": quad_m.value,
        "mmask": mmask.value,
        "cmask": cmask.value,
        "g_lo": list(g_lo),
        "g_hi": list(g_hi),
        "e_lo": list(e_lo),
        "e_hi": list(e_hi),
        "sqrts": sqrts,
        "fail_node": fail_node.value,
    }


class DagPool:
    def __init__(self, lib: ctypes.CDLL, builder_fn, chooser_fn):
        self.lib = lib
        self.builder_fn = builder_fn
        self.chooser_fn = chooser_fn
        self.cache: dict[int, ctypes.c_void_p] = {}

    def get(self, tag_int: int) -> ctypes.c_void_p:
        if tag_int not in self.cache:
            nodes = self.builder_fn(tag_int)
            self.cache[tag_int] = compile_c_dag(self.lib, nodes)
        return self.cache[tag_int]

    def free_all(self) -> None:
        for d in self.cache.values():
            self.lib.pbhr_dag_free(d)
        self.cache.clear()


def build_lp_tree(lib: ctypes.CDLL, ws: ctypes.c_void_p, pool: DagPool,
                  root_box: list[tuple[F, F]], sym_pairs: list[tuple[int, int]],
                  *, use_monopin: bool = True, use_concave: bool = True,
                  use_quadcert: bool = True, max_leaves: int = 5000) -> tuple[dict, dict]:
    stats = {
        "leaves": 0, "k2t": 0, "quad": 0, "monoPin": 0, "concaveSplit": 0,
        "bisect": 0, "symPrune": 0, "max_depth": 0, "min_slack": float("inf"),
        "tags_used": set(),
    }

    def rec(box: list[tuple[F, F]], depth: int, sp: list[tuple[int, int]]) -> dict:
        if depth > stats["max_depth"]:
            stats["max_depth"] = depth
        for a, b in sp:
            if box[b][1] < box[a][0]:
                stats["symPrune"] += 1
                return {"kind": "symPrune", "a": a, "b": b}

        tag_int = pool.chooser_fn(box)
        res = eval_emit_box(lib, ws, pool.get(tag_int), box)
        if res["rc"] == 0 and tag_int != 0:
            tag_int = 0
            res = eval_emit_box(lib, ws, pool.get(0), box)

        rc = res["rc"]
        if rc == 2:
            stats["leaves"] += 1
            stats["k2t"] += 1
            stats["tags_used"].add(tag_int)
            stats["min_slack"] = min(stats["min_slack"], res["slack"])
            if stats["leaves"] > max_leaves:
                raise RuntimeError(f"Exceeded max_leaves={max_leaves}")
            return {"kind": "k2t", "tags": tag_int, "sqrts": res["sqrts"]}

        if use_quadcert and rc == 1 and res["quad_ok"] == 1:
            stats["leaves"] += 1
            stats["quad"] += 1
            stats["tags_used"].add(tag_int)
            stats["min_slack"] = min(stats["min_slack"], res["quad_m"])
            if stats["leaves"] > max_leaves:
                raise RuntimeError(f"Exceeded max_leaves={max_leaves}")
            return {"kind": "quad", "tags": tag_int, "sqrts": res["sqrts"]}

        if use_monopin and rc == 1 and res["mmask"] != 0:
            # Pick widest monotone active dimension to pin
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
                stats["tags_used"].add(tag_int)
                nb = list(box)
                v = box[best_k][1] if best_to_hi else box[best_k][0]
                nb[best_k] = (v, v)
                nsp = [p for p in sp if (p[0] != best_k if best_to_hi else p[1] != best_k)]
                child = rec(nb, depth + 1, nsp)
                return {
                    "kind": "monoPin", "dim": best_k, "toHi": best_to_hi,
                    "tags": tag_int, "sqrts": res["sqrts"], "child": child,
                }

        if use_concave and rc == 1 and res["cmask"] != 0:
            best_c, best_w = -1, -1.0
            for k in range(6):
                wk = float(box[k][1] - box[k][0])
                if wk > 0 and (res["cmask"] & (1 << k)) and wk > best_w:
                    best_w, best_c = wk, k
            if best_c >= 0:
                stats["concaveSplit"] += 1
                stats["tags_used"].add(tag_int)
                blo = list(box); blo[best_c] = (box[best_c][0], box[best_c][0])
                bhi = list(box); bhi[best_c] = (box[best_c][1], box[best_c][1])
                lo_ch = rec(blo, depth + 1, [p for p in sp if p[1] != best_c])
                hi_ch = rec(bhi, depth + 1, [p for p in sp if p[0] != best_c])
                return {
                    "kind": "concaveSplit", "dim": best_c, "tags": tag_int,
                    "sqrts": res["sqrts"], "lo": lo_ch, "hi": hi_ch,
                }

        # Bisect widest weighted dimension
        w = [0.5 * float(hi - lo) for lo, hi in box]
        best_k, best_sc = -1, -1.0
        for k in range(6):
            if w[k] <= 0:
                continue
            if rc == 1:
                gk = max(abs(res["g_lo"][k]), abs(res["g_hi"][k]))
                hc = sum(
                    max(abs(res["e_lo"][tri_idx(k, j)]), abs(res["e_hi"][tri_idx(k, j)])) * w[j]
                    for j in range(6) if w[j] > 0
                )
                sc = gk * w[k] + 0.5 * w[k] * hc
            else:
                sc = w[k]
            if sc > best_sc:
                best_sc, best_k = sc, k
        if best_k < 0 or depth >= 45:
            raise RuntimeError(f"Failed to split at depth={depth}, box={box}, fail_node={res['fail_node']}")

        stats["bisect"] += 1
        mid = (box[best_k][0] + box[best_k][1]) / 2
        b1 = list(box); b1[best_k] = (box[best_k][0], mid)
        b2 = list(box); b2[best_k] = (mid, box[best_k][1])
        l_ch = rec(b1, depth + 1, sp)
        r_ch = rec(b2, depth + 1, sp)
        return {"kind": "bisect", "dim": best_k, "cut": mid, "l": l_ch, "r": r_ch}

    tree = rec(root_box, 0, sym_pairs)
    return tree, stats


def tree_eval_count(node: dict) -> int:
    k = node["kind"]
    if k in ("k2t", "quad"):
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


def tree_leaf_count(node: dict) -> int:
    k = node["kind"]
    if k in ("k2t", "quad"):
        return 1
    if k == "symPrune":
        return 0
    if k == "monoPin":
        return tree_leaf_count(node["child"])
    if k == "concaveSplit":
        return tree_leaf_count(node["lo"]) + tree_leaf_count(node["hi"])
    if k == "bisect":
        return tree_leaf_count(node["l"]) + tree_leaf_count(node["r"])
    raise ValueError(k)


def split_tree_into_shards(box: list[tuple[F, F]], tree: dict, max_evals: int) -> tuple[dict, list[dict]]:
    """Split a large `LpTree` along top-level `bisect` nodes into shards each with <= `max_evals`
    evaluations. Returns `(dispatch_tree, shards)` where each shard has `{id, box, tree, leaves, evals}`."""
    shards: list[dict] = []

    def rec(cur_box: list[tuple[F, F]], node: dict) -> dict:
        ev = tree_eval_count(node)
        if node["kind"] == "bisect" and ev > max_evals:
            dim = node["dim"]
            cut = node["cut"]
            b1 = list(cur_box); b1[dim] = (cur_box[dim][0], cut)
            b2 = list(cur_box); b2[dim] = (cut, cur_box[dim][1])
            dl = rec(b1, node["l"])
            dr = rec(b2, node["r"])
            return {"kind": "bisect", "dim": dim, "cut": cut, "l": dl, "r": dr}
        sid = len(shards)
        shards.append({
            "id": sid, "box": cur_box, "tree": node,
            "leaves": tree_leaf_count(node), "evals": ev,
        })
        return {"kind": "shard", "id": sid}

    dispatch = rec(box, tree)
    return dispatch, shards


# =========================================================================
# Lean Formatting Helpers
# =========================================================================

def qr_lit(q: F) -> str:
    q = F(q)
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


def qr_list_lit(qs: list[F]) -> str:
    if not qs:
        return "[]"
    return "[" + ", ".join(qr_lit(q) for q in qs) + "]"


def vec6_lit(qs: list[F]) -> str:
    assert len(qs) == 6
    return "vec6 " + " ".join(qr_lit(q) for q in qs)


def box_lit(box: list[tuple[F, F]]) -> str:
    lo = vec6_lit([a for a, _ in box])
    hi = vec6_lit([b for _, b in box])
    return f"⟨{lo}, {hi}⟩"


def format_lp_tree(node: dict, indent: int = 2) -> str:
    pad = " " * indent
    k = node["kind"]
    if k == "k2t":
        return f"{pad}.k2t {node['tags']} {qr_list_lit(node['sqrts'])}"
    if k == "quad":
        return f"{pad}.quad {node['tags']} {qr_list_lit(node['sqrts'])}"
    if k == "symPrune":
        return f"{pad}.symPrune {node['a']} {node['b']}"
    if k == "monoPin":
        th = "true" if node["toHi"] else "false"
        ch = format_lp_tree(node["child"], indent + 1)
        return f"{pad}.monoPin {node['dim']} {th} {node['tags']} {qr_list_lit(node['sqrts'])} (\n{ch})"
    if k == "concaveSplit":
        lo_s = format_lp_tree(node["lo"], indent + 1)
        hi_s = format_lp_tree(node["hi"], indent + 1)
        return (
            f"{pad}.concaveSplit {node['dim']} {node['tags']} {qr_list_lit(node['sqrts'])} (\n"
            f"{lo_s}) (\n{hi_s})"
        )
    if k == "bisect":
        l_s = format_lp_tree(node["l"], indent + 1)
        r_s = format_lp_tree(node["r"], indent + 1)
        return f"{pad}.bisect {node['dim']} {qr_lit(node['cut'])} (\n{l_s}) (\n{r_s})"
    raise ValueError(k)


def emit_batched_tree_section(
    prefix: str,
    adapter_expr: str,
    root_box_name: str,
    root_tree_name: str,
    cert_thm_name: str,
    root_box: list[tuple[F, F]],
    tree: dict,
    *,
    max_batch_evals: int = 7,
) -> str:
    """Emit a tree + proof decomposed into <= `max_batch_evals` `by decide` micro-batches
    with materialized `CBox6` boxes (zero nested closures, < 600 MB peak RSS)."""
    decls: list[str] = []
    counter = [0]

    def fresh() -> int:
        i = counter[0]
        counter[0] += 1
        return i

    def rec(cur_box: list[tuple[F, F]], node: dict, is_root: bool) -> tuple[str, str, str]:
        ev = tree_eval_count(node)
        if ev <= max_batch_evals or node["kind"] in ("k2t", "quad", "symPrune"):
            idx = fresh()
            xname = root_box_name if is_root else f"{prefix}_x{idx}"
            tname = root_tree_name if is_root else f"{prefix}_t{idx}"
            hname = cert_thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{vis}noncomputable def {tname} : LpTree :=\n{format_lp_tree(node)}")
            decls.append(f"{vis}theorem {hname} : checkLpTree ({adapter_expr}) [] {xname} {tname} = true := by decide")
            return xname, tname, hname

        k = node["kind"]
        if k == "bisect":
            dim, cut = node["dim"], node["cut"]
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            xL, tL, hL = rec(bL, node["l"], False)
            xR, tR, hR = rec(bR, node["r"], False)
            idx = fresh()
            xname = root_box_name if is_root else f"{prefix}_x{idx}"
            tname = root_tree_name if is_root else f"{prefix}_t{idx}"
            hname = cert_thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{vis}noncomputable def {tname} : LpTree := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : checkLpTree ({adapter_expr}) [] {xname} {tname} = true :=\n"
                f"  checkLpTree_bisect_eq {xL} {xR} (by decide) {hL} {hR}"
            )
            return xname, tname, hname

        if k == "monoPin":
            dim, to_hi = node["dim"], node["toHi"]
            th = "true" if to_hi else "false"
            bC = list(cur_box)
            v = cur_box[dim][1] if to_hi else cur_box[dim][0]
            bC[dim] = (v, v)
            xC, tC, hC = rec(bC, node["child"], False)
            idx = fresh()
            xname = root_box_name if is_root else f"{prefix}_x{idx}"
            tname = root_tree_name if is_root else f"{prefix}_t{idx}"
            hname = cert_thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"{vis}noncomputable def {tname} : LpTree := .monoPin {dim} {th} {node['tags']} {qr_list_lit(node['sqrts'])} {tC}"
            )
            decls.append(
                f"{vis}theorem {hname} : checkLpTree ({adapter_expr}) [] {xname} {tname} = true :=\n"
                f"  checkLpTree_monoPin_eq {xC} (by decide) {hC}"
            )
            return xname, tname, hname

        if k == "concaveSplit":
            dim = node["dim"]
            bLo = list(cur_box); bLo[dim] = (cur_box[dim][0], cur_box[dim][0])
            bHi = list(cur_box); bHi[dim] = (cur_box[dim][1], cur_box[dim][1])
            xLo, tLo, hLo = rec(bLo, node["lo"], False)
            xHi, tHi, hHi = rec(bHi, node["hi"], False)
            idx = fresh()
            xname = root_box_name if is_root else f"{prefix}_x{idx}"
            tname = root_tree_name if is_root else f"{prefix}_t{idx}"
            hname = cert_thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"{vis}noncomputable def {tname} : LpTree := .concaveSplit {dim} {node['tags']} {qr_list_lit(node['sqrts'])} {tLo} {tHi}"
            )
            decls.append(
                f"{vis}theorem {hname} : checkLpTree ({adapter_expr}) [] {xname} {tname} = true :=\n"
                f"  checkLpTree_concaveSplit_eq {xLo} {xHi} (by decide) {hLo} {hHi}"
            )
            return xname, tname, hname

        raise ValueError(k)

    rec(root_box, tree, True)
    return "\n".join(decls) + "\n"


def corrupt_first_leaf_sqrt(node: dict) -> dict:
    """Deep-copy tree and double the first `s0` sqrt bracket to produce an invalid certificate."""
    k = node["kind"]
    out = dict(node)
    if k in ("k2t", "quad"):
        sqs = list(node["sqrts"])
        assert sqs, "expected non-empty sqrts for corruption"
        sqs[0] = sqs[0] * 2
        out["sqrts"] = sqs
        return out
    if k == "monoPin":
        out["child"] = corrupt_first_leaf_sqrt(node["child"])
        return out
    if k == "concaveSplit":
        out["lo"] = corrupt_first_leaf_sqrt(node["lo"])
        return out
    if k == "bisect":
        out["l"] = corrupt_first_leaf_sqrt(node["l"])
        return out
    return out


# =========================================================================
# Wave W0 Emission Pipeline
# =========================================================================

def emit_w0(out_dir: Path, dylib_path: Path, summary_json_path: Path) -> dict:
    lib = load_c_lib(dylib_path)
    ws = lib.pbhr_ws_new()
    out_dir.mkdir(parents=True, exist_ok=True)

    lo2, hi252 = F(2), F(63, 25)
    B2 = (lo2, hi252)
    B252_301 = (hi252, F(301, 100))
    B252_S8 = (hi252, SQRT8_HI)
    Z6 = [F(0)] * 6

    in_hash = hashlib.sha256(b"LP-W0-COMPACT-KIT:3862621143_side:4667071578:181212899_1").hexdigest()
    hdr = emit.make_header(GENERATOR_ID, in_hash, note="Zero-Mathlib LpCompact Wave W0 certificates")

    summary: dict = {"files": [], "debts": {}}

    def write_cert_file(filename: str, body: str, extra_imports: list[str] | None = None) -> Path:
        path = out_dir / filename
        imps = [CORE_IMPORT] + (extra_imports or [])
        imp_block = "\n".join(f"import {m}" for m in imps)
        src = (
            hdr
            + imp_block
            + "\n\nnamespace Kepler.Nli.LpCompact.W0\n\n"
            + "open OxI\n"
            + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
            + "open Kepler.Nli.Engines.LpCompact\n\n"
            + "set_option autoImplicit false\n"
            + "set_option maxRecDepth 200000\n"
            + "set_option maxHeartbeats 8000000\n\n"
            + body
            + "\nend Kepler.Nli.LpCompact.W0\n"
        )
        sha = emit.write_lean_file(path, src, max_lines=2000, forbid_heavy_imports=True)
        n_lines = len(src.splitlines())
        summary["files"].append({"file": str(path), "lines": n_lines, "sha256": sha})
        print(f"  wrote {path.name}: {n_lines} lines (sha256={sha[:12]}...)")
        return path

    # -----------------------------------------------------------------
    # 1. `nliLp_3862621143_side` (`lpIneqStatement_098`)
    # -----------------------------------------------------------------
    print("=== Building Wave W0 Debt 1: nliLp_3862621143_side ===")
    a98 = F(-453, 1000)
    c98 = F(777, 2000)
    b98_0 = [B2, B2, B2, B2, B252_301, B2]
    b98_1 = [B2, B2, B2, B2, (hi252, hi252), B2]
    b98_2 = [B2, B2, B2, B2, (hi252, hi252), (lo2, lo2)]
    b98_3 = [B2, (lo2, lo2), B2, B2, (hi252, hi252), (lo2, lo2)]
    b98_4 = [B2, (lo2, lo2), (lo2, lo2), B2, (hi252, hi252), (lo2, lo2)]

    p98_s1 = DagPool(lib, lambda _: py_mk_clean_deriv_nodes(1, False, a98), lambda _: 0)
    t98_s1, st98_s1 = build_lp_tree(lib, ws, p98_s1, b98_0, [])
    p98_s1.free_all()

    p98_s2 = DagPool(lib, lambda _: py_mk_clean_deriv_nodes(2, False, a98), lambda _: 0)
    t98_s2, st98_s2 = build_lp_tree(lib, ws, p98_s2, b98_1, [])
    p98_s2.free_all()

    p98_s3 = DagPool(lib, lambda tag: py_mk_dirty_deriv_nodes(1, False, a98, tag), lambda b: pick_dih_tag(b, 1))
    t98_s3, st98_s3 = build_lp_tree(lib, ws, p98_s3, b98_2, [])
    p98_s3.free_all()

    p98_s4 = DagPool(lib, lambda tag: py_mk_dirty_deriv_nodes(2, False, a98, tag), lambda b: pick_dih_tag(b, 2))
    t98_s4, st98_s4 = build_lp_tree(lib, ws, p98_s4, b98_3, [])
    p98_s4.free_all()

    p98_s5 = DagPool(
        lib,
        lambda sig: py_mk_euler_taum_nodes(a98, c98, Z6, sig),
        lambda b: pick_dih_tag(b, 0) + 4 * pick_dih_tag(b, 1) + 16 * pick_dih_tag(b, 2),
    )
    t98_s5, st98_s5 = build_lp_tree(lib, ws, p98_s5, b98_4, [])
    p98_s5.free_all()

    tot98 = sum(s["leaves"] for s in (st98_s1, st98_s2, st98_s3, st98_s4, st98_s5))
    print(f"  3862621143_side: total={tot98}L "
          f"(s1={st98_s1['leaves']}L, s2={st98_s2['leaves']}L, s3={st98_s3['leaves']}L, "
          f"s4={st98_s4['leaves']}L, s5={st98_s5['leaves']}L, "
          f"evals={sum(tree_eval_count(t) for t in (t98_s1, t98_s2, t98_s3, t98_s4, t98_s5))})")
    summary["debts"]["nliLp_3862621143_side"] = {
        "total_leaves": tot98,
        "stages": [
            {"name": "s1_clean_y5", "leaves": st98_s1["leaves"], "evals": tree_eval_count(t98_s1)},
            {"name": "s2_clean_y6", "leaves": st98_s2["leaves"], "evals": tree_eval_count(t98_s2)},
            {"name": "s3_dirty_y2", "leaves": st98_s3["leaves"], "evals": tree_eval_count(t98_s3), "tags": sorted(st98_s3["tags_used"])},
            {"name": "s4_dirty_y3", "leaves": st98_s4["leaves"], "evals": tree_eval_count(t98_s4), "tags": sorted(st98_s4["tags_used"])},
            {"name": "s5_euler2d",  "leaves": st98_s5["leaves"], "evals": tree_eval_count(t98_s5), "tags": sorted(st98_s5["tags_used"])},
        ],
    }

    body98 = (
        f"noncomputable def a98 : QR := {qr_lit(a98)}\n"
        f"noncomputable def c98 : QR := {qr_lit(c98)}\n"
        f"noncomputable def cyZero : Fin 6 → QR := {vec6_lit(Z6)}\n\n"
        + emit_batched_tree_section("c98s1", "mkCleanDerivAdapter 1 false a98", "box98_s1", "tree98_s1", "cert98_s1", b98_0, t98_s1) + "\n"
        + emit_batched_tree_section("c98s2", "mkCleanDerivAdapter 2 false a98", "box98_s2", "tree98_s2", "cert98_s2", b98_1, t98_s2) + "\n"
        + emit_batched_tree_section("c98s3", "mkDirtyDerivAdapter 1 false a98", "box98_s3", "tree98_s3", "cert98_s3", b98_2, t98_s3) + "\n"
        + emit_batched_tree_section("c98s4", "mkDirtyDerivAdapter 2 false a98", "box98_s4", "tree98_s4", "cert98_s4", b98_3, t98_s4) + "\n"
        + emit_batched_tree_section("c98s5", "mkEulerTaumAdapter a98 c98 cyZero", "box98_s5", "tree98_s5", "cert98_s5", b98_4, t98_s5)
    )
    write_cert_file("Cert3862621143Side.lean", body98)

    # -----------------------------------------------------------------
    # 2. `nliLp_4667071578` (`lpIneqStatement_086`)
    # -----------------------------------------------------------------
    print("=== Building Wave W0 Debt 2: nliLp_4667071578 ===")
    a86 = F(-507, 1000)
    c86 = F(724, 1000)
    b86_0 = [B2, B2, B2, B2, B2, B2]
    b86_1 = [B2, B2, B2, B2, (lo2, lo2), (lo2, lo2)]
    b86_2 = [B2, (lo2, lo2), (lo2, lo2), B2, (lo2, lo2), (lo2, lo2)]
    b86_3 = [B2, (lo2, lo2), (lo2, lo2), (hi252, hi252), (lo2, lo2), (lo2, lo2)]

    p86_s1 = DagPool(lib, lambda _: py_mk_clean_deriv_nodes(1, False, a86), lambda _: 0)
    t86_s1, st86_s1 = build_lp_tree(lib, ws, p86_s1, b86_0, [])
    p86_s1.free_all()

    p86_s2 = DagPool(lib, lambda tag: py_mk_dirty_deriv_nodes(1, False, a86, tag), lambda b: pick_dih_tag(b, 1))
    t86_s2, st86_s2 = build_lp_tree(lib, ws, p86_s2, b86_1, [])
    p86_s2.free_all()

    p86_s3 = DagPool(lib, lambda _: py_mk_clean_deriv_nodes(0, True, a86), lambda _: 0)
    t86_s3, st86_s3 = build_lp_tree(lib, ws, p86_s3, b86_2, [])
    p86_s3.free_all()

    p86_s4 = DagPool(
        lib,
        lambda sig: py_mk_euler_taum_nodes(a86, c86, Z6, sig),
        lambda b: pick_dih_tag(b, 0) + 4 * pick_dih_tag(b, 1) + 16 * pick_dih_tag(b, 2),
    )
    t86_s4, st86_s4 = build_lp_tree(lib, ws, p86_s4, b86_3, [])
    p86_s4.free_all()

    tot86 = sum(s["leaves"] for s in (st86_s1, st86_s2, st86_s3, st86_s4))
    print(f"  4667071578: total={tot86}L "
          f"(s1={st86_s1['leaves']}L, s2={st86_s2['leaves']}L, s3={st86_s3['leaves']}L, s4={st86_s4['leaves']}L, "
          f"evals={sum(tree_eval_count(t) for t in (t86_s1, t86_s2, t86_s3, t86_s4))})")
    summary["debts"]["nliLp_4667071578"] = {
        "total_leaves": tot86,
        "stages": [
            {"name": "s1_clean_y5", "leaves": st86_s1["leaves"], "evals": tree_eval_count(t86_s1)},
            {"name": "s2_dirty_y2", "leaves": st86_s2["leaves"], "evals": tree_eval_count(t86_s2), "tags": sorted(st86_s2["tags_used"])},
            {"name": "s3_clean_y4_neg", "leaves": st86_s3["leaves"], "evals": tree_eval_count(t86_s3)},
            {"name": "s4_euler1d", "leaves": st86_s4["leaves"], "evals": tree_eval_count(t86_s4), "tags": sorted(st86_s4["tags_used"])},
        ],
    }

    body86 = (
        f"noncomputable def a86 : QR := {qr_lit(a86)}\n"
        f"noncomputable def c86 : QR := {qr_lit(c86)}\n"
        f"noncomputable def cyZero86 : Fin 6 → QR := {vec6_lit(Z6)}\n\n"
        + emit_batched_tree_section("c86s1", "mkCleanDerivAdapter 1 false a86", "box86_s1", "tree86_s1", "cert86_s1", b86_0, t86_s1) + "\n"
        + emit_batched_tree_section("c86s2", "mkDirtyDerivAdapter 1 false a86", "box86_s2", "tree86_s2", "cert86_s2", b86_1, t86_s2) + "\n"
        + emit_batched_tree_section("c86s3", "mkCleanDerivAdapter 0 true a86", "box86_s3", "tree86_s3", "cert86_s3", b86_2, t86_s3) + "\n"
        + emit_batched_tree_section("c86s4", "mkEulerTaumAdapter a86 c86 cyZero86", "box86_s4", "tree86_s4", "cert86_s4", b86_3, t86_s4)
    )
    write_cert_file("Cert4667071578.lean", body86)

    # -----------------------------------------------------------------
    # 3. `nliLp_181212899_1` (`lpIneqStatement_048`) via `-sin(L - pi/2)` CosElim!
    #    (Also closes `181212899_3` & `181212899_5` as 0-leaf boundary faces,
    #     and removes inherited `sorryAx` from `181212899_0/2/4`!)
    # -----------------------------------------------------------------
    print("=== Building Wave W0 Debt 3: nliLp_181212899_1 (CosElim) ===")
    # dihY - 1.448 - 0.266*(y1-2) + 0.295*(y3-2) + 0.57*(y2-2) - 0.745*(y4-2.52) + 0.268*(y6-2) + 0.385*(y5-2.52) > 0
    # <=> dihY > Lc0 + sum Ly_k * y_k
    Lc0_48 = F(1448, 1000) - F(266, 1000)*2 + F(57, 100)*2 + F(295, 1000)*2 - F(745, 1000)*hi252 + F(385, 1000)*hi252 + F(268, 1000)*2
    Ly_48 = [F(266, 1000), F(-57, 100), F(-295, 1000), F(745, 1000), F(-385, 1000), F(-268, 1000)]
    rem_48 = F(15, 10**12)  # |L - pi/2| <= 0.832 => 0.832^13 / 13! = 1.48e-11 <= 1.5e-11
    b48 = [B2, B2, B2, B252_S8, B252_S8, B2]

    p48 = DagPool(lib, lambda _: py_mk_cos_elim_nodes(0, False, Lc0_48, Ly_48, rem_48), lambda _: 0)
    t48, st48 = build_lp_tree(lib, ws, p48, b48, [])
    p48.free_all()

    tot48_evals = tree_eval_count(t48)
    print(f"  181212899_1: leaves={st48['leaves']}L (k2t={st48['k2t']}, quad={st48['quad']}, "
          f"monoPin={st48['monoPin']}, concSplit={st48['concaveSplit']}, total_evals={tot48_evals}, "
          f"min_sl={st48['min_slack']:+.2e})")

    # Split into balanced shards of <= 350 evals each so every shard compiles fast (< 2 min, < 500 MB RSS)
    dispatch48, shards48 = split_tree_into_shards(b48, t48, max_evals=350)
    print(f"  Sharded 181212899_1 into {len(shards48)} shards: "
          + ", ".join(f"S{s['id']}({s['leaves']}L/{s['evals']}ev)" for s in shards48))

    summary["debts"]["nliLp_181212899_1"] = {
        "total_leaves": st48["leaves"],
        "k2t": st48["k2t"],
        "quad": st48["quad"],
        "monoPin": st48["monoPin"],
        "concaveSplit": st48["concaveSplit"],
        "total_evals": tot48_evals,
        "min_slack": st48["min_slack"],
        "Lc0": str(Lc0_48),
        "Ly": [str(x) for x in Ly_48],
        "rem": str(rem_48),
        "dispatch": dispatch48,
        "shards": [{"id": s["id"], "leaves": s["leaves"], "evals": s["evals"]} for s in shards48],
    }

    for sh in shards48:
        sid = sh["id"]
        body_sh = (
            f"noncomputable def Lc0_48_s{sid} : QR := {qr_lit(Lc0_48)}\n"
            f"noncomputable def Ly_48_s{sid} : Fin 6 → QR := {vec6_lit(Ly_48)}\n"
            f"noncomputable def rem_48_s{sid} : QR := {qr_lit(rem_48)}\n\n"
            + emit_batched_tree_section(
                f"c48s{sid}",
                f"mkCosElimAdapter 0 false Lc0_48_s{sid} Ly_48_s{sid} rem_48_s{sid}",
                f"box48_s{sid}", f"tree48_s{sid}", f"cert48_s{sid}",
                sh["box"], sh["tree"],
                max_batch_evals=9,
            )
        )
        write_cert_file(f"Cert181212899S{sid}.lean", body_sh)

    # -----------------------------------------------------------------
    # 4. Negative Controls (`NegCtl.lean`) — 3 distinct `= false` checks
    # -----------------------------------------------------------------
    print("=== Building Wave W0 Negative Controls (NegCtl.lean) ===")
    c98_tight = c98 - F(2, 1000)
    t86_bad_sqrt = corrupt_first_leaf_sqrt(t86_s4)
    Lc0_48_tight = Lc0_48 + F(5, 1000)

    body_neg = f"""/-- Negative control 1: tighten `3862621143_side` constant by `-0.002`;
the exact 2D EulerTaum certificate tree must be REJECTED (`= false`). -/
noncomputable def c98_neg_tight : QR := {qr_lit(c98_tight)}

theorem negCtl_3862621143_tight :
    checkLpTree (mkEulerTaumAdapter a98 c98_neg_tight cyZero) [] box98_s5 tree98_s5 = false := by
  decide

/-- Negative control 2: corrupt the first leaf's `sqrt(Delta)` bracket on `4667071578` 1D face;
`dSqrtOK` must REJECT the tree (`= false`). -/
noncomputable def tree86_bad_sqrt : LpTree :=
{format_lp_tree(t86_bad_sqrt)}

theorem negCtl_4667071578_bad_sqrt :
    checkLpTree (mkEulerTaumAdapter a86 c86 cyZero86) [] box86_s4 tree86_bad_sqrt = false := by
  decide

/-- Negative control 3: tighten `181212899_1` CosElim target `Lc0` by `+0.005` on Shard 0;
the zero-`atan` CosElim checker must REJECT (`= false`). -/
noncomputable def Lc0_48_neg_tight : QR := {qr_lit(Lc0_48_tight)}

theorem negCtl_181212899_tight :
    checkLpTree (mkCosElimAdapter 0 false Lc0_48_neg_tight Ly_48_s0 rem_48_s0) [] box48_s0 tree48_s0 = false := by
  decide
"""
    write_cert_file(
        "NegCtl.lean",
        body_neg,
        extra_imports=[
            "Kepler.Nli.LpCompact.W0.Cert3862621143Side",
            "Kepler.Nli.LpCompact.W0.Cert4667071578",
            "Kepler.Nli.LpCompact.W0.Cert181212899S0",
        ],
    )

    lib.pbhr_ws_free(ws)

    # Check git policy threshold (<= 20 files and <= 5,000 lines)
    n_files = len(summary["files"])
    n_lines = sum(f["lines"] for f in summary["files"])
    policy = emit.check_git_policy(n_files, n_lines)
    summary["total_files"] = n_files
    summary["total_lines"] = n_lines
    summary["git_policy"] = policy
    print(f"=== W0 Emission complete: {n_files} files, {n_lines} total lines -> git_policy={policy} ===")

    # Convert Fraction objects in dispatch tree to string for JSON serialization
    def json_clean(obj):
        if isinstance(obj, F):
            return f"{obj.numerator}/{obj.denominator}"
        if isinstance(obj, dict):
            return {k: json_clean(v) for k, v in obj.items()}
        if isinstance(obj, list):
            return [json_clean(v) for v in obj]
        if isinstance(obj, set):
            return sorted(obj)
        return obj

    summary_json_path.write_text(json.dumps(json_clean(summary), indent=2), encoding="utf-8")
    return summary


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit zero-Mathlib LpCompact Wave W0 certificates.")
    ap.add_argument(
        "--out-dir",
        type=Path,
        default=REPO_ROOT / "lean" / "Kepler" / "Nli" / "LpCompact" / "W0",
    )
    ap.add_argument(
        "--dylib",
        type=Path,
        default=REPO_ROOT / "codegen" / "nli_lp_compact" / "liblp_k2t_emit.dylib",
    )
    ap.add_argument(
        "--summary-json",
        type=Path,
        default=REPO_ROOT / "codegen" / "nli_lp_compact" / "w0_emit_summary.json",
    )
    args = ap.parse_args()
    emit_w0(args.out_dir, args.dylib, args.summary_json)
    return 0


if __name__ == "__main__":
    sys.exit(main())
