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
    p0 = E.py_lp_prelude()
    body = [
        mk2(2, 7, 8), mk2(3, 24, 6), mk2(3, 25, 9), mk2(2, 10, 11), mk2(2, 26, 27),
        mk2(3, 6, 7), mk2(2, 29, 8), mk2(2, 30, 9), mk2(3, 31, 10), mk2(2, 32, 11),
        mk2(2, 6, 7), mk2(3, 34, 8), mk2(2, 35, 9), mk2(2, 36, 10), mk2(3, 37, 11),
        mk2(4, 6, 9), mk2(4, 39, 28),
        mk2(4, 7, 10), mk2(4, 41, 33),
        mk2(4, 8, 11), mk2(4, 43, 38),
        mk2(2, 40, 42), mk2(2, 45, 44),
        mk2(4, 7, 8), mk2(4, 47, 9),
        mk2(4, 6, 8), mk2(4, 49, 10),
        mk2(4, 6, 7), mk2(4, 51, 11),
        mk2(4, 10, 11), mk2(4, 9, 53),
        mk2(2, 48, 50), mk2(2, 52, 54), mk2(2, 55, 56),
        mk2(3, 46, 57),
        mk2(4, 6, 28), mk2(3, 59, 39), mk2(3, 60, 47), mk2(2, 61, 41), mk2(2, 62, 43), mk2(3, 63, 53),
        mk2(4, 64, 64),
        mkc(r_sq), mk2(4, 66, 16), mk2(4, 67, 6), mk2(4, 68, 58),
        mk2(3, 65, 69),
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
    if k in ("k2t", "quad", "disj"):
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


def build_disj_tree(lib, ws, pools: list, root_box, sym_pairs, max_leaves=4000):
    stats = {"leaves": 0, "evals": 0, "by_dag": [0] * len(pools), "symPrune": 0}
    def rec(box, depth, sp):
        for a, b in sp:
            if box[b][1] < box[a][0]:
                stats["symPrune"] += 1
                return {"kind": "symPrune", "a": a, "b": b}
        res0 = None
        for idx, pool in enumerate(pools):
            tag = pool.chooser_fn(box)
            res = E.eval_emit_box(lib, ws, pool.get(tag), box)
            if res["rc"] == 0 and tag != 0:
                tag = 0
                res = E.eval_emit_box(lib, ws, pool.get(0), box)
            if res["rc"] == 2:
                stats["leaves"] += 1; stats["evals"] += 1; stats["by_dag"][idx] += 1
                if stats["leaves"] > max_leaves:
                    raise RuntimeError(f"max_leaves {max_leaves}")
                return {"kind": "disj", "dagIdx": idx, "leaf": {"kind": "k2t", "tags": tag, "sqrts": res["sqrts"]}}
            if res["rc"] == 1 and res["quad_ok"] == 1:
                stats["leaves"] += 1; stats["evals"] += 1; stats["by_dag"][idx] += 1
                if stats["leaves"] > max_leaves:
                    raise RuntimeError(f"max_leaves {max_leaves}")
                return {"kind": "disj", "dagIdx": idx, "leaf": {"kind": "quad", "tags": tag, "sqrts": res["sqrts"]}}
            if idx == 0:
                res0 = res
        w = [0.5 * float(hi - lo) for lo, hi in box]
        best_k, best_sc = -1, -1.0
        for k in range(6):
            if w[k] <= 0:
                continue
            if res0 is not None and res0["rc"] == 1:
                gk = max(abs(res0["g_lo"][k]), abs(res0["g_hi"][k]))
                hc = sum(
                    max(abs(res0["e_lo"][E.tri_idx(k, j)]), abs(res0["e_hi"][E.tri_idx(k, j)])) * w[j]
                    for j in range(6) if w[j] > 0
                )
                sc = gk * w[k] + 0.5 * w[k] * hc
            else:
                sc = w[k] * (1.5 if k >= 3 else 1.0)
            if sc > best_sc:
                best_sc, best_k = sc, k
        if best_k < 0 or depth >= 45:
            raise RuntimeError(f"depth/dim fail at {box}")
        cut = (box[best_k][0] + box[best_k][1]) / 2
        bL = list(box); bL[best_k] = (box[best_k][0], cut)
        bR = list(box); bR[best_k] = (cut, box[best_k][1])
        return {"kind": "bisect", "dim": best_k, "cut": cut, "l": rec(bL, depth+1, sp), "r": rec(bR, depth+1, sp)}
    t = rec(root_box, 0, sym_pairs)
    return t, stats


# =============================================================================
# Lean emission helpers (codegen/lib/emit.py compliant!)
# =============================================================================

def mkQ_lit(f: F) -> str:
    return f"(mkQ ({f.numerator}) {f.denominator})" if f.numerator < 0 else f"(mkQ {f.numerator} {f.denominator})"


def sp_lit(sp: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in sp) + "]"


def emit_flat56_batched(
    prefix: str, adapters_expr: str, box_name: str, tree_name: str, thm_name: str,
    root_box: list[tuple[F, F]], tree: dict, sym_pairs: list[tuple[int, int]],
    max_batch_evals: int = 8,
    direct: bool = False,
) -> str:
    decls: list[str] = []
    counter = [0]
    def fresh() -> int:
        i = counter[0]; counter[0] += 1; return i

    chk_prefix = f"checkPhTreeDirect {adapters_expr}" if direct else f"checkLpTreeFlat56 {adapters_expr} none"
    eq_prefix = "checkPhTreeDirect" if direct else "checkLpTreeFlat56"

    def rec(cur_box: list[tuple[F, F]], node: dict, cur_sp: list[tuple[int, int]], is_root: bool):
        ev = tree_eval_count(node)
        sp_s = sp_lit(cur_sp)
        if ev <= max_batch_evals or node["kind"] in ("k2t", "quad", "disj", "symPrune"):
            idx = fresh()
            xname = box_name if is_root else f"{prefix}_x{idx}"
            tname = tree_name if is_root else f"{prefix}_t{idx}"
            hname = thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {E.box_lit(cur_box)}")
            decls.append(f"noncomputable def {tname} : LpTreeL2Plus :=\n{format_tree(node, direct=direct)}")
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
            sq = shrink_sqrts(node["sqrts"]) if direct else node["sqrts"]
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
            sq = shrink_sqrts(node["sqrts"]) if direct else node["sqrts"]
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

    def write_mod(self, mod_name: str, extra_imports: list[str], body: str) -> None:
        hdr = emit.make_header("codegen/penthex_direct/emit_penthex_direct.py", self.input_sha)
        imps = "\n".join(
            f"public import {m}" for m in ["Kepler.Text.Local.PentHexDirect.CertCore56"] + extra_imports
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
        direct: bool = False,
    ) -> list[str]:
        if tree_eval_count(tree) <= max_shard_evals:
            body = emit_flat56_batched(prefix, adapters_expr, box_name, tree_name, thm_name, root_box, tree, sym_pairs, direct=direct)
            self.write_mod(base_mod, [], body)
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
        emitted: list[str] = []
        for sh in shards:
            sid = sh["id"]
            smod = f"{base_mod}S{sid}"
            body = emit_flat56_batched(
                f"{prefix}s{sid}", adapters_expr,
                f"{prefix}_sb{sid}", f"{prefix}_st{sid}", f"{prefix}_sh{sid}",
                sh["box"], sh["node"], sh["sp"], max_batch_evals=8, direct=direct,
            )
            self.write_mod(smod, [], body)
            emitted.append(smod)

        chk_prefix = f"checkPhTreeDirect {adapters_expr}" if direct else f"checkLpTreeFlat56 {adapters_expr} none"
        eq_prefix = "checkPhTreeDirect" if direct else "checkLpTreeFlat56"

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
        extra = [f"Kepler.Text.Local.PentHexDirect.Shards.{m}" for m in emitted]
        self.write_mod(base_mod, extra, "\n".join(decls) + "\n")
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


def mk_ear_lin3_expr(d3_0: F, s3_0: F, s3_1: F, c0: F, cy0: F, cy1: F, cy2: F, c3: F) -> str:
    args = " ".join(mkQ_lit(v) for v in (d3_0, s3_0, s3_1, c0, cy0, cy1, cy2, c3))
    return f"(evPhEarLin3 {args})"


def mk_lin3_delta_expr(d3_0: F, s3_0: F, s3_1: F, d4_0: F, s4: F, d5_0: F, s5: F, c_thr: F, neg: bool) -> str:
    args = " ".join(mkQ_lit(v) for v in (d3_0, s3_0, s3_1, d4_0, s4, d5_0, s5, c_thr))
    return f"(mkPhLin3DDelta {args} {'true' if neg else 'false'})"


def mk_linear_expr(c0: F, cy: list[F], direct: bool = False) -> str:
    args = " ".join(mkQ_lit(v) for v in [c0] + cy)
    fn_name = "evPhLinear" if direct else "mkPhLinear"
    return f"({fn_name} {args})"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dylib", default=None, help="Optional path to prebuilt liblp_k2t_emit.dylib")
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
    d301, d3237 = F(301, 100), F(3237, 1000)
    cd, r1 = F(11, 80), F(-2, 25)
    ch0 = lambda _: 0

    total_evals = 0

    def solve1(fn, chooser, box, sym=None, max_leaves=8000):
        nonlocal total_evals
        pool = E.DagPool(lib, fn, chooser)
        tree, st = E.build_lp_tree(lib, ws, pool, box, sym or [], max_leaves=max_leaves)
        pool.free_all()
        ev = tree_eval_count(tree)
        total_evals += ev
        return tree, ev

    def solve_disj(fn_ch_list, box, sym=None, max_leaves=4000):
        nonlocal total_evals
        pools = [E.DagPool(lib, f, c) for f, c in fn_ch_list]
        tree, st = build_disj_tree(lib, ws, pools, box, sym or [], max_leaves=max_leaves)
        for p in pools:
            p.free_all()
        ev = tree_eval_count(tree)
        total_evals += ev
        return tree, ev

    # =========================================================================
    # 1. Shared Small / Deriv / Poly / NegCtl bundle (`CertSmall.lean`)
    # =========================================================================
    small_parts: list[str] = []

    b_dy5 = [(lo, hi), (lo, hi), (lo, hi), (hi, d301), (lo, hi), (lo, hi)]
    t, ev = solve1(lambda _: E.py_mk_clean_deriv_nodes(1, False, F(0)), ch0, b_dy5)
    print(f"  dy5: {ev} evals")
    small_parts.append(emit_flat56_batched("dy5", "[mkPhDy5]", "boxPhDy5", "treePhDy5", "certPhDy5", b_dy5, t, []))

    b_dy4 = [(lo, hi), (lo, hi), (lo, hi), (lo, hi), (hi, d301), (hi, d301)]
    t, ev = solve1(lambda _: E.py_mk_clean_deriv_nodes(0, False, F(0)), ch0, b_dy4, [(1, 2)])
    print(f"  dy4: {ev} evals")
    small_parts.append(emit_flat56_batched("dy4", "[mkPhDy4]", "boxPhDy4", "treePhDy4", "certPhDy4", b_dy4, t, [(1, 2)]))

    b_dy4p = [(lo, hi), (lo, hi), (lo, hi), (hi, d301), (hi, d301), (hi, d301)]
    t, ev = solve1(lambda _: E.py_mk_clean_deriv_nodes(0, False, F(0)), ch0, b_dy4p, [(1, 2)])
    print(f"  dy4_pro: {ev} evals")
    small_parts.append(emit_flat56_batched("dy4p", "[mkPhDy4]", "boxPhDy4Pro", "treePhDy4Pro", "certPhDy4Pro", b_dy4p, t, [(1, 2)]))

    b_num1 = [(lo, hi), (lo, hi), (lo, hi), (d301, d301), (lo, d301), (lo, d301)]
    t, ev = solve1(lambda _: py_mk_lag_num1(cd), ch0, b_num1, [(1, 2)])
    print(f"  lagNum1(11/80): {ev} evals")
    small_parts.append(emit_flat56_batched("lagN1", "[mkPhLagNum1]", "boxPhLagNum1", "treePhLagNum1", "certPhLagNum1", b_num1, t, [(1, 2)]))

    b_az = [(lo, hi), (lo, hi), (lo, hi), (d301, d301), (lo, lo), (lo, lo)]
    t, ev = solve1(lambda _: py_mk_dih_ratio_poly(F(37, 200) ** 2), ch0, b_az, [(1, 2)])
    print(f"  5T1_az_ratio: {ev} evals")
    small_parts.append(emit_flat56_batched("azR", "[mkPh5T1AzRatio]", "boxPh5T1AzRatio", "treePh5T1AzRatio", "certPh5T1AzRatio", b_az, t, [(1, 2)]))

    b_md = [(lo, hi), (lo, hi), (lo, hi), (lo, lo), (d301, d3237), (d301, d3237)]
    t, ev = solve1(lambda _: py_mk_dih_ratio_poly(F(498, 1000) ** 2), ch0, b_md, [(1, 2)])
    print(f"  5T1_mid_dih_ratio: {ev} evals")
    small_parts.append(emit_flat56_batched("mdR", "[mkPh5T1MidDihRatio]", "boxPh5T1MidDihRatio", "treePh5T1MidDihRatio", "certPh5T1MidDihRatio", b_md, t, [(1, 2)]))

    # Negative controls (must evaluate to `false` by `decide +kernel`!)
    small_parts.append(
        "theorem neg_ctl_unsplit_dy5 : checkLpTreeFlat56 [mkPhDy5] none [] boxPhDy5 (.k2t 0 []) = false := by decide +kernel\n"
        "theorem neg_ctl_unsplit_lagNum1 : checkLpTreeFlat56 [mkPhLagNum1] none [] boxPhLagNum1 (.k2t 0 []) = false := by decide +kernel\n"
        "theorem neg_ctl_unsplit_azRatio : checkLpTreeFlat56 [mkPh5T1AzRatio] none [] boxPh5T1AzRatio (.k2t 0 []) = false := by decide +kernel\n"
        "theorem neg_ctl_unsplit_1AEar : checkLpTreeFlat56 [mkPh1AEar] none [] boxPhDy5 (.k2t 0 [mkQ 1 1, mkQ 20 1, mkQ 1 1, mkQ 20 1]) = false := by decide +kernel\n"
    )
    em.write_mod("CertSmall", [], "\n".join(small_parts))

    # =========================================================================
    # 2. 6T1 shared deriv + infeas + deltaY corners (`CertSmall6.lean`)
    # =========================================================================
    small6_parts: list[str] = []
    b3d = [(lo, hi), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)]

    # 6T1_Mid_dy4 (3 quadrants covering d <= 3.51 + 0.44*(y1+y2-4) <= 3.97)
    for tag, y1r, y2r, d3hi, sym in [
        ("LL", (lo, mid), (lo, mid), F(374, 100), [(1, 2)]),
        ("LH", (lo, mid), (mid, hi), F(386, 100), []),
        ("HH", (mid, hi), (mid, hi), F(397, 100), [(1, 2)]),
    ]:
        bx = [(lo, hi), y1r, y2r, (d301, d3hi), (d301, F(397, 100)), (d301, F(397, 100))]
        t, ev = solve1(lambda _: E.py_mk_clean_deriv_nodes(0, False, F(0)), ch0, bx, sym)
        print(f"  6T1_Mid_dy4_{tag}: {ev} evals")
        small6_parts.append(emit_flat56_batched(
            f"d6m{tag}", "[mkPhDy4]", f"boxPh6T1Dy4{tag}", f"treePh6T1Dy4{tag}", f"certPh6T1Dy4{tag}", bx, t, sym
        ))

    # lin_ear_infeas_351_044: -deltaY(y0, y1, y2, 1.75 + 0.44*(y1+y2), 2, 2) > 0
    fn_inf = lambda _: py_mk_lin3d_delta(F(7, 4), F(0), F(11, 25), F(2), F(0), F(2), F(0), F(0), True)
    t, ev = solve1(fn_inf, ch0, b3d, [(1, 2)])
    print(f"  lin_ear_infeas_351_044: {ev} evals")
    ad_inf = "[" + mk_lin3_delta_expr(F(7, 4), F(0), F(11, 25), F(2), F(0), F(2), F(0), F(0), True) + "]"
    small6_parts.append(emit_flat56_batched("inf6", ad_inf, "boxPh6T1EarInfeas", "treePh6T1EarInfeas", "certPh6T1EarInfeas", b3d, t, [(1, 2)]))

    # 6T1_Mid deltaY corners: (3.01, 3.01, 3.01), (3.01, L, 3.01), (3.01, L, L)
    for tag, d4p, d5p, sym in [
        ("C00", (d301, F(0)), (d301, F(0)), [(1, 2)]),
        ("C10", (F(7, 4), F(11, 25)), (d301, F(0)), []),
        ("C11", (F(7, 4), F(11, 25)), (F(7, 4), F(11, 25)), [(1, 2)]),
    ]:
        fn_c = lambda _, _d4=d4p, _d5=d5p: py_mk_lin3d_delta(d301, F(0), F(0), _d4[0], _d4[1], _d5[0], _d5[1], F(0), False)
        t, ev = solve1(fn_c, ch0, b3d, sym)
        print(f"  6T1_Mid_delta_{tag}: {ev} evals")
        ad_c = "[" + mk_lin3_delta_expr(d301, F(0), F(0), d4p[0], d4p[1], d5p[0], d5p[1], F(0), False) + "]"
        small6_parts.append(emit_flat56_batched(f"dc6{tag}", ad_c, f"boxPh6T1Delta{tag}", f"treePh6T1Delta{tag}", f"certPh6T1Delta{tag}", b3d, t, sym))

    em.write_mod("CertSmall6", [], "\n".join(small6_parts))

    # =========================================================================
    # 3. 1A Certificates (5 families: std5, pent_diag, pent_pro) — Direct SJet56!
    # =========================================================================
    for mod, pfx, ad, nm, c0, box, chooser, sym in [
        ("Cert1AEar",     "c1ae",  "[evPh1AEar]",     "1AEar",     F(-103, 1000),  [(lo,hi),(lo,hi),(lo,hi),(hi,d301),(lo,lo),(lo,lo)],      ch_ear56, [(1,2)]),
        ("Cert1AEarDiag", "c1aed", "[evPh1AEarDiag]", "1AEarDiag", F(-1135, 10000),[(lo,hi),(lo,hi),(lo,hi),(d28284,d301),(lo,lo),(lo,lo)],  ch_ear56, [(1,2)]),
        ("Cert1AMid",     "c1am",  "[evPh1AMid]",     "1AMid",     F(-2759, 10000),[(lo,hi),(lo,hi),(lo,hi),(lo,lo),(hi,d301),(hi,d301)],    ch_mid5,  [(1,2)]),
        ("Cert1AMidDiag", "c1amd", "[evPh1AMidDiag]", "1AMidDiag", F(-43, 100),    [(lo,hi),(lo,hi),(lo,hi),(lo,lo),(d28284,d301),(d28284,d301)], ch_mid5, [(1,2)]),
        ("Cert1AMidPro",  "c1amp", "[evPh1AMidPro]",  "1AMidPro",  F(-44, 100),    [(lo,hi),(lo,hi),(lo,hi),(hi,hi),(hi,d301),(hi,d301)],    ch_mid5,  [(1,2)]),
    ]:
        t, ev = solve1(lambda sig, _c0=c0: E.py_mk_euler_taum_nodes(F(0), _c0, [F(0)]*6, sig), chooser, box, sym)
        print(f"  {nm}: {ev} evals")
        em.emit_sharded(mod, pfx, ad, f"boxPh{nm}", f"treePh{nm}", f"certPh{nm}", box, t, sym, direct=True)

    # =========================================================================
    # 4. 1B Lagrange Certificates (`cDih = 11/80, r1 = -2/25`) — Direct SJet56!
    # =========================================================================
    for mod, pfx, ad, nm, c0, box, sym in [
        ("Cert1BQStd",     "cqs",  "[evPh1BQStd]",     "1BQStd",     F(-105, 1000),  [(lo,hi),(lo,hi),(lo,hi),(d301,d301),(lo,hi),(lo,hi)],       [(1,2)]),
        ("Cert1BQCut",     "cqc",  "[evPh1BQCut]",     "1BQCut",     F(-1285, 10000),[(lo,hi),(lo,hi),(lo,hi),(d301,d301),(lo,hi),(hi,d301)],     []),
        ("Cert1BQCutDiag", "cqcd", "[evPh1BQCutDiag]", "1BQCutDiag", F(-1465, 10000),[(lo,hi),(lo,hi),(lo,hi),(d301,d301),(lo,hi),(d28284,d301)], []),
        ("Cert1BQProCut",  "cqpc", "[evPh1BQProCut]",  "1BQProCut",  F(-152, 1000),  [(lo,hi),(lo,hi),(lo,hi),(d301,d301),(hi,d301),(hi,d301)],   [(1,2)]),
    ]:
        t, ev = solve1(lambda sig, _c0=c0: py_mk_lag_taum(cd, r1, _c0, sig), ch_ear56, box, sym)
        print(f"  {nm}: {ev} evals")
        em.emit_sharded(mod, pfx, ad, f"boxPh{nm}", f"treePh{nm}", f"certPh{nm}", box, t, sym, direct=True)

    # =========================================================================
    # 5. 5T1_Ear1 (deltaY >= 20, min(A1, A2)) & 5T1_Ear2 (deltaY >= 0, min(B1, B2))
    # =========================================================================
    # A1: taum - (0.080 + 0.14*(y1+y2-4) - 0.30*(d-3.01))
    #   = taum - 423/1000 - (7/50)*y1 - (7/50)*y2 + (3/10)*d
    A1_args = (F(-423, 1000), F(0), F(-7, 50), F(-7, 50), F(3, 10))
    # A2: taum - (0.090 + 0.46*(y1+y2-4) - 0.94*(d-3.01))
    #   = taum - 5397/5000 - (23/50)*y1 - (23/50)*y2 + (47/50)*d
    A2_args = (F(-5397, 5000), F(0), F(-23, 50), F(-23, 50), F(47, 50))
    # B1: taum - (0.015 + 0.14*(y1+y2-4) - 0.10*(d-3.01))
    #   = taum + 61/250 - (7/50)*y1 - (7/50)*y2 + (1/10)*d
    B1_args = (F(61, 250), F(0), F(-7, 50), F(-7, 50), F(1, 10))
    # B2: taum - (0.065 + 0.64*(y1+y2-4) - 1.10*(d-3.01))
    #   = taum - 102/125 - (16/25)*y1 - (16/25)*y2 + (11/10)*d
    B2_args = (F(-102, 125), F(0), F(-16, 25), F(-16, 25), F(11, 10))

    def ear_dag(d3_0, s3_0, s3_1, lin_args):
        c0, cy0, cy1, cy2, c3 = lin_args
        fn = lambda sig, _p=(d3_0, s3_0, s3_1, c0, cy0, cy1, cy2, c3): py_mk_lin3d_direct_taum(
            _p[0], _p[1], _p[2], F(2), F(0), F(2), F(0), _p[3], _p[4], _p[5], _p[6], _p[7], sig
        )
        ex = mk_ear_lin3_expr(d3_0, s3_0, s3_1, c0, cy0, cy1, cy2, c3)
        return fn, ch_lin3_ear(d3_0, s3_0, s3_1), ex

    def lin_dag(c0, cy, direct: bool = False):
        fn = lambda _, _c0=c0, _cy=cy: py_mk_linear56(_c0, _cy[0], _cy[1], _cy[2], _cy[3], _cy[4], _cy[5])
        ex = mk_linear_expr(c0, cy, direct=direct)
        return fn, ch0, ex

    def del_dag(d3_0, s3_0, s3_1, c_thr, neg):
        fn = lambda _, _p=(d3_0, s3_0, s3_1, c_thr, neg): py_mk_lin3d_delta(
            _p[0], _p[1], _p[2], F(2), F(0), F(2), F(0), _p[3], _p[4]
        )
        ex = mk_lin3_delta_expr(d3_0, s3_0, s3_1, F(2), F(0), F(2), F(0), c_thr, neg)
        return fn, ch0, ex

    # Curves:
    # kinkA: 3.01 + 1/64 + 0.5*(y1+y2-4) = 1641/1600 + (1/2)*(y1+y2)
    dkA_0, dkA_1 = F(1641, 1600), F(1, 2)
    # kinkB: 3.01 + 0.05 + 0.5*(y1+y2-4) = 53/50 + (1/2)*(y1+y2)
    dkB_0, dkB_1 = F(53, 50), F(1, 2)
    # L20: 3.062 - 0.74*(y0-2.52) + 0.62*(y1+y2-4) = 6117/2500 - (37/50)*y0 + (31/50)*(y1+y2)
    L20_0, L20_s0, L20_s1 = F(6117, 2500), F(-37, 50), F(31, 50)
    # LB2: 3.070 - 0.966*(y0-2.52) + 0.582*(y1+y2-4) = 39704/12500 - (483/500)*y0 + (291/500)*(y1+y2)
    # Check exact: 3.070 + 0.966*2.52 - 4*0.582 = 3.070 + 2.43432 - 2.328 = 3.17632 = 39704/12500 = 9926/3125!
    LB2_0, LB2_s0, LB2_s1 = F(9926, 3125), F(-483, 500), F(291, 500)

    b_cor225 = [(F(225, 100), hi), (lo, F(232, 100)), (lo, F(232, 100)), (lo, lo), (lo, lo), (lo, lo)]
    b_cor234 = [(F(234, 100), hi), (lo, F(232, 100)), (lo, F(232, 100)), (lo, lo), (lo, lo), (lo, lo)]
    g_s32_gt = lin_dag(F(-432, 100), [F(0), F(1), F(1), F(0), F(0), F(0)], direct=False)
    g_s32_gt_dir = lin_dag(F(-432, 100), [F(0), F(1), F(1), F(0), F(0), F(0)], direct=True)
    g_s32_lt_dir = lin_dag(F(432, 100),  [F(0), F(-1), F(-1), F(0), F(0), F(0)], direct=True)

    ear_jobs = [
        # 5T1_Ear1 (7 faces: 5 transcendental Direct SJet56 + 2 pure-poly Flat56)
        ("Cert5E1_301",  "e1_301", "5T1Ear1_301",   [ear_dag(d301, F(0), F(0), A1_args)], b3d, [(1, 2)], True, True),
        ("Cert5E1_Kink", "e1_knk", "5T1Ear1_Kink",  [ear_dag(dkA_0, F(0), dkA_1, A1_args), lin_dag(F(-4423, 1000), [F(0), F(1), F(1), F(0), F(0), F(0)], direct=True)], b3d, [(1, 2)], False, True),
        ("Cert5E1_32A",  "e1_32a", "5T1Ear1_3237A", [ear_dag(d3237, F(0), F(0), A1_args), ear_dag(d3237, F(0), F(0), A2_args)], [(lo, F(225, 100)), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)], [(1, 2)], False, True),
        ("Cert5E1_32B",  "e1_32b", "5T1Ear1_3237B", [ear_dag(d3237, F(0), F(0), A1_args), ear_dag(d3237, F(0), F(0), A2_args), g_s32_lt_dir], [(F(225, 100), hi), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)], [(1, 2)], False, True),
        ("Cert5E1_L20D1","e1_ld1", "5T1Ear1_L20D1", [del_dag(L20_0, L20_s0, L20_s1, F(1), False), g_s32_gt], b_cor225, [(1, 2)], False, False),
        ("Cert5E1_L20D2","e1_ld2", "5T1Ear1_L20D2", [del_dag(L20_0, L20_s0, L20_s1, F(20), True), g_s32_gt], b_cor225, [(1, 2)], False, False),
        ("Cert5E1_L20T", "e1_lt",  "5T1Ear1_L20T",  [ear_dag(L20_0, L20_s0, L20_s1, A2_args), ear_dag(L20_0, L20_s0, L20_s1, A1_args), g_s32_gt_dir], b_cor225, [(1, 2)], False, True),
        # 5T1_Ear2 (5 faces: 4 transcendental Direct SJet56 + 1 pure-poly Flat56)
        ("Cert5E2_301",  "e2_301", "5T1Ear2_301",   [ear_dag(d301, F(0), F(0), B1_args)], b3d, [(1, 2)], True, True),
        ("Cert5E2_Kink", "e2_knk", "5T1Ear2_Kink",  [ear_dag(dkB_0, F(0), dkB_1, B1_args), lin_dag(F(-4355, 1000), [F(0), F(1), F(1), F(0), F(0), F(0)], direct=True)], b3d, [(1, 2)], False, True),
        ("Cert5E2_32A",  "e2_32a", "5T1Ear2_3237A", [ear_dag(d3237, F(0), F(0), B1_args), ear_dag(d3237, F(0), F(0), B2_args)], [(lo, F(234, 100)), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)], [(1, 2)], False, True),
        ("Cert5E2_32B",  "e2_32b", "5T1Ear2_3237B", [ear_dag(d3237, F(0), F(0), B1_args), ear_dag(d3237, F(0), F(0), B2_args), g_s32_lt_dir], [(F(234, 100), hi), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)], [(1, 2)], False, True),
        ("Cert5E2_Flat", "e2_flt", "5T1Ear2_FlatB2",[del_dag(LB2_0, LB2_s0, LB2_s1, F(0), False), g_s32_gt], b_cor234, [(1, 2)], False, False),
    ]
    for mod, pfx, nm, dags, box, sym, single, is_dir in ear_jobs:
        ad_expr = "[" + ", ".join(d[2] for d in dags) + "]"
        if single:
            t, ev = solve1(dags[0][0], dags[0][1], box, sym)
        else:
            t, ev = solve_disj([(d[0], d[1]) for d in dags], box, sym)
        print(f"  {nm}: {ev} evals")
        em.emit_sharded(mod, pfx, ad_expr, f"boxPh{nm}", f"treePh{nm}", f"certPh{nm}", box, t, sym, direct=is_dir)

    # =========================================================================
    # 6. 5T1_Mid (4 cases: A1B1, A1B2, A2B1, A2B2, sig <= 1) — Direct SJet56!
    # =========================================================================
    As = [(F(80, 1000), F(14, 100), F(-30, 100)), (F(90, 1000), F(46, 100), F(-94, 100))]
    Bs = [(F(15, 1000), F(14, 100), F(-10, 100)), (F(65, 1000), F(64, 100), F(-110, 100))]
    b5m = [(lo, hi), (lo, hi), (lo, hi), (lo, lo), (d301, d3237), (d301, d3237)]
    for tag, iA, iB in [("A1B1", 0, 0), ("A1B2", 0, 1), ("A2B1", 1, 0), ("A2B2", 1, 1)]:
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
            g_dags.append(lin_dag(gc0, gcy, direct=True))
        cy_vec = f"(vec6 {' '.join(mkQ_lit(v) for v in cy_tot)})"
        m_expr = f"(evPhEulerMid5 {mkQ_lit(c0_tot)} {cy_vec})"
        m_fn = lambda sig, _c=c0_tot, _cy=cy_tot: E.py_mk_euler_taum_nodes(F(0), _c, _cy, sig)
        all_dags = [(m_fn, ch_mid5, m_expr)] + g_dags
        ad_expr = "[" + ", ".join(d[2] for d in all_dags) + "]"
        t, ev = solve_disj([(d[0], d[1]) for d in all_dags], b5m, [])
        print(f"  5T1_Mid_{tag}: {ev} evals")
        em.emit_sharded(f"Cert5Mid{tag}", f"m5{tag}", ad_expr, f"boxPh5T1Mid{tag}", f"treePh5T1Mid{tag}", f"certPh5T1Mid{tag}", b5m, t, [], direct=True)

    # =========================================================================
    # 7. 6T1_Ear (5 3D faces with y_cut trick) — Direct SJet56!
    # =========================================================================
    ear6_jobs = [
        ("Cert6Ear0",  "e6_0",  "6T1EarD301", d301,         F(0),       F(-40, 1000),  hi),
        ("Cert6EarB0", "e6_b0", "6T1EarB0",   F(142, 100),  F(42, 100), F(-40, 1000),  hi),
        ("Cert6EarB1", "e6_b1", "6T1EarB1",   F(154, 100),  F(42, 100), F(175, 1000),  F(236, 100)),
        ("Cert6EarB2", "e6_b2", "6T1EarB2",   F(165, 100),  F(42, 100), F(345, 1000),  F(220, 100)),
        ("Cert6EarB3", "e6_b3", "6T1EarB3",   F(173, 100),  F(42, 100), F(472, 1000),  F(208, 100)),
    ]
    for mod, pfx, nm, d3_0, s3_1, c0, y0hi in ear6_jobs:
        bx = [(lo, y0hi), (lo, hi), (lo, hi), (lo, lo), (lo, lo), (lo, lo)]
        fn, chf, ex = ear_dag(d3_0, F(0), s3_1, (c0, F(0), F(0), F(0), F(0)))
        t, ev = solve1(fn, chf, bx, [(1, 2)])
        print(f"  {nm}: {ev} evals")
        em.emit_sharded(mod, pfx, f"[{ex}]", f"boxPh{nm}", f"treePh{nm}", f"certPh{nm}", bx, t, [(1, 2)], direct=True)

    # =========================================================================
    # 8. 6T1_Mid (ALL 35 symmetric 3D buckets, tags = 0, bundled <= 110 evals/shard!) — Direct SJet56!
    # =========================================================================
    bks6 = [
        (F(40, 1000),   F(301, 100), F(0)),
        (F(-175, 1000), F(142, 100), F(42, 100)),
        (F(-345, 1000), F(154, 100), F(42, 100)),
        (F(-472, 1000), F(165, 100), F(42, 100)),
        (F(-552, 1000), F(173, 100), F(42, 100)),
    ]
    mid6_decls: list[tuple[int, str]] = []  # (evals, decl_text)
    mid6_tot = 0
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
                t, ev = solve1(fn_m6, ch0, b3d, sym, max_leaves=1000)
                mid6_tot += ev
                ad_s = f"[evPh6T1Mid {b0} {b1} {b2} {mkQ_lit(cg)}]"
                code = emit_flat56_batched(
                    f"m6_{b0}{b1}{b2}", ad_s,
                    f"boxPh6T1Mid_{b0}{b1}{b2}", f"treePh6T1Mid_{b0}{b1}{b2}", f"certPh6T1Mid_{b0}{b1}{b2}",
                    b3d, t, sym, max_batch_evals=8, direct=True,
                )
                mid6_decls.append((ev, code))
    print(f"  6T1_Mid (all 35 buckets): {mid6_tot} evals")

    # Pack 35 6T1_Mid buckets into shards of <= 440 evals & <= 1500 LOC each!
    cur_ev = 0
    cur_loc = 0
    cur_parts: list[str] = []
    m6_idx = 0
    m6_mods: list[str] = []
    for ev, code in mid6_decls:
        cloc = code.count("\n") + 1
        if cur_parts and (cur_ev + ev > 440 or cur_loc + cloc > 1500):
            mname = f"Cert6MidB{m6_idx}"
            em.write_mod(mname, [], "\n".join(cur_parts))
            m6_mods.append(mname)
            m6_idx += 1; cur_ev = 0; cur_loc = 0; cur_parts = []
        cur_parts.append(code)
        cur_ev += ev
        cur_loc += cloc
    if cur_parts:
        mname = f"Cert6MidB{m6_idx}"
        em.write_mod(mname, [], "\n".join(cur_parts))
        m6_mods.append(mname)
    # Umbrella importing all Cert6MidB*
    em.write_mod("Cert6MidAll", [f"Kepler.Text.Local.PentHexDirect.Shards.{m}" for m in m6_mods], "")

    lib.pbhr_ws_free(ws)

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
