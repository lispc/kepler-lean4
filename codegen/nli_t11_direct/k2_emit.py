#!/usr/bin/env python3
"""Bit-exact Python mirror of `Kepler.Nli.T11Direct.K2Core` DAG builders +
sharded zero-Mathlib Lean 4 certificate tree emitter (ADR-10 compliant).

All DAGs constructed here match `K2Core.lean` node-for-node, and every leaf is
verified with `allow_tag12=False` using the exact 5 `K2Core.lit7Val` intervals.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from pathlib import Path
from typing import Callable

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from codegen.lib import emit
from k2_mirror import PJetEnv, PS, pqi_from_frac, p_ceil_frac, p_mul_hi, pqi_abs_up

# Exact 5 `K2Core.lit7Val` 2^-96 intervals (matching K2Core.lean verbatim!)
LIT_PI2 = (124451306656115542615156257110, 124451306656115542615552397924)
LIT_SOL0 = (43677344954778520580263482021, 43677344987731328789693642903)
LIT_CLY = (26736405194934066541048525517, 26736405215105613907633625110)
LIT_ONE_PLUS_C1_PI = (292579958267009605810575996243, 292579958299962414020798438751)
LIT_PI4 = (62225653328057771307578128555, 62225653328057771307776198962)

LIT7_TABLE = {
    0: LIT_PI2,
    1: LIT_SOL0,
    2: LIT_CLY,
    3: LIT_ONE_PLUS_C1_PI,
    4: LIT_PI4,
}


def cqr_str(q: F) -> str:
    q = F(q)
    return f"⟨{q.numerator}, {q.denominator - 1}⟩"


def aff3_str(a: tuple[F, F, F, F]) -> str:
    return f"⟨{cqr_str(a[0])}, {cqr_str(a[1])}, {cqr_str(a[2])}, {cqr_str(a[3])}⟩"


def dih_mode_str(m: str) -> str:
    return {"plain": ".plain", "mobius_pos": ".mobiusPos", "mobius_neg": ".mobiusNeg"}[m]


def sym_mode_str(sm: str) -> str:
    return {"none": ".none", "ord12": ".ord12", "ord23": ".ord23", "ord123": ".ord123"}[sm]


# ==============================================================================
# Exact Python mirror of K2Core.lean DAG builders (node-for-node identical!)
# ==============================================================================

def _cst(q: F): return (0, 0, 0, pqi_from_frac(q, q))
def _var(k: int): return (1, k, 0, None)
def _add(a: int, b: int): return (2, a, b, None)
def _sub(a: int, b: int): return (3, a, b, None)
def _mul(a: int, b: int): return (4, a, b, None)
def _inv(a: int): return (5, a, 0, None)
def _sqrt(a: int): return (6, a, 0, None)
def _lit(k: int): return (7, 0, 0, k)
def _atan(a: int): return (11, a, 0, None)


def push_aff3(off: int, v0: int, v1: int, v2: int, c0: F, c1: F, c2: F, c3: F):
    return [
        _cst(c0), _cst(c1), _mul(off + 1, v0), _add(off + 0, off + 2),
        _cst(c2), _mul(off + 4, v1), _add(off + 3, off + 5),
        _cst(c3), _mul(off + 7, v2), _add(off + 6, off + 8),
    ]


def push_delta(off: int, x1: int, x2: int, x3: int, x4: int, x5: int, x6: int):
    return [
        _mul(x1, x4), _add(x2, x3), _sub(off + 1, x1), _add(off + 2, x5), _add(off + 3, x6),
        _sub(off + 4, x4), _mul(off + 0, off + 5),
        _mul(x2, x5), _add(x1, x3), _sub(off + 8, x2), _add(off + 9, x4), _add(off + 10, x6),
        _sub(off + 11, x5), _mul(off + 7, off + 12), _add(off + 6, off + 13),
        _mul(x3, x6), _add(x1, x2), _sub(off + 16, x3), _add(off + 17, x4), _add(off + 18, x5),
        _sub(off + 19, x6), _mul(off + 15, off + 20), _add(off + 14, off + 21),
        _mul(x2, x3), _mul(off + 23, x4), _sub(off + 22, off + 24),
        _mul(x1, x3), _mul(off + 26, x5), _sub(off + 25, off + 27),
        _mul(x1, x2), _mul(off + 29, x6), _sub(off + 28, off + 30),
        _mul(x4, x5), _mul(off + 32, x6), _sub(off + 31, off + 33),
    ]


def push_d4(off: int, a1: int, a2: int, a3: int, a4: int, a5: int, a6: int):
    return [
        _add(a2, a3), _sub(off + 0, a1), _add(off + 1, a5), _add(off + 2, a6),
        _cst(F(2)), _mul(off + 4, a4), _sub(off + 3, off + 5), _mul(a1, off + 6),
        _mul(a2, a5), _add(off + 7, off + 8), _mul(a3, a6), _add(off + 9, off + 10),
        _mul(a2, a3), _sub(off + 11, off + 12), _mul(a5, a6), _sub(off + 13, off + 14),
    ]


def push_rho(off: int, y: int):
    return [
        _cst(F(2)), _sub(y, off + 0), _lit(2), _mul(off + 2, off + 1),
        _cst(F(1)), _add(off + 4, off + 3),
    ]


def push_dih(off: int, d4: int, y: int, sD: int, mode: str):
    if mode == "plain":
        return [
            _cst(F(2)), _mul(y, sD), _mul(off + 0, off + 1), _cst(F(0)), _sub(off + 3, d4),
            _inv(off + 2), _mul(off + 4, off + 5), _atan(off + 6), _lit(0), _add(off + 8, off + 7),
        ]
    if mode == "mobius_pos":
        return [
            _cst(F(2)), _mul(y, sD), _mul(off + 0, off + 1), _cst(F(0)), _sub(off + 3, d4),
            _sub(off + 4, off + 2), _add(off + 4, off + 2), _inv(off + 6), _mul(off + 5, off + 7),
            _atan(off + 8), _lit(0), _lit(4), _add(off + 10, off + 11), _add(off + 12, off + 9),
        ]
    if mode == "mobius_neg":
        return [
            _cst(F(2)), _mul(y, sD), _mul(off + 0, off + 1), _cst(F(0)), _sub(off + 3, d4),
            _add(off + 4, off + 2), _add(off + 2, d4), _inv(off + 6), _mul(off + 5, off + 7),
            _atan(off + 8), _lit(0), _lit(4), _sub(off + 10, off + 11), _add(off + 12, off + 9),
        ]
    raise ValueError(mode)


def push_taum_from_sd(off: int, y1: int, y2: int, y3: int,
                      x1: int, x2: int, x3: int, x4: int, x5: int, x6: int,
                      sD: int, m1: str, m2: str, m3: str):
    nodes = []
    def ext(ns):
        nodes.extend(ns)
        return off + len(nodes) - 1
    iD4_1 = ext(push_d4(off + len(nodes), x1, x2, x3, x4, x5, x6))
    iD4_2 = ext(push_d4(off + len(nodes), x2, x3, x1, x5, x6, x4))
    iD4_3 = ext(push_d4(off + len(nodes), x3, x1, x2, x6, x4, x5))
    iR1 = ext(push_rho(off + len(nodes), y1))
    iR2 = ext(push_rho(off + len(nodes), y2))
    iR3 = ext(push_rho(off + len(nodes), y3))
    iH1 = ext(push_dih(off + len(nodes), iD4_1, y1, sD, m1))
    iH2 = ext(push_dih(off + len(nodes), iD4_2, y2, sD, m2))
    iH3 = ext(push_dih(off + len(nodes), iD4_3, y3, sD, m3))
    o9 = off + len(nodes)
    nodes.extend([
        _mul(iR1, iH1), _mul(iR2, iH2), _add(o9 + 0, o9 + 1),
        _mul(iR3, iH3), _add(o9 + 2, o9 + 3), _lit(3), _sub(o9 + 4, o9 + 5),
    ])
    return nodes


def mk_taum3d_dag(y4a, y5a, y6a, lina, m1="plain", m2="plain", m3="plain"):
    nodes = [_var(0), _var(1), _var(2)]
    nodes += push_aff3(3, 0, 1, 2, *y4a)
    nodes += push_aff3(13, 0, 1, 2, *y5a)
    nodes += push_aff3(23, 0, 1, 2, *y6a)
    nodes += [_mul(0, 0), _mul(1, 1), _mul(2, 2), _mul(12, 12), _mul(22, 22), _mul(32, 32)]
    nodes += push_delta(39, 33, 34, 35, 36, 37, 38)
    nodes += [_sqrt(73)]
    assert len(nodes) == 75
    nodes += push_taum_from_sd(75, 0, 1, 2, 33, 34, 35, 36, 37, 38, 74, m1, m2, m3)
    iTm = len(nodes) - 1
    oL = len(nodes)
    nodes += push_aff3(oL, 0, 1, 2, *lina)
    nodes += [_add(iTm, oL + 9)]
    return nodes


def mk_5405_dag4d(y5c: F, y6c: F, c4: F, th: F, m1="plain", m2="plain", m3="plain"):
    nodes = [
        _var(0), _var(1), _var(2), _var(3), _cst(y5c), _cst(y6c),
        _mul(0, 0), _mul(1, 1), _mul(2, 2), _mul(3, 3), _mul(4, 4), _mul(5, 5),
    ]
    nodes += push_delta(12, 6, 7, 8, 9, 10, 11)
    nodes += [_sqrt(46)]
    assert len(nodes) == 48
    nodes += push_taum_from_sd(48, 0, 1, 2, 6, 7, 8, 9, 10, 11, 47, m1, m2, m3)
    iTm = len(nodes) - 1
    oE = len(nodes)
    nodes += [_cst(c4), _mul(oE, 3), _add(iTm, oE + 1), _cst(th), _sub(oE + 2, oE + 3)]
    return nodes


def push_2314_prefix4d():
    nodes = [_var(0), _var(1), _var(2), _var(3)]
    nodes += push_aff3(4, 0, 1, 2, F(-59, 100), F(-62, 100), F(54, 100), F(54, 100))
    nodes += [_mul(3, 13), _cst(F(301, 100)), _add(15, 14),
              _mul(0, 0), _mul(1, 1), _mul(2, 2), _mul(16, 16), _cst(F(4))]
    nodes += push_delta(22, 17, 18, 19, 20, 21, 21)
    assert len(nodes) == 57
    return nodes


def mk_2314_dag4d(tag: int):
    pre = push_2314_prefix4d()
    if tag == 0:
        return pre + [_cst(F(80)), _sub(57, 56)]
    nodes = pre + [_sqrt(56)]
    nodes += push_taum_from_sd(58, 0, 1, 2, 17, 18, 19, 20, 21, 21, 57, "mobius_pos", "mobius_neg", "mobius_neg")
    iTm = len(nodes) - 1
    o = len(nodes)
    assert iTm == 172 and o == 173
    nodes += [_lit(1), _cst(F(25, 13)), _mul(o + 0, o + 1), _cst(F(252, 100)), _sub(0, o + 3), _mul(o + 2, o + 4)]
    nodes += push_aff3(o + 6, 0, 1, 2, F(2388, 10000), F(-7, 100), F(-1, 100), F(-1, 100))
    nodes += [_mul(57, o + 15), _add(o + 5, o + 16), _sub(iTm, o + 17)]
    return nodes


def push_pade1_minus_rhs(off: int, y1: int, y2: int, y3: int,
                         x1: int, x2: int, x3: int, x4: int, c4: int, iDelta: int, rhs):
    nodes = []
    def ext(ns):
        nodes.extend(ns)
        return off + len(nodes) - 1
    iD4_1 = ext(push_d4(off + len(nodes), x1, x2, x3, x4, c4, c4))
    iD4_2 = ext(push_d4(off + len(nodes), x2, x3, x1, c4, c4, x4))
    iD4_3 = ext(push_d4(off + len(nodes), x3, x1, x2, c4, x4, c4))
    iR1 = ext(push_rho(off + len(nodes), y1))
    iR2 = ext(push_rho(off + len(nodes), y2))
    iR3 = ext(push_rho(off + len(nodes), y3))
    o = off + len(nodes)
    nodes += [
        _cst(F(2)), _mul(o + 0, y1), _mul(iR1, o + 1), _mul(iD4_1, iD4_1),
        _cst(F(15)), _mul(o + 4, o + 3), _mul(x1, iDelta), _cst(F(16)), _mul(o + 7, o + 6),
        _add(o + 5, o + 8), _cst(F(36)), _mul(o + 10, o + 6), _add(o + 5, o + 11),
        _mul(iD4_1, o + 12), _inv(o + 13), _mul(o + 9, o + 14), _mul(o + 2, o + 15),
        _cst(F(6)), _mul(y2, iD4_2), _mul(o + 17, o + 18), _mul(iR2, o + 19),
        _cst(F(3)), _mul(iD4_2, iD4_2), _mul(o + 21, o + 22), _mul(x2, iDelta),
        _mul(c4, o + 24), _add(o + 23, o + 25), _inv(o + 26), _mul(o + 20, o + 27),
        _mul(y3, iD4_3), _mul(o + 17, o + 29), _mul(iR3, o + 30), _mul(iD4_3, iD4_3),
        _mul(o + 21, o + 32), _mul(x3, iDelta), _mul(c4, o + 34), _add(o + 33, o + 35),
        _inv(o + 36), _mul(o + 31, o + 37), _add(o + 16, o + 28), _add(o + 39, o + 38),
    ]
    nodes += push_aff3(o + 41, y1, y2, y3, *rhs)
    nodes += [_sub(o + 40, o + 50)]
    return nodes


def mk_pade1_dag3d(y4a, rhs, tag: int):
    pre = [_var(0), _var(1), _var(2)]
    pre += push_aff3(3, 0, 1, 2, *y4a)
    pre += [_mul(0, 0), _mul(1, 1), _mul(2, 2), _mul(12, 12), _cst(F(4))]
    pre += push_delta(18, 13, 14, 15, 16, 17, 17)
    assert len(pre) == 53
    if tag == 0:
        return pre + push_pade1_minus_rhs(53, 0, 1, 2, 13, 14, 15, 16, 17, 52, rhs)
    if tag == 1:
        return pre + [_cst(F(0)), _sub(53, 52)]
    return pre + [_cst(F(80)), _sub(52, 53)]


def push_7796_shear_prefix4d():
    nodes = [_var(0), _var(1), _var(2), _var(3)]
    nodes += push_aff3(4, 0, 1, 2, F(224, 100), F(-62, 100), F(54, 100), F(54, 100))
    nodes += [_add(13, 3), _mul(0, 0), _mul(1, 1), _mul(2, 2), _mul(14, 14), _cst(F(4))]
    nodes += push_delta(20, 15, 16, 17, 18, 19, 19)
    assert len(nodes) == 55
    return nodes


def mk_7796_poly1_dag4d(tag: int):
    pre = push_7796_shear_prefix4d()
    if tag == 1: return pre + [_cst(F(301, 100)), _sub(55, 14)]
    if tag == 2: return pre + [_cst(F(0)), _sub(55, 54)]
    if tag == 3: return pre + [_cst(F(80)), _sub(54, 55)]
    nodes = pre + push_d4(55, 15, 16, 17, 18, 19, 19) + push_rho(71, 0)
    assert len(nodes) == 77
    nodes += [
        _mul(70, 70), _mul(15, 54), _cst(F(15)), _mul(79, 77), _cst(F(36)), _mul(81, 78), _add(80, 82),
        _mul(77, 77), _cst(F(75)), _mul(85, 84), _mul(78, 77), _cst(F(180)), _mul(88, 87), _add(86, 89),
        _mul(78, 78), _cst(F(576)), _mul(92, 91), _add(90, 93),
        _mul(0, 15), _mul(19, 95), _mul(76, 96), _mul(97, 94),
        _mul(83, 83), _mul(77, 99), _cst(F(2)), _sub(0, 101), _cst(F(2, 1000)),
        _mul(103, 102), _add(103, 104), _mul(105, 100), _sub(98, 106),
    ]
    return nodes


def mk_7796_poly2_dag4d(tag: int):
    pre = push_7796_shear_prefix4d()
    if tag == 1: return pre + [_cst(F(301, 100)), _sub(55, 14)]
    if tag == 2: return pre + [_cst(F(0)), _sub(55, 54)]
    if tag == 3: return pre + [_cst(F(80)), _sub(54, 55)]
    nodes = pre + push_d4(55, 15, 16, 17, 18, 19, 19) + push_d4(71, 16, 17, 15, 19, 19, 18) + push_rho(87, 1)
    assert len(nodes) == 93
    nodes += [
        _add(15, 16), _sub(93, 19), _mul(86, 86), _cst(F(3)), _mul(96, 95), _mul(16, 54), _mul(19, 98),
        _add(97, 99), _sub(99, 97), _mul(94, 101), _mul(86, 70), _mul(16, 103), _mul(19, 104),
        _sub(102, 105), _cst(F(6)), _mul(107, 1), _mul(92, 108), _mul(109, 106),
        _mul(100, 100), _cst(F(2)), _sub(0, 112), _cst(F(1, 1000)), _mul(114, 113), _add(114, 115),
        _sub(1, 2), _cst(F(5, 10000)), _mul(118, 117), _add(116, 119), _mul(120, 111), _add(110, 121),
    ]
    return nodes


# ==============================================================================
# Generic tree solver (strictly `allow_tag12=False`, exact sym guards)
# ==============================================================================

def _sym_guard(sm: str, box):
    # Return (i, j) if box[j][1] < box[i][0] (strictly!) under allowed sym mode
    if sm in ("ord12", "ord123") and box[1][1] < box[0][0]:
        return (0, 1)
    if sm in ("ord23", "ord123") and box[2][1] < box[1][0]:
        return (1, 2)
    return None


def _eval_dag_axis_contrib(env: PJetEnv, dag, box_fracs):
    """Evaluate a single DAG on `box_fracs`; return `(ok, sqrt_qrs, axis_contrib)`."""
    cq = [(lo + hi) / 2 for lo, hi in box_fracs]
    wq = [(hi - lo) / 2 for lo, hi in box_fracs]
    c_pqi = [pqi_from_frac(c, c) for c in cq]
    wp = [p_ceil_frac(w) for w in wq]
    vals = []
    sqrt_qrs = {}
    for idx, node in enumerate(dag):
        op = node[0]
        if op == 0:
            r = env.const(node[3])
        elif op == 1:
            r = env.var(node[1], c_pqi[node[1]])
        elif op == 2:
            r = env.add(vals[node[1]], vals[node[2]])
        elif op == 3:
            r = env.sub(vals[node[1]], vals[node[2]])
        elif op == 4:
            r = env.mul(wp, vals[node[1]], vals[node[2]])
        elif op == 5:
            r = env.inv(wp, vals[node[1]])
            if r is None:
                return False, None, None
        elif op == 6:
            out = env.sqrt(wp, vals[node[1]])
            if out is None:
                return False, None, None
            r, sqr = out
            sqrt_qrs[idx] = sqr
        elif op == 7:
            r = env.const(LIT7_TABLE[node[3]])
        elif op == 11:
            out = env.atan_wide(wp, vals[node[1]], allow_tag12=False)
            if out is None:
                return False, None, None
            r, _ = out
        else:
            raise ValueError(f"Unknown op {op}")
        if not env.wf(r):
            return False, None, None
        vals.append(r)
    root = vals[-1]
    inf = env.infl(wp, root)
    if root[0][0] - inf > 0:
        return True, sqrt_qrs, None
    _, g, e, _ = root
    contrib = []
    for i in range(env.n):
        c_lin = p_mul_hi(wp[i], pqi_abs_up(g[i]))
        c_quad = sum(p_mul_hi(p_mul_hi(wp[i], wp[j]), pqi_abs_up(e[env.idx[i][j]])) for j in range(env.n))
        contrib.append(c_lin + c_quad)
    return False, None, contrib


def solve_tree(
    dim: int,
    root_box: tuple[tuple[F, F], ...],
    dags_by_tag: list[tuple[int, list]],
    sm: str = "none",
    max_depth: int = 24,
    max_leaves: int = 5000,
    axis_weights: tuple[F, ...] | None = None,
    peel_fracs: tuple[F, ...] | None = None,
    min_peel: F | None = None,
    use_contrib: bool = False,
):
    """Build a verified CTree dict matching `K2Core.checkTree` bit-for-bit."""
    env = PJetEnv(dim)
    weights = axis_weights or tuple(F(1) for _ in range(dim))
    leaf_count = [0]

    def mk_leaf(box, tag, sq_map):
        leaf_count[0] += 1
        if leaf_count[0] > max_leaves:
            raise RuntimeError(f"Exceeded max_leaves={max_leaves}")
        cq = [(lo + hi) / 2 for lo, hi in box]
        wq = [(hi - lo) / 2 for lo, hi in box]
        if sq_map:
            assert len(sq_map) == 1, f"Expected <=1 sqrt node, got {len(sq_map)}"
            sq = next(iter(sq_map.values()))
        else:
            sq = (F(0), F(0), F(0), F(0))
        return {"kind": "leaf", "tag": tag, "cq": cq, "wq": wq, "sq": sq, "leaves": 1}

    def try_dags(box):
        last_contrib = None
        for tag, dag in dags_by_tag:
            if use_contrib:
                ok, sq_map, contrib = _eval_dag_axis_contrib(env, dag, box)
                if ok:
                    return True, tag, sq_map, None
                if contrib is not None:
                    last_contrib = contrib
            else:
                ok, _, _, _, sq_map, _, _ = env.eval_dag(dag, LIT7_TABLE, box, allow_tag12=False)
                if ok:
                    return True, tag, sq_map, None
        return False, 0, None, last_contrib

    def rec(box, depth):
        sg = _sym_guard(sm, box)
        if sg is not None:
            return {"kind": "sym", "i": sg[0], "j": sg[1], "leaves": 0}
        ok, tag, sq_map, contrib = try_dags(box)
        if ok:
            return mk_leaf(box, tag, sq_map)
        if depth >= max_depth:
            raise RuntimeError(f"Exceeded max_depth={max_depth} at box={[(float(a), float(b)) for a, b in box]}")
        if peel_fracs:
            mp = min_peel if min_peel is not None else F(0)
            best_peel = None
            for k in range(dim):
                lo, hi = box[k]
                w = hi - lo
                for fr in peel_fracs:
                    mid = lo + w * fr
                    bl = list(box); bl[k] = (lo, mid); bl = tuple(bl)
                    br = list(box); br[k] = (mid, hi); br = tuple(br)
                    sl = _sym_guard(sm, bl)
                    sr = _sym_guard(sm, br)
                    okl, tl, sql, _ = (False, 0, None, None) if sl is not None else try_dags(bl)
                    okr, tr_, sqr, _ = (False, 0, None, None) if sr is not None else try_dags(br)
                    if (sl is not None or okl) and (sr is not None or okr):
                        ln = {"kind": "sym", "i": sl[0], "j": sl[1], "leaves": 0} if sl is not None else mk_leaf(bl, tl, sql)
                        rn = {"kind": "sym", "i": sr[0], "j": sr[1], "leaves": 0} if sr is not None else mk_leaf(br, tr_, sqr)
                        return {"kind": "split", "axis": k, "mid": mid, "l": ln, "r": rn, "leaves": ln["leaves"] + rn["leaves"]}
                    if sl is not None:
                        sc = (2, float(fr))
                        if best_peel is None or sc > best_peel[0]:
                            best_peel = (sc, k, mid, "sym_l", sl, bl, br)
                    elif okl and fr >= mp:
                        sc = (1, float(fr))
                        if best_peel is None or sc > best_peel[0]:
                            best_peel = (sc, k, mid, "leaf_l", (tl, sql), bl, br)
                    if sr is not None:
                        sc = (2, float(1 - fr))
                        if best_peel is None or sc > best_peel[0]:
                            best_peel = (sc, k, mid, "sym_r", sr, bl, br)
                    elif okr and (1 - fr) >= mp:
                        sc = (1, float(1 - fr))
                        if best_peel is None or sc > best_peel[0]:
                            best_peel = (sc, k, mid, "leaf_r", (tr_, sqr), bl, br)
            if best_peel is not None:
                _, k, mid, side, info, bl, br = best_peel
                if side == "sym_l":
                    ln, rn = {"kind": "sym", "i": info[0], "j": info[1], "leaves": 0}, rec(br, depth + 1)
                elif side == "leaf_l":
                    ln, rn = mk_leaf(bl, info[0], info[1]), rec(br, depth + 1)
                elif side == "sym_r":
                    ln, rn = rec(bl, depth + 1), {"kind": "sym", "i": info[0], "j": info[1], "leaves": 0}
                else:
                    ln, rn = rec(bl, depth + 1), mk_leaf(br, info[0], info[1])
                return {"kind": "split", "axis": k, "mid": mid, "l": ln, "r": rn, "leaves": ln["leaves"] + rn["leaves"]}
        if use_contrib and contrib is not None:
            k = max(range(dim), key=lambda i: contrib[i])
        else:
            k = max(range(dim), key=lambda i: (box[i][1] - box[i][0]) * weights[i])
        mid = (box[k][0] + box[k][1]) / 2
        bl = list(box); bl[k] = (box[k][0], mid)
        br = list(box); br[k] = (mid, box[k][1])
        lt = rec(tuple(bl), depth + 1)
        rt = rec(tuple(br), depth + 1)
        return {"kind": "split", "axis": k, "mid": mid, "l": lt, "r": rt, "leaves": lt["leaves"] + rt["leaves"]}

    tree = rec(root_box, 0)
    return tree, leaf_count[0]


def format_tree(tree, dim: int, indent: int = 2) -> str:
    pad = " " * indent
    k = tree["kind"]
    if k == "sym":
        return f"{pad}(.sym ⟨{tree['i']}, by decide⟩ ⟨{tree['j']}, by decide⟩)"
    if k == "leaf":
        cqs = "[" + ", ".join(cqr_str(q) for q in tree["cq"]) + "]"
        wqs = "[" + ", ".join(cqr_str(q) for q in tree["wq"]) + "]"
        s0, s1, s2, s3 = tree["sq"]
        sqs = f"⟨{cqr_str(s0)}, {cqr_str(s1)}, {cqr_str(s2)}, {cqr_str(s3)}⟩"
        return f"{pad}(.leaf {tree['tag']} {cqs} {wqs} {sqs})"
    # split
    l_s = format_tree(tree["l"], dim, indent + 2)
    r_s = format_tree(tree["r"], dim, indent + 2)
    return f"{pad}(.split ⟨{tree['axis']}, by decide⟩ {cqr_str(tree['mid'])}\n{l_s}\n{r_s})"


def format_box_fn(dim: int, vals: list[F]) -> str:
    arms = " ".join(f"| ⟨{i}, _⟩ => {cqr_str(vals[i])}" for i in range(dim))
    return f"(fun {arms})"


def shard_tree(tree, root_box, max_leaves_per_shard: int = 120):
    """Partition `tree` into top-level subtrees each having `<= max_leaves_per_shard` leaves.
    Returns (shards, wrapper) where each shard is `(idx, box, subtree)` and
    `wrapper` mirrors the top-level split skeleton referencing shard indices.
    """
    shards = []

    def rec(node, box):
        if node["leaves"] <= max_leaves_per_shard or node["kind"] != "split":
            sid = len(shards)
            shards.append((sid, box, node))
            return {"kind": "ref", "sid": sid}
        k = node["axis"]; mid = node["mid"]
        bl = list(box); bl[k] = (box[k][0], mid)
        br = list(box); br[k] = (mid, box[k][1])
        return {
            "kind": "split", "axis": k, "mid": mid,
            "l": rec(node["l"], tuple(bl)),
            "r": rec(node["r"], tuple(br)),
        }

    skel = rec(tree, root_box)
    return shards, skel


def _fmt_micro_tree(sk, prefix: str, ind: int = 2) -> str:
    pad = " " * ind
    if sk["kind"] == "ref":
        return f"{pad}{prefix}_t_{sk['sid']}"
    return (
        f"{pad}(.split ⟨{sk['axis']}, by decide⟩ {cqr_str(sk['mid'])}\n"
        + _fmt_micro_tree(sk["l"], prefix, ind + 2) + "\n"
        + _fmt_micro_tree(sk["r"], prefix, ind + 2) + ")"
    )


def _fmt_micro_proof(sk, dim: int, prefix: str, cur_lo_expr: str, cur_hi_expr: str, ind: int = 2) -> str:
    pad = " " * ind
    if sk["kind"] == "ref":
        sid = sk["sid"]
        arms = " ".join(f"| ⟨{i}, _⟩ => rfl" for i in range(dim))
        return (
            f"{pad}by\n"
            f"{pad}  have hlo : ({cur_lo_expr}) = {prefix}_lo_{sid} := by funext i; match i with {arms}\n"
            f"{pad}  have hhi : ({cur_hi_expr}) = {prefix}_hi_{sid} := by funext i; match i with {arms}\n"
            f"{pad}  rw [hlo, hhi]; exact {prefix}_ok_{sid}"
        )
    ax = f"⟨{sk['axis']}, by decide⟩"
    mid = cqr_str(sk["mid"])
    pl = _fmt_micro_proof(sk["l"], dim, prefix, cur_lo_expr, f"updFin ({cur_hi_expr}) {ax} {mid}", ind + 4)
    pr = _fmt_micro_proof(sk["r"], dim, prefix, f"updFin ({cur_lo_expr}) {ax} {mid}", cur_hi_expr, ind + 4)
    return (
        f"{pad}Bool.and_eq_true_iff.mpr ⟨\n"
        f"{pl},\n"
        f"{pr}⟩"
    )


def emit_tree_with_micro_theorems(
    dim: int,
    box: tuple[tuple[F, F], ...],
    tree,
    mk_dag_lean: str,
    sm_s: str,
    lo_name: str,
    hi_name: str,
    tree_name: str,
    thm_name: str,
    prefix: str = "m",
    max_leaves_per_thm: int = 10,
) -> str:
    """Emit `tree_name` (`noncomputable def`) and `thm_name` using <= `max_leaves_per_thm`
    kernel sub-theorems so Lean frees its `whnf` cache every <= 10 leaves (peakFP < 1.8 GB!)."""
    micros, mskel = shard_tree(tree, box, max_leaves_per_shard=max_leaves_per_thm)
    if len(micros) == 1:
        return (
            f"noncomputable def {tree_name} : CTree {dim} :=\n{format_tree(tree, dim, 2)}\n\n"
            f"theorem {thm_name} : checkTree ({mk_dag_lean}) {sm_s} {lo_name} {hi_name} {tree_name} = true := by\n"
            f"  decide +kernel\n"
        )
    parts: list[str] = []
    for mid, mbox, mtree in micros:
        mlo = format_box_fn(dim, [b[0] for b in mbox])
        mhi = format_box_fn(dim, [b[1] for b in mbox])
        parts.append(f"private def {prefix}_lo_{mid} : Fin {dim} → CQR := {mlo}")
        parts.append(f"private def {prefix}_hi_{mid} : Fin {dim} → CQR := {mhi}")
        parts.append(f"private noncomputable def {prefix}_t_{mid} : CTree {dim} :=\n{format_tree(mtree, dim, 2)}")
        parts.append(
            f"private theorem {prefix}_ok_{mid} : checkTree ({mk_dag_lean}) {sm_s} "
            f"{prefix}_lo_{mid} {prefix}_hi_{mid} {prefix}_t_{mid} = true := by\n  decide +kernel\n"
        )
    parts.append(f"noncomputable def {tree_name} : CTree {dim} :=\n{_fmt_micro_tree(mskel, prefix, 2)}\n")
    parts.append(
        f"theorem {thm_name} : checkTree ({mk_dag_lean}) {sm_s} {lo_name} {hi_name} {tree_name} = true :=\n"
        + _fmt_micro_proof(mskel, dim, prefix, lo_name, hi_name, 2)
        + "\n"
    )
    return "\n".join(parts)


def emit_sharded_cert(
    out_dir: Path,
    base_name: str,
    dim: int,
    root_box: tuple[tuple[F, F], ...],
    mk_dag_lean: str,
    sm: str,
    tree,
    generator_rel: str,
    input_sha: str,
    max_leaves_per_shard: int = 200,
    max_leaves_per_thm: int = 10,
    extra_defs_lean: str = "",
) -> list[Path]:
    """Emit zero-Mathlib `Cert<base_name>.lean` (single file if <= max_leaves_per_shard,
    else `Cert<base_name>S0..Sk.lean` + `Cert<base_name>.lean`), with <= `max_leaves_per_thm`
    leaves per kernel `decide +kernel` theorem for < 1.8 GB peak memory."""
    written: list[Path] = []
    lo_s = format_box_fn(dim, [b[0] for b in root_box])
    hi_s = format_box_fn(dim, [b[1] for b in root_box])
    sm_s = sym_mode_str(sm)
    hdr = emit.make_header(generator_rel, input_sha, note=f"Zero-Mathlib K2 cert for {base_name}")

    shards, skel = shard_tree(tree, root_box, max_leaves_per_shard=max_leaves_per_shard)
    if len(shards) == 1:
        mod_name = f"Cert{base_name}"
        body = emit_tree_with_micro_theorems(
            dim, root_box, tree, mk_dag_lean, sm_s, "rootLo", "rootHi", "tree", "cert_ok",
            prefix="m", max_leaves_per_thm=max_leaves_per_thm,
        )
        src = (
            hdr
            + "import Kepler.Nli.T11Direct.K2Core\n\n"
            + "set_option autoImplicit false\n"
            + "set_option maxRecDepth 200000\n"
            + "set_option maxHeartbeats 8000000\n\n"
            + f"namespace Kepler.Nli.T11Direct.{mod_name}\n"
            + "open Kepler.Nli.T11Direct.K2Core\n\n"
            + (extra_defs_lean + "\n" if extra_defs_lean else "")
            + f"def rootLo : Fin {dim} → CQR := {lo_s}\n"
            + f"def rootHi : Fin {dim} → CQR := {hi_s}\n\n"
            + body + "\n"
            + f"end Kepler.Nli.T11Direct.{mod_name}\n"
        )
        p = out_dir / f"{mod_name}.lean"
        emit.write_lean_file(p, src, max_lines=2000, forbid_heavy_imports=True)
        written.append(p)
        return written

    # Multi-shard emission!
    shard_mods = []
    for sid, sbox, stree in shards:
        smod = f"Cert{base_name}S{sid}"
        shard_mods.append(smod)
        slo = format_box_fn(dim, [b[0] for b in sbox])
        shi = format_box_fn(dim, [b[1] for b in sbox])
        body = emit_tree_with_micro_theorems(
            dim, sbox, stree, mk_dag_lean, sm_s, "sLo", "sHi", "sTree", "shard_ok",
            prefix="m", max_leaves_per_thm=max_leaves_per_thm,
        )
        src = (
            hdr
            + "import Kepler.Nli.T11Direct.K2Core\n\n"
            + "set_option autoImplicit false\n"
            + "set_option maxRecDepth 200000\n"
            + "set_option maxHeartbeats 8000000\n\n"
            + f"namespace Kepler.Nli.T11Direct.{smod}\n"
            + "open Kepler.Nli.T11Direct.K2Core\n\n"
            + (extra_defs_lean + "\n" if extra_defs_lean else "")
            + f"def sLo : Fin {dim} → CQR := {slo}\n"
            + f"def sHi : Fin {dim} → CQR := {shi}\n\n"
            + body + "\n"
            + f"end Kepler.Nli.T11Direct.{smod}\n"
        )
        p = out_dir / f"{smod}.lean"
        emit.write_lean_file(p, src, max_lines=2000, forbid_heavy_imports=True)
        written.append(p)

    # Emit combiner `Cert<base_name>.lean` proving `checkTree ... rootLo rootHi tree = true`
    # by rewriting each shard leaf via `shard_ok` (ZERO re-evaluation of K2 in combiner!).
    mod_name = f"Cert{base_name}"
    imps = "\n".join(f"import Kepler.Nli.T11Direct.{sm_}" for sm_ in shard_mods)

    def fmt_skel_tree(sk, ind=2):
        pad = " " * ind
        if sk["kind"] == "ref":
            return f"{pad}Kepler.Nli.T11Direct.Cert{base_name}S{sk['sid']}.sTree"
        return (
            f"{pad}(.split ⟨{sk['axis']}, by decide⟩ {cqr_str(sk['mid'])}\n"
            + fmt_skel_tree(sk["l"], ind + 2) + "\n"
            + fmt_skel_tree(sk["r"], ind + 2) + ")"
        )

    def fmt_skel_proof(sk, cur_lo_expr: str, cur_hi_expr: str, ind=2):
        pad = " " * ind
        if sk["kind"] == "ref":
            sid = sk["sid"]
            smod = f"Kepler.Nli.T11Direct.Cert{base_name}S{sid}"
            # Pure-Init pointwise equality on `Fin dim` (ZERO Mathlib `fin_cases`!)
            arms = " ".join(f"| ⟨{i}, _⟩ => rfl" for i in range(dim))
            return (
                f"{pad}by\n"
                f"{pad}  have hlo : ({cur_lo_expr}) = {smod}.sLo := by funext i; match i with {arms}\n"
                f"{pad}  have hhi : ({cur_hi_expr}) = {smod}.sHi := by funext i; match i with {arms}\n"
                f"{pad}  rw [hlo, hhi]; exact {smod}.shard_ok"
            )
        ax = f"⟨{sk['axis']}, by decide⟩"
        mid = cqr_str(sk["mid"])
        pl = fmt_skel_proof(sk["l"], cur_lo_expr, f"updFin ({cur_hi_expr}) {ax} {mid}", ind + 4)
        pr = fmt_skel_proof(sk["r"], f"updFin ({cur_lo_expr}) {ax} {mid}", cur_hi_expr, ind + 4)
        return (
            f"{pad}Bool.and_eq_true_iff.mpr ⟨\n"
            f"{pl},\n"
            f"{pr}⟩"
        )

    src_all = (
        hdr
        + "import Kepler.Nli.T11Direct.K2Core\n"
        + imps + "\n\n"
        + "set_option autoImplicit false\n"
        + "set_option maxRecDepth 200000\n\n"
        + f"namespace Kepler.Nli.T11Direct.{mod_name}\n"
        + "open Kepler.Nli.T11Direct.K2Core\n\n"
        + (extra_defs_lean + "\n" if extra_defs_lean else "")
        + f"def rootLo : Fin {dim} → CQR := {lo_s}\n"
        + f"def rootHi : Fin {dim} → CQR := {hi_s}\n\n"
        + f"noncomputable def tree : CTree {dim} :=\n{fmt_skel_tree(skel, 2)}\n\n"
        + f"theorem cert_ok : checkTree ({mk_dag_lean}) {sm_s} rootLo rootHi tree = true :=\n"
        + fmt_skel_proof(skel, "rootLo", "rootHi", 2) + "\n\n"
        + f"end Kepler.Nli.T11Direct.{mod_name}\n"
    )
    p_all = out_dir / f"{mod_name}.lean"
    emit.write_lean_file(p_all, src_all, max_lines=2000, forbid_heavy_imports=True)
    written.append(p_all)
    return written
