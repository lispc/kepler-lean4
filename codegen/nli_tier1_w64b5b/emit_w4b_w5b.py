#!/usr/bin/env python3
"""Self-contained zero-Mathlib emitter for Waves W4b (5 targets) & W5b (shared d4 + 7 targets).

Ingests compact enriched JSON seeds from `codegen/nli_tier1_w64b5b/seeds/` and emits strictly
zero-Mathlib Lean 4 certificate shards under `lean/Kepler/Nli/Tier1Diet/W64b5b/Shards/`.
Every emitted file passes `codegen/lib/emit.py`'s `forbid_heavy_imports=True` and `max_lines<=2000`
static guards, uses pure-kernel `by decide +kernel` with micro-batching, and has ZERO local paths.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
if (REPO_ROOT / "codegen" / "lib" / "emit.py").is_file():
    sys.path.insert(0, str(REPO_ROOT))
    from codegen.lib import emit
else:
    emit = None

GENERATOR_ID = "codegen/nli_tier1_w64b5b/emit_w4b_w5b.py"

SEED_ORDER = [
    # Wave W4b (5 targets — 1.93 GiB -> ~8 MiB)
    "w4b_2320951108",
    "w4b_7903347843",
    "w4b_7997589055",
    "w4b_2565248885",
    "w4b_1008824382",
    # Wave W5b (shared d4 + 7 targets — 279 MiB -> ~29.6 MiB)
    "w5b_shared_d4",
    "w5b_8293089898",
    "w5b_2513405547",
    "w5b_6404645741",
    "w5b_1968758929",
    "w5b_6723997360",
    "w5b_2608321088x",
    "w5b_3508342905",
]


def parse_q(s) -> F:
    return F(str(s))


def qr_lit(q) -> str:
    if isinstance(q, list) and len(q) == 2:
        return f"⟨({int(q[0])} : Int), {int(q[1])}⟩"
    q = F(q)
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


SCALE_SQRT = 10**12


def qr_list_lit(qs: list) -> str:
    if not qs:
        return "[]"
    return "[" + ", ".join(qr_lit(F(int(x), SCALE_SQRT)) for x in qs) + "]"


def vec6_lit(qs: list[F]) -> str:
    assert len(qs) == 6
    return "vec6 " + " ".join(qr_lit(q) for q in qs)


def box_lit(box: list[tuple[F, F]]) -> str:
    return f"⟨{vec6_lit([a for a, _ in box])}, {vec6_lit([b for _, b in box])}⟩"


def bool_lit(v: bool) -> str:
    return "true" if v else "false"


def sym_pairs_lit(sp: list[tuple[int, int]]) -> str:
    if not sp:
        return "[]"
    return "[" + ", ".join(f"({a}, {b})" for a, b in sp) + "]"


def filter_sym_pairs(sp: list[tuple[int, int]], dim: int, to_hi: bool) -> list[tuple[int, int]]:
    if to_hi:
        return [(a, b) for (a, b) in sp if a != dim]
    return [(a, b) for (a, b) in sp if b != dim]


def dag_expr(d: dict) -> str:
    k = d["kind"]
    if k == "cleanDeriv":
        return f"mkCleanDerivAdapter {d['idx']} {bool_lit(d['neg'])} {qr_lit(d['c'] if isinstance(d['c'], list) else parse_q(d['c']))}"
    if k == "dirtyDeriv":
        return f"mkDirtyDerivAdapter {d['idx']} {bool_lit(d['neg'])} {qr_lit(d['c'] if isinstance(d['c'], list) else parse_q(d['c']))}"
    if k == "eulerTaum":
        cy = [x if isinstance(x, list) else parse_q(x) for x in d["cy"]]
        return f"mkEulerTaumAdapter {qr_lit(d['cDih'] if isinstance(d['cDih'], list) else parse_q(d['cDih']))} {qr_lit(d['c0'] if isinstance(d['c0'], list) else parse_q(d['c0']))} ({vec6_lit(cy)})"
    if k == "deltaGt":
        return f"mkDeltaGtNodes {qr_lit(parse_q(d['sVal']))} {qr_lit(parse_q(d['thresh']))} {d['ia']} {d['ib']} {d['ic']}"
    if k == "w4b2320":
        return "mkW4b2320Nodes"
    if k == "w4b7903":
        return "mkW4b7903Nodes"
    if k == "w4b7997":
        return "mkW4b7997Nodes"
    if k == "w4b2565":
        return "mkW4b2565Nodes"
    if k == "w4b1008":
        return "mkW4b1008Nodes"
    if k == "x4StarGt":
        return f"mkX4StarGtNodes {qr_lit(parse_q(d['inv1pCtan']))} {qr_lit(parse_q(d['lbSq']))}"
    if k == "x4StarLt":
        return f"mkX4StarLtNodes {qr_lit(parse_q(d['inv1pCtan']))} {qr_lit(parse_q(d['ubSq']))}"
    if k == "scoutTaum":
        return f"mkScoutTaumNodes {qr_lit(parse_q(d['cTan']))} {qr_lit(parse_q(d['cTau']))} {d['dih1Mode']}"
    if k == "d234Lt":
        return f"mkD234LtNodes {qr_lit(d['thresh'] if isinstance(d['thresh'], list) else parse_q(d['thresh']))}"
    if k == "d1AlgQuad":
        def _v(x):
            return x if isinstance(x, list) else parse_q(x)
        return (
            f"mkD1AlgQuadAdapter {qr_lit(_v(d['aDih']))} {qr_lit(_v(d['c0']))} "
            f"{qr_lit(_v(d['c1']))} {qr_lit(_v(d['c2']))} {qr_lit(_v(d['cSlope']))}"
        )
    raise ValueError(f"Unknown DAG kind: {k}")


def d1_alg_quad_dag_body() -> str:
    return (
        "import Kepler.Nli.Tier1Diet.W64b5b.LpExtCore\n\n"
        "namespace Kepler.Nli.Tier1Diet.W64b5b.Shards\n\n"
        "open Kepler.Nli.Engines.OxCompact (mk2 mkc)\n"
        "open Kepler.Nli.Engines.LpCompact (lpPreludeNodes deltaFromABlock upsBlock d4Block rhoBlock)\n\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 200000\n\n"
        "def mkD1AlgQuadNodes (aDih c0 c1 c2 cSlope : OxI.QR) : List (OxI.NNode 6) :=\n"
        "  let bHead : List (OxI.NNode 6) := [\n"
        "    mk2 2 7 8, mk2 3 24 9,\n"
        "    mk2 2 6 8, mk2 3 26 10,\n"
        "    mk2 2 6 7, mk2 3 28 11,\n"
        "    mk2 2 6 7, mk2 2 30 8,\n"
        "    mk2 2 9 10, mk2 2 32 11,\n"
        "    mk2 2 31 33\n"
        "  ]\n"
        "  let bDel := deltaFromABlock 6 7 8 25 27 29 35\n"
        "  let bu1 := upsBlock 6 7 11 50\n"
        "  let bu2 := upsBlock 6 8 10 56\n"
        "  let bInvU : List (OxI.NNode 6) := [mk2 5 55 0, mk2 5 61 0]\n"
        "  let bd41 := d4Block 6 7 8 9 10 11 34 64\n"
        "  let bd42 := d4Block 7 8 6 10 11 9 34 73\n"
        "  let bd43 := d4Block 8 6 7 11 9 10 34 82\n"
        "  let bG : List (OxI.NNode 6) := [\n"
        "    mk2 4 6 15, mk2 4 9 15, mk2 3 34 91, mk2 3 93 92, mk2 3 12 94,\n"
        "    mk2 2 7 11, mk2 3 96 6, mk2 4 97 62,\n"
        "    mk2 2 8 10, mk2 3 99 6, mk2 4 100 63,\n"
        "    mk2 2 98 101, mk2 4 72 102, mk2 2 95 103,\n"
        "    mk2 5 1 0, mk2 4 0 105, mk2 3 7 8, mk2 2 107 9, mk2 3 12 108,\n"
        "    mk2 4 81 98, mk2 2 109 110, mk2 4 106 111,\n"
        "    mk2 5 2 0, mk2 4 0 113, mk2 3 8 7, mk2 2 115 9, mk2 3 12 116,\n"
        "    mk2 4 90 101, mk2 2 117 118, mk2 4 114 119\n"
        "  ]\n"
        "  let br1 := rhoBlock 0 121\n"
        "  let br2 := rhoBlock 1 124\n"
        "  let br3 := rhoBlock 2 127\n"
        "  let ba : List (OxI.NNode 6) := [mkc aDih, mk2 2 123 130]\n"
        "  let bFin : List (OxI.NNode 6) := [\n"
        "    mk2 4 131 104, mk2 4 126 112, mk2 2 132 133,\n"
        "    mk2 4 129 120, mk2 2 134 135,\n"
        "    mkc c0, mkc c1, mkc c2,\n"
        "    mk2 4 49 139, mk2 3 138 140,\n"
        "    mk2 4 49 141, mk2 2 137 142,\n"
        "    mk2 2 136 143,\n"
        "    mk2 4 0 14, mk2 5 145 0,\n"
        "    mkc cSlope, mk2 4 22 147,\n"
        "    mk2 3 12 72,\n"
        "    mk2 4 149 148, mk2 4 150 146,\n"
        "    mk2 2 144 151\n"
        "  ]\n"
        "  lpPreludeNodes ++ bHead ++ bDel ++ bu1 ++ bu2 ++ bInvU ++ bd41 ++ bd42 ++ bd43 ++ bG ++ br1 ++ br2 ++ br3 ++ ba ++ bFin\n\n"
        "def mkD1AlgQuadAdapter (aDih c0 c1 c2 cSlope : OxI.QR) : Nat → List OxI.QR → List (OxI.NNode 6) :=\n"
        "  fun _ _ => mkD1AlgQuadNodes aDih c0 c1 c2 cSlope\n\n"
        "end Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
    )


EXT_TARGETS: frozenset[str] = frozenset({"w5b_2608321088x", "w5b_3508342905"})
W5B_ANALYTIC_TARGETS: frozenset[str] = frozenset({
    "w5b_shared_d4",
    "w5b_8293089898",
    "w5b_2513405547",
    "w5b_6404645741",
    "w5b_1968758929",
    "w5b_6723997360",
})


def _widen_euler_s23_for_box(box: list[tuple[F, F]], sq: list) -> list:
    """Ensure `s2^2 <= VB.lo` and `VB.hi <= s3^2` for `aSqrtL` using interval-Hessian `deltaX` bounds."""
    if len(sq) != 4:
        return sq
    import math
    def iadd(A, B): return (A[0] + B[0], A[1] + B[1])
    def isub(A, B): return (A[0] - B[1], A[1] - B[0])
    def imul(A, B):
        ps = [A[0] * B[0], A[0] * B[1], A[1] * B[0], A[1] * B[1]]
        return (min(ps), max(ps))
    def iscl(k, A): return (min(k * A[0], k * A[1]), max(k * A[0], k * A[1]))
    def dX(y):
        x1, x2, x3, x4, x5, x6 = [v * v for v in y]
        return (x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6)
                + x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6)
                + x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6)
                - x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6)
    def dX_dx(x):
        x1, x2, x3, x4, x5, x6 = x
        return [
            x4 * (-2 * x1 + x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6,
            x5 * (x1 - 2 * x2 + x3 + x4 - x5 + x6) + x1 * x4 + x3 * x6 - x3 * x4 - x1 * x6,
            x6 * (x1 + x2 - 2 * x3 + x4 + x5 - x6) + x1 * x4 + x2 * x5 - x2 * x4 - x1 * x5,
            x1 * (-x1 + x2 + x3 - 2 * x4 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6,
            x2 * (x1 - x2 + x3 + x4 - 2 * x5 + x6) + x1 * x4 + x3 * x6 - x1 * x3 - x4 * x6,
            x3 * (x1 + x2 - x3 + x4 + x5 - 2 * x6) + x1 * x4 + x2 * x5 - x1 * x2 - x4 * x5,
        ]
    def d2x_int(X, i, j):
        e = [0] * 6; e[j] = 1
        res = (0.0, 0.0)
        for k in range(6):
            ek = [0] * 6; ek[k] = 1
            ejk = [0] * 6; ejk[j] += 1; ejk[k] += 1
            coef = (dX_dx(ejk)[i] - 2 * dX_dx(e)[i]) if k == j else (dX_dx(ejk)[i] - dX_dx(e)[i] - dX_dx(ek)[i])
            if coef != 0:
                res = iadd(res, iscl(coef, X[k]))
        return res
    c = [(float(a) + float(b)) / 2 for a, b in box]
    w = [(float(b) - float(a)) / 2 for a, b in box]
    v = dX(c)
    g = [2 * c[i] * dX_dx([t * t for t in c])[i] for i in range(6)]
    Y = [(c[i] - w[i], c[i] + w[i]) for i in range(6)]
    X = [imul(Y[i], Y[i]) for i in range(6)]
    x1, x2, x3, x4, x5, x6 = X
    s1 = isub(iadd(iadd(iadd(x2, x3), x5), x6), iadd(iscl(2, x1), x4))
    s2i = isub(iadd(iadd(iadd(x1, x3), x4), x6), iadd(iscl(2, x2), x5))
    s3i = isub(iadd(iadd(iadd(x1, x2), x4), x5), iadd(iscl(2, x3), x6))
    s4 = isub(iadd(iadd(iadd(x2, x3), x5), x6), iadd(x1, iscl(2, x4)))
    s5 = isub(iadd(iadd(iadd(x1, x3), x4), x6), iadd(x2, iscl(2, x5)))
    s6 = isub(iadd(iadd(iadd(x1, x2), x4), x5), iadd(x3, iscl(2, x6)))
    dx_l = [
        isub(isub(iadd(iadd(imul(x4, s1), imul(x2, x5)), imul(x3, x6)), imul(x3, x5)), imul(x2, x6)),
        isub(isub(iadd(iadd(imul(x5, s2i), imul(x1, x4)), imul(x3, x6)), imul(x3, x4)), imul(x1, x6)),
        isub(isub(iadd(iadd(imul(x6, s3i), imul(x1, x4)), imul(x2, x5)), imul(x2, x4)), imul(x1, x5)),
        isub(isub(iadd(iadd(imul(x1, s4), imul(x2, x5)), imul(x3, x6)), imul(x2, x3)), imul(x5, x6)),
        isub(isub(iadd(iadd(imul(x2, s5), imul(x1, x4)), imul(x3, x6)), imul(x1, x3)), imul(x4, x6)),
        isub(isub(iadd(iadd(imul(x3, s6), imul(x1, x4)), imul(x2, x5)), imul(x1, x2)), imul(x4, x5)),
    ]
    rem = 0.0
    for i in range(6):
        if w[i] == 0: continue
        for j in range(6):
            if w[j] == 0: continue
            if i == j:
                hii = iadd(iscl(2, dx_l[i]), iscl(4, imul(X[i], d2x_int(X, i, i))))
                rem += 0.5 * max(abs(hii[0]), abs(hii[1])) * w[i] * w[i]
            else:
                hij = iscl(4, imul(imul(Y[i], Y[j]), d2x_int(X, i, j)))
                rem += 0.5 * max(abs(hij[0]), abs(hij[1])) * w[i] * w[j]
    lin_r = sum(abs(g[i]) * w[i] for i in range(6))
    lo = v - lin_r - rem
    hi = v + lin_r + rem
    out = list(sq)
    s2f = int(out[2]) / SCALE_SQRT
    s3f = int(out[3]) / SCALE_SQRT
    if lo > 0 and s2f * s2f > lo:
        out[2] = int(math.floor(math.sqrt(lo) * 0.998 * SCALE_SQRT))
    if hi > 0 and s3f * s3f < hi:
        out[3] = int(math.ceil(math.sqrt(hi) * 1.002 * SCALE_SQRT))
    return out


def widen_ext_tree_sqrts(box: list[tuple[F, F]], node: dict, dags: list[dict]) -> dict:
    """Copy tree widening `eulerTaum` `[s2, s3]` hints when tighter than interval-Hessian `deltaX`."""
    k = node["k"]
    if k == "bisect":
        dim = node["dim"]
        cut = node["cut"] if not isinstance(node["cut"], str) else parse_q(node["cut"])
        if isinstance(cut, list):
            cut = F(int(cut[0]), int(cut[1]) + 1)
        bL = list(box); bL[dim] = (box[dim][0], cut)
        bR = list(box); bR[dim] = (cut, box[dim][1])
        return {**node, "l": widen_ext_tree_sqrts(bL, node["l"], dags), "r": widen_ext_tree_sqrts(bR, node["r"], dags)}
    if k == "disj":
        d_idx = node["d"]
        if 0 <= d_idx < len(dags) and dags[d_idx]["kind"] == "eulerTaum":
            c = node["c"]
            if c.get("s"):
                return {**node, "c": {**c, "s": _widen_euler_s23_for_box(box, c["s"])}}
        return node
    if k == "simMonoPin":
        dim = node["dim"]
        to_hi = node["side"] == "hi"
        bC = list(box)
        bC[dim] = (box[dim][1], box[dim][1]) if to_hi else (box[dim][0], box[dim][0])
        return {**node, "child": widen_ext_tree_sqrts(bC, node["child"], dags)}
    return node


def dag_expr_ext(d: dict) -> str:
    k = d["kind"]
    def _v(x):
        return x if isinstance(x, list) else parse_q(x)
    if k == "cleanDeriv":
        return f"ExtAnalyticSpec.cleanDeriv {d['idx']} {bool_lit(d['neg'])} {qr_lit(_v(d['c']))}"
    if k == "dirtyDeriv":
        return f"ExtAnalyticSpec.dirtyDeriv {d['idx']} {bool_lit(d['neg'])} {qr_lit(_v(d['c']))}"
    if k == "eulerTaum":
        cy = [_v(x) for x in d["cy"]]
        return f"ExtAnalyticSpec.eulerTaum {qr_lit(_v(d['cDih']))} {qr_lit(_v(d['c0']))} ({vec6_lit(cy)})"
    if k == "d1AlgQuad":
        return (
            f"ExtAnalyticSpec.d1AlgQuad {qr_lit(_v(d['aDih']))} {qr_lit(_v(d['c0']))} "
            f"{qr_lit(_v(d['c1']))} {qr_lit(_v(d['c2']))} {qr_lit(_v(d['cSlope']))}"
        )
    if k == "d234Lt":
        return f"ExtAnalyticSpec.d234Lt {qr_lit(_v(d['thresh']))}"
    raise ValueError(f"Unsupported ExtAnalyticSpec kind: {k}")


def dag_expr_w5b(d: dict) -> str:
    k = d["kind"]
    def _v(x):
        return x if isinstance(x, list) else parse_q(x)
    if k in ("cleanDeriv", "dirtyDeriv", "eulerTaum", "d1AlgQuad", "d234Lt"):
        return f"W5bSpec.ext ({dag_expr_ext(d)})"
    if k == "x4StarGt":
        return f"W5bSpec.x4StarGt {qr_lit(_v(d['inv1pCtan']))} {qr_lit(_v(d['lbSq']))}"
    if k == "x4StarLt":
        return f"W5bSpec.x4StarLt {qr_lit(_v(d['inv1pCtan']))} {qr_lit(_v(d['ubSq']))}"
    if k == "scoutTaum":
        return f"W5bSpec.scoutTaum {qr_lit(_v(d['cTan']))} {qr_lit(_v(d['cTau']))}"
    raise ValueError(f"Unsupported W5bSpec kind: {k}")


def dags_list_expr(dags: list[dict], use_ext: bool = False, use_w5b: bool = False) -> str:
    fn = dag_expr_w5b if use_w5b else (dag_expr_ext if use_ext else dag_expr)
    return "[" + ", ".join(fn(d) for d in dags) + "]"


def eval_count(node: dict) -> int:
    k = node["k"]
    if k in ("k2t", "quad", "dualChol", "disj"):
        return 1
    if k == "symPrune":
        return 0
    if k == "bisect":
        return eval_count(node["l"]) + eval_count(node["r"])
    if k == "monoPin":
        return 1 + eval_count(node["ch"])
    if k == "simMonoPin":
        return len(node["tags"]) + eval_count(node["child"])
    if k == "concaveSplit":
        return 1 + eval_count(node["lo"]) + eval_count(node["hi"])
    raise ValueError(f"Unknown node kind: {k}")


def format_lp_leaf(node: dict) -> str:
    k = node["k"]
    if k == "k2t":
        return f".k2t {node['t']} {qr_list_lit(node.get('s', []))}"
    if k == "quad":
        return f".quad {node['t']} {qr_list_lit(node.get('s', []))}"
    if k == "dualChol":
        lam = " ".join(str(int(v)) for v in node["lam"])
        return f".dualChol {node['t']} {qr_list_lit(node.get('s', []))} (vec6Nat {lam})"
    raise ValueError(f"Unknown LpTreeL2Plus leaf kind: {k}")


def format_sim_tree(node: dict, indent: int = 2) -> str:
    pad = " " * indent
    k = node["k"]
    if k in ("k2t", "quad", "dualChol"):
        return f"{pad}{format_lp_leaf(node)}"
    if k == "disj":
        return f"{pad}.disj {node['d']} ({format_lp_leaf(node['c'])})"
    if k == "symPrune":
        return f"{pad}.symPrune {node['a']} {node['b']}"
    if k == "bisect":
        ls = format_sim_tree(node["l"], indent + 1)
        rs = format_sim_tree(node["r"], indent + 1)
        return f"{pad}.bisect {node['dim']} {qr_lit(parse_q(node['cut']))} (\n{ls}) (\n{rs})"
    if k == "monoPin":
        ch = format_sim_tree(node["ch"], indent + 1)
        return f"{pad}.monoPin {node['dim']} {bool_lit(bool(node['hi']))} {node['t']} {qr_list_lit(node.get('s', []))} (\n{ch})"
    if k == "simMonoPin":
        tags_s = "[" + ", ".join(str(int(t)) for t in node["tags"]) + "]"
        sq_s = "[" + ", ".join(qr_list_lit(sq) for sq in node["sqrts"]) + "]"
        ch = format_sim_tree(node["child"], indent + 1)
        return f"{pad}.simMonoPin {node['dim']} {bool_lit(node['side'] == 'hi')} {tags_s} {sq_s} (\n{ch})"
    if k == "concaveSplit":
        lo_s = format_sim_tree(node["lo"], indent + 1)
        hi_s = format_sim_tree(node["hi"], indent + 1)
        return f"{pad}.concaveSplit {node['dim']} {node['t']} {qr_list_lit(node.get('s', []))} (\n{lo_s}) (\n{hi_s})"
    raise ValueError(f"Unknown SimTreeL2Plus kind: {k}")


def format_sim_tree_compact(node: dict) -> str:
    k = node["k"]
    if k in ("k2t", "quad", "dualChol"):
        return f"({format_lp_leaf(node)})"
    if k == "disj":
        return f"(.disj {node['d']} ({format_lp_leaf(node['c'])}))"
    if k == "symPrune":
        return f"(.symPrune {node['a']} {node['b']})"
    if k == "bisect":
        return f"(.bisect {node['dim']} {qr_lit(node['cut'])} {format_sim_tree_compact(node['l'])} {format_sim_tree_compact(node['r'])})"
    if k == "monoPin":
        return f"(.monoPin {node['dim']} {bool_lit(bool(node['hi']))} {node['t']} {qr_list_lit(node.get('s', []))} {format_sim_tree_compact(node['ch'])})"
    if k == "simMonoPin":
        tags_s = "[" + ", ".join(str(int(t)) for t in node["tags"]) + "]"
        sq_s = "[" + ", ".join(qr_list_lit(sq) for sq in node["sqrts"]) + "]"
        return f"(.simMonoPin {node['dim']} {bool_lit(node['side'] == 'hi')} {tags_s} {sq_s} {format_sim_tree_compact(node['child'])})"
    if k == "concaveSplit":
        return f"(.concaveSplit {node['dim']} {node['t']} {qr_list_lit(node.get('s', []))} {format_sim_tree_compact(node['lo'])} {format_sim_tree_compact(node['hi'])})"
    raise ValueError(f"Compact mode does not support node kind: {k}")


def emit_compact_sim_section(
    prefix: str,
    dags_name: str,
    root_box: list[tuple],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    *,
    max_batch_evals: int = 4,
    chk_fn: str = "checkSimTreeFlat56",
    chk_pfx: str = "checkSimTreeFlat56",
) -> list[str]:
    sp_s = sym_pairs_lit(sym_pairs)
    decls: list[str] = []
    ctr = [0]

    def rec(cur_box, node, is_root):
        ev = eval_count(node)
        if ev <= max_batch_evals and not is_root:
            i = ctr[0]; ctr[0] += 1
            xn, tn, hn = f"{prefix}_x{i}", f"{prefix}_t{i}", f"{prefix}_h{i}"
            decls.append(f"noncomputable def {xn} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"noncomputable def {tn} : SimTreeL2Plus := {format_sim_tree_compact(node)}")
            decls.append(f"private theorem {hn} : {chk_fn} {dags_name} none {sp_s} {xn} {tn} = true := by decide +kernel")
            return xn, tn, hn
        assert node["k"] == "bisect"
        dim = node["dim"]
        cut = node["cut"]
        bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
        bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
        xL, tL, hL = rec(bL, node["l"], False)
        xR, tR, hR = rec(bR, node["r"], False)
        i = ctr[0]; ctr[0] += 1
        xn = f"box_{prefix}" if is_root else f"{prefix}_x{i}"
        tn = f"tree_{prefix}" if is_root else f"{prefix}_t{i}"
        hn = f"cert_{prefix}" if is_root else f"{prefix}_h{i}"
        hv = "" if is_root else "private "
        decls.append(f"noncomputable def {xn} : CBox6 := {box_lit(cur_box)}")
        decls.append(f"noncomputable def {tn} : SimTreeL2Plus := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
        decls.append(f"{hv}theorem {hn} : {chk_fn} {dags_name} none {sp_s} {xn} {tn} = true := {chk_pfx}_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}")
        return xn, tn, hn

    rec(root_box, tree, True)
    return decls


def emit_batched_sim_section(
    prefix: str,
    dags_name: str,
    root_box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    *,
    max_batch_evals: int = 6,
    use_flat56: bool = False,
    use_ext: bool = False,
    use_w5b: bool = False,
) -> list[str]:
    chk_fn = "checkSimTreeW5b" if use_w5b else ("checkSimTreeExt" if use_ext else ("checkSimTreeFlat56" if use_flat56 else "checkSimTreeL2Plus"))
    chk_pfx = "checkSimTreeW5b" if use_w5b else ("checkSimTreeExt" if use_ext else ("checkSimTreeFlat56" if use_flat56 else "checkSimTree"))
    decls: list[str] = []
    counter = [0]

    def fresh() -> int:
        i = counter[0]
        counter[0] += 1
        return i

    def rec(cur_box: list[tuple[F, F]], cur_sp: list[tuple[int, int]], node: dict, is_root: bool):
        ev = eval_count(node)
        sp_s = sym_pairs_lit(cur_sp)
        k = node["k"]
        if ev <= max_batch_evals or k in ("k2t", "quad", "dualChol", "disj", "symPrune"):
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            vis = ("@[expose] " if use_w5b else "") if is_root else ("" if use_ext else "private ")
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            d_vis = "" if (is_root or use_ext) else "private "
            t_vis = "" if is_root else "private "
            t_body = format_sim_tree_compact(node) if (use_ext or use_w5b) else f"\n{format_sim_tree(node)}"
            decls.append(f"{d_vis}noncomputable def {tname} : SimTreeL2Plus := {t_body}".replace(":= \n", ":=\n"))
            decls.append(
                f"{t_vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true := by decide +kernel"
            )
            return xname, tname, hname

        if k == "bisect":
            dim = node["dim"]
            cut = parse_q(node["cut"])
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            xL, tL, hL = rec(bL, cur_sp, node["l"], False)
            xR, tR, hR = rec(bR, cur_sp, node["r"], False)
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            b_vis = ("@[expose] " if use_w5b else "") if is_root else ("" if use_ext else "private ")
            d_vis = "" if (is_root or use_ext) else "private "
            vis = "" if is_root else "private "
            decls.append(f"{b_vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{d_vis}noncomputable def {tname} : SimTreeL2Plus := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true :=\n"
                f"  {chk_pfx}_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname

        if k == "monoPin":
            dim = node["dim"]
            to_hi = bool(node["hi"])
            bC = list(cur_box)
            bC[dim] = (cur_box[dim][1], cur_box[dim][1]) if to_hi else (cur_box[dim][0], cur_box[dim][0])
            nsp = filter_sym_pairs(cur_sp, dim, to_hi)
            xC, tC, hC = rec(bC, nsp, node["ch"], False)
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            b_vis = ("@[expose] " if use_w5b else "") if is_root else ("" if use_ext else "private ")
            d_vis = "" if (is_root or use_ext) else "private "
            vis = "" if is_root else "private "
            decls.append(f"{b_vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"{d_vis}noncomputable def {tname} : SimTreeL2Plus := "
                f".monoPin {dim} {bool_lit(to_hi)} {node['t']} {qr_list_lit(node.get('s', []))} {tC}"
            )
            decls.append(
                f"{vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true :=\n"
                f"  {chk_pfx}_monoPin_eq {xC} (by decide +kernel) {hC}"
            )
            return xname, tname, hname

        if k == "simMonoPin":
            dim = node["dim"]
            to_hi = node["side"] == "hi"
            bC = list(cur_box)
            bC[dim] = (cur_box[dim][1], cur_box[dim][1]) if to_hi else (cur_box[dim][0], cur_box[dim][0])
            nsp = filter_sym_pairs(cur_sp, dim, to_hi)
            xC, tC, hC = rec(bC, nsp, node["child"], False)
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            b_vis = ("@[expose] " if use_w5b else "") if is_root else ("" if use_ext else "private ")
            d_vis = "" if (is_root or use_ext) else "private "
            vis = "" if is_root else "private "
            tags_s = "[" + ", ".join(str(int(t)) for t in node["tags"]) + "]"
            sq_s = "[" + ", ".join(qr_list_lit(sq) for sq in node["sqrts"]) + "]"
            decls.append(f"{b_vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"{d_vis}noncomputable def {tname} : SimTreeL2Plus := "
                f".simMonoPin {dim} {bool_lit(to_hi)} {tags_s} {sq_s} {tC}"
            )
            decls.append(
                f"{vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true :=\n"
                f"  {chk_pfx}_simMonoPin_eq {xC} (by decide +kernel) {hC}"
            )
            return xname, tname, hname

        if k == "concaveSplit":
            dim = node["dim"]
            bLo = list(cur_box); bLo[dim] = (cur_box[dim][0], cur_box[dim][0])
            bHi = list(cur_box); bHi[dim] = (cur_box[dim][1], cur_box[dim][1])
            nspLo = filter_sym_pairs(cur_sp, dim, False)
            nspHi = filter_sym_pairs(cur_sp, dim, True)
            xLo, tLo, hLo = rec(bLo, nspLo, node["lo"], False)
            xHi, tHi, hHi = rec(bHi, nspHi, node["hi"], False)
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            b_vis = ("@[expose] " if use_w5b else "") if is_root else ("" if use_ext else "private ")
            d_vis = "" if (is_root or use_ext) else "private "
            vis = "" if is_root else "private "
            decls.append(f"{b_vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"{d_vis}noncomputable def {tname} : SimTreeL2Plus := "
                f".concaveSplit {dim} {node['t']} {qr_list_lit(node.get('s', []))} {tLo} {tHi}"
            )
            decls.append(
                f"{vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true :=\n"
                f"  {chk_pfx}_concaveSplit_eq {xLo} {xHi} (by decide +kernel) {hLo} {hHi}"
            )
            return xname, tname, hname

        raise ValueError(f"Unknown node kind: {k}")

    rec(root_box, sym_pairs, tree, True)
    return decls


def write_checked(path: Path, body: str, seed_sha: str, max_lines: int = 2000) -> str:
    if emit is not None:
        hdr = emit.make_header(GENERATOR_ID, seed_sha)
        src = hdr + body
        emit.write_lean_file(path, src, max_lines=max_lines, forbid_heavy_imports=True)
        return hashlib.sha256(src.encode("utf-8")).hexdigest()
    hdr = (
        f"-- GENERATED BY: {GENERATOR_ID}\n"
        f"-- INPUT_SHA256: {seed_sha}\n"
        "-- DO NOT HAND-EDIT (modify the generator and re-emit instead)\n\n"
    )
    src = hdr + body
    lines = src.splitlines()
    assert len(lines) <= max_lines, f"{path.name}: {len(lines)} lines > {max_lines}"
    assert "-/" not in src, f"{path.name}: forbidden block-comment closer"
    for bad in ("sorry", "admit", "axiom", "native_decide", "import Mathlib"):
        assert bad not in src, f"{path.name}: forbidden token {bad}"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(src, encoding="utf-8")
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


def shard_header(imports: list[str], extra_open: str = "", *, as_module: bool = False, expose_section: bool = False) -> str:
    if as_module:
        imp_lines = "\n".join(f"public import {m}" for m in imports)
        sec = "@[expose] public section" if expose_section else "public section"
        hdr = f"module\n\n{imp_lines}\n\n{sec}\n\n"
    else:
        imp_lines = "\n".join(f"import {m}" for m in imports)
        hdr = f"{imp_lines}\n\n"
    return (
        hdr
        + "namespace Kepler.Nli.Tier1Diet.W64b5b.Shards\n\n"
        + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        + "open Kepler.Nli.Engines.LpCompact (vec6Nat cbox_ext mkCleanDerivAdapter mkDirtyDerivAdapter mkEulerTaumAdapter)\n"
        + "open Kepler.Nli.Tier1Diet.W64b5b\n"
        + f"{extra_open}"
        + "\n"
        + "set_option autoImplicit false\n"
        + "set_option maxRecDepth 200000\n"
        + "set_option maxHeartbeats 8000000\n\n"
    )


def emit_target(
    seed_path: Path,
    out_dir: Path,
    max_shard_evals: int,
    max_batch_evals: int,
    inline_evals: int = 30,
    defer_root: bool = False,
):
    raw = seed_path.read_bytes()
    seed_sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    tid = data["id"]  # e.g. W4b_2320951108, W5b_8293089898
    use_ext = seed_path.stem in EXT_TARGETS
    use_w5b = seed_path.stem in W5B_ANALYTIC_TARGETS
    use_flat56 = tid.startswith("W5b_") and not use_ext and not use_w5b
    chk_fn = "checkSimTreeW5b" if use_w5b else ("checkSimTreeExt" if use_ext else ("checkSimTreeFlat56" if use_flat56 else "checkSimTreeL2Plus"))
    chk_pfx = "checkSimTreeW5b" if use_w5b else ("checkSimTreeExt" if use_ext else ("checkSimTreeFlat56" if use_flat56 else "checkSimTree"))
    dags_type = "List W5bSpec" if use_w5b else ("List ExtAnalyticSpec" if use_ext else "List (Nat → List OxI.QR → List (OxI.NNode 6))")
    base_imps = (
        ["Kepler.Nli.Certs.Tier1Diet.W64b5b.W5bAnalyticCore"]
        if use_w5b
        else (
            ["Kepler.Nli.Certs.Tier1Diet.AnalyticExtCore"]
            if use_ext
            else (
                ["Kepler.Nli.Tier1Diet.W64b5b.LpExtCore", "Kepler.Nli.Engines.FlatJet56.Core"]
                if use_flat56
                else ["Kepler.Nli.Tier1Diet.W64b5b.LpExtCore"]
            )
        )
    )
    extra_open = (
        "open Kepler.Nli.Tier1Diet.AnalyticExt\nopen Kepler.Nli.Tier1Diet.W64b5b.W5bAnalytic\n"
        if use_w5b
        else ("open Kepler.Nli.Tier1Diet.AnalyticExt\n" if use_ext else ("open Kepler.Nli.Engines.FlatJet56\n" if use_flat56 else ""))
    )
    written_modules: list[str] = []

    trees = data["trees"]
    has_d1_alg_quad = (not use_ext) and (not use_w5b) and any(d["kind"] == "d1AlgQuad" for t in trees for d in t["dags"])
    d1_dag_import = None if (use_ext or use_w5b) else data.get("d1DagImport")
    if has_d1_alg_quad and not d1_dag_import:
        dag_mod = f"{tid}_D1Dag"
        dag_path = out_dir / f"{dag_mod}.lean"
        sha = write_checked(dag_path, d1_alg_quad_dag_body(), seed_sha, max_lines=2000)
        print(f"  wrote {dag_path.name}: {len(dag_path.read_text().splitlines())} lines (sha256={sha[:12]})")
        written_modules.append(dag_mod)
        base_imps = base_imps + [f"Kepler.Nli.Tier1Diet.W64b5b.Shards.{dag_mod}"]
    elif has_d1_alg_quad and d1_dag_import:
        shard_d1_imp = d1_dag_import
    total_ev = sum(eval_count(t["tree"]) for t in trees)

    if total_ev <= max_shard_evals:
        # Emit all trees for this target in a single zero-Mathlib shard file!
        parts = [shard_header(base_imps, extra_open=extra_open, as_module=use_w5b)]
        for t in trees:
            t_prefix = f"{tid}_{t['name']}"
            dname = f"dags_{t_prefix}"
            box = [(parse_q(a), parse_q(b)) for a, b in t["box"]]
            sp = [(int(a), int(b)) for a, b in t["symPairs"]]
            exp_pfx = "@[expose] " if use_w5b else ""
            parts.append(f"{exp_pfx}abbrev {dname} : {dags_type} :=\n  {dags_list_expr(t['dags'], use_ext=use_ext, use_w5b=use_w5b)}\n")
            t_node = widen_ext_tree_sqrts(box, t["tree"], t["dags"]) if use_w5b else t["tree"]
            decls = emit_batched_sim_section(t_prefix, dname, box, sp, t_node, max_batch_evals=max_batch_evals, use_flat56=use_flat56, use_ext=use_ext, use_w5b=use_w5b)
            parts.append("\n\n".join(decls) + "\n\n")
        parts.append("end Kepler.Nli.Tier1Diet.W64b5b.Shards\n")
        out_path = out_dir / f"{tid}.lean"
        sha = write_checked(out_path, "".join(parts), seed_sha, max_lines=2000)
        nlines = len(out_path.read_text().splitlines())
        print(f"  wrote {out_path.name}: {nlines} lines, {total_ev} evals (sha256={sha[:12]})")
        written_modules.append(tid)
        return written_modules

    # Auto-shard large target: split any tree exceeding max_shard_evals into S0, S1, ... sub-shards!
    sub_idx = [0]
    sub_imports: list[str] = []
    root_parts: list[str] = []

    for t in trees:
        t_prefix = f"{tid}_{t['name']}"
        dname = f"dags_{t_prefix}"
        dags_expr_s = dags_list_expr(t["dags"], use_ext=use_ext, use_w5b=use_w5b)
        box = [(parse_q(a), parse_q(b)) for a, b in t["box"]]
        sp = [(int(a), int(b)) for a, b in t["symPairs"]]
        t_node = widen_ext_tree_sqrts(box, t["tree"], t["dags"]) if ((use_ext or use_w5b) and not t.get("compactShard")) else t["tree"]
        ev = eval_count(t_node)

        if t.get("compactShard"):
            smod = f"{tid}_{t['shardName']}"
            sub_imports.append(f"Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.{smod}")
            s_imps = base_imps + ([d1_dag_import] if d1_dag_import and any(d["kind"] == "d1AlgQuad" for d in t["dags"]) else [])
            s_open = (
                "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
                "open Kepler.Nli.Engines.LpCompact (vec6Nat cbox_ext)\n"
                "open Kepler.Nli.Tier1Diet.W64b5b\n"
                f"{extra_open}"
            )
            imp_lines = "\n".join(f"public import {m}" for m in s_imps)
            s_hdr = (
                f"module\n\n{imp_lines}\n\n@[expose] public section\n\n"
                "namespace Kepler.Nli.Tier1Diet.W64b5b.Shards\n\n"
                f"{s_open}\n"
                "set_option autoImplicit false\n"
                "set_option maxRecDepth 200000\n"
                "set_option maxHeartbeats 8000000\n\n"
            )
            s_box = [(a if isinstance(a, list) else parse_q(a), b if isinstance(b, list) else parse_q(b)) for a, b in t["box"]]
            sbody = (
                s_hdr
                + f"abbrev {dname} : {dags_type} :=\n  {dags_expr_s}\n\n"
                + "\n".join(emit_compact_sim_section(t_prefix, dname, s_box, sp, t["tree"], max_batch_evals=(16 if use_ext else t.get("maxBatch", 4)), chk_fn=chk_fn, chk_pfx=chk_pfx))
                + "\n\nend Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
            )
            sp_path = out_dir / f"{smod}.lean"
            sha = write_checked(sp_path, sbody, seed_sha, max_lines=2000)
            print(f"  wrote {sp_path.name} (compact): {len(sp_path.read_text().splitlines())} lines, {ev} evals (sha256={sha[:12]})")
            written_modules.append(smod)
            continue

        if ev <= max_shard_evals:
            # Emit this smaller companion tree (e.g. x4StarLb, d4Pin) in a dedicated sub-shard or directly in root!
            if ev <= inline_evals:
                root_parts.append(f"abbrev {dname} : {dags_type} :=\n  {dags_expr_s}\n\n")
                decls = emit_batched_sim_section(t_prefix, dname, box, sp, t_node, max_batch_evals=max_batch_evals, use_flat56=use_flat56, use_ext=use_ext, use_w5b=use_w5b)
                root_parts.append("\n\n".join(decls) + "\n\n")
            else:
                sname = t.get("shardName") or f"S{sub_idx[0]}"
                smod = f"{tid}_{sname}"
                if not t.get("shardName"):
                    sub_idx[0] += 1
                sub_imports.append(f"Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.{smod}")
                sbody = (
                    shard_header(base_imps, extra_open=extra_open, as_module=True, expose_section=use_ext)
                    + f"abbrev {dname} : {dags_type} :=\n  {dags_expr_s}\n\n"
                    + "\n\n".join(emit_batched_sim_section(t_prefix, dname, box, sp, t_node, max_batch_evals=max_batch_evals, use_flat56=use_flat56, use_ext=use_ext, use_w5b=use_w5b))
                    + "\n\nend Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
                )
                sp_path = out_dir / f"{smod}.lean"
                sha = write_checked(sp_path, sbody, seed_sha, max_lines=2000)
                print(f"  wrote {sp_path.name}: {len(sp_path.read_text().splitlines())} lines, {ev} evals (sha256={sha[:12]})")
                written_modules.append(smod)
            continue

        # Split large tree at bisect / monoPin / simMonoPin / concaveSplit into sub-shards of <= max_shard_evals!
        root_decls: list[str] = []
        root_decls.append(f"abbrev {dname} : {dags_type} :=\n  {dags_expr_s}")
        rcnt = [0]

        def rf() -> int:
            i = rcnt[0]
            rcnt[0] += 1
            return i

        def split_rec(cur_box: list[tuple[F, F]], cur_sp: list[tuple[int, int]], node: dict, is_root: bool):
            nev = eval_count(node)
            sp_s = sym_pairs_lit(cur_sp)
            k = node["k"]
            if nev <= max_shard_evals or k in ("k2t", "quad", "dualChol", "disj", "symPrune"):
                si = sub_idx[0]
                sub_idx[0] += 1
                smod = f"{tid}_S{si}"
                sub_pref = f"{t_prefix}_S{si}"
                sub_dname = f"dags_{sub_pref}"
                sub_imports.append(f"Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.{smod}")
                sbody = (
                    shard_header(base_imps, extra_open=extra_open, as_module=True, expose_section=use_ext)
                    + f"abbrev {sub_dname} : {dags_type} :=\n  {dags_expr_s}\n\n"
                    + "\n\n".join(emit_batched_sim_section(sub_pref, sub_dname, cur_box, cur_sp, node, max_batch_evals=max_batch_evals, use_flat56=use_flat56, use_ext=use_ext, use_w5b=use_w5b))
                    + "\n\nend Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
                )
                sp_path = out_dir / f"{smod}.lean"
                sha = write_checked(sp_path, sbody, seed_sha, max_lines=2000)
                print(f"  wrote {sp_path.name}: {len(sp_path.read_text().splitlines())} lines, {nev} evals (sha256={sha[:12]})")
                written_modules.append(smod)
                return f"box_{sub_pref}", f"tree_{sub_pref}", f"cert_{sub_pref}"

            if k == "bisect":
                dim = node["dim"]
                cut = parse_q(node["cut"])
                bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
                bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
                xL, tL, hL = split_rec(bL, cur_sp, node["l"], False)
                xR, tR, hR = split_rec(bR, cur_sp, node["r"], False)
                i = rf()
                xname = f"box_{t_prefix}" if is_root else f"{t_prefix}_rx{i}"
                tname = f"tree_{t_prefix}" if is_root else f"{t_prefix}_rt{i}"
                hname = f"cert_{t_prefix}" if is_root else f"{t_prefix}_rh{i}"
                d_vis = "" if (is_root or use_ext) else "private "
                vis = "" if is_root else "private "
                root_decls.append(f"{d_vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
                root_decls.append(f"{d_vis}noncomputable def {tname} : SimTreeL2Plus := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
                root_decls.append(
                    f"{vis}theorem {hname} : {chk_fn} {dname} none {sp_s} {xname} {tname} = true :=\n"
                    f"  {chk_pfx}_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
                )
                return xname, tname, hname

            if k == "monoPin":
                dim = node["dim"]
                to_hi = bool(node["hi"])
                bC = list(cur_box)
                bC[dim] = (cur_box[dim][1], cur_box[dim][1]) if to_hi else (cur_box[dim][0], cur_box[dim][0])
                nsp = filter_sym_pairs(cur_sp, dim, to_hi)
                xC, tC, hC = split_rec(bC, nsp, node["ch"], False)
                i = rf()
                xname = f"box_{t_prefix}" if is_root else f"{t_prefix}_rx{i}"
                tname = f"tree_{t_prefix}" if is_root else f"{t_prefix}_rt{i}"
                hname = f"cert_{t_prefix}" if is_root else f"{t_prefix}_rh{i}"
                d_vis = "" if (is_root or use_ext) else "private "
                vis = "" if is_root else "private "
                root_decls.append(f"{d_vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
                root_decls.append(
                    f"{d_vis}noncomputable def {tname} : SimTreeL2Plus := "
                    f".monoPin {dim} {bool_lit(to_hi)} {node['t']} {qr_list_lit(node.get('s', []))} {tC}"
                )
                root_decls.append(
                    f"{vis}theorem {hname} : {chk_fn} {dname} none {sp_s} {xname} {tname} = true :=\n"
                    f"  {chk_pfx}_monoPin_eq {xC} (by decide +kernel) {hC}"
                )
                return xname, tname, hname

            if k == "simMonoPin":
                dim = node["dim"]
                to_hi = node["side"] == "hi"
                bC = list(cur_box)
                bC[dim] = (cur_box[dim][1], cur_box[dim][1]) if to_hi else (cur_box[dim][0], cur_box[dim][0])
                nsp = filter_sym_pairs(cur_sp, dim, to_hi)
                xC, tC, hC = split_rec(bC, nsp, node["child"], False)
                i = rf()
                xname = f"box_{t_prefix}" if is_root else f"{t_prefix}_rx{i}"
                tname = f"tree_{t_prefix}" if is_root else f"{t_prefix}_rt{i}"
                hname = f"cert_{t_prefix}" if is_root else f"{t_prefix}_rh{i}"
                d_vis = "" if (is_root or use_ext) else "private "
                vis = "" if is_root else "private "
                tags_s = "[" + ", ".join(str(int(t)) for t in node["tags"]) + "]"
                sq_s = "[" + ", ".join(qr_list_lit(sq) for sq in node["sqrts"]) + "]"
                root_decls.append(f"{d_vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
                root_decls.append(
                    f"{d_vis}noncomputable def {tname} : SimTreeL2Plus := "
                    f".simMonoPin {dim} {bool_lit(to_hi)} {tags_s} {sq_s} {tC}"
                )
                root_decls.append(
                    f"{vis}theorem {hname} : {chk_fn} {dname} none {sp_s} {xname} {tname} = true :=\n"
                    f"  {chk_pfx}_simMonoPin_eq {xC} (by decide +kernel) {hC}"
                )
                return xname, tname, hname

            if k == "concaveSplit":
                dim = node["dim"]
                bLo = list(cur_box); bLo[dim] = (cur_box[dim][0], cur_box[dim][0])
                bHi = list(cur_box); bHi[dim] = (cur_box[dim][1], cur_box[dim][1])
                nspLo = filter_sym_pairs(cur_sp, dim, False)
                nspHi = filter_sym_pairs(cur_sp, dim, True)
                xLo, tLo, hLo = split_rec(bLo, nspLo, node["lo"], False)
                xHi, tHi, hHi = split_rec(bHi, nspHi, node["hi"], False)
                i = rf()
                xname = f"box_{t_prefix}" if is_root else f"{t_prefix}_rx{i}"
                tname = f"tree_{t_prefix}" if is_root else f"{t_prefix}_rt{i}"
                hname = f"cert_{t_prefix}" if is_root else f"{t_prefix}_rh{i}"
                d_vis = "" if (is_root or use_ext) else "private "
                vis = "" if is_root else "private "
                root_decls.append(f"{d_vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
                root_decls.append(
                    f"{d_vis}noncomputable def {tname} : SimTreeL2Plus := "
                    f".concaveSplit {dim} {node['t']} {qr_list_lit(node.get('s', []))} {tLo} {tHi}"
                )
                root_decls.append(
                    f"{vis}theorem {hname} : {chk_fn} {dname} none {sp_s} {xname} {tname} = true :=\n"
                    f"  {chk_pfx}_concaveSplit_eq {xLo} {xHi} (by decide +kernel) {hLo} {hHi}"
                )
                return xname, tname, hname

            raise ValueError(f"Unknown node kind: {k}")

        split_rec(box, sp, t_node, True)
        root_parts.append("\n\n".join(root_decls) + "\n\n")

    if defer_root:
        return written_modules, (base_imps, sub_imports, extra_open, root_parts, seed_sha)

    root_body = (
        shard_header(base_imps + sub_imports, extra_open=extra_open, as_module=True, expose_section=use_ext)
        + "".join(root_parts)
        + "end Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
    )
    out_path = out_dir / f"{tid}.lean"
    sha = write_checked(out_path, root_body, seed_sha, max_lines=2000)
    print(f"  wrote {out_path.name} (root aggregator, {len(sub_imports)} sub-shards): {len(out_path.read_text().splitlines())} lines (sha256={sha[:12]})")
    written_modules.append(tid)
    return written_modules


FAST_ANALYTIC_A = [
    "w5b_shared_d4",
    "w5b_1968758929",
    "w5b_2513405547",
]
FAST_ANALYTIC_B = [
    "w5b_6723997360",
    "w5b_8293089898",
]
EXT_ROOT_TARGETS = ["w5b_2608321088x", "w5b_3508342905"]


def emit_packed_fast_analytic(seeds_dir: Path, out_dir: Path, mod_name: str, names: list[str], max_batch_evals: int = 8) -> str:
    """Pack fast zero-Mathlib `W5bAnalyticCore` targets into one balanced shard module (`<= 8s`)."""
    base_imps = ["Kepler.Nli.Certs.Tier1Diet.W64b5b.W5bAnalyticCore"]
    extra_open = "open Kepler.Nli.Tier1Diet.AnalyticExt\nopen Kepler.Nli.Tier1Diet.W64b5b.W5bAnalytic\n"
    parts = [shard_header(base_imps, extra_open=extra_open, as_module=True, expose_section=False)]
    h = hashlib.sha256()
    tot_ev = 0
    for name in names:
        sp = seeds_dir / f"{name}.json"
        raw = sp.read_bytes()
        h.update(raw)
        data = json.loads(raw.decode("utf-8"))
        tid = data["id"]
        for t in data["trees"]:
            t_prefix = f"{tid}_{t['name']}"
            dname = f"dags_{t_prefix}"
            box = [(parse_q(a), parse_q(b)) for a, b in t["box"]]
            sym = [(int(a), int(b)) for a, b in t["symPairs"]]
            parts.append(f"@[expose] abbrev {dname} : List W5bSpec :=\n  {dags_list_expr(t['dags'], use_ext=False, use_w5b=True)}\n")
            t_node = widen_ext_tree_sqrts(box, t["tree"], t["dags"])
            tot_ev += eval_count(t_node)
            decls = emit_batched_sim_section(
                t_prefix, dname, box, sym, t_node,
                max_batch_evals=max_batch_evals, use_flat56=False, use_ext=False, use_w5b=True,
            )
            parts.append("\n\n".join(decls) + "\n\n")
    parts.append("end Kepler.Nli.Tier1Diet.W64b5b.Shards\n")
    out_path = out_dir / f"{mod_name}.lean"
    sha = write_checked(out_path, "".join(parts), h.hexdigest(), max_lines=2000)
    nlines = len(out_path.read_text().splitlines())
    print(f"  wrote {out_path.name} (packed {len(names)} fast analytic targets): {nlines} lines, {tot_ev} evals (sha256={sha[:12]})")
    return mod_name


# Exact per-target sharding/batching defaults matching `manifest_tier1_w64b5b.sha256`
TARGET_SHARD_DEFAULTS: dict[str, tuple[int, int, int]] = {
    "w5b_2608321088x": (250, 16, 30),
    "w5b_3508342905": (290, 16, 100),
    "w5b_shared_d4": (260, 8, 260),
    "w5b_8293089898": (260, 8, 260),
    "w5b_2513405547": (260, 8, 260),
    "w5b_6404645741": (260, 8, 260),
    "w5b_1968758929": (260, 8, 260),
    "w5b_6723997360": (260, 8, 260),
}
DEFAULT_SHARD_PARAMS: tuple[int, int, int] = (65, 6, 30)


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit Waves W4b & W5b zero-Mathlib Lean 4 shards.")
    ap.add_argument("--seeds-dir", type=Path, default=SCRIPT_DIR / "seeds")
    ap.add_argument("--out-dir", type=Path, default=REPO_ROOT / "lean/Kepler/Nli/Certs/Tier1Diet/W64b5b/Shards")
    ap.add_argument("--max-shard-evals", type=int, default=None)
    ap.add_argument("--max-batch-evals", type=int, default=None)
    ap.add_argument("--inline-evals", type=int, default=None)
    ap.add_argument("--targets", nargs="*", default=None, help="Subset of seed basenames (default: active W5b consolidated)")
    args = ap.parse_args()

    if args.targets is None:
        all_mods: list[str] = []
        print("=== Emitting W5b_FastA (3 packed fast targets) ===")
        all_mods.append(emit_packed_fast_analytic(args.seeds_dir, args.out_dir, "W5b_FastA", FAST_ANALYTIC_A, max_batch_evals=8))

        print("=== Emitting W5b_FastB (2 packed fast targets) ===")
        all_mods.append(emit_packed_fast_analytic(args.seeds_dir, args.out_dir, "W5b_FastB", FAST_ANALYTIC_B, max_batch_evals=8))

        print("=== Emitting w5b_6404645741 ===")
        d_mse, d_mbe, d_inl = TARGET_SHARD_DEFAULTS["w5b_6404645741"]
        all_mods.extend(emit_target(args.seeds_dir / "w5b_6404645741.json", args.out_dir, d_mse, d_mbe, inline_evals=d_inl))

        ext_imps: list[str] = []
        ext_root_parts: list[str] = []
        ext_extra_open = ""
        ext_h = hashlib.sha256()
        for name in EXT_ROOT_TARGETS:
            print(f"=== Emitting {name} (sub-shards + deferred root) ===")
            d_mse, d_mbe, d_inl = TARGET_SHARD_DEFAULTS[name]
            sub_mods, (b_imps, s_imps, e_open, r_parts, s_sha) = emit_target(
                args.seeds_dir / f"{name}.json", args.out_dir, d_mse, d_mbe, inline_evals=d_inl, defer_root=True
            )
            all_mods.extend(sub_mods)
            for m in b_imps + s_imps:
                if m not in ext_imps:
                    ext_imps.append(m)
            ext_extra_open = e_open
            ext_root_parts.extend(r_parts)
            ext_h.update(s_sha.encode("utf-8"))

        roots_body = (
            shard_header(ext_imps, extra_open=ext_extra_open, as_module=True, expose_section=True)
            + "".join(ext_root_parts)
            + "end Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
        )
        roots_path = args.out_dir / "W5b_ExtRoots.lean"
        sha = write_checked(roots_path, roots_body, ext_h.hexdigest(), max_lines=2000)
        print(f"  wrote {roots_path.name} (combined ext roots): {len(roots_path.read_text().splitlines())} lines (sha256={sha[:12]})")
        all_mods.append("W5b_ExtRoots")
        print(f"\nDone: emitted {len(all_mods)} zero-Mathlib W5b shard modules.")
        return 0

    targets = args.targets
    all_mods = []
    for name in targets:
        sp = args.seeds_dir / f"{name}.json"
        if not sp.is_file():
            raise FileNotFoundError(f"Missing seed file: {sp}")
        d_mse, d_mbe, d_inl = TARGET_SHARD_DEFAULTS.get(name, DEFAULT_SHARD_PARAMS)
        mse = args.max_shard_evals if args.max_shard_evals is not None else d_mse
        mbe = args.max_batch_evals if args.max_batch_evals is not None else d_mbe
        inl = args.inline_evals if args.inline_evals is not None else d_inl
        print(f"=== Emitting {name} ===")
        mods = emit_target(sp, args.out_dir, mse, mbe, inline_evals=inl)
        all_mods.extend(mods)
    print(f"\nDone: emitted {len(all_mods)} zero-Mathlib shard modules for {len(targets)} targets.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
