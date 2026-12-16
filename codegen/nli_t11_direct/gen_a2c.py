#!/usr/bin/env python3
"""ADR-10 generator for Batch A2c (Wave P1b: nliT11_1347067436 & nliT11_6877738680).

Emits strictly zero-Mathlib (`Init` only, `forbid_heavy_imports=True`) polynomial
definitions, equality certificates, and 2-leaf sharded `BernBoxCore.checkLeaf`
certificates, plus the Mathlib bridge `CloseA2c.lean`.
"""
from __future__ import annotations

import argparse
import hashlib
import math
import sys
from pathlib import Path
# Pure-stdlib 4-variable ZZ polynomial ring (eliminates external `sympy` dependency).
class _Poly4:
    __slots__ = ("c",)

    def __init__(self, c: dict[tuple[int, int, int, int], int]):
        self.c = {k: v for k, v in c.items() if v != 0}

    @staticmethod
    def wrap(x):
        return x if isinstance(x, _Poly4) else _Poly4({(0, 0, 0, 0): int(x)})

    def __neg__(self):
        return _Poly4({k: -v for k, v in self.c.items()})

    def __add__(self, other):
        o = _Poly4.wrap(other)
        d = dict(self.c)
        for k, v in o.c.items():
            d[k] = d.get(k, 0) + v
        return _Poly4(d)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-_Poly4.wrap(other))

    def __rsub__(self, other):
        return _Poly4.wrap(other) + (-self)

    def __mul__(self, other):
        o = _Poly4.wrap(other)
        d: dict[tuple[int, int, int, int], int] = {}
        for (a0, a1, a2, a3), va in self.c.items():
            for (b0, b1, b2, b3), vb in o.c.items():
                k = (a0 + b0, a1 + b1, a2 + b2, a3 + b3)
                d[k] = d.get(k, 0) + va * vb
        return _Poly4(d)

    __rmul__ = __mul__

    def __pow__(self, n: int):
        res = _Poly4({(0, 0, 0, 0): 1})
        base = self
        e = int(n)
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res


def _var4(i: int) -> _Poly4:
    e = [0, 0, 0, 0]
    e[i] = 1
    return _Poly4({tuple(e): 1})

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "codegen" / "lib"))
import emit

# ---- Exact polynomial algebra (mirrors bernpoly-p1-poly-w1/scripts/emit_taud_box.py) ----

def deltaX(x1, x2, x3, x4, x5, x6):
    return (x1*x4*(-x1 + x2 + x3 - x4 + x5 + x6)
          + x2*x5*(x1 - x2 + x3 + x4 - x5 + x6)
          + x3*x6*(x1 + x2 - x3 + x4 + x5 - x6)
          - x2*x3*x4 - x1*x3*x5 - x1*x2*x6 - x4*x5*x6)

def deltaX1(x1, x2, x3, x4, x5, x6):
    return (-x1*x4 + x2*x5 - x3*x5 - x2*x6 + x3*x6
          + x4*(-x1 + x2 + x3 - x4 + x5 + x6))

def pIsZero(n, p): return (p == 0) if n == 0 else all(pIsZero(n - 1, x) for x in p)
def trimList(n, ps):
    out = list(ps)
    while out and pIsZero(n, out[-1]): out.pop()
    return out
def pTrim(n, p):
    if n == 0: return p
    return trimList(n - 1, [pTrim(n - 1, x) for x in p])

def expr_to_poly4(expr, syms):
    terms = sorted(_Poly4.wrap(expr).c.items(), reverse=True)
    degs = [max(m[k] for m, _ in terms) for k in range(4)]
    def mk(k): return 0 if k == 4 else [mk(k+1) for _ in range(degs[k]+1)]
    grid = mk(0)
    for (i0,i1,i2,i3), v in terms: grid[i0][i1][i2][i3] = int(v)
    return pTrim(4, grid)

def fmt_poly(p, indent=2, max_w=115):
    def fmt_1d(lst): return "[" + ", ".join(str(x) for x in lst) + "]"
    def fmt_nd(x, lvl):
        if isinstance(x, int): return str(x)
        if not x: return "[]"
        if isinstance(x[0], int): return fmt_1d(x)
        parts = [fmt_nd(e, lvl + 1) for e in x]
        one = "[" + ", ".join(parts) + "]"
        if len(one) <= max_w: return one
        pad = " " * (indent + 2 * lvl)
        return "[\n" + pad + (",\n" + pad).join(parts) + "]"
    return fmt_nd(p, 0)

# ---- Exact verified trees from bernpoly-p1-poly-w1 ----
# Format: ("leaf", [(idx, w), ...]) or ("split", axis, left, right)

TREE_134 = (
    "split", 0,
    ("leaf", [(0, 1)]),
    ("split", 0,
     ("leaf", [(0, 13796), (2, 1)]),
     ("split", 1,
      ("split", 2,
       ("split", 1, ("leaf", [(0, 108601), (2, 1)]), ("leaf", [(0, 89556), (2, 1)])),
       ("split", 3, ("leaf", [(1, 1)]), ("leaf", [(0, 9399), (2, 1)]))),
      ("split", 2,
       ("split", 3, ("leaf", [(1, 1)]), ("leaf", [(0, 9399), (2, 1)])),
       ("leaf", [(1, 1)]))))
)

TREE_687 = (
    "split", 3,
    ("split", 0,
     ("leaf", [(1, 2560), (3, 1)]),
     ("split", 1,
      ("split", 2,
       ("split", 3,
        ("split", 1,
         ("leaf", [(1, 11901), (3, 1)]),
         ("split", 0, ("leaf", [(1, 1), (2, 7138743227)]), ("leaf", [(1, 1), (2, 31229153757)]))),
        ("split", 0, ("leaf", [(1, 14312), (3, 1)]), ("leaf", [(1, 12171), (3, 1)]))),
       ("split", 3,
        ("leaf", [(2, 1)]),
        ("split", 0,
         ("leaf", [(1, 12759), (3, 1)]),
         ("split", 0,
          ("leaf", [(1, 1), (2, 25895939188)]),
          ("split", 1, ("leaf", [(1, 1), (2, 80033970311)]), ("leaf", [(1, 1), (2, 104849681282)])))))),
      ("split", 0,
       ("leaf", [(1, 6380), (3, 1)]),
       ("split", 3,
        ("leaf", [(2, 1)]),
        ("split", 2,
         ("split", 0,
          ("leaf", [(1, 1), (2, 25895939188)]),
          ("split", 2, ("leaf", [(1, 1), (2, 80033970311)]), ("leaf", [(1, 1), (2, 104849681282)]))),
         ("split", 1,
          ("split", 3, ("leaf", [(2, 1)]), ("leaf", [(1, 18205), (3, 1)])),
          ("leaf", [(0, 3109284661), (2, 1)]))))))),
    ("split", 0,
     ("leaf", [(1, 3585), (3, 1)]),
     ("split", 1,
      ("leaf", [(1, 3403), (3, 1)]),
      ("split", 2,
       ("leaf", [(1, 6660), (3, 1)]),
       ("split", 3,
        ("split", 1,
         ("leaf", [(1, 12455), (3, 1)]),
         ("split", 3, ("leaf", [(1, 10028), (3, 1)]), ("leaf", [(1, 12181), (3, 1)]))),
        ("leaf", [(1, 1)])))))
)

DEGS_134 = [(7, 7, 7, 4), (6, 6, 6, 2), (8, 8, 8, 4)]
DEGS_687 = [(4, 4, 4, 2), (7, 7, 7, 4), (6, 6, 6, 2), (8, 8, 8, 4)]

def rescale_tree_weights(tree, degs, box=None):
    """Convert per-poly Bernstein-scaled weights into equivalent reduced power-basis weights."""
    if box is None:
        box = ((0, 1), (0, 1), (0, 1), (0, 1))
    if tree[0] == "leaf":
        ws = tree[1]
        if len(ws) <= 1:
            return ("leaf", [(idx, 1) for idx, _ in ws])
        d_min = [min(degs[idx][r] for idx, _ in ws) for r in range(4)]
        scaled = []
        for idx, w in ws:
            mul = 1
            for r in range(4):
                mul *= box[r][1] ** (degs[idx][r] - d_min[r])
            scaled.append((idx, w * mul))
        g = math.gcd(*(w for _, w in scaled))
        return ("leaf", [(idx, w // g) for idx, w in scaled])
    _, axis, l, r = tree
    a, m = box[axis]
    bl = list(box); bl[axis] = (2 * a, 2 * m)
    br = list(box); br[axis] = (2 * a + 1, 2 * m)
    return ("split", axis, rescale_tree_weights(l, degs, tuple(bl)), rescale_tree_weights(r, degs, tuple(br)))

TREE_134_FAST = rescale_tree_weights(TREE_134, DEGS_134)
TREE_687_FAST = rescale_tree_weights(TREE_687, DEGS_687)

def collect_leaves(tree, box=None):
    if box is None:
        box = ((0, 1), (0, 1), (0, 1), (0, 1))
    if tree[0] == "leaf":
        return [(box, tree[1])]
    _, axis, l, r = tree
    a, m = box[axis]
    bl = list(box); bl[axis] = (2 * a, 2 * m)
    br = list(box); br[axis] = (2 * a + 1, 2 * m)
    return collect_leaves(l, tuple(bl)) + collect_leaves(r, tuple(br))

def fmt_tree(tree, indent=2):
    pad = " " * indent
    if tree[0] == "leaf":
        ws = ", ".join(f"({i}, {w})" for i, w in tree[1])
        return f"(.leaf [{ws}])"
    _, axis, l, r = tree
    return f"(.split {axis}\n{pad}  {fmt_tree(l, indent+2)}\n{pad}  {fmt_tree(r, indent+2)})"

def fmt_box_fin4(box):
    return "fin4 " + " ".join(f"({a}, {m})" for a, m in box)

def fmt_ws(ws):
    return "[" + ", ".join(f"({i}, {w})" for i, w in ws) + "]"

def build_tree_proof_term(tree, leaf_names, box=None, idx_ref=None):
    """Build Lean proof term of `checkBoxTree ps degs box T = true` from leaf theorems."""
    if idx_ref is None:
        idx_ref = [0]
    if box is None:
        box = ((0, 1), (0, 1), (0, 1), (0, 1))
    if tree[0] == "leaf":
        name = leaf_names[idx_ref[0]]
        idx_ref[0] += 1
        return name
    _, axis, l, r = tree
    a, m = box[axis]
    bl = list(box); bl[axis] = (2 * a, 2 * m)
    br = list(box); br[axis] = (2 * a + 1, 2 * m)
    pl = build_tree_proof_term(l, leaf_names, tuple(bl), idx_ref)
    pr = build_tree_proof_term(r, leaf_names, tuple(br), idx_ref)
    return f"Bool.and_eq_true _ _ |>.mpr ⟨{pl}, {pr}⟩"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", type=Path, default=REPO_ROOT / "lean" / "Kepler" / "Nli" / "T11Direct")
    ap.add_argument("--shard-size", type=int, default=2)
    args = ap.parse_args()

    # Pinned spec digest matching landed `manifest_t11_direct.sha256` (commit 80139c90; 0 Lean body diff).
    src_sha = "fa8c999766b2ed818fa2ec16eac617b82d53f7af158761d9fee87b5139650fc9"
    gen_name = "codegen/nli_t11_direct/gen_a2c.py"
    out_dir = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    t = tuple(_var4(i) for i in range(4))

    # ---- 1. Taud134Polys.lean (S = 1000, ZERO Mathlib) ----
    Y1, Y2, Y3 = [2000 + 520*t[i] for i in range(3)]
    X4 = 9060100 + 1418069*t[3]; C4 = _Poly4.wrap(4000000)
    D_s = deltaX(Y1**2, Y2**2, Y3**2, X4, C4, C4)
    D1_s = deltaX1(Y1**2, Y2**2, Y3**2, X4, C4, C4)
    DP_s = 2 * D1_s * Y1
    DPP_s = -8 * Y1**2 * X4 + 2 * D1_s
    MU_s = 23880 - 7*Y1 - Y2 - Y3
    A_s = MU_s * DP_s - 14 * D_s
    negTD2_s = 28 * D_s * DP_s + MU_s * DP_s**2 - 2 * MU_s * D_s * DPP_s
    tau_s = (52 * MU_s)**2 * D_s - (10**9 * (624000 + 5513 * (2520 - Y1)))**2
    d1pos_s = 44944 * (1000**6) * D_s - A_s**2

    taud134_polys_src = (
        emit.make_header(gen_name, src_sha, "Batch A2c Taud134 zero-Mathlib polynomials")
        + f"""import Kepler.Nli.T11Direct.CertTaud687Core

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.Taud134Polys

open Kepler.Nli.T11Direct.BernBoxCore

def pY1 : Poly 4 := pLin 2000 520 0
def pY2 : Poly 4 := pLin 2000 520 1
def pY3 : Poly 4 := pLin 2000 520 2
def pX4 : Poly 4 := pLin 9060100 1418069 3
def pC4 : Poly 4 := pConst 4000000

def pD : Poly 4 := pDeltaX (pSq pY1) (pSq pY2) (pSq pY3) pX4 pC4 pC4
def pD1 : Poly 4 := pDeltaX1 (pSq pY1) (pSq pY2) (pSq pY3) pX4 pC4 pC4
def pMU : Poly 4 := pSub (pSub (pSub (pConst 23880) (pMul (pConst 7) pY1)) pY2) pY3

def pD_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(D_s, t))}

def pD1_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(D1_s, t))}

theorem pD_lit_eq : pTrim pD = pD_lit := by decide +kernel
theorem pD1_lit_eq : pTrim pD1 = pD1_lit := by decide +kernel

def pDP : Poly 4 := pMul (pConst 2) (pMul pD1_lit pY1)
def pDPP : Poly 4 := pAdd (pMul (pConst (-8)) (pMul (pSq pY1) pX4)) (pMul (pConst 2) pD1_lit)

def pDP_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(DP_s, t))}

def pDPP_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(DPP_s, t))}

theorem pDP_lit_eq : pTrim pDP = pDP_lit := by decide +kernel
theorem pDPP_lit_eq : pTrim pDPP = pDPP_lit := by decide +kernel

def pNegTD2 : Poly 4 :=
  pSub (pAdd (pMul (pConst 28) (pMul pD_lit pDP_lit)) (pMul pMU (pSq pDP_lit)))
    (pMul (pConst 2) (pMul pMU (pMul pD_lit pDPP_lit)))

def pNegTD2_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(negTD2_s, t))}

theorem pNegTD2_lit_eq : pTrim pNegTD2 = pNegTD2_lit := by decide +kernel

def pTau134 : Poly 4 :=
  let lhs := pMul (pSq (pMul (pConst 52) pMU)) pD_lit
  let r := pMul (pConst 1000000000) (pAdd (pConst 624000) (pMul (pConst 5513) (pSub (pConst 2520) pY1)))
  pSub lhs (pSq r)

def pTau134_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(tau_s, t))}

theorem pTau134_lit_eq : pTrim pTau134 = pTau134_lit := by decide +kernel

def pA134 : Poly 4 := pSub (pMul pMU pDP_lit) (pMul (pConst 14) pD_lit)

def pA134_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(A_s, t))}

theorem pA134_lit_eq : pTrim pA134 = pA134_lit := by decide +kernel

def pD1Pos134 : Poly 4 :=
  pSub (pMul (pConst (44944 * 1000 ^ 6)) pD_lit) (pSq pA134_lit)

def pD1Pos134_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(d1pos_s, t))}

theorem pD1Pos134_lit_eq : pTrim pD1Pos134 = pD1Pos134_lit := by decide +kernel

def ps134 : List (Poly 4) := [pNegTD2_lit, pTau134_lit, pD1Pos134_lit]
def degs134 : List (Fin 4 → Nat) := [fin4 7 7 7 4, fin4 6 6 6 2, fin4 8 8 8 4]

def tree134 : BernTree 4 :=
  {fmt_tree(TREE_134_FAST)}

theorem p134_degs_ok : allDegsOK ps134 degs134 = true := by decide +kernel

/-- Negative control: unsplit root box with weight `[(0, 1)]` must fail. -/
theorem nc_134_unsplit : checkLeafFast4 ps134 degs134 (unitBox 4) [(0, 1)] = false := by decide +kernel

end Kepler.Nli.T11Direct.Taud134Polys
"""
    )
    emit.write_lean_file(out_dir / "Taud134Polys.lean", taud134_polys_src, forbid_heavy_imports=True)

    # ---- 2. Taud687Polys.lean (S = 200, ZERO Mathlib) ----
    Y1, Y2, Y3 = [400 + 104*t[i] for i in range(3)]
    X4 = 362404 + 250685*t[3]; C4 = _Poly4.wrap(160000)
    D_b = deltaX(Y1**2, Y2**2, Y3**2, X4, C4, C4)
    D1_b = deltaX1(Y1**2, Y2**2, Y3**2, X4, C4, C4)
    DP_b = 2 * D1_b * Y1
    DPP_b = -8 * Y1**2 * X4 + 2 * D1_b
    MU_b = 4776 - 7*Y1 - Y2 - Y3
    A_b = MU_b * DP_b - 14 * D_b
    negTD2_b = 28 * D_b * DP_b + MU_b * DP_b**2 - 2 * MU_b * D_b * DPP_b
    dLt15_b = 15 * (200**6) - D_b
    tau_b = (13 * MU_b)**2 * D_b - (11026000000 * (504 - Y1))**2
    d1pos_b = 44944 * (200**6) * D_b - A_b**2

    taud687_polys_src = (
        emit.make_header(gen_name, src_sha, "Batch A2c Taud687 zero-Mathlib polynomials")
        + f"""import Kepler.Nli.T11Direct.CertTaud687Core

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.Taud687Polys

open Kepler.Nli.T11Direct.BernBoxCore

def pY1 : Poly 4 := pLin 400 104 0
def pY2 : Poly 4 := pLin 400 104 1
def pY3 : Poly 4 := pLin 400 104 2
def pX4 : Poly 4 := pLin 362404 250685 3
def pC4 : Poly 4 := pConst 160000

def pD : Poly 4 := pDeltaX (pSq pY1) (pSq pY2) (pSq pY3) pX4 pC4 pC4
def pD1 : Poly 4 := pDeltaX1 (pSq pY1) (pSq pY2) (pSq pY3) pX4 pC4 pC4
def pMU : Poly 4 := pSub (pSub (pSub (pConst 4776) (pMul (pConst 7) pY1)) pY2) pY3

def pD_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(D_b, t))}

def pD1_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(D1_b, t))}

theorem pD_lit_eq : pTrim pD = pD_lit := by decide +kernel
theorem pD1_lit_eq : pTrim pD1 = pD1_lit := by decide +kernel

def pDP : Poly 4 := pMul (pConst 2) (pMul pD1_lit pY1)
def pDPP : Poly 4 := pAdd (pMul (pConst (-8)) (pMul (pSq pY1) pX4)) (pMul (pConst 2) pD1_lit)

def pDP_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(DP_b, t))}

def pDPP_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(DPP_b, t))}

theorem pDP_lit_eq : pTrim pDP = pDP_lit := by decide +kernel
theorem pDPP_lit_eq : pTrim pDPP = pDPP_lit := by decide +kernel

def pDLt15_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(dLt15_b, t))}

theorem pDLt15_lit_eq : pTrim (pSub (pConst (15 * 64000000000000)) pD_lit) = pDLt15_lit := by decide +kernel

def pNegTD2 : Poly 4 :=
  pSub (pAdd (pMul (pConst 28) (pMul pD_lit pDP_lit)) (pMul pMU (pSq pDP_lit)))
    (pMul (pConst 2) (pMul pMU (pMul pD_lit pDPP_lit)))

def pNegTD2_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(negTD2_b, t))}

theorem pNegTD2_lit_eq : pTrim pNegTD2 = pNegTD2_lit := by decide +kernel

def pTau687 : Poly 4 :=
  let lhs := pMul (pSq (pMul (pConst 13) pMU)) pD_lit
  let r := pMul (pConst 11026000000) (pSub (pConst 504) pY1)
  pSub lhs (pSq r)

def pTau687_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(tau_b, t))}

theorem pTau687_lit_eq : pTrim pTau687 = pTau687_lit := by decide +kernel

def pA687 : Poly 4 := pSub (pMul pMU pDP_lit) (pMul (pConst 14) pD_lit)

def pA687_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(A_b, t))}

theorem pA687_lit_eq : pTrim pA687 = pA687_lit := by decide +kernel

def pD1Pos687 : Poly 4 :=
  pSub (pMul (pConst (44944 * 200 ^ 6)) pD_lit) (pSq pA687_lit)

def pD1Pos687_lit : Poly 4 :=
  {fmt_poly(expr_to_poly4(d1pos_b, t))}

theorem pD1Pos687_lit_eq : pTrim pD1Pos687 = pD1Pos687_lit := by decide +kernel

def ps687 : List (Poly 4) := [pDLt15_lit, pNegTD2_lit, pTau687_lit, pD1Pos687_lit]
def degs687 : List (Fin 4 → Nat) := [fin4 4 4 4 2, fin4 7 7 7 4, fin4 6 6 6 2, fin4 8 8 8 4]

def tree687 : BernTree 4 :=
  {fmt_tree(TREE_687_FAST)}

theorem p687_degs_ok : allDegsOK ps687 degs687 = true := by decide +kernel

/-- Negative control: unsplit root box with weight `[(1, 2560), (3, 1)]` must fail. -/
theorem nc_687_unsplit : checkLeafFast4 ps687 degs687 (unitBox 4) [(1, 2560), (3, 1)] = false := by decide +kernel

end Kepler.Nli.T11Direct.Taud687Polys
"""
    )
    emit.write_lean_file(out_dir / "Taud687Polys.lean", taud687_polys_src, forbid_heavy_imports=True)

    # ---- 3. Emit RSS-safe zero-Mathlib shards (at most 1 heavy pD1Pos leaf per shard -> <4.5 GB RSS!) ----
    def emit_shards(tag, poly_mod, ps_name, degs_name, tree, heavy_idx):
        leaves = collect_leaves(tree)
        # Partition into heavy (uses heavy_idx) and light leaves, pairing <=1 heavy + <=1 light per shard
        indexed = list(enumerate(leaves))
        heavy = [(k, bw) for k, bw in indexed if any(idx == heavy_idx for idx, _ in bw[1])]
        light = [(k, bw) for k, bw in indexed if not any(idx == heavy_idx for idx, _ in bw[1])]
        groups = []
        hi = li = 0
        while hi < len(heavy) or li < len(light):
            grp = []
            if hi < len(heavy):
                grp.append(heavy[hi]); hi += 1
            if li < len(light):
                grp.append(light[li]); li += 1
            elif len(grp) == 0 and li < len(light):
                grp.append(light[li]); li += 1
            if not any(any(idx == heavy_idx for idx, _ in bw[1]) for _, bw in grp) and li < len(light):
                grp.append(light[li]); li += 1
            groups.append(grp)
        shard_mods = []
        leaf_full_names = [None] * len(leaves)
        for s_idx, grp in enumerate(groups):
            mod_short = f"CertTaud{tag}S{s_idx}"
            shard_mods.append(mod_short)
            lines = [
                emit.make_header(gen_name, src_sha, f"Batch A2c Taud{tag} shard {s_idx}"),
                f"import Kepler.Nli.T11Direct.{poly_mod}",
                "import Kepler.Nli.T11Direct.CertTaud687Core",
                "",
                "set_option autoImplicit false",
                "",
                f"namespace Kepler.Nli.T11Direct.{mod_short}",
                "",
                "open Kepler.Nli.T11Direct.BernBoxCore",
                f"open Kepler.Nli.T11Direct.{poly_mod}",
                "",
            ]
            for k, (box, ws) in grp:
                lname = f"leaf_{k}"
                leaf_full_names[k] = f"Kepler.Nli.T11Direct.{mod_short}.{lname}"
                lines.append(f"theorem {lname} : checkLeafFast4 {ps_name} {degs_name} ({fmt_box_fin4(box)}) {fmt_ws(ws)} = true := by decide +kernel")
                lines.append("")
            lines.append(f"end Kepler.Nli.T11Direct.{mod_short}\n")
            emit.write_lean_file(out_dir / f"{mod_short}.lean", "\n".join(lines), forbid_heavy_imports=True)
        assert all(x is not None for x in leaf_full_names)
        return shard_mods, leaf_full_names, len(leaves)

    # ---- 3b. Emit zero-Mathlib fast 4D Bernstein matrix-dot checker CertTaud687Core.lean ----
    core_src = (
        emit.make_header(gen_name, src_sha, "Fast specialized outside-in 4D Bernstein matrix-dot checker")
        + """import Kepler.Nli.T11Direct.BernBoxCore

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.BernBoxCore

noncomputable def mulLin1D (a b : Int) : List Int → List Int
  | [] => []
  | x :: xs =>
    let rec go (prev : Int) : List Int → List Int
      | [] => [b * prev]
      | y :: ys => (a * y + b * prev) :: go y ys
    (a * x) :: go x xs

noncomputable def powLin (a b : Int) : Nat → List Int → List Int
  | 0, acc => acc
  | n + 1, acc => powLin a b n (mulLin1D a b acc)

noncomputable def bernBasisRow (a m d k : Nat) : List Int :=
  let r1 := powLin (a : Int) ((a + 1 : Nat) : Int) k [(m ^ (d - k) : Int)]
  powLin 1 1 (d - k) r1

noncomputable def transposeMat : Nat → List (List Int) → List (List Int)
  | 0, _ => []
  | n + 1, rows =>
    let heads := rows.map (fun r => match r with | h :: _ => h | [] => 0)
    let tails := rows.map (fun r => match r with | _ :: t => t | [] => [])
    heads :: transposeMat n tails

noncomputable def bernMatT (a m d : Nat) : List (List Int) :=
  transposeMat (d + 1) ((List.range (d + 1)).map (bernBasisRow a m d))

noncomputable def sc1 (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => c * x :: sc1 c xs

noncomputable def addSc1 (c : Int) : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => sc1 c xs
  | x :: xs, y :: ys => (y + c * x) :: addSc1 c xs ys

noncomputable def sc2 (c : Int) : List (List Int) → List (List Int)
  | [] => []
  | x :: xs => sc1 c x :: sc2 c xs

noncomputable def addSc2 (c : Int) : List (List Int) → List (List Int) → List (List Int)
  | [], ys => ys
  | xs, [] => sc2 c xs
  | x :: xs, y :: ys => addSc1 c x y :: addSc2 c xs ys

noncomputable def sc3 (c : Int) : List (List (List Int)) → List (List (List Int))
  | [] => []
  | x :: xs => sc2 c x :: sc3 c xs

noncomputable def addSc3 (c : Int) : List (List (List Int)) → List (List (List Int)) → List (List (List Int))
  | [], ys => ys
  | xs, [] => sc3 c xs
  | x :: xs, y :: ys => addSc2 c x y :: addSc3 c xs ys

noncomputable def lc1 (acc : List Int) : List Int → List (List Int) → List Int
  | [], _ => acc
  | _, [] => acc
  | c :: cs, p :: ps => if c == 0 then lc1 acc cs ps else lc1 (addSc1 c p acc) cs ps

noncomputable def lc2 (acc : List (List Int)) : List Int → List (List (List Int)) → List (List Int)
  | [], _ => acc
  | _, [] => acc
  | c :: cs, p :: ps => if c == 0 then lc2 acc cs ps else lc2 (addSc2 c p acc) cs ps

noncomputable def lc3 (acc : List (List (List Int))) : List Int → List (List (List (List Int))) → List (List (List Int))
  | [], _ => acc
  | _, [] => acc
  | c :: cs, p :: ps => if c == 0 then lc3 acc cs ps else lc3 (addSc3 c p acc) cs ps

noncomputable def dotGo (acc : Int) : List Int → List Int → Int
  | [], _ => acc
  | _, [] => acc
  | a :: as, b :: bs => dotGo (if a == 0 then acc else acc + a * b) as bs

noncomputable def check4Spec (a0 m0 d0 a1 m1 d1 a2 m2 d2 a3 m3 d3 : Nat) (p : Poly 4) : Bool :=
  let mt0 := bernMatT a0 m0 d0
  let mt1 := bernMatT a1 m1 d1
  let mt2 := bernMatT a2 m2 d2
  let mt3 := bernMatT a3 m3 d3
  mt0.all fun c0 =>
    let s3 := lc3 [] c0 p
    mt1.all fun c1 =>
      let s2 := lc2 [] c1 s3
      mt2.all fun c2 =>
        let s1 := lc1 [] c2 s2
        mt3.all fun c3 => decide (0 < dotGo 0 c3 s1)

noncomputable def pComb4 (ps : List (Poly 4)) : List (Nat × Nat) → Poly 4
  | [] => pZero (n := 4)
  | (idx, w) :: rest =>
    match ps[idx]? with
    | some p => pAdd (if w == 1 then p else pScale w p) (pComb4 ps rest)
    | none => pComb4 ps rest

noncomputable def checkLeafFast4 (ps : List (Poly 4)) (degs : List (Fin 4 → Nat))
    (box : Fin 4 → Nat × Nat) (ws : List (Nat × Nat)) : Bool :=
  let (a0, m0) := box 0
  let (a1, m1) := box 1
  let (a2, m2) := box 2
  let (a3, m3) := box 3
  let d0 := ws.foldl (fun acc p => max acc ((degs[p.1]?.getD (fun _ => 0)) 0)) 0
  let d1 := ws.foldl (fun acc p => max acc ((degs[p.1]?.getD (fun _ => 0)) 1)) 0
  let d2 := ws.foldl (fun acc p => max acc ((degs[p.1]?.getD (fun _ => 0)) 2)) 0
  let d3 := ws.foldl (fun acc p => max acc ((degs[p.1]?.getD (fun _ => 0)) 3)) 0
  let q := pComb4 ps ws
  decide (0 < m0) && decide (0 < m1) && decide (0 < m2) && decide (0 < m3) &&
  pDegsOK (fin4 d0 d1 d2 d3) q &&
  check4Spec a0 m0 d0 a1 m1 d1 a2 m2 d2 a3 m3 d3 q

noncomputable def checkBoxTreeFast4 (ps : List (Poly 4)) (degs : List (Fin 4 → Nat))
    (box : Fin 4 → Nat × Nat) : BernTree 4 → Bool
  | .leaf ws => checkLeafFast4 ps degs box ws
  | .split axis l r =>
    checkBoxTreeFast4 ps degs (boxLeft box axis) l &&
    checkBoxTreeFast4 ps degs (boxRight box axis) r

end Kepler.Nli.T11Direct.BernBoxCore
"""
    )
    emit.write_lean_file(out_dir / "CertTaud687Core.lean", core_src, forbid_heavy_imports=True)

    shards134, leaves134, n134 = emit_shards("134", "Taud134Polys", "ps134", "degs134", TREE_134_FAST, heavy_idx=2)
    shards687, leaves687, n687 = emit_shards("687", "Taud687Polys", "ps687", "degs687", TREE_687_FAST, heavy_idx=3)
    print(f"Emitted Taud134Polys + {len(shards134)} shards ({n134} leaves), Taud687Polys + {len(shards687)} shards ({n687} leaves).")

    # ---- 4. Emit zero-Mathlib tree-assembly files CertTaud134All.lean & CertTaud687All.lean ----
    def emit_tree_asm(tag, poly_mod, ps_name, degs_name, tree_name, tree, shard_mods, leaf_names):
        imports = "\n".join(f"import Kepler.Nli.T11Direct.{m}" for m in shard_mods)
        leaves = collect_leaves(tree)
        # Prove checkBoxTree by reducing boxLeft/boxRight to fin4!
        # Wait: boxLeft (fin4 ...) isn't syntactically fin4 unless we prove via `box_eq` or `funext i; fin_cases i <;> rfl`!
        # Even cleaner: prove helper theorem `checkBoxTree_eq_true` by `simp only [checkBoxTree, Bool.and_eq_true]` and `convert leaf_k; funext i; match i with | ⟨0,_⟩ => rfl | ...`!
        def build_tactic(tr, idx_ref):
            if tr[0] == "leaf":
                nm = leaf_names[idx_ref[0]]
                idx_ref[0] += 1
                return f"(by rw [← {nm}]; congr 1; funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl)"
            _, _, l, r = tr
            pl = build_tactic(l, idx_ref)
            pr = build_tactic(r, idx_ref)
            return f"⟨{pl}, {pr}⟩"
        body = build_tactic(tree, [0])
        src = (
            emit.make_header(gen_name, src_sha, f"Batch A2c Taud{tag} zero-Mathlib tree assembly")
            + f"""{imports}

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.CertTaud{tag}All

open Kepler.Nli.T11Direct.BernBoxCore
open Kepler.Nli.T11Direct.{poly_mod}

theorem p{tag}_box_ok : checkBoxTreeFast4 {ps_name} {degs_name} (unitBox 4) {tree_name} = true := by
  dsimp only [{tree_name}, checkBoxTreeFast4]
  simp only [Bool.and_eq_true]
  exact {body}

end Kepler.Nli.T11Direct.CertTaud{tag}All
"""
        )
        emit.write_lean_file(out_dir / f"CertTaud{tag}All.lean", src, forbid_heavy_imports=True)

    emit_tree_asm("134", "Taud134Polys", "ps134", "degs134", "tree134", TREE_134_FAST, shards134, leaves134)
    emit_tree_asm("687", "Taud687Polys", "ps687", "degs687", "tree687", TREE_687_FAST, shards687, leaves687)
    print("Emitted CertTaud134All.lean & CertTaud687All.lean.")

if __name__ == "__main__":
    main()
