#!/usr/bin/env python3
"""ADR-10 Generator for `Kepler.Nli.T11Direct.MonoPolyCerts` (zero-Mathlib `BernBoxCore`).

Emits ALL 43 single-leaf polynomial positivity certificates needed by `T11MonoKit.lean`:
- 36 4D `num1 > 0` superbox corner certificates (S1..S6 at c1 in {1754, 1755} and (x5, x6) corners)
- 3 Box B `d126 > 20` hull certificates (y1 >= 2.29, y6 = L126_20, y6 = 3.05)
- 1 Box B `5429238960` linear lower bound (`mu^2 * d135 - A^2 > 0`)
- 1 `2314572187` upper bound (`80 - delta(u4_2314) > 0`)
- 2 `7796879304` lower/upper bounds (`delta(l4_7796) - 80 > 0`, `-delta(l4_7796 + 0.34) > 0`)
- 1 kernel-verified negative control (`nc_mono_bad_7796 : ... = false := by decide +kernel`)
"""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
from codegen.lib import emit

OUT_PATH = REPO / "lean" / "Kepler" / "Nli" / "Certs" / "T11Direct" / "MonoPolyCerts.lean"
GEN_REL = "codegen/nli_t11_direct/gen_mono_certs.py"
INPUT_SHA = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def _build_num1_poly4_closed_form() -> str:
    """Symbolically expand `num1Poly4 / 5324800` into a sparse closed-form `Poly 4` literal."""
    import math
    def m_add(a, b, s=1):
        r = dict(a)
        for k, v in b.items():
            nv = r.get(k, 0) + s * v
            if nv:
                r[k] = nv
            else:
                r.pop(k, None)
        return r
    def m_mul(a, b):
        r = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                k = tuple(x + y for x, y in zip(k1, k2))
                r[k] = r.get(k, 0) + v1 * v2
        return {k: v for k, v in r.items() if v}
    def p_add(a, b, s=1):
        r = dict(a)
        for k, v in b.items():
            nv = m_add(r.get(k, {}), v, s)
            if nv:
                r[k] = nv
            else:
                r.pop(k, None)
        return r
    def p_mul(a, b):
        r = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                k = tuple(x + y for x, y in zip(k1, k2))
                r[k] = m_add(r.get(k, {}), m_mul(v1, v2))
        return {k: v for k, v in r.items() if v}
    def p_cst(n): return {(0, 0, 0, 0): {(0, 0, 0, 0, 0): n}} if n else {}
    def p_par(idx):
        t = [0, 0, 0, 0, 0]; t[idx] = 1
        return {(0, 0, 0, 0): {tuple(t): 1}}
    def p_var(i):
        t = [0, 0, 0, 0]; t[i] = 1
        return {tuple(t): {(0, 0, 0, 0, 0): 1}}
    c1, a4, w4, X5, X6 = [p_par(i) for i in range(5)]
    t0, t1, t2, t3 = [p_var(i) for i in range(4)]
    Y1 = p_add(p_cst(200), p_mul(p_cst(52), t0))
    Y2 = p_add(p_cst(200), p_mul(p_cst(52), t1))
    Y3 = p_add(p_cst(200), p_mul(p_cst(52), t2))
    X4 = p_add(a4, p_mul(w4, t3))
    E1 = p_add(p_cst(520000), p_mul(c1, p_mul(p_cst(52), t0)))
    E2 = p_add(p_cst(520000), p_mul(c1, p_mul(p_cst(52), t1)))
    E3 = p_add(p_cst(520000), p_mul(c1, p_mul(p_cst(52), t2)))
    V = p_mul(p_cst(4), p_add(p_add(p_add(p_mul(p_cst(2), p_mul(Y2, Y3)), p_mul(Y2, Y2), -1), p_mul(Y3, Y3), -1), p_mul(p_cst(100), X4)))
    W = p_mul(p_cst(4), p_add(p_add(p_add(p_mul(p_cst(2), p_mul(Y1, Y3)), p_mul(Y1, Y1), -1), p_mul(Y3, Y3), -1), p_mul(p_cst(100), X5)))
    U = p_mul(p_cst(4), p_add(p_add(p_add(p_mul(p_cst(2), p_mul(Y1, Y2)), p_mul(Y1, Y1), -1), p_mul(Y2, Y2), -1), p_mul(p_cst(100), X6)))
    Y23 = p_mul(Y2, Y3); Y123 = p_mul(Y1, Y23)
    tA = p_mul(p_mul(Y1, p_mul(V, V)), E1)
    tB = p_mul(p_cst(8), p_mul(p_add(p_mul(p_mul(Y23, Y2), W), p_mul(p_mul(Y23, Y3), U), -1), p_add(E2, E3, -1)))
    tC1 = p_mul(p_mul(p_cst(16), p_mul(Y123, V)), E1)
    tC2 = p_mul(p_add(p_mul(p_mul(Y2, V), W), p_mul(p_cst(8), p_mul(Y123, V)), -1), E2)
    tC3 = p_mul(p_add(p_mul(p_mul(Y3, V), U), p_mul(p_cst(8), p_mul(Y123, V)), -1), E3)
    P = p_mul(p_cst(-4), p_add(p_add(tA, tB), p_add(tC1, p_add(tC2, tC3)), -1))
    G = 5324800
    assert all(mv % G == 0 for poly in P.values() for mv in poly.values())
    Q = {k: {mk: mv // G for mk, mv in poly.items()} for k, poly in P.items()}
    names = ["c1Num", "a4", "w4", "X5", "X6"]
    def fmt_poly0(poly):
        if not poly:
            return "(0 : Int)"
        parts = []
        for mk, mv in sorted(poly.items()):
            vs = [nm for nm, e in zip(names, mk) for _ in range(e)]
            if not vs:
                parts.append(f"({mv})")
            else:
                parts.append(f"({mv}) * " + " * ".join(vs) if mv != 1 else " * ".join(vs))
        return " + ".join(parts)
    def trim_list(lst):
        lst = list(lst)
        while lst and lst[-1] == "[]":
            lst.pop()
        return lst
    d0_blocks = []
    for d0 in range(3):
        d1_blocks = []
        for d1 in range(5):
            d2_blocks = []
            for d2 in range(5):
                # Trim trailing zeros in d3
                d3s = [Q.get((d0, d1, d2, d3)) for d3 in range(3)]
                while d3s and not d3s[-1]:
                    d3s.pop()
                if not d3s:
                    d2_blocks.append("[]")
                else:
                    d2_blocks.append("[" + ", ".join(fmt_poly0(x or {}) for x in d3s) + "]")
            d2_blocks = trim_list(d2_blocks)
            if not d2_blocks:
                d1_blocks.append("[]")
            else:
                d1_blocks.append("[" + ", ".join(d2_blocks) + "]")
        d1_blocks = trim_list(d1_blocks)
        d0_blocks.append("    [" + ",\n     ".join(d1_blocks) + "]")
    return "  [\n" + ",\n".join(d0_blocks) + "\n  ]"


def main():
    hdr = emit.make_header(GEN_REL, INPUT_SHA, note="Zero-Mathlib BernBoxCore polynomial helper certs for T11MonoKit")

    lines = [
        hdr,
        "module\n",
        "public import Kepler.Nli.Certs.T11Direct.BernBoxCore\n",
        "@[expose] public section\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000\n",
        "namespace Kepler.Nli.T11Direct.MonoPolyCerts",
        "open Kepler.Nli.T11Direct.BernBoxCore\n",
        "/-- Convenience 2D/3D tuple helpers (pure `Init`, zero Mathlib `Matrix`). -/",
        "def fin2 {α : Type} (a0 a1 : α) : Fin 2 → α",
        "  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1",
        "def fin3 {α : Type} (a0 a1 a2 : α) : Fin 3 → α",
        "  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2\n",
        "/-- Exact closed-form integer 4D polynomial on `[0,1]^4` (63 nonzero terms, divided by exact GCD `5324800`) equal to",
        "`(520000 / 5324800) * (100*y1) * (100*y2 * 100*y3)^2 * num1(rhoAt c1 y1, rhoAt c1 y2, rhoAt c1 y3, xrr y2 y3 √x4, xrr y1 y3 √x5, xrr y1 y2 √x6)`",
        "with `y_i = (200 + 52*t_i)/100`, `x4 = (a4 + w4*t_3)/100`, `x5 = X5/100`, `x6 = X6/100`, `c1 = c1Num/10000`. -/",
        "def num1Poly4 (c1Num a4 w4 X5 X6 : Int) : Poly 4 :=",
        _build_num1_poly4_closed_form(),
        "",
        "def degNum1 : Fin 4 → Nat := fin4 2 4 4 2\n",
        "theorem allDegsOK_num1Poly4 (c1Num a4 w4 X5 X6 : Int) :",
        "    allDegsOK [num1Poly4 c1Num a4 w4 X5 X6] [degNum1] = true := by rfl\n",
    ]

    superboxes = [
        ("S1", 400, 236, [400, 907], [635, 907]),
        ("S2", 635, 272, [635, 907], [635, 907]),
        ("S3", 635, 272, [799, 907], [400, 636]),
        ("S4", 906, 97,  [906, 907], [400]),
        ("S5", 635, 206, [635, 907], [400]),
        ("S6", 635, 272, [400],      [841, 907]),
        ("S7", 906, 142, [400],      [906, 1048]),
    ]

    for nm, a4, w4, x5s, x6s in superboxes:
        for c1 in (1754, 1755):
            for x5 in x5s:
                for x6 in x6s:
                    cname = f"cert_{nm}_{c1}_{x5}_{x6}"
                    lines.append(
                        f"theorem {cname} : allDegsOK [num1Poly4 {c1} {a4} {w4} {x5} {x6}] [degNum1] = true ∧\n"
                        f"    checkBoxTree [num1Poly4 {c1} {a4} {w4} {x5} {x6}] [degNum1] (unitBox 4) (.leaf [(0, 1)]) = true :=\n"
                        f"  ⟨allDegsOK_num1Poly4 _ _ _ _ _, by decide +kernel⟩"
                    )
        lines.append("")

    # 2D & 3D Box B + 5429 + 2314 + 7796 polynomials!
    lines.extend([
        "/-- Box B hull 1: `delta126(y1, y2, y6) - 20 > 0` on `y1 ∈ [2.29,2.52], y2 ∈ [2,2.52], y6 ∈ [3.01,3.237]` (scale 1000). -/",
        "def polyBoxBOut : Poly 3 :=",
        "  let Y1 : Poly 3 := pLin 2290 230 ⟨0, by decide⟩",
        "  let Y2 : Poly 3 := pLin 2000 520 ⟨1, by decide⟩",
        "  let Y6 : Poly 3 := pLin 3010 227 ⟨2, by decide⟩",
        "  pSub (pDeltaX (pSq Y1) (pSq Y2) (pConst (2520 * 2520)) (pConst 4000000) (pConst 4000000) (pSq Y6))",
        "    (pConst (20 * 1000000000000000000))",
        "def degBoxBOut : Fin 3 → Nat := fin3 4 4 4",
        "theorem cert_BoxBOut : allDegsOK [polyBoxBOut] [degBoxBOut] = true ∧",
        "    checkBoxTree [polyBoxBOut] [degBoxBOut] (unitBox 3) (.leaf [(0, 1)]) = true := by",
        "  constructor <;> decide +kernel\n",
        "/-- Box B hull 2: `delta126(y1, y2, L126_20(y1,y2)) - 20 > 0` on `y1, y2 ∈ [2, 2.29]` (scale 200). -/",
        "def polyBoxBL126 : Poly 2 :=",
        "  let Y1 : Poly 2 := pLin 400 58 ⟨0, by decide⟩",
        "  let Y2 : Poly 2 := pLin 400 58 ⟨1, by decide⟩",
        "  let Y6 : Poly 2 := pAdd (pConst 608) (pAdd (pLin 0 29 ⟨0, by decide⟩) (pLin 0 29 ⟨1, by decide⟩))",
        "  pSub (pDeltaX (pSq Y1) (pSq Y2) (pConst (504 * 504)) (pConst (400 * 400)) (pConst (400 * 400)) (pSq Y6))",
        "    (pConst (20 * 64000000000000))",
        "def degBoxB2 : Fin 2 → Nat := fin2 4 4",
        "theorem cert_BoxBL126 : allDegsOK [polyBoxBL126] [degBoxB2] = true ∧",
        "    checkBoxTree [polyBoxBL126] [degBoxB2] (unitBox 2) (.leaf [(0, 1)]) = true := by",
        "  constructor <;> decide +kernel\n",
        "/-- Box B hull 3: `delta126(y1, y2, 3.05) - 20 > 0` on `y1, y2 ∈ [2, 2.29]` (scale 100). -/",
        "def polyBoxB305 : Poly 2 :=",
        "  let Y1 : Poly 2 := pLin 200 29 ⟨0, by decide⟩",
        "  let Y2 : Poly 2 := pLin 200 29 ⟨1, by decide⟩",
        "  pSub (pDeltaX (pSq Y1) (pSq Y2) (pConst (252 * 252)) (pConst 40000) (pConst 40000) (pConst (305 * 305)))",
        "    (pConst (20 * 1000000000000))",
        "theorem cert_BoxB305 : allDegsOK [polyBoxB305] [degBoxB2] = true ∧",
        "    checkBoxTree [polyBoxB305] [degBoxB2] (unitBox 2) (.leaf [(0, 1)]) = true := by",
        "  constructor <;> decide +kernel\n",
        "/-- Box B `5429238960` LB: `muY(2,y1,y3)^2 * d135(y1,y3,y5) - A(y1,y3,y5)^2 > 0` (scale 1000). -/",
        "def poly5429LB : Poly 3 :=",
        "  let Y1 : Poly 3 := pLin 2000 290 ⟨0, by decide⟩",
        "  let Y3 : Poly 3 := pLin 2000 520 ⟨1, by decide⟩",
        "  let Y5 : Poly 3 := pLin 3010 227 ⟨2, by decide⟩",
        "  let MU := pSub (pSub (pConst 9880) Y1) Y3",
        "  let D135 := pDeltaX (pSq Y1) (pConst 4000000) (pSq Y3) (pConst 4000000) (pSq Y5) (pConst 4000000)",
        "  let AA := pSub (pAdd (pAdd (pConst 499286) (pMul (pConst 300) (pSub Y1 (pConst 2000))))",
        "                 (pMul (pConst 240) (pSub Y3 (pConst 2000))))",
        "                 (pMul (pConst 150) (pSub Y5 (pConst 3010)))",
        "  pSub (pMul (pSq MU) D135) (pMul (pConst 10000000000000000) (pSq AA))",
        "def deg5429LB : Fin 3 → Nat := fin3 6 6 4",
        "theorem cert_5429LB : allDegsOK [poly5429LB] [deg5429LB] = true ∧",
        "    checkBoxTree [poly5429LB] [deg5429LB] (unitBox 3) (.leaf [(0, 1)]) = true := by",
        "  constructor <;> decide +kernel\n",
        "/-- `2314572187` upper `y4` bound: `80 - delta(y1^2, y2^2, y3^2, u4_2314^2, 4, 4) > 0` (scale 2500). -/",
        "def poly2314U4 : Poly 3 :=",
        "  let Y1 : Poly 3 := pLin 5000 1300 ⟨0, by decide⟩",
        "  let Y2 : Poly 3 := pLin 5000 1300 ⟨1, by decide⟩",
        "  let Y3 : Poly 3 := pLin 5000 1300 ⟨2, by decide⟩",
        "  let U4 : Poly 3 := pAdd (pAdd (pAdd (pConst 8350) (pLin 0 (-806) ⟨0, by decide⟩))",
        "                     (pLin 0 702 ⟨1, by decide⟩)) (pLin 0 702 ⟨2, by decide⟩)",
        "  pSub (pConst (80 * 244140625000000000000))",
        "    (pDeltaX (pSq Y1) (pSq Y2) (pSq Y3) (pSq U4) (pConst 25000000) (pConst 25000000))",
        "def deg7796 : Fin 3 → Nat := fin3 6 4 4",
        "theorem cert_2314U4 : allDegsOK [poly2314U4] [deg7796] = true ∧",
        "    checkBoxTree [poly2314U4] [deg7796] (unitBox 3) (.leaf [(0, 1)]) = true := by",
        "  constructor <;> decide +kernel\n",
        "/-- `7796879304` lower `y4` bound: `delta(y1^2, y2^2, y3^2, l4_7796^2, 4, 4) - 80 > 0` (scale 2500). -/",
        "def poly7796L4 : Poly 3 :=",
        "  let Y1 : Poly 3 := pLin 5000 1300 ⟨0, by decide⟩",
        "  let Y2 : Poly 3 := pLin 5000 1300 ⟨1, by decide⟩",
        "  let Y3 : Poly 3 := pLin 5000 1300 ⟨2, by decide⟩",
        "  let L4 : Poly 3 := pAdd (pAdd (pAdd (pConst 7900) (pLin 0 (-806) ⟨0, by decide⟩))",
        "                     (pLin 0 702 ⟨1, by decide⟩)) (pLin 0 702 ⟨2, by decide⟩)",
        "  pSub (pDeltaX (pSq Y1) (pSq Y2) (pSq Y3) (pSq L4) (pConst 25000000) (pConst 25000000))",
        "    (pConst (80 * 244140625000000000000))",
        "theorem cert_7796L4 : allDegsOK [poly7796L4] [deg7796] = true ∧",
        "    checkBoxTree [poly7796L4] [deg7796] (unitBox 3) (.leaf [(0, 1)]) = true := by",
        "  constructor <;> decide +kernel\n",
        "/-- `7796879304` upper `y4` bound: `-delta(y1^2, y2^2, y3^2, (l4_7796 + 0.34)^2, 4, 4) > 0` (scale 2500). -/",
        "def poly7796H4 : Poly 3 :=",
        "  let Y1 : Poly 3 := pLin 5000 1300 ⟨0, by decide⟩",
        "  let Y2 : Poly 3 := pLin 5000 1300 ⟨1, by decide⟩",
        "  let Y3 : Poly 3 := pLin 5000 1300 ⟨2, by decide⟩",
        "  let H4 : Poly 3 := pAdd (pAdd (pAdd (pConst 8750) (pLin 0 (-806) ⟨0, by decide⟩))",
        "                     (pLin 0 702 ⟨1, by decide⟩)) (pLin 0 702 ⟨2, by decide⟩)",
        "  pNeg (pDeltaX (pSq Y1) (pSq Y2) (pSq Y3) (pSq H4) (pConst 25000000) (pConst 25000000))",
        "theorem cert_7796H4 : allDegsOK [poly7796H4] [deg7796] = true ∧",
        "    checkBoxTree [poly7796H4] [deg7796] (unitBox 3) (.leaf [(0, 1)]) = true := by",
        "  constructor <;> decide +kernel\n",
        "/-- `7796879304` `deltaX4` negativity at `y4 = l4_7796`: `-deltaX4(y1^2, y2^2, y3^2, l4_7796^2, 4, 4) > 0` (scale 2500). -/",
        "def poly7796D4Neg : Poly 3 :=",
        "  let Y1 : Poly 3 := pLin 5000 1300 ⟨0, by decide⟩",
        "  let Y2 : Poly 3 := pLin 5000 1300 ⟨1, by decide⟩",
        "  let Y3 : Poly 3 := pLin 5000 1300 ⟨2, by decide⟩",
        "  let L4 : Poly 3 := pAdd (pAdd (pAdd (pConst 7900) (pLin 0 (-806) ⟨0, by decide⟩))",
        "                     (pLin 0 702 ⟨1, by decide⟩)) (pLin 0 702 ⟨2, by decide⟩)",
        "  let X1 := pSq Y1; let X2 := pSq Y2; let X3 := pSq Y3; let X4 := pSq L4",
        "  pSub (pMul X1 (pSub (pAdd X1 (pMul (pConst 2) X4)) (pAdd (pAdd X2 X3) (pConst 50000000))))",
        "    (pMul (pSub X2 (pConst 25000000)) (pSub X3 (pConst 25000000)))",
        "def deg7796D4 : Fin 3 → Nat := fin3 4 2 2",
        "theorem cert_7796D4Neg : allDegsOK [poly7796D4Neg] [deg7796D4] = true ∧",
        "    checkBoxTree [poly7796D4Neg] [deg7796D4] (unitBox 3) (.leaf [(0, 1)]) = true := by",
        "  constructor <;> decide +kernel\n",
        "/-- `1586903463` edge2 linear LB: `deltaX(Le^2, y1^2, y3^2, y5^2, 4, 4) - 20 > 0` on `[2,2.29]^2 x [3.01,3.237]` (scale 5000). -/",
        "def poly1586Le : Poly 3 :=",
        "  let Z1 : Poly 3 := pLin 10000 1450 ⟨0, by decide⟩",
        "  let Z3 : Poly 3 := pLin 10000 1450 ⟨1, by decide⟩",
        "  let Z5 : Poly 3 := pLin 15050 1135 ⟨2, by decide⟩",
        "  -- 5000*Le = 12687 + 1160*t0 + 1160*t1 - 1362*t2",
        "  let LE : Poly 3 := pAdd (pAdd (pAdd (pConst 12687) (pLin 0 1160 ⟨0, by decide⟩))",
        "                     (pLin 0 1160 ⟨1, by decide⟩)) (pLin 0 (-1362) ⟨2, by decide⟩)",
        "  pSub (pDeltaX (pSq LE) (pSq Z1) (pSq Z3) (pSq Z5) (pConst 100000000) (pConst 100000000))",
        "    (pConst (20 * 15625000000000000000000))",
        "def deg1586Le : Fin 3 → Nat := fin3 4 4 6",
        "theorem cert_1586Le : allDegsOK [poly1586Le] [deg1586Le] = true ∧",
        "    checkBoxTree [poly1586Le] [deg1586Le] (unitBox 3) (.leaf [(0, 1)]) = true := by",
        "  constructor <;> decide +kernel\n",
        "/-- Kernel-verified negative control: negated `poly7796L4` must be rejected (`false`). -/",
        "theorem nc_mono_neg_7796L4 :",
        "    checkBoxTree [pNeg poly7796L4] [deg7796] (unitBox 3) (.leaf [(0, 1)]) = false := by",
        "  decide +kernel\n",
        "end Kepler.Nli.T11Direct.MonoPolyCerts\n",
    ])

    emit.write_lean_file(OUT_PATH, "\n".join(lines), max_lines=2000, forbid_heavy_imports=True)
    print(f"Wrote {OUT_PATH} ({len(lines)} lines).")


if __name__ == "__main__":
    main()
