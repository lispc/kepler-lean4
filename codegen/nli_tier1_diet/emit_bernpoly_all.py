#!/usr/bin/env python3
"""Unified Zero-Mathlib BernPoly Emitter for Waves D2, D3, D4:
  - Wave D2 (`IntervalPolyCore` + `IntervalPolyClose`): ALL 25 polynomial Interval/Cases targets (26 leaves)
  - Wave D3 (`T11PolyCore` + `T11PolyClose`): ALL 7 poly/0-atan T11Pilot whales (12 certs / 17 leaves)
  - Wave D4 (`LpPolyCore` + `Lp989Shard00..03` + `LpPolyClose`): ALL 8 LP poly whales (45 leaves)

Uses landed zero-Mathlib `Kepler.Nli.T11Direct.BernBoxCore` + `BernBoxSound` +
`Kepler.Nli.Tier1Diet.BernPolyHelpers{Core,Sound}`.
All Core files pass `forbid_heavy_imports=True`, use `noncomputable def`, `by decide +kernel`,
and 3-line ADR-10 provenance headers.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import sys
from fractions import Fraction as F
from functools import reduce
from math import gcd
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
WORK_ROOT = Path(os.environ.get("TIER1_DIET_WORK_ROOT", str(REPO_ROOT)))
CERTS_ROOT = Path(os.environ.get("TIER1_DIET_CERTS_DIR", str(WORK_ROOT / "certs_json")))
CERTS_DIR = CERTS_ROOT / "bernpoly"
OUT_SRC = WORK_ROOT / "lean/Kepler/Nli/Certs/Tier1Diet"

sys.path.insert(0, str(REPO_ROOT))
from codegen.lib import emit  # noqa: E402

GENERATOR_ID = "codegen/nli_tier1_diet/emit_bernpoly_all.py"
PKG = "Kepler.Nli.Tier1Diet"


def lcm(a: int, b: int) -> int:
    return abs(a * b) // gcd(a, b) if a and b else max(abs(a), abs(b))


def lcm_list(xs: list[int]) -> int:
    return reduce(lcm, xs, 1)


def fin_ctor(n: int, vals: list[str]) -> str:
    assert len(vals) == n
    if n == 4:
        return "fin4 " + " ".join(vals)
    return f"fin{n} " + " ".join(vals)


def fmt_tree(node: dict, scales: list[int] | None = None) -> str:
    if node["kind"] == "leaf":
        raw_ws = node["weights"]
        if scales is not None and len(scales) == len(raw_ws) and len(scales) > 1:
            M = lcm_list(scales)
            adj = [w * (M // sc) for w, sc in zip(raw_ws, scales)]
            g = reduce(gcd, [x for x in adj if x > 0], 0)
            if g > 1:
                adj = [x // g for x in adj]
            raw_ws = adj
        ws = [(i, w) for i, w in enumerate(raw_ws) if w > 0]
        ws_s = ", ".join(f"({i}, {w})" for i, w in ws)
        return f".leaf [{ws_s}]"
    d = node["dim"]
    return f".split {d} ({fmt_tree(node['l'], scales)}) ({fmt_tree(node['r'], scales)})"


def count_leaves(node: dict) -> int:
    if node["kind"] == "leaf":
        return 1
    return count_leaves(node["l"]) + count_leaves(node["r"])


def common_scale(lo: list[F], hi: list[F]) -> tuple[int, list[int], list[int]]:
    """Find common denominator D such that D*lo[i] and D*(hi[i]-lo[i]) are exact ints."""
    dens = [x.denominator for x in lo] + [(b - a).denominator for a, b in zip(lo, hi)]
    D = lcm_list(dens)
    A = [int(x * D) for x in lo]
    W = [int((b - a) * D) for a, b in zip(lo, hi)]
    return D, A, W


def x_var_bindings(lo: list[F], hi: list[F], prefix: str = "x") -> tuple[int, list[int], list[str]]:
    """Return (D, active_indices, let_lines) for variables in [lo, hi] scaled by common D."""
    D, A, W = common_scale(lo, hi)
    active = [i for i in range(len(lo)) if W[i] > 0]
    n = len(active)
    lines = []
    act_pos = 0
    for i in range(len(lo)):
        nm = f"{prefix}{i+1}"
        if W[i] == 0:
            lines.append(f"  let {nm} : Poly {n} := pConst {A[i]}")
        else:
            lines.append(f"  let {nm} : Poly {n} := pLin {A[i]} {W[i]} {act_pos}")
            act_pos += 1
    return D, active, lines


def deg_of_expr(expr_kind: str, n_vars: int, active: list[int]) -> list[int]:
    """Compute safe tight per-active-variable degree bound for BernBoxCore."""
    # Exact max degrees in x1..x6 (or x1..x9 or y1..y6):
    # - DX: deg 2 in each x_i (since x_i^2 appears)
    # - DX4: deg 2 in x1, deg 1 in x2..x6
    # - DX1: deg 2 in x4, deg 1 in x1,x2,x3,x5,x6
    # - DX4S - c*4*X1DX: deg 4 in x1 (x1^2*x1^2 and x1*x1^2), deg 2 in x2..x6
    # - D234: deg 0 in x1,x5,x6, deg 2 in x2,x3,x4
    # - CAY0 / CAY_TR: deg 2 in x1..x9
    # - EULER_Y: deg 2 in y1..y6
    if expr_kind in ("DX", "NEG_DX", "DX_SUB_K"):
        base = [2] * 6
    elif expr_kind in ("DX4", "NEG_DX4"):
        base = [2, 1, 1, 1, 1, 1]
    elif expr_kind == "NEG_DX1":
        base = [1, 1, 1, 2, 1, 1]
    elif expr_kind in ("TAN_GT", "TAN_LT"):
        base = [4, 2, 2, 2, 2, 2]
    elif expr_kind in ("D234_SUB_K", "K_SUB_D234"):
        base = [0, 2, 2, 2, 0, 0]
    elif expr_kind in ("NEG_CAY0", "CAY_TR"):
        base = [2] * 9
    elif expr_kind == "DX_9_SUB_K":
        base = [2, 2, 2, 2, 2, 2, 0, 0, 0]
    elif expr_kind == "DX4_9":
        base = [2, 1, 1, 1, 1, 1, 0, 0, 0]
    elif expr_kind == "EULER_Y":
        base = [2, 2, 2, 2, 2, 2]
    else:
        raise ValueError(expr_kind)
    return [base[i] for i in active]


def poly_body(expr_kind: str, D: int, param: F | None = None) -> tuple[str, int]:
    """Return (Lean Poly expression using x1..xN, scale_exponent_of_D_and_extra_const)."""
    if expr_kind == "DX":
        return "pDeltaX x1 x2 x3 x4 x5 x6", D**3
    if expr_kind == "NEG_DX":
        return "pNeg (pDeltaX x1 x2 x3 x4 x5 x6)", D**3
    if expr_kind == "DX_SUB_K":
        k = int(param)
        return f"pSub (pDeltaX x1 x2 x3 x4 x5 x6) (pConst ({k} * {D}^3))", D**3
    if expr_kind == "DX4":
        return "pDeltaX4 x1 x2 x3 x4 x5 x6", D**2
    if expr_kind == "NEG_DX4":
        return "pNeg (pDeltaX4 x1 x2 x3 x4 x5 x6)", D**2
    if expr_kind == "NEG_DX1":
        return "pNeg (pDeltaX1 x1 x2 x3 x4 x5 x6)", D**2
    if expr_kind == "TAN_GT":
        # c * d4^2 - 4 * x1 * d  (param = c = num/den -> num * d4^2 - 4*den * x1 * d)
        c = F(param)
        return (
            f"pSub (pMul (pConst {c.numerator}) (pSq (pDeltaX4 x1 x2 x3 x4 x5 x6))) "
            f"(pMul (pConst {4 * c.denominator}) (pMul x1 (pDeltaX x1 x2 x3 x4 x5 x6)))"
        ), c.denominator * (D**4)
    if expr_kind == "TAN_LT":
        # c * 4 * x1 * d - d4^2  (param = c = num/den -> 4*num * x1 * d - den * d4^2)
        c = F(param)
        return (
            f"pSub (pMul (pConst {4 * c.numerator}) (pMul x1 (pDeltaX x1 x2 x3 x4 x5 x6))) "
            f"(pMul (pConst {c.denominator}) (pSq (pDeltaX4 x1 x2 x3 x4 x5 x6)))"
        ), c.denominator * (D**4)
    if expr_kind == "D234_SUB_K":
        k = int(param)
        # x1s = 2.52^2 = 3969/625 -> exact integer when D is multiple of 625 (guaranteed since 2.52^2 in box!)
        x1s = int(F(3969, 625) * D)
        x5s = 4 * D
        return (
            f"pSub (pDeltaX (pConst {x1s}) x2 x3 x4 (pConst {x5s}) (pConst {x5s})) "
            f"(pConst ({k} * {D}^3))"
        ), D**3
    if expr_kind == "K_SUB_D234":
        k = int(param)
        x1s = int(F(3969, 625) * D)
        x5s = 4 * D
        return (
            f"pSub (pConst ({k} * {D}^3)) "
            f"(pDeltaX (pConst {x1s}) x2 x3 x4 (pConst {x5s}) (pConst {x5s}))"
        ), D**3
    if expr_kind == "NEG_CAY0":
        return "pNeg (pCayleytr0 x3 x2 x1 x7 x4 x5 x8 x6 x9)", D**3
    if expr_kind == "CAY_TR":
        # 2 * upsX x2 x3 x4 * x10 + cayleytr0, with x10 = 3.01^2 = 90601/10000
        x10 = int(F(90601, 10000) * D)
        return (
            f"pAdd (pMul (pConst {2 * x10}) (pUpsX x2 x3 x4)) "
            f"(pCayleytr0 x3 x2 x1 x7 x4 x5 x8 x6 x9)"
        ), D**3
    if expr_kind == "DX_9_SUB_K":
        k = int(param)
        return f"pSub (pDeltaX x1 x2 x3 x4 x5 x6) (pConst ({k} * {D}^3))", D**3
    if expr_kind == "DX4_9":
        return "pDeltaX4 x1 x2 x3 x4 x5 x6", D**2
    if expr_kind == "EULER_Y":
        return "pEuler2Y y1 y2 y3 y4 y5 y6", D**3
    raise ValueError(expr_kind)


def sq_box(ylo, yhi):
    return [F(v)**2 for v in ylo], [F(v)**2 for v in yhi]


def load_tree_from_json(json_name: str) -> dict:
    d = json.loads((CERTS_DIR / json_name).read_text())
    return d["tree"]


def emit_core_entry(
    lines: list[str],
    cid: str,
    lo: list[F],
    hi: list[F],
    poly_specs: list[tuple[str, F | None]],
    tree: dict,
    prefix: str = "x",
    emit_check: bool = True,
) -> dict:
    D, active, var_lines = x_var_bindings(lo, hi, prefix=prefix)
    n = len(active)
    pnames = []
    dnames = []
    scales = []
    degs_list = []
    for idx, (ek, param) in enumerate(poly_specs):
        pn = f"p_{cid}_{idx}"
        pnames.append(pn)
        body, sc = poly_body(ek, D, param)
        scales.append(sc)
        lines.append(f"noncomputable def {pn} : Poly {n} :=")
        lines.extend(var_lines)
        lines.append(f"  {body}")
        degs_list.append(deg_of_expr(ek, len(lo), active))
    if len(degs_list) > 1:
        joint = [max(d[i] for d in degs_list) for i in range(n)]
        dnames = [f"({fin_ctor(n, [str(d) for d in joint])})" for _ in degs_list]
    else:
        dnames = [f"({fin_ctor(n, [str(d) for d in degs])})" for degs in degs_list]
    lines.append(f"noncomputable def ps_{cid} : List (Poly {n}) := [" + ", ".join(pnames) + "]")
    lines.append(f"noncomputable def degs_{cid} : List (Fin {n} → Nat) := [" + ", ".join(dnames) + "]")
    lines.append(f"noncomputable def tree_{cid} : BernTree {n} := {fmt_tree(tree, scales)}")
    lines.append(f"theorem hdegs_{cid} : allDegsOK ps_{cid} degs_{cid} = true := by decide +kernel")
    if emit_check:
        lines.append(f"theorem hcert_{cid} : checkBoxTree ps_{cid} degs_{cid} (unitBox {n}) tree_{cid} = true := by decide +kernel")
    lines.append("")
    return {"D": D, "active": active, "n": n, "lo": lo, "hi": hi, "scales": scales, "var_lines": var_lines}


def emit_t_setup(lo: list[F], hi: list[F], active: list[int], is_x_input: bool = False, is_y_poly: bool = False) -> list[str]:
    """Emit Lean lines constructing `t : Fin n → ℝ` and `ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1`."""
    D, A, W = common_scale(lo, hi)
    n = len(active)
    lines = []
    if is_x_input:
        # inputs are x1..xN directly
        vnames = [f"x{i+1}" for i in range(len(lo))]
        eq_hyps = []
        for i in range(len(lo)):
            if W[i] == 0:
                lines.append(f"  have heq{i+1} : {vnames[i]} = ({A[i]} : ℝ) / {D} := by norm_num [h0] at *; linarith")
                eq_hyps.append(f"heq{i+1}")
        t_entries = [f"(({D} : ℝ) * {vnames[i]} - {A[i]}) / {W[i]}" for i in active]
        lines.append(f"  let t : Fin {n} → ℝ := ![" + ", ".join(t_entries) + "]")
        lines.append(f"  have ht : ∀ i : Fin {n}, 0 ≤ t i ∧ t i ≤ 1 := by")
        lines.append("    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> norm_num [h0] at * <;> linarith")
        return lines
    if is_y_poly:
        # y-space poly (e.g. T11_4821120729)
        vnames = [f"y{i+1}" for i in range(len(lo))]
        for i in range(len(lo)):
            if W[i] == 0:
                lines.append(f"  have heq{i+1} : {vnames[i]} = ({A[i]} : ℝ) / {D} := by norm_num [h0] at *; linarith")
        t_entries = [f"(({D} : ℝ) * {vnames[i]} - {A[i]}) / {W[i]}" for i in active]
        lines.append(f"  let t : Fin {n} → ℝ := ![" + ", ".join(t_entries) + "]")
        lines.append(f"  have ht : ∀ i : Fin {n}, 0 ≤ t i ∧ t i ≤ 1 := by")
        lines.append("    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> norm_num [h0] at * <;> linarith")
        return lines

    # y1..y6 inputs, x-space polynomial (x_i = y_i * y_i)
    for i in range(len(lo)):
        if W[i] == 0:
            lines.append(f"  have hx{i+1} : y{i+1} * y{i+1} = ({A[i]} : ℝ) / {D} := by")
            lines.append(f"    have hy : y{i+1} = ({int(F(math.isqrt(lo[i].numerator), math.isqrt(lo[i].denominator)).numerator)} : ℝ) / {F(math.isqrt(lo[i].numerator), math.isqrt(lo[i].denominator)).denominator} := by norm_num [h0] at *; linarith")
            lines.append("    rw [hy]; norm_num")
        else:
            lines.append(f"  have hx{i+1} : ({A[i]} : ℝ) / {D} ≤ y{i+1} * y{i+1} ∧ y{i+1} * y{i+1} ≤ ({A[i] + W[i]} : ℝ) / {D} := by")
            lines.append("    have hc0 : h0 = (1.26 : ℝ) := rfl")
            lines.append("    have hcp : hplus = (1.3254 : ℝ) := rfl")
            lines.append("    constructor <;> nlinarith [hc0, hcp]")
    t_entries = [f"(({D} : ℝ) * (y{i+1} * y{i+1}) - {A[i]}) / {W[i]}" for i in active]
    lines.append(f"  let t : Fin {n} → ℝ := ![" + ", ".join(t_entries) + "]")
    lines.append(f"  have ht : ∀ i : Fin {n}, 0 ≤ t i ∧ t i ≤ 1 := by")
    lines.append("    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith")
    return lines


def build_wave_d2_poly():
    """Emit IntervalPolyCore.lean + IntervalPolyClose.lean for ALL 25 poly Interval/Cases targets."""
    # Exact specs matching solve_bernpoly_all.py + verified JSONs
    c9_lo = [F(4), F(4), F(4), F(301,100)**2, F(4), F(4), F(4), F(4), F(301,100)**2]
    c9_hi = [F(252,100)**2, F(252,100)**2, F(252,100)**2, F(3166,1000)**2, F(4), F(4), F(252,100)**2, F(4), F(301,100)**2]

    specs = [
        # (cid, json, lo, hi, poly_specs, is_x, thm_name, thm_type, post_kind)
        ("C2485876245b", "IV_C2485876245b.json", *sq_box([2,2,2,2,"3.01",2], ["2.52","2.52","2.52","2.52","5.04","3.01"]), [("DX4", None), ("NEG_DX", None)], False, "mainEstimate_2485876245b_proved", "mainEstimate_2485876245b", "disj2_d4gt_dlt"),
        ("C6184614449",  "IV_C6184614449.json",  *sq_box([2,2,2,"3.3",2,2], ["2.52","2.52","2.52","5.04","2.52","2.52"]), [("NEG_DX4", None)], False, "mainEstimate_6184614449_proved", "mainEstimate_6184614449", "d4lt"),
        ("C2073661826",  "IV_C2073661826.json",  *sq_box([2,2,2,"3.55",2,"2.52"], ["2.52","2.52","2.52","5.04","2.52","3.01"]), [("NEG_DX4", None)], False, "mainEstimate_2073661826_proved", "mainEstimate_2073661826", "d4lt"),
        ("CJNTEFVP_1",   "IV_CJNTEFVP_1.json",   [F(4),F(4),F(4),F(4),F(4),F(8)], [F(3969,625),F(3969,625),F(3969,625),F(3969,625),F(3969,625),F(15876,625)], [("DX4", None)], True, "nliLp_JNTEFVP_1_proved", None, "jntefvp1"),
        ("C5550839403delta", "IV_C5550839403delta.json", *sq_box([2,2,2,"3.01","3.01",2], [2,"2.52","2.52","3.01","3.55","2.52"]), [("DX", None)], False, "mainEstimate_5550839403_delta_proved", "mainEstimate_5550839403_delta", "dgt"),
        ("C2485876245a", "IV_C2485876245a.json", *sq_box([2,2,2,2,"3.0",2], ["2.52","2.52","2.52","2.52","5.04","2.52"]), [("DX4", None)], False, "mainEstimate_2485876245a_proved", "mainEstimate_2485876245a", "d4gt"),
        ("C3397113841",  "IV_C3397113841.json",  *sq_box([2,2,2,"3.36",2,2], ["2.52","2.52","2.52","3.36","2.52","2.52"]), [("NEG_DX4", None)], False, "ineq_3397113841_proved", None, "ineq3397"),
        ("C3078028960",  "IV_C3078028960.json",  *sq_box([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.915",2,2]), [("NEG_DX1", None), ("DX_SUB_K", F(20))], False, "mainEstimate_3078028960_proved", "mainEstimate_3078028960", "disj2_d1lt_dgt20"),
        ("C8405387449",  "IV_C8405387449.json",  *sq_box([2,2,2,2,"3.01","2.52"], [2,"2.52","2.52",2,"3.55","3.01"]), [("TAN_GT", F(386,100)), ("NEG_DX", None)], False, "mainEstimate_8405387449_proved", "mainEstimate_8405387449", "disj2_tan386_dlt"),
        ("C1348932091delta", "IV_C1348932091delta.json", *sq_box([2,2,2,"2.52","3.01",2], [2,"2.52","2.52","2.52","3.3","2.52"]), [("DX", None)], False, "mainEstimate_1348932091_delta_proved", "mainEstimate_1348932091_delta", "dgt"),
        ("C5557288534delta", "IV_C5557288534delta.json", *sq_box([2,2,2,"3.01","3.01",2], [2,"2.52","2.52","3.01","3.3","2.52"]), [("DX", None)], False, "mainEstimate_5557288534_delta_proved", "mainEstimate_5557288534_delta", "dgt"),
        ("C1117202051",  "IV_C1117202051.json",  *sq_box([2,2,2,"3.01",2,2], ["2.52","2.52",2,"3.01","2.52",2]), [("NEG_DX4", None)], False, "mainEstimate_1117202051_proved", "mainEstimate_1117202051", "d4lt"),
        ("C4680581274top", "IV_C4680581274top.json", *sq_box(["3.166","3.01",2,"3.166",2,2], [4,"3.01",2,4,2,2]), [("NEG_DX", None)], False, "mainEstimate_4680581274_delta_top_issue_proved", "mainEstimate_4680581274_delta_top_issue", "dlt"),
        ("C4559601669",  "IV_C4559601669.json",  *sq_box([2,2,2,"3.01",2,2], ["2.52",2,2,"3.915","2.52","2.52"]), [("NEG_DX4", None)], False, "mainEstimate_4559601669_proved", "mainEstimate_4559601669", "d4lt"),
        ("C4559601669b", "IV_C4559601669b.json", *sq_box([2,2,2,"3.01",2,2], ["2.52",2,"2.52","3.01","2.52",2]), [("NEG_DX4", None)], False, "mainEstimate_4559601669b_proved", "mainEstimate_4559601669b", "d4lt"),
        ("C8495326405",  "IV_C8495326405.json",  *sq_box([2,2,"3.01",2,"2.52","3.01"], [2,2,6,2,"2.52",6]), [("NEG_DX", None)], False, "mainEstimate_8495326405_proved", "mainEstimate_8495326405", "dlt"),
        ("C2171548893",  "IV_C2171548893.json",  *sq_box([2,"3.01","3.62",2,"3.01","3.62"], [2,"3.01",6,2,"3.01",6]), [("NEG_DX", None)], False, "mainEstimate_2171548893_proved", "mainEstimate_2171548893", "dlt"),
        ("C8346775862",  "IV_C8346775862.json",  *sq_box([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.915",2,2]), [("DX_SUB_K", F(200)), ("NEG_DX4", None)], False, "mainEstimate_8346775862_proved", "mainEstimate_8346775862", "disj2_dgt200_d4lt"),
        ("C9368433105",  "IV_C9368433105.json",  *sq_box([2,2,2,2,"3.01","2.52"], [2,"2.52","2.52",2,"3.55","3.01"]), [("DX4", None)], False, "mainEstimate_9368433105_proved", "mainEstimate_9368433105", "d4gt"),
        ("C8631418063",  "IV_C8631418063.json",  *sq_box([2,2,2,2,"3.01",2], ["2.52","2.52","2.52",2,"3.915",2]), [("DX4", None)], False, "mainEstimate_8631418063_proved", "mainEstimate_8631418063", "d4gt"),
        ("C4717061266",  "IV_C4717061266.json",  *sq_box([2,2,2,2,2,2], ["2.52","2.52","2.52","2.52","2.52","2.52"]), [("DX", None)], False, "mainEstimate_4717061266_proved", "mainEstimate_4717061266", "dgt"),
        ("C2125338128M", "IV_C2125338128M.json", *sq_box([2,2,2,2,2,2], ["2.52","2.52","2.52","2.52","2.52","3.01"]), [("DX", None)], False, "mainEstimate_2125338128_proved", "mainEstimate_2125338128", "dgt"),
        ("C4680581274cayleytr0", "IV_C4680581274cayleytr0.json", c9_lo, c9_hi, [("NEG_CAY0", None), ("DX_9_SUB_K", F(10)), ("DX4_9", None)], True, "mainEstimate_4680581274_delta_issue_cayleytr0_proved", "mainEstimate_4680581274_delta_issue_cayleytr0", "cayleytr0"),
        ("CFWGKMBZ", "IV_CFWGKMBZ.json", [F(24635,10000)**2, F(4), F(4), F(4), F(4), F(4)], [F(26508,10000)**2, F(8), F(8), F(8), F(8), F(8)], [("DX", None)], False, "bank_FWGKMBZ_proved", "bank_FWGKMBZ", "fwgkmbz"),
        ("CQITNPEA3725_d4", "IV_CQITNPEA3725_d4.json", *sq_box(["2.4635",2,2,2,2,2], ["2.6508","2.46352","2.46352","2.1","2.46352","2.46352"]), [("DX4", None)], False, None, None, "qit_part"),
        ("CQITNPEA3725_tan", "IV_CQITNPEA3725_tan.json", *sq_box(["2.4635",2,2,2,2,2], ["2.6508","2.46352","2.46352","2.1","2.46352","2.46352"]), [("TAN_GT", F(59, 500000))], False, "bank_QITNPEA3725403817_proved", "bank_QITNPEA3725403817", "qitnpea3725"),
    ]

    in_sha = hashlib.sha256("".join(emit.sha256_file(CERTS_DIR / s[1]) for s in specs).encode()).hexdigest()
    hdr = emit.make_header(GENERATOR_ID, in_sha, note="Wave D2: ALL 25 polynomial Interval/Cases replacements (26 single-leaf BernPoly certs)")

    # 1. IntervalPolyCore.lean (ZERO Mathlib!)
    core_lines = [
        hdr.rstrip("\n"),
        f"/- {PKG}.IntervalPolyCore — Zero-Mathlib single-leaf BernPoly certs for ALL 25 polynomial Interval/Cases targets. -/",
        "import Kepler.Nli.Tier1Diet.BernPolyHelpersCore",
        "",
        f"namespace {PKG}.IntervalPolyCore",
        "",
        "open Kepler.Nli.T11Direct.BernBoxCore",
        "open Kepler.Nli.Tier1Diet.BernPolyHelpersCore",
        "",
        "set_option autoImplicit false",
        "set_option linter.unusedVariables false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "",
    ]
    meta = {}
    for cid, jf, lo, hi, pspecs, is_x, thm_name, thm_type, post in specs:
        tree = load_tree_from_json(jf)
        # Note: in TAN_GT, solve_bernpoly_all used DX4S - c*4*X1DX, whereas TAN_GT uses c*DX4S - 4*X1DX!
        # Wait: check CQITNPEA3725_tan: c = 59/500000, DX4S - c*4*X1DX = (1/c)*(c*DX4S...) -> NO!
        # TAN_GT is c*d4^2 - 4*x1*d, whereas CQITNPEA3725_tan is d4^2 - c*4*x1*d = (1/c)*d4^2 - 4*x1*d!
        if cid == "CQITNPEA3725_tan":
            pspecs = [("TAN_GT", F(500000, 59))]
        meta[cid] = emit_core_entry(core_lines, cid, lo, hi, pspecs, tree)
    core_lines.append(f"end {PKG}.IntervalPolyCore\n")
    emit.write_lean_file(OUT_SRC / "IntervalPolyCore.lean", "\n".join(core_lines), forbid_heavy_imports=True)

    # 2. IntervalPolyClose.lean
    close_lines = [
        hdr.rstrip("\n"),
        f"/- {PKG}.IntervalPolyClose — Exact-type drop-in replacements for ALL 25 polynomial Interval/Cases targets. -/",
        f"import {PKG}.IntervalPolyCore",
        f"import {PKG}.BernPolyHelpersSound",
        "import Kepler.Text.Packing.PA21.Tsk034Capstone",
        "import Kepler.Nli.Banks.Rest.NliBanks17",
        "",
        f"namespace {PKG}.IntervalPolyClose",
        "",
        "open Kepler.Text",
        "open Kepler.Nli.T11Direct.BernBoxCore",
        "open Kepler.Nli.T11Direct.BernBoxSound",
        f"open {PKG}.BernPolyHelpersCore",
        f"open {PKG}.BernPolyHelpersSound",
        f"open {PKG}.IntervalPolyCore",
        "",
        "set_option autoImplicit false",
        "set_option linter.unusedSimpArgs false",
        "set_option linter.unusedVariables false",
        "set_option maxHeartbeats 2000000",
        "",
    ]

    def emit_eval_simp(pn: str, D: int, n: int, eq_hyps: list[str], extra_unfold: str, rhs: str, scale_expr: str) -> list[str]:
        eq_s = (", " + ", ".join(eq_hyps)) if eq_hyps else ""
        return [
            f"  have heval : evalPoly {pn} t = ({scale_expr} : ℝ) * ({rhs}) := by",
            f"    simp only [{pn}, c_evalPoly_add, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_neg, c_evalPoly_const, c_evalPoly_pSq, c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX1, c_evalPoly_pDeltaX4, c_evalPoly_pUpsX, c_evalPoly_pCayleytr0, t, deltaY, delta4Y, yOfX, deltaX, deltaX4, deltaX1_t11, x1DeltaY_t11, delta4SquaredY_t11, cayleytr_t11, {extra_unfold}Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val{eq_s}]",
            "    push_cast; ring",
            "  rw [heval] at hpos",
            f"  have hsc : (0 : ℝ) < ({scale_expr} : ℝ) := by positivity",
            "  try unfold delta4Y at hpos",
            "  try unfold delta4Y at ⊢",
            "  try unfold yOfX at hpos",
            "  try unfold yOfX at ⊢",
            "  nlinarith",
        ]

    for cid, jf, lo, hi, pspecs, is_x, thm_name, thm_type, post in specs:
        if post == "qit_part":
            continue
        m = meta[cid]
        D, active, n = m["D"], m["active"], m["n"]
        eq_hyps = [f"hx{i+1}" for i in range(len(lo)) if lo[i] == hi[i]] if not is_x else [f"heq{i+1}" for i in range(len(lo)) if lo[i] == hi[i]]

        if post == "jntefvp1":
            close_lines.append("theorem nliLp_JNTEFVP_1_proved :")
            close_lines.append("    ∀ x1 x2 x3 x4 x5 x6 : ℝ,")
            close_lines.append("      ((4 : ℝ) ≤ x1 ∧ x1 ≤ (((2 : ℝ) * h0) ^ (2 : ℕ))) →")
            close_lines.append("      ((4 : ℝ) ≤ x2 ∧ x2 ≤ (((2 : ℝ) * h0) ^ (2 : ℕ))) →")
            close_lines.append("      ((4 : ℝ) ≤ x3 ∧ x3 ≤ (((2 : ℝ) * h0) ^ (2 : ℕ))) →")
            close_lines.append("      ((4 : ℝ) ≤ x4 ∧ x4 ≤ (((2 : ℝ) * h0) ^ (2 : ℕ))) →")
            close_lines.append("      ((4 : ℝ) ≤ x5 ∧ x5 ≤ (((2 : ℝ) * h0) ^ (2 : ℕ))) →")
            close_lines.append("      ((8 : ℝ) ≤ x6 ∧ x6 ≤ (((4 : ℝ) * h0) ^ (2 : ℕ))) →")
            close_lines.append("      ((deltaX4 x1 x2 x3 x4 x5 x6) > (0 : ℝ)) := by")
            close_lines.append("  intro x1 x2 x3 x4 x5 x6 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h4l, h4h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩")
            close_lines.extend(emit_t_setup(lo, hi, active, is_x_input=True))
            close_lines.append(f"  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_{cid} degs_{cid} tree_{cid} hdegs_{cid} hcert_{cid} t ht")
            close_lines.append(f"  simp only [ps_{cid}, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
            close_lines.extend(emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "deltaX4 x1 x2 x3 x4 x5 x6", f"{D}^2"))
            close_lines.append("")
            continue

        if post == "ineq3397":
            close_lines.append("theorem ineq_3397113841_proved :")
            close_lines.append("    ∀ y1 y2 y3 y4 y5 y6 : ℝ,")
            close_lines.append("      2 ≤ y1 → y1 ≤ 2 * h0 → 2 ≤ y2 → y2 ≤ 2 * h0 → 2 ≤ y3 → y3 ≤ 2 * h0 →")
            close_lines.append("      3.36 ≤ y4 → y4 ≤ 3.36 → 2 ≤ y5 → y5 ≤ 2 * h0 → 2 ≤ y6 → y6 ≤ 2 * h0 →")
            close_lines.append("      delta4Y y1 y2 y3 y4 y5 y6 < 0 := by")
            close_lines.append("  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
            close_lines.extend(emit_t_setup(lo, hi, active))
            close_lines.append(f"  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_{cid} degs_{cid} tree_{cid} hdegs_{cid} hcert_{cid} t ht")
            close_lines.append(f"  simp only [ps_{cid}, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
            close_lines.extend(emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "-(delta4Y y1 y2 y3 y4 y5 y6)", f"{D}^2"))
            close_lines.append("")
            continue

        if post == "cayleytr0":
            close_lines.append(f"theorem {thm_name} : {thm_type} := by")
            close_lines.append("  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h h7l h7h h8l h8h h9l h9h")
            close_lines.extend(emit_t_setup(lo, hi, active, is_x_input=True))
            close_lines.append(f"  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_{cid} degs_{cid} tree_{cid} hdegs_{cid} hcert_{cid} t ht")
            close_lines.append(f"  simp only [ps_{cid}, List.mem_cons, List.not_mem_nil, or_false] at hp")
            close_lines.append("  rcases hp with rfl | rfl | rfl")
            close_lines.append("  · left")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "-(cayleytr_t11 x3 x2 x1 x7 x4 x5 x8 x6 x9 0)", f"{D}^3")])
            close_lines.append("  · right; left")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_1", D, n, eq_hyps, "", "deltaX x1 x2 x3 x4 x5 x6 - 10", f"{D}^3")])
            close_lines.append("  · right; right")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_2", D, n, eq_hyps, "", "deltaX4 x1 x2 x3 x4 x5 x6", f"{D}^2")])
            close_lines.append("")
            continue

        if post == "fwgkmbz":
            close_lines.append(f"theorem {thm_name} : {thm_type} := by")
            close_lines.append("  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
            close_lines.append("  have hmn := Kepler.NliBanks17.nb17_hminus_bounds")
            close_lines.append("  have hcp : hplus = (1.3254 : ℝ) := rfl")
            close_lines.append("  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)")
            close_lines.append("  have hx1 : (24635 / 10000 : ℝ) ^ 2 ≤ y1 * y1 ∧ y1 * y1 ≤ (26508 / 10000 : ℝ) ^ 2 := ⟨by nlinarith [hmn.1], by nlinarith [hcp]⟩")
            for idx in range(2, 7):
                close_lines.append(f"  have hx{idx} : (4 : ℝ) ≤ y{idx} * y{idx} ∧ y{idx} * y{idx} ≤ 8 := ⟨by nlinarith, by nlinarith [hs8, Real.sqrt_nonneg 8]⟩")
            D0, A0, W0 = common_scale(lo, hi)
            t_entries = [f"(({D0} : ℝ) * (y{i+1} * y{i+1}) - {A0[i]}) / {W0[i]}" for i in active]
            close_lines.append(f"  let t : Fin 6 → ℝ := ![" + ", ".join(t_entries) + "]")
            close_lines.append("  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by")
            close_lines.append("    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> norm_num at * <;> linarith")
            close_lines.append(f"  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_{cid} degs_{cid} tree_{cid} hdegs_{cid} hcert_{cid} t ht")
            close_lines.append(f"  simp only [ps_{cid}, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
            close_lines.extend(emit_eval_simp(f"p_{cid}_0", D0, 6, [], "", "yOfX deltaX y1 y2 y3 y4 y5 y6", f"{D0}^3"))
            close_lines.append("")
            continue

        if post == "qitnpea3725":
            close_lines.append(f"theorem {thm_name} : {thm_type} := by")
            close_lines.append("  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
            close_lines.append("  have hmn := Kepler.NliBanks17.nb17_hminus_bounds")
            close_lines.append("  have hcp : hplus = (1.3254 : ℝ) := rfl")
            close_lines.append("  have hs8 : (2.46352 : ℝ) ≤ Real.sqrt 8 := by")
            close_lines.append("    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num")
            close_lines.append("  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 := bank_FWGKMBZ_proved y1 y2 y3 y4 y5 y6 h1l h1h h2l (by linarith [hmn.2, hs8]) h3l (by linarith [hmn.2, hs8]) h4l (by linarith [hs8]) h5l (by linarith [hmn.2, hs8]) h6l (by linarith [hmn.2, hs8])")
            D0, A0, W0 = common_scale(lo, hi)
            close_lines.append(f"  have hx1 : ({A0[0]} : ℝ) / {D0} ≤ y1 * y1 ∧ y1 * y1 ≤ ({A0[0]+W0[0]} : ℝ) / {D0} := ⟨by nlinarith [hmn.1], by nlinarith [hcp]⟩")
            for idx in [2, 3, 5, 6]:
                close_lines.append(f"  have hx{idx} : ({A0[idx-1]} : ℝ) / {D0} ≤ y{idx} * y{idx} ∧ y{idx} * y{idx} ≤ ({A0[idx-1]+W0[idx-1]} : ℝ) / {D0} := ⟨by nlinarith, by nlinarith [hmn.2]⟩")
            close_lines.append(f"  have hx4 : ({A0[3]} : ℝ) / {D0} ≤ y4 * y4 ∧ y4 * y4 ≤ ({A0[3]+W0[3]} : ℝ) / {D0} := ⟨by nlinarith, by nlinarith⟩")
            t_entries = [f"(({D0} : ℝ) * (y{i+1} * y{i+1}) - {A0[i]}) / {W0[i]}" for i in active]
            close_lines.append(f"  let t : Fin 6 → ℝ := ![" + ", ".join(t_entries) + "]")
            close_lines.append("  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by")
            close_lines.append("    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith")
            close_lines.append("  have hd4 : 0 < delta4Y y1 y2 y3 y4 y5 y6 := by")
            close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_CQITNPEA3725_d4 degs_CQITNPEA3725_d4 tree_CQITNPEA3725_d4 hdegs_CQITNPEA3725_d4 hcert_CQITNPEA3725_d4 t ht")
            close_lines.append("    simp only [ps_CQITNPEA3725_d4, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
            close_lines.extend(["  " + l for l in emit_eval_simp("p_CQITNPEA3725_d4_0", D0, 6, [], "", "delta4Y y1 y2 y3 y4 y5 y6", f"{D0}^2")])
            close_lines.append("  have htan : (59 / 500000 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) < delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 := by")
            close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_CQITNPEA3725_tan degs_CQITNPEA3725_tan tree_CQITNPEA3725_tan hdegs_CQITNPEA3725_tan hcert_CQITNPEA3725_tan t ht")
            close_lines.append("    simp only [ps_CQITNPEA3725_tan, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
            close_lines.extend(["  " + l for l in emit_eval_simp("p_CQITNPEA3725_tan_0", D0, 6, [], "", "(500000 / 59 : ℝ) * (delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) - 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6", f"59 * {D0}^4")])
            close_lines.append("  exact dihY_lt_of_d4_pos_tan2 (c := 59 / 500000) (q := 5431 / 500000) (by linarith [hmn.1]) hd hd4 htan (by norm_num) (by norm_num) (by have := Real.pi_lt_d20; linarith)")
            close_lines.append("")
            continue

        # Standard 6-var y-space theorems
        close_lines.append(f"theorem {thm_name} : {thm_type} := by")
        close_lines.append("  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
        close_lines.extend(emit_t_setup(lo, hi, active))
        tname = "tree_LP989_glue" if cid == "LP9893763499" else f"tree_{cid}"
        close_lines.append(f"  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_{cid} degs_{cid} {tname} hdegs_{cid} hcert_{cid} t ht")
        close_lines.append(f"  simp only [ps_{cid}, List.mem_cons, List.not_mem_nil, or_false] at hp")
        if post == "dgt":
            close_lines.append("  subst hp")
            close_lines.extend(emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "deltaY y1 y2 y3 y4 y5 y6", f"{D}^3"))
        elif post == "dlt":
            close_lines.append("  subst hp")
            close_lines.extend(emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "-(deltaY y1 y2 y3 y4 y5 y6)", f"{D}^3"))
        elif post == "d4gt":
            close_lines.append("  subst hp")
            close_lines.extend(emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "delta4Y y1 y2 y3 y4 y5 y6", f"{D}^2"))
        elif post == "d4lt":
            close_lines.append("  subst hp")
            close_lines.extend(emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "-(delta4Y y1 y2 y3 y4 y5 y6)", f"{D}^2"))
        elif post == "disj2_d4gt_dlt":
            close_lines.append("  rcases hp with rfl | rfl")
            close_lines.append("  · left")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "delta4Y y1 y2 y3 y4 y5 y6", f"{D}^2")])
            close_lines.append("  · right")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_1", D, n, eq_hyps, "", "-(deltaY y1 y2 y3 y4 y5 y6)", f"{D}^3")])
        elif post == "disj2_d1lt_dgt20":
            close_lines.append("  rcases hp with rfl | rfl")
            close_lines.append("  · left")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "-(yOfX deltaX1_t11 y1 y2 y3 y4 y5 y6)", f"{D}^2")])
            close_lines.append("  · right")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_1", D, n, eq_hyps, "", "deltaY y1 y2 y3 y4 y5 y6 - 20", f"{D}^3")])
        elif post == "disj2_tan386_dlt":
            close_lines.append("  dsimp only")
            close_lines.append("  rcases hp with rfl | rfl")
            close_lines.append("  · left")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "(3.86 : ℝ) * delta4SquaredY_t11 y1 y2 y3 y4 y5 y6 - 4 * x1DeltaY_t11 y1 y2 y3 y4 y5 y6", f"50 * {D}^4")])
            close_lines.append("  · right")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_1", D, n, eq_hyps, "", "-(deltaY y1 y2 y3 y4 y5 y6)", f"{D}^3")])
        elif post == "disj2_dgt200_d4lt":
            close_lines.append("  rcases hp with rfl | rfl")
            close_lines.append("  · left")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_0", D, n, eq_hyps, "", "deltaY y1 y2 y3 y4 y5 y6 - 200", f"{D}^3")])
            close_lines.append("  · right")
            close_lines.extend(["  " + l for l in emit_eval_simp(f"p_{cid}_1", D, n, eq_hyps, "", "-(yOfX deltaX4 y1 y2 y3 y4 y5 y6)", f"{D}^2")])
        close_lines.append("")

    close_lines.append(f"end {PKG}.IntervalPolyClose\n")
    emit.write_lean_file(OUT_SRC / "IntervalPolyClose.lean", "\n".join(close_lines), forbid_heavy_imports=False)
    print("Emitted Wave D2 poly: IntervalPolyCore.lean + IntervalPolyClose.lean (25 targets / 26 certs)")


def build_wave_d3_poly():
    """Emit T11PolyCore.lean + T11PolyClose.lean for ALL 7 poly/0-atan T11Pilot whales."""
    c9_lo = [F(4), F(4), F(4), F(301,100)**2, F(4), F(4), F(4), F(4), F(301,100)**2]
    c9_hi = [F(252,100)**2, F(252,100)**2, F(252,100)**2, F(3166,1000)**2, F(4), F(4), F(252,100)**2, F(4), F(301,100)**2]

    leaf1 = {"kind": "leaf", "idx": 0, "weights": [1]}
    core_items = [
        ("T6789_d",   *sq_box([2,2,2,2,"3.01","3.01"], ["2.52","2.52","2.52",2,"3.237","3.237"]), [("DX", None)], leaf1, "x"),
        ("T6789_d4",  *sq_box([2,2,2,2,"3.01","3.01"], ["2.52","2.52","2.52",2,"3.237","3.237"]), [("DX4", None)], load_tree_from_json("T11_6789182745_d4.json"), "x"),
        ("T6789_tan", *sq_box([2,2,2,2,"3.01","3.01"], ["2.52","2.52","2.52",2,"3.237","3.237"]), [("TAN_GT", F(125, 31))], leaf1, "x"),
        ("T1348_d4",  *sq_box([2,2,2,"2.52","3.01",2], [2,"2.52","2.52","2.52","3.3","2.52"]), [("DX4", None)], load_tree_from_json("T11_1348932091_d4.json"), "x"),
        ("T1348_tan", *sq_box([2,2,2,"2.52","3.01",2], [2,"2.52","2.52","2.52","3.3","2.52"]), [("TAN_GT", F(4000, 119))], load_tree_from_json("T11_1348932091_tan.json"), "x"),
        ("T5550",     *sq_box([2,2,2,"3.01","3.01",2], [2,"2.52","2.52","3.01","3.55","2.52"]), [("DX4", None), ("TAN_LT", F(209449, 1000000))], load_tree_from_json("T11_5550839403.json"), "x"),
        ("T4887_d",   *sq_box([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.01",2,2]), [("DX", None)], leaf1, "x"),
        ("T4887_d4",  *sq_box([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.01",2,2]), [("NEG_DX4", None)], load_tree_from_json("T11_4887115291_d4.json"), "x"),
        ("T4887_tan", *sq_box([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.01",2,2]), [("TAN_GT", F(62500, 2051))], load_tree_from_json("T11_4887115291_tan.json"), "x"),
        ("T5557",     *sq_box([2,2,2,"3.01","3.01",2], [2,"2.52","2.52","3.01","3.3","2.52"]), [("DX4", None), ("TAN_LT", F(211, 12500))], load_tree_from_json("T11_5557288534.json"), "x"),
        ("T4821",     [F(2),F(2),F(2),F(301,100),F(2),F(2)], [F(252,100),F(252,100),F(252,100),F(3915,1000),F(2),F(2)], [("EULER_Y", None)], load_tree_from_json("T11_4821120729.json"), "y"),
        ("T4680_cay", c9_lo, c9_hi, [("CAY_TR", None), ("DX_9_SUB_K", F(10)), ("DX4_9", None)], load_tree_from_json("T11_4680_cayleytr.json"), "x"),
    ]

    jfiles = ["T11_6789182745_d4.json", "T11_6789182745_tan.json", "T11_1348932091_d4.json",
              "T11_1348932091_tan.json", "T11_5550839403.json", "T11_4887115291_d4.json",
              "T11_4887115291_tan.json", "T11_5557288534.json", "T11_4821120729.json", "T11_4680_cayleytr.json"]
    in_sha = hashlib.sha256("".join(emit.sha256_file(CERTS_DIR / jf) for jf in jfiles).encode()).hexdigest()
    hdr = emit.make_header(GENERATOR_ID, in_sha, note="Wave D3 poly: ALL 7 polynomial/0-atan T11Pilot whales (12 certs / 17 leaves)")

    core_lines = [
        hdr.rstrip("\n"),
        f"/- {PKG}.T11PolyCore — Zero-Mathlib BernPoly certs for all 7 polynomial/0-atan T11Pilot whales. -/",
        "import Kepler.Nli.Tier1Diet.BernPolyHelpersCore",
        "",
        f"namespace {PKG}.T11PolyCore",
        "",
        "open Kepler.Nli.T11Direct.BernBoxCore",
        "open Kepler.Nli.Tier1Diet.BernPolyHelpersCore",
        "",
        "set_option autoImplicit false",
        "set_option linter.unusedVariables false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "",
    ]
    meta = {}
    for cid, lo, hi, pspecs, tree, pfx in core_items:
        meta[cid] = emit_core_entry(core_lines, cid, lo, hi, pspecs, tree, prefix=pfx)
    core_lines.append(f"end {PKG}.T11PolyCore\n")
    emit.write_lean_file(OUT_SRC / "T11PolyCore.lean", "\n".join(core_lines), forbid_heavy_imports=True)

    # T11PolyClose.lean
    close_lines = [
        hdr.rstrip("\n"),
        f"/- {PKG}.T11PolyClose — Exact-type drop-in replacements for all 7 polynomial/0-atan T11Pilot whales. -/",
        f"import {PKG}.T11PolyCore",
        f"import {PKG}.BernPolyHelpersSound",
        f"import {PKG}.IntervalPolyClose",
        "",
        f"namespace {PKG}.T11PolyClose",
        "",
        "open Kepler.Text",
        "open Kepler.Nli.T11Direct.BernBoxCore",
        "open Kepler.Nli.T11Direct.BernBoxSound",
        f"open {PKG}.BernPolyHelpersCore",
        f"open {PKG}.BernPolyHelpersSound",
        f"open {PKG}.IntervalPolyClose",
        f"open {PKG}.T11PolyCore",
        "",
        "set_option autoImplicit false",
        "set_option linter.unusedSimpArgs false",
        "set_option linter.unusedVariables false",
        "set_option maxHeartbeats 2000000",
        "",
    ]

    def eval_blk(pn: str, eq_hyps: list[str], rhs: str, scale_expr: str, indent: str = "  ") -> list[str]:
        eq_s = (", " + ", ".join(eq_hyps)) if eq_hyps else ""
        return [
            f"{indent}have heval : evalPoly {pn} t = ({scale_expr} : ℝ) * ({rhs}) := by",
            f"{indent}  simp only [{pn}, c_evalPoly_add, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_neg, c_evalPoly_const, c_evalPoly_pSq, c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX1, c_evalPoly_pDeltaX4, c_evalPoly_pUpsX, c_evalPoly_pCayleytr0, t, deltaY, delta4Y, yOfX, deltaX, deltaX4, upsX, cayleytr_t11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val{eq_s}]",
            f"{indent}  push_cast; ring",
            f"{indent}rw [heval] at hpos",
            f"{indent}have hsc : (0 : ℝ) < ({scale_expr} : ℝ) := by positivity",
            f"{indent}nlinarith",
        ]

    # 1. mainEstimate_6789182745 (dihY < 1.109)
    m = meta["T6789_d"]
    D = m["D"]; eqs = [f"hx{i+1}" for i in range(6) if m["lo"][i] == m["hi"][i]]
    close_lines.append("theorem mainEstimate_6789182745_proved : mainEstimate_6789182745 := by")
    close_lines.append("  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
    close_lines.extend(emit_t_setup(m["lo"], m["hi"], m["active"]))
    close_lines.append("  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 := by")
    close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T6789_d degs_T6789_d tree_T6789_d hdegs_T6789_d hcert_T6789_d t ht")
    close_lines.append("    simp only [ps_T6789_d, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
    close_lines.extend(eval_blk("p_T6789_d_0", eqs, "deltaY y1 y2 y3 y4 y5 y6", f"{D}^3", "    "))
    close_lines.append("  have hd4 : 0 < delta4Y y1 y2 y3 y4 y5 y6 := by")
    close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T6789_d4 degs_T6789_d4 tree_T6789_d4 hdegs_T6789_d4 hcert_T6789_d4 t ht")
    close_lines.append("    simp only [ps_T6789_d4, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
    close_lines.extend(eval_blk("p_T6789_d4_0", eqs, "delta4Y y1 y2 y3 y4 y5 y6", f"{D}^2", "    "))
    close_lines.append("  have htan : (31 / 125 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) < delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 := by")
    close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T6789_tan degs_T6789_tan tree_T6789_tan hdegs_T6789_tan hcert_T6789_tan t ht")
    close_lines.append("    simp only [ps_T6789_tan, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
    close_lines.extend(eval_blk("p_T6789_tan_0", eqs, "(125 / 31 : ℝ) * (delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) - 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6", f"31 * {D}^4", "    "))
    close_lines.append("  exact dihY_lt_of_d4_pos_tan2 (c := 31 / 125) (q := 99599 / 200000) (by linarith) hd hd4 htan (by norm_num) (by norm_num) (by have := Real.pi_lt_d20; linarith)")
    close_lines.append("")

    # 2. mainEstimate_1348932091 (dihY < 1.4)
    m = meta["T1348_d4"]
    D = m["D"]; eqs = [f"hx{i+1}" for i in range(6) if m["lo"][i] == m["hi"][i]]
    close_lines.append("theorem mainEstimate_1348932091_proved : mainEstimate_1348932091 := by")
    close_lines.append("  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
    close_lines.append("  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 := mainEstimate_1348932091_delta_proved y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
    close_lines.extend(emit_t_setup(m["lo"], m["hi"], m["active"]))
    close_lines.append("  have hd4 : 0 < delta4Y y1 y2 y3 y4 y5 y6 := by")
    close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T1348_d4 degs_T1348_d4 tree_T1348_d4 hdegs_T1348_d4 hcert_T1348_d4 t ht")
    close_lines.append("    simp only [ps_T1348_d4, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
    close_lines.extend(eval_blk("p_T1348_d4_0", eqs, "delta4Y y1 y2 y3 y4 y5 y6", f"{D}^2", "    "))
    close_lines.append("  have htan : (119 / 4000 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) < delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 := by")
    close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T1348_tan degs_T1348_tan tree_T1348_tan hdegs_T1348_tan hcert_T1348_tan t ht")
    close_lines.append("    simp only [ps_T1348_tan, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
    close_lines.extend(eval_blk("p_T1348_tan_0", eqs, "(4000 / 119 : ℝ) * (delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) - 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6", f"119 * {D}^4", "    "))
    close_lines.append("  exact dihY_lt_of_d4_pos_tan2 (c := 119 / 4000) (q := 172481 / 1000000) (by linarith) hd hd4 htan (by norm_num) (by norm_num) (by have := Real.pi_lt_d20; linarith)")
    close_lines.append("")

    # 3. mainEstimate_5550839403 (dihY < 2.0)
    m = meta["T5550"]
    D = m["D"]; eqs = [f"hx{i+1}" for i in range(6) if m["lo"][i] == m["hi"][i]]
    close_lines.append("theorem mainEstimate_5550839403_proved : mainEstimate_5550839403 := by")
    close_lines.append("  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
    close_lines.append("  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 := mainEstimate_5550839403_delta_proved y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
    close_lines.extend(emit_t_setup(m["lo"], m["hi"], m["active"]))
    close_lines.append("  have hdisj : 0 < delta4Y y1 y2 y3 y4 y5 y6 ∨ delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 < (209449 / 1000000 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by")
    close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T5550 degs_T5550 tree_T5550 hdegs_T5550 hcert_T5550 t ht")
    close_lines.append("    simp only [ps_T5550, List.mem_cons, List.not_mem_nil, or_false] at hp")
    close_lines.append("    rcases hp with rfl | rfl")
    close_lines.append("    · left")
    close_lines.extend(eval_blk("p_T5550_0", eqs, "delta4Y y1 y2 y3 y4 y5 y6", f"{D}^2", "      "))
    close_lines.append("    · right")
    close_lines.extend(eval_blk("p_T5550_1", eqs, "(209449 / 1000000 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) - delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6", f"1000000 * {D}^4", "      "))
    close_lines.append("  exact dihY_lt_of_d4_pos_or_tan2 (c := 209449 / 1000000) (q := 57207 / 125000) (by linarith) hd hdisj (by norm_num) (by norm_num) (by have := Real.pi_lt_d20; linarith) (by have := Real.pi_lt_d20; linarith)")
    close_lines.append("")

    # 4. mainEstimate_4887115291 (1.75 < dihY)
    m = meta["T4887_d"]
    D = m["D"]; eqs = [f"hx{i+1}" for i in range(6) if m["lo"][i] == m["hi"][i]]
    close_lines.append("theorem mainEstimate_4887115291_proved : mainEstimate_4887115291 := by")
    close_lines.append("  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
    close_lines.extend(emit_t_setup(m["lo"], m["hi"], m["active"]))
    close_lines.append("  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 := by")
    close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T4887_d degs_T4887_d tree_T4887_d hdegs_T4887_d hcert_T4887_d t ht")
    close_lines.append("    simp only [ps_T4887_d, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
    close_lines.extend(eval_blk("p_T4887_d_0", eqs, "deltaY y1 y2 y3 y4 y5 y6", f"{D}^3", "    "))
    close_lines.append("  have hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0 := by")
    close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T4887_d4 degs_T4887_d4 tree_T4887_d4 hdegs_T4887_d4 hcert_T4887_d4 t ht")
    close_lines.append("    simp only [ps_T4887_d4, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
    close_lines.extend(eval_blk("p_T4887_d4_0", eqs, "-(delta4Y y1 y2 y3 y4 y5 y6)", f"{D}^2", "    "))
    close_lines.append("  have htan : (2051 / 62500 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) < delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 := by")
    close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T4887_tan degs_T4887_tan tree_T4887_tan hdegs_T4887_tan hcert_T4887_tan t ht")
    close_lines.append("    simp only [ps_T4887_tan, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
    close_lines.extend(eval_blk("p_T4887_tan_0", eqs, "(62500 / 2051 : ℝ) * (delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) - 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6", f"2051 * {D}^4", "    "))
    close_lines.append("  exact dihY_gt_of_d4_neg_tan2 (c := 2051 / 62500) (q := 181151 / 1000000) (by linarith) hd hd4 htan (by norm_num) (by norm_num) (by have := Real.pi_gt_d20; linarith)")
    close_lines.append("")

    # 5. mainEstimate_5557288534 (dihY < 1.7)
    m = meta["T5557"]
    D = m["D"]; eqs = [f"hx{i+1}" for i in range(6) if m["lo"][i] == m["hi"][i]]
    close_lines.append("theorem mainEstimate_5557288534_proved : mainEstimate_5557288534 := by")
    close_lines.append("  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
    close_lines.append("  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 := mainEstimate_5557288534_delta_proved y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
    close_lines.extend(emit_t_setup(m["lo"], m["hi"], m["active"]))
    close_lines.append("  have hdisj : 0 < delta4Y y1 y2 y3 y4 y5 y6 ∨ delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 < (211 / 12500 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by")
    close_lines.append("    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T5557 degs_T5557 tree_T5557 hdegs_T5557 hcert_T5557 t ht")
    close_lines.append("    simp only [ps_T5557, List.mem_cons, List.not_mem_nil, or_false] at hp")
    close_lines.append("    rcases hp with rfl | rfl")
    close_lines.append("    · left")
    close_lines.extend(eval_blk("p_T5557_0", eqs, "delta4Y y1 y2 y3 y4 y5 y6", f"{D}^2", "      "))
    close_lines.append("    · right")
    close_lines.extend(eval_blk("p_T5557_1", eqs, "(211 / 12500 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) - delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6", f"12500 * {D}^4", "      "))
    close_lines.append("  exact dihY_lt_of_d4_pos_or_tan2 (c := 211 / 12500) (q := 32481 / 250000) (by linarith) hd hdisj (by norm_num) (by norm_num) (by have := Real.pi_lt_d20; linarith) (by have := Real.pi_lt_d20; linarith)")
    close_lines.append("")

    # 6. mainEstimate_4821120729 (eulerA > 0 in y-space)
    m = meta["T4821"]
    D = m["D"]; eqs = [f"heq{i+1}" for i in range(6) if m["lo"][i] == m["hi"][i]]
    close_lines.append("theorem mainEstimate_4821120729_proved : mainEstimate_4821120729 := by")
    close_lines.append("  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h")
    close_lines.extend(emit_t_setup(m["lo"], m["hi"], m["active"], is_y_poly=True))
    close_lines.append("  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T4821 degs_T4821 tree_T4821 hdegs_T4821 hcert_T4821 t ht")
    close_lines.append("  simp only [ps_T4821, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
    eq_s = ", " + ", ".join(eqs)
    close_lines.append(f"  have heval : evalPoly p_T4821_0 t = 2 * ({D} : ℝ) ^ 3 * yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 := by")
    close_lines.append("    have hs1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (by linarith)")
    close_lines.append("    have hs2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (by linarith)")
    close_lines.append("    have hs3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (by linarith)")
    close_lines.append(f"    simp only [p_T4821_0, pEuler2Y, c_evalPoly_add, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq, c_evalPoly_pLin, t, yOfX, eulerAX_t11, hs1, hs2, hs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val{eq_s}]")
    close_lines.append("    push_cast; ring")
    close_lines.append("  rw [heval] at hpos")
    close_lines.append(f"  have hsc : (0 : ℝ) < 2 * ({D} : ℝ) ^ 3 := by positivity")
    close_lines.append("  nlinarith")
    close_lines.append("")

    # 7. mainEstimate_4680581274_delta_issue_cayleytr
    m = meta["T4680_cay"]
    D = m["D"]; eqs = [f"heq{i+1}" for i in range(9) if m["lo"][i] == m["hi"][i]]
    close_lines.append("theorem mainEstimate_4680581274_delta_issue_cayleytr_proved : mainEstimate_4680581274_delta_issue_cayleytr := by")
    close_lines.append("  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h h7l h7h h8l h8h h9l h9h h10l h10h")
    close_lines.append("  have heq10 : x10 = (90601 : ℝ) / 10000 := by norm_num at h10l h10h; linarith")
    close_lines.extend(emit_t_setup(m["lo"], m["hi"], m["active"], is_x_input=True))
    close_lines.append("  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_T4680_cay degs_T4680_cay tree_T4680_cay hdegs_T4680_cay hcert_T4680_cay t ht")
    close_lines.append("  simp only [ps_T4680_cay, List.mem_cons, List.not_mem_nil, or_false] at hp")
    close_lines.append("  rcases hp with rfl | rfl | rfl")
    close_lines.append("  · left")
    close_lines.extend(eval_blk("p_T4680_cay_0", eqs + ["heq10"], "2 * upsX x2 x3 x4 * x10 + cayleytr_t11 x3 x2 x1 x7 x4 x5 x8 x6 x9 0", f"{D}^3", "    "))
    close_lines.append("  · right; left")
    close_lines.extend(eval_blk("p_T4680_cay_1", eqs, "deltaX x1 x2 x3 x4 x5 x6 - 10", f"{D}^3", "    "))
    close_lines.append("  · right; right")
    close_lines.extend(eval_blk("p_T4680_cay_2", eqs, "deltaX4 x1 x2 x3 x4 x5 x6", f"{D}^2", "    "))
    close_lines.append("")

    close_lines.append(f"end {PKG}.T11PolyClose\n")
    emit.write_lean_file(OUT_SRC / "T11PolyClose.lean", "\n".join(close_lines), forbid_heavy_imports=False)
    print("Emitted Wave D3 poly: T11PolyCore.lean + T11PolyClose.lean (7 whales / 12 certs)")


def split_berntree_by_budget(node: dict, box: list[tuple[int, int]], max_leaves: int = 12) -> list[tuple[list[tuple[int, int]], dict]]:
    """Split a BernTree into subtrees each having <= max_leaves leaves, recording dyadic subbox."""
    if count_leaves(node) <= max_leaves or node["kind"] == "leaf":
        return [(box, node)]
    d = node["dim"]
    a, m = box[d]
    bl = list(box); bl[d] = (2 * a, 2 * m)
    br = list(box); br[d] = (2 * a + 1, 2 * m)
    return split_berntree_by_budget(node["l"], bl, max_leaves) + split_berntree_by_budget(node["r"], br, max_leaves)


def emit_lp989_4d_shard(out_dir: Path, tree989: dict, in_sha: str) -> str:
    """Stage C5: Exact analytic 4D reduction for LP_9893763499 (x5 = x6 = 63504/10000).
    Collapses 8 6D shards (38 leaves, 122.2s lc, 1,047 MiB RSS) into 1 4D shard (34 leaves + 1-leaf d4<0).
    """
    def pmul(a: dict, b: dict) -> dict:
        r: dict = {}
        for ea, ca in a.items():
            for eb, cb in b.items():
                e = tuple(x + y for x, y in zip(ea, eb))
                r[e] = r.get(e, 0) + ca * cb
        return {e: c for e, c in r.items() if c != 0}

    def padd(a: dict, b: dict) -> dict:
        r = dict(a)
        for e, c in b.items():
            r[e] = r.get(e, 0) + c
        return {e: c for e, c in r.items() if c != 0}

    def psub(a: dict, b: dict) -> dict:
        return padd(a, {e: -c for e, c in b.items()})

    def pconst(v: int) -> dict:
        return {(0, 0, 0, 0): v} if v else {}

    def plin(a: int, w: int, i: int) -> dict:
        r = pconst(a)
        e = [0, 0, 0, 0]
        e[i] = 1
        r[tuple(e)] = w
        return r

    def pdx(a1, a2, a3, a4, a5, a6):
        s1 = psub(padd(padd(psub(padd(a2, a3), a1), a5), a6), a4)
        s2 = psub(padd(padd(psub(padd(a1, a3), a2), a4), a6), a5)
        s3 = psub(padd(padd(psub(padd(a1, a2), a3), a4), a5), a6)
        return psub(psub(psub(psub(
            padd(padd(pmul(pmul(a1, a4), s1), pmul(pmul(a2, a5), s2)), pmul(pmul(a3, a6), s3)),
            pmul(pmul(a2, a3), a4)), pmul(pmul(a1, a3), a5)), pmul(pmul(a1, a2), a6)), pmul(pmul(a4, a5), a6))

    def pdx4(a1, a2, a3, a4, a5, a6):
        s1 = psub(padd(padd(psub(padd(a2, a3), a1), a5), a6), a4)
        return padd(psub(padd(padd(psub(pmul({e: -v for e, v in a2.items()}, a3), pmul(a1, a4)),
                                   pmul(a2, a5)), pmul(a3, a6)), pmul(a5, a6)), pmul(a1, s1))

    def to_hstr(p: dict, d: int = 0) -> str:
        if d == 4:
            return str(p.get((0, 0, 0, 0), 0))
        if not p:
            return "[]"
        md = max(e[d] for e in p)
        return "[" + ", ".join(
            to_hstr({e[:d] + (0,) + e[d + 1:]: v for e, v in p.items() if e[d] == k}, d + 1)
            for k in range(md + 1)
        ) + "]"

    def to_hpy(p: dict, d: int = 0):
        if d == 4:
            return p.get((0, 0, 0, 0), 0)
        if not p:
            return []
        md = max(e[d] for e in p)
        return [
            to_hpy({e[:d] + (0,) + e[d + 1:]: v for e, v in p.items() if e[d] == k}, d + 1)
            for k in range(md + 1)
        ]

    def pz(d: int):
        return 0 if d == 4 else []

    def psc(k: int, a, d: int):
        return k * a if d == 4 else [psc(k, x, d + 1) for x in a]

    def hadd(a, b, d: int):
        if d == 4:
            return a + b
        if not a:
            return b
        if not b:
            return a
        return [hadd(a[i] if i < len(a) else pz(d + 1), b[i] if i < len(b) else pz(d + 1), d + 1)
                for i in range(max(len(a), len(b)))]

    def ubelev(u, k: int, d: int):
        z = pz(d + 1)
        for _ in range(k):
            u = [hadd(x, y, d + 1) for x, y in zip(u + [z], [z] + u)]
        return u

    def ubadd(a, b, d: int):
        if d == 4:
            return a + b
        if not a:
            return b
        if not b:
            return a
        if len(a) < len(b):
            a = ubelev(a, len(b) - len(a), d)
        elif len(b) < len(a):
            b = ubelev(b, len(a) - len(b), d)
        return [ubadd(x, y, d + 1) for x, y in zip(a, b)]

    def to_ub(p, d: int = 0):
        if d == 4:
            return p
        if not p:
            return []
        if len(p) == 1:
            return [to_ub(p[0], d + 1)]
        return ubadd([to_ub(p[0], d + 1)], [pz(d + 1)] + to_ub(p[1:], d), d)

    def elev_deg(b, degs: list[int], d: int = 0):
        if d == 4:
            return b
        tgt = degs[d] + 1
        if len(b) < tgt:
            b = ubelev(b, tgt - len(b), d)
        return [elev_deg(x, degs, d + 1) for x in b]

    def dcr(u, d: int):
        if len(u) <= 1:
            return u
        r = dcr(u[1:], d)
        z = pz(d + 1)
        er = [hadd(x, psc(2, y, d + 1), d + 1) for x, y in zip(r + [z], [z] + r)]
        return [hadd(u[0], er[0], d + 1)] + er[1:]

    def bisect_ub(b, ax: int, is_r: bool, d: int = 0):
        if d == ax:
            return dcr(b, d) if is_r else list(reversed(dcr(list(reversed(b)), d)))
        return [bisect_ub(x, ax, is_r, d + 1) for x in b]

    def flatten(b, d: int = 0) -> list[int]:
        if d == 4:
            return [b]
        out: list[int] = []
        for x in b:
            out.extend(flatten(x, d + 1))
        return out

    def best_w(b0, b1):
        f0, f1 = flatten(b0), flatten(b1)
        if all(a > 0 for a in f0):
            return (1, 0)
        if all(b > 0 for b in f1):
            return (0, 1)
        ln, ld, hn, hd = 0, 1, None, 1
        for a, b in zip(f0, f1):
            if b == 0:
                if a <= 0:
                    return None
            elif b > 0:
                if -a >= 0 and -a * ld >= ln * b:
                    ln, ld = -a, b
            else:
                if a <= 0:
                    return None
                if hn is None or a * hd <= hn * (-b):
                    hn, hd = a, -b
        if hn is None:
            return (1, ln // ld + 1)
        if ln * hd >= hn * ld:
            return None
        ki = ln // ld + 1
        if ki * hd < hn:
            return (1, ki)
        w1 = ln * hd + hn * ld
        w0 = 2 * ld * hd
        g = gcd(w0, w1)
        return (w0 // g, w1 // g)

    x1 = plin(40000, 23504, 0)
    x2 = plin(40000, 23504, 1)
    x3 = plin(40000, 23504, 2)
    x4 = plin(90601, 22295, 3)
    c = pconst(63504)
    f = pconst(40000)
    p1 = psub(pdx(c, x2, x3, x4, f, f), pconst(98 * 10000**3))
    d4c = pdx4(x1, x2, x3, x4, c, c)
    dc = pdx(x1, x2, x3, x4, c, c)
    p0c = psub(pmul(pconst(39609), pmul(d4c, d4c)), pmul(pconst(400), pmul(x1, dc)))
    q1 = padd(pmul(pconst(-100000), d4c), p1)
    g_q1 = reduce(gcd, [abs(v) for v in q1.values()])
    q1d = {e: v // g_q1 for e, v in q1.items()}
    p0d = {e: v // 1024 for e, v in p0c.items()}
    p1d = {e: v // 16 for e, v in p1.items()}
    B0 = elev_deg(to_ub(to_hpy(p0d)), [4, 2, 2, 2])
    B1 = elev_deg(to_ub(to_hpy(p1d)), [4, 2, 2, 2])

    def proj4(nd: dict):
        if nd["kind"] == "leaf":
            return ("leaf", 0, 0)
        if nd["dim"] in (4, 5):
            return proj4(nd["r"])
        return ("split", nd["dim"], proj4(nd["l"]), proj4(nd["r"]))

    def simplify(b0, b1, t):
        w = best_w(b0, b1)
        if w is not None:
            return ("leaf", w[0], w[1])
        _, ax, l, r = t
        return ("split", ax, simplify(bisect_ub(b0, ax, False), bisect_ub(b1, ax, False), l),
                simplify(bisect_ub(b0, ax, True), bisect_ub(b1, ax, True), r))

    ts = simplify(B0, B1, proj4(tree989))
    leaf_thms: list[str] = []
    ctr = [0]

    def emit_rec(t, box):
        bx_s = "fin4 " + " ".join(f"({a}, {m_})" for a, m_ in box)
        if t[0] == "leaf":
            i = ctr[0]
            ctr[0] += 1
            _, w0, w1 = t
            ws = ([f"(0, {w0})"] if w0 else []) + ([f"(1, {w1})"] if w1 else [])
            tr_s = f".leaf [{', '.join(ws)}]"
            leaf_thms.append(f"private theorem leaf_{i} : checkBoxTree ps01 d01 ({bx_s}) ({tr_s}) = true := by decide +kernel")
            return tr_s, f"leaf_{i}"
        _, ax, l, r = t
        a, m_ = box[ax]
        bl = list(box); bl[ax] = (2 * a, 2 * m_)
        br = list(box); br[ax] = (2 * a + 1, 2 * m_)
        bls = "fin4 " + " ".join(f"({x}, {y})" for x, y in bl)
        brs = "fin4 " + " ".join(f"({x}, {y})" for x, y in br)
        tl, pl = emit_rec(l, bl)
        tr_, pr = emit_rec(r, br)
        return f".split {ax} ({tl}) ({tr_})", f"(split_eq (b := {bx_s}) (bL := {bls}) (bR := {brs}) (ax := {ax}) {pl} {pr})"

    tr_s, pf_s = emit_rec(ts, [(0, 1)] * 4)
    hdr = emit.make_header(GENERATOR_ID, in_sha, note="Stage C5: 4D reduced LP9893763499 cert (x5=x6=6.3504 exact analytic reduction)")
    code = (
        f"{hdr.rstrip()}\n"
        f"/- {PKG}.Lp989Shard00 — Zero-Mathlib 4D BernPoly cert for LP_9893763499 ({ctr[0]} leaves + 1-leaf d4<0). -/\n"
        "module\n\n"
        "public import Kepler.Nli.Certs.Tier1Diet.BernPolyHelpersCore\n\n"
        "@[expose] public section\n\n"
        f"namespace {PKG}.Lp989Shard00\n\n"
        "open Kepler.Nli.T11Direct.BernBoxCore\n"
        f"open {PKG}.BernPolyHelpersCore\n\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 200000\n"
        "set_option maxHeartbeats 0\n\n"
        "noncomputable def q1_ast : Poly 4 :=\n"
        "  let x1 : Poly 4 := pLin 40000 23504 0\n"
        "  let x2 : Poly 4 := pLin 40000 23504 1\n"
        "  let x3 : Poly 4 := pLin 40000 23504 2\n"
        "  let x4 : Poly 4 := pLin 90601 22295 3\n"
        "  let c : Poly 4 := pConst 63504\n"
        "  let f : Poly 4 := pConst 40000\n"
        "  pAdd (pMul (pConst (-100000)) (pDeltaX4 x1 x2 x3 x4 c c)) (pSub (pDeltaX c x2 x3 x4 f f) (pConst (98 * 10000^3)))\n\n"
        "noncomputable def p0c_ast : Poly 4 :=\n"
        "  let x1 : Poly 4 := pLin 40000 23504 0\n"
        "  let x2 : Poly 4 := pLin 40000 23504 1\n"
        "  let x3 : Poly 4 := pLin 40000 23504 2\n"
        "  let x4 : Poly 4 := pLin 90601 22295 3\n"
        "  let c : Poly 4 := pConst 63504\n"
        "  pSub (pMul (pConst 39609) (pSq (pDeltaX4 x1 x2 x3 x4 c c))) (pMul (pConst 400) (pMul x1 (pDeltaX x1 x2 x3 x4 c c)))\n\n"
        "noncomputable def p1_ast : Poly 4 :=\n"
        "  let x2 : Poly 4 := pLin 40000 23504 1\n"
        "  let x3 : Poly 4 := pLin 40000 23504 2\n"
        "  let x4 : Poly 4 := pLin 90601 22295 3\n"
        "  pSub (pDeltaX (pConst 63504) x2 x3 x4 (pConst 40000) (pConst 40000)) (pConst (98 * 10000^3))\n\n"
        f"noncomputable def q1 : Poly 4 := {to_hstr(q1d)}\n"
        f"noncomputable def p0d : Poly 4 := {to_hstr(p0d)}\n"
        f"noncomputable def p1d : Poly 4 := {to_hstr(p1d)}\n"
        "noncomputable def d1 : List (Fin 4 → Nat) := [fin4 2 2 2 2]\n"
        "noncomputable def ps01 : List (Poly 4) := [p0d, p1d]\n"
        "noncomputable def d01 : List (Fin 4 → Nat) := [fin4 4 2 2 2, fin4 4 2 2 2]\n"
        f"noncomputable def t01 : BernTree 4 := {tr_s}\n\n"
        f"theorem hq1_eq : pTrim q1_ast = pScale {g_q1} q1 := by decide +kernel\n"
        "theorem hp0c_eq : pTrim p0c_ast = pScale 1024 p0d := by decide +kernel\n"
        "theorem hp1_eq : pTrim p1_ast = pScale 16 p1d := by decide +kernel\n"
        "theorem h1_deg : allDegsOK [q1] d1 = true := by decide +kernel\n"
        "theorem h01_deg : allDegsOK ps01 d01 = true := by decide +kernel\n"
        "theorem h1_ok : checkBoxTree [q1] d1 (unitBox 4) (.leaf [(0, 1)]) = true := by decide +kernel\n\n"
        "private theorem fin4_ext {α : Type} {f g : Fin 4 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by\n"
        "  funext ⟨i, hi⟩; match i, hi with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3\n\n"
        "private theorem split_eq {b bL bR : Fin 4 → Nat × Nat} {ax : Fin 4} {l r : BernTree 4}\n"
        "    (hl : checkBoxTree ps01 d01 bL l = true) (hr : checkBoxTree ps01 d01 bR r = true)\n"
        "    (hL : boxLeft b ax = bL := by exact fin4_ext rfl rfl rfl rfl)\n"
        "    (hR : boxRight b ax = bR := by exact fin4_ext rfl rfl rfl rfl) :\n"
        "    checkBoxTree ps01 d01 b (.split ax l r) = true := by\n"
        "  simp only [checkBoxTree, Bool.and_eq_true, hL, hR]; exact ⟨hl, hr⟩\n\n"
        + "\n".join(leaf_thms)
        + "\n\ntheorem h01_ok : checkBoxTree ps01 d01 (unitBox 4) t01 = true := by\n"
        "  have hu : unitBox 4 = fin4 (0, 1) (0, 1) (0, 1) (0, 1) := fin4_ext rfl rfl rfl rfl\n"
        f"  rw [hu]; exact {pf_s}\n\n"
        f"end {PKG}.Lp989Shard00\n\n"
        f"namespace {PKG}.L2Omk\n\n"
        "open Kepler.Nli.T11Direct.BernBoxCore\n"
        f"open {PKG}.BernPolyHelpersCore\n\n"
        "def fin3Omk {α : Type} (a0 a1 a2 : α) : Fin 3 → α\n"
        "  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2\n\n"
        "def fin2Omk {α : Type} (a0 a1 : α) : Fin 2 → α\n"
        "  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1\n\n"
        "/-- 3D polynomial `25^8 * (36 * x1 * deltaX(x1,x2,x3,4,4,4) - 25 * deltaX4(x1,x2,x3,4,4,4)^2)`\n"
        "on `[2, 2.52]^3` (`Y_i = 50 + 13 * t_i`). Positivity proves `d4 / sqrt(4 * x1 * D) < 3 / 5`. -/\n"
        "def polyOmkQ : Poly 3 :=\n"
        "  let Y1 : Poly 3 := pLin 50 13 ⟨0, by decide⟩\n"
        "  let Y2 : Poly 3 := pLin 50 13 ⟨1, by decide⟩\n"
        "  let Y3 : Poly 3 := pLin 50 13 ⟨2, by decide⟩\n"
        "  let X1 := pSq Y1\n"
        "  let X2 := pSq Y2\n"
        "  let X3 := pSq Y3\n"
        "  let C4 : Poly 3 := pConst 2500\n"
        "  let D := pDeltaX X1 X2 X3 C4 C4 C4\n"
        "  let D4 := pDeltaX4 X1 X2 X3 C4 C4 C4\n"
        "  pSub (pMul (pConst 36) (pMul X1 D)) (pMul (pConst 25) (pSq D4))\n\n"
        "def degOmkQ : Fin 3 → Nat := fin3Omk 8 4 4\n\n"
        "theorem cert_omkQ : allDegsOK [polyOmkQ] [degOmkQ] = true ∧\n"
        "    checkBoxTree [polyOmkQ] [degOmkQ] (unitBox 3) (.leaf [(0, 1)]) = true := by\n"
        "  constructor <;> decide +kernel\n\n"
        "/-- 2D cleared-denominator polynomial for\n"
        "`H_a(y1, y2, y3) + (3 / 2) * (y2^2 - y3^2) + 3 / 2 > 0`\n"
        "at fixed `X3 = x3Num` (`2500` for `y3 = 2`, `3969` for `y3 = 63 / 25`),\n"
        "multiplied by `4 * 2000 * 25^7 * y2 * upsX(x1, x2, 4) > 0`. -/\n"
        "def polyOmkH (x3Num : Int) : Poly 2 :=\n"
        "  let Y1 : Poly 2 := pLin 50 13 ⟨0, by decide⟩\n"
        "  let Y2 : Poly 2 := pLin 50 13 ⟨1, by decide⟩\n"
        "  let X1 := pSq Y1\n"
        "  let X2 := pSq Y2\n"
        "  let X3 : Poly 2 := pConst x3Num\n"
        "  let C4 : Poly 2 := pConst 2500\n"
        "  let E1 : Poly 2 := pLin 2000 351 ⟨0, by decide⟩\n"
        "  let E2 : Poly 2 := pLin 2000 351 ⟨1, by decide⟩\n"
        "  let U126 := pUpsX X1 X2 C4\n"
        "  let D4_1 := pDeltaX4 X1 X2 X3 C4 C4 C4\n"
        "  let D4_2 := pDeltaX4 X2 X3 X1 C4 C4 C4\n"
        "  let t1 := pMul (pMul E1 (pSub X1 X2)) (pMul Y2 U126)\n"
        "  let t2 := pNeg (pMul (pMul E2 (pMul Y1 (pAdd (pSub X2 X3) C4))) U126)\n"
        "  let t3 := pMul (pAdd (pSub X2 X1) C4)\n"
        "    (pAdd (pMul (pMul E1 Y2) D4_1) (pMul (pMul E2 Y1) D4_2))\n"
        "  let t4 := pMul (pConst 2000)\n"
        "    (pMul (pAdd (pMul (pConst 6) (pSub X2 X3)) (pConst 3750)) (pMul Y2 U126))\n"
        "  pAdd (pMul (pConst 4) (pAdd (pAdd t1 t2) t3)) t4\n\n"
        "def degOmkH : Fin 2 → Nat := fin2Omk 7 7\n\n"
        "theorem cert_omkH_lo : allDegsOK [polyOmkH 2500] [degOmkH] = true ∧\n"
        "    checkBoxTree [polyOmkH 2500] [degOmkH] (unitBox 2) (.leaf [(0, 1)]) = true := by\n"
        "  constructor <;> decide +kernel\n\n"
        "theorem cert_omkH_hi : allDegsOK [polyOmkH 3969] [degOmkH] = true ∧\n"
        "    checkBoxTree [polyOmkH 3969] [degOmkH] (unitBox 2) (.leaf [(0, 1)]) = true := by\n"
        "  constructor <;> decide +kernel\n\n"
        f"end {PKG}.L2Omk\n"
    )
    out = out_dir / "Lp989Shard00.lean"
    emit.write_lean_file(out, code, forbid_heavy_imports=True)
    return "Lp989Shard00"


def build_wave_d4_poly():
    """Emit LpPolyCore.lean + Lp989Shard00..NN.lean + LpPolyClose.lean for ALL 8 LP poly whales."""
    specs_1leaf = [
        ("LP3253650737", "LP_3253650737.json", *sq_box([2,2,2,2,"3.01",2], ["2.52","2.52","2.52","2.52","3.9","2.52"]), [("TAN_GT", F(38))], "lpIneqStatement_104", "tan38"),
        ("LP8425800388", "LP_8425800388.json", *sq_box([2,2,2,2,"3.9",2], ["2.52","2.52","2.52","2.52","5.04","2.52"]), [("TAN_GT", F(3418,1000)), ("NEG_DX", None)], "lpIneqStatement_105", "tan3418_dlt"),
        ("LP2327525027", "LP_2327525027.json", *sq_box([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.36","2.52","2.52"]), [("DX", None), ("K_SUB_D234", F(98))], "lpIneqStatement_110", "dgt_d234lt98"),
        ("LP8384429938", "LP_8384429938.json", *sq_box([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.36","2.52","2.52"]), [("D234_SUB_K", F(98)), ("NEG_DX4", None)], "lpIneqStatement_114", "d234gt98_d4lt"),
        ("LP6078657299", "LP_6078657299.json", *sq_box([2,2,2,"3.36",2,2], ["2.52","2.52","2.52","5.04","2.52","2.52"]), [("TAN_GT", F(39609,100)), ("NEG_DX", None)], "lpIneqStatement_115", "tan39609_dlt"),
        ("LP3287695934", "LP_3287695934.json", *sq_box(["4.37",2,2,"2.52",2,2], ["5.04","2.52","2.52","5.04","2.52","2.52"]), [("NEG_DX", None)], "lpIneqStatement_122", "dlt"),
        ("LP2570626711", "LP_2570626711.json", *sq_box([2,2,2,"2.52",2,2], ["2.52","2.52","2.52","2.52","2.52","2.52"]), [("TAN_LT", F(799, 4000))], "lpIneqStatement_123", "dih_gt_115"),
    ]
    lo989, hi989 = sq_box([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.36","2.52","2.52"])
    tree989 = load_tree_from_json("LP_9893763499.json")

    jfiles = [s[1] for s in specs_1leaf] + ["LP_9893763499.json"]
    in_sha = hashlib.sha256("".join(emit.sha256_file(CERTS_DIR / jf) for jf in jfiles).encode()).hexdigest()
    hdr = emit.make_header(GENERATOR_ID, in_sha, note="Wave D4 poly: ALL 8 LP polynomial whales (45 BernPoly leaves, incl. LP_9893763499 8608->38 L!)")

    # 1. LpPolyCore.lean (7 single-leaf certs + LP989 defs & hdegs)
    core_lines = [
        hdr.rstrip("\n"),
        f"/- {PKG}.LpPolyCore — Zero-Mathlib BernPoly certs for 7 single-leaf LP whales + LP9893763499 base defs. -/",
        "import Kepler.Nli.Tier1Diet.BernPolyHelpersCore",
        "",
        f"namespace {PKG}.LpPolyCore",
        "",
        "open Kepler.Nli.T11Direct.BernBoxCore",
        "open Kepler.Nli.Tier1Diet.BernPolyHelpersCore",
        "",
        "set_option autoImplicit false",
        "set_option linter.unusedVariables false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "",
    ]
    meta = {}
    for cid, jf, lo, hi, pspecs, st, post in specs_1leaf:
        tr = {"kind": "leaf", "idx": 0, "weights": [1]} if cid == "LP2570626711" else load_tree_from_json(jf)
        meta[cid] = emit_core_entry(core_lines, cid, lo, hi, pspecs, tr)
    meta["LP9893763499"] = emit_core_entry(
        core_lines, "LP9893763499", lo989, hi989,
        [("TAN_GT", F(39609, 100)), ("D234_SUB_K", F(98))],
        tree989, emit_check=False,
    )
    core_lines.append(f"end {PKG}.LpPolyCore\n")
    emit.write_lean_file(OUT_SRC / "LpPolyCore.lean", "\n".join(core_lines), forbid_heavy_imports=True)

    # 2. Stage C5: single 4D reduced LP_9893763499 shard (replaces 8 6D shards Lp989Shard00..07)
    certs_t1 = WORK_ROOT / "lean/Kepler/Nli/Certs/Tier1Diet"
    lp_core_path = certs_t1 / "LpPolyCore.lean"
    lp989_sha = emit.sha256_file(lp_core_path) if lp_core_path.is_file() else in_sha
    shard_mods = [emit_lp989_4d_shard(certs_t1, tree989, lp989_sha)]
    print(f"Emitted 4D Lp989Shard00.lean (Stage C5) into {certs_t1}")
    return shard_mods

    # 3. LpPolyClose.lean
    sh_imps = "\n".join(f"import {PKG}.{s}" for s in shard_mods)
    close_lines = [
        hdr.rstrip("\n"),
        f"/- {PKG}.LpPolyClose — Exact-type drop-in replacements for ALL 8 LP polynomial whales. -/",
        f"import {PKG}.LpPolyCore",
        sh_imps,
        f"import {PKG}.BernPolyHelpersSound",
        "import Kepler.Assembly.LpIneqProps",
        "",
        f"namespace {PKG}.LpPolyClose",
        "",
        "open Kepler.Text",
        "open Kepler.Assembly",
        "open Kepler.Nli.T11Direct.BernBoxCore",
        "open Kepler.Nli.T11Direct.BernBoxSound",
        f"open {PKG}.BernPolyHelpersCore",
        f"open {PKG}.BernPolyHelpersSound",
        f"open {PKG}.LpPolyCore",
        "",
        "set_option autoImplicit false",
        "set_option linter.unusedSimpArgs false",
        "set_option linter.unusedVariables false",
        "set_option maxHeartbeats 2000000",
        "",
        "private theorem checkBoxTree_split_eq {n : Nat} {ps : List (Poly n)} {degs : List (Fin n → Nat)}",
        "    {b bL bR : Fin n → Nat × Nat} {ax : Fin n} {l r : BernTree n}",
        "    (hL : boxLeft b ax = bL) (hR : boxRight b ax = bR)",
        "    (hl : checkBoxTree ps degs bL l = true) (hr : checkBoxTree ps degs bR r = true) :",
        "    checkBoxTree ps degs b (.split ax l r) = true := by",
        "  simp only [checkBoxTree, Bool.and_eq_true, hL, hR]; exact ⟨hl, hr⟩",
        "",
        f"noncomputable def tree_LP989_glue : BernTree 6 := {tree_989_glue}",
        "",
        "theorem hcert_LP9893763499 : checkBoxTree ps_LP9893763499 degs_LP9893763499 (unitBox 6) tree_LP989_glue = true := by",
        "  have hu : unitBox 6 = fin6 (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) (0, 1) := by funext i; fin_cases i <;> rfl",
        "  rw [hu]; exact",
        f"  {proof_989}",
        "",
    ]

    def eval_lp_blk(pn: str, eq_hyps: list[str], rhs: str, scale_expr: str, indent: str = "  ") -> list[str]:
        eq_s = (", " + ", ".join(eq_hyps)) if eq_hyps else ""
        return [
            f"{indent}have heval : evalPoly {pn} t = ({scale_expr} : ℝ) * ({rhs}) := by",
            f"{indent}  simp only [{pn}, c_evalPoly_add, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_neg, c_evalPoly_const, c_evalPoly_pSq, c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX4, t, deltaY, delta4Y, yOfX, deltaX, deltaX4, delta234X, x1DeltaY, x1DeltaX, delta4SquaredY, delta4SquaredX, h0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val{eq_s}]",
            f"{indent}  norm_num; ring",
            f"{indent}rw [heval] at hpos",
            f"{indent}have hsc : (0 : ℝ) < ({scale_expr} : ℝ) := by positivity",
            f"{indent}nlinarith",
        ]

    all_lp = specs_1leaf + [("LP9893763499", "LP_9893763499.json", lo989, hi989, [], "lpIneqStatement_113", "tan39609_d234gt98")]
    for cid, jf, lo, hi, pspecs, st, post in all_lp:
        m = meta[cid]
        D, active, n = m["D"], m["active"], m["n"]
        eqs = [f"hx{i+1}" for i in range(6) if lo[i] == hi[i]]
        close_lines.append(f"theorem {cid}_proved : {st} := by")
        close_lines.append("  intro y1 y2 y3 y4 y5 y6 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h4l, h4h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩")
        close_lines.extend(emit_t_setup(lo, hi, active))
        if post == "dih_gt_115":
            close_lines.append(f"  have htan : delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 < (799 / 4000 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by")
            close_lines.append(f"    obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_{cid} degs_{cid} tree_{cid} hdegs_{cid} hcert_{cid} t ht")
            close_lines.append(f"    simp only [ps_{cid}, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp")
            close_lines.extend(eval_lp_blk(f"p_{cid}_0", eqs, "(799 / 4000 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) - delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6", f"4000 * {D}^4", "    "))
            close_lines.append("  exact dihY_gt_of_tan2_lt (c := 799 / 4000) (q := 223467 / 500000) (by linarith) (by norm_num) htan (by norm_num) (by norm_num) (by have := Real.pi_gt_d20; linarith)")
            close_lines.append("")
            continue
        tname = "tree_LP989_glue" if cid == "LP9893763499" else f"tree_{cid}"
        close_lines.append(f"  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_{cid} degs_{cid} {tname} hdegs_{cid} hcert_{cid} t ht")
        close_lines.append(f"  simp only [ps_{cid}, List.mem_cons, List.not_mem_nil, or_false] at hp")
        if post == "tan38":
            close_lines.append("  subst hp")
            close_lines.extend(eval_lp_blk(f"p_{cid}_0", eqs, "(38.0 : ℝ) * delta4SquaredY y1 y2 y3 y4 y5 y6 - 4 * x1DeltaY y1 y2 y3 y4 y5 y6", f"{D}^4"))
        elif post == "tan3418_dlt":
            close_lines.append("  rcases hp with rfl | rfl")
            close_lines.append("  · left")
            close_lines.extend(eval_lp_blk(f"p_{cid}_0", eqs, "(3.418 : ℝ) * delta4SquaredY y1 y2 y3 y4 y5 y6 - 4 * x1DeltaY y1 y2 y3 y4 y5 y6", f"500 * {D}^4", "    "))
            close_lines.append("  · right")
            close_lines.extend(eval_lp_blk(f"p_{cid}_1", eqs, "-(deltaY y1 y2 y3 y4 y5 y6)", f"{D}^3", "    "))
        elif post == "dgt_d234lt98":
            close_lines.append("  rcases hp with rfl | rfl")
            close_lines.append("  · left")
            close_lines.extend(eval_lp_blk(f"p_{cid}_0", eqs, "deltaY y1 y2 y3 y4 y5 y6", f"{D}^3", "    "))
            close_lines.append("  · right")
            close_lines.extend(eval_lp_blk(f"p_{cid}_1", eqs, "98 - yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) y1 y2 y3 y4 y5 y6", f"{D}^3", "    "))
        elif post == "d234gt98_d4lt":
            close_lines.append("  rcases hp with rfl | rfl")
            close_lines.append("  · left")
            close_lines.extend(eval_lp_blk(f"p_{cid}_0", eqs, "yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) y1 y2 y3 y4 y5 y6 - 98", f"{D}^3", "    "))
            close_lines.append("  · right")
            close_lines.extend(eval_lp_blk(f"p_{cid}_1", eqs, "-(delta4Y y1 y2 y3 y4 y5 y6)", f"{D}^2", "    "))
        elif post == "tan39609_dlt":
            close_lines.append("  rcases hp with rfl | rfl")
            close_lines.append("  · left")
            close_lines.extend(eval_lp_blk(f"p_{cid}_0", eqs, "(396.09 : ℝ) * delta4SquaredY y1 y2 y3 y4 y5 y6 - 4 * x1DeltaY y1 y2 y3 y4 y5 y6", f"100 * {D}^4", "    "))
            close_lines.append("  · right")
            close_lines.extend(eval_lp_blk(f"p_{cid}_1", eqs, "-(deltaY y1 y2 y3 y4 y5 y6)", f"{D}^3", "    "))
        elif post == "dlt":
            close_lines.append("  subst hp")
            close_lines.extend(eval_lp_blk(f"p_{cid}_0", eqs, "-(deltaY y1 y2 y3 y4 y5 y6)", f"{D}^3"))
        elif post == "tan39609_d234gt98":
            close_lines.append("  rcases hp with rfl | rfl")
            close_lines.append("  · left")
            close_lines.extend(eval_lp_blk(f"p_{cid}_0", eqs, "(396.09 : ℝ) * delta4SquaredY y1 y2 y3 y4 y5 y6 - 4 * x1DeltaY y1 y2 y3 y4 y5 y6", f"100 * {D}^4", "    "))
            close_lines.append("  · right")
            close_lines.extend(eval_lp_blk(f"p_{cid}_1", eqs, "yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) y1 y2 y3 y4 y5 y6 - 98", f"{D}^3", "    "))
        close_lines.append("")

    close_lines.append(f"end {PKG}.LpPolyClose\n")
    emit.write_lean_file(OUT_SRC / "LpPolyClose.lean", "\n".join(close_lines), forbid_heavy_imports=False)
    print(f"Emitted Wave D4 poly: LpPolyCore.lean + {len(shard_mods)} LP989 shards ({shard_mods}) + LpPolyClose.lean")


def build_wave_d4_lp989_only():
    """Emit ONLY the manifest-tracked 4D reduced `Lp989Shard00.lean` shard (no stale pre-5-pillar outputs)."""
    tree989 = load_tree_from_json("LP_9893763499.json")
    certs_t1 = OUT_SRC
    lp_core_path = certs_t1 / "LpPolyCore.lean"
    in_sha = emit.sha256_file(CERTS_DIR / "LP_9893763499.json")
    lp989_sha = emit.sha256_file(lp_core_path) if lp_core_path.is_file() else in_sha
    shard_mods = [emit_lp989_4d_shard(certs_t1, tree989, lp989_sha)]
    print(f"Emitted 4D Lp989Shard00.lean (Stage C5) into {certs_t1}")
    return shard_mods


if __name__ == "__main__":
    build_wave_d4_lp989_only()
