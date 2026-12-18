#!/usr/bin/env python3
"""Generator & exact-Fraction auditor for lane `slim-certp-certd-w1` (Direction 3A).

Replaces 5 giant 1st-gen Bernstein-peel files (91,183 lines / 941 MiB .olean):
  1. lean/Kepler/Interval/Cases/CQITNPEAx3725403817/CertP.lean  (26,778 L, 668 MiB)
  2. lean/Kepler/Interval/Cases/CQITNPEAx3725403817/CertD.lean  (16,094 L,  96 MiB)
  3. lean/Kepler/Interval/Cases/CFWGKMBZ/CertD.lean             (16,104 L,  78 MiB)
  4. lean/Kepler/Interval/Cases/C4717061266/CertD.lean          (16,103 L,  63 MiB)
  5. lean/Kepler/Interval/Cases/C2125338128M/CertD.lean         (16,104 L,  36 MiB)

With 2 compact Golden-4-Stack modules (~350 lines total, ~2 MiB .olean):
  1. lean/Kepler/Nli/Slim/DeltaXCorners.lean  (64-corner integer concavity for all 4 CertD)
  2. lean/Kepler/Nli/Slim/QitnpeaCertP.lean   (0-leaf 6D BernPoly for CertP)

Zero new axiom / sorry / admit / native_decide; Standard Three only.
"""

from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "codegen"))
from lib.emit import make_header, sha256_bytes, write_lean_file, check_git_policy


def deltaX_frac(x1, x2, x3, x4, x5, x6):
    return (
        x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6)
        + x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6)
        + x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6)
        - x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6
    )


# Exact specifications matching the 5 target theorems verbatim.
CERT_D_SPECS = [
    {
        "name": "cqitnpea_certD_pos",
        "orig": "Kepler.Interval.Cases.CQITNPEAx3725403817.CertD.certD_pos",
        "D": 1,
        "outer": [(5, 8), (4, 7), (4, 7), (4, 5), (4, 7), (4, 7)],
        "exact_box": [
            (Fraction(6640827863443062129, 1152921504606846976), Fraction(506330024781651849, 72057594037927936)),
            (Fraction(4), Fraction(7793749374492360049, 1152921504606846976)),
            (Fraction(4), Fraction(7793749374492360049, 1152921504606846976)),
            (Fraction(4), Fraction(5084383838022024561, 1152921504606846976)),
            (Fraction(4), Fraction(7793749374492360049, 1152921504606846976)),
            (Fraction(4), Fraction(7793749374492360049, 1152921504606846976)),
        ],
    },
    {
        "name": "cfwgkmbz_certD_pos",
        "orig": "Kepler.Interval.Cases.CFWGKMBZ.CertD.certD_pos",
        "D": 4,
        "outer": [(23, 29), (16, 33), (16, 33), (16, 33), (16, 33), (16, 33)],
        "exact_box": [
            (Fraction(6640827863443062129, 1152921504606846976), Fraction(506330024781651849, 72057594037927936)),
            (Fraction(4), Fraction(576460752312515625, 72057594037927936)),
            (Fraction(4), Fraction(576460752312515625, 72057594037927936)),
            (Fraction(4), Fraction(576460752312515625, 72057594037927936)),
            (Fraction(4), Fraction(576460752312515625, 72057594037927936)),
            (Fraction(4), Fraction(576460752312515625, 72057594037927936)),
        ],
    },
    {
        "name": "c2125338128m_certD_pos",
        "orig": "Kepler.Interval.Cases.C2125338128M.CertD.certD_pos",
        "D": 4,
        "outer": [(16, 26), (16, 26), (16, 26), (16, 26), (16, 26), (16, 37)],
        "exact_box": [
            (Fraction(4), Fraction(213084065, 33554432)),
            (Fraction(4), Fraction(213084065, 33554432)),
            (Fraction(4), Fraction(213084065, 33554432)),
            (Fraction(4), Fraction(213084065, 33554432)),
            (Fraction(4), Fraction(213084065, 33554432)),
            (Fraction(4), Fraction(2432052075, 268435456)),
        ],
    },
    {
        "name": "c4717061266_certD_pos",
        "orig": "Kepler.Interval.Cases.C4717061266.CertD.certD_pos",
        "D": 1,
        "outer": [(4, 7), (4, 7), (4, 7), (4, 7), (4, 7), (4, 7)],
        "exact_box": [
            (Fraction(4), Fraction(7321512725669383609, 1152921504606846976)),
            (Fraction(4), Fraction(7321512725669383609, 1152921504606846976)),
            (Fraction(4), Fraction(7321512725669383609, 1152921504606846976)),
            (Fraction(4), Fraction(7321512725669383609, 1152921504606846976)),
            (Fraction(4), Fraction(7321512725669383609, 1152921504606846976)),
            (Fraction(4), Fraction(7321512725669383609, 1152921504606846976)),
        ],
    },
]

CERT_P_SPEC = {
    "D": 100,
    "c_den": 1250,
    "bad_c_den": 100,
    "outer": [(575, 703), (400, 677), (400, 677), (400, 442), (400, 677), (400, 677)],
    "exact_box": CERT_D_SPECS[0]["exact_box"],
    "t1_sq_4": Fraction(4 * 115 * 115, 8192 * 8192),
}


def audit_specs() -> str:
    """Exact Fraction audit of every containment and positivity claim."""
    for sp in CERT_D_SPECS:
        D = sp["D"]
        outer_q = [(Fraction(lo, D), Fraction(hi, D)) for lo, hi in sp["outer"]]
        for (olo, ohi), (elo, ehi) in zip(outer_q, sp["exact_box"]):
            assert olo > 0 and olo <= elo and ehi <= ohi, f"Containment fail in {sp['name']}"
        mn = min(deltaX_frac(*pt) for pt in itertools.product(*sp["outer"]))
        assert mn > 0, f"Corner min <= 0 in {sp['name']}: {mn}"
        print(f"[AUDIT OK] {sp['name']}: D={D}, min integer deltaXZ = {mn} > 0")

    # Negative control for DeltaXCorners
    neg_box = [(4, 7), (4, 7), (4, 7), (4, 7), (4, 7), (4, 30)]
    neg_mn = min(deltaX_frac(*pt) for pt in itertools.product(*neg_box))
    assert neg_mn <= 0, f"Negative control failed to be non-positive: {neg_mn}"
    print(f"[AUDIT OK] neg_ctrl_deltaXZ: min integer deltaXZ = {neg_mn} <= 0")

    # CertP containment + constant bound
    D = CERT_P_SPEC["D"]
    for (lo, hi), (elo, ehi) in zip(CERT_P_SPEC["outer"], CERT_P_SPEC["exact_box"]):
        assert Fraction(lo, D) <= elo and ehi <= Fraction(hi, D)
    assert CERT_P_SPEC["t1_sq_4"] <= Fraction(1, CERT_P_SPEC["c_den"])
    print(f"[AUDIT OK] CertP outer box & constant 4*(115/8192)^2 <= 1/{CERT_P_SPEC['c_den']}")

    payload = json.dumps(
        {
            "certD": [
                {"name": s["name"], "D": s["D"], "outer": s["outer"]}
                for s in CERT_D_SPECS
            ],
            "certP": {
                "D": CERT_P_SPEC["D"],
                "c_den": CERT_P_SPEC["c_den"],
                "bad_c_den": CERT_P_SPEC["bad_c_den"],
                "outer": CERT_P_SPEC["outer"],
            },
        },
        sort_keys=True,
    ).encode("utf-8")
    return sha256_bytes(payload)


def fmt_frac_lean(f: Fraction) -> str:
    if f.denominator == 1:
        return f"({f.numerator}:ℝ)"
    return f"(({f.numerator}/{f.denominator}:ℝ))"


def render_delta_x_corners(input_sha: str) -> str:
    hdr = make_header(
        "codegen/slim_certp_certd/gen_slim_certp_certd.py",
        input_sha,
        "Compact 64-corner integer concavity replacement for 4 legacy CertD.lean files",
    )
    body = f"""{hdr}/-
Kepler.Nli.Slim.DeltaXCorners — lane `slim-certp-certd-w1` (Direction 3A).

Replaces four legacy 16,100-line / 273 MiB `.olean` Bernstein-peel `CertD.lean`
files (`CQITNPEAx3725403817`, `CFWGKMBZ`, `C2125338128M`, `C4717061266`) by
coordinate-wise concavity of `deltaX` on the positive orthant:
for every `x_i ∈ [l_i, h_i]` (`l_i ≥ 0`), `deltaX` is concave quadratic in each
coordinate (`coeff(x_i^2) = -x_(i±3) ≤ 0`), so strict positivity at all 64
integer-scaled box corners (checked by a single kernel `by decide` on `ℤ`)
implies `0 < deltaX x1 x2 x3 x4 x5 x6` on the entire box.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Text.SphereKit

set_option autoImplicit false

namespace Kepler.Nli.Slim.DeltaXCorners

open Kepler.Text

/-! ## 1. Integer mirror of `deltaX` and 64-corner kernel checker -/

/-- Exact integer mirror of `Kepler.Text.deltaX`. -/
def deltaXZ (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

/-- Homogeneity of degree 3: `deltaX (x_i / D) = deltaXZ x_i / D^3`. -/
theorem deltaX_div_eq_deltaXZ (x1 x2 x3 x4 x5 x6 : ℤ) (D : ℝ) (hD : D ≠ 0) :
    deltaX ((x1 : ℝ) / D) ((x2 : ℝ) / D) ((x3 : ℝ) / D)
      ((x4 : ℝ) / D) ((x5 : ℝ) / D) ((x6 : ℝ) / D) =
      (deltaXZ x1 x2 x3 x4 x5 x6 : ℝ) / D ^ 3 := by
  unfold deltaX deltaXZ
  push_cast
  field_simp [hD]

/-- Kernel-decidable 64-corner positivity check for `deltaXZ` on an integer box. -/
def allCornersDeltaXZ (l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) : Bool :=
  [false, true].all fun b1 =>
  [false, true].all fun b2 =>
  [false, true].all fun b3 =>
  [false, true].all fun b4 =>
  [false, true].all fun b5 =>
  [false, true].all fun b6 =>
    decide (0 < deltaXZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                        (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6))

private theorem all_bool_true {{p : Bool → Bool}} (h : [false, true].all p = true) (b : Bool) :
    p b = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private theorem deltaXZ_pos_of_allCorners {{l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ}}
    (h : allCornersDeltaXZ l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    (b1 b2 b3 b4 b5 b6 : Bool) :
    0 < deltaXZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) := by
  have h1 := all_bool_true h b1
  have h2 := all_bool_true h1 b2
  have h3 := all_bool_true h2 b3
  have h4 := all_bool_true h3 b4
  have h5 := all_bool_true h4 b5
  have h6 := all_bool_true h5 b6
  exact of_decide_eq_true h6

/-! ## 2. Coordinate-wise concavity of `deltaX` -/

private theorem quad_pos_of_endpoints {{a b c u v t : ℝ}} (ha : a ≤ 0)
    (hut : u ≤ t) (htv : t ≤ v)
    (hu : 0 < a * u ^ 2 + b * u + c) (hv : 0 < a * v ^ 2 + b * v + c) :
    0 < a * t ^ 2 + b * t + c := by
  rcases eq_or_lt_of_le (le_trans hut htv) with huv | huv
  · have htu : t = u := by linarith
    rw [htu]
    exact hu
  · have hvu : 0 < v - u := sub_pos.mpr huv
    have hid : (v - u) * (a * t ^ 2 + b * t + c) =
        (v - t) * (a * u ^ 2 + b * u + c) + (t - u) * (a * v ^ 2 + b * v + c) +
        (-a) * (v - u) * ((t - u) * (v - t)) := by ring
    have hprod : 0 ≤ (t - u) * (v - t) := mul_nonneg (by linarith) (by linarith)
    have hconc : 0 ≤ (-a) * (v - u) * ((t - u) * (v - t)) :=
      mul_nonneg (mul_nonneg (by linarith) hvu.le) hprod
    have hlin : 0 < (v - t) * (a * u ^ 2 + b * u + c) + (t - u) * (a * v ^ 2 + b * v + c) := by
      rcases eq_or_lt_of_le hut with rfl | hlt
      · nlinarith
      · have h3 : 0 < (t - u) * (a * v ^ 2 + b * v + c) := mul_pos (sub_pos.mpr hlt) hv
        have h4 : 0 ≤ (v - t) * (a * u ^ 2 + b * u + c) := mul_nonneg (by linarith) hu.le
        linarith
    nlinarith

private theorem deltaX_step1 {{x1 x2 x3 x4 x5 x6 l1 h1 : ℝ}}
    (hx4 : 0 ≤ x4) (hl : l1 ≤ x1) (hh : x1 ≤ h1)
    (hlo : 0 < deltaX l1 x2 x3 x4 x5 x6) (hhi : 0 < deltaX h1 x2 x3 x4 x5 x6) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ s : ℝ, deltaX s x2 x3 x4 x5 x6 =
      (-x4) * s ^ 2 +
      (x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * s +
      (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6) -
        x2 * x3 * x4 - x4 * x5 * x6) := fun s => by unfold deltaX; ring
  rw [heq x1]; rw [heq l1] at hlo; rw [heq h1] at hhi
  exact quad_pos_of_endpoints (by linarith) hl hh hlo hhi

private theorem deltaX_step2 {{x1 x2 x3 x4 x5 x6 l2 h2 : ℝ}}
    (hx5 : 0 ≤ x5) (hl : l2 ≤ x2) (hh : x2 ≤ h2)
    (hlo : 0 < deltaX x1 l2 x3 x4 x5 x6) (hhi : 0 < deltaX x1 h2 x3 x4 x5 x6) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ s : ℝ, deltaX x1 s x3 x4 x5 x6 =
      (-x5) * s ^ 2 +
      (x5 * (x1 + x3 + x4 - x5 + x6) + x1 * x4 + x3 * x6 - x3 * x4 - x1 * x6) * s +
      (x1 * x4 * (-x1 + x3 - x4 + x5 + x6) + x3 * x6 * (x1 - x3 + x4 + x5 - x6) -
        x1 * x3 * x5 - x4 * x5 * x6) := fun s => by unfold deltaX; ring
  rw [heq x2]; rw [heq l2] at hlo; rw [heq h2] at hhi
  exact quad_pos_of_endpoints (by linarith) hl hh hlo hhi

private theorem deltaX_step3 {{x1 x2 x3 x4 x5 x6 l3 h3 : ℝ}}
    (hx6 : 0 ≤ x6) (hl : l3 ≤ x3) (hh : x3 ≤ h3)
    (hlo : 0 < deltaX x1 x2 l3 x4 x5 x6) (hhi : 0 < deltaX x1 x2 h3 x4 x5 x6) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ s : ℝ, deltaX x1 x2 s x4 x5 x6 =
      (-x6) * s ^ 2 +
      (x6 * (x1 + x2 + x4 + x5 - x6) + x1 * x4 + x2 * x5 - x2 * x4 - x1 * x5) * s +
      (x1 * x4 * (-x1 + x2 - x4 + x5 + x6) + x2 * x5 * (x1 - x2 + x4 - x5 + x6) -
        x1 * x2 * x6 - x4 * x5 * x6) := fun s => by unfold deltaX; ring
  rw [heq x3]; rw [heq l3] at hlo; rw [heq h3] at hhi
  exact quad_pos_of_endpoints (by linarith) hl hh hlo hhi

private theorem deltaX_step4 {{x1 x2 x3 x4 x5 x6 l4 h4 : ℝ}}
    (hx1 : 0 ≤ x1) (hl : l4 ≤ x4) (hh : x4 ≤ h4)
    (hlo : 0 < deltaX x1 x2 x3 l4 x5 x6) (hhi : 0 < deltaX x1 x2 x3 h4 x5 x6) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ s : ℝ, deltaX x1 x2 x3 s x5 x6 =
      (-x1) * s ^ 2 +
      (x1 * (-x1 + x2 + x3 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6) * s +
      (x2 * x5 * (x1 - x2 + x3 - x5 + x6) + x3 * x6 * (x1 + x2 - x3 + x5 - x6) -
        x1 * x3 * x5 - x1 * x2 * x6) := fun s => by unfold deltaX; ring
  rw [heq x4]; rw [heq l4] at hlo; rw [heq h4] at hhi
  exact quad_pos_of_endpoints (by linarith) hl hh hlo hhi

private theorem deltaX_step5 {{x1 x2 x3 x4 x5 x6 l5 h5 : ℝ}}
    (hx2 : 0 ≤ x2) (hl : l5 ≤ x5) (hh : x5 ≤ h5)
    (hlo : 0 < deltaX x1 x2 x3 x4 l5 x6) (hhi : 0 < deltaX x1 x2 x3 x4 h5 x6) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ s : ℝ, deltaX x1 x2 x3 x4 s x6 =
      (-x2) * s ^ 2 +
      (x2 * (x1 - x2 + x3 + x4 + x6) + x1 * x4 + x3 * x6 - x1 * x3 - x4 * x6) * s +
      (x1 * x4 * (-x1 + x2 + x3 - x4 + x6) + x3 * x6 * (x1 + x2 - x3 + x4 - x6) -
        x2 * x3 * x4 - x1 * x2 * x6) := fun s => by unfold deltaX; ring
  rw [heq x5]; rw [heq l5] at hlo; rw [heq h5] at hhi
  exact quad_pos_of_endpoints (by linarith) hl hh hlo hhi

private theorem deltaX_step6 {{x1 x2 x3 x4 x5 x6 l6 h6 : ℝ}}
    (hx3 : 0 ≤ x3) (hl : l6 ≤ x6) (hh : x6 ≤ h6)
    (hlo : 0 < deltaX x1 x2 x3 x4 x5 l6) (hhi : 0 < deltaX x1 x2 x3 x4 x5 h6) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have heq : ∀ s : ℝ, deltaX x1 x2 x3 x4 x5 s =
      (-x3) * s ^ 2 +
      (x3 * (x1 + x2 - x3 + x4 + x5) + x1 * x4 + x2 * x5 - x1 * x2 - x4 * x5) * s +
      (x1 * x4 * (-x1 + x2 + x3 - x4 + x5) + x2 * x5 * (x1 - x2 + x3 + x4 - x5) -
        x2 * x3 * x4 - x1 * x3 * x5) := fun s => by unfold deltaX; ring
  rw [heq x6]; rw [heq l6] at hlo; rw [heq h6] at hhi
  exact quad_pos_of_endpoints (by linarith) hl hh hlo hhi

/-- Master 64-corner positivity theorem for `deltaX` on any nonnegative real box. -/
theorem deltaX_pos_of_corners6
    {{l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 x1 x2 x3 x4 x5 x6 : ℝ}}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (hx1 : l1 ≤ x1 ∧ x1 ≤ h1) (hx2 : l2 ≤ x2 ∧ x2 ≤ h2) (hx3 : l3 ≤ x3 ∧ x3 ≤ h3)
    (hx4 : l4 ≤ x4 ∧ x4 ≤ h4) (hx5 : l5 ≤ x5 ∧ x5 ≤ h5) (hx6 : l6 ≤ x6 ∧ x6 ≤ h6)
    (hcorners : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      0 < deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                 (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6)) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hh1 : 0 ≤ h1 := le_trans hl1 (le_trans hx1.1 hx1.2)
  have hh2 : 0 ≤ h2 := le_trans hl2 (le_trans hx2.1 hx2.2)
  have hh3 : 0 ≤ h3 := le_trans hl3 (le_trans hx3.1 hx3.2)
  have hb1 : ∀ b1 : Bool, 0 ≤ cond b1 h1 l1 := fun b1 => by cases b1 <;> assumption
  have hb2 : ∀ b2 : Bool, 0 ≤ cond b2 h2 l2 := fun b2 => by cases b2 <;> assumption
  have hb3 : ∀ b3 : Bool, 0 ≤ cond b3 h3 l3 := fun b3 => by cases b3 <;> assumption
  have hstep6 : ∀ b1 b2 b3 b4 b5 : Bool,
      0 < deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                 (cond b4 h4 l4) (cond b5 h5 l5) x6 := fun b1 b2 b3 b4 b5 =>
    deltaX_step6 (hb3 b3) hx6.1 hx6.2
      (hcorners b1 b2 b3 b4 b5 false) (hcorners b1 b2 b3 b4 b5 true)
  have hstep5 : ∀ b1 b2 b3 b4 : Bool,
      0 < deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                 (cond b4 h4 l4) x5 x6 := fun b1 b2 b3 b4 =>
    deltaX_step5 (hb2 b2) hx5.1 hx5.2
      (hstep6 b1 b2 b3 b4 false) (hstep6 b1 b2 b3 b4 true)
  have hstep4 : ∀ b1 b2 b3 : Bool,
      0 < deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                 x4 x5 x6 := fun b1 b2 b3 =>
    deltaX_step4 (hb1 b1) hx4.1 hx4.2
      (hstep5 b1 b2 b3 false) (hstep5 b1 b2 b3 true)
  have hstep3 : ∀ b1 b2 : Bool,
      0 < deltaX (cond b1 h1 l1) (cond b2 h2 l2) x3 x4 x5 x6 := fun b1 b2 =>
    deltaX_step3 (le_trans hl6 hx6.1) hx3.1 hx3.2
      (hstep4 b1 b2 false) (hstep4 b1 b2 true)
  have hstep2 : ∀ b1 : Bool,
      0 < deltaX (cond b1 h1 l1) x2 x3 x4 x5 x6 := fun b1 =>
    deltaX_step2 (le_trans hl5 hx5.1) hx2.1 hx2.2
      (hstep3 b1 false) (hstep3 b1 true)
  exact deltaX_step1 (le_trans hl4 hx4.1) hx1.1 hx1.2 (hstep2 false) (hstep2 true)

/-- Integer-scaled 64-corner positivity bridge: a single kernel `by decide`
check of `allCornersDeltaXZ` certifies `0 < deltaX` on the rational box
`[(l_i : ℝ) / D, (h_i : ℝ) / D]`. -/
theorem deltaX_pos_of_allCornersDeltaXZ
    (D l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    (hD : 0 < D)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (hcert : allCornersDeltaXZ l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {{x1 x2 x3 x4 x5 x6 : ℝ}}
    (hx1 : (l1 : ℝ) / (D : ℝ) ≤ x1 ∧ x1 ≤ (h1 : ℝ) / (D : ℝ))
    (hx2 : (l2 : ℝ) / (D : ℝ) ≤ x2 ∧ x2 ≤ (h2 : ℝ) / (D : ℝ))
    (hx3 : (l3 : ℝ) / (D : ℝ) ≤ x3 ∧ x3 ≤ (h3 : ℝ) / (D : ℝ))
    (hx4 : (l4 : ℝ) / (D : ℝ) ≤ x4 ∧ x4 ≤ (h4 : ℝ) / (D : ℝ))
    (hx5 : (l5 : ℝ) / (D : ℝ) ≤ x5 ∧ x5 ≤ (h5 : ℝ) / (D : ℝ))
    (hx6 : (l6 : ℝ) / (D : ℝ) ≤ x6 ∧ x6 ≤ (h6 : ℝ) / (D : ℝ)) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hDr : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDr
  refine deltaX_pos_of_corners6
    (div_nonneg (by exact_mod_cast hl1) hDr.le)
    (div_nonneg (by exact_mod_cast hl2) hDr.le)
    (div_nonneg (by exact_mod_cast hl3) hDr.le)
    (div_nonneg (by exact_mod_cast hl4) hDr.le)
    (div_nonneg (by exact_mod_cast hl5) hDr.le)
    (div_nonneg (by exact_mod_cast hl6) hDr.le)
    hx1 hx2 hx3 hx4 hx5 hx6 ?_
  intro b1 b2 b3 b4 b5 b6
  have hc : ∀ (b : Bool) (hi lo : ℤ),
      cond b ((hi : ℝ) / (D : ℝ)) ((lo : ℝ) / (D : ℝ)) = ((cond b hi lo : ℤ) : ℝ) / (D : ℝ) := by
    intro b hi lo; cases b <;> rfl
  rw [hc b1 h1 l1, hc b2 h2 l2, hc b3 h3 l3, hc b4 h4 l4, hc b5 h5 l5, hc b6 h6 l6]
  rw [deltaX_div_eq_deltaXZ _ _ _ _ _ _ (D : ℝ) hDne]
  have hz := deltaXZ_pos_of_allCorners hcert b1 b2 b3 b4 b5 b6
  exact div_pos (Int.cast_pos.mpr hz) (pow_pos hDr 3)

/-! ## 3. Kernel-checked negative control -/

/-- Negative control: degenerate box `[4, 7]^5 × [4, 30]` is rejected by the kernel checker. -/
theorem neg_ctrl_deltaXZ :
    allCornersDeltaXZ 4 7 4 7 4 7 4 7 4 7 4 30 = false := by
  decide

/-! ## 4. Drop-in replacements for all four legacy `CertD.certD_pos` theorems -/
"""

    for sp in CERT_D_SPECS:
        D = sp["D"]
        o = sp["outer"]
        eb = sp["exact_box"]
        args_sig = " ".join(
            f"(hx{i}l : {fmt_frac_lean(lo)} ≤ x{i}) (hx{i}h : x{i} ≤ {fmt_frac_lean(hi)})"
            for i, (lo, hi) in enumerate(eb, 1)
        )
        outer_args = " ".join(f"{lo} {hi}" for lo, hi in o)
        cert_name = f"{sp['name']}_cert"
        body += f"""
private theorem {cert_name} :
    allCornersDeltaXZ {outer_args} = true := by
  decide

/-- Drop-in replacement for `{sp['orig']}`. -/
theorem {sp['name']} (x1 x2 x3 x4 x5 x6 : ℝ)
    {args_sig} :
    (0:ℝ) < deltaX x1 x2 x3 x4 x5 x6 := by
  refine deltaX_pos_of_allCornersDeltaXZ {D} {outer_args}
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    {cert_name}
    ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
    ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
"""

    body += """
#print axioms neg_ctrl_deltaXZ
#print axioms cqitnpea_certD_pos
#print axioms cfwgkmbz_certD_pos
#print axioms c2125338128m_certD_pos
#print axioms c4717061266_certD_pos

end Kepler.Nli.Slim.DeltaXCorners
"""
    return body


def render_qitnpea_cert_p(input_sha: str) -> str:
    hdr = make_header(
        "codegen/slim_certp_certd/gen_slim_certp_certd.py",
        input_sha,
        "Compact 0-leaf 6D BernPoly replacement for CQITNPEAx3725403817/CertP.lean (26,778 L / 700 MB -> ~150 L)",
    )
    D = CERT_P_SPEC["D"]
    c_den = CERT_P_SPEC["c_den"]
    bad_c_den = CERT_P_SPEC["bad_c_den"]
    o = CERT_P_SPEC["outer"]
    eb = CERT_P_SPEC["exact_box"]
    args_sig = " ".join(
        f"(hx{i}l : {fmt_frac_lean(lo)} ≤ x{i}) (hx{i}h : x{i} ≤ {fmt_frac_lean(hi)})"
        for i, (lo, hi) in enumerate(eb, 1)
    )
    widths = [hi - lo for lo, hi in o]
    body = f"""{hdr}/-
Kepler.Nli.Slim.QitnpeaCertP — lane `slim-certp-certd-w1` (Direction 3A).

Drop-in replacement for the #1 giant legacy file
`Kepler/Interval/Cases/CQITNPEAx3725403817/CertP.lean` (26,778 lines, 668 MiB / 700.1 MB `.olean`).

Proof (0 subdivision leaves, 1 single kernel `by decide` via `BernPoly.lean`):
1. Outer integer-scaled box (`D = {D}`):
   `X1 = {o[0][0]} + {widths[0]}*t0` (`x1 ∈ [{o[0][0]}/{D}, {o[0][1]}/{D}]`),
   `X2, X3, X5, X6 = {o[1][0]} + {widths[1]}*t_i` (`x_i ∈ [{o[1][0]}/{D}, {o[1][1]}/{D}]`),
   `X4 = {o[3][0]} + {widths[3]}*t3` (`x4 ∈ [{o[3][0]}/{D}, {o[3][1]}/{D}]`).
2. `polyCertP := {c_den} * deltaX4(X)^2 - X1 * deltaX(X)` in `Poly 6` has all
   1,215 unnormalized Bernstein coefficients strictly positive (min = 5,011,279,260 > 0,
   max 56-bit integers), certified by a single kernel `by decide`.
3. Dividing by `{D}^4 * {c_den}` yields `deltaX4^2 - (1/{c_den}) * x1 * deltaX > 0`.
4. Combining with `0 < deltaX` (`DeltaXCorners.cqitnpea_certD_pos`), `0 < x1`,
   and `4 * (115/8192)^2 = 13225/16777216 ≤ 1/{c_den}` yields the exact `certP_pos` goal.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Text.SphereKit
import Kepler.Text.TaylorSecond.NLI6.BernPoly
import Kepler.Nli.Slim.DeltaXCorners

set_option autoImplicit false

namespace Kepler.Nli.Slim.QitnpeaCertP

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6.BernPoly

/-! ## 1. 6-variable polynomial builders in `Poly 6` -/

private def deltaXP6 (a1 a2 a3 a4 a5 a6 : Poly 6) : Poly 6 :=
  let t1 := pMul (pMul a1 a4) (pAdd (pNeg a1) (pAdd a2 (pAdd a3 (pAdd (pNeg a4) (pAdd a5 a6)))))
  let t2 := pMul (pMul a2 a5) (pAdd a1 (pAdd (pNeg a2) (pAdd a3 (pAdd a4 (pAdd (pNeg a5) a6)))))
  let t3 := pMul (pMul a3 a6) (pAdd a1 (pAdd a2 (pAdd (pNeg a3) (pAdd a4 (pAdd a5 (pNeg a6))))))
  pSub (pSub (pSub (pSub (pAdd t1 (pAdd t2 t3))
    (pMul (pMul a2 a3) a4)) (pMul (pMul a1 a3) a5)) (pMul (pMul a1 a2) a6)) (pMul (pMul a4 a5) a6)

private def deltaX4P6 (a1 a2 a3 a4 a5 a6 : Poly 6) : Poly 6 :=
  pAdd (pNeg (pMul a2 a3))
    (pAdd (pNeg (pMul a1 a4))
      (pAdd (pMul a2 a5)
        (pAdd (pMul a3 a6)
          (pAdd (pNeg (pMul a5 a6))
            (pMul a1 (pAdd (pNeg a1) (pAdd a2 (pAdd a3 (pAdd (pNeg a4) (pAdd a5 a6))))))))))

private theorem evalPoly_deltaXP6 (a1 a2 a3 a4 a5 a6 : Poly 6) (t : Fin 6 → ℝ) :
    evalPoly (deltaXP6 a1 a2 a3 a4 a5 a6) t =
      deltaX (evalPoly a1 t) (evalPoly a2 t) (evalPoly a3 t)
        (evalPoly a4 t) (evalPoly a5 t) (evalPoly a6 t) := by
  simp only [deltaXP6, deltaX, evalPoly_add, evalPoly_sub, evalPoly_neg, evalPoly_mul]
  ring

private theorem evalPoly_deltaX4P6 (a1 a2 a3 a4 a5 a6 : Poly 6) (t : Fin 6 → ℝ) :
    evalPoly (deltaX4P6 a1 a2 a3 a4 a5 a6) t =
      deltaX4 (evalPoly a1 t) (evalPoly a2 t) (evalPoly a3 t)
        (evalPoly a4 t) (evalPoly a5 t) (evalPoly a6 t) := by
  simp only [deltaX4P6, deltaX4, evalPoly_add, evalPoly_neg, evalPoly_mul]
  ring

private def linSlot6 (lo w : ℤ) (i : Fin 6) : Poly 6 :=
  pAdd (pConst lo) (pMul (pConst w) (pVar i))

/-- Scaled 6D polynomial `cDen * deltaX4(X)^2 - X1 * deltaX(X)` on the outer box
`X_i = {D} * x_i` (`x1 ∈ [{o[0][0]}/{D}, {o[0][1]}/{D}]`, `x2,x3,x5,x6 ∈ [4, {o[1][1]}/{D}]`, `x4 ∈ [4, {o[3][1]}/{D}]`). -/
private def mkPolyCertP (cDen : ℤ) : Poly 6 :=
  let x1 := linSlot6 {o[0][0]} {widths[0]} 0
  let x2 := linSlot6 {o[1][0]} {widths[1]} 1
  let x3 := linSlot6 {o[2][0]} {widths[2]} 2
  let x4 := linSlot6 {o[3][0]} {widths[3]} 3
  let x5 := linSlot6 {o[4][0]} {widths[4]} 4
  let x6 := linSlot6 {o[5][0]} {widths[5]} 5
  let d := deltaXP6 x1 x2 x3 x4 x5 x6
  let d4 := deltaX4P6 x1 x2 x3 x4 x5 x6
  pSub (pMul (pConst cDen) (pMul d4 d4)) (pMul x1 d)

/-! ## 2. Kernel-decided Bernstein certificate and negative control -/

/-- Positive certificate: all 1,215 unnormalized Bernstein coefficients of
`mkPolyCertP {c_den}` are strictly positive on `[0, 1]^6`. -/
private theorem polyCertP_bern_pos :
    allPos (polyToUB (pTrim (mkPolyCertP {c_den}))) = true := by
  decide

/-- Negative control: tighter threshold `c = 1/{bad_c_den}` is rejected by the kernel checker. -/
theorem neg_ctrl_certP :
    allPos (polyToUB (pTrim (mkPolyCertP {bad_c_den}))) = false := by
  decide

/-! ## 3. Drop-in replacement for `CQITNPEAx3725403817.CertP.certP_pos` -/

private theorem deltaX_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 3 * deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem deltaX4_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 2 * deltaX4 x1 x2 x3 x4 x5 x6 := by
  unfold deltaX4; ring

/-- Drop-in replacement for `Kepler.Interval.Cases.CQITNPEAx3725403817.CertP.certP_pos`. -/
theorem cqitnpea_certP_pos (x1 x2 x3 x4 x5 x6 : ℝ)
    {args_sig} :
    (0:ℝ) < (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 - 4 * (115/8192:ℝ) ^ 2 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
  have hD : (0:ℝ) < deltaX x1 x2 x3 x4 x5 x6 :=
    Kepler.Nli.Slim.DeltaXCorners.cqitnpea_certD_pos x1 x2 x3 x4 x5 x6
      hx1l hx1h hx2l hx2h hx3l hx3h hx4l hx4h hx5l hx5h hx6l hx6h
  have hx1_pos : (0:ℝ) < x1 := by linarith
  let t : Fin 6 → ℝ :=
    ![({D} * x1 - {o[0][0]}) / {widths[0]},
      ({D} * x2 - {o[1][0]}) / {widths[1]},
      ({D} * x3 - {o[2][0]}) / {widths[2]},
      ({D} * x4 - {o[3][0]}) / {widths[3]},
      ({D} * x5 - {o[4][0]}) / {widths[4]},
      ({D} * x6 - {o[5][0]}) / {widths[5]}]
  have htmem : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [hx1l, hx1h, hx2l, hx2h, hx3l, hx3h, hx4l, hx4h, hx5l, hx5h, hx6l, hx6h]
  have hpoly_pos : 0 < evalPoly (mkPolyCertP {c_den}) t :=
    evalPoly_pos_of_bern (mkPolyCertP {c_den}) t polyCertP_bern_pos htmem
  have hlin : ∀ (i : Fin 6) (lo w : ℤ) (v : ℝ), (w : ℝ) ≠ 0 →
      t i = ({D} * v - (lo : ℝ)) / (w : ℝ) →
      evalPoly (linSlot6 lo w i) t = {D} * v := by
    intro i lo w v hw hv
    simp only [linSlot6, evalPoly_add, evalPoly_const, evalPoly_mul, evalPoly_var, hv]
    rw [mul_div_cancel₀ _ hw]
    ring
  have he0 : evalPoly (linSlot6 {o[0][0]} {widths[0]} 0) t = {D} * x1 := hlin 0 {o[0][0]} {widths[0]} x1 (by norm_num) (by dsimp [t]; push_cast; rfl)
  have he1 : evalPoly (linSlot6 {o[1][0]} {widths[1]} 1) t = {D} * x2 := hlin 1 {o[1][0]} {widths[1]} x2 (by norm_num) (by dsimp [t]; push_cast; rfl)
  have he2 : evalPoly (linSlot6 {o[2][0]} {widths[2]} 2) t = {D} * x3 := hlin 2 {o[2][0]} {widths[2]} x3 (by norm_num) (by dsimp [t]; push_cast; rfl)
  have he3 : evalPoly (linSlot6 {o[3][0]} {widths[3]} 3) t = {D} * x4 := hlin 3 {o[3][0]} {widths[3]} x4 (by norm_num) (by dsimp [t]; push_cast; rfl)
  have he4 : evalPoly (linSlot6 {o[4][0]} {widths[4]} 4) t = {D} * x5 := hlin 4 {o[4][0]} {widths[4]} x5 (by norm_num) (by dsimp [t]; push_cast; rfl)
  have he5 : evalPoly (linSlot6 {o[5][0]} {widths[5]} 5) t = {D} * x6 := hlin 5 {o[5][0]} {widths[5]} x6 (by norm_num) (by dsimp [t]; push_cast; rfl)
  have heval : evalPoly (mkPolyCertP {c_den}) t =
      ({D} : ℝ) ^ 4 * ({c_den} * (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 - x1 * deltaX x1 x2 x3 x4 x5 x6) := by
    simp only [mkPolyCertP, evalPoly_sub, evalPoly_mul, evalPoly_const,
      evalPoly_deltaXP6, evalPoly_deltaX4P6, he0, he1, he2, he3, he4, he5,
      deltaX_scale, deltaX4_scale]
    push_cast
    ring
  rw [heval] at hpoly_pos
  have hscaled : (0:ℝ) < {c_den} * (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 - x1 * deltaX x1 x2 x3 x4 x5 x6 := by
    nlinarith [show (0 : ℝ) < ({D} : ℝ) ^ 4 by norm_num]
  have hconst : 4 * (115/8192:ℝ) ^ 2 ≤ (1 : ℝ) / {c_den} := by norm_num
  have hxd : (0:ℝ) < x1 * deltaX x1 x2 x3 x4 x5 x6 := mul_pos hx1_pos hD
  nlinarith

#print axioms neg_ctrl_certP
#print axioms cqitnpea_certP_pos

end Kepler.Nli.Slim.QitnpeaCertP
"""
    return body


def main() -> None:
    out_root = Path(sys.argv[1]) if len(sys.argv) > 1 else REPO_ROOT
    input_sha = audit_specs()

    p1 = out_root / "lean/Kepler/Nli/Slim/DeltaXCorners.lean"
    s1 = render_delta_x_corners(input_sha)
    h1 = write_lean_file(p1, s1, max_lines=2000, require_header=True)

    p2 = out_root / "lean/Kepler/Nli/Slim/QitnpeaCertP.lean"
    s2 = render_qitnpea_cert_p(input_sha)
    h2 = write_lean_file(p2, s2, max_lines=2000, require_header=True)

    n1 = s1.count("\n")
    n2 = s2.count("\n")
    policy = check_git_policy(2, n1 + n2)
    print(f"Wrote {p1} ({n1} lines, sha256={h1[:12]})")
    print(f"Wrote {p2} ({n2} lines, sha256={h2[:12]})")
    print(f"Total: 2 files, {n1 + n2} lines -> git policy: {policy}")


if __name__ == "__main__":
    main()
