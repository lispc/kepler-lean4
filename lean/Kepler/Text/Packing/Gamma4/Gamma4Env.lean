/-
Kepler.Text.Gamma4Env — two-sided box enclosures for the six `dihXf` slot
partials `g4dDihX1..6` (`D1..D6`) on the sharp `x`-box `[4,4.004001]^6`.

Each `D_s` is enclosed as a quotient `N_s / (A · U_s)`; the atom bounds on
`Δ₄,Δ₅,Δ₁,Δ₂,Δ₃,Δ₆,u₁₂₆,u₁₃₅,L` and on the radical `A = √(4x₁Δ)` live in
`Kepler.Text.Gamma4EnvAtoms` (imported here).  All enclosures are two-sided
(the `D1`/`D4` coefficients of the downstream monotonicity chain are
negative, so sign-only information is insufficient).  Widths: `D1` 2.0e-3,
`D2/D3/D5/D6` 8e-4, `D4` 8.4e-4 — the box-internal deviations are only
2.1e-4, so the enclosures carry a 10x margin.
-/
module

public import Kepler.Text.Packing.Gamma4.Gamma4EnvAtoms

@[expose] public section

namespace Kepler.Text

/-! ## Shared negative quotient helper -/

private theorem g4dDihX_neg_quot_bounds {x1 dx A ups : ℝ}
    (hx1 : 4 ≤ x1 ∧ x1 ≤ 4.004001)
    (hdx : 15.965 ≤ dx ∧ dx ≤ 16.07)
    (hups : 47.999 ≤ ups ∧ ups ≤ 48.1)
    (hA : 45.22 ≤ A ∧ A ≤ 45.38) :
    -0.0593 ≤ -2 * x1 * dx / (A * ups) ∧ -2 * x1 * dx / (A * ups) ≤ -0.0585 := by
  have hPlo : 8 * 15.965 ≤ 2 * x1 * dx :=
    mul_le_mul (by linarith [hx1.1]) hdx.1 (by norm_num) (by linarith [hx1.1])
  have hPhi : 2 * x1 * dx ≤ 2 * 4.004001 * 16.07 :=
    mul_le_mul (by linarith [hx1.2]) hdx.2 (by linarith [hdx.1]) (by norm_num)
  have hden_lo : 45.22 * 47.999 ≤ A * ups :=
    mul_le_mul hA.1 hups.1 (by norm_num) (by linarith [hA.1])
  have hden_hi : A * ups ≤ 45.38 * 48.1 :=
    mul_le_mul hA.2 hups.2 (by linarith [hups.1]) (by norm_num)
  have hpos : 0 < A * ups := mul_pos (by linarith [hA.1]) (by linarith [hups.1])
  have hneg : -2 * x1 * dx / (A * ups) = -(2 * x1 * dx / (A * ups)) := by ring
  rw [hneg]
  constructor
  · have h : 2 * x1 * dx / (A * ups) ≤ 0.0593 := by
      rw [div_le_iff₀ hpos]; linarith
    linarith
  · have h : 0.0585 ≤ 2 * x1 * dx / (A * ups) := by
      rw [le_div_iff₀ hpos]; linarith
    linarith

/-! ## The six `D` enclosures -/

/-- `D1 = ∂dihXf/∂x1 ∈ [0.0579, 0.0599]`. -/
theorem g4dDihX1_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    0.0579 ≤ g4dDihX1 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX1 x1 x2 x3 x4 x5 x6 ≤ 0.0599 := by
  obtain ⟨hD4lo, hD4hi⟩ := g4d_deltaX4_bounds hb
  obtain ⟨hD1lo, hD1hi⟩ := g4d_DX1_bounds hb
  obtain ⟨hΔlo, hΔhi⟩ := g4d_deltaX_bounds hb
  obtain ⟨hLlo, hLhi⟩ := g4d_Llin_bounds hb
  obtain ⟨hulo, huhi⟩ := g4d_u126_bounds hb
  obtain ⟨hvlo, hvhi⟩ := g4d_u135_bounds hb
  obtain ⟨hAlo, hAhi⟩ := g4d_A_bounds hb
  have hx1lo : (4 : ℝ) ≤ x1 := hb.1
  have hx1hi : x1 ≤ 4.004001 := hb.2.1
  have hp1_lo : 15.965 * 127.67 ≤ deltaX4 x1 x2 x3 x4 x5 x6 * deltaX x1 x2 x3 x4 x5 x6 :=
    mul_le_mul hD4lo hΔlo (by norm_num) (by linarith)
  have hp1_hi : deltaX4 x1 x2 x3 x4 x5 x6 * deltaX x1 x2 x3 x4 x5 x6 ≤ 16.07 * 128.71 :=
    mul_le_mul hD4hi hΔhi (by linarith) (by norm_num)
  have hp2_lo : 4 * (15.965 * 15.965) ≤
      x1 * (deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX1 x1 x2 x3 x4 x5 x6) :=
    mul_le_mul hx1lo (mul_le_mul hD4lo hD1lo (by norm_num) (by linarith)) (by norm_num) (by linarith)
  have hp2_hi : x1 * (deltaX4 x1 x2 x3 x4 x5 x6 * g4dDX1 x1 x2 x3 x4 x5 x6) ≤
      4.004001 * (16.07 * 16.07) :=
    mul_le_mul hx1hi (mul_le_mul hD4hi hD1hi (by linarith) (by norm_num)) (by positivity) (by norm_num)
  have hxd_lo : 4 * 127.67 ≤ x1 * deltaX x1 x2 x3 x4 x5 x6 :=
    mul_le_mul hx1lo hΔlo (by norm_num) (by linarith)
  have hxd_hi : x1 * deltaX x1 x2 x3 x4 x5 x6 ≤ 4.004001 * 128.71 :=
    mul_le_mul hx1hi hΔhi (by linarith) (by norm_num)
  have hL_abs : |(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6)| ≤ 0.017 := abs_le.mpr ⟨hLlo, hLhi⟩
  have hp3_abs : |x1 * deltaX x1 x2 x3 x4 x5 x6 * (-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6)| ≤
      4.004001 * 128.71 * 0.017 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul hxd_hi hL_abs (abs_nonneg _) (by norm_num)
  have hp3_b := abs_le.mp hp3_abs
  have hu_lo : 47.999 * 47.999 ≤ upsX x1 x2 x6 * upsX x1 x3 x5 :=
    mul_le_mul hulo hvlo (by norm_num) (by linarith)
  have hu_hi : upsX x1 x2 x6 * upsX x1 x3 x5 ≤ 48.1 * 48.1 :=
    mul_le_mul huhi hvhi (by linarith) (by norm_num)
  have hden_lo : 45.22 * (47.999 * 47.999) ≤
      Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * (upsX x1 x2 x6 * upsX x1 x3 x5) :=
    mul_le_mul hAlo hu_lo (by norm_num) (by linarith)
  have hden_hi :
      Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * (upsX x1 x2 x6 * upsX x1 x3 x5) ≤
        45.38 * (48.1 * 48.1) :=
    mul_le_mul hAhi hu_hi (by positivity) (by norm_num)
  have hden_pos : 0 <
      Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) * (upsX x1 x2 x6 * upsX x1 x3 x5) := by
    linarith
  unfold g4dDihX1
  constructor
  · rw [le_div_iff₀ hden_pos]; linarith [hp1_lo, hp2_lo, hp3_b.2, hden_hi]
  · rw [div_le_iff₀ hden_pos]; linarith [hp1_hi, hp2_hi, hp3_b.1, hden_lo]

/-- `D2 = ∂dihXf/∂x2 ∈ [−0.0593, −0.0585]`. -/
theorem g4dDihX2_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    -0.0593 ≤ g4dDihX2 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX2 x1 x2 x3 x4 x5 x6 ≤ -0.0585 :=
  g4dDihX_neg_quot_bounds ⟨hb.1, hb.2.1⟩ (g4d_DX3_bounds hb)
    (g4d_u126_bounds hb) (g4d_A_bounds hb)

/-- `D3 = ∂dihXf/∂x3 ∈ [−0.0593, −0.0585]`. -/
theorem g4dDihX3_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    -0.0593 ≤ g4dDihX3 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX3 x1 x2 x3 x4 x5 x6 ≤ -0.0585 :=
  g4dDihX_neg_quot_bounds ⟨hb.1, hb.2.1⟩ (g4d_DX2_bounds hb)
    (g4d_u135_bounds hb) (g4d_A_bounds hb)

/-- `D4 = ∂dihXf/∂x4 ∈ [0.1763, 0.17709]`. -/
theorem g4dDihX4_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    0.17625 ≤ g4dDihX4 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX4 x1 x2 x3 x4 x5 x6 ≤ 0.17709 := by
  obtain ⟨hAlo, hAhi⟩ := g4d_A_bounds hb
  have h1 := hb.1
  have h1' := hb.2.1
  have hApos : (0 : ℝ) < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by linarith
  unfold g4dDihX4
  constructor
  · rw [le_div_iff₀ hApos]; linarith
  · rw [div_le_iff₀ hApos]; linarith

/-- `D5 = ∂dihXf/∂x5 ∈ [−0.0593, −0.0585]`. -/
theorem g4dDihX5_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    -0.0593 ≤ g4dDihX5 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX5 x1 x2 x3 x4 x5 x6 ≤ -0.0585 :=
  g4dDihX_neg_quot_bounds ⟨hb.1, hb.2.1⟩ (g4d_DX6_bounds hb)
    (g4d_u135_bounds hb) (g4d_A_bounds hb)

/-- `D6 = ∂dihXf/∂x6 ∈ [−0.0593, −0.0585]`. -/
theorem g4dDihX6_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    -0.0593 ≤ g4dDihX6 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX6 x1 x2 x3 x4 x5 x6 ≤ -0.0585 :=
  g4dDihX_neg_quot_bounds ⟨hb.1, hb.2.1⟩ (g4d_deltaX5_bounds hb)
    (g4d_u126_bounds hb) (g4d_A_bounds hb)

end Kepler.Text
