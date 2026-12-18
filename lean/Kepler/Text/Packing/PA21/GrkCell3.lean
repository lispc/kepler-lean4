/-
Cohesive submodule `Kepler.Text.Packing.PA21.GrkCell3` (split from `PackingAuto21`).
-/
module

public import Kepler.Text.Packing.PA21.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Matrix

/-! ## GRKIBMP dispatcher and analytic proofs of `bank_GRKIBMPAV2` / `bank_GRKIBMPBV2` -/

theorem p21_h0cutA (y : ℝ) (hy : y ≤ 2 * h0) : h0cut y = 1 := by
  simp only [h0cut, hy, ↓reduceIte]

theorem p21_h0cutB (y : ℝ) (hy : 2 * h0 < y) : h0cut y = 0 := by
  simp only [h0cut, not_le.mpr hy, ↓reduceIte]

theorem p21_h0_lt_hplus : h0 < hplus := by norm_num [h0, hplus]

theorem GRKIBMP : grk_bank → GRKIBMP_concl := by
  rintro ⟨hA, hB⟩ y hy2 hy8
  rcases lt_or_ge y (2 * hplus) with hlt | hge
  · have hA1 := hA y 1 1 1 1 1 hy2 hlt.le le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    change 0.008 < gamma2_x_div_azim_v2 (h0cut y) (y * y) at hA1
    linarith
  · rw [p21_h0cutB y (by linarith [p21_h0_lt_hplus])]
    exact hB y 1 1 1 1 1 hge hy8 le_rfl le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl le_rfl

private theorem p21_arccos_one_third_le_1231 : Real.arccos (1 / 3 : ℝ) ≤ 1231 / 1000 := by
  set u : ℝ := 1231 / 6000
  have hsb := Real.sin_ge_sub_cube (by norm_num [u] : (0 : ℝ) ≤ u)
  have hsq : (u - u ^ 3 / 6) ^ 2 ≤ (Real.sin u) ^ 2 :=
    pow_le_pow_left₀ (by norm_num [u]) hsb 2
  have hcw : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq u]
  have hcwUB : Real.cos (2 * u) ≤ 1 - 2 * (u - u ^ 3 / 6) ^ 2 := by rw [hcw]; linarith
  have hsinle : Real.sin u ≤ u := (Real.sin_lt (by norm_num [u])).le
  have hsin2 : Real.sin u ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith [show (0 : ℝ) ≤ u - u ^ 3 / 6 by norm_num [u]]) hsinle 2
  have hcwLB : (1 : ℝ) / 2 ≤ Real.cos (2 * u) := by
    have : Real.sin u ^ 2 ≤ 1 / 4 := hsin2.trans (by norm_num [u])
    rw [hcw]; linarith
  have hmono : 4 * Real.cos (2 * u) ^ 3 - 3 * Real.cos (2 * u) ≤
      4 * (1 - 2 * (u - u ^ 3 / 6) ^ 2) ^ 3 - 3 * (1 - 2 * (u - u ^ 3 / 6) ^ 2) := by
    set x := Real.cos (2 * u)
    set y := 1 - 2 * (u - u ^ 3 / 6) ^ 2
    have hdiff : 4 * y ^ 3 - 3 * y - (4 * x ^ 3 - 3 * x) =
        (y - x) * (4 * (x ^ 2 + y * x + y ^ 2) - 3) := by ring
    have : 0 ≤ (y - x) * (4 * (x ^ 2 + y * x + y ^ 2) - 3) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hcosT : Real.cos (1231 / 1000) ≤ (1 : ℝ) / 3 := by
    rw [show (1231 : ℝ) / 1000 = 3 * (2 * u) by norm_num [u], Real.cos_three_mul]
    have hfin : 4 * (1 - 2 * (u - u ^ 3 / 6) ^ 2) ^ 3 - 3 * (1 - 2 * (u - u ^ 3 / 6) ^ 2) ≤ 1 / 3 := by
      norm_num [u]
    linarith
  have hstep := Real.arccos_le_arccos hcosT
  rwa [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d2])] at hstep

private theorem p21_av2_arcsin_le_17_50 : Real.arcsin (1 / 3 : ℝ) ≤ 17 / 50 := by
  refine (Real.arcsin_le_iff_le_sin ⟨by norm_num, by norm_num⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_d2]⟩).mpr ?_
  linarith [Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 17 / 50),
    show (1 : ℝ) / 3 ≤ 17 / 50 - (17 / 50) ^ 3 / 6 by norm_num]

private theorem p21_av2_sol0_le : sol0 ≤ 551408 / 1000000 := by
  change 3 * Real.arccos (1 / 3) - Real.pi ≤ _
  linarith [p21_arccos_one_third_le_1231, Real.pi_gt_d6]

private theorem p21_av2_sol0_ge : 550796 / 1000000 ≤ sol0 := by
  change _ ≤ 3 * Real.arccos (1 / 3) - Real.pi
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [p21_av2_arcsin_le_17_50, Real.pi_gt_d6]

private theorem p21_av2_tau0_ge : 1538208 / 1000000 ≤ tau0 := by
  change _ ≤ 4 * Real.pi - 20 * sol0
  linarith [p21_av2_sol0_le, Real.pi_gt_d6]

private theorem p21_av2_tau0_le : tau0 ≤ 155048 / 100000 := by
  change 4 * Real.pi - 20 * sol0 ≤ _
  linarith [p21_av2_sol0_ge, Real.pi_lt_d4]

private theorem p21_av2_tau0_pos : (0 : ℝ) < tau0 := by linarith [p21_av2_tau0_ge]

private theorem p21_av2_mm1_le : mm1 ≤ 507 / 500 := by
  have hs8u : Real.sqrt 8 ≤ 282843 / 100000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hn1 : sol0 * Real.sqrt 8 ≤ (551408 : ℝ) / 1000000 * (282843 / 100000) :=
    mul_le_mul p21_av2_sol0_le hs8u (by norm_num) (by positivity)
  exact (div_le_iff₀ p21_av2_tau0_pos).mpr (by linarith [p21_av2_tau0_ge])

private theorem p21_av2_mm1_ge : 5023 / 5000 ≤ mm1 := by
  have hs8lo : (7071 : ℝ) / 2500 < Real.sqrt 8 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hn1 : (550796 : ℝ) / 1000000 * (7071 / 2500) ≤ sol0 * Real.sqrt 8 :=
    mul_le_mul p21_av2_sol0_ge hs8lo.le (by norm_num) (by linarith [p21_av2_sol0_ge])
  exact (le_div_iff₀ p21_av2_tau0_pos).mpr (by linarith [p21_av2_tau0_le])

private theorem p21_av2_grk_factor (y1 : ℝ) : (8 - y1 * y1) * y1 / 24
      - 2 * (2 * mm1 / Real.pi) * (1 - y1 / Real.sqrt 8)
    = (Real.sqrt 8 - y1)
      * ((Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)) := by
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs8 : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  linear_combination -(y1 * Real.pi * Real.sqrt 8) * hsq8

private theorem p21_gamma2_zero_eq (y1 : ℝ) (hy0 : 0 ≤ y1) :
    gamma2_x_div_azim_v2 0 (y1 * y1) =
      (Real.sqrt 8 - y1) * ((Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)) := by
  change (8 - y1 * y1) * Real.sqrt (y1 * y1) / 24
    - (2 * (2 * mm1 / Real.pi) * (1 - Real.sqrt (y1 * y1) / Real.sqrt 8)
      - (8 * mm2 / Real.pi) * 0 * lfun (Real.sqrt (y1 * y1) / 2)) = _
  rw [Real.sqrt_mul_self hy0, mul_zero, zero_mul, sub_zero]
  exact p21_av2_grk_factor y1

theorem bank_GRKIBMPBV2_proof : bank_GRKIBMPBV2 := by
  intro y1 _ _ _ _ _ hy1 hy8 _ _ _ _ _ _ _ _ _ _
  have h0y1 : 0 ≤ y1 := by linarith [show (0 : ℝ) < hplus by norm_num [hplus]]
  change 0 ≤ gamma2_x_div_azim_v2 0 (y1 * y1)
  rw [p21_gamma2_zero_eq y1 h0y1]
  refine mul_nonneg (by linarith) ?_
  have hs8ge : (2.828 : ℝ) < Real.sqrt 8 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h2hp : (2 : ℝ) * hplus = 2.6508 := by norm_num [hplus]
  have hC : (3.14 * 2.828 : ℝ) ≤ Real.pi * Real.sqrt 8 :=
    mul_le_mul hpi.le hs8ge.le (by norm_num) (by positivity)
  have hnum : (128 : ℝ) ≤ (Real.sqrt 8 + 2 * hplus) * (2 * hplus) * (Real.pi * Real.sqrt 8) := by
    rw [h2hp]
    have hE : (Real.sqrt 8 + 2.6508) * 2.6508 * (Real.pi * Real.sqrt 8) =
        2.6508 * (Real.sqrt 8 * Real.sqrt 8) * Real.pi + 2.6508 ^ 2 * (Real.pi * Real.sqrt 8) := by ring
    rw [hE, Real.mul_self_sqrt (by norm_num)]
    linarith
  have hmono : (Real.sqrt 8 + 2 * hplus) * (2 * hplus) ≤ (Real.sqrt 8 + y1) * y1 :=
    mul_le_mul (by linarith) hy1 (by linarith) (by positivity)
  have hchain : (96 : ℝ) * mm1 < (Real.sqrt 8 + y1) * y1 * (Real.pi * Real.sqrt 8) := by
    have := mul_le_mul_of_nonneg_right hmono (by positivity : (0 : ℝ) ≤ Real.pi * Real.sqrt 8)
    linarith [p21_av2_mm1_le]
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem p21_av2_arm1 (y1 : ℝ) (hy2 : 2 ≤ y1) (hle : y1 ≤ 2 * h0) :
    (0.008 : ℝ) < gamma2_x_div_azim_v2 1 (y1 * y1) := by
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.1416 := Real.pi_lt_d4
  have hy0 : (0 : ℝ) ≤ y1 := by linarith
  have h252 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have h26 : (2 : ℝ) * (h0 - 1) = 0.52 := by norm_num [h0]
  have hlf2 : lfun (y1 / 2) = (2 * h0 - y1) / (2 * (h0 - 1)) := by
    change (h0 - y1 / 2) / (h0 - 1) = _; have : (h0 : ℝ) - 1 ≠ 0 := by norm_num [h0]
    field_simp
  have hexp : gamma2_x_div_azim_v2 1 (y1 * y1) =
      (8 - y1 * y1) * y1 / 24 - 4 * mm1 / Real.pi
      + 4 * mm1 / (Real.pi * Real.sqrt 8) * y1
      + 8 * mm2 / (Real.pi * (2 * (h0 - 1))) * (2 * h0 - y1) := by
    change (8 - y1 * y1) * Real.sqrt (y1 * y1) / 24
      - (2 * (2 * mm1 / Real.pi) * (1 - Real.sqrt (y1 * y1) / Real.sqrt 8)
        - (8 * mm2 / Real.pi) * 1 * lfun (Real.sqrt (y1 * y1) / 2)) = _
    rw [Real.sqrt_mul_self hy0, mul_one, hlf2]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hs8 : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hh0 : (h0 : ℝ) - 1 ≠ 0 := by norm_num [h0]
    field_simp; ring
  rw [hexp]
  have hg : (1 : ℝ) / 3 - (y1 - 2) * (73904 / 10000 / 24) ≤ (8 - y1 * y1) * y1 / 24 := by
    have hq : y1 * y1 + 2 * y1 - 4 ≤ 73904 / 10000 := by nlinarith
    have : (8 - y1 * y1) * y1 / 24 = 1 / 3 - (y1 - 2) * ((y1 * y1 + 2 * y1 - 4) / 24) := by ring
    rw [this]; nlinarith
  have hpN : 4 * mm1 / Real.pi ≤ 12917 / 10000 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [p21_av2_mm1_le])
  have hpP : (45215 : ℝ) / 100000 ≤ 4 * mm1 / (Real.pi * Real.sqrt 8) := by
    have hs8u : Real.sqrt 8 ≤ 28285 / 10000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hU : Real.pi * Real.sqrt 8 ≤ 3.1416 * (28285 / 10000) :=
      mul_le_mul hpi2.le hs8u (by norm_num) (by positivity)
    exact (le_div_iff₀ (by positivity)).mpr (by linarith [p21_av2_mm1_ge])
  have hq2 : (1214 : ℝ) / 10000 ≤ 8 * mm2 / (Real.pi * (2 * (h0 - 1))) := by
    have hsq2 : (1.4142 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hprod : (163176 : ℝ) / 1000000 * 1.4142 ≤ (6 * sol0 - Real.pi) * Real.sqrt 2 :=
      mul_le_mul (by linarith [p21_av2_sol0_ge]) hsq2.le (by norm_num) (by linarith [p21_av2_sol0_ge])
    have hmm2 : (31 : ℝ) / 1250 ≤ mm2 :=
      (le_div_iff₀ (by linarith [p21_av2_tau0_pos])).mpr (by linarith [p21_av2_tau0_le])
    rw [h26]; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hpP' := mul_le_mul_of_nonneg_right hpP hy0
  have hq' := mul_le_mul_of_nonneg_right hq2 (show (0 : ℝ) ≤ 2 * h0 - y1 by linarith)
  linarith

private theorem p21_av2_arm0 (y1 : ℝ) (hgt : 2 * h0 < y1) (hhp : y1 ≤ 2 * hplus) :
    (0.008 : ℝ) < gamma2_x_div_azim_v2 0 (y1 * y1) := by
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have h26508 : (2 : ℝ) * hplus = 2.6508 := by norm_num [hplus]
  have h252 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have hs8lo : (2.8284 : ℝ) < Real.sqrt 8 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [p21_gamma2_zero_eq y1 (by linarith)]
  have e2 : (0.1776 : ℝ) ≤ Real.sqrt 8 - y1 := by linarith
  have hB1 : ((2.8284 : ℝ) + 2.52) * 2.52 ≤ (Real.sqrt 8 + y1) * y1 :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hB2 : 4 * mm1 / (Real.pi * Real.sqrt 8) ≤ 4565 / 10000 := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have hpU : 3.141592 * 2.8284 ≤ Real.pi * Real.sqrt 8 :=
      mul_le_mul hpi1.le hs8lo.le (by norm_num) (by positivity)
    linarith [p21_av2_mm1_le]
  nlinarith

theorem bank_GRKIBMPAV2_proof : bank_GRKIBMPAV2 := by
  intro y1 _ _ _ _ _ hy2 hhp _ _ _ _ _ _ _ _ _ _
  change 0.008 < gamma2_x_div_azim_v2 (h0cut y1) (y1 * y1)
  rcases le_or_gt y1 (2 * h0) with hle | hgt
  · rw [p21_h0cutA y1 hle]; exact p21_av2_arm1 y1 hy2 hle
  · rw [p21_h0cutB y1 hgt]; exact p21_av2_arm0 y1 hgt hhp

/-! ## Cell3 kit (merge_ineq.hl) -/

private theorem mi_sqrt2_lb : (1.414213 : ℝ) < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

private theorem mi_sqrt2_ub : Real.sqrt 2 < 1.414214 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem mi_sqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem mi_eta_y_nn (y4 y5 y6 : ℝ) (_h : 0 ≤ upsX (y4 * y4) (y5 * y5) (y6 * y6)) :
    0 ≤ eta_y y4 y5 y6 := Real.sqrt_nonneg _

theorem mi_eta_y_sym (y1 y2 y3 : ℝ) :
    eta_y y1 y2 y3 = eta_y y2 y1 y3 ∧ eta_y y1 y2 y3 = eta_y y1 y3 y2 := by
  constructor <;> (change etaX _ _ _ = etaX _ _ _; simp only [etaX, upsX]; congr 1; ring)

theorem mi_UPS_X_POS (y1 y2 y3 : ℝ) (h1 : 2 ≤ y1) (h1' : y1 < 4) (h2 : 2 ≤ y2)
    (h2' : y2 < 4) (h3 : 2 ≤ y3) (h3' : y3 < 4) :
    0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) := by
  have : upsX (y1 * y1) (y2 * y2) (y3 * y3) =
      (y1 + y2 + y3) * (-y1 + y2 + y3) * (y1 - y2 + y3) * (y1 + y2 - y3) := by
    simp only [upsX]; ring
  rw [this]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

theorem mi_sqrt_lt_sqrt2 {t : ℝ} (_ht : 0 ≤ t) :
    Real.sqrt t < Real.sqrt 2 ↔ t < 2 := by
  rw [Real.sqrt_lt' (Real.sqrt_pos.mpr (by norm_num)), Real.sq_sqrt (by norm_num)]

theorem mi_cell_3_delta_x_eta_x (x4 x5 x6 : ℝ) (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6)
    (hu : 0 < upsX x4 x5 x6) :
    (0 < deltaX 2 2 2 x4 x5 x6 ↔ etaX x4 x5 x6 < Real.sqrt 2) := by
  have hD : deltaX 2 2 2 x4 x5 x6 = 2 * upsX x4 x5 x6 - x4 * x5 * x6 := by
    simp only [deltaX, upsX]; ring
  rw [hD, show etaX x4 x5 x6 = Real.sqrt (x4 * x5 * x6 / upsX x4 x5 x6) from rfl,
    mi_sqrt_lt_sqrt2 (by positivity), div_lt_iff₀ hu]
  constructor <;> intro h <;> linarith

theorem mi_etaY_lt_sqrt2_delta (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 < 4)
    (h5 : 2 ≤ y5) (h5' : y5 < 4) (h6 : 2 ≤ y6) (h6' : y6 < 4)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    0 < deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) :=
  (mi_cell_3_delta_x_eta_x (y4 * y4) (y5 * y5) (y6 * y6) (by positivity) (by positivity)
    (by positivity) (mi_UPS_X_POS y4 y5 y6 h4 h4' h5 h5' h6 h6')).mpr het

theorem mi_ETA_Y_BOUNDS (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    0 < upsX (y4 * y4) (y5 * y5) (y6 * y6) ∧
      0 < deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
  have h84 : Real.sqrt 8 < 4 := by rw [mi_sqrt8_eq]; linarith [mi_sqrt2_ub]
  exact ⟨mi_UPS_X_POS y4 y5 y6 h4 (by linarith) h5 (by linarith) h6 (by linarith),
    mi_etaY_lt_sqrt2_delta y4 y5 y6 h4 (by linarith) h5 (by linarith) h6 (by linarith) het⟩

private theorem mi_ETA_Y_LE_IMP_LT (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) : y4 < Real.sqrt 8 := by
  by_contra hcon
  have hsq : y4 * y4 = 8 := by
    rw [le_antisymm h4' (le_of_not_gt hcon), Real.mul_self_sqrt (by norm_num)]
  have hd := (mi_ETA_Y_BOUNDS y4 y5 y6 h4 h4' h5 h5' h6 h6' het).2
  rw [hsq, show deltaX 2 2 2 8 (y5 * y5) (y6 * y6) = -2 * (y5 * y5 + y6 * y6 - 8) ^ 2 by
    simp only [deltaX]; ring] at hd
  nlinarith [sq_nonneg (y5 * y5 + y6 * y6 - 8)]

theorem mi_ETA_Y_LE_IMP_LT_ALL (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    y4 < Real.sqrt 8 ∧ y5 < Real.sqrt 8 ∧ y6 < Real.sqrt 8 := by
  have h54 : eta_y y5 y4 y6 < Real.sqrt 2 := (mi_eta_y_sym y4 y5 y6).1 ▸ het
  have h64 : eta_y y6 y5 y4 < Real.sqrt 2 := by
    rw [← (mi_eta_y_sym y6 y4 y5).2, ← (mi_eta_y_sym y4 y6 y5).1, ← (mi_eta_y_sym y4 y5 y6).2]
    exact het
  exact ⟨mi_ETA_Y_LE_IMP_LT y4 y5 y6 h4 h4' h5 h5' h6 h6' het,
    mi_ETA_Y_LE_IMP_LT y5 y4 y6 h5 h5' h4 h4' h6 h6' h54,
    mi_ETA_Y_LE_IMP_LT y6 y5 y4 h6 h6' h5 h5' h4 h4' h64⟩

theorem mi_lmfun_h0cut (y : ℝ) : lmfun (y / 2) = lfun (y / 2) * h0cut y := by
  unfold lmfun lfun h0cut
  by_cases hy : y ≤ 2 * h0
  · simp [hy, show y / 2 ≤ h0 by linarith]
  · simp [hy, show ¬ y / 2 ≤ h0 by linarith]

/-! ## `hminus` crossing and `y_bounds` -/

private theorem mi_hminus_exists :
    ∃ x, 1.2 ≤ x ∧ x < 1.3 ∧ marchalQuartic x = lmfun x := by
  have hden : (0 : ℝ) < (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    have : hplus = 1.3254 := rfl; nlinarith [mi_sqrt2_lb]
  have hcont : Continuous fun h : ℝ => marchalQuartic h - lfun h := by
    unfold marchalQuartic lfun
    have hh0 : (h0 : ℝ) - 1 ≠ 0 := by norm_num [h0]
    have hden' : (Real.sqrt 2 - 1) * 5 * (hplus - 1) ≠ 0 := hden.ne'
    fun_prop (disch := assumption)
  have hneg : marchalQuartic 1.2 - lfun 1.2 < 0 := by
    have : lfun 1.2 = 3 / 13 := by unfold lfun h0; norm_num
    rw [this, sub_lt_zero]
    change (Real.sqrt 2 - 1.2) * (1.2 - hplus) * (9 * 1.2 ^ 2 - 17 * 1.2 + 3)
      / ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) < 3 / 13
    rw [div_lt_iff₀ hden, show hplus = 1.3254 from rfl]; linarith [mi_sqrt2_lb, mi_sqrt2_ub]
  have hpos : 0 < marchalQuartic 1.26 - lfun 1.26 := by
    have : lfun 1.26 = 0 := by unfold lfun h0; norm_num
    rw [this, sub_zero]
    change 0 < (Real.sqrt 2 - 1.26) * (1.26 - hplus) * (9 * 1.26 ^ 2 - 17 * 1.26 + 3)
      / ((Real.sqrt 2 - 1) * 5 * (hplus - 1))
    refine div_pos ?_ hden
    have : hplus = 1.3254 := rfl; nlinarith [mi_sqrt2_lb]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by norm_num : (1.2 : ℝ) ≤ 1.26)
    hcont.continuousOn ⟨hneg.le, hpos.le⟩
  refine ⟨x, hx.1, by linarith [hx.2], ?_⟩
  have hx0 : x ≤ h0 := hx.2
  simp only [lmfun, hx0, ↓reduceIte]
  exact sub_eq_zero.mp hfx

theorem mi_hminus_prop :
    1.2 ≤ hminus ∧ hminus < 1.3 ∧ marchalQuartic hminus = lmfun hminus :=
  Classical.epsilon_spec mi_hminus_exists

theorem mi_hminus_lt_h0 : hminus < h0 := by
  by_contra hcon
  obtain ⟨hm1, hm2, hm3⟩ := mi_hminus_prop
  have hge : h0 ≤ hminus := le_of_not_gt hcon
  have hl0 : lmfun hminus = 0 := by
    unfold lmfun; split_ifs with h
    · rw [le_antisymm h hge, sub_self, zero_div]
    · rfl
  have hmq : 0 < marchalQuartic hminus := by
    unfold marchalQuartic
    have hhp : hplus = 1.3254 := rfl
    have hden : (0 : ℝ) < (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by nlinarith [mi_sqrt2_lb]
    refine div_pos ?_ hden
    have hq : 9 * hminus ^ 2 - 17 * hminus + 3 < 0 := by nlinarith
    rw [mul_assoc]
    exact mul_pos (by linarith [mi_sqrt2_lb]) (mul_pos_of_neg_of_neg (by linarith) hq)
  linarith

theorem mi_two_hminus_le_two_h0 : 2 * hminus ≤ 2 * h0 := by linarith [mi_hminus_lt_h0]
theorem mi_two_le_two_hminus : 2 ≤ 2 * hminus := by linarith [mi_hminus_prop.1]
theorem mi_two_hminus_le_sqrt8 : 2 * hminus ≤ Real.sqrt 8 := by
  rw [mi_sqrt8_eq]; linarith [mi_hminus_prop.2.1, mi_sqrt2_lb]
theorem mi_two_hminus_le_two_sqrt2 : 2 * hminus ≤ 2 * Real.sqrt 2 := by
  rw [← mi_sqrt8_eq]; exact mi_two_hminus_le_sqrt8
theorem mi_two_hplus_le_two_sqrt2 : 2 * hplus ≤ 2 * Real.sqrt 2 := by
  have : hplus = 1.3254 := rfl; linarith [mi_sqrt2_lb]
theorem mi_201_le_two_h0 : (2.01 : ℝ) ≤ 2 * h0 := by norm_num [h0]
theorem mi_201_le_sqrt8 : (2.01 : ℝ) ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; linarith [mi_sqrt2_lb]

theorem mi_y_bounds (y : ℝ) :
    (y ≤ 2 * hminus → y ≤ Real.sqrt 8) ∧
      (y ≤ Real.sqrt 8 → y ≤ 2 * Real.sqrt 2) ∧
      (y ≤ 2 * Real.sqrt 2 → y < 4) ∧
      (y < 2 * hminus → y ≤ 2 * hminus) ∧
      (y < 2 * hminus → y ≤ 2 * Real.sqrt 2) ∧
      (2 ≤ y → 0 < y) ∧
      (2 * hminus ≤ y → 2 ≤ y) ∧
      (2 ≤ y → 0 ≤ y) ∧
      (2 * hminus ≤ y → 0 ≤ y) ∧
      (y ≤ 2 * hminus → y ≤ 2 * h0) ∧
      (y ≤ 2 * hplus → y ≤ 2 * Real.sqrt 2) :=
  ⟨fun h => h.trans mi_two_hminus_le_sqrt8,
   fun h => mi_sqrt8_eq ▸ h,
   fun h => by linarith [mi_sqrt2_ub],
   le_of_lt,
   fun h => h.le.trans mi_two_hminus_le_two_sqrt2,
   fun h => by linarith,
   fun h => mi_two_le_two_hminus.trans h,
   fun h => by linarith,
   fun h => by linarith [mi_two_le_two_hminus],
   fun h => h.trans mi_two_hminus_le_two_h0,
   fun h => h.trans mi_two_hplus_le_two_sqrt2⟩

/-! ## Positivity of `dih_y_div_sqrtdelta` and `gamma3f` arg3 invariance -/

theorem mi_dihXDivSqrtdeltaPosbranch_nn (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1 : 0 < x1) (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    0 ≤ dihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  have ht : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by positivity
  refine mul_nonneg (by positivity) ?_
  simp only [matan, ht.ne', ht, ↓reduceIte]
  exact (div_pos (Real.arctan_pos.mpr (Real.sqrt_pos.mpr ht)) (Real.sqrt_pos.mpr ht)).le

theorem mi_delta_x4_pos (x4 x5 x6 : ℝ) (h4 : 4 ≤ x4) (h5 : 4 ≤ x5) (h6 : 0 < x6)
    (h8 : x6 < 8) : 0 < deltaX4 x6 2 x5 2 x4 2 := by
  rw [show deltaX4 x6 2 x5 2 x4 2 = x6 * (x4 + x5 - x6) by simp only [deltaX4]; ring]
  exact mul_pos h6 (by linarith)

theorem mi_dih_y_div_sqrtdelta_pos (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h5 : 2 ≤ y5)
    (h6 : 2 ≤ y6) (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2)
    (h6' : y6 ≤ 2 * Real.sqrt 2) (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    0 ≤ yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
      y4 y5 y6 := by
  rw [← mi_sqrt8_eq] at h4' h5' h6'
  obtain ⟨hlt4, -, -⟩ := mi_ETA_Y_LE_IMP_LT_ALL y4 y5 y6 h4 h4' h5 h5' h6 h6' het
  obtain ⟨-, hd⟩ := mi_ETA_Y_BOUNDS y4 y5 y6 h4 h4' h5 h5' h6 h6' het
  have hsq4 : y4 * y4 < 8 := by
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
  change 0 ≤ dihXDivSqrtdeltaPosbranch (y4 * y4) (Real.sqrt 2 * Real.sqrt 2) (y6 * y6)
    (Real.sqrt 2 * Real.sqrt 2) (y5 * y5) (Real.sqrt 2 * Real.sqrt 2)
  rw [Real.mul_self_sqrt (by norm_num)]
  refine mi_dihXDivSqrtdeltaPosbranch_nn _ _ _ _ _ _ (by positivity) ?_ ?_
  · rwa [show deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 =
      deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) by simp only [deltaX]; ring]
  · exact mi_delta_x4_pos (y5 * y5) (y6 * y6) (y4 * y4) (by nlinarith) (by nlinarith)
      (by positivity) hsq4

theorem mi_gamma3fXDivSqrtdelta_arg3 (m4 m5 m6 x1 x2 x3 x4 x5 x6 : ℝ) :
    gamma3fXDivSqrtdelta m4 m5 m6 x1 x2 x3 x4 x5 x6
      = gamma3fXDivSqrtdelta m4 m5 m6 1 1 1 x4 x5 x6 := rfl

theorem mi_gamma3fYDivSqrtdelta_arg3 (m4 m5 m6 : ℝ → ℝ) (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (gamma3fXDivSqrtdelta (m4 y4) (m5 y5) (m6 y6)) y1 y2 y3 y4 y5 y6
      = yOfX (gamma3fXDivSqrtdelta (m4 y4) (m5 y5) (m6 y6)) 1 1 1 y4 y5 y6 := rfl

end Kepler.Text
