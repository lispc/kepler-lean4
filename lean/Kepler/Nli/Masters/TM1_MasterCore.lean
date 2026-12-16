/-
Kepler.Nli.Masters.TM1_MasterCore — Core Master Theorem `M_T11_BOXB13` (`evalTaumLb < taum` on Box B).

Proves:
  - `tm1Mono3_deg`, `tm1Q5_deg`, `tm1Q5_nz`, `taum_swap23_56`, `taum_cyc`, `taumX_eq_taum`
  - `tm1_boxB_geom` (`deltaXY ≥ 160`, `upsX > 0`, `twoEulerAY > 0`, `dx4(0) > 0` on Box B)
  - `tm1_q5_pos_proved`, `tm1_q5_slope_proved` (`0 < Q5 < ∂taum/∂y5` on Box B)
  - `taum_mono_y5_boxB`, `tm1_p3d_proved`, `taum_gt_evalTaumLb_boxB`
  - `tm1_d135_lt260_proved`, `tm1_d126_lt260_proved`, `delta126_eq_target`, `delta135_eq_target`, `lin135_eq_target`

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.TM1DagSound
public import Kepler.Nli.Masters.BoxConcaveBounds
public import Kepler.Nli.Masters.Shards.TM1_3D_P3D_Tree
public import Kepler.Nli.Masters.Shards.TM1_Q5Slope_Tree
public import Kepler.Nli.Masters.Shards.TM1_SecA
public import Kepler.Nli.Certs.Kc.TaumMonoBridge

@[expose] public section

namespace Kepler.Nli.Masters.TM1_BoxB13

open OxI Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def deltaXY vec6)
open Kepler.Nli.Engines.LpCompact (checkLpTreeFlat56 checkLpTreeFlat56_sound twoEulerAY twoEulerAY_eq)
open Kepler.Nli.Masters
open Kepler.Nli.Masters.Shards
open Kepler.Nli.Kc

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. Polynomial Degree / Nonzero Sanity Checks & Symmetries -/

theorem tm1Mono3_deg : ∀ e ∈ tm1Mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4 := by decide +kernel

theorem tm1Q5_deg :
    ∀ e ∈ tm1Q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3 := by decide +kernel

theorem tm1Q5_nz : ∃ e ∈ tm1Q5, e.2.2.2.2.2.n ≠ 0 :=
  ⟨(0, 0, 0, 0, 0, ⟨1109, 2499⟩), List.mem_cons_self, by decide⟩

theorem evalPoly3D_tm1Mono3_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    evalPoly3D tm1Mono3 (vec6 y1 y3 y2 y4 y5 y6) = evalPoly3D tm1Mono3 (vec6 y1 y2 y3 y4 y5 y6) := by
  simp only [evalPoly3D, tm1Mono3, vec6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  generalize (50 / 13 : ℝ) * (y1 - 113 / 50) = u1
  generalize (50 / 13 : ℝ) * (y2 - 113 / 50) = u2
  generalize (50 / 13 : ℝ) * (y3 - 113 / 50) = u3
  ring

theorem taum_swap23_56 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 := by
  have hdih_sw : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a c b d f e := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX4; ring
    rw [ha, hb]
  unfold taum solY lnazim
  rw [hdih_sw y1 y3 y2 y4 y6 y5, hdih_sw y3 y2 y1 y6 y5 y4, hdih_sw y2 y1 y3 y5 y4 y6]
  ring

theorem taum_cyc (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y3 y1 y2 y6 y4 y5 = taum y1 y2 y3 y4 y5 y6 := by
  unfold taum solY; ring

theorem taumX_eq_taum {x1 x2 x3 x4 x5 x6 : ℝ}
    (_h1 : 0 ≤ x1) (_h2 : 0 ≤ x2) (_h3 : 0 ≤ x3) (_h4 : 0 ≤ x4) (_h5 : 0 ≤ x5) (_h6 : 0 ≤ x6) :
    taumX_t11 x1 x2 x3 x4 x5 x6 =
      taum (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4) (Real.sqrt x5) (Real.sqrt x6) := by
  have hrho : ∀ y : ℝ, rhoICD_t11 y = 1 + const1 - const1 * ly y := by
    intro y; unfold rhoICD_t11 ly; rfl
  unfold taumX_t11 rhazim2_t11 node2Y_t11 rotate3_t11
  unfold rhazim_t11 taum solY lnazim
  rw [hrho, hrho, hrho]
  ring

/-! ## 2. Box B Geometry (`deltaXY ≥ 160`, `upsX > 0`, `twoEulerAY > 0`, `dx4(0) > 0`) -/

theorem tm1_boxB_geom (x : Fin 6 → ℝ)
    (h0 : 2 ≤ x 0 ∧ x 0 ≤ 63 / 25) (h1 : 2 ≤ x 1 ∧ x 1 ≤ 63 / 25)
    (h2 : 2 ≤ x 2 ∧ x 2 ≤ 63 / 25) (h3 : 2 ≤ x 3 ∧ x 3 ≤ 2)
    (h4 : 301 / 100 ≤ x 4 ∧ x 4 ≤ 3237 / 1000) (h5 : 301 / 100 ≤ x 5 ∧ x 5 ≤ 3237 / 1000) :
    (∀ i : Fin 6, 0 < x i) ∧
    160 ≤ deltaXY x ∧
    0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧
    0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
    0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ∧
    0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
    -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
      (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1 := by
  have sx0 := sq_mem_of_bounds (by norm_num) h0.1 h0.2
  have sx1 := sq_mem_of_bounds (by norm_num) h1.1 h1.2
  have sx2 := sq_mem_of_bounds (by norm_num) h2.1 h2.2
  have sx3 := sq_mem_of_bounds (by norm_num) h3.1 h3.2
  have sx4 := sq_mem_of_bounds (by norm_num) h4.1 h4.2
  have sx5 := sq_mem_of_bounds (by norm_num) h5.1 h5.2
  have hD : 160 ≤ deltaXY x := by
    unfold deltaXY
    refine deltaX_ge_of_64corners (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      sx0 sx1 sx2 sx3 sx4 sx5 ?_
    intro u1 hu1 u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> rcases hu3 with rfl | rfl <;>
    rcases hu4 with rfl | rfl <;> rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl <;>
    (unfold deltaX; norm_num)
  have hdx0 : 20 ≤ deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
    refine deltaX4_ge_of_64corners sx0 sx1 sx2 sx3 sx4 sx5 ?_
    intro u1 hu1 u2 hu2 u3 hu3 u4 hu4 u5 hu5 u6 hu6
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> rcases hu3 with rfl | rfl <;>
    rcases hu4 with rfl | rfl <;> rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl <;>
    (unfold deltaX4; norm_num)
  have hu1 : 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
    have hid : upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) =
        4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) ^ 2 := by unfold upsX; ring
    rw [hid]; nlinarith [sx0.1, sx0.2, sx1.1, sx1.2, sx5.1, sx5.2]
  have hu2 : 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by
    have hid : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) =
        4 * (x 1 * x 1) * (x 2 * x 2) - (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) ^ 2 := by unfold upsX; ring
    rw [hid]; nlinarith [sx1.1, sx1.2, sx2.1, sx2.2, sx3.1, sx3.2]
  have hu3 : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by
    have hid : upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) =
        4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) ^ 2 := by unfold upsX; ring
    rw [hid]; nlinarith [sx0.1, sx0.2, sx2.1, sx2.2, sx4.1, sx4.2]
  have hea : 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    unfold twoEulerAY
    have t0 : 16 ≤ 2 * x 0 * x 1 * x 2 := by nlinarith [mul_le_mul h0.1 h1.1 (by norm_num) (by linarith)]
    have t1 : 8 ≤ x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) := by nlinarith [sx1.1, sx2.1, sx3.2]
    have t2 : -(25 / 10 : ℝ) * x 1 ≤ x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) := by nlinarith [sx0.1, sx2.1, sx4.2]
    have t3 : -(25 / 10 : ℝ) * x 2 ≤ x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) := by nlinarith [sx0.1, sx1.1, sx5.2]
    linarith
  have ht0 : -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
      (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1 := by
    have hden : 0 < x 0 * (Real.sqrt (deltaXY x) * 2) := by
      have : 0 < Real.sqrt (deltaXY x) := Real.sqrt_pos.mpr (by linarith)
      nlinarith
    have hneg : -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr (le_of_lt hden))
    linarith
  exact ⟨fun i => by match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith, hD, hu1, hu2, hu3, hea, ht0⟩

theorem boxB_mem_vec6 {b : CBox6}
    (hb : b = ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(301 : Int), 99⟩ ⟨(301 : Int), 99⟩,
               vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(3237 : Int), 999⟩ ⟨(3237 : Int), 999⟩⟩)
    {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000) :
    (tBox b).mem (vec6 y1 y2 y3 2 y5 y6) := by
  subst hb; intro i
  fin_cases i <;> (dsimp [tBox, vec6]; simp only [qrToQ_def]; norm_num; first | done | (constructor <;> linarith))

/-! ## 3. Core Master Lemmas: `Q5 < ∂taum/∂y5`, `0 < Q5`, `P_3D < taum_3D`, `evalTaumLb ≤ taum` -/

theorem tm1_q5_pos_proved {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000) :
    0 < evalQ5 tm1Q5 y1 y2 y3 y5 y6 := by
  have hsound := checkLpTreeFlat56_sound [mkTm1_Q5PosAdapter tm1Q5]
    [fun x => evalQ5 tm1Q5 (x 0) (x 1) (x 2) (x 4) (x 5)] none tm1_q5_pos_box rfl
    (by intro idx mk F hmk hF; match idx with
      | 0 => injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact mkTm1_Q5PosAdapter_sound tm1Q5 tm1_q5_pos_box tm1Q5_deg tm1Q5_nz
      | n + 1 => simp at hmk)
    tm1_q5_pos_tree [] tm1_q5_pos_box (fun _ h => h) tm1_q5_pos_ok
  have hx := boxB_mem_vec6 (b := tm1_q5_pos_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound (vec6 y1 y2 y3 2 y5 y6) hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  subst hFm; simpa [vec6] using hFp

theorem tm1_q5_slope_proved {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000) :
    0 < q5SlopeTarget tm1Q5 (vec6 y1 y2 y3 2 y5 y6) := by
  have hsound := checkLpTreeFlat56_sound [mkTm1_Q5SlopeAdapter tm1Q5]
    [q5SlopeTarget tm1Q5] none tm1_q5_slope_box rfl
    (by intro idx mk F hmk hF; match idx with
      | 0 => injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact mkTm1_Q5SlopeAdapter_sound tm1Q5 tm1_q5_slope_box tm1Q5_deg tm1Q5_nz
      | n + 1 => simp at hmk)
    tm1_q5_slope_tree [] tm1_q5_slope_box (fun _ h => h) tm1_q5_slope_ok
  have hx := boxB_mem_vec6 (b := tm1_q5_slope_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound (vec6 y1 y2 y3 2 y5 y6) hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  subst hFm; exact hFp

/-- Exact `HasDerivAt` of `taum` in `y5` on Box B, simplified to `num1 * y2 * y5 / (2 * v5 * (16 - v5) * √Δ)`! -/
theorem taum_hasDerivAt_y5_boxB {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000) :
    let v4 := xrr y2 y3 2
    let v5 := xrr y1 y3 y5
    let v6 := xrr y1 y2 y6
    let dVal := num1 (rho y2) (rho y3) (rho y1) v5 v6 v4 * y2 * y5 /
      (2 * (v5 * ((16 - v5) * Real.sqrt (deltaXY (vec6 y1 y2 y3 2 y5 y6)))))
    HasDerivAt (fun t => taum y1 y2 y3 2 t y6) dVal y5 ∧ evalQ5 tm1Q5 y1 y2 y3 y5 y6 < dVal := by
  have hg := tm1_boxB_geom (vec6 y1 y2 y3 2 y5 y6) h1 h2 h3 ⟨le_refl 2, le_refl 2⟩ h5 h6
  have hdY : 0 < deltaY y1 y2 y3 2 y5 y6 := by unfold deltaY; exact lt_of_lt_of_le (by norm_num) hg.2.1
  have hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) := hg.2.2.2.2.1
  have hderiv := taumCombo_hasDerivAt_y5 0 y1 y2 y3 2 y5 y6 (by linarith) (by linarith) (by linarith) (by linarith) hdY hu5
  simp only [zero_mul, add_zero] at hderiv
  have hcyc : deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 2) =
      deltaX 4 4 4 (xrr y2 y3 2) (xrr y1 y3 y5) (xrr y1 y2 y6) := by unfold deltaX; ring
  have hdel_xrr := delta_x_xrr_p22 y1 y2 y3 2 y5 y6 (by linarith) (by linarith) (by linarith)
  have hsq_xrr : Real.sqrt (deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 2)) =
      (8 / (y1 * y2 * y3)) * Real.sqrt (deltaY y1 y2 y3 2 y5 y6) := by
    rw [hcyc, hdel_xrr, show 64 * deltaY y1 y2 y3 2 y5 y6 / (y1 * y2 * y3) ^ 2 =
      (8 / (y1 * y2 * y3)) ^ 2 * deltaY y1 y2 y3 2 y5 y6 by ring]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)))]
  have hx5 := (xrr_bounds_2_p22 y1 y3 y5 (by linarith) (by linarith) (by linarith)).mp hu5
  have hsD_pos : 0 < Real.sqrt (deltaXY (vec6 y1 y2 y3 2 y5 y6)) := Real.sqrt_pos.mpr (by linarith [hg.2.1])
  have hden_pos : 0 < 2 * (xrr y1 y3 y5 * ((16 - xrr y1 y3 y5) * Real.sqrt (deltaXY (vec6 y1 y2 y3 2 y5 y6)))) := by
    have h16 : 0 < 16 - xrr y1 y3 y5 := by linarith [hx5.2]
    have hx5p : 0 < xrr y1 y3 y5 := hx5.1
    positivity
  have hderiv_eq : HasDerivAt (fun t => taum y1 y2 y3 2 t y6)
      (num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 2) * y2 * y5 /
        (2 * (xrr y1 y3 y5 * ((16 - xrr y1 y3 y5) * Real.sqrt (deltaXY (vec6 y1 y2 y3 2 y5 y6)))))) y5 := by
    refine hderiv.congr_deriv ?_
    rw [hsq_xrr]
    have hD_eq : deltaY y1 y2 y3 2 y5 y6 = deltaXY (vec6 y1 y2 y3 2 y5 y6) := rfl
    rw [hD_eq]
    have hy1n : y1 ≠ 0 := by linarith
    have hy2n : y2 ≠ 0 := by linarith
    have hy3n : y3 ≠ 0 := by linarith
    have hv5n : xrr y1 y3 y5 ≠ 0 := ne_of_gt hx5.1
    have h16n : 16 - xrr y1 y3 y5 ≠ 0 := ne_of_gt (by linarith [hx5.2])
    have hsn : Real.sqrt (deltaXY (vec6 y1 y2 y3 2 y5 y6)) ≠ 0 := ne_of_gt hsD_pos
    field_simp
  refine ⟨hderiv_eq, ?_⟩
  have hsl := tm1_q5_slope_proved h1 h2 h3 h5 h6
  unfold q5SlopeTarget at hsl; dsimp [vec6] at hsl
  rw [lt_div_iff₀ hden_pos]; linarith

/-- FTC step in `y5`: `taum(y1,y2,y3,2,3.01,y6) + evalIntQ5(y1,y2,y3,y5,y6) ≤ taum(y1,y2,y3,2,y5,y6)`! -/
theorem taum_ge_y5_301_add_int {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000) :
    taum y1 y2 y3 2 (301 / 100) y6 + evalIntQ5 tm1Q5 y1 y2 y3 y5 y6 ≤ taum y1 y2 y3 2 y5 y6 := by
  let g : ℝ → ℝ := fun t => taum y1 y2 y3 2 t y6 - evalIntQ5 tm1Q5 y1 y2 y3 t y6
  have hmono : MonotoneOn g (Set.Icc (301 / 100 : ℝ) (3237 / 1000)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      have hd1 := (taum_hasDerivAt_y5_boxB h1 h2 h3 ht h6).1
      have hd2 := evalIntQ5_hasDerivAt tm1Q5 y1 y2 y3 t y6
      exact (hd1.sub hd2).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (301 / 100 : ℝ) (3237 / 1000) := interior_subset ht
      have hd1 := (taum_hasDerivAt_y5_boxB h1 h2 h3 ht' h6).1
      have hd2 := evalIntQ5_hasDerivAt tm1Q5 y1 y2 y3 t y6
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (301 / 100 : ℝ) (3237 / 1000) := interior_subset ht
      obtain ⟨hd1, hgt⟩ := taum_hasDerivAt_y5_boxB h1 h2 h3 ht' h6
      have hd2 := evalIntQ5_hasDerivAt tm1Q5 y1 y2 y3 t y6
      have hdg : HasDerivAt g _ t := hd1.sub hd2
      rw [hdg.deriv]; linarith
  have hle := hmono ⟨le_refl _, by norm_num⟩ h5 h5.1
  dsimp only [g] at hle
  rw [evalIntQ5_at_301] at hle; linarith

/-- Strict monotonicity of `taum` in `y5` on Box B (`taum(..., 3.01, y6) ≤ taum(..., y5, y6)`). -/
theorem taum_mono_y5_boxB {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000) :
    taum y1 y2 y3 2 (301 / 100) y6 ≤ taum y1 y2 y3 2 y5 y6 := by
  have hmono : MonotoneOn (fun t => taum y1 y2 y3 2 t y6) (Set.Icc (301 / 100 : ℝ) (3237 / 1000)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht; exact (taum_hasDerivAt_y5_boxB h1 h2 h3 ht h6).1.continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (301 / 100 : ℝ) (3237 / 1000) := interior_subset ht
      exact (taum_hasDerivAt_y5_boxB h1 h2 h3 ht' h6).1.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (301 / 100 : ℝ) (3237 / 1000) := interior_subset ht
      obtain ⟨hd1, hgt⟩ := taum_hasDerivAt_y5_boxB h1 h2 h3 ht' h6
      have hpos := tm1_q5_pos_proved h1 h2 h3 ht' h6
      rw [hd1.deriv]; linarith
  exact hmono ⟨le_refl _, by norm_num⟩ h5 h5.1

/-- 3D master lower bound `P_3D(y1, y2, y3) < taum(y1, y2, y3, 2, 3.01, 3.01)`! -/
theorem tm1_p3d_proved {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) :
    evalPoly3D tm1Mono3 (vec6 y1 y2 y3 2 (301 / 100) (301 / 100)) < taum y1 y2 y3 2 (301 / 100) (301 / 100) := by
  have hbox_g : ∀ x, (tBox tm1_p3d_box).mem x →
      (∀ i : Fin 6, 0 < x i) ∧ 0 < deltaXY x ∧
      -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1 ∧
      0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧
      0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
      0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ∧
      0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    intro x hx
    have hb : (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
        (2 ≤ x 3 ∧ x 3 ≤ 2) ∧ (301 / 100 ≤ x 4 ∧ x 4 ≤ 3237 / 1000) ∧ (301 / 100 ≤ x 5 ∧ x 5 ≤ 3237 / 1000) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := hx 0; dsimp [tBox, tm1_p3d_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 1; dsimp [tBox, tm1_p3d_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 2; dsimp [tBox, tm1_p3d_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 3; dsimp [tBox, tm1_p3d_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 4; dsimp [tBox, tm1_p3d_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 5; dsimp [tBox, tm1_p3d_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
    have g := tm1_boxB_geom x hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    exact ⟨g.1, by linarith [g.2.1], g.2.2.2.2.2.2, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_TaumMinusP3DAdapter tm1Mono3]
    [fun x => taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - evalPoly3D tm1Mono3 x] none tm1_p3d_box rfl
    (by intro idx mk F hmk hF; match idx with
      | 0 => injection hmk with hmk; injection hF with hF; subst hmk; subst hF
             exact mkTm1_TaumMinusP3DAdapter_sound tm1Mono3 tm1_p3d_box tm1Mono3_deg
               (fun x hx => (hbox_g x hx).1) (fun x hx => (hbox_g x hx).2.1)
               (fun x hx => (hbox_g x hx).2.2.1) (fun x hx => (hbox_g x hx).2.2.2.1)
               (fun x hx => (hbox_g x hx).2.2.2.2.1) (fun x hx => (hbox_g x hx).2.2.2.2.2.1)
               (fun x hx => (hbox_g x hx).2.2.2.2.2.2)
      | n + 1 => simp at hmk)
    tm1_p3d_tree [(1, 2)] tm1_p3d_box (fun _ h => h) tm1_p3d_ok
  have hord : ∀ a b c : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) → (2 ≤ c ∧ c ≤ 63 / 25) → b ≤ c →
      evalPoly3D tm1Mono3 (vec6 a b c 2 (301 / 100) (301 / 100)) < taum a b c 2 (301 / 100) (301 / 100) := by
    intro a b c ha hb hc hbc
    have hx : (tBox tm1_p3d_box).mem (vec6 a b c 2 (301 / 100) (301 / 100)) := by
      intro i; fin_cases i <;>
        (dsimp [tBox, tm1_p3d_box, vec6]; simp only [qrToQ_def]; norm_num; first | done | (constructor <;> linarith))
    obtain ⟨F, hFm, hFp⟩ := hsound (vec6 a b c 2 (301 / 100) (301 / 100)) hx (by simp [vec6, hbc]) trivial
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
    subst hFm; dsimp [vec6] at hFp; linarith
  by_cases h23 : y2 ≤ y3
  · exact hord y1 y2 y3 h1 h2 h3 h23
  · have h := hord y1 y3 y2 h1 h3 h2 (le_of_not_ge h23)
    rw [evalPoly3D_tm1Mono3_sym23, taum_swap23_56] at h; exact h

/-- **Master Theorem `M_T11_BOXB13`**: `evalTaumLb tm1Mono3 tm1Q5 x < taum y1 y2 y3 2 y5 y6` on ALL of Box B! -/
theorem taum_gt_evalTaumLb_boxB {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000) :
    evalTaumLb tm1Mono3 tm1Q5 (vec6 y1 y2 y3 2 y5 y6) < taum y1 y2 y3 2 y5 y6 := by
  have hp3 := tm1_p3d_proved h1 h2 h3
  have hs1 := taum_ge_y5_301_add_int h1 h2 h3 h5 ⟨le_refl _, by norm_num⟩
  have hs2 := taum_ge_y5_301_add_int h1 h3 h2 h6 h5
  rw [taum_swap23_56 y1 y2 y3 2 y5 (301 / 100), taum_swap23_56 y1 y2 y3 2 y5 y6] at hs2
  unfold evalTaumLb; dsimp [vec6] at hp3 ⊢
  have hp3' : evalPoly3D tm1Mono3 (vec6 y1 y2 y3 2 y5 y6) = evalPoly3D tm1Mono3 (vec6 y1 y2 y3 2 (301 / 100) (301 / 100)) := by
    simp [evalPoly3D, vec6]
  rw [hp3']; linarith

theorem tm1_d135_lt260_proved {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000) :
    delta135H0Target (vec6 y1 y2 y3 2 y5 y6) < 260 := by
  have hsound := checkLpTreeFlat56_sound [mkTm1_D135Lt260Adapter]
    [fun x => 260 - delta135H0Target x] none tm1_d135_lt260_box rfl
    (by intro idx mk F hmk hF; match idx with
      | 0 => injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact mkTm1_D135Lt260Adapter_sound tm1_d135_lt260_box
      | n + 1 => simp at hmk)
    tm1_d135_lt260_tree [] tm1_d135_lt260_box (fun _ h => h) tm1_d135_lt260_ok
  have hx := boxB_mem_vec6 (b := tm1_d135_lt260_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound (vec6 y1 y2 y3 2 y5 y6) hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  subst hFm; linarith

theorem tm1_d126_lt260_proved {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000) (h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000) :
    delta126H0Target (vec6 y1 y2 y3 2 y5 y6) < 260 := by
  have h := tm1_d135_lt260_proved h1 h3 h2 h6 h5
  have heq : delta126H0Target (vec6 y1 y2 y3 2 y5 y6) = delta135H0Target (vec6 y1 y3 y2 2 y6 y5) := by
    unfold delta126H0Target delta135H0Target; dsimp [vec6]; unfold deltaX; ring
  rw [heq]; exact h

theorem delta126_eq_target (x : Fin 6 → ℝ) :
    yOfX (delta126x_t11 (4 * h0 * h0) 4 4) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = delta126H0Target x := by
  unfold yOfX delta126x_t11 delta126H0Target; norm_num [h0]

theorem delta135_eq_target (x : Fin 6 → ℝ) :
    yOfX (delta135x_t11 (4 * h0 * h0) 4 4) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = delta135H0Target x := by
  unfold yOfX delta135x_t11 delta135H0Target; norm_num [h0]

theorem lin135_eq_target (x : Fin 6 → ℝ) :
    ((0.012 : ℝ) + (0.01 : ℝ) * ((2.52 : ℝ) * 2 - x 0 - x 2)) * (4.47 : ℝ) = lin135Target x := by
  unfold lin135Target; ring

end Kepler.Nli.Masters.TM1_BoxB13
