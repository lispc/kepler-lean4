/-
Cohesive submodule `Kepler.Text.Packing.PA21.EulerGamma3` (split from `PackingAuto21`).
-/
module

public import Kepler.Text.Packing.PA21.GrkCell3
public import Kepler.Text.Trig.EulerAssembly

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Matrix

/-! ## `atn2`, `dihXf`, `solY`, and `gamma3f` Bridge -/

private theorem mi_atn2_pos_x {a b : ℝ} (ha : 0 < a) : atn2 a b = Real.arctan (b / a) := by
  rw [atn2]; split_ifs with h1 h2 h3
  · rfl
  · rw [show a / b = (b / a)⁻¹ by field_simp, Real.arctan_inv_of_pos (div_pos h2 ha)]; ring
  · have hxy : a / b < 0 := div_neg_of_pos_of_neg ha h3
    have hinv := Real.arctan_inv_of_neg hxy; rw [inv_div] at hinv; exact hinv.symm
  · exact absurd (by rw [show b = 0 by linarith]; simpa using ha) h1

private theorem mi_atn2_pos_y {x y : ℝ} (hy : 0 < y) :
    atn2 x y = Real.pi / 2 - Real.arctan (x / y) := by
  rw [atn2]; split_ifs with h1
  · have hinv := Real.arctan_inv_of_pos (div_pos hy (by linarith [le_abs_self y]))
    rw [inv_div] at hinv; linarith
  · rfl

private theorem mi_dihXf_sym2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 = dihXf x1 x5 x6 x4 x2 x3 := by
  have hd : deltaX x1 x5 x6 x4 x2 x3 = deltaX x1 x2 x3 x4 x5 x6 := by simp only [deltaX]; ring
  have hd4 : deltaX4 x1 x5 x6 x4 x2 x3 = deltaX4 x1 x2 x3 x4 x5 x6 := by simp only [deltaX4]; ring
  simp only [dihXf, hd, hd4]

private theorem mi_dihXf_g1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 = dihXf x1 x3 x2 x4 x6 x5 := by
  have hd : deltaX x1 x3 x2 x4 x6 x5 = deltaX x1 x2 x3 x4 x5 x6 := by simp only [deltaX]; ring
  have hd4 : deltaX4 x1 x3 x2 x4 x6 x5 = deltaX4 x1 x2 x3 x4 x5 x6 := by simp only [deltaX4]; ring
  simp only [dihXf, hd, hd4]

private theorem mi_dihXf_2635 (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 = dihXf x1 x6 x5 x4 x3 x2 := by
  rw [mi_dihXf_g1, mi_dihXf_sym2]

private theorem mi_solX_cycle (x1 x2 x3 x4 x5 x6 : ℝ) :
    solX x1 x2 x3 x4 x5 x6 = solX x2 x3 x1 x5 x6 x4 := by simp only [solX]; ring

private theorem mi_solY_rot (a b c : ℝ) :
    solY a b (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) c =
      solX (b * b) 2 (a * a) 2 (c * c) 2 := by
  show solX (a * a) (b * b) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
    (Real.sqrt 2 * Real.sqrt 2) (c * c) = _
  rw [Real.mul_self_sqrt (by norm_num)]; exact mi_solX_cycle _ _ _ _ _ _

private theorem mi_dihY_rot (a b c : ℝ) :
    dihY a b (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) c =
      dihXf (a * a) 2 (c * c) 2 (b * b) 2 := by
  show dihXf (a * a) (b * b) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2)
    (Real.sqrt 2 * Real.sqrt 2) (c * c) = _
  rw [Real.mul_self_sqrt (by norm_num)]; exact mi_dihXf_sym2 _ _ _ _ _ _

theorem mi_p21e_dih_atn (x1 x2 x3 x4 x5 x6 : ℝ) (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.pi / 2 - Real.arctan (deltaX4 x1 x2 x3 x4 x5 x6
          / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
  unfold dihXf
  rw [mi_atn2_pos_x (Real.sqrt_pos.mpr (by positivity)), neg_div, Real.arctan_neg]; ring

theorem mi_p21e_dihalg (a d d4 D : ℝ) (ha : 0 < a) (hd : 0 < d) (hd4 : 0 < d4) (hD : D = d) :
    Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d))
      = Real.sqrt D * (Real.sqrt (4 * a) / d4 * matan (4 * a * d / d4 ^ 2)) := by
  set z : ℝ := Real.sqrt (4 * a * d) / d4
  have harg : 0 < 4 * a * d / d4 ^ 2 := by positivity
  have hsqd : Real.sqrt (4 * a * d / d4 ^ 2) = z := by
    rw [show 4 * a * d / d4 ^ 2 = z ^ 2 by
        simp only [z, div_pow]; rw [Real.sq_sqrt (by positivity)],
      Real.sqrt_sq (by positivity)]
  have hmat : matan (4 * a * d / d4 ^ 2) = Real.arctan z / z := by
    simp only [matan, harg.ne', harg, ↓reduceIte, hsqd]
  have hcomp : Real.arctan z = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d)) := by
    rw [show z = (d4 / Real.sqrt (4 * a * d))⁻¹ by simp only [z]; field_simp,
      Real.arctan_inv_of_pos (div_pos hd4 (Real.sqrt_pos.mpr (by positivity)))]
  rw [← hcomp, hmat, hD]
  have hsq : Real.sqrt d * Real.sqrt (4 * a) = Real.sqrt (4 * a * d) := by
    rw [mul_comm, ← Real.sqrt_mul (by positivity)]
  simp only [z]; field_simp [Real.sqrt_pos.mpr hd |>.ne', hd4.ne']; exact hsq.symm

private theorem mi_p21e_tri (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) : y4 * y4 < y5 * y5 + y6 * y6 := by
  obtain ⟨hlt4, -, -⟩ := mi_ETA_Y_LE_IMP_LT_ALL y4 y5 y6 h4 h4' h5 h5' h6 h6' het
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private theorem mi_p21e_sol_bridge (y1 y2 y3 : ℝ) (hy1 : 2 ≤ y1) (hy1' : y1 ≤ Real.sqrt 8)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ Real.sqrt 8) (hy3 : 2 ≤ y3) (hy3' : y3 ≤ Real.sqrt 8)
    (het : eta_y y1 y2 y3 < Real.sqrt 2) :
    solY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y3
      = Real.sqrt (deltaX 2 2 2 (y1 * y1) (y2 * y2) (y3 * y3))
        * solEulerXDivSqrtdelta (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨hlt1, hlt2, -⟩ := mi_ETA_Y_LE_IMP_LT_ALL y1 y2 y3 hy1 hy1' hy2 hy2' hy3 hy3' het
  obtain ⟨hups1, hDpos⟩ := mi_ETA_Y_BOUNDS y1 y2 y3 hy1 hy1' hy2 hy2' hy3 hy3' het
  have hdelta_eq : deltaX 2 2 2 (y1 * y1) (y2 * y2) (y3 * y3) =
      deltaX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by simp only [deltaX]; ring
  have hups_2 : ∀ {y : ℝ}, 2 ≤ y → y < Real.sqrt 8 → 0 < upsX (y * y) 2 2 := fun {y} hy hlt => by
    rw [show upsX (y * y) 2 2 = (y * y) * (8 - y * y) by simp only [upsX]; ring]
    exact mul_pos (by nlinarith) (by nlinarith)
  have heta312 : eta_y y3 y1 y2 < Real.sqrt 2 := by
    rwa [(mi_eta_y_sym y1 y2 y3).2, (mi_eta_y_sym y1 y3 y2).1] at het
  have htri3 := mi_p21e_tri y3 y1 y2 hy3 hy3' hy1 hy1' hy2 hy2' heta312
  have heuler_pos : 0 < ea1_eulerAX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by
    unfold ea1_eulerAX
    rw [Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith)]
    have h1 : 0 < y1 * y2 * Real.sqrt 2 := by positivity
    have h2 : 0 < y1 * (y2 * y2 + 2 - 2) / 2 := div_pos (mul_pos (by linarith) (by nlinarith)) two_pos
    have h3 : 0 < y2 * (y1 * y1 + 2 - 2) / 2 := div_pos (mul_pos (by linarith) (by nlinarith)) two_pos
    have h4 : 0 < Real.sqrt 2 * (y1 * y1 + y2 * y2 - y3 * y3) / 2 :=
      div_pos (mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith)) two_pos
    linarith
  rw [show solY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y3 =
      solX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) by simp only [solY, dihY, solX, hs2], hdelta_eq]
  exact ea4_euler_anchor6 _ _ 2 2 2 _ (by positivity) hups1
    (hups_2 hy2 hlt2) (hups_2 hy1 hlt1) heuler_pos (hdelta_eq ▸ hDpos)

private theorem mi_p21e_dih_bridge (y4 y5 y6 : ℝ) (hy4 : 2 ≤ y4) (hy4' : y4 ≤ Real.sqrt 8)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ Real.sqrt 8) (hy6 : 2 ≤ y6) (hy6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
  set a := y4 * y4; set b := y5 * y5; set c := y6 * y6
  have hapos : 0 < a := by nlinarith
  have hd : deltaX a 2 c 2 b 2 = deltaX 2 2 2 a b c := by simp only [deltaX]; ring
  have hdpos : 0 < deltaX a 2 c 2 b 2 :=
    hd ▸ (mi_ETA_Y_BOUNDS y4 y5 y6 hy4 hy4' hy5 hy5' hy6 hy6' het).2
  have hd4pos : 0 < deltaX4 a 2 c 2 b 2 := by
    rw [show deltaX4 a 2 c 2 b 2 = a * (b + c - a) by simp only [deltaX4]; ring]
    exact mul_pos hapos (by linarith [mi_p21e_tri y4 y5 y6 hy4 hy4' hy5 hy5' hy6 hy6' het])
  rw [mi_dihY_rot, mi_p21e_dih_atn a 2 c 2 b 2 hapos hdpos]
  exact mi_p21e_dihalg a (deltaX a 2 c 2 b 2) (deltaX4 a 2 c 2 b 2) (deltaX 2 2 2 a b c)
    hapos hdpos hd4pos hd.symm

private theorem mi_solE_swap (y1 y2 y3 : ℝ) (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) :
    solEulerXDivSqrtdelta (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3)
      = solEulerXDivSqrtdelta (y2 * y2) 2 (y1 * y1) 2 (y3 * y3) 2 := by
  have hmul : ∀ p : ℝ, Real.sqrt ((y1 * y1) * (y2 * y2) * 2) = y1 * y2 * Real.sqrt 2 := fun _ => by
    rw [show (y1 * y1) * (y2 * y2) * 2 = (y1 * y2) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg h1 h2)]
  have hD : deltaX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) =
      deltaX (y2 * y2) 2 (y1 * y1) 2 (y3 * y3) 2 := by simp only [deltaX]; ring
  unfold solEulerXDivSqrtdelta; dsimp only
  rw [Real.sqrt_mul_self h1, Real.sqrt_mul_self h2,
    show (y2 * y2) * 2 * (y1 * y1) = (y1 * y1) * (y2 * y2) * 2 by ring, hmul 0, hD]
  have hA : y1 * y2 * Real.sqrt 2 + y1 * (y2 * y2 + 2 - 2) / 2 +
      y2 * (y1 * y1 + 2 - 2) / 2 + Real.sqrt 2 * (y1 * y1 + y2 * y2 - y3 * y3) / 2 =
    y1 * y2 * Real.sqrt 2 + y2 * (2 + y1 * y1 - 2) / 2 +
      Real.sqrt 2 * (y2 * y2 + y1 * y1 - y3 * y3) / 2 + y1 * (y2 * y2 + 2 - 2) / 2 := by ring
  rw [hA]

theorem mi_gamma3fXDivSqrtdelta_unfold (m4 m5 m6 x1 x2 x3 x4 x5 x6 : ℝ) :
    gamma3fXDivSqrtdelta m4 m5 m6 x1 x2 x3 x4 x5 x6
      = 1 / 12
        - (2 * mm1 / Real.pi) * (solEulerXDivSqrtdelta x5 2 x4 2 x6 2
            + solEulerXDivSqrtdelta x6 2 x5 2 x4 2
            + solEulerXDivSqrtdelta x4 2 x6 2 x5 2)
        + (8 * mm2 / Real.pi) * (lfun (Real.sqrt x4 * 0.5) * m4
              * dihXDivSqrtdeltaPosbranch x4 2 x6 2 x5 2
            + lfun (Real.sqrt x5 * 0.5) * m5
              * dihXDivSqrtdeltaPosbranch x5 2 x4 2 x6 2
            + lfun (Real.sqrt x6 * 0.5) * m6
              * dihXDivSqrtdeltaPosbranch x6 2 x5 2 x4 2) := by
  simp only [gamma3fXDivSqrtdelta, scalar6, uni, mk456, compose6, projX4, projX5, projX6,
    projY4, projY5, projY6, constant6, two6, rotate4, rotate5, rotate6,
    Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  ring

theorem mi_gamma3f_gamma3f_x_div_sqrtdelta (a b c y4 y5 y6 : ℝ)
    (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6) (h4' : y4 ≤ 2 * Real.sqrt 2)
    (h5' : y5 ≤ 2 * Real.sqrt 2) (h6' : y6 ≤ 2 * Real.sqrt 2)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    gamma3f y4 y5 y6 (Real.sqrt 2) lmfun
      = gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) (h0cut y6) a b c
          (y4 * y4) (y5 * y5) (y6 * y6)
        * Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8a : y4 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h4'
  have h8b : y5 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h5'
  have h8c : y6 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h6'
  have heta234 : eta_y y5 y6 y4 < Real.sqrt 2 := by
    rwa [(mi_eta_y_sym y4 y5 y6).1, (mi_eta_y_sym y5 y4 y6).2] at het
  have heta342 : eta_y y6 y4 y5 < Real.sqrt 2 := by
    rwa [(mi_eta_y_sym y4 y5 y6).2, (mi_eta_y_sym y4 y6 y5).1] at het
  have hDc2 : deltaX 2 2 2 (y5 * y5) (y6 * y6) (y4 * y4) =
      deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by simp only [deltaX]; ring
  have hDc3 : deltaX 2 2 2 (y6 * y6) (y4 * y4) (y5 * y5) =
      deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by simp only [deltaX]; ring
  have hS1 := mi_p21e_sol_bridge y4 y5 y6 h4 h8a h5 h8b h6 h8c het
  have hS2 := hDc2 ▸ mi_p21e_sol_bridge y5 y6 y4 h5 h8b h6 h8c h4 h8a heta234
  have hS3 := hDc3 ▸ mi_p21e_sol_bridge y6 y4 y5 h6 h8c h4 h8a h5 h8b heta342
  have hT1 := mi_p21e_dih_bridge y4 y5 y6 h4 h8a h5 h8b h6 h8c het
  have hT2 := hDc2 ▸ mi_p21e_dih_bridge y5 y6 y4 h5 h8b h6 h8c h4 h8a heta234
  have hT3 := hDc3 ▸ mi_p21e_dih_bridge y6 y4 y5 h6 h8c h4 h8a h5 h8b heta342
  rw [mi_solE_swap y4 y5 y6 (by linarith) (by linarith)] at hS1
  rw [mi_solE_swap y5 y6 y4 (by linarith) (by linarith)] at hS2
  rw [mi_solE_swap y6 y4 y5 (by linarith) (by linarith)] at hS3
  rw [mi_gamma3fXDivSqrtdelta_unfold, Real.sqrt_mul_self (by linarith),
    Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith)]
  unfold gamma3f vol3f vol3r volY volXf
  rw [hs2, mi_lmfun_h0cut y4, mi_lmfun_h0cut y5, mi_lmfun_h0cut y6,
    show y4 * 0.5 = y4 / 2 by ring, show y5 * 0.5 = y5 / 2 by ring,
    show y6 * 0.5 = y6 / 2 by ring, hS1, hS2, hS3, hT1, hT2, hT3]
  ring

/-! ## `gamma3f_sym` and `REAL_WLOG_SIMPLEX_3d` -/

theorem mi_gamma3f_sym (y4 y5 y6 : ℝ) :
    gamma3f y4 y5 y6 (Real.sqrt 2) lmfun = gamma3f y4 y6 y5 (Real.sqrt 2) lmfun ∧
      gamma3f y4 y5 y6 (Real.sqrt 2) lmfun = gamma3f y5 y6 y4 (Real.sqrt 2) lmfun := by
  have hsol12 : ∀ u v w : ℝ, solY u v (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) w =
      solY v u (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) w := fun u v w => by
    unfold solY dihY
    rw [mi_dihXf_g1 (v * v), mi_dihXf_g1 (u * u), mi_dihXf_g1 (Real.sqrt 2 * Real.sqrt 2)]; ring
  have hdih23 : ∀ u v w : ℝ, dihY u v (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) w =
      dihY u w (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) v := fun u v w => mi_dihXf_2635 ..
  have hV1 : vol3r y4 y5 y6 (Real.sqrt 2) = vol3r y4 y6 y5 (Real.sqrt 2) := by
    unfold vol3r volY volXf; congr 2; simp only [deltaX]; ring
  have hV2 : vol3r y4 y5 y6 (Real.sqrt 2) = vol3r y5 y6 y4 (Real.sqrt 2) := by
    unfold vol3r volY volXf; congr 2; simp only [deltaX]; ring
  constructor
  · unfold gamma3f vol3f
    rw [hV1, hsol12 y4 y6 y5, hsol12 y6 y5 y4, hsol12 y5 y4 y6,
      hdih23 y4 y5 y6, hdih23 y6 y5 y4, hdih23 y5 y4 y6]; ring
  · unfold gamma3f vol3f; rw [hV2]; ring

theorem mi_REAL_WLOG_SIMPLEX_3d {P : ℝ → ℝ → ℝ → Prop}
    (h1 : ∀ y4 y5 y6 : ℝ, P y4 y5 y6 ↔ P y4 y6 y5)
    (h2 : ∀ y4 y5 y6 : ℝ, P y4 y5 y6 ↔ P y5 y6 y4)
    (h3 : ∀ y4 y5 y6 : ℝ, y6 ≤ y5 → y5 ≤ y4 → P y4 y5 y6)
    (y4 y5 y6 : ℝ) : P y4 y5 y6 := by
  rcases le_total y5 y4 with h54 | h45 <;> rcases le_total y6 y5 with h65 | h56
  · exact h3 y4 y5 y6 h65 h54
  · rcases le_total y6 y4 with h64 | h46
    · rw [h1]; exact h3 y4 y6 y5 h56 h64
    · rw [h2, h2]; exact h3 y6 y4 y5 h54 h46
  · rcases le_total y6 y4 with h64 | h46
    · rw [h2, h1]; exact h3 y5 y4 y6 h64 h45
    · rw [h2]; exact h3 y5 y6 y4 h46 h65
  · rw [h2, h2, h1]; exact h3 y6 y5 y4 h45 h56

/-! ## `lindihpi` Channel -/

theorem mi_dih_gt_pi2 {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (hdih : Real.pi / 2 < dihXf x1 x2 x3 x4 x5 x6) :
    deltaX4 x1 x2 x3 x4 x5 x6 < 0 := by
  have hsqrt : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := Real.sqrt_pos.mpr (by positivity)
  have h0 : 0 < atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) := by unfold dihXf at hdih; linarith
  rw [mi_atn2_pos_x hsqrt] at h0
  rcases div_pos_iff.mp (Real.arctan_pos.mp h0) with ⟨hpos, -⟩ | ⟨-, hneg⟩ <;> linarith

private theorem mi_dihXf_pi_sub_arctan {x1 x2 x3 x4 x5 x6 : ℝ}
    (hd4 : deltaX4 x1 x2 x3 x4 x5 x6 < 0) :
    dihXf x1 x2 x3 x4 x5 x6 =
      Real.pi - Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        / -(deltaX4 x1 x2 x3 x4 x5 x6)) := by
  unfold dihXf; rw [mi_atn2_pos_y (neg_pos.mpr hd4)]; ring

theorem mi_lindihpi_lt {u x1 x2 x3 x4 x5 x6 : ℝ} (hu : |u| < Real.pi / 2)
    (h1 : 0 < x1) (hd4 : deltaX4 x1 x2 x3 x4 x5 x6 < 0) :
    (dihXf x1 x2 x3 x4 x5 x6 < Real.pi - u ↔
      -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6
        < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
  have _ := h1
  have htpos : 0 < -(deltaX4 x1 x2 x3 x4 x5 x6) := neg_pos.mpr hd4
  rw [mi_dihXf_pi_sub_arctan hd4, sub_lt_sub_iff_left,
    ← Real.strictMonoOn_tan.lt_iff_lt (abs_lt.mp hu) (Real.arctan_mem_Ioo _),
    Real.tan_arctan, lt_div_iff₀ htpos]
  rw [show Real.tan u * -(deltaX4 x1 x2 x3 x4 x5 x6) =
    -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6 by ring]

theorem mi_lindihpi_gt {u x1 x2 x3 x4 x5 x6 : ℝ} (hu : |u| < Real.pi / 2)
    (h1 : 0 < x1) (hd4 : deltaX4 x1 x2 x3 x4 x5 x6 < 0) :
    (Real.pi - u < dihXf x1 x2 x3 x4 x5 x6 ↔
      Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        < -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6) := by
  have _ := h1
  have htpos : 0 < -(deltaX4 x1 x2 x3 x4 x5 x6) := neg_pos.mpr hd4
  rw [mi_dihXf_pi_sub_arctan hd4, sub_lt_sub_iff_left,
    ← Real.strictMonoOn_tan.lt_iff_lt (Real.arctan_mem_Ioo _) (abs_lt.mp hu),
    Real.tan_arctan, div_lt_iff₀ htpos]
  rw [show Real.tan u * -(deltaX4 x1 x2 x3 x4 x5 x6) =
    -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6 by ring]

theorem mi_lindihpi_lt_y {a y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1) (ha : 0 < a)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0) :
    (dihY y1 y2 y3 y4 y5 y6 < Real.pi - Real.arctan a ↔
      a ^ 2 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6
        < 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6) := by
  have hcore := mi_lindihpi_lt (u := Real.arctan a)
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩)
    (mul_pos hy1 hy1) hd4
  rw [Real.tan_arctan] at hcore
  refine hcore.trans ?_
  have hA0 : 0 ≤ 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := by positivity
  change -a * delta4Y y1 y2 y3 y4 y5 y6 < Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ↔ _
  rw [← sq_lt_sq₀ (by nlinarith) (Real.sqrt_nonneg _), Real.sq_sqrt hA0]
  show (-a * delta4Y y1 y2 y3 y4 y5 y6) ^ 2 < 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 ↔
    a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2 < 4 * (y1 * y1 * deltaY y1 y2 y3 y4 y5 y6)
  rw [show (-a * delta4Y y1 y2 y3 y4 y5 y6) ^ 2 = a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2 by ring,
    mul_assoc]

theorem mi_lindihpi_gt_y {a y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1) (ha : 0 < a)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0) :
    (Real.pi - Real.arctan a < dihY y1 y2 y3 y4 y5 y6 ↔
      4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6
        < a ^ 2 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6) := by
  have hcore := mi_lindihpi_gt (u := Real.arctan a)
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩)
    (mul_pos hy1 hy1) hd4
  rw [Real.tan_arctan] at hcore
  refine hcore.trans ?_
  have hA0 : 0 ≤ 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := by positivity
  change Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) < -a * delta4Y y1 y2 y3 y4 y5 y6 ↔ _
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by nlinarith), Real.sq_sqrt hA0]
  show 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 < (-a * delta4Y y1 y2 y3 y4 y5 y6) ^ 2 ↔
    4 * (y1 * y1 * deltaY y1 y2 y3 y4 y5 y6) < a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2
  rw [show (-a * delta4Y y1 y2 y3 y4 y5 y6) ^ 2 = a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2 by ring,
    mul_assoc]

/-! ## `pack_nonlinear_non_ox3q1h` Bank Projections -/

theorem proj_bank_IXPOTPA (h : pack_nonlinear_non_ox3q1h) : bank_IXPOTPA := h.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_TXQTPVC (h : pack_nonlinear_non_ox3q1h) : bank_TXQTPVC := h.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_TEWNSCJ (h : pack_nonlinear_non_ox3q1h) : bank_TEWNSCJ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_6096597438b (h : pack_nonlinear_non_ox3q1h) : bank_6096597438b := h.2.2.2.1
theorem proj_bank_6096597438a (h : pack_nonlinear_non_ox3q1h) : bank_6096597438a := h.2.2.2.2.1
theorem proj_bank_1965189142a (h : pack_nonlinear_non_ox3q1h) : bank_1965189142a := h.2.2.2.2.2.1
theorem proj_bank_1965189142x34 (h : pack_nonlinear_non_ox3q1h) : bank_1965189142x34 := h.2.2.2.2.2.2.1
theorem proj_bank_JSPEVYT (h : pack_nonlinear_non_ox3q1h) : bank_JSPEVYT := h.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA4003532128a (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA4003532128a := h.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA3725403817 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA3725403817 := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEAv24003532128 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEAv24003532128 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_PEMKWU (h : pack_nonlinear_non_ox3q1h) : bank_PEMKWU := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA5400790175b (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5400790175b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA5400790175a (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5400790175a := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA3848804089 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA3848804089 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA5814748276 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5814748276 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA6206775865 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA6206775865 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA5653753305 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5653753305 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGW9455898160 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW9455898160 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_FWGKMBZ (h : pack_nonlinear_non_ox3q1h) : bank_FWGKMBZ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_FHBVYXZb (h : pack_nonlinear_non_ox3q1h) : bank_FHBVYXZb := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_FHBVYXZa (h : pack_nonlinear_non_ox3q1h) : bank_FHBVYXZa := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_FHBVYXZv2a (h : pack_nonlinear_non_ox3q1h) : bank_FHBVYXZv2a := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA2134082733 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA2134082733 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_2_2 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_2_2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_2_1 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_2_1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_2_0 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_2_0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_1_2 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_1_2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_1_1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA1_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_1_0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_QITNPEA9939613598 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA9939613598 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGW7274157868a (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW7274157868a := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGWb (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGWb := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGW1738910218a2 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW1738910218a2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGW7080972881a2 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW7080972881a2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_BIXPCGW6652007036a2 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW6652007036a2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_GLFVCVK4y4subcrit (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4y4subcrit := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_GLFVCVK4y4supercrit (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4y4supercrit := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_GLFVCVK4y4crit (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4y4crit := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_GLFVCVK4a8328676778 (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4a8328676778 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_GLFVCVK4 (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_MKFKQWUhalfwt (h : pack_nonlinear_non_ox3q1h) : bank_MKFKQWUhalfwt := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_MKFKQWU (h : pack_nonlinear_non_ox3q1h) : bank_MKFKQWU := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_1_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_1_1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_1_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_1_0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_1_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_0_1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_1_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_0_0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_0_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_1_1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_0_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_1_0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_0_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_0_1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_1_0_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_0_0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_1_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_1_1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_1_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_1_0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_1_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_0_1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_1_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_0_0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_0_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_1_1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_0_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_1_0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_0_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_0_1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF4_0_0_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_0_0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_ZTGIJCF0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_GCKBQEA (h : pack_nonlinear_non_ox3q1h) : bank_GCKBQEA := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem proj_bank_RQWUDDU (h : pack_nonlinear_non_ox3q1h) : bank_RQWUDDU := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ## `gamma3_x_gamma3f` and `cell3_from_ineq_thm` -/

theorem mi_gamma3_x_gamma3f (a b c y4 y5 y6 : ℝ)
    (h4 : 2 * hminus ≤ y4) (h5 : 2 ≤ y5) (h5' : y5 ≤ 2 * hminus)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2 * hminus) :
    gamma3f y4 y5 y6 (Real.sqrt 2) lmfun
      = gamma3X (h0cut y4) a b c (y4 * y4) (y5 * y5) (y6 * y6) := by
  have h2le4 : (2 : ℝ) ≤ y4 := mi_two_le_two_hminus.trans h4
  have h05 : ∀ z : ℝ, z * 0.5 = z / 2 := fun z => by ring
  have hc5 : h0cut y5 = 1 := p21_h0cutA y5 (h5'.trans mi_two_hminus_le_two_h0)
  have hc6 : h0cut y6 = 1 := p21_h0cutA y6 (h6'.trans mi_two_hminus_le_two_h0)
  have hvol3f : vol3f456 (h0cut y4) a b c (y4 * y4) (y5 * y5) (y6 * y6) =
      (2 * mm1 / Real.pi) * (solX (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2
        + solX (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2 + solX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2)
      - (8 * mm2 / Real.pi) * (lfun (Real.sqrt (y4 * y4) * 0.5) * h0cut y4 * dihXf (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
        + lfun (Real.sqrt (y5 * y5) * 0.5) * dihXf (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2
        + lfun (Real.sqrt (y6 * y6) * 0.5) * dihXf (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2) := by
    simp only [vol3f456, scalar6, uni, mk456, compose6, projX4, projX5, projX6,
      projY4, projY5, projY6, constant6, two6, rotate4, rotate5, rotate6,
      Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring
  show vol3r y4 y5 y6 (Real.sqrt 2) - vol3f y4 y5 y6 (Real.sqrt 2) lmfun =
    volXf 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) - vol3f456 (h0cut y4) a b c (y4 * y4) (y5 * y5) (y6 * y6)
  rw [hvol3f, Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith),
    Real.sqrt_mul_self (by linarith), h05, h05, h05]
  unfold vol3r volY vol3f
  rw [Real.mul_self_sqrt (by norm_num), mi_solY_rot, mi_solY_rot, mi_solY_rot,
    mi_dihY_rot, mi_dihY_rot, mi_dihY_rot,
    mi_lmfun_h0cut y4, mi_lmfun_h0cut y5, mi_lmfun_h0cut y6, hc5, hc6, mul_one, mul_one]

private theorem p21_cell3_core (h_wt0 : bank_QZECFICwt0) (h_corner : bank_QZECFICwt0corner)
    (h_sqrt8 : bank_QZECFICwt0sqrt8) (h_wt1 : bank_QZECFICwt1) (h_wt2 : bank_QZECFICwt2A)
    (h_ciht : bank_CIHTIUM)
    (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2) (h6' : y6 ≤ 2 * Real.sqrt 2)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) (h65 : y6 ≤ y5) (h54 : y5 ≤ y4) :
    0 ≤ gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) (h0cut y6) 1 1 1
      (y4 * y4) (y5 * y5) (y6 * y6) := by
  have b4 : y4 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h4'
  have b5 : y5 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h5'
  have b6 : y6 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h6'
  have hups := (mi_ETA_Y_BOUNDS y4 y5 y6 h4 b4 h5 b5 h6 b6 het).1
  have hq0 : 0 ≤ (y4 * y4) * (y5 * y5) * (y6 * y6) / upsX (y4 * y4) (y5 * y5) (y6 * y6) :=
    div_nonneg (by positivity) hups.le
  have het2 : eta_y y4 y5 y6 ^ 2 < 2 := by
    rw [show eta_y y4 y5 y6 ^ 2 = (y4 * y4) * (y5 * y5) * (y6 * y6) /
      upsX (y4 * y4) (y5 * y5) (y6 * y6) from Real.sq_sqrt hq0]
    exact (mi_sqrt_lt_sqrt2 hq0).1 het
  have hdih := mi_dih_y_div_sqrtdelta_pos y4 y5 y6 h4 h5 h6 h4' h5' h6' het
  have hproj : ∀ m4 m5 m6 v1 v2 v3 : ℝ, yOfX (gamma3fXDivSqrtdelta m4 m5 m6) v1 v2 v3 y4 y5 y6 =
      gamma3fXDivSqrtdelta m4 m5 m6 1 1 1 (y4 * y4) (y5 * y5) (y6 * y6) :=
    fun m4 m5 m6 _ _ _ => mi_gamma3fXDivSqrtdelta_arg3 m4 m5 m6 ..
  rcases le_or_gt y4 (2 * hminus) with hk4 | hk4
  · have h5k : y5 ≤ 2 * hminus := h54.trans hk4
    have h6k : y6 ≤ 2 * hminus := h65.trans h5k
    rw [p21_h0cutA y4 (hk4.trans mi_two_hminus_le_two_h0),
      p21_h0cutA y5 (h5k.trans mi_two_hminus_le_two_h0),
      p21_h0cutA y6 (h6k.trans mi_two_hminus_le_two_h0), ← hproj 1 1 1 1 1 1]
    rcases le_or_gt (2.01 : ℝ) y4 with h201 | h201
    · exact (h_wt0 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h201 hk4 h5 h5k h6 h6k).le
    · exact h_corner 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
        h4 h201.le h5 (by linarith) h6 (by linarith)
  · have h6k : y6 < 2 * hminus := lt_of_not_ge fun hh =>
      (h_ciht 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hk4.le b4 (hh.trans h65) b5 hh b6).not_ge het2.le
    rw [p21_h0cutA y6 (h6k.le.trans mi_two_hminus_le_two_h0)]
    rcases le_or_gt (2 * hminus) y5 with h5k | h5k
    · rcases h_wt2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hk4.le b4 h5k b5 h6 h6k.le with hcon | hcon
      · rw [← hproj _ _ 1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)]; linarith
      · linarith
    · rw [p21_h0cutA y5 (h5k.le.trans mi_two_hminus_le_two_h0)]
      rcases le_or_gt (2 * hplus) y4 with h4p | h4p
      · rcases h_sqrt8 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
            h4p b4 h5 h5k.le h6 h6k.le with hcon | hcon
        · rw [p21_h0cutB y4 (by linarith [p21_h0_lt_hplus]), ← hproj 0 1 1 1 1 1]; exact hcon.le
        · linarith
      · rcases h_wt1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6
            le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hk4.le h4p.le h5 h5k.le h6 h6k.le with hcon | hcon
        · rw [← hproj _ 1 1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)]; linarith
        · linarith

theorem cell3_from_ineq_thm : cell3_bank → cell3_from_ineq := by
  rintro ⟨h_wt0, h_corner, h_sqrt8, h_wt1, h_wt2, h_ciht, -⟩ y4 y5 y6 h4 h5 h6 h4' h5' h6' het
  let P : ℝ → ℝ → ℝ → Prop := fun a b c =>
    2 ≤ a → 2 ≤ b → 2 ≤ c → a ≤ 2 * Real.sqrt 2 → b ≤ 2 * Real.sqrt 2 →
      c ≤ 2 * Real.sqrt 2 → eta_y a b c < Real.sqrt 2 → 0 ≤ gamma3f a b c (Real.sqrt 2) lmfun
  have h1 : ∀ a b c, P a b c ↔ P a c b := fun a b c => by
    constructor <;> intro h ha hb hc ha' hb' hc' heta
    · rw [← (mi_gamma3f_sym a b c).1]
      exact h ha hc hb ha' hc' hb' ((mi_eta_y_sym a b c).2 ▸ heta)
    · rw [← (mi_gamma3f_sym a c b).1]
      exact h ha hc hb ha' hc' hb' ((mi_eta_y_sym a b c).2.symm ▸ heta)
  have h2 : ∀ a b c, P a b c ↔ P b c a := fun a b c => by
    have heta_cyc : eta_y a b c = eta_y b c a :=
      (mi_eta_y_sym a b c).1.trans (mi_eta_y_sym b a c).2
    constructor <;> intro h ha hb hc ha' hb' hc' heta
    · rw [← (mi_gamma3f_sym a b c).2]; exact h hc ha hb hc' ha' hb' (heta_cyc.symm ▸ heta)
    · rw [(mi_gamma3f_sym a b c).2]; exact h hb hc ha hb' hc' ha' (heta_cyc ▸ heta)
  exact mi_REAL_WLOG_SIMPLEX_3d h1 h2 (fun a b c hcb hba ha hb hc ha' hb' hc' heta => by
    rw [mi_gamma3f_gamma3f_x_div_sqrtdelta 1 1 1 a b c ha hb hc ha' hb' hc' heta]
    exact mul_nonneg (p21_cell3_core h_wt0 h_corner h_sqrt8 h_wt1 h_wt2 h_ciht
      a b c ha hb hc ha' hb' hc' heta hcb hba) (Real.sqrt_nonneg _))
    y4 y5 y6 h4 h5 h6 h4' h5' h6' het

/-- HOL `TSKAJXY_statement_special_case` (TSKAJXY2.hl:80-88). -/
def TSKAJXY_statement_special_case : Prop :=
  ∀ (V X : Set V3), saturated V → Packing V → X ∈ mcellSet V →
    ¬(∃ i ul, barV V 3 ul ∧ (i = 1 ∨ i = 2) ∧ X = mcell i V ul) →
    criticalEdgeX V X = ∅ → gammaX V X lmfun ≥ 0

end Kepler.Text
