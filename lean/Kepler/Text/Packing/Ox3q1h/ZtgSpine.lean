/-
Kepler.Text.Packing.Ox3q1h.ZtgSpine — Modular `OXLZLEZ` / 3q1h cell-cluster layer.
-/
module

public import Kepler.Text.Packing.Ox3q1h.OxMerge

@[expose] public section

/-!
# Symmetry Kit and `ZTG4` Spine Cluster Inequalities (`Kepler.Text.Packing.Ox3q1h.ZtgSpine`)

Provides 6-edge symmetry identities for `rhoX`, `deltaX`, `rad2Y`, `dihY`,
`beta_bumpA_y`, and `gamma4fgcy`, proves the `GLFVCVK4` / `ZTG4` quarter-spine
bounds (`ztg4w1_gamma_pos`), and discharges the `real_model_ztg4` and `qx` clauses
of the real cell-cluster model.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

theorem rhoX_sym23P25 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x3 x2 x4 x6 x5 := by unfold rhoX; ring

theorem rhoX_sym26P25 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x6 x5 x4 x3 x2 := by unfold rhoX; ring

theorem deltaX_sym23P25 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 :=
  p25w4_deltaX_sym23 x1 x2 x3 x4 x5 x6

theorem rad2YP25_sym23P25 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y3 y2 y4 y6 y5 :=
  p25w4_rad2YP25_sym23 y1 y2 y3 y4 y5 y6

theorem rad2YP25_sym26P25 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y6 y5 y4 y3 y2 := by
  unfold rad2YP25 rad2XP25 rad2X; rw [rhoX_sym26P25, p25w4_deltaX_sym26]

theorem dihY_sym23P25 (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a c b d g e :=
  p25w4_dihY_sym23 a b c d e g

theorem dihY_sym26P25 (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a g e d c b :=
  p25w4_dihY_sym26 a b c d e g

theorem beta_bumpA_y_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) :
    beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = beta_bumpA_yP25 y1 y6 y5 y4 y3 y2 := by
  simp only [beta_bumpA_yP25]; ring

theorem gamma4fgcy_sym23P25 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y3 y2 y4 y6 y5 f :=
  p25w4_gamma4fgcy_sym23 y1 y2 y3 y4 y5 y6 f

private theorem p25w5_bump_mem (h : ℝ) (hlo : hminus ≤ h) (hhi : h ≤ hplus) :
    (0 : ℝ) ≤ bump h ∧ bump h ≤ 0.005 := by
  have hm := mi_hminus_prop.1; have hhp : hplus = 1.3254 := rfl; have hh0 : h0 = 1.26 := rfl
  have hp2 : (0 : ℝ) < (hplus - h0) ^ 2 := by norm_num [hhp, hh0]
  have hsq : (h - h0) ^ 2 ≤ (hplus - h0) ^ 2 := by
    have : 0 ≤ ((hplus - h0) - (h - h0)) * ((hplus - h0) + (h - h0)) := mul_nonneg (by linarith) (by linarith)
    linarith [show ((hplus - h0) - (h - h0)) * ((hplus - h0) + (h - h0)) = (hplus - h0) ^ 2 - (h - h0) ^ 2 by ring]
  have ht0 := div_nonneg (sq_nonneg (h - h0)) hp2.le
  have ht1 := (div_le_one hp2).mpr hsq
  unfold bump; constructor <;> linarith

theorem betaBumpLb_le_beta_bumpA_yP25 (y1 y2 y3 y4 y5 y6 : ℝ) :
    betaBumpLb ≤ beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 := by
  simp only [beta_bumpA_yP25]
  split_ifs with k1 _ _ k4 _ _
  · have := p25w5_bump_mem (y1 / 2) (by linarith [k1.1]) (by linarith [k1.2])
    have := p25w5_bump_mem (y4 / 2) (by linarith [k4.1]) (by linarith [k4.2])
    have : betaBumpLb = -0.005 := rfl; linarith
  all_goals norm_num [betaBumpLb]

theorem ineq_approxA_ztg4P25 (g : ℝ) (w t : ℕ) (m spine betaA rad2 : ℝ)
    (hgw : g / (w : ℝ) ≤ g / (t : ℝ)) (hbm : m * betaBumpLb ≤ betaA)
    (hcase : g / (w : ℝ) + m * betaBumpLb > spine ∨ rad2 > 2) :
    g / (t : ℝ) + betaA > spine ∨ rad2 > 2 :=
  hcase.imp (fun h => by linarith) id

theorem gamma_wtP25 (g : ℝ) (w t : ℕ) (hg : 0 ≤ g) (ht : t ≤ w) (htp : 0 < t) :
    g / (w : ℝ) ≤ g / (t : ℝ) := by
  rw [div_le_div_iff₀ (by exact_mod_cast lt_of_lt_of_le htp ht) (by exact_mod_cast htp)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hg

theorem ztg4w1_quarter_norm2hh (y1 y2 y3 y4 y5 y6 : ℝ)
    (h : norm2hh y1 y2 y3 y4 y5 y6 < (hplus - hminus) ^ 2) :
    criticalEdgeY y1 ∧ y2 < 2 * hminus ∧ y3 < 2 * hminus ∧ y4 < 2 * hminus ∧
      y5 < 2 * hminus ∧ y6 < 2 * hminus := by
  have hm := mi_hminus_prop.1; have hm13 := mi_hminus_prop.2.1; have hhp : hplus = 1.3254 := rfl
  have hdif : ∀ u v : ℝ, 0 ≤ u → u ≤ v → u ^ 2 ≤ v ^ 2 := fun u v hu hv => by
    nlinarith
  have hsq3 : (hplus - hminus) ^ 2 ≤ (2 * hminus - 2) ^ 2 := hdif _ _ (by linarith) (by linarith)
  unfold norm2hh at h
  have s1 := sq_nonneg (y1 - hminus - hplus); have s2 := sq_nonneg (y2 - 2)
  have s3 := sq_nonneg (y3 - 2); have s4 := sq_nonneg (y4 - 2)
  have s5 := sq_nonneg (y5 - 2); have s6 := sq_nonneg (y6 - 2)
  have hsub : ∀ y : ℝ, (y - 2) ^ 2 < (hplus - hminus) ^ 2 → y < 2 * hminus := fun y hy => by
    by_contra hge; linarith [hdif _ _ (by linarith) (by linarith : 2 * hminus - 2 ≤ y - 2)]
  have h1 : (y1 - hminus - hplus) ^ 2 < (hplus - hminus) ^ 2 := by linarith
  have h1' : (y1 - 2 * hminus) * (y1 - 2 * hplus) < 0 := by
    linarith [show (y1 - hminus - hplus) ^ 2 - (hplus - hminus) ^ 2 =
      (y1 - 2 * hminus) * (y1 - 2 * hplus) by ring]
  refine ⟨⟨by by_contra hc; nlinarith, by by_contra hc; nlinarith⟩,
    hsub y2 (by linarith), hsub y3 (by linarith), hsub y4 (by linarith),
    hsub y5 (by linarith), hsub y6 (by linarith)⟩

theorem ztg4w1_bumpA_nonneg (y1 y2 y3 y4 y5 y6 : ℝ)
    (hd : ¬ criticalEdgeY y1 ∨ criticalEdgeY y2 ∨ 2 * hminus ≤ y3 ∨
      2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6 ∨ ¬ criticalEdgeY y4) :
    (0 : ℝ) ≤ beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 := by
  simp only [beta_bumpA_yP25]
  split_ifs with k1 _ _ k4 _ _
  · rcases hd with h | ⟨h, _⟩ | h | h | h | h <;> first | exact absurd k1 h | exact absurd k4 h | linarith
  all_goals norm_num

theorem ztg4w1_gamma_pos (hG4 : bank_GLFVCVK4) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8) (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2)
    (hany : 2 * hminus ≤ y3 ∨ 2 * hminus ≤ y4 ∨ 2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6) :
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  rcases hG4 y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' with
    hg | hn | hr
  · exact hg
  · obtain ⟨-, -, h3, h4, h5, h6⟩ := ztg4w1_quarter_norm2hh y1 y2 y3 y4 y5 y6 hn
    rcases hany with h | h | h | h <;> linarith
  · exact absurd hr (not_lt.mpr hrad.le)

theorem ztg4w1_finish (y1 y2 y3 y4 y5 y6 : ℝ) (g : ℝ) (w : ℕ) (m : ℝ)
    (hgw : g / (w : ℝ) ≤ g / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ))
    (hbm : m * betaBumpLb ≤ beta_bumpA_yP25 y1 y2 y3 y4 y5 y6)
    (hcase : g / (w : ℝ) + m * betaBumpLb > aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    g / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) + beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 :=
  (ineq_approxA_ztg4P25 g w _ m _ _ _ hgw hbm hcase).resolve_right (not_lt.mpr hrad.le)

theorem ztg4w1_wlog4 (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (h23 : ∀ a b c d e g : ℝ, P a b c d e g → P a c b d g e)
    (h26 : ∀ a b c d e g : ℝ, P a b c d e g → P a g e d c b)
    (hmin : ∀ a b c d e g : ℝ, b ≤ c → b ≤ e → b ≤ g → P a b c d e g)
    (y1 y2 y3 y4 y5 y6 : ℝ) : P y1 y2 y3 y4 y5 y6 := by
  have h53 : ∀ a b c d e g : ℝ, P a b c d e g → P a e g d b c := fun _ _ _ _ _ _ h => h26 _ _ _ _ _ _ (h23 _ _ _ _ _ _ h)
  rcases le_total y2 y3 with h32 | h23l <;> rcases le_total y5 y6 with h56 | h65
  · rcases le_total y2 y5 with h25 | h52 <;> [exact hmin _ _ _ _ _ _ h32 h25 (h25.trans h56); exact h53 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h56 h52 (h52.trans h32))]
  · rcases le_total y2 y6 with h26l | h62 <;> [exact hmin _ _ _ _ _ _ h32 (h26l.trans h65) h26l; exact h26 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h65 (h62.trans h32) h62)]
  · rcases le_total y3 y5 with h35 | h53r <;> [exact h23 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h23l (h35.trans h56) h35); exact h53 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h56 (h53r.trans h23l) h53r)]
  · rcases le_total y3 y6 with h36 | h63 <;> [exact h23 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h23l h36 (h36.trans h65)); exact h26 _ _ _ _ _ _ (hmin _ _ _ _ _ _ h65 h63 (h63.trans h23l))]

def ztg4w1_P (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    rad2YP25 y1 y2 y3 y4 y5 y6 < 2 →
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6

theorem gamma4fgcy_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y6 y5 y4 y3 y2 f := by
  have hvol : volY y1 y2 y3 y4 y5 y6 = volY y1 y6 y5 y4 y3 y2 := by
    unfold volY volXf; rw [p25w4_deltaX_sym26]
  unfold gamma4fgcyP25 vol4fP25 solY
  rw [hvol, p25w4_dihY_sym26 y1 y6 y5 y4 y3 y2, p25w4_dihY_sym23 y6 y5 y1 y3 y2 y4,
    p25w4_dihY_sym23 y5 y1 y6 y2 y4 y3, p25w4_dihY_sym26 y1 y3 y2 y4 y6 y5,
    p25w4_dihY_sym23 y3 y2 y1 y6 y5 y4, p25w4_dihY_sym23 y2 y1 y3 y5 y4 y6,
    p25w4_dihY_sym23 y4 y3 y5 y1 y6 y2, p25w4_dihY_sym23 y3 y5 y4 y6 y2 y1,
    p25w4_dihY_sym23 y5 y4 y3 y2 y1 y6, p25w4_dihY_sym23 y4 y6 y2 y1 y3 y5,
    p25w4_dihY_sym23 y6 y2 y4 y3 y5 y1, p25w4_dihY_sym23 y2 y4 y6 y5 y1 y3,
    p25w4_dihY_sym23 y4 y5 y3 y1 y2 y6]
  ring

theorem ztg4w1_step1
    (hmain : ∀ (y1 y2 y3 y4 y5 y6 : ℝ),
      2 * hminus ≤ y1 → y1 ≤ 2 * hplus → 2 ≤ y2 → y2 ≤ Real.sqrt 8 →
      2 ≤ y3 → y3 ≤ Real.sqrt 8 → 2 ≤ y4 → y4 ≤ Real.sqrt 8 →
      2 ≤ y5 → y5 ≤ Real.sqrt 8 → 2 ≤ y6 → y6 ≤ Real.sqrt 8 →
      y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → rad2YP25 y1 y2 y3 y4 y5 y6 < 2 →
      gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
          beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6)
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8) (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 := by
  refine ztg4w1_wlog4 ztg4w1_P ?_ ?_ ?_ y1 y2 y3 y4 y5 y6
      hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' hrad
  · intro a b c d e g h ha ha' hc hc' hb hb' hd hd' hg hg' he he' hr
    rw [← gamma4fgcy_sym23P25 a b c d e g lmfun, ← wtcount6_y_sym23 a b c d e g,
      ← beta_bumpA_y_sym23 a b c d e g, ← dihY_sym23P25 a b c d e g]
    rw [rad2YP25_sym23P25] at hr
    exact h ha ha' hb hb' hc hc' hd hd' he he' hg hg' hr
  · intro a b c d e g h ha ha' hg hg' he he' hd hd' hc hc' hb hb' hr
    rw [← gamma4fgcy_sym26 a b c d e g lmfun, ← wtcount6_y_sym26 a b c d e g,
      ← beta_bumpA_y_sym26 a b c d e g, ← dihY_sym26P25 a b c d e g]
    rw [rad2YP25_sym26P25] at hr
    exact h ha ha' hb hb' hc hc' hd hd' he he' hg hg' hr
  · exact fun a b c d e g h1 h2 h3 ha ha' hb hb' hc hc' hd hd' he he' hg hg' hr =>
      hmain a b c d e g ha ha' hb hb' hc hc' hd hd' he he' hg hg' h1 h2 h3 hr

theorem ztg4w1_y2bound (hM : bank_MKFKQWU) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8)
    (hmin3 : y2 ≤ y3) (hmin5 : y2 ≤ y5) (hmin6 : y2 ≤ y6)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) : y2 < 2 * hminus := by
  let _ := hb2; let _ := hb3; let _ := hb5; let _ := hb6
  by_contra h2ge
  have h2lo : 2 * hminus ≤ y2 := not_lt.mp h2ge
  exact absurd (hM y1 y2 y3 y4 y5 y6 hb1 hb1' h2lo hb2' (h2lo.trans hmin3) hb3' hb4 hb4'
    (h2lo.trans hmin5) hb5' (h2lo.trans hmin6) hb6') (not_lt.mpr hrad.le)

theorem ztg4w1_ind_le (y : ℝ) : (if criticalEdgeY y then (1 : ℕ) else 0) ≤ 1 := by
  split_ifs <;> omega

theorem ztg4w1_main (hM : bank_MKFKQWU) (hG4 : bank_GLFVCVK4)
    (hZ1111 : bank_ZTGIJCF4_1_1_1_1) (hZ1110 : bank_ZTGIJCF4_1_1_1_0)
    (hZ1101 : bank_ZTGIJCF4_1_1_0_1) (hZ1100 : bank_ZTGIJCF4_1_1_0_0)
    (hZ1011 : bank_ZTGIJCF4_1_0_1_1) (hZ1010 : bank_ZTGIJCF4_1_0_1_0)
    (hZ1001 : bank_ZTGIJCF4_1_0_0_1) (hZ1000 : bank_ZTGIJCF4_1_0_0_0)
    (hZ0111 : bank_ZTGIJCF4_0_1_1_1) (hZ0110 : bank_ZTGIJCF4_0_1_1_0)
    (hZ0101 : bank_ZTGIJCF4_0_1_0_1) (hZ0100 : bank_ZTGIJCF4_0_1_0_0)
    (hZ0011 : bank_ZTGIJCF4_0_0_1_1) (hZ0010 : bank_ZTGIJCF4_0_0_1_0)
    (hZ0001 : bank_ZTGIJCF4_0_0_0_1) (hZ0000 : bank_ZTGIJCF4_0_0_0_0)
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8)
    (hmin3 : y2 ≤ y3) (hmin5 : y2 ≤ y5) (hmin6 : y2 ≤ y6)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 := by
  have h2 := ztg4w1_y2bound hM y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4'
    hb5 hb5' hb6 hb6' hmin3 hmin5 hmin6 hrad
  have hc1 : criticalEdgeY y1 := ⟨hb1, hb1'⟩
  have hn2 : ¬ criticalEdgeY y2 := fun d => absurd h2 (not_lt.mpr d.1)
  have htp : 0 < wtcount6Y y1 y2 y3 y4 y5 y6 := by simp [wtcount6Y, wtcount3Y, hc1]
  have hgamma := ztg4w1_gamma_pos hG4 y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4'
    hb5 hb5' hb6 hb6' hrad
  let dec (y : ℝ) : {b : Bool // if b then 2 * hminus ≤ y else y < 2 * hminus} :=
    if h : 2 * hminus ≤ y then ⟨true, h⟩ else ⟨false, not_le.mp h⟩
  obtain ⟨b3, c3⟩ := dec y3; obtain ⟨b4, c4⟩ := dec y4
  obtain ⟨b5, c5⟩ := dec y5; obtain ⟨b6, c6⟩ := dec y6
  have hZ : bank_ZTGIJCF4tmpl b3.toNat b4.toNat b5.toNat b6.toNat :=
    match b3, b4, b5, b6 with
    | false, false, false, false => hZ0000 | false, false, false, true => hZ0001
    | false, false, true,  false => hZ0010 | false, false, true,  true => hZ0011
    | false, true,  false, false => hZ0100 | false, true,  false, true => hZ0101
    | false, true,  true,  false => hZ0110 | false, true,  true,  true => hZ0111
    | true,  false, false, false => hZ1000 | true,  false, false, true => hZ1001
    | true,  false, true,  false => hZ1010 | true,  false, true,  true => hZ1011
    | true,  true,  false, false => hZ1100 | true,  true,  false, true => hZ1101
    | true,  true,  true,  false => hZ1110 | true,  true,  true,  true => hZ1111
  have bnd : ∀ (b : Bool) (y : ℝ), 2 ≤ y → y ≤ Real.sqrt 8 →
      (if b then 2 * hminus ≤ y else y < 2 * hminus) →
      bank_ZTGIJCF4lo b.toNat ≤ y ∧ y ≤ bank_ZTGIJCF4hi b.toNat ∧
        (if criticalEdgeY y then (1 : ℕ) else 0) ≤ b.toNat := by
    rintro (_ | _) y hlo hhi hc
    · simp only [Bool.toNat_false, bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, ↓reduceIte] at hc ⊢
      exact ⟨hlo, hc.le, by simp [show ¬ criticalEdgeY y from fun d => absurd hc (not_lt.mpr d.1)]⟩
    · simp only [Bool.toNat_true, one_ne_zero, bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, ↓reduceIte] at hc ⊢
      exact ⟨hc, hhi, ztg4w1_ind_le y⟩
  obtain ⟨h3lo, h3hi, hw3⟩ := bnd b3 y3 hb3 hb3' c3
  obtain ⟨h4lo, h4hi, hw4⟩ := bnd b4 y4 hb4 hb4' c4
  obtain ⟨h5lo, h5hi, hw5⟩ := bnd b5 y5 hb5 hb5' c5
  obtain ⟨h6lo, h6hi, hw6⟩ := bnd b6 y6 hb6 hb6' c6
  have hin := hZ y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 h2.le h3lo h3hi h4lo h4hi h5lo h5hi h6lo h6hi
  have hmid : ∀ b : Bool, bankGenMid b.toNat = (b.toNat : ℝ) := fun b => by
    cases b <;> norm_num [bankGenMid]
  have hw_eq : (1 + bankGenMid b3.toNat + bankGenMid b4.toNat + bankGenMid b5.toNat +
      bankGenMid b6.toNat : ℝ) = ((1 + b3.toNat + b4.toNat + b5.toNat + b6.toNat : ℕ) : ℝ) := by
    rw [hmid b3, hmid b4, hmid b5, hmid b6]; push_cast; ring
  have hwtle : wtcount6Y y1 y2 y3 y4 y5 y6 ≤ 1 + b3.toNat + b4.toNat + b5.toNat + b6.toNat := by
    unfold wtcount6Y wtcount3Y; simp only [hc1, hn2, ↓reduceIte]; omega
  rw [hw_eq] at hin
  by_cases h0000 : b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0000
    simp only [Bool.toNat_false] at hin hwtle
    have hm0 : (if ((1 + 0 + 0 + 0 + 0 : ℕ) : ℝ) = 2 ∧ (0 : ℕ) = 1 then (1 : ℝ) else 0) = 0 := by norm_num
    rw [hm0] at hin
    refine ztg4w1_finish y1 y2 y3 y4 y5 y6 _ 1 0
      (by rw [show wtcount6Y y1 y2 y3 y4 y5 y6 = 1 by omega]) ?_ hin hrad
    have hn4 : ¬ criticalEdgeY y4 := fun d => absurd c4 (not_lt.mpr d.1)
    linarith [ztg4w1_bumpA_nonneg y1 y2 y3 y4 y5 y6 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr hn4)]
  · have hge : 2 * hminus ≤ y3 ∨ 2 * hminus ≤ y4 ∨ 2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6 := by
      rcases (show b3 = true ∨ b4 = true ∨ b5 = true ∨ b6 = true by
        revert h0000; cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide) with rfl | rfl | rfl | rfl <;>
        [exact Or.inl c3; exact Or.inr (Or.inl c4); exact Or.inr (Or.inr (Or.inl c5)); exact Or.inr (Or.inr (Or.inr c6))]
    have run := fun (w : ℕ) (m : ℝ) hbm hle h =>
      ztg4w1_finish y1 y2 y3 y4 y5 y6 _ w m (gamma_wtP25 _ w _ (hgamma hge).le hle htp) hbm h hrad
    by_cases h0100 : b3 = false ∧ b4 = true ∧ b5 = false ∧ b6 = false
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0100
      simp only [Bool.toNat_false, Bool.toNat_true] at hin hwtle
      rw [show (if ((1 + 0 + 1 + 0 + 0 : ℕ) : ℝ) = 2 ∧ True then (1 : ℝ) else 0) = 1 by norm_num] at hin
      exact run 2 1 (by linarith [betaBumpLb_le_beta_bumpA_yP25 y1 y2 y3 y4 y5 y6]) hwtle hin
    · have hm0 : (if ((1 + b3.toNat + b4.toNat + b5.toNat + b6.toNat : ℕ) : ℝ) = 2 ∧
          b4.toNat = 1 then (1 : ℝ) else 0) = 0 := by
        split_ifs with h2'
        · have h2n : 1 + b3.toNat + b4.toNat + b5.toNat + b6.toNat = 2 := by exact_mod_cast h2'.1
          exact absurd (by revert h2n; have := h2'.2; revert this; cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide) h0100
        · rfl
      rw [hm0] at hin
      have hdisj : ¬ criticalEdgeY y1 ∨ criticalEdgeY y2 ∨ 2 * hminus ≤ y3 ∨
          2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6 ∨ ¬ criticalEdgeY y4 := by
        rcases (show b3 = true ∨ b5 = true ∨ b6 = true ∨ b4 = false by
          revert h0100; cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide) with rfl | rfl | rfl | rfl
        · exact Or.inr <| Or.inr <| Or.inl c3
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inl c5
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl c6
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr fun d => absurd c4 (not_lt.mpr d.1)
      exact run _ 0 (by linarith [ztg4w1_bumpA_nonneg y1 y2 y3 y4 y5 y6 hdisj]) hwtle hin

theorem ztg4_ALT (hnl : pack_nonlinear_non_ox3q1h) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8) (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 :=
  ztg4w1_step1 (ztg4w1_main (proj_bank_MKFKQWU hnl) (proj_bank_GLFVCVK4 hnl)
      (proj_bank_ZTGIJCF4_1_1_1_1 hnl) (proj_bank_ZTGIJCF4_1_1_1_0 hnl)
      (proj_bank_ZTGIJCF4_1_1_0_1 hnl) (proj_bank_ZTGIJCF4_1_1_0_0 hnl)
      (proj_bank_ZTGIJCF4_1_0_1_1 hnl) (proj_bank_ZTGIJCF4_1_0_1_0 hnl)
      (proj_bank_ZTGIJCF4_1_0_0_1 hnl) (proj_bank_ZTGIJCF4_1_0_0_0 hnl)
      (proj_bank_ZTGIJCF4_0_1_1_1 hnl) (proj_bank_ZTGIJCF4_0_1_1_0 hnl)
      (proj_bank_ZTGIJCF4_0_1_0_1 hnl) (proj_bank_ZTGIJCF4_0_1_0_0 hnl)
      (proj_bank_ZTGIJCF4_0_0_1_1 hnl) (proj_bank_ZTGIJCF4_0_0_1_0 hnl)
      (proj_bank_ZTGIJCF4_0_0_0_1 hnl) (proj_bank_ZTGIJCF4_0_0_0_0 hnl))
    y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' hrad

theorem real_model_ztg4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      a_spine5 + b_spine5 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i h4
  rw [GG_MCELL_GENERAL V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 hr,
    c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
  obtain ⟨hb01, hb01', hb02, hlt02, hb03, hlt03, hb04, hlt04, hb06, hlt06, hb05, hlt05, hrad13, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have le8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := fun _ hq => by rw [mi_sqrt8_eq]; linarith
  exact (ztg4_ALT hnl _ _ _ _ _ _ hb01 hb01' hb02 (le8 _ hlt02) hb03 (le8 _ hlt03)
    hb04 (le8 _ hlt04) hb05 (le8 _ hlt05) hb06 (le8 _ hlt06) hrad13).le

theorem p25w8_gamma10_gamma11 (hnl : pack_nonlinear_non_ox3q1h) (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1lo : 2 * hminus ≤ y1) (h1hi : y1 ≤ 2 * hplus) (h2lo : 2 ≤ y2) (h2hi : y2 < 2 * hminus)
    (h3lo : 2 ≤ y3) (h3hi : y3 < 2 * hminus) (h4lo : 2 * hminus ≤ y4) (h4hi : y4 ≤ Real.sqrt 8)
    (h5lo : 2 ≤ y5) (h5hi : y5 < 2 * hminus) (h6lo : 2 ≤ y6) (h6hi : y6 < 2 * hminus)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    0.0057 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
      beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 + gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
  have h8 : ∀ y : ℝ, y < 2 * hminus → y ≤ Real.sqrt 8 := fun _ hy => hy.le.trans mi_two_hminus_le_sqrt8
  have hdelta : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    proj_bank_FWGKMBZ hnl y1 y2 y3 y4 y5 y6 h1lo h1hi h2lo (h8 _ h2hi) h3lo (h8 _ h3hi)
      (mi_two_le_two_hminus.trans h4lo) h4hi h5lo (h8 _ h5hi) h6lo (h8 _ h6hi)
  have h2le : (2 : ℝ) ≤ y1 := mi_two_le_two_hminus.trans h1lo
  have h2hm4 : 2 * hminus < 4 := by linarith [mi_hminus_prop.2.1]
  have h1lt4 : y1 < 4 := by
    have : 2 * hplus < 4 := by norm_num [hplus]
    linarith
  have hg3 : 0 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun :=
    cell3_from_ineq_thm (proj_cell3_bank hnl) y1 y2 y6 h2le h2lo h6lo
      (h1hi.trans mi_two_hplus_le_two_sqrt2) (h2hi.le.trans mi_two_hminus_le_two_sqrt2)
      (h6hi.le.trans mi_two_hminus_le_two_sqrt2)
      (Real.lt_sqrt_of_sq_lt (p25w8_rad2_eta2 y1 y2 y3 y4 y5 y6 h2le h2lo h6lo h1lt4
        (by linarith) (by linarith) hrad hdelta))
  have hgpos := ztg4w1_gamma_pos (proj_bank_GLFVCVK4 hnl) y1 y2 y3 y4 y5 y6 h1lo h1hi
    h2lo (h8 _ h2hi) h3lo (h8 _ h3hi) (mi_two_le_two_hminus.trans h4lo) h4hi
    h5lo (h8 _ h5hi) h6lo (h8 _ h6hi) hrad (Or.inr <| Or.inl h4lo)
  have hSub : 0.0057 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb +
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
    by_cases he134 : eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2
    · rcases proj_bank_QITNPEA5400790175b hnl y1 y2 y3 y4 y5 y6 h1lo h1hi
        h2lo h2hi.le h3lo h3hi.le h4lo h4hi h5lo h5hi.le h6lo h6hi.le with hq | hr | he <;>
        [linarith; exact absurd hr (not_lt.mpr hrad.le); linarith]
    · rcases proj_bank_QITNPEA5400790175a hnl y1 y2 y3 y4 y5 y6 h1lo h1hi
        h2lo h2hi.le h3lo h3hi.le h4lo h4hi h5lo h5hi.le h6lo h6hi.le with hq | hr | he <;>
        [linarith; exact absurd hr (not_lt.mpr hrad.le); exact absurd he he134]
  have hbm := betaBumpLb_le_beta_bumpA_yP25 y1 y2 y3 y4 y5 y6
  have hnc : ∀ y : ℝ, y < 2 * hminus → ¬ criticalEdgeY y := fun _ hy hc => absurd hy (not_lt.mpr hc.1)
  have hc1 : criticalEdgeY y1 := ⟨h1lo, h1hi⟩
  by_cases hc4 : criticalEdgeY y4 <;>
    (have hwt : wtcount6Y y1 y2 y3 y4 y5 y6 = if criticalEdgeY y4 then 2 else 1 := by
      simp [wtcount6Y, wtcount3Y, hc1, hnc _ h2hi, hnc _ h3hi, hc4, hnc _ h5hi, hnc _ h6hi]
     simp only [hwt, hc4, ↓reduceIte]; norm_num; linarith)

theorem real_model_gamma10 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
      ¬ cc_4 V u0 u1 f (i + 1)) →
      0.0057 ≤ gg_mcell V f u0 u1 i +
        gammaX V (ccCell V [u0, u1, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f (i + 1)]) := by
  intro i ⟨⟨h4, hnot⟩, ⟨⟨hd02, hd12⟩, hd03, hd13⟩, hno4'⟩
  obtain ⟨hb01, hb01', hb02, -, hb03, -, -, hlt04, hb06, -, hb05, -, hrad, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [GG_MCELL_GENERAL V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 hr,
    critical_weight1a V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4' ⟨hd03, hd13⟩,
    mcell3_gammaX_gamma3f V u0 u1 w0 n f (i + 1) hnl hp hs hr hnc hcey hsize hn hno4', mul_one,
    gamma4fgcy_sym23P25, wtcount6_y_sym23, beta_bumpA_y_sym23]
  exact p25w8_gamma10_gamma11 hnl _ _ _ _ _ _ hb01 hb01' hb03 hd03 hb02 hd02
    (by by_contra h; exact hnot ⟨hd02, hd12, hd03, hd13, not_le.mp h⟩)
    (by rw [mi_sqrt8_eq]; exact hlt04.le) hb06 hd12 hb05 hd13 (by rwa [← rad2YP25_sym23P25])

theorem real_model_gamma11 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f (i + 1) ∧ ¬ (dist u0 (f (i + 1)) < 2 * hminus ∧
        dist u1 (f (i + 1)) < 2 * hminus ∧ dist u0 (f (i + 1 + 1)) < 2 * hminus ∧
        dist u1 (f (i + 1 + 1)) < 2 * hminus ∧ dist (f (i + 1)) (f (i + 1 + 1)) < 2 * hminus)) ∧
      ((dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
        dist u0 (f (i + 1 + 1)) < 2 * hminus ∧ dist u1 (f (i + 1 + 1)) < 2 * hminus) ∧
      ¬ cc_4 V u0 u1 f i) →
      0.0057 ≤ gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u1, u0, f (i + 1)]) + gg_mcell V f u0 u1 (i + 1) := by
  intro i ⟨⟨h4, hnot⟩, ⟨⟨hd03, hd13⟩, hd04, hd14⟩, hno4⟩
  obtain ⟨hb01, hb01', hb02, -, hb03, -, -, hlt04, hb06, -, hb05, -, hrad, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4 ⟨hd03, hd13⟩,
    mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4,
    GG_MCELL_GENERAL V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey h4 hr,
    mul_one, add_comm]
  exact p25w8_gamma10_gamma11 hnl _ _ _ _ _ _ hb01 hb01' hb02 hd03 hb03 hd04
    (by by_contra h; exact hnot ⟨hd03, hd13, hd04, hd14, not_le.mp h⟩)
    (by rw [mi_sqrt8_eq]; exact hlt04.le) hb05 hd14 hb06 hd13 hrad

theorem leaf_CIHTIUM (V : Set V3) (u0 u1 u2 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hp : Packing V) (hs : saturated V) (hl' : leaf V [u0, u1, u2])
    (hcey : criticalEdgeY (dist u0 u1)) (hd1 : 2 * hminus ≤ dist u0 u2)
    (hd2 : 2 * hminus ≤ dist u1 u2) : False := by
  obtain ⟨-, -, -, -, -, hciht, -⟩ := hnl.1
  have hdom := LEAF_DOMAIN V [u0, u1, u2] hs hp hl'
  simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at hdom
  obtain ⟨-, -, -, -, hd12hi, hd02hi, hd01hi, heta⟩ := hdom
  have hgt : eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ^ 2 > 2 :=
    hciht 1 1 1 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hcey.1 (by rw [mi_sqrt8_eq]; linarith) hd1 (by rw [mi_sqrt8_eq]; linarith)
      hd2 (by rw [mi_sqrt8_eq]; linarith)
  have hnn : 0 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) := Real.sqrt_nonneg _
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]

private theorem p25w5_QITNPEA_9063653052 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hnl : pack_nonlinear_non_ox3q1h) (h1lo : 2 * hminus ≤ y1) (h1hi : y1 ≤ 2 * hplus)
    (h2lo : 2 ≤ y2) (h2hi : y2 < 2 * hminus) (h3lo : 2 * hminus ≤ y3) (h3hi : y3 ≤ Real.sqrt 8)
    (h4lo : 2 ≤ y4) (h4hi : y4 ≤ Real.sqrt 8) (h5lo : 2 ≤ y5) (h5hi : y5 < 2 * hminus)
    (h6lo : 2 ≤ y6) (h6hi : y6 < 2 * hminus) (hrad : yOfX rad2X y1 y2 y3 y4 y5 y6 < 2) :
    0.0057 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
  classical
  have hc1 : criticalEdgeY y1 := ⟨h1lo, h1hi⟩
  have hnc : ∀ y : ℝ, y < 2 * hminus → ¬ criticalEdgeY y := fun _ hy hc => absurd hy (not_lt.mpr hc.1)
  have hwtR : (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) =
      1 + (if criticalEdgeY y3 then (1 : ℝ) else 0) + (if criticalEdgeY y4 then (1 : ℝ) else 0) := by
    simp only [wtcount6Y, wtcount3Y, hc1, hnc _ h2hi, hnc _ h5hi, hnc _ h6hi, ↓reduceIte]
    push_cast; ring
  have go : ∀ d : ℝ,
      (gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / d > 0.0057 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2) →
      d = (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) →
      0.0057 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
    rintro d (h | h) rfl; exact h; exact absurd h (not_lt.mpr hrad.le)
  by_cases hc3 : criticalEdgeY y3 <;> by_cases hc4 : criticalEdgeY y4
  · exact go _ (proj_bank_QITNPEA1_1_1 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le hc3.1 hc3.2 hc4.1 hc4.2 h5lo h5hi.le h6lo h6hi.le) (by rw [hwtR]; norm_num [bankGenMid, hc3, hc4])
  · by_cases h4s : y4 < 2 * hminus
    · exact go _ (proj_bank_QITNPEA1_1_0 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le hc3.1 hc3.2 h4lo h4s.le h5lo h5hi.le h6lo h6hi.le) (by rw [hwtR]; simp [bankGenMid, hc3, hc4])
    · exact go _ (proj_bank_QITNPEA1_1_2 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le hc3.1 hc3.2 (by by_contra h; exact hc4 ⟨not_lt.mp h4s, le_of_not_ge h⟩) h4hi h5lo h5hi.le h6lo h6hi.le) (by rw [hwtR]; simp [bankGenMid, hc3, hc4])
  · exact go _ (proj_bank_QITNPEA1_2_1 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le (by by_contra h; exact hc3 ⟨h3lo, le_of_not_ge h⟩) h3hi hc4.1 hc4.2 h5lo h5hi.le h6lo h6hi.le) (by rw [hwtR]; norm_num [bankGenMid, hc3, hc4])
  · have h3big : 2 * hplus ≤ y3 := by by_contra h; exact hc3 ⟨h3lo, le_of_not_ge h⟩
    by_cases h4s : y4 < 2 * hminus
    · exact go _ (proj_bank_QITNPEA1_2_0 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le h3big h3hi h4lo h4s.le h5lo h5hi.le h6lo h6hi.le) (by rw [hwtR]; simp [bankGenMid, hc3, hc4])
    · exact go _ (proj_bank_QITNPEA1_2_2 hnl _ _ _ _ _ _ h1lo h1hi h2lo h2hi.le h3big h3hi (by by_contra h; exact hc4 ⟨not_lt.mp h4s, le_of_not_ge h⟩) h4hi h5lo h5hi.le h6lo h6hi.le) (by rw [hwtR]; simp [bankGenMid, hc3, hc4])

private theorem p25w5_wtcount6Y_perm (y1 y2 y3 y4 y5 y6 : ℝ) :
    wtcount6Y y1 y2 y3 y4 y5 y6 = wtcount6Y y1 y5 y6 y4 y2 y3 := by unfold wtcount6Y wtcount3Y; omega

private theorem p25w5_gamma4fgcy_perm (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y5 y6 y4 y2 y3 f := by
  rw [gamma4fgcy_sym23P25, gamma4fgcy_sym26]

private theorem p25w5_rad2YP25_perm (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y5 y6 y4 y2 y3 := by
  rw [rad2YP25_sym23P25, rad2YP25_sym26P25]

theorem real_model_gamma8 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      ¬ (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus)) →
      0.0057 ≤ gg_mcell V f u0 u1 i := by
  rintro i ⟨⟨h4, -⟩, ⟨hd02, hd12⟩, hnotboth⟩
  rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    (fun ⟨_, h3, h5, _⟩ => hnotboth ⟨h3, h5⟩) hr]
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, hd03hi, hd23lo, hd23hi, hd12lo, -, hd13lo, hd13hi, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have le8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := fun _ hq => by rw [mi_sqrt8_eq]; exact hq.le
  by_cases hB : dist u1 (f (i + 1)) < 2 * hminus
  · have hA : 2 * hminus ≤ dist u0 (f (i + 1)) := by by_contra h; exact hnotboth ⟨not_le.mp h, hB⟩
    exact (p25w5_QITNPEA_9063653052 _ _ _ _ _ _ hnl hlo1 hhi1 hd02lo hd02 hA (le8 _ hd03hi)
      hd23lo (le8 _ hd23hi) hd13lo hB hd12lo hd12 hrad2lt).le
  · have hA : dist u0 (f (i + 1)) < 2 * hminus := by
      by_contra h
      exact leaf_CIHTIUM V u0 u1 (f (i + 1)) hnl hp hs (LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr)
        hcey (not_lt.mp h) (not_lt.mp hB)
    rw [gamma4fgcy_sym26, wtcount6_y_sym26]
    exact (p25w5_QITNPEA_9063653052 _ _ _ _ _ _ hnl hlo1 hhi1 hd12lo hd12 (not_lt.mp hB)
      (le8 _ hd13hi) hd23lo (le8 _ hd23hi) hd03lo hA hd02lo hd02
      (by rwa [show yOfX rad2X _ _ _ _ _ _ = rad2YP25 _ _ _ _ _ _ from rfl, ← rad2YP25_sym26P25])).le

theorem real_model_gamma8b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
      ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)) →
      0.0057 ≤ gg_mcell V f u0 u1 i := by
  rintro i ⟨⟨h4, -⟩, ⟨hd03, hd13⟩, hnotboth⟩
  rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    (fun ⟨⟨h2, h6⟩, _⟩ => hnotboth ⟨h2, h6⟩) hr]
  obtain ⟨hlo1, hhi1, hd02lo, hd02hi, hd03lo, -, hd23lo, hd23hi, hd12lo, hd12hi, hd13lo, -, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have le8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := fun _ hq => by rw [mi_sqrt8_eq]; exact hq.le
  by_cases hC : dist u0 (f i) < 2 * hminus
  · have hD : 2 * hminus ≤ dist u1 (f i) := by by_contra h; exact hnotboth ⟨hC, not_le.mp h⟩
    rw [p25w5_gamma4fgcy_perm, p25w5_wtcount6Y_perm]
    exact (p25w5_QITNPEA_9063653052 _ _ _ _ _ _ hnl hlo1 hhi1 hd13lo hd13 hD (le8 _ hd12hi)
      hd23lo (le8 _ hd23hi) hd02lo hC hd03lo hd03
      (by rwa [show yOfX rad2X _ _ _ _ _ _ = rad2YP25 _ _ _ _ _ _ from rfl, ← p25w5_rad2YP25_perm])).le
  · have hD : dist u1 (f i) < 2 * hminus := by
      by_contra h
      exact leaf_CIHTIUM V u0 u1 (f i) hnl hp hs (LEAF_RANK_LEAF V u0 u1 w0 n f i hr)
        hcey (not_lt.mp hC) (not_lt.mp h)
    rw [gamma4fgcy_sym23P25, wtcount6_y_sym23]
    exact (p25w5_QITNPEA_9063653052 _ _ _ _ _ _ hnl hlo1 hhi1 hd03lo hd03 (not_lt.mp hC)
      (le8 _ hd02hi) hd23lo (le8 _ hd23hi) hd12lo hD hd13lo hd13
      (by rwa [show yOfX rad2X _ _ _ _ _ _ = rad2YP25 _ _ _ _ _ _ from rfl, ← rad2YP25_sym23P25])).le

theorem real_model_gaz9 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) →
      0.213849 - 0.119482 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i ⟨⟨h4, hnot5⟩, ⟨hd02, hd12⟩, hd03, hd13⟩
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, -, hd23lt, hd12lo, -, hd13lo, -, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hazimD := c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4
  set y1 := dist u0 u1; set y2 := dist u0 (f i); set y3 := dist u0 (f (i + 1))
  set y4 := dist (f i) (f (i + 1)); set y5 := dist u1 (f (i + 1)); set y6 := dist u1 (f i)
  have b4 : y4 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hd23lt.le
  have hhmp : hminus ≤ hplus := by have : hplus = 1.3254 := rfl; linarith [mi_hminus_prop.2.1]
  have hb1 := p25w5_bump_mem (y1 / 2) (by linarith) (by linarith)
  have hnc' : ∀ y : ℝ, y < 2 * hminus → ¬ criticalEdgeY y := fun _ hy hc => absurd hy (not_lt.mpr hc.1)
  have hblb : betaBumpLb = -0.005 := rfl
  have hgamE : gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := rfl
  by_cases hc4 : criticalEdgeY y4
  · have hb4 := p25w5_bump_mem (y4 / 2) (by linarith [hc4.1]) (by linarith [hc4.2])
    rw [GG_MCELL_BETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 ⟨hd02, hd12⟩ hd03 hd13 hc4 hr, hazimD]
    change _ ≤ gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / 2 + bump (y1 / 2) - bump (y4 / 2); rw [hgamE]
    rcases proj_bank_QITNPEA2134082733 hnl y1 y2 y3 y4 y5 y6
      hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le hc4.1 b4 hd13lo hd13.le hd12lo hd12.le with h | h <;>
      [linarith [hb1.1, hb4.2, hblb]; exact absurd h (not_lt.mpr hrad2lt.le)]
  · have hd23big : 2 * hplus < y4 := by
      by_cases hsm : y4 < 2 * hminus <;>
        [exact absurd ⟨hd02, hd12, hd03, hd13, hsm⟩ hnot5; exact not_le.mp fun hle => hc4 ⟨not_lt.1 hsm, hle⟩]
    have hwt : wtcount6Y y1 y2 y3 y4 y5 y6 = 1 := by
      simp [wtcount6Y, wtcount3Y, hcey, hnc' _ hd02, hnc' _ hd03, hc4, hnc' _ hd13, hnc' _ hd12]
    rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 (fun hc => hc4 hc.2.2.2) hr, hazimD]
    change _ ≤ gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ)
    rw [hwt, hgamE]; norm_num
    by_cases hT : 0.213849 - 0.119482 * dihY y1 y2 y3 y4 y5 y6 ≤ betaBumpLb
    · rcases proj_bank_QITNPEA9939613598 hnl y1 y2 y3 y4 y5 y6
        hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le hd23big.le b4 hd13lo hd13.le hd12lo hd12.le with h | h <;>
        [linarith; exact absurd h (not_lt.mpr hrad2lt.le)]
    · rcases proj_bank_QITNPEA2134082733 hnl y1 y2 y3 y4 y5 y6
        hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le (by linarith) b4 hd13lo hd13.le hd12lo hd12.le with h | h <;>
        [linarith [not_le.mp hT]; exact absurd h (not_lt.mpr hrad2lt.le)]

theorem real_model_azim2 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
      2 * hplus < dist (f i) (f (i + 1))) →
      0.00457511 + 0.00609451 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  rintro i ⟨⟨h4, -⟩, ⟨⟨hd02, hd12⟩, hd03, hd13⟩, hd23big⟩
  have hnc4 : ¬ criticalEdgeY (dist (f i) (f (i + 1))) := fun hc => absurd hd23big (not_lt.mpr hc.2)
  have hnc' : ∀ y : ℝ, y < 2 * hminus → ¬ criticalEdgeY y := fun _ hy hc => absurd hy (not_lt.mpr hc.1)
  have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 1 := by
    simp [wtcount6Y, wtcount3Y, hcey, hnc' _ hd02, hnc' _ hd03, hnc4, hnc' _ hd13, hnc' _ hd12]
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, -, hd23lt, hd12lo, -, hd13lo, -, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rcases proj_bank_QITNPEA9939613598 hnl _ _ _ _ _ _ hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le
      hd23big.le (by rw [mi_sqrt8_eq]; exact hd23lt.le) hd13lo hd13.le hd12lo hd12.le with h | h
  · rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
        (fun hc => hnc4 hc.2.2.2) hr, hwt,
      c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
    norm_num; change _ ≤ gamma4fgcy _ _ _ _ _ _ _; linarith
  · exact absurd h (not_lt.mpr hrad2lt.le)

private theorem p25w1_setSum_insert {α : Type*} {s : Set α} {a : α} (ha : a ∉ s)
    (hs : s.Finite) (f : α → ℝ) : setSum (insert a s) f = f a + setSum s f := by
  simp only [setSum, hs, hs.insert a, ↓reduceDIte, Set.Finite.toFinset_insert]
  exact Finset.sum_insert (by simpa using ha)

theorem CC_3_SUM_SET (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hno4 : ¬ cc_4 V u0 u1 f i) (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} =
      insert (ccCell V [u0, u1, f i]) (insert (ccCell V [u1, u0, f (i + 1)])
        {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
          X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}) := by
  let _ := hnl; let _ := hsize; let _ := h0; let _ := h1; let _ := hper; let _ := hcey
  obtain ⟨-, -, hsubA, hsubB, -⟩ :=
    NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i
      hp hs hr hnc rfl hn (by simpa [cc_4, elV] using hno4)
  obtain ⟨-, hleafA, -, -, e0A, e1A, -, -, -⟩ := p25m_cc3_wit V u0 u1 w0 n f i hp hs hr hnc hn hno4
  obtain ⟨-, hleafB, -, -, e0B, e1B, -, -, -⟩ := p25m_cc3_wit_b V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hedgeA : ({u0, u1} : Set V3) ∈ edgeX V (ccCell V [u0, u1, f i]) := by
    have hE := STEM_EDGEX (V := V) (ul := [u0, u1, f i]) hp hs hleafA; rwa [e0A, e1A] at hE
  have hedgeB : ({u0, u1} : Set V3) ∈ edgeX V (ccCell V [u1, u0, f (i + 1)]) := by
    have hE := STEM_EDGEX (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB
    rwa [e0B, e1B, Set.pair_comm] at hE
  ext X; simp only [Set.mem_insert_iff]
  refine ⟨fun hX => ?_, fun h => by
    rcases h with rfl | rfl | ⟨hm, he, hsub, -, -⟩
    · exact ⟨CC_CELL_IN_MCELL_SET hs hp hleafA, hedgeA, hsubA⟩
    · exact ⟨CC_CELL_IN_MCELL_SET hs hp hleafB, hedgeB, hsubB⟩
    · exact ⟨hm, he, hsub⟩⟩
  by_cases hXa : X = ccCell V [u0, u1, f i]
  · exact Or.inl hXa
  · by_cases hXb : X = ccCell V [u1, u0, f (i + 1)]
    · exact Or.inr (Or.inl hXb)
    · exact Or.inr (Or.inr ⟨hX.1, hX.2.1, hX.2.2, hXa, hXb⟩)

theorem CC_3_SUM_fn (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (fn : Set V3 → ℝ) (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hno4 : ¬ cc_4 V u0 u1 f i) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} fn =
      fn (ccCell V [u0, u1, f i]) + fn (ccCell V [u1, u0, f (i + 1)]) +
        setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
          X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} fn := by
  have hfinR : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} : Set (Set V3)).Finite :=
    (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl).subset fun _ hz => ⟨hz.1, hz.2.1⟩
  have hne : ccCell V [u0, u1, f i] ≠ ccCell V [u1, u0, f (i + 1)] := by
    simpa [elV] using (NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i
      hp hs hr hnc rfl hn (by simpa [cc_4, elV] using hno4)).2.2.2.2
  rw [CC_3_SUM_SET V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr,
    p25w1_setSum_insert (by simp [hne]) (hfinR.insert _) fn,
    p25w1_setSum_insert (by simp) hfinR fn]
  ring

theorem EDGE_IMP_K23 (V : Set V3) (X : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hper : periodic f n)
    (hno4 : ¬ cc_4 V u0 u1 f i) (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) (hm : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (hX : X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))) :
    ∃ k v1 v2, barV V 3 [u0, u1, v1, v2] ∧ (k = 2 ∨ k = 3) ∧
      X = mcell k V [u0, u1, v1, v2] := by
  let _ := hnl; let _ := hn; let _ := hsize; let _ := h0; let _ := h1; let _ := hper; let _ := hnc; let _ := hcey; let _ := hr
  obtain ⟨k, ul, rfl, hbar⟩ := hm
  have mk : ∀ vl, barV V 3 vl → u0 = vl.getD 0 0 → u1 = vl.getD 1 0 →
      ∃ v1 v2, [u0, u1, v1, v2] = vl := fun vl hbvl hu0 hu1 => by
    obtain ⟨a, b, c, d, rfl⟩ := BARV_3_EXPLICIT V vl hbvl
    simp at hu0 hu1; exact ⟨c, d, by simp [hu0, hu1]⟩
  rcases (show k ≤ 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with hk | rfl | rfl | hk
  · rw [BumpP4.EDGE_IMP_K2 V ul k hs hp hbar hk] at he; exact absurd he (Set.notMem_empty _)
  · obtain ⟨vl, hbvl, hu0, hu1, hcell⟩ := MCELL2_EDGE_FIRST hs hp hbar he
    obtain ⟨v1, v2, hv⟩ := mk vl hbvl hu0 hu1
    exact ⟨2, v1, v2, hv ▸ hbvl, Or.inl rfl, by simp [mcell, hcell, hv]⟩
  · obtain ⟨vl, hbvl, hu0, hu1, hcell⟩ := MCELL3_EDGE_FIRST hs hp hbar he
    obtain ⟨v1, v2, hv⟩ := mk vl hbvl hu0 hu1
    exact ⟨3, v1, v2, hv ▸ hbvl, Or.inr rfl, by simp [mcell, hcell, hv]⟩
  · have hmc : mcell k V ul = mcell4 V ul := by unfold mcell; split_ifs <;> first | rfl | omega
    rw [hmc] at he hX; exact absurd ⟨ul, hbar, he, hX⟩ hno4

theorem CC_2_PROPS (V : Set V3) (X : Set V3) (u0 u1 : V3) (vl : List V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hcey : criticalEdgeY (dist u0 u1)) (hX : X = mcell2 V vl) (he : {u0, u1} ∈ edgeX V X)
    (hb : barV V 3 vl) :
    ¬ nullSet X ∧
      gammaX V X lmfun =
        gamma2_x_div_azim_v2 (h0cut (dist u0 u1)) (dist u0 u1 * dist u0 u1) * dihX V X (u0, u1) ∧
      0 < dihX V X (u0, u1) ∧ 0.008 * dihX V X (u0, u1) < gammaX V X lmfun := by
  let _ := hnl; subst hX
  have hnu : ¬ nullSet (mcell2 V vl) := fun hnull => by
    have hempt := BumpP4.RIJRIED V vl 2 (BumpP4.MCELL2 V vl ▸ hnull)
    rw [BumpP4.MCELL2, hempt] at he; exact Set.notMem_empty _ he
  have hed := BumpP4.MCELL2_EDGE V vl _ hs hp hb he
  have he' : ({elV vl 0, elV vl 1} : Set V3) ∈ edgeX V (mcell2 V vl) := hed ▸ he
  obtain ⟨-, hG⟩ := GAMMAX_GAMMA2_X V (mcell2 V vl) vl
    _ _ _ _ _ _ hs hp hb rfl hnu rfl rfl rfl rfl rfl rfl
  have hfan := notcoplanar_imp_notcollinear_fan (NOT_COPLANAR_EXTREME_MCELL2 V vl hp hs hb hnu)
  have hdih : dihX V (mcell2 V vl) (elV vl 0, elV vl 1) =
      dihY (dist (elV vl 0) (elV vl 1)) (dist (elV vl 0) (mxi V vl))
        (dist (elV vl 0) (omegaListN V vl 3)) (dist (mxi V vl) (omegaListN V vl 3))
        (dist (elV vl 1) (omegaListN V vl 3)) (dist (elV vl 1) (mxi V vl)) := by
    rw [MCELL2_DIHX V _ vl hs hp hb rfl hnu, DIHV_EQ_DIH_Y_4PT_B _ _ _ _ hfan.2.1 hfan.2.2]
  have hy1u : dist (elV vl 0) (elV vl 1) = dist u0 u1 := by
    rcases pair_eq_pair_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact dist_comm _ _]
  have hdihu : dihX V (mcell2 V vl) (elV vl 0, elV vl 1) = dihX V (mcell2 V vl) (u0, u1) := by
    rcases pair_eq_pair_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact DIHX_SYM V _ _ _ hp hs ⟨2, vl, (BumpP4.MCELL2 V vl).symm, hb⟩ he'
  have hpos : 0 < dihX V (mcell2 V vl) (u0, u1) :=
    hdihu ▸ MCELL2_DIHX_POS V (mcell2 V vl) vl hs hp hb rfl he'
  have h008 : (0.008 : ℝ) < gamma2_x_div_azim_v2 (h0cut (dist u0 u1)) (dist u0 u1 * dist u0 u1) :=
    bank_GRKIBMPAV2_proof (dist u0 u1) 1 1 1 1 1 (mi_two_le_two_hminus.trans hcey.1) hcey.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgeq : gammaX V (mcell2 V vl) lmfun =
      gamma2_x_div_azim_v2 (h0cut (dist u0 u1)) (dist u0 u1 * dist u0 u1) *
        dihX V (mcell2 V vl) (u0, u1) := by rw [hG, ← hdih, hy1u, hdihu]
  exact ⟨hnu, hgeq, hpos, hgeq ▸ mul_lt_mul_of_pos_right h008 hpos⟩

theorem MCELL2_CRITICAL_WEIGHT1 (V : Set V3) (X : Set V3) (u0 u1 : V3) (vl : List V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hcey : criticalEdgeY (dist u0 u1)) (hX : X = mcell2 V vl) (he : {u0, u1} ∈ edgeX V X)
    (hb : barV V 3 vl) : criticalWeight V X = 1 := by
  let _ := hnl; subst hX
  have hed := BumpP4.MCELL2_EDGE V vl _ hs hp hb he
  have hCE : criticalEdgeX V (mcell2 V vl) = {({u0, u1} : Set V3)} := by
    ext e; simp only [criticalEdgeX, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl, hEd, -, -⟩
      exact (BumpP4.MCELL2_EDGE V vl _ hs hp hb hEd).trans hed.symm
    · rintro rfl
      exact ⟨u0, u1, rfl, he, by rw [HL_2]; linarith [hcey.1], by rw [HL_2]; linarith [hcey.2]⟩
  simp [criticalWeight, hCE]

theorem MCELL3_CRITICAL_WEIGHT (V : Set V3) (X : Set V3) (u0 u1 v1 v2 : V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hcey : criticalEdgeY (dist u0 u1)) (hX : X = mcell3 V [u0, u1, v1, v2])
    (he : {u0, u1} ∈ edgeX V X) (hb : barV V 3 [u0, u1, v1, v2]) :
    criticalWeight V X = 1 / (wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1)) := by
  let _ := hnl; subst hX
  refine p25w6_weight3_core V u0 u1 v1 v2 hp hs (fun hnull => ?_) hcey he hb
  have hempt := BumpP4.RIJRIED V [u0, u1, v1, v2] 3 (BumpP4.MCELL3 V _ ▸ hnull)
  rw [BumpP4.MCELL3, hempt] at he; exact Set.notMem_empty _ he

end Kepler.Text
