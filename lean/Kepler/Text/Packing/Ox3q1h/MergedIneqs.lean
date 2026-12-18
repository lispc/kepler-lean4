module

public import Kepler.Text.Packing.Ox3q1h.ZtgSpine

/-!
# Kepler.Text.Packing.Ox3q1h.MergedIneqs

First half of the real cell-cluster model assembly: 2/3-cell `gamma`/`azim`
bounds and `cc_real_model` inequality clauses feeding `Ox3q1h.RealModel`.
-/

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

private theorem p25w6_dihY_swap (y1 y2 y6 : ℝ) :
    dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 =
      dihY y1 (Real.sqrt 2) y6 (Real.sqrt 2) y2 (Real.sqrt 2) :=
  (p25m_dihY_rev y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6).trans
    (p25w4_dihY_sym23 y1 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y2)

private theorem p25w6_dihXf_bridge (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6 =
      Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) *
        dihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  set d := deltaX x1 x2 x3 x4 x5 x6
  set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  have hA : 0 < Real.sqrt (4 * x1 * d) := Real.sqrt_pos.mpr (by positivity)
  have hdih : dihXf x1 x2 x3 x4 x5 x6 = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * x1 * d)) := by
    unfold dihXf; rw [p25w_atn2_eq_arctan hA, neg_div, Real.arctan_neg]; ring
  rw [hdih]; unfold dihXDivSqrtdeltaPosbranch; dsimp only
  set z := Real.sqrt (4 * x1 * d) / d4
  have harg : 0 < 4 * x1 * d / d4 ^ 2 := by positivity
  have hsqd : Real.sqrt (4 * x1 * d / d4 ^ 2) = z := by
    rw [show 4 * x1 * d / d4 ^ 2 = z ^ 2 by
      simp only [z, div_pow]; rw [Real.sq_sqrt (by positivity)]]
    exact Real.sqrt_sq (by positivity)
  have hmat : matan (4 * x1 * d / d4 ^ 2) = Real.arctan z / z := by
    simp only [matan, harg.ne', harg, ↓reduceIte, hsqd]
  have hcomp : Real.arctan z = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * x1 * d)) := by
    rw [← Real.arctan_inv_of_pos (div_pos hd4 hA)]; congr 1; simp only [z]; field_simp
  have hsq : Real.sqrt d * Real.sqrt (4 * x1) = Real.sqrt (4 * x1 * d) := by
    rw [mul_comm, ← Real.sqrt_mul (by positivity)]
  rw [← hcomp, hmat]; simp only [z]
  change _ = Real.sqrt d * (Real.sqrt (4 * x1) / d4 *
    (Real.arctan (Real.sqrt (4 * x1 * d) / d4) / (Real.sqrt (4 * x1 * d) / d4)))
  field_simp [(Real.sqrt_pos.mpr hd).ne', hd4.ne']; exact hsq.symm

private theorem p25w6_dihY_bridge (y4 y5 y6 : ℝ)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2) =
      Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) *
        yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hd : deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 = deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
    simp only [deltaX]; ring
  have hD : 0 < deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 :=
    hd ▸ (mi_ETA_Y_BOUNDS y4 y5 y6 h4 h4' h5 h5' h6 h6' het).2
  have hd4 : 0 < deltaX4 (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    rw [show deltaX4 (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 = y4 * y4 * (y5 * y5 + y6 * y6 - y4 * y4) by
      simp only [deltaX4]; ring]
    have hlt := (mi_ETA_Y_LE_IMP_LT_ALL y4 y5 y6 h4 h4' h5 h5' h6 h6' het).1
    have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    exact mul_pos (by positivity) (by nlinarith)
  have hX : yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 =
      dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by unfold yOfX; rw [hs2]; rfl
  have hunf : dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2) =
      dihXf (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by unfold dihY; rw [hs2]
  rw [hX, hunf, ← hd]
  exact p25w6_dihXf_bridge (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 (by positivity) hD hd4

private theorem p25w6_undiv_gamma3_nn (y4 y5 y6 w w' : ℝ) (hw' : 0 < w')
    (hg : 0 ≤ gamma3f y4 y5 y6 (Real.sqrt 2) lmfun)
    (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2) (h6' : y6 ≤ 2 * hminus)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) (hwle : w' ≤ w)
    (hbank : 0.008 * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2)
        (Real.sqrt 2) y4 y5 y6 <
      yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
        (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / w) :
    0.008 * dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2) <
      gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w' := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8a : y4 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h4'
  have h8b : y5 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h5'
  have h8c : y6 ≤ Real.sqrt 8 := h6'.trans mi_two_hminus_le_sqrt8
  have hDpos := (mi_ETA_Y_BOUNDS y4 y5 y6 h4 h8a h5 h8b h6 h8c het).2
  have hcut6 : h0cut y6 = 1 := by simp [h0cut, h6'.trans mi_two_hminus_le_two_h0]
  have hgamma : gamma3f y4 y5 y6 (Real.sqrt 2) lmfun =
      Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) *
        yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
          (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by
    have hG := mi_gamma3f_gamma3f_x_div_sqrtdelta 2 2 2 y4 y5 y6 h4 h5 h6 h4' h5'
      (mi_sqrt8_eq ▸ h8c) het
    rw [hcut6] at hG; unfold yOfX; rw [hs2, hG]; ring
  have hdih := p25w6_dihY_bridge y4 y5 y6 h4 h8a h5 h8b h6 h8c het
  have hmul := mul_lt_mul_of_pos_left hbank (Real.sqrt_pos.mpr hDpos)
  have hR : Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) *
      (yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
        (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / w) =
      gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w := by rw [← mul_div_assoc, ← hgamma]
  have hmono := div_le_div_of_nonneg_left hg hw' hwle
  linarith [hdih, hmul, hR]

private theorem p25w6_cell3_008_aux (hb : cell3_bank) :
    ∀ y1 y2 y6 : ℝ, 2 * hminus ≤ y1 → 2 ≤ y2 → 2 ≤ y6 → y1 ≤ 2 * hplus →
      y2 ≤ 2 * Real.sqrt 2 → y6 ≤ 2 * Real.sqrt 2 → eta_y y1 y2 y6 < Real.sqrt 2 →
      0.008 * dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ≤
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun / (wtcount3Y y1 y2 y6 : ℝ) := by
  have sorted : ∀ y1 y2 y6 : ℝ, 2 * hminus ≤ y1 → 2 ≤ y2 → 2 ≤ y6 →
      y1 ≤ 2 * hplus → y2 ≤ 2 * Real.sqrt 2 → y6 ≤ 2 * Real.sqrt 2 →
      eta_y y1 y2 y6 < Real.sqrt 2 → y6 ≤ y2 →
      0.008 * dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ≤
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun / (wtcount3Y y1 y2 y6 : ℝ) := by
    intro y1 y2 y6 h1 h2 h6 h1' h2' h6' het hle
    classical
    have h2le : 2 ≤ y1 := mi_two_le_two_hminus.trans h1
    have h1_22 : y1 ≤ 2 * Real.sqrt 2 := h1'.trans mi_two_hplus_le_two_sqrt2
    have h8a : y1 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h1_22
    have h8b : y2 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h2'
    have h8c : y6 ≤ Real.sqrt 8 := mi_sqrt8_eq.symm ▸ h6'
    have hups := (mi_ETA_Y_BOUNDS y1 y2 y6 h2le h8a h2 h8b h6 h8c het).1
    have hq0 : 0 ≤ (y1 * y1) * (y2 * y2) * (y6 * y6) / upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
      div_nonneg (by positivity) hups.le
    have het2 : eta_y y1 y2 y6 ^ 2 < 2 := by
      have hq2 := (Real.sqrt_lt_sqrt_iff hq0).mp het
      rwa [show eta_y y1 y2 y6 ^ 2 = (y1 * y1) * (y2 * y2) * (y6 * y6) /
        upsX (y1 * y1) (y2 * y2) (y6 * y6) from Real.sq_sqrt hq0]
    have hg := cell3_from_ineq_thm hb y1 y2 y6 h2le h2 h6 h1_22 h2' h6' het
    have hc1 : criticalEdgeY y1 := ⟨h1, h1'⟩
    rcases lt_or_ge y2 (2 * hminus) with h2lt | h2ge
    · have h6lt : y6 < 2 * hminus := hle.trans_lt h2lt
      have hcut2 : h0cut y2 = 1 := by simp [h0cut, h2lt.le.trans mi_two_hminus_le_two_h0]
      have hw : wtcount3Y y1 y2 y6 = 1 := by
        have hc2 : ¬ criticalEdgeY y2 := fun hc => absurd hc.1 (not_le.mpr h2lt)
        have hc6 : ¬ criticalEdgeY y6 := fun hc => absurd hc.1 (not_le.mpr h6lt)
        simp [wtcount3Y, hc1, hc2, hc6]
      rcases hb.2.2.2.1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y1 y2 y6
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h1 h1' h2 h2lt.le h6 h6lt.le with hbank | _
      · have h := p25w6_undiv_gamma3_nn y1 y2 y6 1 1 one_pos hg h2le h2 h6 h1_22 h2' h6lt.le
          het le_rfl (by simpa [hcut2] using hbank)
        rw [← p25w6_dihY_swap] at h; rw [hw]; simpa using h.le
      · linarith
    · have h6lt : y6 < 2 * hminus := by_contra fun h => by
        linarith [hb.2.2.2.2.2.1 1 1 1 y1 y2 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
          h1 h8a h2ge h8b (not_lt.mp h) h8c]
      have hc6 : ¬ criticalEdgeY y6 := fun hc => absurd hc.1 (not_le.mpr h6lt)
      rcases hb.2.2.2.2.1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y1 y2 y6
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h1 h8a h2ge h8b h6 h6lt.le with hbank | _
      · by_cases h2c : criticalEdgeY y2
        · have hw : wtcount3Y y1 y2 y6 = 2 := by simp [wtcount3Y, hc1, h2c, hc6]
          have h := p25w6_undiv_gamma3_nn y1 y2 y6 2 2 two_pos hg h2le h2 h6 h1_22 h2' h6lt.le
            het le_rfl hbank
          rw [← p25w6_dihY_swap] at h; rw [hw]; simpa using h.le
        · have hw : wtcount3Y y1 y2 y6 = 1 := by simp [wtcount3Y, hc1, h2c, hc6]
          have h := p25w6_undiv_gamma3_nn y1 y2 y6 2 1 one_pos hg h2le h2 h6 h1_22 h2' h6lt.le
            het (by norm_num) hbank
          rw [← p25w6_dihY_swap] at h; rw [hw]; simpa using h.le
      · linarith
  intro y1 y2 y6 h1 h2 h6 h1' h2' h6' het
  rcases le_or_gt y6 y2 with hle | hlt
  · exact sorted y1 y2 y6 h1 h2 h6 h1' h2' h6' het hle
  · have het' : eta_y y1 y6 y2 < Real.sqrt 2 := (mi_eta_y_sym y1 y2 y6).2 ▸ het
    have h := sorted y1 y6 y2 h1 h6 h2 h1' h6' h2' het' hlt.le
    rw [p25m_dihY_rev y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6,
      (mi_gamma3f_sym y1 y2 y6).1, show wtcount3Y y1 y2 y6 = wtcount3Y y1 y6 y2 by unfold wtcount3Y; omega]
    exact h

theorem MCELL3_008 (V : Set V3) (X : Set V3) (u0 u1 : V3) (ul : List V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hX : X = mcell3 V ul) (hcey : criticalEdgeY (dist u0 u1))
    (he : {u0, u1} ∈ edgeX V X) (hb : barV V 3 ul) :
    0.008 * dihX V X (u0, u1) ≤
      gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X := by
  subst hX
  have hnu : ¬ nullSet (mcell3 V ul) := fun hnull => by
    rw [BumpP4.MCELL3] at hnull
    have hempt := BumpP4.RIJRIED V ul 3 hnull
    rw [← BumpP4.MCELL3] at hempt; rw [hempt] at he; exact Set.notMem_empty _ he
  obtain ⟨vl, hbvl, hu0, hu1, hcell⟩ := MCELL3_EDGE_FIRST (V := V) (ul := ul) hs hp hb he
  have h4 : vl.length = 4 := hbvl.1
  let v1 := vl.getD 2 0; let v2 := vl.getD 3 0
  have hvl_eq : vl = [u0, u1, v1, v2] := by
    have hl4 : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0, vl.getD 3 0] := by
      rcases vl with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp at h4 ⊢
    rw [hl4, ← hu0, ← hu1]
  have hXeq : mcell3 V ul = mcell3 V [u0, u1, v1, v2] := hcell.trans (by rw [hvl_eq])
  rw [hXeq]; rw [hvl_eq] at hbvl; rw [hXeq] at hnu he
  have hres := gammaX_gamma3f (V := V) (X := mcell3 V [u0, u1, v1, v2])
    (ul := [u0, u1, v1, v2]) (u0 := u0) (u1 := u1) (u2 := v1) (u3 := v2)
    (y4 := dist u1 v1) (y5 := dist u0 v1) (y6 := dist u0 u1)
    hs hp hbvl (BumpP4.MCELL3 V [u0, u1, v1, v2]) hnu rfl rfl rfl rfl
  have hcw := MCELL3_CRITICAL_WEIGHT V _ u0 u1 v1 v2 hnl hp hs hcey rfl he hbvl
  have hbb : betaBumpV1 V {u0, u1} (mcell3 V [u0, u1, v1, v2]) = 0 := by
    rw [BumpP4.MCELL3 V _]
    exact BumpP4.MCELL_BUMP_0 V [u0, u1, v1, v2] {u0, u1} 3 (by omega) hp hs hbvl
      (BumpP4.MCELL3 V _ ▸ hnu)
  have hdom := MCELL3_DOMAIN V [u0, u1, v1, v2] hs hp hbvl hnu
  have het : eta_y (dist u0 u1) (dist u1 v1) (dist u0 v1) < Real.sqrt 2 :=
    (mi_eta_y_sym (dist u0 u1) (dist u1 v1) (dist u0 v1)).2.symm ▸ hdom.2.2.2.2.2.2.2
  rw [hres.2.2.2.2.2.2.2, hres.2.2.2.2.1, hcw,
    show wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1) =
      wtcount3Y (dist u0 u1) (dist u1 v1) (dist u0 v1) by unfold wtcount3Y; omega,
    hbb, add_zero, ← (mi_gamma3f_sym (dist u0 u1) (dist u1 v1) (dist u0 v1)).2]
  simpa [mul_one_div, div_eq_mul_inv] using p25w6_cell3_008_aux (proj_cell3_bank hnl)
    (dist u0 u1) (dist u1 v1) (dist u0 v1) hcey.1 hdom.2.1 hdom.2.2.1 hcey.2
    hdom.2.2.2.2.1.le hdom.2.2.2.2.2.1.le het

private theorem p25w6_finR (V : Set V3) (u0 u1 : V3) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) :
    ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} : Set (Set V3)).Finite :=
  (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl).subset fun _ h => ⟨h.1, h.2.1⟩

theorem real_model_008 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => 0.008 * dihX V X (u0, u1)) ≤
      setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := by
  have hfinR := p25w6_finR V u0 u1 f i hp hs
  simp only [setSum, hfinR, ↓reduceDIte]
  refine Finset.sum_le_sum fun X hX => ?_
  obtain ⟨hm, he, hsub, -, -⟩ := hfinR.mem_toFinset.mp hX
  have hnn : ¬ nullSet X := fun hnull => by
    obtain ⟨k, ul, rfl, -⟩ := hm
    exact absurd (BumpP4.RIJRIED V ul k hnull ▸ he) (Set.notMem_empty _)
  obtain ⟨k, v1, v2, hb, hk, hXeq⟩ :=
    EDGE_IMP_K23 V X u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr hm he hsub
  rcases hk with rfl | rfl
  · have hX2 : X = mcell2 V [u0, u1, v1, v2] := hXeq.trans (BumpP4.MCELL2 V _)
    have hcw := MCELL2_CRITICAL_WEIGHT1 V X u0 u1 [u0, u1, v1, v2] hnl hp hs hcey hX2 he hb
    have h008 := (CC_2_PROPS V X u0 u1 [u0, u1, v1, v2] hnl hp hs hcey hX2 he hb).2.2.2
    have hbb : betaBumpV1 V {u0, u1} X = 0 :=
      hXeq.symm ▸ BumpP4.MCELL_BUMP_0 V [u0, u1, v1, v2] {u0, u1} 2 (by omega) hp hs hb
        (hXeq ▸ hnn)
    rw [hcw, hbb, add_zero, mul_one]; exact h008.le
  · rw [hXeq] at he ⊢
    exact MCELL3_008 V (mcell 3 V [u0, u1, v1, v2]) u0 u1 [u0, u1, v1, v2] hnl hp hs
      (BumpP4.MCELL3 V _).symm hcey he hb

theorem real_model_cell23 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) +
          gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) ≤
        gg_mcell V f u0 u1 i := by
  intro i hno4
  obtain ⟨-, -, -, hbbA, hbbB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hgg := CC_3_SUM_fn V u0 u1 w0 n f i
    (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
    hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
  have hfinR := p25w6_finR V u0 u1 f i hp hs
  have hRnn : 0 ≤ setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := by
    simp only [setSum, hfinR, ↓reduceDIte]
    refine Finset.sum_nonneg fun X hX => ?_
    obtain ⟨⟨k, ul, hXeq, hb⟩, he, hsub, -, -⟩ := hfinR.mem_toFinset.mp hX
    have hnn : ¬ nullSet X := fun hnull =>
      absurd (BumpP4.RIJRIED V ul k (hXeq ▸ hnull) ▸ (hXeq ▸ he)) (Set.notMem_empty _)
    have hcrit := (critical_edgeX_critical_edge_y V X u0 u1).2 ⟨he, hcey⟩
    rcases (by omega : k ≤ 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with hk1 | rfl | rfl | hk4
    · exact absurd (BumpP4.EDGE_IMP_K2 V ul k hs hp hb hk1 ▸ (hXeq ▸ he)) (Set.notMem_empty _)
    · exact GAMMAX_NO_BETA V ul X {u0, u1} 2 hp hs hb hXeq hnn (by omega) hcrit
        (TSKAJXY_2 V X ul hnl hs hp hb (hXeq.trans (BumpP4.MCELL2 V ul)))
    · exact GAMMAX_NO_BETA V ul X {u0, u1} 3 hp hs hb hXeq hnn (by omega) hcrit
        (TSKAJXY034W2.p21h_cell3_branch (V := V) (X := X) hs hp (cell3_from_ineq_thm hnl.1) hb rfl hXeq)
    · have hX4 : X = mcell4 V ul := hXeq.trans ((MCELL_EXPLICIT k V ul).2.2.2.2 hk4)
      exact absurd ⟨ul, hb, hX4 ▸ he, hX4 ▸ hsub⟩ hno4
  rw [gg_mcell, hgg, hbbA, hbbB]; simp only [add_zero]; linarith

theorem real_model_cell23_008 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      (gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
          (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
            0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
          0.008 * azim_mcell V f u0 u1 i ≤
        gg_mcell V f u0 u1 i := by
  intro i hno4
  have haz := CC_3_SUM_fn V u0 u1 w0 n f i (fun X => dihX V X (u0, u1))
    hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
  have hgg := CC_3_SUM_fn V u0 u1 w0 n f i
    (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
    hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
  obtain ⟨-, -, -, hbbA, hbbB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have h008 := real_model_008 V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4
  set R : Set (Set V3) := {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
  have hfinR : R.Finite := p25w6_finR V u0 u1 f i hp hs
  have hlin : setSum R (fun X => 0.008 * dihX V X (u0, u1)) =
      0.008 * setSum R (fun X => dihX V X (u0, u1)) := by
    simp only [setSum, hfinR, ↓reduceDIte]
    exact (Finset.mul_sum hfinR.toFinset (fun X => dihX V X (u0, u1)) 0.008).symm
  rw [azim_mcell, gg_mcell, haz, hgg, hbbA, hbbB]
  simp only [add_zero] at h008 ⊢; linarith

theorem GAMMAX_008a (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1) ≤
      gammaX V (ccCell V [u0, u1, f i]) lmfun * criticalWeight V (ccCell V [u0, u1, f i]) := by
  obtain ⟨hk3a, hbarA, -, hbbA, -, -, -, -, -, -, -, -, -, -, hleafA, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hstem := STEM_EDGEX (V := V) (ul := [u0, u1, f i]) hp hs hleafA
  obtain ⟨e0, e1, -⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hleafA
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1; rw [e0, e1] at hstem
  have hX : ccCell V [u0, u1, f i] = mcell3 V (ccUh V [u0, u1, f i]) := by
    unfold ccCell; rw [hk3a]; exact (BumpP4.MCELL3 V _).symm
  simpa [hbbA] using MCELL3_008 V _ u0 u1 (ccUh V [u0, u1, f i]) hnl hp hs hX hcey hstem hbarA

theorem GAMMAX_008b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) ≤
      gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
        criticalWeight V (ccCell V [u1, u0, f (i + 1)]) := by
  obtain ⟨-, -, hbarB, -, hbbB, hk3b, -, -, -, -, -, -, -, -, -, -, hleafB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hstem := STEM_EDGEX (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB
  obtain ⟨e0B, e1B, -⟩ := EL_CC_UH (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0B e1B
  rw [e0B, e1B, Set.pair_comm] at hstem
  have hX : ccCell V [u1, u0, f (i + 1)] = mcell3 V (ccUh V [u1, u0, f (i + 1)]) := by
    unfold ccCell; rw [hk3b]; exact (BumpP4.MCELL3 V _).symm
  simpa [hbbB] using MCELL3_008 V _ u0 u1 (ccUh V [u1, u0, f (i + 1)]) hnl hp hs hX hcey hstem hbarB

theorem real_model_3a (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      0 ≤ gammaX V (ccCell V [u0, u1, f i]) lmfun *
        criticalWeight V (ccCell V [u0, u1, f i]) := by
  intro i hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd01, hd02, -, hd14, -,
    hu01, hu02, -, hu14, -, hetA, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  refine mul_nonneg ?_ (CRITICAL_WEIGHT_POS_LE V _)
  rw [mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]
  exact cell3_from_ineq_thm hnl.1 _ _ _ hd01 hd02 hd14 hu01 hu02 hu14 hetA

theorem real_model_3b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      0 ≤ gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
        criticalWeight V (ccCell V [u1, u0, f (i + 1)]) := by
  intro i hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd01, -, hd02, -, hd12,
    hu01, -, hu02, -, hu12, -, hetB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  refine mul_nonneg ?_ (CRITICAL_WEIGHT_POS_LE V _)
  rw [mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]
  exact cell3_from_ineq_thm hnl.1 _ _ _ hd01 hd02 hd12 hu01 hu02 hu12 hetB

theorem real_model_gr (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      0.008 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := fun i hno4 => by
  linarith [real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i hno4,
    GAMMAX_008a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4,
    GAMMAX_008b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4]

theorem JSP_BOUNDS (u0 u1 u2 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hnc : ¬ Collinear3 u0 u1 u2) (hhl : hl [u0, u1, u2] ≤ 1.34)
    (h1 : 2 * hminus ≤ dist u0 u1) (h2 : 2 ≤ dist u0 u2) (h3 : 2 ≤ dist u1 u2) :
    dist u0 u2 < 2 * hminus ∧ dist u1 u2 < 2 * hminus := by
  refine ⟨?_, JSPEVYT_EXPLICIT u0 u1 u2 hnl hnc hhl h1 h2⟩
  have hnc' : ¬ Collinear3 u1 u0 u2 := fun h => hnc <| by
    have hset : ({u1, u0, u2} : Set V3) = {u0, u1, u2} := by ext z; simp; tauto
    show Collinear ℝ ({u0, u1, u2} : Set V3); rw [← hset]; exact h
  have hhl' : hl [u1, u0, u2] ≤ 1.34 := by
    have hset : ([u1, u0, u2].toFinset : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by
      ext x; simp; tauto
    show radV ([u1, u0, u2].toFinset : Set V3) ≤ 1.34
    rw [hset]; exact hhl
  exact JSPEVYT_EXPLICIT u1 u0 u2 hnl hnc' hhl' (dist_comm u0 u1 ▸ h1) h3

private theorem p25w7_rad2Y_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y3 y2 y4 y6 y5 := by
  show rad2X (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
    rad2X (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5)
  unfold rad2X; rw [p25w4_deltaX_sym23, show rhoX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
    rhoX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) by unfold rhoX; ring]

private theorem p25w7_gamma23Keep135X_yOfX_eq (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : criticalEdgeY y1) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) :
    yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6 =
      gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
        (dihY y1 y2 y3 y4 y5 y6 - dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2)) * 0.008 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  show gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y3 * y3) (y5 * y5) +
      (dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
        dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2) * 0.008 = _
  rw [mi_gamma3_x_gamma3f 0 0 0 y1 y3 y5 hy1.1 hb3 hb3' hb5 hb5']
  unfold dihY; rw [hs2]

/-- Unified PEMKWU spine-5 inequality core for both `real_model_pema` and `real_model_pemb`. -/
private theorem p25w7_pem_core (u0 u1 vKeep vOther : V3) (y4 az gg gx cw dx : ℝ)
    (hnl : pack_nonlinear_non_ox3q1h) (hcey : criticalEdgeY (dist u0 u1))
    (hcolK : ¬ Collinear3 u0 u1 vKeep) (hcolO : ¬ Collinear3 u0 u1 vOther)
    (hltK : hl [u0, u1, vKeep] < 1.34) (hnltO : ¬ (hl [u0, u1, vOther] < 1.34))
    (hazlt : az < 1.074)
    (hd0K : 2 ≤ dist u0 vKeep) (hd1K : 2 ≤ dist u1 vKeep)
    (hd0O : 2 ≤ dist u0 vOther) (hd1O : 2 ≤ dist u1 vOther)
    (hu0O : dist u0 vOther ≤ 2 * Real.sqrt 2) (hu1O : dist u1 vOther ≤ 2 * Real.sqrt 2)
    (hetO : eta_y (dist u0 u1) (dist u0 vOther) (dist u1 vOther) < Real.sqrt 2)
    (hy4lo : 2 ≤ y4) (hy4hi : y4 ≤ 2 * Real.sqrt 2)
    (hdyle : dihY (dist u0 u1) (dist u0 vOther) (dist u0 vKeep) y4 (dist u1 vKeep) (dist u1 vOther) ≤ az)
    (hy4rad2 : 2 ≤ rad2YP25 (dist u0 u1) (dist u0 vOther) (dist u0 vKeep) y4 (dist u1 vKeep) (dist u1 vOther))
    (hgK : gx = gamma3f (dist u0 u1) (dist u0 vKeep) (dist u1 vKeep) (Real.sqrt 2) lmfun)
    (hcwK : cw = 1)
    (hdK : dihY (dist u0 u1) (Real.sqrt 2) (dist u0 vKeep) (Real.sqrt 2) (dist u1 vKeep) (Real.sqrt 2) = dx)
    (hfinal : (gx * cw - 0.008 * dx) + 0.008 * az ≤ gg) :
    a_spine5 + b_spine5 * az ≤ gg := by
  have hjK := JSP_BOUNDS u0 u1 vKeep hnl hcolK hltK.le hcey.1 hd0K hd1K
  have hbneg : b_spine5 ≤ 0 := by unfold b_spine5; norm_num
  have hbank := proj_bank_PEMKWU hnl (dist u0 u1) (dist u0 vOther) (dist u0 vKeep) y4
    (dist u1 vKeep) (dist u1 vOther) hcey.1 hcey.2 hd0O (mi_sqrt8_eq.symm ▸ hu0O)
    hd0K hjK.1.le hy4lo (mi_sqrt8_eq.symm ▸ hy4hi) hd1K hjK.2.le hd1O (mi_sqrt8_eq.symm ▸ hu1O)
  rw [p25w7_gamma23Keep135X_yOfX_eq _ _ _ _ _ _ hcey hd0K hjK.1.le hd1K hjK.2.le] at hbank
  have hetO2 : eta_y (dist u0 u1) (dist u0 vOther) (dist u1 vOther) ^ 2 < 2 := by
    nlinarith [hetO, ETA_Y_POS_LE_ALT u0 u1 vOther, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg 2]
  have hetK134 := ETA_Y_LEMMA_ALT u0 u1 vKeep 1.34 hcolK hltK.le
  have hlt134O := ETA_Y_LEMMA u0 u1 vOther 1.34 hcolO (by norm_num) (not_lt.mp hnltO)
  rcases hbank with h1 | h2 | h3 | h4 | h5 | h6
  · rw [hdK, ← hgK] at h1
    have hmul := mul_le_mul_of_nonpos_left hdyle hbneg
    rw [hcwK, mul_one] at hfinal
    change aSpine5 + bSpine5 * az ≤ gg
    have hmul' : bSpine5 * az ≤ bSpine5 * _ := hmul
    linarith
  · have h2' : rad2YP25 (dist u0 u1) (dist u0 vOther) (dist u0 vKeep) y4 (dist u1 vKeep) (dist u1 vOther) < 2 := h2
    linarith
  · linarith
  · linarith
  · linarith
  · linarith

theorem real_model_pema (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i ∧
        hl [u0, u1, f i] < 1.34 ∧ ¬ (hl [u0, u1, f (i + 1)] < 1.34) ∧
        azim_mcell V f u0 u1 i < 1.074 →
      a_spine5 + b_spine5 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  rintro i ⟨hno4, hltA, hnltB, hazlt⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, -, hd02,
    hd03, hd12, hd13, -, -, hu03, -, hu13, -, hetB, -, -, hazm,
    ⟨y4, hy4lo, hy4hi, -, hy4dih, hy4rad2, -⟩⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hjA := JSP_BOUNDS u0 u1 (f i) hnl hcolA hltA.le hcey.1 hd02 hd12
  refine p25w7_pem_core u0 u1 (f i) (f (i + 1)) y4 (azim_mcell V f u0 u1 i)
    (gg_mcell V f u0 u1 i) (gammaX V (ccCell V [u0, u1, f i]) lmfun)
    (criticalWeight V (ccCell V [u0, u1, f i])) (dihX V (ccCell V [u0, u1, f i]) (u0, u1))
    hnl hcey hcolA hcolB hltA hnltB hazlt hd02 hd12 hd03 hd13 hu03 hu13 hetB hy4lo hy4hi
    (by rw [hazm, ← p25w4_dihY_sym23]; exact hy4dih) (p25w7_rad2Y_sym23 _ _ _ _ _ _ ▸ hy4rad2)
    (mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4)
    (critical_weight1a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4 hjA)
    (by rw [mcell3_dihX_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]; exact (p25w4_dihY_sym23 _ _ _ _ _ _).symm)
    (by linarith [real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i hno4,
      GAMMAX_008b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4])

theorem real_model_pemb (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i ∧
        ¬ (hl [u0, u1, f i] < 1.34) ∧ hl [u0, u1, f (i + 1)] < 1.34 ∧
        azim_mcell V f u0 u1 i < 1.074 →
      a_spine5 + b_spine5 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  rintro i ⟨hno4, hnltA, hltB, hazlt⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, -, hd02,
    hd03, hd12, hd13, -, hu02, -, hu12, -, hetA, -, -, -, hazm,
    ⟨y4, hy4lo, hy4hi, -, hy4dih, hy4rad2, -⟩⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hjB := JSP_BOUNDS u0 u1 (f (i + 1)) hnl hcolB hltB.le hcey.1 hd03 hd13
  refine p25w7_pem_core u0 u1 (f (i + 1)) (f i) y4 (azim_mcell V f u0 u1 i)
    (gg_mcell V f u0 u1 i) (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun)
    (criticalWeight V (ccCell V [u1, u0, f (i + 1)])) (dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1))
    hnl hcey hcolB hcolA hltB hnltA hazlt hd03 hd13 hd02 hd12 hu02 hu12 hetA hy4lo hy4hi
    (hazm.symm ▸ hy4dih) hy4rad2
    (mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4)
    (critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4 hjB)
    (by rw [mcell3_dihXb_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]; exact (p25w4_dihY_sym23 _ _ _ _ _ _).symm)
    (by linarith [real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i hno4,
      GAMMAX_008a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4])

end Kepler.Text
