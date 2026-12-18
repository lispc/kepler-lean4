module

public import Kepler.Text.Packing.PA21.WedgeClosedForm
public import Kepler.Text.Local.DihedralBridge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Marchal 2-Cell Volume, Solid Angle, `TSKAJXY_2`, and `TSKAJXY_034` W1 Shell

Proves `MCELL2_VOL_SPLIT_EXPLICIT`, `MCELL2_SOL`, `MCELL2_VOL`, `GAMMAX_GAMMA2_X`,
`TSKAJXY_2`, and the geometric 0-cell / 4-cell antecedents in `TSKAJXY034W1`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Matrix

section WedgeClosedForms
open Complex
open scoped Pointwise

theorem pA_wedge_pair_rw {V : Set V3} {ul : List V3} {P : Set V3 → Prop}
    {w1 w2 : V3} (hpair : {w1, w2} = ({mxi V ul, omegaListN V ul 3} : Set V3))
    (hP : P ({elV ul 0, elV ul 1, w1, w2} : Set V3)) :
    P ({elV ul 0, elV ul 1, mxi V ul, omegaListN V ul 3} : Set V3) := by
  rwa [show ({elV ul 0, elV ul 1, mxi V ul, omegaListN V ul 3} : Set V3) =
    {elV ul 0, elV ul 1, w1, w2} by rw [hpair]]

private theorem p21m_wedge_setup (V X : Set V3) (ul : List V3) (h : ℝ)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hhl : h = hl (truncateSimplex 1 ul)) (hn : ¬nullSet X) :
    ∃ w1 w2 : V3,
      {w1, w2} = ({mxi V ul, omegaListN V ul 3} : Set V3) ∧
      azim (elV ul 0) (elV ul 1) w1 w2 =
        dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) ∧
      elV ul 0 ≠ elV ul 1 ∧
      ¬ Collinear3 (elV ul 0) (elV ul 1) w1 ∧
      ¬ Collinear3 (elV ul 0) (elV ul 1) w2 ∧
      0 < azim (elV ul 0) (elV ul 1) w1 w2 ∧
      azim (elV ul 0) (elV ul 1) w1 w2 < Real.pi ∧
      0 < h ∧
      dist (elV ul 0) (elV ul 1) = 2 * h ∧
      rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
          ∩ affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3}
          ∩ bisLe (elV ul 0) (elV ul 1)
        = rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
          ∩ {y : V3 | (y - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ h * ‖elV ul 1 - elV ul 0‖}
          ∩ wedgeGe (elV ul 0) (elV ul 1) w1 w2 := by
  have huv : elV ul 0 ≠ elV ul 1 := pA_uv_ne V ul hX hn
  have hpos : 0 < h := hhl ▸ BARV_IMP_HL_1_POS_LT V ul hs hp hb
  have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb (hX ▸ hn)
  have hw1 : ¬ Collinear3 (elV ul 0) (elV ul 1) (mxi V ul) := fun hc =>
    hncp (p21_collinear3_coplanar4 _ _ _ _ hc)
  have hw2 : ¬ Collinear3 (elV ul 0) (elV ul 1) (omegaListN V ul 3) := fun hc =>
    hncp (p21_collinear3_coplanar4_last _ _ _ _ hc)
  obtain ⟨w1, w2, hpair, hdihv⟩ := MCELL2_DIHV_AZIM V X ul hp hs hb hX hn
  have hncW : ∀ w ∈ ({w1, w2} : Set V3), ¬ Collinear3 (elV ul 0) (elV ul 1) w := fun w hw hcc => by
    rw [hpair] at hw; rcases hw with rfl | rfl; exact hw1 hcc; exact hw2 hcc
  have hw1' := hncW w1 (Set.mem_insert _ _)
  have hw2' := hncW w2 (Set.mem_insert_of_mem _ rfl)
  have hθ0 : 0 < azim (elV ul 0) (elV ul 1) w1 w2 := by
    by_contra hz; push Not at hz
    exact hncp (pA_wedge_pair_rw hpair (AZIM_EQ_0_PI_IMP_COPLANAR _ _ _ _
      (Or.inl (le_antisymm hz (azim_nonneg _ _ _ _)))))
  have hθπ : azim (elV ul 0) (elV ul 1) w1 w2 < Real.pi :=
    hdihv ▸ MCELL2_DIHV_LT_PI V X ul hp hs hb hX hn
  have hd4 : elV ul 0 ≠ elV ul 1 ∧ elV ul 0 ≠ w1 ∧ elV ul 0 ≠ w2 ∧
      elV ul 1 ≠ w1 ∧ elV ul 1 ≠ w2 ∧ w1 ≠ w2 :=
    ⟨huv,
      fun hcc => hw1' ((collinear3_iff_smul huv.symm).mpr ⟨0, by simp [hcc]⟩),
      fun hcc => hw2' ((collinear3_iff_smul huv.symm).mpr ⟨0, by simp [hcc]⟩),
      fun hcc => hw1' ((collinear3_iff_smul huv.symm).mpr ⟨1, by simp [hcc]⟩),
      fun hcc => hw2' ((collinear3_iff_smul huv.symm).mpr ⟨1, by simp [hcc]⟩),
      fun hcc => hncp (pA_wedge_pair_rw hpair ⟨elV ul 0, elV ul 1, w1, by
        rintro z (rfl | rfl | rfl | rfl) <;> [skip; skip; skip; rw [← hcc]] <;>
          exact subset_affineSpan ℝ _ (by simp)⟩)⟩
  have hdist0 : dist (elV ul 0) (elV ul 1) = 2 * h := by
    have h3 := HL_2 (elV ul 0) (elV ul 1)
    rw [show hl [elV ul 0, elV ul 1] = h by rw [← BARV3_TRUNC1 V ul hb, ← hhl]] at h3
    linarith
  have hslab : {y : V3 | (y - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ ‖elV ul 1 - elV ul 0‖ ^ 2 / 2}
      = {y : V3 | (y - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ h * ‖elV ul 1 - elV ul 0‖} := by
    rw [show ‖elV ul 1 - elV ul 0‖ = 2 * h by
      rw [← dist_eq_norm, dist_comm]; exact hdist0]
    ext y; simp only [Set.mem_ofPred_eq]; ring
  have hwedge : wedgeGe (elV ul 0) (elV ul 1) w1 w2 =
      affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3} := by
    rw [p21w_wedgeGe_eq_affGe hd4 hθ0 hθπ, hpair]
  have hset : rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
        ∩ affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3}
        ∩ bisLe (elV ul 0) (elV ul 1)
      = rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
        ∩ {y : V3 | (y - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ h * ‖elV ul 1 - elV ul 0‖}
        ∩ wedgeGe (elV ul 0) (elV ul 1) w1 w2 := by
    rw [BIS_LE_NORM, hslab, ← hwedge, Set.inter_assoc, Set.inter_comm (wedgeGe _ _ _ _),
      Set.inter_assoc]
  exact ⟨w1, w2, hpair, hdihv.symm, huv, hw1', hw2', hθ0, hθπ, hpos, hdist0, hset⟩

theorem MCELL2_VOL_SPLIT_EXPLICIT (V X : Set V3) (ul : List V3) (h : ℝ)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hhl : h = hl (truncateSimplex 1 ul)) (hht : h < Real.sqrt 2) (hn : ¬nullSet X) :
    volume.real (X ∩ bisLe (elV ul 0) (elV ul 1)) =
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) *
        (2 - h ^ 2) * h / 6 := by
  obtain ⟨w1, w2, -, hdihv, huv, hw1', hw2', hθ0, hθπ, hpos, -, hset⟩ :=
    p21m_wedge_setup V X ul h hs hp hb hX hhl hn
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [MCELL2_SPLIT V X ul hs hp hb hX hn, ← hhl, hset,
    p21w_volume_rcone_slab_wedgeGe (elV ul 0) (elV ul 1) w1 w2 h (h / Real.sqrt 2)
      (div_pos hpos hsqrt2) ((div_lt_one hsqrt2).mpr hht) huv hw1' hw2' hθ0 hθπ hpos.le, hdihv]
  have hne0 : (h / Real.sqrt 2) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hpos.ne' hsqrt2.ne')
  field_simp [hne0]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem MCELL2_SOL (V X : Set V3) (ul : List V3) (h : ℝ) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hhl : h = hl (truncateSimplex 1 ul)) (hht : h < Real.sqrt 2)
    (hn : ¬nullSet X) :
    sol (elV ul 0) X =
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) *
        (1 - h / Real.sqrt 2) := by
  obtain ⟨w1, w2, -, hdihv, huv, hw1', hw2', -, -, hpos, hdist0, hset⟩ :=
    p21m_wedge_setup V X ul h hs hp hb hX hhl hn
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hapos : 0 < h / Real.sqrt 2 := div_pos hpos hsqrt2
  have ha1 : h / Real.sqrt 2 < 1 := (div_lt_one hsqrt2).mpr hht
  have hmeas : MeasurableSet (X ∩ Metric.ball (elV ul 0) h) :=
    hX ▸ (MEASURABLE_MCELL V ul 2 hs hp hb).inter Metric.isOpen_ball.measurableSet
  rw [sol_spec (x := elV ul 0) (C := X) (r := h) hpos hmeas
    (by rw [hhl, hX]; exact pA_radial_of_mcell2 V ul hs hp hb hX hn)]
  have hbisub := pA_ball_subset_bis_le (elV ul 0) (elV ul 1) h hdist0.ge
  have eA : X ∩ Metric.ball (elV ul 0) h = (X ∩ bisLe (elV ul 0) (elV ul 1)) ∩ Metric.ball (elV ul 0) h := by
    ext z; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hbisub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [eA, MCELL2_SPLIT V X ul hs hp hb hX hn, ← hhl, hset]
  have hsd := FRUSTT_WEDGE_RCONE_GE (elV ul 0) (elV ul 1) w1 w2 h (h / Real.sqrt 2)
    hapos huv ha1.le hpos.le hw1' hw2'
  have hvol1 : volume.real ((frustt (elV ul 0) (elV ul 1) h (h / Real.sqrt 2)
        ∩ Kepler.Geom.wedge (elV ul 0) (elV ul 1) w1 w2) ∩ Metric.ball (elV ul 0) h)
      = volume.real ((rconeGe (elV ul 0) (elV ul 1) (h / Real.sqrt 2)
        ∩ {y : V3 | (y - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ h * ‖elV ul 1 - elV ul 0‖}
        ∩ wedgeGe (elV ul 0) (elV ul 1) w1 w2) ∩ Metric.ball (elV ul 0) h) :=
    pA_vol_sdiff (pA_sdiff_inter (Z := Metric.ball (elV ul 0) h) hsd)
  rw [← hvol1]
  have hset2 : (frustt (elV ul 0) (elV ul 1) h (h / Real.sqrt 2)
        ∩ Kepler.Geom.wedge (elV ul 0) (elV ul 1) w1 w2) ∩ Metric.ball (elV ul 0) h
      = (Metric.ball (elV ul 0) h ∩ rconeGt (elV ul 0) (elV ul 1) (h / Real.sqrt 2))
        ∩ Kepler.Geom.wedge (elV ul 0) (elV ul 1) w1 w2 := by
    ext z; simp only [frustt, frustum, Set.mem_inter_iff, Set.mem_ofPred_eq, rconeGt]
    refine ⟨fun ⟨⟨⟨_, hgt⟩, hw⟩, hb⟩ => ⟨⟨hb, hgt⟩, hw⟩, fun ⟨⟨hball, hgt⟩, hw⟩ => ?_⟩
    have hnormlt : ‖z - elV ul 0‖ < h := Metric.mem_ball.mp hball
    have habs : |(z - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0)| ≤
        ‖z - elV ul 0‖ * ‖elV ul 1 - elV ul 0‖ := by
      rw [← inner_eq_dot]; exact abs_real_inner_le_norm _ _
    have hle1 : (z - elV ul 0) ⬝ᵥ (elV ul 1 - elV ul 0) ≤ h * ‖elV ul 1 - elV ul 0‖ :=
      (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_right hnormlt.le (norm_nonneg _)))
    have hge0 : 0 ≤ dist z (elV ul 0) * dist (elV ul 1) (elV ul 0) * (h / Real.sqrt 2) := by positivity
    exact ⟨⟨⟨⟨by linarith, hle1⟩, hgt⟩, hw⟩, hball⟩
  rw [hset2]
  have hsd3 : symmDiff ((Metric.ball (elV ul 0) h ∩ rconeGt (elV ul 0) (elV ul 1) (h / Real.sqrt 2))
        ∩ Kepler.Geom.wedge (elV ul 0) (elV ul 1) w1 w2)
      (ccvConicCap (elV ul 0) (elV ul 1) h (h / Real.sqrt 2)
        ∩ Kepler.Geom.wedge (elV ul 0) (elV ul 1) w1 w2) ⊆ Metric.sphere (elV ul 0) h := by
    intro z hz
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, ccvConicCap, Metric.mem_closedBall,
      Metric.mem_ball, Set.mem_ofPred_eq] at hz
    rcases hz with ⟨⟨⟨hb, hc⟩, hw⟩, hnot⟩ | ⟨⟨⟨hb2, hc⟩, hw⟩, hnot⟩
    · exact absurd ⟨⟨hb.le, hc⟩, hw⟩ hnot
    · exact Metric.mem_sphere.mpr (le_antisymm hb2 (not_lt.mp fun hlt => hnot ⟨⟨hlt, hc⟩, hw⟩))
  rw [pA_vol_sdiff (measure_mono_null hsd3 (Measure.addHaar_sphere volume (elV ul 0) h)),
    volumeConicCapWedge (elV ul 0) (elV ul 1) w1 w2 h (h / Real.sqrt 2) hapos hw1' hw2',
    (volumeConicCap (elV ul 0) (elV ul 1) h (h / Real.sqrt 2) hapos).2]
  have hcond : ¬ (elV ul 1 = elV ul 0 ∨ 1 ≤ h / Real.sqrt 2 ∨ h < 0) := by
    rintro (h | h | h); exact huv h.symm; linarith; linarith
  simp only [hcond, ↓reduceIte, hdihv]; field_simp

theorem MCELL2_VOL (V X : Set V3) (ul : List V3) (h : ℝ) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hhl : h = hl (truncateSimplex 1 ul)) (hn : ¬nullSet X) :
    volume.real X =
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) *
        (2 - h ^ 2) * h / 3 := by
  have hlt : h < Real.sqrt 2 := hhl ▸ MCELL2_HL_LT_SQRT2 V ul hs hp hb (hX ▸ hn)
  rw [MCELL2_VOL_SPLIT V X ul hs hp hb hX hn,
    MCELL2_VOL_SPLIT_EXPLICIT V X ul h hs hp hb hX hhl hlt hn]
  obtain ⟨vl, hv0, hv1, hmxi, hom, hhlv, hcell, hbl⟩ := MCELL2_PERMUTE_01 V ul hs hp hb (hX ▸ hn)
  have h2 := MCELL2_VOL_SPLIT_EXPLICIT V X vl h hs hp hbl (hX.trans hcell) (hhl.trans hhlv) hlt hn
  rw [hv1, hv0, h2, ← hv1, ← hv0, ← hmxi, ← hom, DIHV_SYM]; ring

theorem BALL_SUBSET_BIS_LE (u v : V3) (r : ℝ) (hr : 2 * r ≤ dist u v) :
    Metric.ball u r ⊆ bisLe u v := pA_ball_subset_bis_le u v r hr

theorem BALL_SUBSET_BIS_LT (u v : V3) (r : ℝ) (hr : 2 * r ≤ dist u v) :
    Metric.ball u r ⊆ {y : V3 | dist y u < dist y v} := pA_ball_subset_bis_lt u v r hr

theorem RADIAL_LE (r r' : ℝ) (x : V3) (C : Set V3) (hr : r' ≤ r) (_hpos : 0 < r')
    (h : radialNorm r x (C ∩ Metric.ball x r)) :
    radialNorm r' x (C ∩ Metric.ball x r') :=
  ⟨Set.inter_subset_right, fun u hu t ht htn =>
    ⟨(h.2 u ⟨hu.1, lt_of_lt_of_le hu.2 hr⟩ t ht (lt_of_lt_of_le htn hr)).1, by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]; exact htn⟩⟩

private theorem p21m_el01_dist_ge_two {V X : Set V3} {ul : List V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hn : ¬nullSet X) : (2 : ℝ) ≤ dist (elV ul 0) (elV ul 1) := by
  obtain ⟨_, huv, _⟩ := MCELL2_VX_PROPS V X ul hs hp hb hX hn
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
  have hsub := BARV_SUBSET V 3 [u0, u1, u2, u3] (hul ▸ hb)
  exact hp.dist_ge_two (hul ▸ hsub (by simp [setOfList, elV]))
    (hul ▸ hsub (by simp [setOfList, elV])) huv

theorem GAMMAX_GAMMA2_X (V X : Set V3) (ul : List V3) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hn : ¬nullSet X)
    (hy1 : y1 = dist (elV ul 0) (elV ul 1)) (hy2 : y2 = dist (elV ul 0) (mxi V ul))
    (hy3 : y3 = dist (elV ul 0) (omegaListN V ul 3))
    (hy4 : y4 = dist (mxi V ul) (omegaListN V ul 3))
    (hy5 : y5 = dist (elV ul 1) (omegaListN V ul 3))
    (hy6 : y6 = dist (elV ul 1) (mxi V ul)) :
    0 ≤ dihY y1 y2 y3 y4 y5 y6 ∧
      gammaX V X lmfun =
        gamma2_x_div_azim_v2 (h0cut y1) (y1 * y1) * dihY y1 y2 y3 y4 y5 y6 := by
  have hn2 : ¬nullSet (mcell2 V ul) := hX ▸ hn
  have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb hn2
  have hby : dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) = dihY y1 y2 y3 y4 y5 y6 := by
    rw [DIHV_EQ_DIH_Y_4PT_B _ _ _ _ (fun hc => hncp (p21_collinear3_coplanar4 _ _ _ _ hc))
      (fun hc => hncp (p21_collinear3_coplanar4_last _ _ _ _ hc)), hy1, hy2, hy3, hy4, hy5, hy6]
  have hy1ge := p21m_el01_dist_ge_two hs hp hb hX hn
  refine ⟨DIH_Y_NN_B y1 y2 y3 y4 y5 y6 (by linarith)
    (by rw [hy1, hy2, hy3, hy4, hy5, hy6]; exact DELTA_Y_POS_4POINTS_B _ _ _ _), ?_⟩
  have hht : hl (truncateSimplex 1 ul) < Real.sqrt 2 := MCELL2_HL_LT_SQRT2 V ul hs hp hb hn2
  have hhh : hl (truncateSimplex 1 ul) = y1 / 2 := by rw [BARV3_TRUNC1 V ul hb, HL_2, ← hy1]
  obtain ⟨vl, hv0, hv1, hmxi, hom, hhlv, hcell, hbl⟩ := MCELL2_PERMUTE_01 V ul hs hp hb hn2
  have hsol1 : sol (elV ul 1) X = dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) *
      (1 - hl (truncateSimplex 1 ul) / Real.sqrt 2) := by
    have hsolv := MCELL2_SOL V (mcell2 V vl) vl (hl (truncateSimplex 1 ul)) hs hp hbl
      rfl hhlv hht (hcell ▸ hn2)
    rw [hv1, hX, hcell, hsolv, ← hv1, ← hv0, ← hmxi, ← hom, DIHV_SYM]
  rw [GAMMAX_MCELL2 V X ul hs hp hb hX hn,
    MCELL2_VOL V X ul (hl (truncateSimplex 1 ul)) hs hp hb hX rfl hn,
    MCELL2_SOL V X ul (hl (truncateSimplex 1 ul)) hs hp hb hX rfl hht hn,
    hsol1, MCELL2_DIHX V X ul hs hp hb hX hn, HL_2, ← hy1, mi_lmfun_h0cut, ← hby, hhh]
  simp only [gamma2_x_div_azim_v2]
  rw [← pow_two, Real.sqrt_sq (by linarith : 0 ≤ y1),
    show y1 / 2 / Real.sqrt 2 = y1 / (2 * Real.sqrt 2) by ring, mi_sqrt8_eq]
  ring

theorem TSKAJXY_2 (V X : Set V3) (ul : List V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hX : X = mcell2 V ul) : gammaX V X lmfun ≥ 0 := by
  by_cases hn : nullSet X
  · rw [GAMMAX_NULLSET V lmfun X ul 2 hs hp hb (hX ▸ BumpP4.MCELL2 V ul) hn]
  · obtain ⟨hy1n, hprod⟩ := GAMMAX_GAMMA2_X V X ul (dist (elV ul 0) (elV ul 1))
      (dist (elV ul 0) (mxi V ul)) (dist (elV ul 0) (omegaListN V ul 3))
      (dist (mxi V ul) (omegaListN V ul 3)) (dist (elV ul 1) (omegaListN V ul 3))
      (dist (elV ul 1) (mxi V ul)) hs hp hb hX hn rfl rfl rfl rfl rfl rfl
    have hy2 := p21m_el01_dist_ge_two hs hp hb hX hn
    have hlt := MCELL2_HL_LT_SQRT2 V ul hs hp hb (hX ▸ hn)
    have hy8 : dist (elV ul 0) (elV ul 1) ≤ Real.sqrt 8 := by
      have hlen : dist (elV ul 0) (elV ul 1) = 2 * hl (truncateSimplex 1 ul) := by
        rw [BARV3_TRUNC1 V ul hb, HL_2]; ring
      rw [hlen, mi_sqrt8_eq]; linarith
    rw [hprod]
    exact mul_nonneg (GRKIBMP (proj_grk_bank hnl) _ hy2 hy8) hy1n

def tsk_required_ineq : List String :=
  let cell3Hyp := ["QZECFIC wt0", "QZECFIC wt0 corner", "QZECFIC wt0 sqrt8",
    "QZECFIC wt1", "QZECFIC wt2 A", "CIHTIUM", "CJFZZDW"]
  let tsk := ["TSKAJXY-GXSABWC DIV", "TSKAJXY-IYOUOBF sharp v2",
    "TSKAJXY-IYOUOBF sym",
    "TSKAJXY-RIBCYXU sharp", "TSKAJXY-RIBCYXU sym", "TSKAJXY-TADIAMB",
    "TSKAJXY-WKGUESB sym", "TSKAJXY-XLLIPLS", "TSKAJXY-delta_x4",
    "TSKAJXY-eulerA"]
  let grk := ["GRKIBMP A V2", "GRKIBMP B V2"]
  cell3Hyp ++ tsk ++ grk

end WedgeClosedForms

/-! ## TSKAJXY_034 W1: geometric shell of the 0/4-cell arms -/

namespace TSKAJXY034W1

private theorem p21g_mem_affSpan3 {a u v p : V3}
    (hp : (p - a : V3) ∈ Submodule.span ℝ ({u - a, v - a} : Set V3)) :
    p ∈ (affineSpan ℝ ({a, u, v} : Set V3) : Set V3) := by
  rw [show p = (p -ᵥ a) +ᵥ a from (vsub_vadd p a).symm]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan ℝ (by simp))
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (by simp : a ∈ ({a, u, v} : Set V3))]
  refine Submodule.span_mono ?_ hp
  rintro _ (rfl | rfl); exact ⟨u, by simp, rfl⟩; exact ⟨v, by simp, rfl⟩

private theorem p21g_affdep4_coplanar {a b c d : V3}
    (h : affineDependent ({a, b, c, d} : Set V3)) : Coplanar ({a, b, c, d} : Set V3) := by
  rcases eq_or_ne a b with rfl | hab
  · simpa [Set.insert_eq_of_mem] using coplanar_triple a c d
  rcases eq_or_ne a c with rfl | hac
  · rw [show ({a, b, a, d} : Set V3) = {b, a, d} by ext; simp]; exact coplanar_triple b a d
  rcases eq_or_ne a d with rfl | had
  · rw [show ({a, b, c, a} : Set V3) = {b, c, a} by ext; simp]; exact coplanar_triple b c a
  have hdiff : ({a, b, c, d} : Set V3) \ {a} = {b, c, d} := by
    ext z; by_cases hz : z = a <;> simp [hz, hab, hac, had]
  rw [affineDependent,
    affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) (by simp : a ∈ ({a, b, c, d} : Set V3)),
    hdiff, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h
  by_cases hbb : (b - a : V3) ∈ Submodule.span ℝ ({c - a, d - a} : Set V3)
  · refine ⟨a, c, d, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact p21g_mem_affSpan3 hbb
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
  by_cases hcc : (c - a : V3) ∈ Submodule.span ℝ ({b - a, d - a} : Set V3)
  · refine ⟨a, b, d, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p21g_mem_affSpan3 hcc
    · exact mem_affineSpan ℝ (by simp)
  by_cases hdd : (d - a : V3) ∈ Submodule.span ℝ ({b - a, c - a} : Set V3)
  · refine ⟨a, b, c, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p21g_mem_affSpan3 hdd
  exfalso
  have s1 : LinearIndepOn ℝ id ({d - a} : Set V3) := LinearIndepOn.singleton (sub_ne_zero.mpr had.symm)
  have s2 : LinearIndepOn ℝ id ({c - a, d - a} : Set V3) :=
    LinearIndepOn.id_insert s1 fun hm => hcc (Submodule.span_mono (Set.subset_insert _ _) hm)
  exact h (LinearIndepOn.id_insert s2 hbb)

private theorem p21g_radv_sq_rad2X (v0 v1 v2 v3 : V3)
    (hnc : ¬ Coplanar ({v0, v1, v2, v3} : Set V3)) :
    radV {v0, v1, v2, v3} ^ 2 =
      rad2X (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
  have haff : ¬ affineDependent ({v0, v1, v2, v3} : Set V3) :=
    fun hd => hnc (p21g_affdep4_coplanar hd)
  have hgram : ∀ x y : V3, inner ℝ (x - y) (x - y) = inner ℝ x x + inner ℝ y y - 2 * inner ℝ x y :=
    fun x y => by rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]; ring
  set ga := inner ℝ (v1 - v0) (v1 - v0); set gb := inner ℝ (v2 - v0) (v2 - v0)
  set gc := inner ℝ (v3 - v0) (v3 - v0); set gab := inner ℝ (v1 - v0) (v2 - v0)
  set gac := inner ℝ (v1 - v0) (v3 - v0); set gbc := inner ℝ (v2 - v0) (v3 - v0)
  set n1 := ga * gb * gc - ga * (gbc * gbc) - gb * (gab * gc) + gb * (gac * gbc) +
    gc * (gab * gbc) - gc * (gac * gb)
  set n2 := ga * gb * gc - ga * (gbc * gc) - ga * (gab * gc) + ga * (gbc * gac) +
    gc * (gab * gac) - gb * (gac * gac)
  set n3 := ga * gb * gc - ga * (gb * gbc) - ga * (gb * gac) + ga * (gab * gbc) +
    gb * (gab * gac) - gc * (gab * gab)
  set dda := ga * gb * gc + 2 * (gbc * gac * gab) - ga * (gbc * gbc) - gb * (gac * gac) -
    gc * (gab * gab)
  have hc1 : ga * n1 + gab * n2 + gac * n3 = ga * dda := by ring
  have hc2 : gab * n1 + gb * n2 + gbc * n3 = gb * dda := by ring
  have hc3 : gac * n1 + gbc * n2 + gc * n3 = gc * dda := by ring
  have dA : dist v0 v1 ^ 2 = ga := by
    dsimp only [ga]; rw [real_inner_self_eq_norm_sq, dist_eq_norm, show v0 - v1 = -(v1 - v0) by abel, norm_neg]
  have dB : dist v0 v2 ^ 2 = gb := by
    dsimp only [gb]; rw [real_inner_self_eq_norm_sq, dist_eq_norm, show v0 - v2 = -(v2 - v0) by abel, norm_neg]
  have dC : dist v0 v3 ^ 2 = gc := by
    dsimp only [gc]; rw [real_inner_self_eq_norm_sq, dist_eq_norm, show v0 - v3 = -(v3 - v0) by abel, norm_neg]
  have d12 : dist v1 v2 ^ 2 = ga + gb - 2 * gab := by
    rw [dist_eq_norm, show v1 - v2 = (v1 - v0) - (v2 - v0) by abel, ← real_inner_self_eq_norm_sq, hgram]
  have d13 : dist v1 v3 ^ 2 = ga + gc - 2 * gac := by
    rw [dist_eq_norm, show v1 - v3 = (v1 - v0) - (v3 - v0) by abel, ← real_inner_self_eq_norm_sq, hgram]
  have d23 : dist v2 v3 ^ 2 = gb + gc - 2 * gbc := by
    rw [dist_eq_norm, show v2 - v3 = (v2 - v0) - (v3 - v0) by abel, ← real_inner_self_eq_norm_sq, hgram]
  have hdelt : deltaX ga gb gc (gb + gc - 2 * gbc) (ga + gc - 2 * gac) (ga + gb - 2 * gab) = 4 * dda := by
    simp only [deltaX, dda]; ring
  have hrho : rhoX ga gb gc (gb + gc - 2 * gbc) (ga + gc - 2 * gac) (ga + gb - 2 * gab) =
      4 * (ga * n1 + gb * n2 + gc * n3) := by simp only [rhoX, n1, n2, n3]; ring
  have hDpos : 0 < dda := by
    have hd : 0 < deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
      rw [← delta_delta_x]
      exact (POS_EQ_NOT_COPLANANR v0 v1 v2 v3).mpr fun hca => hnc (coplanar_eq_coplanar_alt.mpr hca)
    rw [dA, dB, dC, d23, d13, d12, hdelt] at hd; linarith
  set t1 := n1 / (2 * dda); set t2 := n2 / (2 * dda); set t3 := n3 / (2 * dda)
  have col1 : t1 * ga + t2 * gab + t3 * gac = ga / 2 := by
    simp only [t1, t2, t3]; field_simp [hDpos.ne']; linear_combination hc1
  have col2 : t1 * gab + t2 * gb + t3 * gbc = gb / 2 := by
    simp only [t1, t2, t3]; field_simp [hDpos.ne']; linear_combination hc2
  have col3 : t1 * gac + t2 * gbc + t3 * gc = gc / 2 := by
    simp only [t1, t2, t3]; field_simp [hDpos.ne']; linear_combination hc3
  set q : V3 := (t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0)) +ᵥ v0
  have hx0 : q - v0 = t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0) := by
    simp only [q, vadd_eq_add, add_sub_cancel_right]
  have M1 : inner ℝ (q - v0) (v1 - v0) = ga / 2 := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (v1 - v0) (v2 - v0), real_inner_comm (v1 - v0) (v3 - v0)]; exact col1
  have M2 : inner ℝ (q - v0) (v2 - v0) = gb / 2 := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (v2 - v0) (v3 - v0)]; exact col2
  have M3 : inner ℝ (q - v0) (v3 - v0) = gc / 2 := by
    rw [hx0]; simp only [inner_add_left, real_inner_smul_left]; exact col3
  have eqDist : ∀ v : V3, inner ℝ (q - v0) (v - v0) = inner ℝ (v - v0) (v - v0) / 2 →
      dist q v = dist q v0 := fun v hv => by
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [show q - v = (q - v0) - (v - v0) by abel, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hgram, hv]; ring
  have hcd : ∃ c : ℝ, ∀ w ∈ ({v0, v1, v2, v3} : Set V3), dist q w = c := by
    refine ⟨dist q v0, fun w hw => ?_⟩
    rcases hw with hw | hw | hw | hw
    · rw [hw]
    · rw [hw]; exact eqDist v1 M1
    · rw [hw]; exact eqDist v2 M2
    · rw [hw]; exact eqDist v3 M3
  have hdir : (affineSpan ℝ ({v0, v1, v2, v3} : Set V3)).direction =
      Submodule.span ℝ ({v1 - v0, v2 - v0, v3 - v0} : Set V3) := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (by simp : v0 ∈ _)]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, rfl | rfl | rfl | rfl, rfl⟩
      · simp
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · rintro _ (rfl | rfl | rfl)
      · exact Submodule.subset_span ⟨v1, by simp, rfl⟩
      · exact Submodule.subset_span ⟨v2, by simp, rfl⟩
      · exact Submodule.subset_span ⟨v3, by simp, rfl⟩
  have hxmem : t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0) ∈
      (affineSpan ℝ ({v0, v1, v2, v3} : Set V3)).direction := by
    rw [hdir]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hqcc : q = circumcenter ({v0, v1, v2, v3} : Set V3) :=
    OAPVION3_concl _ haff q
      (AffineSubspace.vadd_mem_of_mem_direction hxmem (subset_affineSpan ℝ _ (by simp))) hcd
  have hR := OAPVION2_concl ({v0, v1, v2, v3} : Set V3) haff v0 (by simp)
  rw [← hqcc] at hR
  have nfin : ‖q - v0‖ ^ 2 = (ga * n1 + gb * n2 + gc * n3) / (4 * dda) := by
    rw [← real_inner_self_eq_norm_sq, congrArg (inner ℝ (q - v0)) hx0]
    simp only [inner_add_right, real_inner_smul_right, M1, M2, M3, t1, t2, t3]
    ring
  rw [hR, dist_eq_norm, nfin]; simp only [rad2X, dA, dB, dC, d23, d13, d12, hdelt, hrho]; ring

private theorem p21g_plane_null (v0 p q : V3) :
    volume ((fun z : V3 => v0 + z) '' (Submodule.span ℝ ({p, q} : Set V3))) = 0 := by
  have hpre : (fun z : V3 => v0 + z) '' (Submodule.span ℝ ({p, q} : Set V3)) =
      (fun z : V3 => -v0 + z) ⁻¹' (Submodule.span ℝ ({p, q} : Set V3)) := by
    ext z; exact ⟨fun ⟨_, hw, h⟩ => by simpa [← h] using hw, fun h => ⟨-v0 + z, h, by abel⟩⟩
  rw [hpre, measure_preimage_add]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have hle : Module.finrank ℝ (Submodule.span ℝ ({p, q} : Set V3)) ≤ 2 := by
    have hh := finrank_span_finset_le_card (R := ℝ) ({p, q} : Finset V3)
    unfold Set.finrank at hh
    rw [show (({p, q} : Finset V3) : Set V3) = {p, q} by simp] at hh
    exact hh.trans ((Finset.card_insert_le p {q}).trans (by simp))
  rw [htop, finrank_top, show Module.finrank ℝ V3 = 3 from finrank_euclideanSpace_fin] at hle
  omega

private theorem p21g_vn_contra {V : Set V3} {ul vm : List V3}
    (h1 : voronoiNondg V ul) (h2 : voronoiNondg V vm)
    (hset : setOfList ul = setOfList vm) (hlen : ul.length = vm.length + 1) : False := by
  have e1 := h1.2.2; have e2 := h2.2.2
  simp only [voronoiList] at e1 e2; rw [hset, hlen] at e1; omega

theorem p21g_barV_distinct {V : Set V3} {x0 x1 x2 x3 : V3}
    (hb : barV V 3 [x0, x1, x2, x3]) :
    x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
  have hv0 : voronoiNondg V [x0] := hb.2 _ ⟨⟨[x1, x2, x3], rfl⟩, by simp⟩
  have hv1 : voronoiNondg V [x0, x1] := hb.2 _ ⟨⟨[x2, x3], rfl⟩, by simp⟩
  have hv2 : voronoiNondg V [x0, x1, x2] := hb.2 _ ⟨⟨[x3], rfl⟩, by simp⟩
  have hv3 : voronoiNondg V [x0, x1, x2, x3] := hb.2 _ ⟨⟨[], rfl⟩, by simp⟩
  refine ⟨fun h => p21g_vn_contra hv1 hv0 (by rw [← h]; ext; simp [setOfList]) rfl,
    fun h => p21g_vn_contra hv2 hv1 (by rw [← h]; ext; simp [setOfList]; tauto) rfl,
    fun h => p21g_vn_contra hv3 hv2 (by rw [← h]; ext; simp [setOfList]; tauto) rfl,
    fun h => p21g_vn_contra hv2 hv1 (by rw [← h]; ext; simp [setOfList]) rfl,
    fun h => p21g_vn_contra hv3 hv2 (by rw [← h]; ext; simp [setOfList]; tauto) rfl,
    fun h => p21g_vn_contra hv3 hv2 (by rw [← h]; ext; simp [setOfList]) rfl⟩

theorem p21g_ne_empty {X : Set V3} (hn : ¬ nullSet X) : X ≠ ∅ :=
  fun h => hn (h ▸ measure_empty)

private theorem p21g_mcell_ge4 {i : ℕ} {V : Set V3} {ul : List V3} (hi : 4 ≤ i) :
    mcell i V ul = mcell 4 V ul := by
  show (if i = 0 then mcell0 V ul else if i = 1 then mcell1 V ul
    else if i = 2 then mcell2 V ul else if i = 3 then mcell3 V ul else mcell4 V ul) = mcell4 V ul
  split_ifs <;> first | omega | rfl

private theorem p21g_mcell4_hlt {V : Set V3} {ul : List V3} (hne : mcell 4 V ul ≠ ∅) :
    hl ul < Real.sqrt 2 := by
  change (if hl ul < Real.sqrt 2 then convexHull ℝ (setOfList ul) else ∅) ≠ ∅ at hne
  split_ifs at hne with h; exact h; exact absurd rfl hne

private theorem p21g_mcell4_hull {V : Set V3} {ul : List V3} (hne : mcell 4 V ul ≠ ∅) :
    mcell 4 V ul = convexHull ℝ (setOfList ul) := by
  change (if hl ul < Real.sqrt 2 then convexHull ℝ (setOfList ul) else ∅) = _
  simp only [p21g_mcell4_hlt hne, ↓reduceIte]

private theorem p21g_VX_m4 (V : Set V3) (wl : List V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 wl)
    (hnull : ¬ nullSet (mcell 4 V wl)) : VX V (mcell 4 V wl) = setOfList wl := by
  rw [HDTFNFZ (v := 0) hs hp hb rfl hnull,
    LEPJBDJ V wl 4 hs hp hb (by omega) (by omega) (p21g_ne_empty hnull)]
  have hspec := Classical.epsilon_spec (p := fun vl : List V3 => vl.length = 4 ∧ initialSublist vl wl)
    ⟨wl, hb.1, ⟨[], by simp⟩⟩
  obtain ⟨yl, hy⟩ := hspec.2
  have hyl : yl = [] := List.eq_nil_of_length_eq_zero (by
    have := congrArg List.length hy; rw [List.length_append, hspec.1, hb.1] at this; omega)
  change setOfList (Classical.epsilon (fun vl : List V3 => vl.length = 4 ∧ initialSublist vl wl)) = _
  conv_rhs => rw [hy, hyl, List.append_nil]

private theorem p21g_gamma_of_VX_empty {V X : Set V3} (hVX : VX V X = ∅) :
    gammaX V X lmfun = volume.real X := by
  have hE : edgeX V X = ∅ := by
    ext e; simp only [edgeX, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, _, rfl, hu, -, -⟩; rw [hVX] at hu; exact hu
  simp [gammaX, totalSolid, setSum, hVX, hE]

theorem p21g_null_branch {V X : Set V3} (hnull : nullSet X) : gammaX V X lmfun ≥ 0 := by
  rw [p21g_gamma_of_VX_empty (by simp [VX, hnull]), Measure.real_def, hnull]; simp

theorem p21g_cell4_split (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (i : ℕ) (y1 y2 y3 y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hi : 4 ≤ i) (hX : X = mcell i V ul) (hn : ¬ nullSet X)
    (hul : ul = [u0, u1, u2, u3]) (hy1 : dist u0 u1 = y1) (hy2 : dist u0 u2 = y2)
    (hy3 : dist u0 u3 = y3) (hy4 : dist u2 u3 = y4) (hy5 : dist u1 u3 = y5)
    (hy6 : dist u1 u2 = y6) :
    volume.real X = volY y1 y2 y3 y4 y5 y6 ∧
      gammaX V X lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun :=
  gammaX_gamm4fgcy V X ul u0 u1 u2 u3 i y1 y2 y3 y4 y5 y6 hs hp hb hi hX hn hul
    hy1 hy2 hy3 hy4 hy5 hy6

private theorem p21g_not_critEdgeY {V X : Set V3} {u v : V3}
    (hcrit : criticalEdgeX V X = ∅) (hu : u ∈ VX V X) (hv : v ∈ VX V X)
    (hne : u ≠ v) : ¬ criticalEdgeY (dist u v) := fun ⟨h1, h2⟩ => by
  have hmem : {u, v} ∈ criticalEdgeX V X :=
    ⟨u, v, rfl, ⟨u, v, rfl, hu, hv, hne⟩, by rw [HL_2]; linarith, by rw [HL_2]; linarith⟩
  rw [hcrit] at hmem; exact hmem

private theorem p21g_coplanar_delta_y (u0 u1 u2 u3 : V3) :
    ¬ Coplanar ({u0, u1, u2, u3} : Set V3) ↔
      0 < deltaY (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
        (dist u1 u3) (dist u1 u2) := by
  have hdelta : deltaY (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
        (dist u1 u3) (dist u1 u2) =
      deltaP (dist u0 u1 ^ 2) (dist u0 u2 ^ 2) (dist u0 u3 ^ 2)
        (dist u1 u2 ^ 2) (dist u1 u3 ^ 2) (dist u2 u3 ^ 2) := by
    simp only [deltaY, pow_two, delta_delta_x]
  rw [hdelta, POS_EQ_NOT_COPLANANR, coplanar_eq_coplanar_alt]

private theorem p21g_len_bounds {V : Set V3} (hp : Packing V)
    {u0 u1 u2 u3 : V3} (hb : barV V 3 [u0, u1, u2, u3])
    (hlt : hl [u0, u1, u2, u3] < Real.sqrt 2)
    {u v : V3} (hu : u ∈ ({u0, u1, u2, u3} : Set V3))
    (hv : v ∈ ({u0, u1, u2, u3} : Set V3)) (hne : u ≠ v) :
    2 ≤ dist u v ∧ dist u v ≤ Real.sqrt 8 := by
  have hset : setOfList [u0, u1, u2, u3] = {u0, u1, u2, u3} := by ext; simp [setOfList]
  have hsub : ({u0, u1, u2, u3} : Set V3) ⊆ V := hset ▸ (hb.2 _ ⟨⟨[], rfl⟩, by simp⟩).2.1
  have haff : ¬ affineDependent ({u0, u1, u2, u3} : Set V3) :=
    hset ▸ BARV_AFFINE_INDEPENDENT V [u0, u1, u2, u3] 3 hp hb
  have hhl : hl [u0, u1, u2, u3] = radV {u0, u1, u2, u3} := hset ▸ rfl
  refine ⟨hp.dist_ge_two (hsub hu) (hsub hv) hne, ?_⟩
  have htri := dist_triangle u (circumcenter {u0, u1, u2, u3}) v
  rw [dist_comm u (circumcenter _), ← OAPVION2 _ haff u hu, ← OAPVION2 _ haff v hv, ← hhl] at htri
  rw [mi_sqrt8_eq]; linarith

private theorem p21g_not_coplanar_m4 {V : Set V3} {u0 u1 u2 u3 : V3}
    (hX4 : mcell 4 V [u0, u1, u2, u3] = convexHull ℝ (setOfList [u0, u1, u2, u3]))
    (hnl : ¬ nullSet (mcell 4 V [u0, u1, u2, u3])) :
    ¬ Coplanar ({u0, u1, u2, u3} : Set V3) := by
  have hset : setOfList [u0, u1, u2, u3] = {u0, u1, u2, u3} := by ext; simp [setOfList]
  rw [hset] at hX4
  rintro ⟨p, q, r, hsub⟩
  have hsub2 : convexHull ℝ ({u0, u1, u2, u3} : Set V3) ⊆ (affineSpan ℝ ({p, q, r} : Set V3) : Set V3) :=
    convexHull_min hsub (affineSpan ℝ _).convex
  have hspan : (affineSpan ℝ ({p, q, r} : Set V3) : Set V3) ⊆
      (fun z : V3 => p + z) '' (Submodule.span ℝ ({q - p, r - p} : Set V3)) := by
    have hW : affineSpan ℝ ({p, q, r} : Set V3) ≤
        AffineSubspace.mk' p (Submodule.span ℝ ({q - p, r - p} : Set V3)) := by
      rw [affineSpan_le]; rintro _ (rfl | rfl | rfl)
      · exact AffineSubspace.mem_mk'.mpr (by rw [vsub_self]; exact Submodule.zero_mem _)
      · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
      · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
    exact fun z hz => ⟨z -ᵥ p, AffineSubspace.mem_mk'.mp (hW hz), by simp⟩
  exact hnl (measure_mono_null (hX4 ▸ hsub2.trans hspan) (p21g_plane_null p (q - p) (r - p)))

private theorem p21g_rad2_lt2 {u0 u1 u2 u3 : V3}
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3))
    (hlt : hl [u0, u1, u2, u3] < Real.sqrt 2) :
    rad2X (dist u0 u1 ^ 2) (dist u0 u2 ^ 2) (dist u0 u3 ^ 2)
      (dist u2 u3 ^ 2) (dist u1 u3 ^ 2) (dist u1 u2 ^ 2) < 2 := by
  have hset : setOfList [u0, u1, u2, u3] = {u0, u1, u2, u3} := by ext; simp [setOfList]
  have haff : ¬ affineDependent ({u0, u1, u2, u3} : Set V3) := fun hd => hnc (p21g_affdep4_coplanar hd)
  have hhl : radV ({u0, u1, u2, u3} : Set V3) = hl [u0, u1, u2, u3] := hset ▸ rfl
  have hnn : 0 ≤ hl [u0, u1, u2, u3] := by rw [← hhl, OAPVION2 _ haff u0 (by simp)]; exact dist_nonneg
  rw [← p21g_radv_sq_rad2X u0 u1 u2 u3 hnc, hhl]
  have hsq := (sq_lt_sq₀ hnn (Real.sqrt_nonneg 2)).mpr hlt
  rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

theorem p21g_cell0_branch {V X : Set V3} (hs : saturated V) (hp : Packing V)
    {ul : List V3} (hb : barV V 3 ul) {i : ℕ} (hi : i = 0)
    (hX : X = mcell i V ul) : gammaX V X lmfun ≥ 0 := by
  by_cases hnull : nullSet X
  · exact p21g_null_branch hnull
  · have hX0 : X = mcell 0 V ul := hi ▸ hX
    rw [p21g_gamma_of_VX_empty (by rw [HDTFNFZ (v := 0) hs hp hb hX0 hnull, hX0, LEPJBDJ_0 V ul hs hp hb]),
      Measure.real_def]
    exact ENNReal.toReal_nonneg

theorem p21g_cell4_antecedents {V X : Set V3} (hs : saturated V)
    (hp : Packing V) {ul : List V3} (hb : barV V 3 ul) {i : ℕ} (hi : 4 ≤ i)
    (hX : X = mcell i V ul) (hn : ¬ nullSet X) (hcrit : criticalEdgeX V X = ∅)
    {u0 u1 u2 u3 : V3} (hul : ul = [u0, u1, u2, u3]) :
    (2 ≤ dist u0 u1 ∧ dist u0 u1 ≤ Real.sqrt 8) ∧
    (2 ≤ dist u0 u2 ∧ dist u0 u2 ≤ Real.sqrt 8) ∧
    (2 ≤ dist u0 u3 ∧ dist u0 u3 ≤ Real.sqrt 8) ∧
    (2 ≤ dist u2 u3 ∧ dist u2 u3 ≤ Real.sqrt 8) ∧
    (2 ≤ dist u1 u3 ∧ dist u1 u3 ≤ Real.sqrt 8) ∧
    (2 ≤ dist u1 u2 ∧ dist u1 u2 ≤ Real.sqrt 8) ∧
    ¬ criticalEdgeY (dist u0 u1) ∧ ¬ criticalEdgeY (dist u0 u2) ∧
    ¬ criticalEdgeY (dist u0 u3) ∧ ¬ criticalEdgeY (dist u2 u3) ∧
    ¬ criticalEdgeY (dist u1 u3) ∧ ¬ criticalEdgeY (dist u1 u2) ∧
    0 < deltaY (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
        (dist u1 u3) (dist u1 u2) ∧
    rad2X (dist u0 u1 ^ 2) (dist u0 u2 ^ 2) (dist u0 u3 ^ 2)
        (dist u2 u3 ^ 2) (dist u1 u3 ^ 2) (dist u1 u2 ^ 2) < 2 := by
  subst hul
  have hX4 : X = mcell 4 V [u0, u1, u2, u3] := hX.trans (p21g_mcell_ge4 hi)
  have hnl4 : ¬ nullSet (mcell 4 V [u0, u1, u2, u3]) := hX4 ▸ hn
  have hne4 := p21g_ne_empty hnl4
  have hset : setOfList [u0, u1, u2, u3] = {u0, u1, u2, u3} := by ext; simp [setOfList]
  have hVX : VX V X = {u0, u1, u2, u3} := by rw [hX4, p21g_VX_m4 V _ hp hs hb hnl4, hset]
  have hhlt := p21g_mcell4_hlt hne4
  have hd := p21g_barV_distinct hb
  have nc := p21g_not_coplanar_m4 (p21g_mcell4_hull hne4) hnl4
  have hm : ∀ w ∈ ({u0, u1, u2, u3} : Set V3), w ∈ VX V X := fun _ hw => hVX ▸ hw
  exact ⟨p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.1,
    p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.2.1,
    p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.2.2.1,
    p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.2.2.2.2.2,
    p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.2.2.2.2.1,
    p21g_len_bounds hp hb hhlt (by simp) (by simp) hd.2.2.2.1,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.1,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.2.1,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.2.2.1,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.2.2.2.2.2,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.2.2.2.2.1,
    p21g_not_critEdgeY hcrit (hm _ (by simp)) (hm _ (by simp)) hd.2.2.2.1,
    (p21g_coplanar_delta_y u0 u1 u2 u3).mp nc,
    p21g_rad2_lt2 nc hhlt⟩

end TSKAJXY034W1

end Kepler.Text
