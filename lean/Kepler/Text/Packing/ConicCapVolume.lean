/-
Kepler.Text.Packing.ConicCapVolume — Conic-cap and conic-cap-wedge volume suite
(HOL `VOLUME_CONIC_CAP`, `VOLUME_CONIC_CAP_WEDGE_WEAK`, `MEASURABLE_CONIC_CAP_WEDGE`,
and `AZIM_EQ_0_PI_IMP_COPLANAR`), depending only on `Kepler.Geom.*`.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Kepler.Geom.Azim
public import Kepler.Geom.AzimLemmas
public import Kepler.Geom.SectorArea
public import Kepler.Geom.Volume
public import Kepler.Geom.WedgeVolume
public import Kepler.Geom.Coplanar
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Kepler.Text.Packing.ConicCapVolume

Measurability, boundedness, and exact Lebesgue volume formulas for conic caps
(`VOLUME_CONIC_CAP`) and conic-cap wedges (`VOLUME_CONIC_CAP_WEDGE_WEAK`) in
`ℝ³`, plus `AZIM_EQ_0_PI_IMP_COPLANAR`.
-/

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Definitions and Translation Helpers -/

/-- HOL `conic_cap` (`flyspeck_multivariate.ml:4832`). -/
noncomputable def ccvConicCap (v0 v1 : V3) (r a : ℝ) : Set V3 :=
  Metric.closedBall v0 r ∩
    {x : V3 | (x - v0) ⬝ᵥ (v1 - v0) > dist x v0 * dist v1 v0 * a}

private lemma ccv_collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  rcases eq_or_ne a x with rfl | h
  · simp [collinear3_of_eq rfl]
  · rw [collinear3_iff_smul h, collinear3_iff_smul (sub_ne_zero.mpr h)]; simp

private lemma ccv_azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [ccv_collinear3_zero_sub (x := x), ccv_collinear3_zero_sub (x := x)]
  congr 2; funext θ; apply propext
  simp [AzimSpec, dist_eq_norm, sub_eq_zero]

private lemma ccv_wedge_sub_self (x a b c : V3) :
    Kepler.Geom.wedge x a b c =
      (x + ·) '' Kepler.Geom.wedge 0 (a - x) (b - x) (c - x) := by
  ext y; refine ⟨fun hy => ⟨y - x, ?_, add_sub_cancel x y⟩, fun ⟨u, hu, hy⟩ => ?_⟩
  · exact ⟨fun h => hy.1 (ccv_collinear3_zero_sub.2 h),
      by rw [← ccv_azim_sub_self]; exact hy.2.1,
      by rw [← ccv_azim_sub_self, ← ccv_azim_sub_self]; exact hy.2.2⟩
  · subst hy
    refine ⟨?_, ?_, ?_⟩
    · simpa [ccv_collinear3_zero_sub (x := x)] using hu.1
    · simpa [ccv_azim_sub_self x] using hu.2.1
    · simpa [ccv_azim_sub_self x] using hu.2.2

private lemma ccv_azim_eq_zero_of_collinearY (v0 v1 w y : V3) (h : Collinear3 v0 v1 y) :
    azim v0 v1 w y = 0 := by
  unfold azim; exact ite_eq_left_iff.2 fun hn => absurd (Or.inr h) hn

private lemma ccv_wedge_simple (v0 v1 w1 w2 : V3) :
    Kepler.Geom.wedge v0 v1 w1 w2 =
      {y | 0 < azim v0 v1 w1 y ∧ azim v0 v1 w1 y < azim v0 v1 w1 w2} := by
  ext y; refine ⟨fun h => ⟨h.2.1, h.2.2⟩, fun ⟨h1, h2⟩ => ⟨fun hc => ?_, h1, h2⟩⟩
  rw [ccv_azim_eq_zero_of_collinearY v0 v1 w1 y hc] at h1; linarith

private lemma ccv_conicCap_add_left (v0 v1 : V3) (r a : ℝ) :
    ccvConicCap v0 v1 r a = (v0 + ·) '' ccvConicCap 0 (v1 - v0) r a := by
  ext x
  refine ⟨fun ⟨hb, hc⟩ => ⟨x - v0, ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hb,
      by simpa [dist_eq_norm] using hc⟩, add_sub_cancel v0 x⟩, ?_⟩
  rintro ⟨y, ⟨hb, hc⟩, rfl⟩
  exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hb,
    by simpa [dist_eq_norm] using hc⟩

private lemma ccv_conicCap_empty {v0 : V3} (r a : ℝ) : ccvConicCap v0 v0 r a = ∅ := by
  ext x; simp [ccvConicCap]

private lemma ccv_conicCap_rle0 {v0 v1 : V3} (r a : ℝ) (hr : r ≤ 0) :
    ccvConicCap v0 v1 r a = ∅ := by
  ext x; simp only [ccvConicCap, Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hb hc
  have hx : x = v0 := dist_eq_zero.1 (le_antisymm (hb.trans hr) dist_nonneg)
  simp [hx] at hc

private lemma ccv_conicCap_empty_of_ge (v0 v1 : V3) (r a : ℝ) (ha : 1 ≤ a) :
    ccvConicCap v0 v1 r a = ∅ := by
  ext x; simp only [ccvConicCap, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro _ hx
  have hcs : (x - v0) ⬝ᵥ (v1 - v0) ≤ ‖x - v0‖ * ‖v1 - v0‖ :=
    (le_abs_self _).trans (by rw [← inner_eq_dot]; exact abs_real_inner_le_norm _ _)
  have hmul : ‖x - v0‖ * ‖v1 - v0‖ ≤ ‖x - v0‖ * ‖v1 - v0‖ * a := by
    nlinarith [mul_nonneg (norm_nonneg (x - v0)) (norm_nonneg (v1 - v0))]
  rw [dist_eq_norm, dist_eq_norm] at hx; linarith

/-! ## Measurability and Boundedness of Conic Caps -/

theorem measurableConicCap (v0 v1 : V3) (r a : ℝ) :
    MeasurableSet (ccvConicCap v0 v1 r a) := by
  refine Metric.isClosed_closedBall.measurableSet.inter ?_
  have hf : Continuous fun x : V3 => (x - v0) ⬝ᵥ (v1 - v0) - dist x v0 * dist v1 v0 * a := by
    fun_prop
  convert hf.measurable (measurableSet_Ioi (a := (0 : ℝ))) using 1
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, sub_pos, gt_iff_lt]

theorem boundedConicCap (v0 v1 : V3) (r a : ℝ) :
    Bornology.IsBounded (ccvConicCap v0 v1 r a) :=
  Metric.isBounded_closedBall.subset Set.inter_subset_left

/-! ## Orthonormal Frame Projection Model -/

private lemma ccv_on3_norm_sq (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) (x : V3) :
    ‖x‖ ^ 2 = (x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2 := by
  have hz : ‖zOf e1 e2 x‖ ^ 2 = (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [zOf]; ring
  have h12 := he.2.2.2.1; have h13 := he.2.2.2.2.1; have h23 := he.2.2.2.2.2.1
  rw [hz, norm_sq_eq_dot, on3_expand he x]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, he.1, he.2.1, he.2.2.1, h12, h13, h23,
    dotProduct_comm e2 e1, dotProduct_comm e3 e1, dotProduct_comm e3 e2]
  ring

private def ccvCapProj (r a : ℝ) : Set (ℝ × ℂ) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ r ^ 2 ∧ a * Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) < p.1}

private lemma ccv_capProj_meas (r a : ℝ) : MeasurableSet (ccvCapProj r a) := by
  have hqc : Continuous fun p : ℝ × ℂ => p.1 ^ 2 + ‖p.2‖ ^ 2 := by fun_prop
  exact (measurableSet_le hqc.measurable measurable_const).inter
    (measurableSet_lt (measurable_const.mul hqc.sqrt.measurable) measurable_fst)

private lemma ccv_mem_capProj_iff {w : V3} (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3)
    {b : ℝ} (hb : 0 < b) (hax : (w : V3) = b • e3) (r a : ℝ) (hr : 0 ≤ r) (x : V3) :
    x ∈ ccvConicCap 0 w r a ↔ (x ⬝ᵥ e3, zOf e1 e2 x) ∈ ccvCapProj r a := by
  have he31 : ‖(e3 : V3)‖ = 1 := by
    have h := norm_sq_eq_dot (x := e3); rw [he.2.2.1] at h; nlinarith [norm_nonneg e3]
  have hwnorm : ‖w‖ = b := by rw [hax, norm_smul, Real.norm_eq_abs, abs_of_pos hb, he31, mul_one]
  have hdot : x ⬝ᵥ w = b * (x ⬝ᵥ e3) := by rw [hax]; simp [dotProduct_smul]
  have hnorm := ccv_on3_norm_sq e1 e2 e3 he x
  have hmem : x ∈ ccvConicCap 0 w r a ↔ ‖x‖ ≤ r ∧ x ⬝ᵥ w > ‖x‖ * ‖w‖ * a := by simp [ccvConicCap]
  rw [hmem, hwnorm, hdot]
  simp only [ccvCapProj, Set.mem_ofPred_eq, ← hnorm, Real.sqrt_sq (norm_nonneg x),
    ← sq_le_sq₀ (norm_nonneg x) hr, gt_iff_lt]
  exact and_congr_right fun _ =>
    ⟨fun h => lt_of_mul_lt_mul_left (by linarith : b * (a * ‖x‖) < b * (x ⬝ᵥ e3)) hb.le,
     fun h => by linarith [mul_lt_mul_of_pos_left h hb]⟩

/-! ## Slice Area (Discs and Sectors) and Radial Integral -/

private lemma ccv_cone_sq_lt_iff {t a ζ2 : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hζ : 0 ≤ ζ2) :
    a * Real.sqrt (t ^ 2 + ζ2) < t ↔ ζ2 < (1 - a ^ 2) / a ^ 2 * t ^ 2 := by
  have hX0 : 0 ≤ t ^ 2 + ζ2 := by positivity
  rw [← sq_lt_sq₀ (by positivity) ht.le, mul_pow, Real.sq_sqrt hX0,
    show (1 - a ^ 2) / a ^ 2 * t ^ 2 = (1 - a ^ 2) * t ^ 2 / a ^ 2 by ring,
    lt_div_iff₀ (by positivity : 0 < a ^ 2)]
  constructor <;> intro h <;> nlinarith

private lemma ccv_ofReal_sq_pi (R : ℝ) (hR : 0 ≤ R) :
    ENNReal.ofReal R ^ 2 * ((NNReal.pi : NNReal) : ENNReal) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hpi : ((NNReal.pi : NNReal) : ENNReal) = ENNReal.ofReal Real.pi :=
    ENNReal.coe_nnreal_eq NNReal.pi
  rw [hpi, sq, ← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul (mul_nonneg hR hR)]
  congr 1; ring

private lemma ccv_volume_lensDisc (X Y : ℝ) :
    volume {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y} = ENNReal.ofReal (Real.pi * min X Y) := by
  rcases lt_or_ge X 0 with hXneg | hX0
  · have he : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ζ h => by linarith [sq_nonneg ‖ζ‖, h.1]
    rw [he, measure_empty, eq_comm, ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ((min_le_left X Y).trans hXneg.le)
  rcases lt_or_ge Y 0 with hYneg | hY0
  · have he : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ζ h => by linarith [sq_nonneg ‖ζ‖, h.2]
    rw [he, measure_empty, eq_comm, ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ((min_le_right X Y).trans hYneg.le)
  rcases le_or_gt Y X with hYX | hXY
  · have hset : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y} = Metric.ball (0 : ℂ) (Real.sqrt Y) := by
      ext ζ; simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
        ← sq_lt_sq₀ (norm_nonneg ζ) (Real.sqrt_nonneg Y), Real.sq_sqrt hY0]
      exact ⟨fun h => h.2, fun h => ⟨h.le.trans hYX, h⟩⟩
    rw [hset, Complex.volume_ball, ccv_ofReal_sq_pi _ (Real.sqrt_nonneg Y), Real.sq_sqrt hY0,
      min_eq_right hYX]
  · have hset : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y} = Metric.closedBall (0 : ℂ) (Real.sqrt X) := by
      ext ζ; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
        ← sq_le_sq₀ (norm_nonneg ζ) (Real.sqrt_nonneg X), Real.sq_sqrt hX0]
      exact ⟨fun h => h.1, fun h => ⟨h, h.trans_lt hXY⟩⟩
    rw [hset, Complex.volume_closedBall, ccv_ofReal_sq_pi _ (Real.sqrt_nonneg X), Real.sq_sqrt hX0,
      min_eq_left hXY.le]

private lemma ccv_volume_sectorClosed {u : ℂ} (hu : u ≠ 0) (R θ : ℝ) (hR : 0 ≤ R)
    (hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * Real.pi) :
    volume {ζ : ℂ | ‖ζ‖ ≤ R ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ}
      = ENNReal.ofReal (R ^ 2 * θ / 2) := by
  rcases eq_or_lt_of_le hR with rfl | hpos
  · have he : {ζ : ℂ | ‖ζ‖ ≤ 0 ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ζ ⟨h1, h2, _⟩ => by
        have : ζ = 0 := norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _))
        simp [this, ang, angArg] at h2
    rw [he, measure_empty]; simp
  · have hs0 : volume (Metric.sphere (0 : ℂ) R) = 0 := by
      rw [← frontier_ball (0 : ℂ) hpos.ne']; exact (convex_ball (0 : ℂ) R).addHaar_frontier volume
    have hsub : {ζ : ℂ | ‖ζ‖ ≤ R ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} ⊆
        {ζ : ℂ | ‖ζ‖ < R ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} ∪ Metric.sphere (0 : ℂ) R := by
      intro z hz
      rcases lt_or_eq_of_le hz.1 with hlt | heq
      · exact Or.inl ⟨hlt, hz.2⟩
      · exact Or.inr (by simpa [Metric.mem_sphere] using heq)
    rw [← volume_sector_rot hu hR hθ0 hθ2π]
    refine le_antisymm ?_ (measure_mono fun z hz => ⟨hz.1.le, hz.2⟩)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hs0, add_zero]))

private lemma ccv_lintegral_ofReal_Ioc {g : ℝ → ℝ} {x y : ℝ} (hg : Continuous g)
    (hxy : x ≤ y) (hnn : ∀ t ∈ Set.Ioc x y, 0 ≤ g t) :
    ∫⁻ t in Set.Ioc x y, ENNReal.ofReal (g t) = ENNReal.ofReal (∫ t in x..y, g t) := by
  have hint : IntegrableOn g (Set.Ioc x y) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).1 (hg.intervalIntegrable x y)
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioc x y)] g := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht using hnn t ht
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ← intervalIntegral.integral_of_le hxy]

private lemma ccv_lintegral_core (r a C : ℝ) (hr : 0 < r) (ha : 0 < a) (ha1 : a < 1)
    (hC : 0 ≤ C) :
    ∫⁻ t : ℝ, (if 0 < t then
        ENNReal.ofReal (C * min (r ^ 2 - t ^ 2) ((1 - a ^ 2) / a ^ 2 * t ^ 2)) else 0)
      = ENNReal.ofReal (C * (2 * (1 - a) * r ^ 3 / 3)) := by
  set s := (1 - a ^ 2) / a ^ 2
  have hs : 0 < s := div_pos (by nlinarith) (by positivity)
  have har0 : 0 ≤ a * r := by positivity
  have harr : a * r ≤ r := by nlinarith
  have hmin1 : ∀ t ∈ Set.Ioc 0 (a * r), min (r ^ 2 - t ^ 2) (s * t ^ 2) = s * t ^ 2 := fun t ht => by
    have ht2 : t ^ 2 ≤ a ^ 2 * r ^ 2 := by
      have := (sq_le_sq₀ ht.1.le har0).2 ht.2; rwa [mul_pow] at this
    refine min_eq_right ?_
    have hst : s * t ^ 2 ≤ s * (a ^ 2 * r ^ 2) := mul_le_mul_of_nonneg_left ht2 hs.le
    have hsa : s * (a ^ 2 * r ^ 2) = (1 - a ^ 2) * r ^ 2 := by dsimp only [s]; field_simp
    nlinarith
  have hmin2 : ∀ t ∈ Set.Ioc (a * r) r, min (r ^ 2 - t ^ 2) (s * t ^ 2) = r ^ 2 - t ^ 2 := fun t ht => by
    have ht2 : a ^ 2 * r ^ 2 < t ^ 2 := by
      have := (sq_lt_sq₀ har0 (har0.trans_lt ht.1).le).2 ht.1; rwa [mul_pow] at this
    refine min_eq_left ?_
    have hst : (1 - a ^ 2) * r ^ 2 < s * t ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left ht2 hs
      have h2 : s * (a ^ 2 * r ^ 2) = (1 - a ^ 2) * r ^ 2 := by dsimp only [s]; field_simp
      linarith
    nlinarith
  set f : ℝ → ENNReal := fun t =>
    if 0 < t then ENNReal.ofReal (C * min (r ^ 2 - t ^ 2) (s * t ^ 2)) else 0
  have hcompl : ∫⁻ t in (Set.Ioc 0 r)ᶜ, f t = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioc.compl fun t ht => ?_
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht0 | htr
    · exact ite_eq_right_iff.2 fun h => absurd h (not_lt.2 ht0)
    · dsimp only [f, Pi.zero_apply]
      rw [ite_eq_left_iff.2 fun h => absurd (hr.trans htr) h, ENNReal.ofReal_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hC
        ((min_le_left _ _).trans (by nlinarith [(sq_lt_sq₀ hr.le (hr.trans htr).le).2 htr]))
  have hsplit : ∫⁻ t, f t = (∫⁻ t in Set.Ioc 0 (a * r), f t) + ∫⁻ t in Set.Ioc (a * r) r, f t := by
    rw [← lintegral_add_compl f measurableSet_Ioc, hcompl, add_zero,
      ← Set.Ioc_union_Ioc_eq_Ioc har0 harr,
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
  have hI1 : ∫⁻ t in Set.Ioc 0 (a * r), f t = ENNReal.ofReal (C * (s * (a * r) ^ 3 / 3)) := by
    have hcongr : ∫⁻ t in Set.Ioc 0 (a * r), f t =
        ∫⁻ t in Set.Ioc 0 (a * r), ENNReal.ofReal (C * (s * t ^ 2)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
        simp only [f, ht.1, ↓reduceIte, hmin1 t ht]
    rw [hcongr, ccv_lintegral_ofReal_Ioc (by fun_prop) har0 fun t _ => by positivity,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
    congr 1; ring
  have hI2 : ∫⁻ t in Set.Ioc (a * r) r, f t =
      ENNReal.ofReal (C * (r ^ 2 * (r - a * r) - (r ^ 3 - (a * r) ^ 3) / 3)) := by
    have hcongr : ∫⁻ t in Set.Ioc (a * r) r, f t =
        ∫⁻ t in Set.Ioc (a * r) r, ENNReal.ofReal (C * (r ^ 2 - t ^ 2)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
        simp only [f, har0.trans_lt ht.1, ↓reduceIte, hmin2 t ht]
    rw [hcongr, ccv_lintegral_ofReal_Ioc (by fun_prop) harr fun t ht =>
      mul_nonneg hC (sub_nonneg.2 ((sq_le_sq₀ (har0.trans_lt ht.1).le hr.le).2 ht.2)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((continuous_pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    congr 1; ring
  have hp1 : 0 ≤ C * (s * (a * r) ^ 3 / 3) := by positivity
  have hp2 : 0 ≤ C * (r ^ 2 * (r - a * r) - (r ^ 3 - (a * r) ^ 3) / 3) := by
    have : r ^ 2 * (r - a * r) - (r ^ 3 - (a * r) ^ 3) / 3 = (1 - a) ^ 2 * (2 + a) * r ^ 3 / 3 := by ring
    rw [this]; exact mul_nonneg hC (by positivity)
  rw [hsplit, hI1, hI2, ← ENNReal.ofReal_add hp1 hp2, ← mul_add]
  congr 2; dsimp only [s]; field_simp; ring

/-! ## Origin Conic-Cap Volume and Public Theorems -/

private lemma ccv_volume_conicCap_zero {w : V3} (r a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hw : w ≠ 0) :
    volume (ccvConicCap 0 w r a) = ENNReal.ofReal (2 / 3 * Real.pi * (1 - a) * r ^ 3) := by
  obtain ⟨e1, e2, e3, he, halign⟩ := exists_on3_eq_smul w hw
  have hax : w = dist w 0 • e3 := by rwa [dist_zero_right]
  have hbw : 0 < dist w 0 := by rw [dist_zero_right]; exact norm_pos_iff.2 hw
  have hpre : ccvConicCap 0 w r a = (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) ⁻¹' ccvCapProj r a :=
    Set.ext (ccv_mem_capProj_iff e1 e2 e3 he hbw hax r a hr.le)
  rw [hpre, (measurePreserving_proj e1 e2 e3 he).measure_preimage (ccv_capProj_meas r a).nullMeasurableSet,
    Measure.prod_apply (ccv_capProj_meas r a)]
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' ccvCapProj r a) =
      if 0 < t then ENNReal.ofReal (Real.pi * min (r ^ 2 - t ^ 2) ((1 - a ^ 2) / a ^ 2 * t ^ 2))
      else 0 := fun t => by
    by_cases ht : 0 < t
    · rw [ite_eq_left_iff.2 fun h => absurd ht h, ← ccv_volume_lensDisc]
      congr 1; ext ζ
      simp only [Set.mem_preimage, ccvCapProj, Set.mem_ofPred_eq,
        ccv_cone_sq_lt_iff ha ht (sq_nonneg ‖ζ‖)]
      exact and_congr_left fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    · rw [ite_eq_right_iff.2 fun h => absurd h ht,
        show Prod.mk t ⁻¹' ccvCapProj r a = ∅ from Set.eq_empty_of_forall_notMem fun ζ h => by
          linarith [mul_nonneg ha.le (Real.sqrt_nonneg (t ^ 2 + ‖ζ‖ ^ 2)), h.2],
        measure_empty]
  simp_rw [hslice]
  rw [ccv_lintegral_core r a Real.pi hr ha ha1 Real.pi_pos.le]
  congr 1; ring

theorem volumeConicCap (v0 v1 : V3) (r a : ℝ) (ha : 0 < a) :
    MeasurableSet (ccvConicCap v0 v1 r a) ∧
      volume.real (ccvConicCap v0 v1 r a) =
        if v1 = v0 ∨ 1 ≤ a ∨ r < 0 then 0
        else 2 / 3 * Real.pi * (1 - a) * r ^ 3 := by
  refine ⟨measurableConicCap v0 v1 r a, ?_⟩
  rcases eq_or_ne v1 v0 with rfl | hne
  · simp [ccv_conicCap_empty, Measure.real_def]
  by_cases hage : 1 ≤ a
  · simp [ccv_conicCap_empty_of_ge v0 v1 r a hage, hage, Measure.real_def]
  by_cases hrneg : r < 0
  · simp [ccv_conicCap_rle0 r a hrneg.le, hrneg, Measure.real_def]
  have ha1 : a < 1 := lt_of_not_ge hage
  have hr0 : 0 ≤ r := not_lt.1 hrneg
  rw [ite_eq_right_iff.2 fun h => False.elim (by rcases h with h | h | h <;> [exact hne h; exact hage h; exact hrneg h])]
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp [ccv_conicCap_rle0 0 a le_rfl, Measure.real_def]
  · rw [ccv_conicCap_add_left, volume_real_add_left, Measure.real_def,
      ccv_volume_conicCap_zero r a ha ha1 hrpos (sub_ne_zero.2 hne),
      ENNReal.toReal_ofReal (by positivity)]

theorem volumeConicCapPos {v0 v1 : V3} {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (hd1 : d < 1)
    (hne : v0 ≠ v1) : 0 < volume.real (ccvConicCap v0 v1 r d) := by
  rw [(volumeConicCap v0 v1 r d hd).2, ite_eq_right_iff.2 fun h => False.elim (by
    rcases h with h | h | h <;> [exact hne h.symm; linarith; linarith])]
  positivity

/-! ## Conic-Cap Wedges (`VOLUME_CONIC_CAP_WEDGE_WEAK`) -/

private def ccvWedgeProj (r a θ : ℝ) (u : ℂ) : Set (ℝ × ℂ) :=
  ccvCapProj r a ∩ {p | 0 < ang (u⁻¹ * p.2) ∧ ang (u⁻¹ * p.2) < θ}

private lemma ccv_capWedgeProj_meas (r a θ : ℝ) (u : ℂ) :
    MeasurableSet (ccvWedgeProj r a θ u) :=
  (ccv_capProj_meas r a).inter
    ((measurableSet_lt measurable_const (measurable_ang.comp (measurable_const.mul measurable_snd))).inter
     (measurableSet_lt (measurable_ang.comp (measurable_const.mul measurable_snd)) measurable_const))

private lemma ccv_mem_capWedgeProj_iff {w w1 w2 : V3} (e1 e2 e3 : V3)
    (he : Orthonormal3 e1 e2 e3) {b : ℝ} (hb : 0 < b) (hax : (w : V3) = b • e3)
    (hw : w ≠ 0) (h1 : ¬ Collinear3 0 w w1) (r a : ℝ) (hr : 0 ≤ r) (x : V3) :
    x ∈ ccvConicCap 0 w r a ∩ Kepler.Geom.wedge 0 w w1 w2 ↔
      (x ⬝ᵥ e3, zOf e1 e2 x) ∈ ccvWedgeProj r a (azim 0 w w1 w2) (zOf e1 e2 w1) := by
  have he31 : ‖(e3 : V3)‖ = 1 := by
    have h := norm_sq_eq_dot (x := e3); rw [he.2.2.1] at h; nlinarith [norm_nonneg e3]
  have haxD : w = dist w 0 • e3 := by
    rw [dist_zero_right, hax, norm_smul, Real.norm_eq_abs, abs_of_pos hb, he31, mul_one]
  have hax2 : (w - 0 : V3) = dist w 0 • e3 := by rwa [sub_zero]
  rw [Set.mem_inter_iff, ccv_mem_capProj_iff e1 e2 e3 he hb hax r a hr x, ccv_wedge_simple,
    ccvWedgeProj, Set.mem_inter_iff]
  refine and_congr_right fun _ => ?_
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨ha1, ha2⟩ => ?_, fun ⟨ha1, ha2⟩ => ?_⟩
  · have hxnc : ¬ Collinear3 0 w x := fun hc => by
      rw [ccv_azim_eq_zero_of_collinearY 0 w w1 x hc] at ha1; linarith
    rw [azim_eq_ang_of_frame e1 e2 e3 he haxD hw h1 hxnc] at ha1 ha2
    exact ⟨ha1, ha2⟩
  · have hxnc : ¬ Collinear3 0 w x := fun hc => by
      have hz0 : zOf e1 e2 x = 0 := by_contra fun hne =>
        ((zOf_ne_zero_iff he hax2 hw x).1 (by rwa [sub_zero])) hc
      simp [hz0, ang, angArg] at ha1
    rwa [azim_eq_ang_of_frame e1 e2 e3 he haxD hw h1 hxnc]

private lemma ccv_volume_sliceWedgeMin (r a t θ : ℝ) {u : ℂ} (hu : u ≠ 0)
    (ha : 0 < a) (ha1 : a < 1) (hθ0 : 0 ≤ θ) (hθ2π : θ < 2 * Real.pi) (ht : 0 < t) :
    volume (Prod.mk t ⁻¹' ccvWedgeProj r a θ u)
      = ENNReal.ofReal (min (r ^ 2 - t ^ 2) ((1 - a ^ 2) / a ^ 2 * t ^ 2) * θ / 2) := by
  set X := r ^ 2 - t ^ 2
  set Y := (1 - a ^ 2) / a ^ 2 * t ^ 2
  have hY0 : 0 ≤ Y := mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (sq_nonneg t)
  have hpre : Prod.mk t ⁻¹' ccvWedgeProj r a θ u =
      {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} := by
    ext ζ
    simp only [Set.mem_preimage, ccvWedgeProj, ccvCapProj, Set.mem_inter_iff, Set.mem_ofPred_eq,
      ccv_cone_sq_lt_iff ha ht (sq_nonneg ‖ζ‖)]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨by linarith, h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨⟨by linarith, h2⟩, h3, h4⟩⟩
  rw [hpre]
  rcases lt_or_ge X 0 with hXneg | hX0
  · have he : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ζ h => by linarith [sq_nonneg ‖ζ‖, h.1]
    rw [he, measure_empty, eq_comm, ENNReal.ofReal_eq_zero]
    have hmin : min X Y ≤ 0 := (min_le_left X Y).trans hXneg.le
    nlinarith
  rcases le_or_gt Y X with hYX | hXY
  · have hset : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} =
        {ζ : ℂ | ‖ζ‖ < Real.sqrt Y ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} := by
      ext ζ; simp only [Set.mem_ofPred_eq, ← sq_lt_sq₀ (norm_nonneg ζ) (Real.sqrt_nonneg Y),
        Real.sq_sqrt hY0]
      exact ⟨fun ⟨_, h2, h3, h4⟩ => ⟨h2, h3, h4⟩, fun ⟨h2, h3, h4⟩ => ⟨h2.le.trans hYX, h2, h3, h4⟩⟩
    rw [hset, volume_sector_rot hu (Real.sqrt_nonneg Y) hθ0 hθ2π, Real.sq_sqrt hY0, min_eq_right hYX]
  · have hset : {ζ : ℂ | ‖ζ‖ ^ 2 ≤ X ∧ ‖ζ‖ ^ 2 < Y ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} =
        {ζ : ℂ | ‖ζ‖ ≤ Real.sqrt X ∧ 0 < ang (u⁻¹ * ζ) ∧ ang (u⁻¹ * ζ) < θ} := by
      ext ζ; simp only [Set.mem_ofPred_eq, ← sq_le_sq₀ (norm_nonneg ζ) (Real.sqrt_nonneg X),
        Real.sq_sqrt hX0]
      exact ⟨fun ⟨h1, _, h3, h4⟩ => ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ => ⟨h1, h1.trans_lt hXY, h3, h4⟩⟩
    rw [hset, ccv_volume_sectorClosed hu _ θ (Real.sqrt_nonneg X) hθ0 hθ2π, Real.sq_sqrt hX0,
      min_eq_left hXY.le]

private lemma ccv_volume_conicCapWedge_zero {w w1 w2 : V3} (r a : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hr : 0 < r) (h1 : ¬ Collinear3 0 w w1) :
    volume (ccvConicCap 0 w r a ∩ Kepler.Geom.wedge 0 w w1 w2)
      = ENNReal.ofReal (azim 0 w w1 w2 * ((1 - a) * r ^ 3) / 3) := by
  have hw : w ≠ 0 := by rintro rfl; exact h1 (collinear3_of_eq rfl)
  obtain ⟨e1, e2, e3, he, halign⟩ := exists_on3_eq_smul w hw
  have hax : w = dist w 0 • e3 := by rwa [dist_zero_right]
  have hbw : 0 < dist w 0 := by rw [dist_zero_right]; exact norm_pos_iff.2 hw
  have hw1u : zOf e1 e2 w1 ≠ 0 := by
    have hax2 : (w - 0 : V3) = dist w 0 • e3 := by rwa [sub_zero]
    simpa using (zOf_ne_zero_iff he hax2 hw w1).2 h1
  set θ := azim 0 w w1 w2
  have hθ0 : 0 ≤ θ := azim_nonneg 0 w w1 w2
  have hθ2π : θ < 2 * Real.pi := azim_lt_two_pi 0 w w1 w2
  have hpre : ccvConicCap 0 w r a ∩ Kepler.Geom.wedge 0 w w1 w2 =
      (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) ⁻¹' ccvWedgeProj r a θ (zOf e1 e2 w1) :=
    Set.ext (ccv_mem_capWedgeProj_iff e1 e2 e3 he hbw hax hw h1 r a hr.le)
  rw [hpre, (measurePreserving_proj e1 e2 e3 he).measure_preimage
      (ccv_capWedgeProj_meas r a θ _).nullMeasurableSet,
    Measure.prod_apply (ccv_capWedgeProj_meas r a θ _)]
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' ccvWedgeProj r a θ (zOf e1 e2 w1)) =
      if 0 < t then ENNReal.ofReal ((θ / 2) * min (r ^ 2 - t ^ 2) ((1 - a ^ 2) / a ^ 2 * t ^ 2))
      else 0 := fun t => by
    by_cases ht : 0 < t
    · rw [ite_eq_left_iff.2 fun h => absurd ht h,
        ccv_volume_sliceWedgeMin r a t θ hw1u ha ha1 hθ0 hθ2π ht]
      congr 1; ring
    · rw [ite_eq_right_iff.2 fun h => absurd h ht,
        show Prod.mk t ⁻¹' ccvWedgeProj r a θ (zOf e1 e2 w1) = ∅ from
          Set.eq_empty_of_forall_notMem fun ζ h => by
            linarith [mul_nonneg ha.le (Real.sqrt_nonneg (t ^ 2 + ‖ζ‖ ^ 2)), h.1.2],
        measure_empty]
  simp_rw [hslice]
  rw [ccv_lintegral_core r a (θ / 2) hr ha ha1 (by positivity)]
  congr 1; ring

private lemma ccv_measSet_wedge (v0 v1 w1 w2 : V3) :
    MeasurableSet (Kepler.Geom.wedge v0 v1 w1 w2) := by
  have hempty : ∀ hc : Collinear3 v0 v1 w1, Kepler.Geom.wedge v0 v1 w1 w2 = ∅ := fun hc =>
    Set.eq_empty_of_forall_notMem fun y ⟨_, ha1, _⟩ => by
      have : azim v0 v1 w1 y = 0 := ite_eq_left_iff.2 fun h => absurd (Or.inl hc) h
      linarith
  by_cases hv : v1 = v0
  · subst hv; rw [hempty (collinear3_of_eq rfl)]; exact MeasurableSet.empty
  by_cases hc1 : Collinear3 v0 v1 w1
  · rw [hempty hc1]; exact MeasurableSet.empty
  obtain ⟨e1, e2, e3, he, halign⟩ := exists_on3_eq_smul (v1 - v0) (sub_ne_zero.2 hv)
  have hax : (v1 - v0 : V3) = dist (v1 - v0) 0 • e3 := by rwa [dist_zero_right]
  have hax2 : (v1 - v0 : V3) = dist v1 v0 • e3 := by rwa [dist_eq_norm]
  have hset : Kepler.Geom.wedge v0 v1 w1 w2 =
      (fun y : V3 => zOf e1 e2 (y - v0)) ⁻¹'
        {ζ : ℂ | ζ ≠ 0 ∧ 0 < ang ((zOf e1 e2 (w1 - v0))⁻¹ * ζ) ∧
          ang ((zOf e1 e2 (w1 - v0))⁻¹ * ζ) < azim v0 v1 w1 w2} := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Kepler.Geom.wedge]
    refine ⟨fun ⟨hnc, ha1, ha2⟩ => ?_, fun ⟨hne0, ha1, ha2⟩ => ?_⟩
    · have hf := azim_eq_ang_of_frame e1 e2 e3 he hax (sub_ne_zero.2 hv)
        (ccv_collinear3_zero_sub.not.1 hc1) (ccv_collinear3_zero_sub.not.1 hnc)
      rw [ccv_azim_sub_self v0 v1 w1 y, hf] at ha1 ha2
      exact ⟨(zOf_ne_zero_iff he hax2 hv y).2 hnc, ha1, ha2⟩
    · have hnc := (zOf_ne_zero_iff he hax2 hv y).1 hne0
      have hf := azim_eq_ang_of_frame e1 e2 e3 he hax (sub_ne_zero.2 hv)
        (ccv_collinear3_zero_sub.not.1 hc1) (ccv_collinear3_zero_sub.not.1 hnc)
      rw [← hf, ← ccv_azim_sub_self v0 v1 w1 y] at ha1 ha2
      exact ⟨hnc, ha1, ha2⟩
  rw [hset]
  have hcont : Continuous fun y : V3 => zOf e1 e2 (y - v0) := by unfold zOf; fun_prop
  have hm : Measurable fun ζ : ℂ => ang ((zOf e1 e2 (w1 - v0))⁻¹ * ζ) :=
    measurable_ang.comp (measurable_const.mul measurable_id)
  exact hcont.measurable ((measurableSet_singleton 0).compl.inter
    ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)))

theorem measurableConicCapWedge (v0 v1 w1 w2 : V3) (r a : ℝ) :
    MeasurableSet (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2) :=
  (measurableConicCap v0 v1 r a).inter (ccv_measSet_wedge v0 v1 w1 w2)

theorem volumeConicCapWedgeFormula (v0 v1 w1 w2 : V3) (r a : ℝ) (ha : 0 < a)
    (h1 : ¬ Collinear3 v0 v1 w1) (h2 : ¬ Collinear3 v0 v1 w2) :
    Bornology.IsBounded (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2) ∧
      MeasurableSet (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2) ∧
      volume.real (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2) =
        if 1 ≤ a ∨ r < 0 then 0
        else azim v0 v1 w1 w2 / 3 * (1 - a) * r ^ 3 := by
  have _ := h2
  refine ⟨(boundedConicCap v0 v1 r a).subset Set.inter_subset_left,
    measurableConicCapWedge v0 v1 w1 w2 r a, ?_⟩
  rcases eq_or_ne v1 v0 with rfl | hne
  · exact absurd (collinear3_of_eq rfl) h1
  by_cases hage : 1 ≤ a
  · simp [ccv_conicCap_empty_of_ge v0 v1 r a hage, hage, Measure.real_def]
  by_cases hrneg : r < 0
  · simp [ccv_conicCap_rle0 r a hrneg.le, hrneg, Measure.real_def]
  have ha1 : a < 1 := lt_of_not_ge hage
  have hr0 : 0 ≤ r := not_lt.1 hrneg
  rw [ite_eq_right_iff.2 fun h => False.elim (by rcases h with h | h <;> [exact hage h; exact hrneg h])]
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp [ccv_conicCap_rle0 0 a le_rfl, Measure.real_def]
  · have hkey : volume.real (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2) =
        volume.real (ccvConicCap 0 (v1 - v0) r a ∩
          Kepler.Geom.wedge 0 (v1 - v0) (w1 - v0) (w2 - v0)) := by
      rw [ccv_conicCap_add_left, ccv_wedge_sub_self,
        ← Set.image_inter (fun _ _ => add_left_cancel), volume_real_add_left]
    rw [hkey, Measure.real_def,
      ccv_volume_conicCapWedge_zero r a ha ha1 hrpos (ccv_collinear3_zero_sub.not.1 h1),
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (azim_nonneg ..) (by positivity)) (by norm_num)),
      ← ccv_azim_sub_self]
    ring

theorem volumeConicCapWedge (v0 v1 w1 w2 : V3) (r a : ℝ) (ha : 0 < a)
    (h1 : ¬ Collinear3 v0 v1 w1) (h2 : ¬ Collinear3 v0 v1 w2) :
    volume.real (ccvConicCap v0 v1 r a ∩ Kepler.Geom.wedge v0 v1 w1 w2)
      = volume.real (ccvConicCap v0 v1 r a) * azim v0 v1 w1 w2 / (2 * Real.pi) := by
  rw [(volumeConicCapWedgeFormula v0 v1 w1 w2 r a ha h1 h2).2.2, (volumeConicCap v0 v1 r a ha).2]
  by_cases hc : 1 ≤ a ∨ r < 0
  · rw [ite_eq_left_iff.2 fun h => absurd hc h,
      ite_eq_left_iff.2 fun h => absurd (Or.inr hc) h]; ring
  · have hvne : ¬ (v1 = v0 ∨ 1 ≤ a ∨ r < 0) := by
      rintro (rfl | h)
      · exact h1 (collinear3_of_eq rfl)
      · exact hc h
    rw [ite_eq_right_iff.2 fun h => absurd h hc, ite_eq_right_iff.2 fun h => absurd h hvne,
      eq_div_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    ring

/-! ## `AZIM_EQ_0_PI_IMP_COPLANAR` -/

private lemma ccv_coplanar_comb {a b c y : V3} {s : Set V3} (hs : s ⊆ {a, b, c, y})
    {u v : ℝ} (hy : y - a = u • (b - a) + v • (c - a)) : Coplanar s := by
  refine ⟨a, b, c, fun p hp => ?_⟩
  have haS : a ∈ affineSpan ℝ ({a, b, c} : Set V3) := mem_affineSpan ℝ (by simp)
  have hbS : b ∈ affineSpan ℝ ({a, b, c} : Set V3) := mem_affineSpan ℝ (by simp)
  have hcS : c ∈ affineSpan ℝ ({a, b, c} : Set V3) := mem_affineSpan ℝ (by simp)
  rcases hs hp with rfl | rfl | rfl | hp'
  · exact haS
  · exact hbS
  · exact hcS
  · have hdir : u • (b - a) + v • (c - a) ∈ (affineSpan ℝ ({a, b, c} : Set V3)).direction :=
      Submodule.add_mem _
        (Submodule.smul_mem _ u (AffineSubspace.vsub_mem_direction hbS haS))
        (Submodule.smul_mem _ v (AffineSubspace.vsub_mem_direction hcS haS))
    have hval : p = (u • (b - a) + v • (c - a)) +ᵥ a := by rw [hp', vadd_eq_add, ← hy]; abel
    rw [hval]; exact AffineSubspace.vadd_mem_of_mem_direction hdir haS

theorem AZIM_EQ_0_PI_IMP_COPLANAR (v0 v1 w1 w2 : V3)
    (h : azim v0 v1 w1 w2 = 0 ∨ azim v0 v1 w1 w2 = Real.pi) :
    Coplanar ({v0, v1, w1, w2} : Set V3) := by
  rcases eq_or_ne v0 v1 with rfl | hv01
  · exact ⟨v0, w1, w2, fun p hp => by
      rcases hp with rfl | rfl | rfl | rfl <;> exact mem_affineSpan ℝ (by simp)⟩
  have hv10 : v1 ≠ v0 := hv01.symm
  by_cases hc1 : Collinear3 v0 v1 w1
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul hv10).1 hc1
    exact ccv_coplanar_comb (a := v0) (b := v1) (c := w2) (y := w1)
      (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
      (u := c) (v := 0) (by simp [hc])
  by_cases hc2 : Collinear3 v0 v1 w2
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul hv10).1 hc2
    exact ccv_coplanar_comb (a := v0) (b := v1) (c := w1) (y := w2) le_rfl
      (u := c) (v := 0) (by simp [hc])
  rcases h with h0 | hpi
  · obtain ⟨c, -, t, hdec⟩ := (affGt_pair_iff hv01 (fun he => hc1 (collinear3_pair_left he))
      (fun he => hc1 (collinear3_pair_right he))).1 ((azim_eq_zero_iff_alt hc1 hc2).1 h0)
    exact ccv_coplanar_comb (a := v0) (b := w1) (c := v1) (y := w2)
      (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto) hdec
  · obtain ⟨e1, e2, e3, he, halign⟩ := exists_on3_eq_smul (v1 - v0) (sub_ne_zero.2 hv10)
    have hax : (v1 - v0 : V3) = dist v1 v0 • e3 := by rwa [dist_eq_norm]
    obtain ⟨ψ, r1, r2, hr1, -, hz1, hz2⟩ := azim_frame_spec hc1 hc2 he hax hv10
    rw [hpi] at hz2
    have href1 := rep_of_zOf he hax hv10 w1 ψ r1 hz1
    have href2 := rep_of_zOf he hax hv10 w2 (ψ + Real.pi) r2 hz2
    set t1 := ((w1 - v0) ⬝ᵥ e3) / dist v1 v0
    set t2 := ((w2 - v0) ⬝ᵥ e3) / dist v1 v0
    have hr10 : r1 ≠ 0 := hr1.ne'
    have hA2 : (r2 * Real.cos (ψ + Real.pi)) • e1 + (r2 * Real.sin (ψ + Real.pi)) • e2 =
        (-(r2 / r1)) • ((r1 * Real.cos ψ) • e1 + (r1 * Real.sin ψ) • e2) := by
      rw [Real.cos_add_pi, Real.sin_add_pi, smul_add, smul_smul, smul_smul]
      congr 2 <;> [field_simp; field_simp]
    exact ccv_coplanar_comb (a := v0) (b := w1) (c := v1) (y := w2)
      (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
      (u := -(r2 / r1)) (v := (r2 / r1) * t1 + t2) (by
        have hrc : (r1 * Real.cos ψ) • e1 + (r1 * Real.sin ψ) • e2 = (w1 - v0) - t1 • (v1 - v0) := by
          rw [href1]; abel
        rw [href2, hA2, hrc]; module)

end Kepler.Text
