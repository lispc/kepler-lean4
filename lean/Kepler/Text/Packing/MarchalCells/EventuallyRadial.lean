module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.ClosestPointCapstones
public import Kepler.Text.Packing.MarchalCells.CellClosure

@[expose] public section

/-!
# Marchal Cells: Eventually Radial Property `URRPHBZ2` (`URRPHBZ2.hl`)

Port of Flyspeck `packing/URRPHBZ2.hl`:
* Radial-cone and affine-wedge eventually-radial lemmas (`EVENTUALLY_RADIAL_RCONE_GE_ABC_A`,
  `OPEN_RCONE_GT`, `EVENTUALLY_RADIAL_RCONE_GE_ABC_B`, `EVENTUALLY_RADIAL_AFF_GE`,
  `FUN_AFFINE_KLEMMA`).
* `URRPHBZ2`: every Marchal cell `mcell k V ul` is `EventuallyRadial` at every
  packing point `v ∈ V`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

/-! ## URRPHBZ2.hl: the eventually-radial kit -/

/-- HOL `EVENTUALLY_RADIAL_RCONE_GE_ABC_A` (URRPHBZ2.hl:30). -/
theorem EVENTUALLY_RADIAL_RCONE_GE_ABC_A (a : ℝ) (u0 u1 : V3) :
    EventuallyRadial u0 (rconeGe u0 u1 a) := by
  refine ⟨1, one_pos, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
  have hd : ‖u‖ * dist u1 u0 * a ≤ u ⬝ᵥ (u1 - u0) := by
    simpa only [rconeGe, Set.mem_ofPred_eq, add_sub_cancel_left, dist_eq_norm] using hu.1
  refine ⟨?_, by simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn⟩
  change dist (u0 + t • u) u0 * dist u1 u0 * a ≤ (u0 + t • u - u0) ⬝ᵥ (u1 - u0)
  rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht, ← inner_eq_dot, real_inner_smul_left, inner_eq_dot]
  calc t * ‖u‖ * dist u1 u0 * a = t * (‖u‖ * dist u1 u0 * a) := by ring
    _ ≤ t * (u ⬝ᵥ (u1 - u0)) := mul_le_mul_of_nonneg_left hd ht.le

/-- HOL `OPEN_RCONE_GT` (URRPHBZ2.hl:54). -/
theorem OPEN_RCONE_GT (v0 v1 : V3) (a : ℝ) : IsOpen (rconeGt v0 v1 a) := by
  have hcont : Continuous fun x : V3 =>
      inner ℝ (x - v0) (v1 - v0) - dist x v0 * dist v1 v0 * a :=
    ((continuous_id.sub continuous_const).inner continuous_const).sub (by fun_prop)
  have hset : rconeGt v0 v1 a =
      (fun x : V3 => inner ℝ (x - v0) (v1 - v0) - dist x v0 * dist v1 v0 * a) ⁻¹' Set.Ioi 0 := by
    ext x; simp [rconeGt, inner_eq_dot, sub_pos]
  rw [hset]
  exact isOpen_Ioi.preimage hcont

/-- HOL `EVENTUALLY_RADIAL_RCONE_GE_ABC_B` (URRPHBZ2.hl:71). -/
theorem EVENTUALLY_RADIAL_RCONE_GE_ABC_B (a : ℝ) (u0 u1 : V3) (hu01 : u0 ≠ u1)
    (_ha1 : 0 < a) (ha2 : a < 1) : EventuallyRadial u1 (rconeGe u0 u1 a) := by
  have hmem : u1 ∈ rconeGt u0 u1 a := by
    simp only [rconeGt, Set.mem_ofPred_eq, dist_eq_norm]
    have h1 : (u1 - u0).ofLp ⬝ᵥ (u1.ofLp - u0.ofLp) = ‖u1 - u0‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (u1 - u0), inner_eq_dot]; rfl
    rw [h1]
    nlinarith [sq_pos_of_pos (norm_sub_pos_iff.mpr hu01.symm)]
  obtain ⟨e, he0, hball⟩ := Metric.isOpen_iff.mp (OPEN_RCONE_GT u0 u1 a) u1 hmem
  refine ⟨e, he0, Set.inter_subset_right, fun u _ t ht htn => ?_⟩
  have hin : u1 + t • u ∈ Metric.ball u1 e := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn
  exact ⟨RCONE_GT_SUBSET_RCONE_GE u0 u1 a (hball hin), hin⟩

/-- HOL `EVENTUALLY_RADIAL_AFF_GE` (URRPHBZ2.hl:114). -/
theorem EVENTUALLY_RADIAL_AFF_GE (a b c d : V3)
    (hdis : Disjoint ({a, b} : Set V3) ({c, d} : Set V3)) :
    EventuallyRadial a (affGe {a, b} {c, d}) := by
  refine ⟨1, one_pos, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
  obtain ⟨f, hfin, hsum, hge, hone⟩ := hu.1
  have hSa : a ∈ hfin.toFinset := by simp
  have hne : ∀ w ∈ ({c, d} : Set V3), w ≠ a := fun w hw h =>
    Set.disjoint_left.mp hdis (by simp) (h ▸ hw)
  refine ⟨⟨fun w => (if w = a then 1 - t else 0) + t * f w, hfin, ?_, ?_, ?_⟩,
    by simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn⟩
  · have h1 : (∑ w ∈ hfin.toFinset, ((if w = a then 1 - t else 0) + t * f w) • w : V3) =
        (1 - t) • a + t • (a + u) := by
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', hSa,
        ↓reduceIte, ← smul_smul, ← Finset.smul_sum, hsum]
    rw [h1]; module
  · intro w hw
    simp only [hne w hw, ↓reduceIte, zero_add]
    exact mul_nonneg ht.le (hge w hw)
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hSa, ← Finset.mul_sum, hone]
    ring

/-! ## `affDim` bound & `FUN_AFFINE_KLEMMA` -/

private theorem p13u_affDimTripleLe (a b c : V3) : affDim {a, b, c} ≤ 2 := by
  have hgen : vectorSpan ℝ ({a, b, c} : Set V3) ≤ Submodule.span ℝ ({b - a, c - a} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : a ∈ ({a, b, c} : Set V3))]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have h1 := finrank_span_finset_le_card (R := ℝ) ({b - a, c - a} : Finset V3)
  unfold Set.finrank at h1
  rw [show (({b - a, c - a} : Finset V3) : Set V3) = {b - a, c - a} by simp] at h1
  have h2 : Module.finrank ℝ (vectorSpan ℝ ({a, b, c} : Set V3)) ≤ 2 :=
    (Submodule.finrank_mono hgen).trans (h1.trans ((Finset.card_insert_le _ _).trans (by simp)))
  rw [affDim, ite_eq_right (Set.Nonempty.ne_empty ⟨a, by simp⟩)]
  omega

/-- HOL `FUN_AFFINE_KLEMMA` (URRPHBZ2.hl:146-206). -/
theorem FUN_AFFINE_KLEMMA (a b c d : V3) (h1 : affDim {a, b, c} = 2)
    (h2 : d ∉ (affineSpan ℝ {a, b, c} : Set V3)) :
    a ∉ convexHull ℝ {b, c, d} := by
  intro ha
  have hle : affineSpan ℝ {a, b, c} ≤ affineSpan ℝ {b, c, d} := affineSpan_le.mpr <| by
    rintro x (rfl | rfl | rfl)
    · exact convexHull_subset_affineSpan _ ha
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
  have hdirle : vectorSpan ℝ {a, b, c} ≤ vectorSpan ℝ {b, c, d} := by
    simpa only [direction_affineSpan] using AffineSubspace.direction_le hle
  have hrk1 : Module.finrank ℝ (vectorSpan ℝ {a, b, c}) = 2 := by
    rw [affDim, ite_eq_right (Set.Nonempty.ne_empty ⟨a, by simp⟩)] at h1; omega
  have hrk2 : Module.finrank ℝ (vectorSpan ℝ {b, c, d}) ≤ 2 := by
    have h := p13u_affDimTripleLe b c d
    rw [affDim, ite_eq_right (Set.Nonempty.ne_empty ⟨b, by simp⟩)] at h; omega
  have hdir : (affineSpan ℝ {a, b, c}).direction = (affineSpan ℝ {b, c, d}).direction := by
    simp only [direction_affineSpan]
    exact Submodule.eq_of_le_of_finrank_le hdirle (by omega)
  have heq := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨b, subset_affineSpan ℝ _ (by simp)⟩ hle
  exact h2 (heq ▸ subset_affineSpan ℝ _ (by simp))

/-! ## URRPHBZ2 support kit -/

private theorem p13u_erNotInClosed (v : V3) {S : Set V3} (hS : v ∉ S)
    (hc : IsClosed S) : EventuallyRadial v S := by
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hc.isOpen_compl v hS
  exact ⟨e, he, Set.inter_subset_right, fun _ hu => absurd hu.1 (hsub hu.2)⟩

private theorem p13u_erInter (x : V3) {C C' : Set V3}
    (h : EventuallyRadial x C) (h' : EventuallyRadial x C') :
    EventuallyRadial x (C ∩ C') := by
  obtain ⟨r, hr, -, hrad⟩ := h
  obtain ⟨r', hr', -, hrad'⟩ := h'
  refine ⟨min r r', lt_min hr hr', Set.inter_subset_right, fun u hu t ht htn => ?_⟩
  have hub : ‖u‖ < min r r' := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hu.2
  have h1 := hrad u ⟨hu.1.1, by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hub (min_le_left ..)⟩
    t ht (lt_of_lt_of_le htn (min_le_left ..))
  have h2 := hrad' u ⟨hu.1.2, by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hub (min_le_right ..)⟩
    t ht (lt_of_lt_of_le htn (min_le_right ..))
  exact ⟨⟨h1.1, h2.1⟩, by simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn⟩

private theorem p13u_erHull4 (a b c d : V3)
    (ha : a ∉ convexHull ℝ ({b, c, d} : Set V3)) :
    EventuallyRadial a (convexHull ℝ ({a, b, c, d} : Set V3)) := by
  have hfin : ({b, c, d} : Set V3).Finite := by simp
  obtain ⟨x, hxs, hxmin⟩ := (hfin.isCompact_convexHull ℝ).exists_isMinOn
    ⟨b, subset_convexHull ℝ _ (by simp)⟩ (continuous_const.dist continuous_id).continuousOn
  have hxpos : 0 < dist a x := dist_pos.mpr fun h => ha (h ▸ hxs)
  refine ⟨dist a x, hxpos, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · exact ⟨by simpa using subset_convexHull ℝ _ (by simp), by simpa [Metric.mem_ball] using hxpos⟩
  · have hmem := hu.1
    rw [CONVEX_HULL_4] at hmem
    obtain ⟨u', v, w, z, -, hwp, hzp, hzq, hsum, hdeq⟩ := hmem
    have h1mp : 0 < 1 - u' := by
      by_contra hle
      have hv0 : v = 0 := by linarith
      have hw0 : w = 0 := by linarith
      have hz0 : z = 0 := by linarith
      have hu1 : u' = 1 := by linarith
      rw [hv0, hw0, hz0, hu1] at hdeq
      exact hu0 (by simpa using hdeq)
    set y := (1 - u')⁻¹ • (v • b + w • c + z • d)
    have hy : y ∈ convexHull ℝ ({b, c, d} : Set V3) := by
      have hset4 : ({b, c, d} : Set V3) = {b, c, d, d} := by ext q; simp
      rw [hset4, CONVEX_HULL_4]
      refine ⟨(1 - u')⁻¹ * v, (1 - u')⁻¹ * w, (1 - u')⁻¹ * z, 0,
        mul_nonneg (inv_nonneg.2 h1mp.le) hwp, mul_nonneg (inv_nonneg.2 h1mp.le) hzp,
        mul_nonneg (inv_nonneg.2 h1mp.le) hzq, le_rfl, ?_, ?_⟩
      · have : (1 - u')⁻¹ * (v + w + z) = 1 := by rw [show v + w + z = 1 - u' by linarith, inv_mul_cancel₀ h1mp.ne']
        linarith
      · simp only [y, smul_add, smul_smul, zero_smul, add_zero]
    have hrel : a + u = u' • a + (1 - u') • y := by
      rw [smul_smul, mul_inv_cancel₀ h1mp.ne', one_smul]
      simpa only [add_assoc] using hdeq
    have hu_y : u = (1 - u') • (y - a) := by
      have : u = (a + u) - a := by abel
      rw [this, hrel]; module
    have hunorm : ‖u‖ = (1 - u') * dist a y := by
      rw [hu_y, norm_smul, Real.norm_eq_abs, abs_of_pos h1mp, dist_eq_norm, norm_sub_rev]
    have hdist_y : dist a x ≤ dist a y := hxmin hy
    have hdpos : 0 < dist a y := lt_of_lt_of_le hxpos hdist_y
    have husk : t * (1 - u') < 1 := by
      have : t * (1 - u') * dist a y < 1 * dist a y := by
        rw [one_mul, show t * (1 - u') * dist a y = t * ‖u‖ by rw [hunorm]; ring]
        exact lt_of_lt_of_le htn hdist_y
      exact lt_of_mul_lt_mul_right this hdpos.le
    refine ⟨?_, by simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn⟩
    have hseg : a + t • u ∈ segment ℝ a y := by
      rw [segment_eq_image_lineMap]
      refine ⟨t * (1 - u'), ⟨(mul_pos ht h1mp).le, husk.le⟩, ?_⟩
      show (t * (1 - u')) • (y - a) + a = a + t • u
      rw [← smul_smul, ← hu_y, add_comm]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (convexHull_mono (by intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto) hy) hseg

private theorem p13u_voronoiList_mem_closed {V : Set V3} {ul : List V3} {x y : V3}
    (hx : x ∈ voronoiList V ul) (hy : y ∈ setOfList ul) :
    x ∈ voronoiClosed V y :=
  Set.mem_sInter.mp hx (voronoiClosed V y) ⟨y, hy, rfl⟩

private theorem p13u_erHull4_vertex (a b c d : V3)
    (h3 : affDim {a, b, c, d} = 3) :
    EventuallyRadial a (convexHull ℝ {a, b, c, d}) := by
  refine p13u_erHull4 a b c d fun hmem => ?_
  have hle : affineSpan ℝ {a, b, c, d} ≤ affineSpan ℝ {b, c, d} := affineSpan_le.mpr <| by
    rintro x (rfl | rfl | rfl | rfl)
    · exact convexHull_subset_affineSpan _ hmem
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
  have hdirle : vectorSpan ℝ {a, b, c, d} ≤ vectorSpan ℝ {b, c, d} := by
    simpa only [direction_affineSpan] using AffineSubspace.direction_le hle
  have h2 := p13u_affDimTripleLe b c d
  rw [affDim, ite_eq_right (Set.Nonempty.ne_empty ⟨b, by simp⟩)] at h2
  rw [affDim, ite_eq_right (Set.Nonempty.ne_empty ⟨a, by simp⟩)] at h3
  have := Submodule.finrank_mono hdirle
  omega

private theorem p13u_k1Case (V : Set V3) (u0 u1 u2 u3 v : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hv : v ∈ V) (hvin : v ∈ mcell 1 V [u0, u1, u2, u3]) :
    EventuallyRadial v (mcell 1 V [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  have hme := (MCELL_EXPLICIT 1 V L).2.1
  rw [hme, mcell1] at hvin ⊢
  split at hvin
  · rename_i h1
    rw [ite_eq_left h1]
    have hveq : v = u0 := ROGERS_INTER_V_LEMMA V L v hs hp hb hv hvin.1.1
    rw [hveq]
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
    have hset : (rogers V L ∩ Metric.closedBall (hdV L) (Real.sqrt 2)) \
          rconeGt (hdV L) (hdV L.tail) (hl [u0, u1] / Real.sqrt 2) =
        rogers V L ∩ (Metric.closedBall u0 (Real.sqrt 2) ∩
          {x : V3 | (x - u0) ⬝ᵥ (u1 - u0) ≤ dist x u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2)}) := by
      ext x; simp [L, hdV, rconeGt, and_assoc]
    rw [hset, ROGERS_EXPLICIT V L hs hp hb]
    have hcball : EventuallyRadial u0 (Metric.closedBall u0 (Real.sqrt 2)) := by
      have hlt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
      refine ⟨1, one_pos, Set.inter_subset_right, fun u _ t ht htn => ?_⟩
      have hnorm : dist (u0 + t • u) u0 = t * ‖u‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact ⟨by rw [Metric.mem_closedBall, hnorm]; linarith, by rw [Metric.mem_ball, hnorm]; exact htn⟩
    have hle : EventuallyRadial u0
        {z : V3 | (z - u0) ⬝ᵥ (u1 - u0) ≤ dist z u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2)} := by
      refine ⟨1, one_pos, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
      refine ⟨?_, by simpa [Metric.mem_ball, dist_eq_norm, norm_smul, abs_of_pos ht] using htn⟩
      show (u0 + t • u - u0) ⬝ᵥ (u1 - u0) ≤ dist (u0 + t • u) u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2)
      have h1 : (u0 + t • u - u0) ⬝ᵥ (u1 - u0) = t * ((u0 + u - u0) ⬝ᵥ (u1 - u0)) := by
        rw [add_sub_cancel_left, add_sub_cancel_left, ← inner_eq_dot, real_inner_smul_left, inner_eq_dot]
      have h2 : dist (u0 + t • u) u0 = t * dist (u0 + u) u0 := by
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht]
      rw [h1, h2]
      have h4 := mul_le_mul_of_nonneg_left hu.1 ht.le
      linarith
    exact p13u_erInter u0
      (p13u_erHull4 u0 _ _ _ (U0_NOT_IN_CONVEX_HULL_FROM_ROGERS V L hs hp hb))
      (p13u_erInter u0 hcball hle)
  · exact absurd hvin (Set.notMem_empty v)

private theorem p13u_k4Case (V : Set V3) (u0 u1 u2 u3 v : V3) (k : ℕ)
    (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hv : v ∈ V) (hk : 4 ≤ k) (hvin : v ∈ mcell k V [u0, u1, u2, u3]) :
    EventuallyRadial v (mcell k V [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  rw [(MCELL_EXPLICIT k V L).2.2.2.2 hk, mcell4] at hvin ⊢
  split at hvin
  · rename_i hlt
    rw [ite_eq_left hlt]
    have hS : setOfList L = ({u0, u1, u2, u3} : Set V3) := by ext x; simp [L, setOfList]
    rw [hS] at hvin ⊢
    have h3 : affDim ({u0, u1, u2, u3} : Set V3) = 3 := hS ▸ MHFTTZN1 V L 3 hp hb
    have hvS : v ∈ ({u0, u1, u2, u3} : Set V3) := by
      by_contra hvS
      obtain ⟨y, hyS, hylt⟩ := SIMPLEX_FURTHEST_LT_2 (omegaList V L) _ (by simp) hvin hvS
      have hle := p13u_voronoiList_mem_closed (OMEGA_LIST_IN_VORONOI_LIST V L 3 hb)
        (hS ▸ hyS) v hv
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (omegaList V L) y,
        norm_sub_rev (omegaList V L) v] at hle
      exact not_lt_of_ge hle hylt
    rcases hvS with hv0 | hv1 | hv2 | hv3
    · rw [hv0]; exact p13u_erHull4_vertex u0 u1 u2 u3 h3
    · have hs : ({u0, u1, u2, u3} : Set V3) = {u1, u0, u2, u3} := by ext x; simp; tauto
      rw [hv1, hs]; exact p13u_erHull4_vertex u1 u0 u2 u3 (hs ▸ h3)
    · have hs : ({u0, u1, u2, u3} : Set V3) = {u2, u0, u1, u3} := by ext x; simp; tauto
      rw [hv2, hs]; exact p13u_erHull4_vertex u2 u0 u1 u3 (hs ▸ h3)
    · have hs : ({u0, u1, u2, u3} : Set V3) = {u3, u0, u1, u2} := by ext x; simp; tauto
      rw [hv3, hs]; exact p13u_erHull4_vertex u3 u0 u1 u2 (hs ▸ h3)
  · exact absurd hvin (Set.notMem_empty v)

private theorem p13u_mxi_in_voronoi {V : Set V3} {u0 u1 u2 u3 : V3} {k : ℕ}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hk1 : k ≤ 2) (hH : Real.sqrt 2 ≤ hl [u0, u1, u2, u3]) :
    mxi V [u0, u1, u2, u3] ∈ voronoiList V (truncateSimplex k [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  have hs2 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V L 3 k 2 hp hs hb (by omega) (by omega)
  have hs3 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V L 3 k 3 hp hs hb (by omega) (by omega)
  by_cases h2lt : hl (truncateSimplex 2 L) < Real.sqrt 2
  · obtain ⟨s, hseg, -, hmeq⟩ := MXI_EXPLICIT V L u0 u1 u2 u3 hs hp hb rfl h2lt hH
    rw [← hmeq]
    exact (CONVEX_VORONOI_LIST V _).segment_subset hs2 hs3 hseg
  · rw [mxi, ite_eq_left (not_lt.mp h2lt)]; exact hs2

private theorem p13u_k3Case (V : Set V3) (u0 u1 u2 u3 v : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hv : v ∈ V) (hvin : v ∈ mcell 3 V [u0, u1, u2, u3]) :
    EventuallyRadial v (mcell 3 V [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  have ht2 : truncateSimplex 2 L = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hset3 : setOfList [u0, u1, u2] = ({u0, u1, u2} : Set V3) := by ext x; simp [setOfList]
  have hcap3 := LEPJBDJ V L 3 hs hp hb (by omega) (by omega) (Set.ne_empty_iff_nonempty.mpr ⟨v, hvin⟩)
  rw [show (3 : ℕ) - 1 = 2 from rfl, ht2] at hcap3
  have hv3 : v ∈ ({u0, u1, u2} : Set V3) := hset3 ▸ hcap3 ▸ ⟨hv, hvin⟩
  have hbar2 : barV V 2 [u0, u1, u2] := ht2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
  have h2dim : affDim ({u0, u1, u2} : Set V3) = 2 := hset3 ▸ MHFTTZN1 V [u0, u1, u2] 2 hp hbar2
  rw [(MCELL_EXPLICIT 3 V L).2.2.2.1, mcell3] at hvin ⊢
  split at hvin
  · rename_i hcond
    rw [ite_eq_left hcond, ht2]
    have hunion : setOfList [u0, u1, u2] ∪ {mxi V L} = ({u0, u1, u2, mxi V L} : Set V3) := by
      ext x; simp [setOfList]; tauto
    rw [hunion]
    have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := ht2 ▸ hcond.1
    obtain ⟨s, -, hdist, hmeq⟩ := MXI_EXPLICIT V L u0 u1 u2 u3 hs hp hb rfl hcond.1 hcond.2
    have hmV : mxi V L ∈ voronoiList V [u0, u1, u2] :=
      ht2 ▸ p13u_mxi_in_voronoi hs hp hb le_rfl hcond.2
    have hmnot : mxi V L ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
      intro hmem
      have hperp := MHFTTZN4 V [u0, u1, u2] 2 (mxi V L) (mxi V L) hp hbar2
        (subset_affineSpan ℝ _ hmV) (hset3.symm ▸ hmem)
      have hmcc : mxi V L = circumcenter (setOfList [u0, u1, u2]) :=
        sub_eq_zero.mp (inner_self_eq_zero.mp (inner_eq_dot .. ▸ hperp))
      have hd1 : dist u0 (mxi V L) = hl [u0, u1, u2] := by
        rw [hmcc, dist_comm]; exact (HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2).symm
      rw [hmeq] at hdist
      change dist u0 (mxi V L) = Real.sqrt 2 at hdist
      linarith
    rcases hv3 with hv0 | hv1 | hv2
    · rw [hv0]; exact p13u_erHull4 u0 u1 u2 (mxi V L) (FUN_AFFINE_KLEMMA u0 u1 u2 (mxi V L) h2dim hmnot)
    · have hs1 : ({u0, u1, u2, mxi V L} : Set V3) = {u1, u0, u2, mxi V L} := by ext x; simp; tauto
      have e1 : ({u1, u0, u2} : Set V3) = {u0, u1, u2} := by ext x; simp; tauto
      rw [hv1, hs1]; exact p13u_erHull4 u1 u0 u2 (mxi V L) (FUN_AFFINE_KLEMMA u1 u0 u2 _ (e1 ▸ h2dim) (e1 ▸ hmnot))
    · have hs2 : ({u0, u1, u2, mxi V L} : Set V3) = {u2, u0, u1, mxi V L} := by ext x; simp; tauto
      have e2 : ({u2, u0, u1} : Set V3) = {u0, u1, u2} := by ext x; simp; tauto
      rw [hv2, hs2]; exact p13u_erHull4 u2 u0 u1 (mxi V L) (FUN_AFFINE_KLEMMA u2 u0 u1 _ (e2 ▸ h2dim) (e2 ▸ hmnot))
  · exact absurd hvin (Set.notMem_empty v)

private theorem p13u_k2Case (V : Set V3) (u0 u1 u2 u3 v : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hv : v ∈ V) (hvin : v ∈ mcell 2 V [u0, u1, u2, u3]) :
    EventuallyRadial v (mcell 2 V [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  have ht1 : truncateSimplex 1 L = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
  have hset2 : setOfList [u0, u1] = ({u0, u1} : Set V3) := by ext x; simp [setOfList]
  have hcap2 := LEPJBDJ V L 2 hs hp hb (by omega) (by omega) (Set.ne_empty_iff_nonempty.mpr ⟨v, hvin⟩)
  rw [show (2 : ℕ) - 1 = 1 from rfl, ht1] at hcap2
  have hv2 : v ∈ ({u0, u1} : Set V3) := hset2 ▸ hcap2 ▸ ⟨hv, hvin⟩
  rw [(MCELL_EXPLICIT 2 V L).2.2.1, mcell2] at hvin ⊢
  split at hvin
  · rename_i hcond
    have hu01 : u0 ≠ u1 := by
      intro he
      have h3 := MHFTTZN1 V L 3 hp hb
      have heq : setOfList L = ({u0, u2, u3} : Set V3) := by
        ext x; simp [L, setOfList, he]
      rw [heq] at h3
      have := p13u_affDimTripleLe u0 u2 u3
      omega
    have ha0 : 0 < hl [u0, u1] / Real.sqrt 2 :=
      div_pos (ht1 ▸ BARV_IMP_HL_1_POS_LT V L hs hp hb) (Real.sqrt_pos.mpr two_pos)
    have ha1 : hl [u0, u1] / Real.sqrt 2 < 1 :=
      (div_lt_one (Real.sqrt_pos.mpr two_pos)).2 (ht1 ▸ hcond.1)
    have hs3vor1 : omegaListN V L 3 ∈ voronoiList V [u0, u1] :=
      ht1 ▸ OMEGA_LIST_N_IN_VORONOI_LIST_GEN V L 3 1 3 hp hs hb (by omega) (by omega)
    have hmV : mxi V L ∈ voronoiList V [u0, u1] :=
      ht1 ▸ p13u_mxi_in_voronoi hs hp hb (by omega) hcond.2
    have hu0V : u0 ∈ V := BARV_SUBSET V 3 L hb (by simp [L, setOfList])
    have hu1V : u1 ∈ V := BARV_SUBSET V 3 L hb (by simp [L, setOfList])
    have notInPair : ∀ {q : V3}, q ∈ voronoiList V [u0, u1] → q ∉ ({u0, u1} : Set V3) := by
      rintro q hq (hq0 | hq1)
      · have h1 := p13u_voronoiList_mem_closed hq (show u1 ∈ setOfList [u0, u1] by simp [setOfList]) u0 hu0V
        rw [hq0, dist_self] at h1; linarith [dist_pos.mpr hu01]
      · have h1 := p13u_voronoiList_mem_closed hq (show u0 ∈ setOfList [u0, u1] by simp [setOfList]) u1 hu1V
        rw [hq1, dist_self] at h1; linarith [dist_pos.mpr hu01.symm]
    have hdis : Disjoint ({u0, u1} : Set V3) ({mxi V L, omegaListN V L 3} : Set V3) :=
      Set.disjoint_right.mpr <| by
        rintro q (rfl | rfl)
        · exact notInPair hmV
        · exact notInPair hs3vor1
    rw [ite_eq_left hcond, ht1]
    show EventuallyRadial v
      ((rconeGe u0 u1 (hl [u0, u1] / Real.sqrt 2) ∩ rconeGe u1 u0 (hl [u0, u1] / Real.sqrt 2)) ∩
        affGe {u0, u1} {mxi V L, omegaListN V L 3})
    rcases hv2 with hv0 | hv1
    · rw [hv0]
      exact p13u_erInter u0
        (p13u_erInter u0
          (EVENTUALLY_RADIAL_RCONE_GE_ABC_A _ u0 u1)
          (EVENTUALLY_RADIAL_RCONE_GE_ABC_B _ u1 u0 hu01.symm ha0 ha1))
        (EVENTUALLY_RADIAL_AFF_GE u0 u1 _ _ hdis)
    · have h01 : ({u0, u1} : Set V3) = {u1, u0} := Set.pair_comm u0 u1
      rw [hv1, h01]
      exact p13u_erInter u1
        (p13u_erInter u1
          (EVENTUALLY_RADIAL_RCONE_GE_ABC_B _ u0 u1 hu01 ha0 ha1)
          (EVENTUALLY_RADIAL_RCONE_GE_ABC_A _ u1 u0))
        (EVENTUALLY_RADIAL_AFF_GE u1 u0 _ _ (h01 ▸ hdis))
  · exact absurd hvin (Set.notMem_empty v)

/-- HOL `URRPHBZ2` (URRPHBZ2.hl:215–972): every Marchal cell `mcell k V ul` is
eventually radial at every packing point `v ∈ V`. -/
theorem URRPHBZ2 (V : Set V3) (ul : List V3) (k : ℕ) (v : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hv : v ∈ V) :
    EventuallyRadial v (mcell k V ul) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  by_cases hout : v ∈ mcell k V [u0, u1, u2, u3]
  swap
  · exact p13u_erNotInClosed v hout (CLOSED_MCELL V [u0, u1, u2, u3] hs hp hb k)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with
    rfl | rfl | rfl | rfl | hk4
  · rw [(MCELL_EXPLICIT 0 V _).1, mcell0] at hout
    have hveq : v = u0 := ROGERS_INTER_V_LEMMA V [u0, u1, u2, u3] v hs hp hb hv hout.1
    exact absurd (by simp [hveq, Metric.mem_ball, hdV]) hout.2
  · exact p13u_k1Case V u0 u1 u2 u3 v hs hp hb hv hout
  · exact p13u_k2Case V u0 u1 u2 u3 v hs hp hb hv hout
  · exact p13u_k3Case V u0 u1 u2 u3 v hs hp hb hv hout
  · exact p13u_k4Case V u0 u1 u2 u3 v k hp hb hv hk4 hout

end Kepler.Text
