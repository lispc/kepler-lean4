module

public import Kepler.Text.Packing.PackDefs.PolytopeGltvhum
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.ClosestPointCapstones
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Marchal Cells: Rogers Covering `SLTSTLO1` and Null-Boundary Setup (`SLTSTLO.hl`, Part 1)

Port of Flyspeck `packing/SLTSTLO.hl` (Part 1) and `packing/DDZUPHJ.hl` (helper):
* `NULLSET_SPHERE` and `RCONE_GT_EQ_EMPTY_LEMMA`.
* `SLTSTLO1`: every Rogers simplex `rogers V ul` is covered by the five Marchal
  cells `⋃ i ≤ 4, mcell i V ul`.
* Cone boundary null sets (`rconeEq`, `nullset_rcone_eq`), the canonical null set
  `sltZ`, and pairwise disjointness of `mcell 0`, `mcell 1`, and `mcell 2`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

/-! ## SLTSTLO.hl & DDZUPHJ.hl -/

/-- HOL `NULLSET_SPHERE` (SLTSTLO.hl:31-38). -/
theorem NULLSET_SPHERE (P : Set V3)
    (h : ∃ v : V3, ∃ r : ℝ, 0 < r ∧ P = {w : V3 | ‖w - v‖ = r}) :
    nullSet P := by
  obtain ⟨v, r, -, rfl⟩ := h
  simpa [nullSet, Metric.sphere, dist_eq_norm] using
    MeasureTheory.Measure.addHaar_sphere (μ := volume) v r

/-- HOL `RCONE_GT_EQ_EMPTY_LEMMA` (DDZUPHJ.hl:38-52). -/
theorem RCONE_GT_EQ_EMPTY_LEMMA (a b : V3) (r : ℝ) (hr : 1 ≤ r) :
    rconeGt a b r = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hcs : (x - a) ⬝ᵥ (b - a) ≤ ‖x - a‖ * ‖b - a‖ :=
    (le_abs_self _).trans (inner_eq_dot (x - a) (b - a) ▸ abs_real_inner_le_norm (x - a) (b - a))
  have h1 : ‖x - a‖ * ‖b - a‖ ≤ ‖x - a‖ * ‖b - a‖ * r := by
    nlinarith [mul_nonneg (norm_nonneg (x - a)) (norm_nonneg (b - a))]
  exact not_lt.mpr (hcs.trans h1) hx

/-! ## SLTSTLO.hl: `SLTSTLO1` -/

private theorem p13_barV_hd_ne (V : Set V3) (u0 u1 u2 u3 : V3)
    (hb : barV V 3 [u0, u1, u2, u3]) : u0 ≠ u1 := by
  rintro rfl
  have h1 := (hb.2 [u0, u0] ⟨⟨[u2, u3], rfl⟩, by simp⟩).2.2
  have h0 := (hb.2 [u0] ⟨⟨[u0, u2, u3], rfl⟩, by simp⟩).2.2
  simp only [voronoiList, List.length_cons, List.length_nil,
    show setOfList [u0, u0] = setOfList [u0] by simp [setOfList]] at h1 h0
  omega

private theorem p13_hull_break4 (a b c d x : V3) (hx : x ∈ segment ℝ a b) :
    convexHull ℝ {a, b, c, d} =
      convexHull ℝ {a, x, c, d} ∪ convexHull ℝ {x, b, c, d} := by
  obtain ⟨q, k, hq, hk, hqk, hxL⟩ := hx
  have hxh : x ∈ convexHull ℝ ({a, b, c, d} : Set V3) := by
    rw [← hxL]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) hq hk hqk
  refine Set.Subset.antisymm (fun z hz => ?_) (Set.union_subset ?_ ?_)
  · rw [CONVEX_HULL_4] at hz
    obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩ := hz
    by_cases hk0 : k = 0
    · right; rw [CONVEX_HULL_4]
      have hxa : x = a := by rw [← hxL, hk0, zero_smul, add_zero, show q = 1 by linarith, one_smul]
      exact ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, by rw [hxa]⟩
    by_cases hq0 : q = 0
    · left; rw [CONVEX_HULL_4]
      have hxb : x = b := by rw [← hxL, hq0, zero_smul, zero_add, show k = 1 by linarith, one_smul]
      exact ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, by rw [hxb]⟩
    have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
    set S := t1 + t2
    rcases le_or_gt t2 (S * k) with hle | hgt
    · left; rw [CONVEX_HULL_4]
      refine ⟨S - t2 / k, t2 / k, t3, t4, sub_nonneg.mpr ((div_le_iff₀ hkpos).mpr hle),
        div_nonneg ht2 hkpos.le, ht3, ht4, by linarith, ?_⟩
      rw [← hxL, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
        div_mul_cancel₀ _ hk0, show S - t2 / k + t2 / k * q = t1 by
          have : t2 / k * (q + k) = t2 / k * q + t2 := by rw [mul_add, div_mul_cancel₀ _ hk0]
          rw [hqk, mul_one] at this; linarith]
    · right; rw [CONVEX_HULL_4]
      have hν2 : 0 ≤ S - t1 / q := sub_nonneg.mpr ((div_le_iff₀ hqpos).mpr (by nlinarith))
      refine ⟨t1 / q, S - t1 / q, t3, t4, div_nonneg ht1 hqpos.le, hν2, ht3, ht4, by linarith, ?_⟩
      rw [← hxL, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hq0,
        add_assoc (t1 • a) ((t1 / q * k) • b) ((S - t1 / q) • b), ← add_smul,
        show t1 / q * k + (S - t1 / q) = t2 by
          have : t1 / q * (q + k) = t1 + t1 / q * k := by rw [mul_add, div_mul_cancel₀ _ hq0]
          rw [hqk, mul_one] at this; linarith]
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro z (rfl | rfl | rfl | rfl) <;> first | exact hxh | exact subset_convexHull ℝ _ (by simp)
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro z (rfl | rfl | rfl | rfl) <;> first | exact hxh | exact subset_convexHull ℝ _ (by simp)

/-- GIANT — HOL `SLTSTLO1` (SLTSTLO.hl:43-580): the Rogers simplex is covered
by the Marchal cells `mcell 0..4`. -/
theorem SLTSTLO1 (V : Set V3) (ul : List V3) (p : V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hpr : p ∈ rogers V ul) :
    ∃ i : ℕ, i ≤ 4 ∧ p ∈ mcell i V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  set L := [u0, u1, u2, u3]
  have hVsub := BARV_SUBSET V 3 L hb
  have hu0V : u0 ∈ V := hVsub (by simp [L, setOfList])
  have hu1V : u1 ∈ V := hVsub (by simp [L, setOfList])
  have hu01 : u0 ≠ u1 := p13_barV_hd_ne V u0 u1 u2 u3 hb
  have hTR1 : truncateSimplex 1 L = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
  have hTR2 : truncateSimplex 2 L = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hRog2 : p ∈ convexHull ℝ {u0, omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} := by
    rwa [ROGERS_EXPLICIT V L hs hp hb] at hpr
  rcases lt_or_ge (hl L) (Real.sqrt 2) with hH | hH
  · refine ⟨4, by omega, ?_⟩
    rw [(MCELL_EXPLICIT 4 V L).2.2.2.2 le_rfl, mcell4, ite_eq_left hH]
    refine convexHull_min ?_ (convex_convexHull ℝ _) hRog2
    rintro z (rfl | rfl | rfl | rfl)
    · exact subset_convexHull ℝ _ (by simp [L, setOfList])
    · exact OMEGA_LIST_N_IN_CONVEX_HULL V L 3 1 hp hb (by omega) hH
    · exact OMEGA_LIST_N_IN_CONVEX_HULL V L 3 2 hp hb (by omega) hH
    · exact OMEGA_LIST_N_IN_CONVEX_HULL V L 3 3 hp hb (by omega) hH
  · rcases le_or_gt (Real.sqrt 2) (dist p u0) with hfar | hnear
    · refine ⟨0, by omega, ?_⟩
      rw [(MCELL_EXPLICIT 0 V L).1, mcell0]
      exact ⟨hpr, by simpa [Metric.mem_ball, L, hdV] using not_lt.mpr hfar⟩
    · by_cases hpcone : p ∈ rconeGt (hdV L) (hdV L.tail) (hl (truncateSimplex 1 L) / Real.sqrt 2)
      · have hpc : p ∈ rconeGt u0 u1 (hl (truncateSimplex 1 L) / Real.sqrt 2) := hpcone
        have hA1 : hl (truncateSimplex 1 L) < Real.sqrt 2 := by
          by_contra hcon
          have hempty := RCONE_GT_EQ_EMPTY_LEMMA u0 u1 (hl (truncateSimplex 1 L) / Real.sqrt 2)
            ((le_div_iff₀ h2pos).mpr (by linarith [not_lt.mp hcon]))
          rw [hempty] at hpc; exact hpc
        have hA2 : 0 < hl (truncateSimplex 1 L) / Real.sqrt 2 :=
          div_pos (BARV_IMP_HL_1_POS_LT V L hs hp hb) h2pos
        have hA3 : hl (truncateSimplex 1 L) / Real.sqrt 2 ≤ 1 :=
          (div_le_iff₀ h2pos).mpr (by linarith)
        by_cases hpaff : p ∈ affGe {u0, u1} {mxi V L, omegaListN V L 3}
        · refine ⟨2, by omega, ?_⟩
          rw [(MCELL_EXPLICIT 2 V L).2.2.1, mcell2, ite_eq_left ⟨hA1, hH⟩]
          have hvoro : p ∈ voronoiClosed V u0 :=
            (GLTVHUM_concl V u0 p ⟨hp, hs⟩ hu0V).mpr
              ⟨L, hb, hpr, (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2⟩
          exact ⟨⟨RCONE_GT_SUBSET_RCONE_GE u0 u1 _ hpc,
            RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE V u0 u1 _ p hp hs hu0V hu1V
              hu01 hA2 hA3 (RCONE_GT_SUBSET_RCONE_GE u0 u1 _ hpc) hvoro⟩, hpaff⟩
        · have hw1 : omegaListN V L 1 = midpoint ℝ u0 u1 := by
            rw [OMEGA_LIST_1_EXPLICIT_NEW u0 u1 u2 u3 V L hs hp hb rfl (hTR1 ▸ hA1), CIRCUMCENTER_2]
          have hR3 : p ∈ convexHull ℝ {u0, u1, omegaListN V L 2, omegaListN V L 3} := by
            rw [hw1] at hRog2
            refine convexHull_min ?_ (convex_convexHull ℝ _) hRog2
            rintro z (rfl | rfl | rfl | rfl)
            · exact subset_convexHull ℝ _ (by simp)
            · exact (convex_convexHull ℝ _).midpoint_mem
                (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            · exact subset_convexHull ℝ _ (by simp)
            · exact subset_convexHull ℝ _ (by simp)
          rcases le_or_gt (Real.sqrt 2) (hl (truncateSimplex 2 L)) with hGE2 | hLT2
          · exfalso; apply hpaff
            rw [mxi, ite_eq_left hGE2]
            exact CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 _ _ hR3
          · refine ⟨3, by omega, ?_⟩
            rw [(MCELL_EXPLICIT 3 V L).2.2.2.1, mcell3, ite_eq_left ⟨hLT2, hH⟩, hTR2]
            obtain ⟨s, hsSeg, -, hsEq⟩ :=
              MXI_EXPLICIT_OLD V L u0 u1 u2 u3 hs hp hb rfl hLT2 hH
            rw [← hsEq]
            have hbar2 : barV V 2 [u0, u1, u2] :=
              hTR2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
            have hw2 : omegaListN V L 2 ∈ convexHull ℝ (setOfList [u0, u1, u2]) := by
              rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3]
              exact XNHPWAB2 V [u0, u1, u2] 2 hp hbar2 (hTR2 ▸ hLT2)
            have hEqSet : ({u0, u1, omegaListN V L 2, omegaListN V L 3} : Set V3) =
                {omegaListN V L 2, omegaListN V L 3, u0, u1} := by ext z; simp; tauto
            rw [hEqSet, p13_hull_break4 _ _ u0 u1 s hsSeg] at hR3
            rcases hR3 with hR3 | hR3
            · refine convexHull_min ?_ (convex_convexHull ℝ _) hR3
              rintro z (rfl | rfl | rfl | rfl)
              · exact convexHull_mono Set.subset_union_left hw2
              · exact subset_convexHull ℝ _ (by simp [setOfList])
              · exact subset_convexHull ℝ _ (by simp [setOfList])
              · exact subset_convexHull ℝ _ (by simp [setOfList])
            · exfalso; apply hpaff
              have hEq2 : ({s, omegaListN V L 3, u0, u1} : Set V3) =
                  {u0, u1, mxi V L, omegaListN V L 3} := by rw [← hsEq]; ext z; simp; tauto
              exact CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 _ _ (hEq2 ▸ hR3)
      · refine ⟨1, by omega, ?_⟩
        rw [(MCELL_EXPLICIT 1 V L).2.1, mcell1, ite_eq_left hH]
        exact ⟨⟨hpr, by simpa [Metric.mem_closedBall, L, hdV] using le_of_lt hnear⟩, hpcone⟩

/-- HOL `rcone_eq z w h` (flyspeck_multivariate.ml:4580). -/
def rconeEq (v w : V3) (h : ℝ) : Set V3 :=
  {x | inner ℝ (x - v) (w - v) = dist x v * dist w v * h}

private theorem p13_coplanar_null {s t : Set V3} (hcop : Coplanar s) (hsub : t ⊆ s) :
    volume t = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hne : (affineSpan ℝ ({u, v, w} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := by
    intro htop
    have hvs : vectorSpan ℝ ({u, v, w} : Set V3) = Submodule.span ℝ ({v - u, w - u} : Set V3) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : u ∈ ({u, v, w} : Set V3))]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
        · simp
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      · rintro _ (rfl | rfl)
        · exact Submodule.subset_span ⟨v, by simp, rfl⟩
        · exact Submodule.subset_span ⟨w, by simp, rfl⟩
    have hfr := finrank_span_finset_le_card (R := ℝ) ({v - u, w - u} : Finset V3)
    unfold Set.finrank at hfr
    rw [show (({v - u, w - u} : Finset V3) : Set V3) = {v - u, w - u} by simp] at hfr
    have hle : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
      rw [direction_affineSpan, hvs]
      exact hfr.trans ((Finset.card_insert_le _ _).trans (by simp))
    rw [htop, AffineSubspace.direction_top, finrank_top] at hle
    norm_num at hle
  exact measure_mono_null (hsub.trans hsp) (Measure.addHaar_affineSubspace volume _ hne)

private theorem p13_rconeGe_convex (v w : V3) (c : ℝ) (hc0 : 0 ≤ c) :
    Convex ℝ (rconeGe v w c) := by
  intro x hx y hy α β hα hβ hαβ
  have hv : α • x + β • y - v = α • (x - v) + β • (y - v) := by
    rw [show α • x + β • y - v = α • (x - v) + β • (y - v) + (α + β - 1) • v by module,
      hαβ, sub_self, zero_smul, add_zero]
  have hdist : dist (α • x + β • y) v ≤ α * dist x v + β * dist y v := by
    rw [dist_eq_norm, hv]
    calc ‖α • (x - v) + β • (y - v)‖ ≤ ‖α • (x - v)‖ + ‖β • (y - v)‖ := norm_add_le _ _
      _ = α * dist x v + β * dist y v := by
        simp [norm_smul, abs_of_nonneg hα, abs_of_nonneg hβ, dist_eq_norm]
  show (α • x + β • y - v) ⬝ᵥ (w - v) ≥ dist (α • x + β • y) v * dist w v * c
  rw [hv]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have e1 := mul_le_mul_of_nonneg_left hx hα
  have e2 := mul_le_mul_of_nonneg_left hy hβ
  have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdist (dist_nonneg (x := w) (y := v))) hc0
  linarith

private theorem p13_rconeEq_subset_frontier {v w : V3} {h : ℝ}
    (hw : w ≠ v) (h0 : 0 ≤ h) (h1 : h < 1) :
    rconeEq v w h ⊆ frontier (rconeGe v w h) := by
  intro x hx
  have hcpos : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hx' : inner ℝ (x - v) (w - v) = dist x v * dist w v * h := hx
  have hxge : x ∈ rconeGe v w h := le_of_eq (inner_eq_dot (x - v) (w - v) ▸ hx').symm
  refine ⟨subset_closure hxge, fun hint => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
  set t := ε / (2 * ‖w - v‖)
  have htpos : 0 < t := by positivity
  set y := x - t • (w - v)
  have hyball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, show y - x = -(t • (w - v)) by module,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
      show t * ‖w - v‖ = ε / 2 by simp only [t]; field_simp]
    linarith
  have hyge : dist y v * ‖w - v‖ * h ≤ inner ℝ (y - v) (w - v) := by
    have hh : (y - v) ⬝ᵥ (w - v) ≥ dist y v * dist w v * h := interior_subset (hball hyball)
    rwa [← inner_eq_dot, dist_eq_norm (w)] at hh
  have hydot : inner ℝ (y - v) (w - v) = ‖x - v‖ * ‖w - v‖ * h - t * ‖w - v‖ ^ 2 := by
    rw [show y - v = (x - v) - t • (w - v) by module, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, show inner ℝ (x - v) (w - v) = ‖x - v‖ * ‖w - v‖ * h by
        simpa only [rconeEq, Set.mem_ofPred_eq, dist_eq_norm] using hx]
  have hydist : ‖x - v‖ - t * ‖w - v‖ ≤ dist y v := by
    rw [dist_eq_norm, show y - v = (x - v) - t • (w - v) by module]
    simpa [norm_smul, abs_of_pos htpos] using norm_sub_norm_le (x - v) (t • (w - v))
  nlinarith [mul_nonneg hcpos.le h0, mul_pos htpos (sq_pos_of_pos hcpos)]

private theorem p13_rconeEq_subset_line {v w : V3} (hw : w ≠ v) {h : ℝ}
    (hh : h = 1 ∨ h = -1) :
    rconeEq v w h ⊆ (affineSpan ℝ {v, w} : Set V3) := by
  intro x hx
  have hC : ‖w - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
  have hxeq : inner ℝ (x - v) (w - v) = ‖x - v‖ * ‖w - v‖ * h := by
    simpa only [rconeEq, Set.mem_ofPred_eq, dist_eq_norm] using hx
  have hpar : ‖w - v‖ • (x - v) = (h * ‖x - v‖) • (w - v) := by
    rcases hh with rfl | rfl
    · rw [one_mul]
      exact inner_eq_norm_mul_iff_real.mp (by linarith)
    · have hin : inner ℝ (x - v) (v - w) = ‖x - v‖ * ‖v - w‖ := by
        rw [show v - w = -(w - v) by module, inner_neg_right, norm_neg, hxeq]; ring
      have hp := inner_eq_norm_mul_iff_real.mp hin
      rw [show v - w = -(w - v) by module, norm_neg, smul_neg] at hp
      rw [hp]; module
  have hxexpr : x - v = (‖w - v‖⁻¹ * (h * ‖x - v‖)) • (w - v) := by
    have h1 := congrArg (‖w - v‖⁻¹ • ·) hpar
    rwa [inv_smul_smul₀ hC, smul_smul] at h1
  rw [show x = (x - v) +ᵥ v by simp, hxexpr]
  exact smul_vsub_vadd_mem_affineSpan_pair _ v w

private theorem p13_rconeEq_null_of_nonneg {v w : V3} (hw : w ≠ v) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h < 1) : nullSet (rconeEq v w h) :=
  measure_mono_null (p13_rconeEq_subset_frontier hw h0 h1)
    (Convex.addHaar_frontier volume (p13_rconeGe_convex v w h h0))

private theorem p13_rconeEq_null_of_abs_one {v w : V3} (hw : w ≠ v) {h : ℝ}
    (hh : h = 1 ∨ h = -1) : nullSet (rconeEq v w h) :=
  p13_coplanar_null ⟨v, v, w, by simp [show ({v, v, w} : Set V3) = {v, w} by ext q; simp]⟩
    (p13_rconeEq_subset_line hw hh)

private theorem p13_rconeEq_null_of_abs_gt_one {v w : V3} (hw : w ≠ v) {h : ℝ}
    (hh : h < -1 ∨ 1 < h) : nullSet (rconeEq v w h) := by
  refine measure_mono_null (t := {v}) (fun x hx => ?_) (by simp)
  by_contra hxv
  have hcs := abs_le.mp (abs_real_inner_le_norm (x - v) (w - v))
  have hxeq : inner ℝ (x - v) (w - v) = ‖x - v‖ * ‖w - v‖ * h := by
    simpa only [rconeEq, Set.mem_ofPred_eq, dist_eq_norm] using hx
  have hp : 0 < ‖x - v‖ * ‖w - v‖ :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxv)) (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
  rcases hh with hlt | hgt <;> nlinarith

/-- HOL `NEGLIGIBLE_RCONE_EQ` (flyspeck_multivariate.ml:5196). -/
theorem nullset_rcone_eq (v w : V3) (h : ℝ) (hw : w ≠ v) :
    nullSet (rconeEq v w h) := by
  rcases lt_trichotomy h (-1) with hlt | rfl | hgt
  · exact p13_rconeEq_null_of_abs_gt_one hw (Or.inl hlt)
  · exact p13_rconeEq_null_of_abs_one hw (Or.inr rfl)
  · rcases lt_or_ge h 0 with hneg | hnonneg
    · have hsub : rconeEq v w h = rconeEq v (2 • v - w) (-h) := by
        ext x
        have hd : dist (2 • v - w) v = dist w v := by
          rw [dist_eq_norm, dist_eq_norm, show 2 • v - w - v = -(w - v) by module, norm_neg]
        have hdot : inner ℝ (x - v) (2 • v - w - v) = -inner ℝ (x - v) (w - v) := by
          rw [show 2 • v - w - v = -(w - v) by module, inner_neg_right]
        simp only [rconeEq, Set.mem_ofPred_eq, hdot, hd, mul_neg, neg_inj]
      have hw' : 2 • v - w ≠ v := fun he => hw (by
        have := congrArg (· - v) he
        rw [show 2 • v - w - v = v - w by module, sub_self] at this
        exact (sub_eq_zero.mp this).symm)
      rw [hsub]
      exact p13_rconeEq_null_of_nonneg hw' (by linarith) (by linarith)
    · rcases lt_trichotomy h 1 with hlt1 | rfl | hgt1
      · exact p13_rconeEq_null_of_nonneg hw hnonneg hlt1
      · exact p13_rconeEq_null_of_abs_one hw (Or.inl rfl)
      · exact p13_rconeEq_null_of_abs_gt_one hw (Or.inr hgt1)

/-! ## SLTSTLO.hl: the `SLTSTLO2` null set `Z` and cell disjointness -/

/-- The seven boundary surfaces of `ul`'s data (HOL `SLTSTLO2`'s `B1 .. B7`). -/
noncomputable def sltZ (V : Set V3) (ul : List V3) : Set V3 :=
  ((((((frontier (rogers V ul)
        ∪ {w : V3 | ‖w - hdV ul‖ = Real.sqrt 2})
       ∪ rconeEq (hdV ul) (hdV (ul.tail))
           (hl (truncateSimplex 1 ul) / Real.sqrt 2))
      ∪ (affineSpan ℝ ({hdV ul, (hdV (ul.tail)), mxi V ul} : Set V3) : Set V3))
     ∪ convexHull ℝ ({omegaListN V ul 2, omegaListN V ul 3} : Set V3))
    ∪ (affineSpan ℝ ({hdV ul, (hdV (ul.tail)), (hdV (ul.tail.tail))} : Set V3) : Set V3))
   ∪ (affineSpan ℝ ({omegaListN V ul 1, omegaListN V ul 2,
        omegaListN V ul 3} : Set V3) : Set V3))

private theorem p13_barV_hd_ne_tail (V : Set V3) (ul : List V3)
    (hb : barV V 3 ul) : hdV ul ≠ hdV ul.tail := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  exact p13_barV_hd_ne V u0 u1 u2 u3 hb

/-- B8a: the `SLTSTLO2` null set is null. -/
theorem p13_sltZ_null (V : Set V3) (ul : List V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) :
    nullSet (sltZ V ul) := by
  have hTri : ∀ a b c : V3, nullSet (affineSpan ℝ ({a, b, c} : Set V3)) :=
    fun a b c => p13_coplanar_null ⟨a, b, c, subset_rfl⟩ subset_rfl
  unfold sltZ
  refine measure_union_null (measure_union_null (measure_union_null
    (measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_)
    ?_) ?_) ?_
  · rw [ROGERS_EXPLICIT V ul hs hp hb]
    exact Convex.addHaar_frontier volume (convex_convexHull ℝ _)
  · exact NULLSET_SPHERE _ ⟨hdV ul, Real.sqrt 2, Real.sqrt_pos.2 (by norm_num), rfl⟩
  · exact nullset_rcone_eq (hdV ul) (hdV ul.tail)
      (hl (truncateSimplex 1 ul) / Real.sqrt 2) (Ne.symm (p13_barV_hd_ne_tail V ul hb))
  · exact hTri _ _ _
  · refine p13_coplanar_null ⟨_, _, _, subset_rfl⟩
      ((convexHull_subset_affineSpan _).trans (by
        rw [show ({omegaListN V ul 2, omegaListN V ul 3, omegaListN V ul 3} : Set V3) =
          {omegaListN V ul 2, omegaListN V ul 3} by ext q; simp]))
  · exact hTri _ _ _
  · exact hTri _ _ _

/-- B8a: existence of a covering cell index off `Z`. -/
theorem p13_sltstlo2_exists (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hpZ : p ∈ rogers V ul \ sltZ V ul) :
    ∃ i : ℕ, i ≤ 4 ∧ p ∈ mcell i V ul :=
  SLTSTLO1 V ul p hs hp hb hpZ.1

/-- Off `Z`, `mcell0` and `mcell1` are disjoint: the only interface is the
sphere `B2`. -/
theorem p13_disjoint_mcell0_mcell1 (V : Set V3) (ul : List V3) (p : V3)
    (hpZ : p ∈ rogers V ul \ sltZ V ul)
    (h0 : p ∈ mcell 0 V ul) (h1 : p ∈ mcell 1 V ul) : False := by
  rw [(MCELL_EXPLICIT 0 V ul).1, mcell0] at h0
  rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1] at h1
  split at h1
  · have hd : dist p (hdV ul) = Real.sqrt 2 :=
      le_antisymm (Metric.mem_closedBall.mp h1.1.2) (not_lt.mp (Metric.mem_ball.not.mp h0.2))
    have hB2 : p ∈ {w : V3 | ‖w - hdV ul‖ = Real.sqrt 2} := by simpa [dist_eq_norm] using hd
    exact hpZ.2 (by simp only [sltZ, Set.mem_union]; tauto)
  · exact h1

/-- Off `Z`, `mcell1` and `mcell2` are disjoint: the only interface is the
equality cone `B3`. -/
theorem p13_disjoint_mcell1_mcell2 (V : Set V3) (ul : List V3) (p : V3)
    (hpZ : p ∈ rogers V ul \ sltZ V ul)
    (h1 : p ∈ mcell 1 V ul) (h2 : p ∈ mcell 2 V ul) : False := by
  rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1] at h1
  rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2] at h2
  split at h1
  · split at h2
    · have hinner : p ∈ rconeEq (hdV ul) (hdV ul.tail)
          (hl (truncateSimplex 1 ul) / Real.sqrt 2) := by
        show inner ℝ (p - hdV ul) (hdV ul.tail - hdV ul) = _
        rw [inner_eq_dot]
        exact le_antisymm (le_of_not_gt h1.2) h2.1.1
      exact hpZ.2 (by simp only [sltZ, Set.mem_union]; tauto)
    · exact h2
  · exact h1

theorem p13_hl_pair (u v : V3) : hl [u, v] = dist u v / 2 := by
  have hset : setOfList [u, v] = ({u, v} : Set V3) := by ext x; simp [setOfList]
  have hcc := CIRCUMCENTER_2 u v
  have hexi : ∃ c : ℝ, ∀ w ∈ ({u, v} : Set V3), c = dist (circumcenter ({u, v} : Set V3)) w :=
    ⟨dist (midpoint ℝ u v) u, fun w hw => by rcases hw with rfl | rfl <;> simp [hcc]⟩
  have key : radV ({u, v} : Set V3) = dist (circumcenter ({u, v} : Set V3)) u :=
    Classical.epsilon_spec hexi u (by simp)
  change radV (setOfList [u, v]) = dist u v / 2
  rw [hset, key, hcc]; simp; ring

/-- Off `Z`, `mcell0` and `mcell2` are disjoint. -/
theorem p13_disjoint_mcell0_mcell2 (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hpZ : p ∈ rogers V ul \ sltZ V ul)
    (h0 : p ∈ mcell 0 V ul) (h2 : p ∈ mcell 2 V ul) : False := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  set L := [u0, u1, u2, u3]
  rw [(MCELL_EXPLICIT 0 V L).1, mcell0] at h0
  rw [(MCELL_EXPLICIT 2 V L).2.2.1, mcell2] at h2
  split at h2
  · have hfar : Real.sqrt 2 ≤ dist p u0 := not_lt.mp (Metric.mem_ball.not.mp h0.2)
    have hVsub := BARV_SUBSET V 3 L hb
    have hle : dist p u0 ≤ dist p u1 :=
      ((GLTVHUM_concl V u0 p ⟨hp, hs⟩ (hVsub (by simp [L, setOfList]))).mpr
        ⟨L, hb, hpZ.1, (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2⟩)
        u1 (hVsub (by simp [L, setOfList]))
    set a := hl (truncateSimplex 1 L) / Real.sqrt 2
    set e := dist u0 u1
    have hc1 : dist p u0 * e * a ≤ inner ℝ (p - u0) (u1 - u0) := by
      rw [inner_eq_dot, show e = dist u1 u0 from dist_comm u0 u1]; exact h2.1.1
    have hc2 : dist p u1 * e * a ≤ inner ℝ (p - u1) (u0 - u1) := by
      rw [inner_eq_dot]; exact h2.1.2
    have hdot : inner ℝ (p - u0) (u1 - u0) + inner ℝ (p - u1) (u0 - u1) = e ^ 2 := by
      rw [show p - u1 = (p - u0) - (u1 - u0) by module, show u0 - u1 = -(u1 - u0) by module,
        inner_neg_right, inner_sub_left (p - u0), real_inner_self_eq_norm_sq,
        show e = ‖u1 - u0‖ by simp only [e, dist_eq_norm, norm_sub_rev]]
      ring
    have hepos : 0 < e := dist_pos.mpr (p13_barV_hd_ne V u0 u1 u2 u3 hb)
    have hhl1 : hl (truncateSimplex 1 L) = e / 2 := by
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, p13_hl_pair]
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have haeq : a = e / (2 * Real.sqrt 2) := by
      simp only [a, hhl1]; field_simp
    have hxy : dist p u0 + dist p u1 ≤ 2 * Real.sqrt 2 := by
      have h1 : a * e * (dist p u0 + dist p u1) ≤ e ^ 2 := by linarith
      rw [haeq] at h1
      have h2' : e ^ 2 * (dist p u0 + dist p u1) ≤ e ^ 2 * (2 * Real.sqrt 2) := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
        have h3 : e / (2 * Real.sqrt 2) * e * (dist p u0 + dist p u1) * (2 * Real.sqrt 2) =
            e ^ 2 * (dist p u0 + dist p u1) := by field_simp
        linarith
      nlinarith [sq_pos_of_pos hepos]
    have hB2 : p ∈ {w : V3 | ‖w - hdV L‖ = Real.sqrt 2} := by
      show ‖p - u0‖ = Real.sqrt 2
      rw [← dist_eq_norm]; linarith
    exact hpZ.2 (by simp only [sltZ, Set.mem_union]; tauto)
  · exact h2

end Kepler.Text
