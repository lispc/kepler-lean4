module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Fan.Polytope
public import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section

/-!
# Marchal-Cell Vertex Intersection (`LEPJBDJ`, `LEPJBDJ_0`)

Port of Flyspeck `packing/LEPJBDJ.hl` (VU KHAC KY):
* `LEPJBDJ`: for a saturated packing `V`, a `barV V 3` list `ul`, and `1 ≤ k ≤ 4` with
  `mcell k V ul ≠ ∅`, `V ∩ mcell k V ul = setOfList (truncateSimplex (k - 1) ul)`.
* `LEPJBDJ_0`: under the same hypotheses, `V ∩ mcell 0 V ul = ∅`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Private supporting chain -/

private theorem simplexFurthestLt2 (a : V3) (s : Set V3) (hfin : s.Finite)
    (x : V3) (hx : x ∈ convexHull ℝ s) (hxs : x ∉ s) :
    ∃ y ∈ s, ‖x - a‖ < ‖y - a‖ := by
  have hne : s.Nonempty := by
    by_contra hc; rw [Set.not_nonempty_iff_eq_empty.mp hc, convexHull_empty] at hx; exact hx
  have htne : hfin.toFinset.Nonempty := by rwa [← Finset.coe_nonempty, hfin.coe_toFinset]
  obtain ⟨y0, hy0, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun y => ‖y - a‖) htne
  have key : ∀ t' : Finset V3, (∀ z ∈ t', z ∈ hfin.toFinset) →
      ∀ p ∈ convexHull ℝ (t' : Set V3), p ∈ s ∨ ‖p - a‖ < ‖y0 - a‖ := by
    intro t'
    induction t' using Finset.induction_on with
    | empty => intro _ p hp; rw [Finset.coe_empty, convexHull_empty] at hp; exact hp.elim
    | @insert u t' _ ih =>
      intro hsub p hp
      have hu : u ∈ s := hfin.coe_toFinset ▸ hsub u (Finset.mem_insert_self u t')
      have huM : ‖u - a‖ ≤ ‖y0 - a‖ := hmax u (hsub u (Finset.mem_insert_self u t'))
      rw [Finset.coe_insert] at hp
      by_cases hte : (t' : Set V3).Nonempty
      · rw [convexHull_insert hte, mem_convexJoin] at hp
        obtain ⟨u', hu'1, q, hq2, c, d, hc0, hd0, hcd, hpeq⟩ := hp
        rw [Set.mem_singleton_iff.mp hu'1] at hpeq
        have hq' := ih (fun z hz => hsub z (Finset.mem_insert_of_mem hz)) q hq2
        have hqM : ‖q - a‖ ≤ ‖y0 - a‖ := hq'.elim
          (fun h => hmax q (hfin.mem_toFinset.mpr h)) le_of_lt
        by_cases huq : u = q
        · rw [huq, ← add_smul, hcd, one_smul] at hpeq; exact Or.inl (hpeq ▸ huq ▸ hu)
        by_cases hpu : p = u
        · exact Or.inl (hpu ▸ hu)
        by_cases hpq : p = q
        · exact hpq ▸ hq'
        have hcpos : 0 < c := lt_of_le_of_ne hc0 fun h =>
          hpq (by rw [← hpeq, ← h, zero_smul, zero_add, show d = 1 by linarith, one_smul])
        have hdpos : 0 < d := lt_of_le_of_ne hd0 fun h =>
          hpu (by rw [← hpeq, ← h, zero_smul, add_zero, show c = 1 by linarith, one_smul])
        have hsub2 := (strictConvex_closedBall (𝕜 := ℝ) a ‖y0 - a‖).openSegment_subset
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using huM)
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hqM)
          huq ⟨c, d, hcpos, hdpos, hcd, hpeq⟩
        rw [interior_closedBall', Metric.mem_ball, dist_eq_norm] at hsub2
        exact Or.inr hsub2
      · rw [Set.not_nonempty_iff_eq_empty.mp hte, show insert u (∅ : Set V3) = {u} by simp,
          convexHull_singleton] at hp
        exact Or.inl (hp ▸ hu)
  rcases key hfin.toFinset (fun _ hz => hz) x (hfin.coe_toFinset.symm ▸ hx) with h | h
  · exact absurd h hxs
  · exact ⟨y0, hfin.mem_toFinset.mp hy0, h⟩

private theorem k1Case (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hb : barV V 3 [u0, u1, u2, u3]) (hne : mcell 1 V [u0, u1, u2, u3] ≠ ∅) :
    V ∩ mcell 1 V [u0, u1, u2, u3] = setOfList (truncateSimplex 0 [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2]
  have hcond : Real.sqrt 2 ≤ hl L := by
    by_contra hc; exact hne (by show mcell1 V L = ∅; rw [mcell1, ite_eq_right hc])
  have hcell : mcell 1 V L = (rogers V L ∩ Metric.closedBall u0 (Real.sqrt 2)) \
      rconeGt u0 u1 (hl (truncateSimplex 1 L) / Real.sqrt 2) := by
    change mcell1 V L = _; rw [mcell1, ite_eq_left hcond]; rfl
  have hu0V : u0 ∈ V := BARV_SUBSET V 3 L hb (by simp [L, setOfList])
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hxV, hx⟩
    rw [hcell] at hx
    have hxu : x = u0 := by
      by_contra hxn
      have h2 := Packing.dist_ge_two hp hxV hu0V hxn
      have hB : dist x u0 ≤ Real.sqrt 2 := Metric.mem_closedBall.mp hx.1.2
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    simp [setOfList, hxu]
  · rintro x hx
    rw [show x = u0 by simpa [setOfList] using hx]
    refine ⟨hu0V, hcell ▸ ⟨⟨subset_convexHull ℝ _ ⟨0, by simp [L], rfl⟩, by simp⟩, fun h => ?_⟩⟩
    simp only [rconeGt, Set.mem_ofPred_eq, sub_self, dist_self, zero_mul] at h
    norm_num at h

private theorem k2Case (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hb : barV V 3 [u0, u1, u2, u3]) (hne : mcell 2 V [u0, u1, u2, u3] ≠ ∅) :
    V ∩ mcell 2 V [u0, u1, u2, u3] = setOfList (truncateSimplex 1 [u0, u1, u2, u3]) := by
  set L := [u0, u1, u2, u3]
  have htr1 : truncateSimplex 1 L = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
  have hcond : hl (truncateSimplex 1 L) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl L := by
    by_contra hc; exact hne (by show mcell2 V L = ∅; rw [mcell2, ite_eq_right hc])
  set a := hl (truncateSimplex 1 L) / Real.sqrt 2
  have hcell : mcell 2 V L = (rconeGe u0 u1 a ∩ rconeGe u1 u0 a) ∩
      affGe {u0, u1} {mxi V L, omegaListN V L 3} := by
    change mcell2 V L = _; rw [mcell2, ite_eq_left hcond]; rfl
  have hVsub := BARV_SUBSET V 3 L hb
  have hu0V : u0 ∈ V := hVsub (by simp [L, setOfList])
  have hu1V : u1 ∈ V := hVsub (by simp [L, setOfList])
  have hb1 : barV V 1 [u0, u1] := htr1 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 L hb (by omega)
  have hne01 : u0 ≠ u1 := by
    rintro rfl
    have h1 := (hb.2 [u0, u0] ⟨⟨[u2, u3], rfl⟩, by simp⟩).2.2
    have h0 := (hb.2 [u0] ⟨⟨[u0, u2, u3], rfl⟩, by simp⟩).2.2
    simp only [voronoiList, List.length_cons, List.length_nil,
      show setOfList [u0, u0] = setOfList [u0] by simp [setOfList]] at h1 h0
    omega
  have hhl1 : hl [u0, u1] = dist u0 u1 / 2 := by
    rw [HL_EQ_DIST0 V 1 [u0, u1] hp hb1,
      show setOfList [u0, u1] = {u0, u1} by ext z; simp [setOfList],
      CIRCUMCENTER_2, show hdV [u0, u1] = u0 from rfl, dist_midpoint_left,
      Real.norm_eq_abs, abs_of_pos two_pos]; ring
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have haL : a = dist u0 u1 / (2 * Real.sqrt 2) := by
    simp only [a, htr1, hhl1]; ring
  have ha_lt_one : a < 1 := (div_lt_one hspos).mpr hcond.1
  have memAff : ∀ {v : V3}, v ∈ ({u0, u1} : Set V3) →
      v ∈ affGe {u0, u1} {mxi V L, omegaListN V L 3} := fun {v} hv => by
    have hfin : ({u0, u1} ∪ {mxi V L, omegaListN V L 3} : Set V3).Finite := by simp
    have hvF : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Or.inl hv)
    refine ⟨fun q => if q = v then 1 else 0, hfin, ?_, fun q _ => by dsimp only; split <;> norm_num, ?_⟩
    · rw [Finset.sum_eq_single v (fun q _ hq => by simp [hq]) (fun h => absurd hvF h)]; simp
    · rw [Finset.sum_eq_single v (fun q _ hq => by simp [hq]) (fun h => absurd hvF h)]; simp
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hxV, hxcell⟩
    rw [htr1]
    by_contra hxS
    have hx0 : x ≠ u0 := fun h => hxS (by simp [h, setOfList])
    have hx1 : x ≠ u1 := fun h => hxS (by simp [h, setOfList])
    rw [hcell] at hxcell
    obtain ⟨⟨hr0, hr1⟩, -⟩ := hxcell
    set e := dist u0 u1
    have hepos : 0 < e := dist_pos.mpr hne01
    have hc1 : dist x u0 * e * a ≤ inner ℝ (x - u0) (u1 - u0) := by
      rw [inner_eq_dot, show e = dist u1 u0 from dist_comm u0 u1]; exact hr0
    have hc2 : dist x u1 * e * a ≤ inner ℝ (x - u1) (u0 - u1) := by
      rw [inner_eq_dot]; exact hr1
    have hdot : inner ℝ (x - u0) (u1 - u0) + inner ℝ (x - u1) (u0 - u1) = e ^ 2 := by
      rw [show x - u1 = (x - u0) - (u1 - u0) by module, show u0 - u1 = -(u1 - u0) by module,
        inner_neg_right, inner_sub_left (x - u0), real_inner_self_eq_norm_sq,
        show e = ‖u1 - u0‖ by simp only [e, dist_eq_norm, norm_sub_rev]]; ring
    have h0ge : 2 ≤ dist x u0 := Packing.dist_ge_two hp hxV hu0V hx0
    have h1ge : 2 ≤ dist x u1 := Packing.dist_ge_two hp hxV hu1V hx1
    have hsum : (dist x u0 + dist x u1) * e * a ≤ e ^ 2 := by linarith
    have h4 : 4 * e * a ≤ e ^ 2 := by
      have ha0 : 0 < a := by rw [haL]; positivity
      nlinarith
    have hmul : 4 * e * (e / (2 * Real.sqrt 2)) * Real.sqrt 2 = 2 * e ^ 2 := by
      field_simp [hspos.ne']; ring
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [haL] at h4
    have hle2 : 2 * e ^ 2 ≤ e ^ 2 * Real.sqrt 2 := by
      have := mul_le_mul_of_nonneg_right h4 hspos.le; linarith
    nlinarith [sq_pos_of_pos hepos]
  · intro x hx
    rw [htr1] at hx
    have hsq : ∀ p q : V3, (p - q).ofLp ⬝ᵥ (p.ofLp - q.ofLp) = dist p q * dist p q := fun p q => by
      have h1 : (p - q).ofLp ⬝ᵥ (p.ofLp - q.ofLp) = ‖p - q‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (p - q), inner_eq_dot]; rfl
      rw [h1, dist_eq_norm, sq]
    rcases (by simpa [setOfList] using hx : x = u0 ∨ x = u1) with hx0 | hx1
    · rw [hx0]
      refine ⟨hu0V, hcell ▸ ⟨⟨by simp [rconeGe], ?_⟩, memAff (by simp)⟩⟩
      simp only [rconeGe, Set.mem_ofPred_eq, hsq]
      nlinarith [mul_nonneg (dist_nonneg (x := u0) (y := u1)) (dist_nonneg (x := u0) (y := u1))]
    · rw [hx1]
      refine ⟨hu1V, hcell ▸ ⟨⟨?_, by simp [rconeGe]⟩, memAff (by simp)⟩⟩
      simp only [rconeGe, Set.mem_ofPred_eq, hsq]
      nlinarith [mul_nonneg (dist_nonneg (x := u1) (y := u0)) (dist_nonneg (x := u1) (y := u0))]

private theorem k3Case (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hb : barV V 3 [u0, u1, u2, u3]) (hne : mcell 3 V [u0, u1, u2, u3] ≠ ∅) :
    V ∩ mcell 3 V [u0, u1, u2, u3] = setOfList [u0, u1, u2] := by
  set L := [u0, u1, u2, u3]
  have htr2 : truncateSimplex 2 L = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hcond : hl (truncateSimplex 2 L) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl L := by
    by_contra hc; exact hne (by show mcell3 V L = ∅; rw [mcell3, ite_eq_right hc])
  have hcell : mcell 3 V L = convexHull ℝ (setOfList [u0, u1, u2] ∪ {mxi V L}) := by
    change mcell3 V L = _; rw [mcell3, ite_eq_left hcond, htr2]
  have hVsub := BARV_SUBSET V 3 L hb
  have hu0V : u0 ∈ V := hVsub (by simp [L, setOfList])
  have hu1V : u1 ∈ V := hVsub (by simp [L, setOfList])
  have hu2V : u2 ∈ V := hVsub (by simp [L, setOfList])
  refine Set.Subset.antisymm ?_ fun x hx =>
    ⟨hVsub (by simp [L, setOfList] at hx ⊢; tauto), hcell ▸ subset_convexHull ℝ _ (Or.inl hx)⟩
  rintro x ⟨hxV, hxcell⟩
  by_contra hxS
  have hbar2 : barV V 2 [u0, u1, u2] := htr2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
  have hlt2 : dist u0 (omegaListN V L 2) < Real.sqrt 2 := by
    rw [OMEGA_LIST_TRUNCATE_2, XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 (htr2 ▸ hcond.1), dist_comm]
    have h := (HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2).symm
    change dist (circumcenter (setOfList [u0, u1, u2])) u0 = hl [u0, u1, u2] at h
    rw [h]; exact htr2 ▸ hcond.1
  have hge3 : Real.sqrt 2 ≤ dist u0 (omegaListN V L 3) := by
    have h := WAUFCHE1 V L 3 hp hb
    change hl L ≤ dist (omegaListN V L 3) u0 at h
    rw [dist_comm] at h; linarith [hcond.2]
  have hmxiP : mxi V L ∈ convexHull ℝ {omegaListN V L 2, omegaListN V L 3} ∧
      dist (mxi V L) u0 = Real.sqrt 2 := by
    have hcont : ContinuousOn (fun t : ℝ => dist u0 (AffineMap.lineMap (omegaListN V L 2) (omegaListN V L 3) t))
        (uIcc (0 : ℝ) 1) := (continuous_const.dist AffineMap.lineMap_continuous).continuousOn
    have key : Real.sqrt 2 ∈ uIcc (dist u0 (AffineMap.lineMap (omegaListN V L 2) (omegaListN V L 3) (0 : ℝ)))
        (dist u0 (AffineMap.lineMap (omegaListN V L 2) (omegaListN V L 3) (1 : ℝ))) := by
      simpa [AffineMap.lineMap_apply] using mem_uIcc_of_le hlt2.le hge3
    obtain ⟨t, ht, hval⟩ := intermediate_value_uIcc hcont key
    have hI : t ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    unfold mxi; rw [ite_eq_right (not_le.mpr hcond.1)]
    exact Classical.epsilon_spec
      (p := fun y : V3 => y ∈ convexHull ℝ {omegaListN V L 2, omegaListN V L 3} ∧ dist y (hdV L) = Real.sqrt 2)
      ⟨AffineMap.lineMap _ _ t, convexHull_pair (𝕜 := ℝ) (omegaListN V L 2) (omegaListN V L 3) ▸
        lineMap_mem_segment ℝ _ _ hI, by rw [dist_comm]; exact hval⟩
  have hs2 : omegaListN V L 2 ∈ voronoiList V [u0, u1, u2] :=
    htr2 ▸ OMEGA_LIST_N_IN_VORONOI_LIST V L 3 2 hb (by omega)
  have hs3 : omegaListN V L 3 ∈ voronoiList V [u0, u1, u2] := by
    have h3 := OMEGA_LIST_N_IN_VORONOI_LIST V L 3 3 hb le_rfl
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3] at h3
    exact VORONOI_SET_SUBSET V (setOfList [u0, u1, u2]) (setOfList L)
      (fun z hz => by simp [L, setOfList] at hz ⊢; tauto) h3
  have hsvl : mxi V L ∈ voronoiList V [u0, u1, u2] :=
    convexHull_min (by rintro z (rfl | rfl) <;> assumption) (CONVEX_VORONOI_LIST V [u0, u1, u2]) hmxiP.1
  have hvc : ∀ y ∈ ({u0, u1, u2} : Set V3), mxi V L ∈ voronoiClosed V y := fun y hy =>
    Set.mem_sInter.mp hsvl (voronoiClosed V y) ⟨y, by simpa [setOfList] using hy, rfl⟩
  have hbase : dist (mxi V L) u0 = Real.sqrt 2 := hmxiP.2
  have h01 : dist (mxi V L) u0 ≤ dist (mxi V L) u1 := hvc u0 (by simp) u1 hu1V
  have h12 : dist (mxi V L) u1 ≤ dist (mxi V L) u2 := hvc u1 (by simp) u2 hu2V
  have h20 : dist (mxi V L) u2 ≤ dist (mxi V L) u0 := hvc u2 (by simp) u0 hu0V
  have hd1 : dist (mxi V L) u1 = Real.sqrt 2 := by linarith
  have hd2 : dist (mxi V L) u2 = Real.sqrt 2 := by linarith
  have hmV : mxi V L ∉ V := fun hm => by
    have := hvc u0 (by simp) (mxi V L) hm
    rw [dist_self] at this; linarith [Real.sqrt_pos.mpr two_pos]
  rw [hcell, show setOfList [u0, u1, u2] ∪ {mxi V L} = ({u0, u1, u2, mxi V L} : Set V3) by
    ext z; simp [setOfList]; tauto] at hxcell
  have hxS' : x ∉ ({u0, u1, u2, mxi V L} : Set V3) := by
    rintro (rfl | rfl | rfl | rfl)
    · exact hxS (by simp [setOfList])
    · exact hxS (by simp [setOfList])
    · exact hxS (by simp [setOfList])
    · exact hmV hxV
  obtain ⟨y, hyS, hxy⟩ := simplexFurthestLt2 (mxi V L) {u0, u1, u2, mxi V L} (by simp) x hxcell hxS'
  have hbound : ‖y - mxi V L‖ ≤ Real.sqrt 2 := by
    rcases hyS with rfl | rfl | rfl | rfl
    · rw [← dist_eq_norm, dist_comm]; exact hbase.le
    · rw [← dist_eq_norm, dist_comm]; exact hd1.le
    · rw [← dist_eq_norm, dist_comm]; exact hd2.le
    · simp [Real.sqrt_nonneg]
  have hge : Real.sqrt 2 ≤ ‖x - mxi V L‖ := by
    have hle := hvc u0 (by simp) x hxV
    rw [dist_comm (mxi V L) x, dist_eq_norm x (mxi V L)] at hle; linarith
  linarith

private theorem k4Case (V : Set V3) (u0 u1 u2 u3 : V3)
    (hb : barV V 3 [u0, u1, u2, u3]) (hne : mcell 4 V [u0, u1, u2, u3] ≠ ∅) :
    V ∩ mcell 4 V [u0, u1, u2, u3] = setOfList [u0, u1, u2, u3] := by
  set L := [u0, u1, u2, u3]
  have hlt : hl L < Real.sqrt 2 := by
    by_contra hc; exact hne (by show mcell4 V L = ∅; rw [mcell4, ite_eq_right hc])
  have hcell : mcell 4 V L = convexHull ℝ (setOfList L) := by
    change mcell4 V L = _; rw [mcell4, ite_eq_left hlt]
  have hVsub := BARV_SUBSET V 3 L hb
  refine Set.Subset.antisymm ?_ fun x hx => ⟨hVsub hx, hcell ▸ subset_convexHull ℝ _ hx⟩
  rintro x ⟨hxV, hxHull⟩
  rw [hcell] at hxHull
  by_contra hxS
  have hfin : (setOfList L).Finite := by
    rw [show setOfList L = {u0, u1, u2, u3} by ext z; simp [L, setOfList]]; simp
  obtain ⟨y, hyS, hydist⟩ := simplexFurthestLt2 (omegaList V L) (setOfList L) hfin x hxHull hxS
  have hle := Set.mem_sInter.mp (OMEGA_LIST_IN_VORONOI_LIST V L 3 hb)
    (voronoiClosed V y) ⟨y, hyS, rfl⟩ x hxV
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (omegaList V L) y,
    norm_sub_rev (omegaList V L) x] at hle
  linarith

/-! ## The two `LEPJBDJ` conclusions -/

/-- HOL `LEPJBDJ` (LEPJBDJ.hl:29-32): the packing points of a nonempty Marchal
cell are exactly the first `k` truncation vertices. -/
theorem LEPJBDJ (V : Set V3) (ul : List V3) (k : ℕ) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (h1 : 1 ≤ k) (h4 : k ≤ 4)
    (hne : mcell k V ul ≠ ∅) :
    V ∩ mcell k V ul = setOfList (truncateSimplex (k - 1) ul) := by
  have _ := hs
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl
  · exact k1Case V u0 u1 u2 u3 hp hb hne
  · exact k2Case V u0 u1 u2 u3 hp hb hne
  · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]; exact k3Case V u0 u1 u2 u3 hp hb hne
  · rw [TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3]; exact k4Case V u0 u1 u2 u3 hb hne

/-- HOL `LEPJBDJ_0` (LEPJBDJ.hl:34-39): the radial sliver `mcell 0` contains no
packing points. -/
theorem LEPJBDJ_0 (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) : V ∩ mcell 0 V ul = ∅ := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxV, hxr, hxb⟩ => ?_
  have hu0V : u0 ∈ V := BARV_SUBSET V 3 [u0, u1, u2, u3] hb (by simp [setOfList])
  have hvc : x ∈ voronoiClosed V u0 :=
    (GLTVHUM V u0 x ⟨hp, hs⟩ hu0V).mpr
      ⟨[u0, u1, u2, u3], hb, hxr, (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2⟩
  have hxu : x = u0 := dist_eq_zero.mp (le_antisymm (by simpa using hvc x hxV) dist_nonneg)
  exact hxb (by simp [hxu, Metric.mem_ball, hdV])

end Kepler.Text
