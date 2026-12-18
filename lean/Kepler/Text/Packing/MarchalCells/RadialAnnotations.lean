module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Marchal Cells: Radial Annotations, Cone Convexity, and Closedness (`marchal2.hl`, Part 1)

Port of Flyspeck `packing/marchal2.hl` (lines 57–608):
* Reconstructed radial annotations (`radial_p12`, `radialNorm_p12`, `eventuallyRadial_p12`)
  and orthogonal projection `projHL`.
* `AFF_GE_2_2`, `MEASURABLE_ROGERS`, `CONVEX_RCONE_GE`, `FINITE_PERMUTE_3/4`,
  `DIHV_SYM`, `RCONE_GT_SUBSET_RCONE_GE`, `MCELL_EXPLICIT`.
* Closedness of Rogers simplices, radial cones, and polyhedral `affGe` cones
  (`CLOSED_ROGERS`, `CLOSED_RCONE_GE`, `SEGMENT_INTER_CBALL_LEMMA`,
  `BARV_IMP_HL_1_POS_LT`, `p12_isClosed_affGe_pair_pair`).
-/

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Reconstructed radial annotations (defining file absent from export) -/

/-- HOL `radial r x C` (reconstruction; see file header). -/
def radial_p12 (r : ℝ) (x : V3) (C : Set V3) : Prop :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∃ u : V3, r ≤ dist u x ∧ dist u x ≤ r + ε ∧ u ∉ C

/-- HOL `radial_norm r x C` (reconstruction; see file header). -/
def radialNorm_p12 (r : ℝ) (x : V3) (C : Set V3) : Prop :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∃ u : V3, dist u x ∈ Icc r (r + ε) ∧ u ∉ C

/-- HOL `eventually_radial x C` (reconstruction; see file header). -/
def eventuallyRadial_p12 (x : V3) (C : Set V3) : Prop := ∃ r, radial_p12 r x C

/-! ## Helper kit -/

/-- HOL `projection e x` reconstruction (see file header). -/
def projHL (e x : V3) : V3 := projection x e

/-- `convex hull {a, b} = segment ℝ a b`. -/
theorem p12_hull_pair (a b : V3) : convexHull ℝ {a, b} = segment ℝ a b :=
  convexHull_pair a b

private theorem p12_mem_affGe_of_mem {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ s ∪ t) : v ∈ affGe s t := by
  have hvF : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr hv
  refine ⟨fun p => if p = v then 1 else 0, hfin, ?_,
    fun p _ => by change 0 ≤ (if p = v then (1 : ℝ) else 0); split_ifs <;> norm_num, ?_⟩
  · change v = ∑ p ∈ hfin.toFinset, (if p = v then (1 : ℝ) else 0) • p
    rw [Finset.sum_eq_single v (fun _ _ h => by simp [h]) (fun h => absurd hvF h)]
    simp
  · change (∑ p ∈ hfin.toFinset, (if p = v then (1 : ℝ) else 0)) = 1
    simp [hvF]

/-- A vertex of `s` lies in `affGe s t` (finite `s ∪ t`). -/
theorem p12_mem_affGe_vertex {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ s) : v ∈ affGe s t :=
  p12_mem_affGe_of_mem hfin (Set.mem_union_left _ hv)

/-- A vertex of `t` lies in `affGe s t` (finite `s ∪ t`). -/
theorem p12_mem_affGe_vertex_t {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ t) : v ∈ affGe s t :=
  p12_mem_affGe_of_mem hfin (Set.mem_union_right _ hv)

/-- `affGe s t` is convex for finite `s ∪ t`. -/
theorem p12_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
    Convex ℝ (affGe s t) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨f1, _, hx1, hx2, hx3⟩ := hx
  obtain ⟨f2, _, hy1, hy2, hy3⟩ := hy
  refine ⟨fun p => a * f1 p + b * f2 p, hfin, ?_,
    fun p hp => add_nonneg (mul_nonneg ha (hx2 p hp)) (mul_nonneg hb (hy2 p hp)), ?_⟩
  · change a • x + b • y = ∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q) • q
    simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hx1, hy1]
  · change (∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx3, hy3]
    linarith

/-! ## marchal2.hl:57 AFF_GE_2_2 -/

private theorem p12_sum_pair {M : Type*} [AddCommMonoid M] (a b : V3) (g : V3 → M) :
    ∑ p ∈ ({a, b} : Finset V3), g p = g a + if a = b then 0 else g b := by
  by_cases h : a = b
  · subst h; simp
  · rw [Finset.sum_pair h, ite_eq_right h]

/-- HOL `AFF_GE_2_2` (marchal2.hl:57): explicit weight characterization of
`aff_ge {x,v} {w,z}` under disjointness of the two pairs. -/
theorem AFF_GE_2_2 (x v w z : V3) (hdis : Disjoint ({x, v} : Set V3) ({w, z} : Set V3)) :
    affGe {x, v} {w, z} =
      {y : V3 | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t3 ∧ 0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • v + t3 • w + t4 • z} := by
  have hfinUV : (({x, v} : Set V3) ∪ {w, z}).Finite := by simp
  have hFdis : Disjoint ({x, v} : Finset V3) ({w, z} : Finset V3) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact Set.disjoint_left.1 hdis (by simpa using ha) (by simpa using hb)
  have hF_eq : ∀ hfin : (({x, v} : Set V3) ∪ {w, z}).Finite,
      hfin.toFinset = ({x, v} : Finset V3) ∪ ({w, z} : Finset V3) := fun hfin => by
    ext a; simp; tauto
  ext y
  simp only [affGe, Affsign, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hfin, hy, hneg, hsum⟩
    refine ⟨f x, if x = v then 0 else f v, f w, if w = z then 0 else f z,
      hneg w (by simp), by by_cases h : w = z <;> simp [h, hneg z (by simp)], ?_, ?_⟩
    · rw [hF_eq hfin, Finset.sum_union hFdis, p12_sum_pair, p12_sum_pair] at hsum
      linarith
    · rw [hy, hF_eq hfin, Finset.sum_union hFdis, p12_sum_pair, p12_sum_pair]
      split_ifs <;> simp [add_assoc]
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, htsum, hty⟩
    refine ⟨fun p => (if p = x then t1 else 0) + (if p = v then t2 else 0) +
        (if p = w then t3 else 0) + (if p = z then t4 else 0), hfinUV, ?_, ?_, ?_⟩
    · have hterm : ∀ (a : V3) (c : ℝ), a ∈ hfinUV.toFinset →
          ∑ p ∈ hfinUV.toFinset, (if p = a then c else 0) • p = c • a := fun a c ha => by
        rw [Finset.sum_eq_single a (fun _ _ h => by simp [h]) (fun h => absurd ha h)]
        simp
      change y = ∑ p ∈ hfinUV.toFinset, _
      simp_rw [add_smul, Finset.sum_add_distrib]
      rw [hterm x t1 (by simp), hterm v t2 (by simp), hterm w t3 (by simp), hterm z t4 (by simp), hty]
    · intro p hp
      have hnx : p ≠ x := fun h => Set.disjoint_left.1 hdis (h ▸ by simp) hp
      have hnv : p ≠ v := fun h => Set.disjoint_left.1 hdis (h ▸ by simp) hp
      simp only [hnx, hnv, ite_false, zero_add]
      exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    · change (∑ p ∈ hfinUV.toFinset, _) = 1
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hfinUV.mem_toFinset,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, ite_true]
      exact htsum

/-! ## marchal2.hl:68 MEASURABLE_ROGERS -/

private theorem p12_rogers_finite (V : Set V3) (ul : List V3) :
    (omegaListN V ul '' {j : ℕ | j < ul.length}).Finite :=
  ((Set.finite_lt_nat ul.length).image _).subset fun _ h => h

/-- HOL `MEASURABLE_ROGERS` (marchal2.hl:68). -/
theorem MEASURABLE_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    MeasurableSet (rogers V ul) :=
  ((p12_rogers_finite V ul).isCompact_convexHull ℝ).isClosed.measurableSet

/-! ## marchal2.hl:90 CONVEX_RCONE_GE -/

/-- HOL `CONVEX_RCONE_GE` (marchal2.hl:90). -/
theorem CONVEX_RCONE_GE (a : V3) (b : V3) (r : ℝ) (hr : 0 ≤ r) :
    Convex ℝ (rconeGe a b r) := by
  intro x hx y hy u v hu hv huv
  simp only [rconeGe, Set.mem_ofPred_eq] at hx hy ⊢
  have hsub : u • x + v • y - a = u • (x - a) + v • (y - a) := by
    have h1 : a = u • a + v • a := by rw [← add_smul, huv, one_smul]
    conv_lhs => rw [h1]
    rw [smul_sub, smul_sub]; abel
  have hdist : dist (u • x + v • y) a ≤ u * dist x a + v * dist y a := by
    rw [dist_eq_norm, hsub]
    calc ‖u • (x - a) + v • (y - a)‖ ≤ ‖u • (x - a)‖ + ‖v • (y - a)‖ := norm_add_le _ _
      _ = u * dist x a + v * dist y a := by
          simp [norm_smul, Real.norm_eq_abs, dist_eq_norm, abs_of_nonneg hu, abs_of_nonneg hv]
  have hdot : (u • x + v • y - a) ⬝ᵥ (b - a) =
      u * ((x - a) ⬝ᵥ (b - a)) + v * ((y - a) ⬝ᵥ (b - a)) := by
    rw [← inner_eq_dot, hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_eq_dot, inner_eq_dot]
  have h1 : u * (dist x a * dist b a * r) ≤ u * ((x - a) ⬝ᵥ (b - a)) :=
    mul_le_mul_of_nonneg_left hx hu
  have h2 : v * (dist y a * dist b a * r) ≤ v * ((y - a) ⬝ᵥ (b - a)) :=
    mul_le_mul_of_nonneg_left hy hv
  have h3 : dist (u • x + v • y) a * (dist b a * r) ≤
      (u * dist x a + v * dist y a) * (dist b a * r) :=
    mul_le_mul_of_nonneg_right hdist (mul_nonneg dist_nonneg hr)
  linarith

/-! ## marchal2.hl:163 / :166 FINITE_PERMUTE_3 / FINITE_PERMUTE_4 -/

private theorem p12_finite_permute (n : ℕ) :
    Set.Finite {p : Equiv.Perm ℕ | ∀ j : ℕ, n ≤ j → p j = j} := by
  have hlt : ∀ (p : {p : Equiv.Perm ℕ | ∀ j, n ≤ j → p j = j}) (i : Fin n), p.1 i < n := fun p i => by
    by_contra h
    have := p.1.injective (p.2 (p.1 i) (Nat.le_of_not_lt h)).symm
    omega
  refine Finite.of_injective (f := fun p (i : Fin n) => (⟨p.1 i, hlt p i⟩ : Fin n)) ?_
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h
  refine Subtype.ext (Equiv.ext fun j => ?_)
  by_cases hj : j < n
  · exact congrArg Fin.val (congrFun h ⟨j, hj⟩)
  · exact (hp j (Nat.le_of_not_lt hj)).trans (hq j (Nat.le_of_not_lt hj)).symm

/-- HOL `FINITE_PERMUTE_3` (marchal2.hl:163). -/
theorem FINITE_PERMUTE_3 :
    Set.Finite {p : Equiv.Perm ℕ | ∀ j : ℕ, 3 ≤ j → p j = j} :=
  p12_finite_permute 3

/-- HOL `FINITE_PERMUTE_4` (marchal2.hl:166). -/
theorem FINITE_PERMUTE_4 :
    Set.Finite {p : Equiv.Perm ℕ | ∀ j : ℕ, 4 ≤ j → p j = j} :=
  p12_finite_permute 4

/-! ## marchal2.hl:194 DIHV_SYM -/

/-- HOL `DIHV_SYM` (marchal2.hl:194): `dihV x y z t = dihV y x z t`. -/
theorem DIHV_SYM (x y z t : V3) : dihV x y z t = dihV y x z t := by
  simp only [dihV]
  congr 1 <;> (ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, dotProduct,
    Fin.sum_univ_three]; ring)

/-! ## marchal2.hl:255 RCONE_GT_SUBSET_RCONE_GE -/

/-- HOL `RCONE_GT_SUBSET_RCONE_GE` (marchal2.hl:255). -/
theorem RCONE_GT_SUBSET_RCONE_GE (z w : V3) (h : ℝ) :
    rconeGt z w h ⊆ rconeGe z w h := fun _ hx =>
  le_of_lt (show dist _ z * dist w z * h < _ from hx)

/-! ## marchal2.hl:262 MCELL_EXPLICIT -/

/-- HOL `MCELL_EXPLICIT` (marchal2.hl:262): the `mcell` dispatch on `i`. -/
theorem MCELL_EXPLICIT (k : ℕ) (V : Set V3) (ul : List V3) :
    mcell 0 V ul = mcell0 V ul ∧
    mcell 1 V ul = mcell1 V ul ∧
    mcell 2 V ul = mcell2 V ul ∧
    mcell 3 V ul = mcell3 V ul ∧
    (4 ≤ k → mcell k V ul = mcell4 V ul) :=
  ⟨rfl, rfl, rfl, rfl, fun hk => by
    rw [mcell, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]⟩

/-! ## marchal2.hl:291 / :306 EVENTUALLY_RADIAL_* -/

/-- HOL `EVENTUALLY_RADIAL_EMPTY` (marchal2.hl:291). -/
theorem EVENTUALLY_RADIAL_EMPTY (v : V3) : eventuallyRadial_p12 v ∅ :=
  ⟨0, le_rfl, fun ε hε => ⟨v, by simp, by simpa using hε.le, by simp⟩⟩

/-- HOL `EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET` (marchal2.hl:306). -/
theorem EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET (v : V3) (S : Set V3) (hS : v ∉ S)
    (hc : IsClosed S) : eventuallyRadial_p12 v S := by
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hc.isOpen_compl v hS
  refine ⟨0, le_rfl, fun ε hε => ?_⟩
  have hpos : 0 ≤ min e ε / 2 := by positivity
  set u := v + (min e ε / 2) • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hdist : dist u v = min e ε / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    simp
  refine ⟨u, dist_nonneg, by linarith [min_le_right e ε], fun hu => ?_⟩
  exact hsub (Metric.mem_ball.mpr (by linarith [min_le_left e ε])) hu

/-! ## marchal2.hl:349–487 Closedness & `BARV_IMP_HL_1_POS_LT` -/

/-- HOL `CLOSED_CONVEX_HULL_FINITE` (marchal2.hl:349). -/
theorem CLOSED_CONVEX_HULL_FINITE (s : Set V3) (hs : s.Finite) :
    IsClosed (convexHull ℝ s) :=
  (hs.isCompact_convexHull ℝ).isClosed

/-- HOL `CLOSED_ROGERS` (marchal2.hl:355). -/
theorem CLOSED_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    IsClosed (rogers V ul) :=
  ((p12_rogers_finite V ul).isCompact_convexHull ℝ).isClosed

/-- The point-set of a list is finite. -/
theorem p12_setOfList_finite (l : List V3) : (setOfList l).Finite := by
  rw [show setOfList l = (l.toFinset : Set V3) by ext a; simp [setOfList]]
  exact l.toFinset.finite_toSet

/-- HOL `CLOSED_SET_OF_LIST_KY_LEMMA_1` (marchal2.hl:376). -/
theorem CLOSED_SET_OF_LIST_KY_LEMMA_1 (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    IsClosed (convexHull ℝ (setOfList (truncateSimplex 2 ul) ∪ {mxi V ul})) :=
  (((p12_setOfList_finite _).union (Set.finite_singleton _)).isCompact_convexHull ℝ).isClosed

/-- HOL `CLOSED_SET_OF_LIST_KY_LEMMA_2` (marchal2.hl:396). -/
theorem CLOSED_SET_OF_LIST_KY_LEMMA_2 (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    IsClosed (convexHull ℝ (setOfList ul)) :=
  ((p12_setOfList_finite ul).isCompact_convexHull ℝ).isClosed

/-- HOL `CLOSED_RCONE_GE` (marchal2.hl:413). -/
theorem CLOSED_RCONE_GE (v0 v1 : V3) (a : ℝ) (_ha : 0 < a) : IsClosed (rconeGe v0 v1 a) := by
  have hc1 : Continuous fun x : V3 => dist x v0 * dist v1 v0 * a := by fun_prop
  have hc2 : Continuous fun x : V3 => (x - v0) ⬝ᵥ (v1 - v0) := by fun_prop
  exact isClosed_le hc1 hc2

/-- HOL `SEGMENT_INTER_CBALL_LEMMA` (marchal2.hl:2481). -/
theorem SEGMENT_INTER_CBALL_LEMMA (x : V3) (r : ℝ) (a b : V3)
    (h1 : dist x a ≤ r) (h2 : r ≤ dist x b) :
    ∃ c : V3, c ∈ segment ℝ a b ∧ dist x c = r := by
  have hcont : ContinuousOn (fun t : ℝ => dist x (AffineMap.lineMap a b t)) (uIcc (0 : ℝ) 1) :=
    (Continuous.dist continuous_const AffineMap.lineMap_continuous).continuousOn
  have key : r ∈ uIcc (dist x (AffineMap.lineMap a b (0 : ℝ)))
      (dist x (AffineMap.lineMap a b (1 : ℝ))) := by
    simpa [AffineMap.lineMap_apply] using mem_uIcc_of_le h1 h2
  obtain ⟨t, ht, hval⟩ := intermediate_value_uIcc hcont key
  exact ⟨AffineMap.lineMap a b t,
    lineMap_mem_segment ℝ a b (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht), hval⟩

/-- HOL `BARV_IMP_HL_1_POS_LT` (marchal2.hl:487). -/
theorem BARV_IMP_HL_1_POS_LT (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    0 < hl (truncateSimplex 1 ul) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hbar1 : barV V 1 [u0, u1] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 _ hb (by omega)
  have hne : u0 ≠ u1 := by
    have haff := MHFTTZN1 V [u0, u1] 1 _hp hbar1
    intro he
    rw [he, show setOfList [u1, u1] = ({u1} : Set V3) by ext x; simp [setOfList],
      affDim_singleton] at haff
    omega
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, HL_EQ_DIST0 V 1 [u0, u1] _hp hbar1,
    show setOfList [u0, u1] = {u0, u1} by ext x; simp [setOfList], CIRCUMCENTER_2]
  change 0 < dist (midpoint ℝ u0 u1) u0
  rw [dist_midpoint_left, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_pos (by norm_num) (dist_pos.mpr hne)

/-! ### Closure kit for the `CLOSED_MCELL` `k = 2` wedge `affGe` -/

section
open scoped Pointwise

private theorem p12_orthant_span_mem {a b x y t : ℝ}
    (hx : 0 ≤ x - t * a) (hy : 0 ≤ y - t * b) :
    (x, y) ∈ (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
      (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) :=
  ⟨(x - t * a, y - t * b), ⟨hx, hy⟩, t • (a, b),
    Submodule.mem_span_singleton.2 ⟨t, rfl⟩, by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] <;> ring⟩

/-- The closed plane orthant stays closed after adding any line. -/
private theorem p12_closed_orthant_add_line (a b : ℝ) :
    IsClosed (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
      (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) := by
  wlog ha : 0 ≤ a generalizing a b
  · have hneg : Submodule.span ℝ {(-a, -b)} = Submodule.span ℝ {(a, b)} := by
      rw [show (-a, -b) = (-1 : ℝ) • (a, b) by ext <;> simp]
      exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num)) _
    rw [← hneg]
    exact this (-a) (-b) (by linarith)
  rcases eq_or_lt_of_le ha with rfl | hap
  · by_cases hb : b = 0
    · subst hb
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))) =
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq]
        refine ⟨?_, fun h => p12_orthant_span_mem (t := 0) (by simpa using h.1) (by simpa using h.2)⟩
        rintro ⟨p, hp, _, hq, hxy⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hq
        have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
        simp at h1 h2; exact ⟨h1 ▸ hp.1, h2 ▸ hp.2⟩
      rw [hset]
      exact (isClosed_Ici.preimage continuous_fst).inter (isClosed_Ici.preimage continuous_snd)
    · have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {((0 : ℝ), b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.1} := by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq]
        refine ⟨?_, fun hx => p12_orthant_span_mem (t := y / b) (by simpa)
          (by rw [div_mul_cancel₀ _ hb, sub_self])⟩
        rintro ⟨p, hp, _, hq, hxy⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hq
        have h1 := congrArg Prod.fst hxy; simp at h1; exact h1 ▸ hp.1
      rw [hset]; exact isClosed_Ici.preimage continuous_fst
  · rcases lt_trichotomy b 0 with hbn | rfl | hbp
    · have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ -b * q.1 + a * q.2} := by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, _, hq, hxy⟩
          obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hq
          have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] at h1 h2
          rw [← h1, ← h2]
          nlinarith
        · intro hxy
          refine p12_orthant_span_mem (t := y / b) ?_ (by rw [div_mul_cancel₀ _ hbn.ne, sub_self])
          rw [show x - y / b * a = (b * x - a * y) / b by field_simp [hbn.ne]]
          exact div_nonneg_of_nonpos (by linarith) hbn.le
      rw [hset]
      exact isClosed_Ici.preimage
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    · have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, (0 : ℝ))} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.2} := by
        ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq]
        refine ⟨?_, fun hy => p12_orthant_span_mem (t := x / a)
          (by rw [div_mul_cancel₀ _ hap.ne', sub_self]) (by simpa)⟩
        rintro ⟨p, hp, _, hq, hxy⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hq
        have h2 := congrArg Prod.snd hxy; simp at h2; exact h2 ▸ hp.2
      rw [hset]; exact isClosed_Ici.preimage continuous_snd
    · have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = Set.univ := by
        ext ⟨x, y⟩; simp only [Set.mem_univ, iff_true]
        refine p12_orthant_span_mem (t := min (x / a) (y / b)) ?_ ?_
        · have := mul_le_mul_of_nonneg_right (min_le_left (x / a) (y / b)) hap.le
          rw [div_mul_cancel₀ _ hap.ne'] at this; linarith
        · have := mul_le_mul_of_nonneg_right (min_le_right (x / a) (y / b)) hbp.le
          rw [div_mul_cancel₀ _ hbp.ne'] at this; linarith
      rw [hset]; exact isClosed_univ

private theorem p12_closed_slab_add_subspace (T : Submodule ℝ (ℝ × ℝ × ℝ)) :
    IsClosed (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
      (T : Set (ℝ × ℝ × ℝ))) := by
  let π₀ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun r => (r.2.1, r.2.2), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  set W := Submodule.map π₀ T
  have hbase : (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
      (T : Set (ℝ × ℝ × ℝ))) =
      π₀ ⁻¹' (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) + (W : Set (ℝ × ℝ))) := by
    ext z; simp only [Set.mem_add, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨k, hk, t, ht, rfl⟩
      exact ⟨(k.2.1, k.2.2), hk, π₀ t, ⟨t, ht, rfl⟩, map_add π₀ k t⟩
    · rintro ⟨p, hp, _, ⟨t, ht, rfl⟩, hzp⟩
      exact ⟨(z.1 - t.1, (p.1, p.2)), hp, t, ht,
        Prod.ext (sub_add_cancel _ _) (Prod.ext (congrArg Prod.fst hzp) (congrArg Prod.snd hzp))⟩
  rw [hbase]
  refine IsClosed.preimage π₀.continuous_of_finiteDimensional ?_
  rcases eq_or_ne W ⊥ with hbot | hne
  · rw [hbot, show (⊥ : Submodule ℝ (ℝ × ℝ)) = Submodule.span ℝ {((0 : ℝ), (0 : ℝ))} by
      ext x; simp [Submodule.mem_span_singleton, Prod.ext_iff, eq_comm]]
    exact p12_closed_orthant_add_line 0 0
  · rcases eq_or_ne W ⊤ with htop | hne2
    · rw [htop]
      have htop' : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          ((⊤ : Submodule ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))) = Set.univ :=
        Set.eq_univ_of_forall fun z => ⟨0, ⟨le_rfl, le_rfl⟩, z, Submodule.mem_top, zero_add z⟩
      rw [htop']; exact isClosed_univ
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hspan : W = Submodule.span ℝ {v} := by
        have hle : Submodule.span ℝ {v} ≤ W := Submodule.span_le.2 (Set.singleton_subset_iff.2 hvW)
        refine le_antisymm ?_ hle
        by_contra hcon
        have hlt : Submodule.span ℝ {v} < W := lt_of_le_of_ne hle fun e => hcon (e.symm ▸ le_rfl)
        have hf1 : Module.finrank ℝ ↥(Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
        have hf2 := Submodule.finrank_lt_finrank_of_lt hlt
        have hf3 : Module.finrank ℝ ↥W ≤ Module.finrank ℝ (ℝ × ℝ) := Submodule.finrank_le W
        have hf4 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
        exact hne2 (Submodule.eq_top_of_finrank_eq (by omega))
      rw [hspan]
      exact p12_closed_orthant_add_line v.1 v.2

private def p12_affGeLin (a b c d : V3) : (ℝ × ℝ × ℝ) →ₗ[ℝ] V3 where
  toFun r := r.1 • (b - a) + r.2.1 • (c - a) + r.2.2 • (d - a)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' _ _ := by simp [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]

private theorem p12_Ψ_image_closed (a b c d : V3) :
    IsClosed ((p12_affGeLin a b c d) ''
      ({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ))) := by
  set Ψ := p12_affGeLin a b c d
  have hKcl := p12_closed_slab_add_subspace (LinearMap.ker Ψ)
  have hGcl : IsClosed ((LinearMap.range Ψ : Submodule ℝ V3) : Set V3) :=
    Submodule.isClosed_of_finiteDimensional _
  refine IsSeqClosed.isClosed fun x y hxy hx => ?_
  choose z hz using fun n => (Set.mem_image _ _ _).1 (hxy n)
  have hxmem : ∀ n, x n ∈ (LinearMap.range Ψ : Submodule ℝ V3) := fun n => ⟨z n, (hz n).2⟩
  have hy : y ∈ (LinearMap.range Ψ : Submodule ℝ V3) := hGcl.isSeqClosed hxmem hx
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective Ψ.rangeRestrict
    (LinearMap.range_rangeRestrict Ψ)
  have hσkey : ∀ w : LinearMap.range Ψ, Ψ (σ w) = w.1 := fun w =>
    congrArg Subtype.val (LinearMap.congr_fun hσ w)
  have hsub : ∀ n, σ ⟨x n, hxmem n⟩ ∈
      (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
        (LinearMap.ker Ψ : Set _)) := fun n =>
    ⟨z n, (hz n).1, σ ⟨x n, hxmem n⟩ - z n,
      by simp [LinearMap.mem_ker, hσkey, (hz n).2], by abel⟩
  have hlim : Filter.Tendsto (fun n => σ ⟨x n, hxmem n⟩) Filter.atTop (nhds (σ ⟨y, hy⟩)) :=
    (σ.continuous_of_finiteDimensional.tendsto _).comp (tendsto_subtype_rng.2 hx)
  obtain ⟨k, hk, t, ht, heq⟩ := hKcl.isSeqClosed hsub hlim
  refine ⟨k, hk, ?_⟩
  have h1 : Ψ (σ ⟨y, hy⟩) = Ψ (k + t) := congrArg Ψ heq.symm
  rw [hσkey, map_add, LinearMap.mem_ker.1 ht, add_zero] at h1
  exact h1.symm

theorem p12_isClosed_affGe_pair_pair {a b c d : V3}
    (hdis : Disjoint ({a, b} : Set V3) ({c, d} : Set V3)) :
    IsClosed (affGe {a, b} {c, d}) := by
  have hrep : affGe {a, b} {c, d} =
      (a + ·) '' ((p12_affGeLin a b c d) ''
        ({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ))) := by
    rw [AFF_GE_2_2 a b c d hdis]
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t1, t2, t3, t4, ht3, ht4, hsum, rfl⟩
      refine ⟨p12_affGeLin a b c d (t2, t3, t4), ⟨(t2, t3, t4), ⟨ht3, ht4⟩, rfl⟩, ?_⟩
      rw [show t1 = 1 - t2 - t3 - t4 by linarith]
      change a + (t2 • (b - a) + t3 • (c - a) + t4 • (d - a)) = _
      module
    · rintro ⟨_, ⟨r, ⟨hr1, hr2⟩, rfl⟩, rfl⟩
      refine ⟨1 - r.1 - r.2.1 - r.2.2, r.1, r.2.1, r.2.2, hr1, hr2, by ring, ?_⟩
      change a + (r.1 • (b - a) + r.2.1 • (c - a) + r.2.2 • (d - a)) = _
      module
  rw [hrep]
  exact (Homeomorph.addLeft a).isClosed_image.2 (p12_Ψ_image_closed a b c d)

/-! ### Scratch 2: disjointness + the two kit theorems -/

theorem p12_sqrt2_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem p12_barV_head_tail_ne {V : Set V3} {u0 u1 u2 u3 : V3}
    (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) : u0 ≠ u1 := by
  have hbar1 : barV V 1 [u0, u1] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 _ hb (by norm_num)
  have haff := MHFTTZN1 V [u0, u1] 1 hp hbar1
  intro he
  rw [he, show setOfList [u1, u1] = ({u1} : Set V3) by ext x; simp [setOfList],
    affDim_singleton] at haff
  omega

end

end Kepler.Text
end
