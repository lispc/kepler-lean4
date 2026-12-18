module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Packing.Rogers.ProjectionAngles
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Rogers Simplices: Circumcenter Projections and `XNHPWAB` (`Rogers.hl`, Part 2)

Port of Flyspeck `packing/Rogers.hl` (`BARV_AFFINE_INDEPENDENT` through
`AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

private theorem p7_truncate_initial {ul : List V3} {i : ℕ} (hlen : i + 1 ≤ ul.length) :
    initialSublist (truncateSimplex i ul) ul :=
  (Classical.epsilon_spec (p := fun vl : List V3 => vl.length = i + 1 ∧ initialSublist vl ul)
    ⟨ul.take (i + 1), by rw [List.length_take]; omega,
      ⟨ul.drop (i + 1), (List.take_append_drop (i + 1) ul).symm⟩⟩).2

theorem BARV_AFFINE_INDEPENDENT (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hb : barV V k ul) : ¬ affineDependent ((ul.toFinset : Set V3)) := by
  have hlen : ul.length = k + 1 := hb.1
  have hle : Nat.card (ul.toFinset : Set V3) ≤ ul.length := by
    rw [Nat.card_eq_card_toFinset]; simpa using List.toFinset_card_le ul
  have hdim := MHFTTZN1 V ul k hV hb
  exact p6_affdep_of_dim _ ul.toFinset.finite_toSet (by omega)

theorem BARV_IMP_LENGTH_EQ_CARD (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hb : barV V k ul) :
    ul.length = k + 1 ∧ Nat.card ((ul.toFinset : Set V3)) = k + 1 := by
  refine ⟨hb.1, ?_⟩
  have hlen : ul.length = k + 1 := hb.1
  have hfin := ul.toFinset.finite_toSet
  have := hfin.fintype
  have hne : (ul.toFinset : Set V3) ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨hdV ul, HD_IN_SET_OF_LIST ul (by omega)⟩
  have hpos : 0 < Nat.card ((ul.toFinset : Set V3)) :=
    Nat.card_pos_iff.mpr ⟨⟨hdV ul, HD_IN_SET_OF_LIST ul (by omega)⟩, hfin⟩
  have hle : Nat.card (ul.toFinset : Set V3) ≤ ul.length := by
    rw [Nat.card_eq_card_toFinset]; simpa using List.toFinset_card_le ul
  have h4 := (affineIndependent_iff_finrank_vectorSpan_eq ℝ (Subtype.val : ↥((ul.toFinset : Set V3)) → V3)
    (show Fintype.card ↥((ul.toFinset : Set V3)) = Nat.card ((ul.toFinset : Set V3)) - 1 + 1 by
      rw [← Nat.card_eq_fintype_card]; omega)).mp
    (not_not.mp (BARV_AFFINE_INDEPENDENT V ul k hV hb))
  rw [Subtype.range_val] at h4
  have haffdim := affDim_ne_empty hne
  have hdimk := MHFTTZN1 V ul k hV hb
  omega

theorem AFFINE_HULL_PROJECTION_EXISTS (S : Set V3) (p : V3) (hne : S ≠ ∅) :
    ∃ x n : V3, p = x + n ∧ x ∈ (affineSpan ℝ S : Set V3) ∧
      ∀ v ∈ S, ∀ w ∈ S, (v - w) ⬝ᵥ n = 0 := by
  obtain ⟨z, hz⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hzK : z ∈ (affineSpan ℝ S : Set V3) := mem_affineSpan ℝ hz
  obtain ⟨d, hdD, n, hnD, hdec⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := (affineSpan ℝ S).direction) (p - z)
  refine ⟨z + d, n, by rw [add_assoc, ← hdec]; abel,
    add_comm z d ▸ AffineSubspace.vadd_mem_of_mem_direction hdD hzK, fun v hv w hw => ?_⟩
  rw [← inner_eq_dot, real_inner_comm]
  exact (Submodule.mem_orthogonal' _ _).mp hnD _
    (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hv) (mem_affineSpan ℝ hw))

theorem AFFINE_HULL_PROJECTION_DIST_EQ (S : Set V3) (p v w x n : V3)
    (hv : v ∈ S) (hw : w ∈ S) (hdist : dist p v = dist p w) (hpxn : p = x + n)
    (hn : ∀ u ∈ S, ∀ z ∈ S, (u - z) ⬝ᵥ n = 0) : dist x v = dist x w := by
  have hinn : inner ℝ (p - v) n = inner ℝ (p - w) n := by
    have h0 : inner ℝ (v - w) n = 0 := by rw [inner_eq_dot]; exact hn v hv w hw
    have : inner ℝ ((p - v) - (p - w)) n = -inner ℝ (v - w) n := by
      rw [show (p - v) - (p - w) = -(v - w) by abel, inner_neg_left]
    rw [inner_sub_left] at this; linarith
  have s2 : ‖x - v‖ ^ 2 = ‖x - w‖ ^ 2 := by
    rw [show x - v = (p - v) - n by rw [hpxn]; abel,
      show x - w = (p - w) - n by rw [hpxn]; abel,
      norm_sub_sq_real (p - v) n, norm_sub_sq_real (p - w) n, hinn,
      ← dist_eq_norm, ← dist_eq_norm, hdist]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (x - v), norm_nonneg (x - w)]

theorem ORTHOGONAL_TO_AFFINE_HULL_EQ (S : Set V3) (n : V3) :
    (∀ v ∈ S, ∀ w ∈ S, (v - w) ⬝ᵥ n = 0) ↔
      ∀ v ∈ (affineSpan ℝ S : Set V3), ∀ w ∈ (affineSpan ℝ S : Set V3),
        (v - w) ⬝ᵥ n = 0 := by
  refine ⟨fun h v hv w hw => ?_, fun h v hv w hw => h v (mem_affineSpan ℝ hv) w (mem_affineSpan ℝ hw)⟩
  set U := (Submodule.span ℝ ({n} : Set V3)).orthogonal
  have hsp : vectorSpan ℝ S ≤ U := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only; rw [vsub_eq_sub]
    change a - b ∈ (Submodule.span ℝ ({n} : Set V3)).orthogonal
    rw [Submodule.mem_orthogonal']
    rintro _ hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_right, real_inner_comm, inner_eq_dot, dotProduct_comm, h a ha b hb, mul_zero]
  have h2 : (v - w : V3) ∈ vectorSpan ℝ S := by
    rw [← direction_affineSpan]; exact AffineSubspace.vsub_mem_direction hv hw
  rw [← inner_eq_dot]
  exact (Submodule.mem_orthogonal' _ _).mp (hsp h2) n (Submodule.subset_span rfl)

theorem AFFINE_HULL_PROJECTION_DIST_LE (S : Set V3) (p v x n : V3)
    (hv : v ∈ S) (hpxn : p = x + n) (hx : x ∈ (affineSpan ℝ S : Set V3))
    (hn : ∀ u ∈ S, ∀ z ∈ S, (u - z) ⬝ᵥ n = 0) : dist x v ≤ dist p v := by
  have horth := (ORTHOGONAL_TO_AFFINE_HULL_EQ S n).mp hn x hx v (mem_affineSpan ℝ hv)
  rw [dist_eq_norm, dist_eq_norm, show p - v = (x - v) + n by rw [hpxn]; abel]
  have hsq : ‖x - v‖ ^ 2 ≤ ‖(x - v) + n‖ ^ 2 := by
    rw [norm_add_sq_real, inner_eq_dot, horth]; nlinarith [sq_nonneg ‖n‖]
  nlinarith [norm_nonneg (x - v), norm_nonneg ((x - v) + n)]

private theorem p7_hind_subset (s t : Set V3) (hind : ¬ affineDependent s)
    (hts : t ⊆ s) : ¬ affineDependent t := by
  rw [affineDependent, not_not]
  rcases Set.eq_empty_or_nonempty t with rfl | ⟨w₀, hw₀t⟩
  · have : Subsingleton ↥(∅ : Set V3) := ⟨fun a _ => absurd a.2 (Set.notMem_empty _)⟩
    exact affineIndependent_of_subsingleton ℝ _
  · have hlsi := (affineIndependent_iff_linearIndependent_vsub ℝ (Subtype.val : ↥s → V3)
      ⟨w₀, hts hw₀t⟩).mp (not_not.mp hind)
    refine (affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨w₀, hw₀t⟩).mpr ?_
    exact hlsi.comp (f := fun i : {x : ↥t // x ≠ ⟨w₀, hw₀t⟩} =>
      (⟨⟨(i : V3), hts i.1.2⟩, fun h => i.2 (Subtype.ext (Subtype.mk.inj h))⟩ :
        {y : ↥s // y ≠ ⟨w₀, hts hw₀t⟩}))
      fun _ _ hab => Subtype.ext (Subtype.ext (by simpa using hab))

theorem AFFINE_HULL_CIRCUMCENTER_PROJECTION (s t : Set V3)
    (hind : ¬ affineDependent s) (hts : t ⊆ s) (hne : t ≠ ∅) :
    ∃ n : V3, circumcenter s = circumcenter t + n ∧
      ∀ v ∈ t, ∀ w ∈ t, (v - w) ⬝ᵥ n = 0 := by
  obtain ⟨x, n, hdec, hx, hn⟩ := AFFINE_HULL_PROJECTION_EXISTS t (circumcenter s) hne
  have horth := (ORTHOGONAL_TO_AFFINE_HULL_EQ t n).mp hn
  have hsq : ∀ w ∈ t, dist x w ^ 2 = radV s ^ 2 - ‖n‖ ^ 2 := fun w hw => by
    rw [OAPVION2 s hind w (hts hw), dist_eq_norm, dist_eq_norm,
      show circumcenter s - w = (x - w) + n by rw [hdec]; abel,
      norm_add_sq_real, inner_eq_dot, horth x hx w (mem_affineSpan ℝ hw)]
    ring
  obtain ⟨w₀, hw₀⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hxct : x = circumcenter t := OAPVION3 t (p7_hind_subset s t hind hts) x hx
    ⟨dist x w₀, fun w hw => by
      have := (hsq w hw).trans (hsq w₀ hw₀).symm
      nlinarith [dist_nonneg (x := x) (y := w), dist_nonneg (x := x) (y := w₀)]⟩
  exact ⟨n, hxct ▸ hdec, hn⟩

theorem AFFINE_HULL_RADV (s t : Set V3) (hind : ¬ affineDependent s)
    (hts : t ⊆ s) (hne : t ≠ ∅) :
    radV s ^ 2 = radV t ^ 2 + dist (circumcenter t) (circumcenter s) ^ 2 ∧
      0 ≤ radV s ∧ 0 ≤ radV t := by
  obtain ⟨n, hdec, hn⟩ := AFFINE_HULL_CIRCUMCENTER_PROJECTION s t hind hts hne
  have hind_t := p7_hind_subset s t hind hts
  have hct : circumcenter t ∈ (affineSpan ℝ t : Set V3) := OAPVION1 t hne hind_t
  obtain ⟨w₀, hw₀⟩ := Set.ne_empty_iff_nonempty.mp hne
  have h1 : radV s = dist (circumcenter s) w₀ := OAPVION2 s hind w₀ (hts hw₀)
  have h2 : radV t = dist (circumcenter t) w₀ := OAPVION2 t hind_t w₀ hw₀
  have h3 : dist (circumcenter s) w₀ ^ 2 = dist (circumcenter t) w₀ ^ 2 + ‖n‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show circumcenter s - w₀ = (circumcenter t - w₀) + n by rw [hdec]; abel,
      norm_add_sq_real, inner_eq_dot,
      (ORTHOGONAL_TO_AFFINE_HULL_EQ t n).mp hn _ hct w₀ (mem_affineSpan ℝ hw₀)]
    ring
  have h4 : ‖n‖ = dist (circumcenter t) (circumcenter s) := by
    rw [dist_eq_norm, show circumcenter t - circumcenter s = -n by rw [hdec]; abel, norm_neg]
  exact ⟨by rw [h1, h2, h3, h4], h1 ▸ dist_nonneg, h2 ▸ dist_nonneg⟩

theorem RADV_MONO (s t : Set V3) (hind : ¬ affineDependent s) (hts : t ⊆ s)
    (hne : t ≠ ∅) : radV t ≤ radV s := by
  obtain ⟨hsq, hs0, ht0⟩ := AFFINE_HULL_RADV s t hind hts hne
  nlinarith [sq_nonneg (dist (circumcenter t) (circumcenter s))]

theorem HL_PROPERTIES (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) :
    ∀ w ∈ (ul.toFinset : Set V3), dist (circumcenter ((ul.toFinset : Set V3))) w = hl ul :=
  fun w hw => (OAPVION2_concl ((ul.toFinset : Set V3)) (BARV_AFFINE_INDEPENDENT V ul k hV hb) w hw).symm

theorem BARV_CIRCUMCENTER_EXISTS (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hb : barV V k ul) :
    circumcenter ((ul.toFinset : Set V3)) ∈ (affineSpan ℝ ((ul.toFinset : Set V3)) : Set V3) :=
  OAPVION1_concl ((ul.toFinset : Set V3))
    (Set.ne_empty_iff_nonempty.mpr ⟨hdV ul, HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega)⟩)
    (BARV_AFFINE_INDEPENDENT V ul k hV hb)

theorem HL_EQ_DIST0 (V : Set V3) (k : ℕ) (ul : List V3) (hV : Packing V)
    (hb : barV V k ul) : hl ul = dist (circumcenter ((ul.toFinset : Set V3))) (hdV ul) :=
  (HL_PROPERTIES V ul k hV hb (hdV ul) (HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega))).symm

theorem BARV_CIRCUMCENTER_PROJECTION (V : Set V3) (ul : List V3) (k i : ℕ)
    (hV : Packing V) (hb : barV V k ul) (hik : i ≤ k) :
    ∃ n : V3, circumcenter ((ul.toFinset : Set V3))
        = circumcenter (((truncateSimplex i ul).toFinset : Set V3)) + n ∧
      ∀ v ∈ ((truncateSimplex i ul).toFinset : Set V3), ∀ w ∈ ((truncateSimplex i ul).toFinset : Set V3),
        (v - w) ⬝ᵥ n = 0 := by
  have hlen : i + 1 ≤ ul.length := by rw [hb.1]; omega
  exact AFFINE_HULL_CIRCUMCENTER_PROJECTION ((ul.toFinset : Set V3)) (((truncateSimplex i ul).toFinset : Set V3))
    (BARV_AFFINE_INDEPENDENT V ul k hV hb)
    (SET_OF_LIST_INITIAL_SUBLIST_SUBSET (p7_truncate_initial hlen))
    (Set.ne_empty_iff_nonempty.mpr ⟨hdV (truncateSimplex i ul),
      HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX i ul hlen]; omega)⟩)

theorem HL_DECREASE (V : Set V3) (ul : List V3) (k i : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hik : i ≤ k) : hl (truncateSimplex i ul) ≤ hl ul := by
  have hlen : i + 1 ≤ ul.length := by rw [hb.1]; omega
  exact RADV_MONO ((ul.toFinset : Set V3)) (((truncateSimplex i ul).toFinset : Set V3))
    (BARV_AFFINE_INDEPENDENT V ul k hV hb)
    (SET_OF_LIST_INITIAL_SUBLIST_SUBSET (p7_truncate_initial hlen))
    (Set.ne_empty_iff_nonempty.mpr ⟨hdV (truncateSimplex i ul),
      HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX i ul hlen]; omega)⟩)

private theorem p7_closest_point_exists (K : Set V3) (x : V3)
    (hne : K.Nonempty) (hc : IsClosed K) (hcv : Convex ℝ K) :
    closestPoint K x ∈ K ∧ ∀ z ∈ K, dist x (closestPoint K x) ≤ dist x z := by
  obtain ⟨v, hvK, hnorm⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hcv x
  have hstep : ∀ w : {y // y ∈ K}, ‖x - v‖ ≤ ‖x - (w : V3)‖ := fun w =>
    hnorm ▸ ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ w
  exact Classical.epsilon_spec (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z)
    ⟨v, hvK, fun z hz => by rw [dist_eq_norm, dist_eq_norm]; exact hstep ⟨z, hz⟩⟩

private theorem p7_closest_point_unique (K : Set V3) (x p : V3)
    (hcv : Convex ℝ K) (hpK : p ∈ K) (hp : ∀ z ∈ K, dist x p ≤ dist x z) :
    closestPoint K x = p := by
  have hbd : BddBelow (Set.range fun w : {z // z ∈ K} => ‖x - (w : V3)‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
  have : Nonempty {z // z ∈ K} := ⟨⟨p, hpK⟩⟩
  have hspec : ∀ y : V3, y ∈ K → (∀ z ∈ K, dist x y ≤ dist x z) → y = p := fun y hyK hy => by
    have hch1 := (norm_eq_iInf_iff_real_inner_le_zero hcv hyK).mp
      (le_antisymm (le_ciInf fun w => by simpa [dist_eq_norm] using hy w w.2) (ciInf_le hbd ⟨y, hyK⟩))
    have hch2 := (norm_eq_iInf_iff_real_inner_le_zero hcv hpK).mp
      (le_antisymm (le_ciInf fun w => by simpa [dist_eq_norm] using hp w w.2) (ciInf_le hbd ⟨p, hpK⟩))
    have h1 : inner ℝ (x - y) (p - y) ≤ 0 := hch1 p hpK
    have h2 : inner ℝ (x - p) (y - p) ≤ 0 := hch2 y hyK
    have h3 : inner ℝ (p - y) (p - y) = inner ℝ (x - y) (p - y) + inner ℝ (x - p) (y - p) := by
      rw [show (y - p : V3) = -(p - y) by abel, inner_neg_right, ← sub_eq_add_neg,
        ← inner_sub_left, show (x - y) - (x - p) = p - y by abel]
    have h0 : inner ℝ (p - y) (p - y) = 0 := le_antisymm (by linarith) real_inner_self_nonneg
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
  show (Classical.epsilon fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z) = p
  rw [show (fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z) = (fun y => y = p) from
    funext fun y => propext ⟨fun h => hspec y h.1 h.2, fun h => h ▸ ⟨hpK, hp⟩⟩]
  exact Classical.epsilon_singleton p

private theorem p7_proj_dist_lt_affine (S : Set V3) (p v x n : V3)
    (hv : v ∈ (affineSpan ℝ S : Set V3)) (hp : ¬ p ∈ (affineSpan ℝ S : Set V3))
    (hpxn : p = x + n) (hx : x ∈ (affineSpan ℝ S : Set V3))
    (hn : ∀ u ∈ S, ∀ z ∈ S, (u - z) ⬝ᵥ n = 0) : dist x v < dist p v := by
  have horth := (ORTHOGONAL_TO_AFFINE_HULL_EQ S n).mp hn x hx v hv
  have hn0 : n ≠ 0 := fun h0 => hp (by rwa [hpxn, h0, add_zero])
  have hsq : ‖x - v‖ ^ 2 < ‖(x - v) + n‖ ^ 2 := by
    rw [norm_add_sq_real, inner_eq_dot, horth]
    nlinarith [norm_pos_iff.mpr hn0]
  rw [dist_eq_norm, dist_eq_norm, show p - v = (x - v) + n by rw [hpxn]; abel]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem XNHPWAB1 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    omegaList V ul = circumcenter ((ul.toFinset : Set V3)) := by
  induction k generalizing ul with
  | zero =>
    have h1 : ul = [hdV ul] := LENGTH_1_LEMMA ul hb.1
    have hset : (ul.toFinset : Set V3) = {hdV ul} := by
      rw [h1]; simp [hdV]
    have hw : omegaList V ul = hdV ul := by
      show omegaListN V ul (ul.length - 1) = hdV ul
      rw [hb.1]; rfl
    rw [hw, hset, CIRCUMCENTER_1]
  | succ k ih =>
    have hlenU : ul.length = k + 1 + 1 := hb.1
    have hvb := TRUNCATE_SIMPLEX_BARV V k (k + 1) ul hb (by omega)
    have hihr := ih (truncateSimplex k ul) hvb
      (lt_of_le_of_lt (HL_DECREASE V ul (k + 1) k hV hb (by omega)) hl2)
    have hp0 : circumcenter (((truncateSimplex k ul).toFinset : Set V3)) ∈ (affineSpan ℝ ((ul.toFinset : Set V3)) : Set V3) :=
      affineSpan_mono ℝ (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul k (by omega))
        (BARV_CIRCUMCENTER_EXISTS V (truncateSimplex k ul) k hV hvb)
    have hvne := Set.ne_empty_iff_nonempty.mp (BARV_IMP_VORONOI_LIST_NOT_EMPTY V ul (k + 1) hb)
    set A : Set V3 := (affineSpan ℝ (voronoiList V ul) : Set V3)
    obtain ⟨p, hpA, hpclose⟩ : ∃ q ∈ A, ∀ z ∈ A,
        dist (circumcenter (((truncateSimplex k ul).toFinset : Set V3))) q ≤
          dist (circumcenter (((truncateSimplex k ul).toFinset : Set V3))) z :=
      ⟨closestPoint A _, p7_closest_point_exists A _ ⟨hvne.some, mem_affineSpan ℝ hvne.some_mem⟩
        (AffineSubspace.isClosed_of_finiteDimensional _) (AffineSubspace.convex _)⟩
    have hhdmem : hdV ul ∈ (ul.toFinset : Set V3) := HD_IN_SET_OF_LIST ul (by omega)
    have hpspan : p ∈ (affineSpan ℝ ((ul.toFinset : Set V3)) : Set V3) := by
      by_contra hcontra
      obtain ⟨x, n, hpxn, hx, horth⟩ := AFFINE_HULL_PROJECTION_EXISTS ((ul.toFinset : Set V3)) p
        (Set.ne_empty_iff_nonempty.mpr ⟨hdV ul, hhdmem⟩)
      have hlt2 := p7_proj_dist_lt_affine ((ul.toFinset : Set V3)) p
        (circumcenter (((truncateSimplex k ul).toFinset : Set V3))) x n hp0 hcontra hpxn hx horth
      have hxA : x ∈ A := (MHFTTZN2 V ul (k + 1) hV hb x).mpr fun u hu =>
        (AFFINE_HULL_PROJECTION_DIST_EQ ((ul.toFinset : Set V3)) p u (hdV ul) x n hu hhdmem
          ((MHFTTZN2 V ul (k + 1) hV hb p).mp hpA u hu).symm hpxn horth).symm
      rw [dist_comm x, dist_comm p] at hlt2
      exact absurd hlt2 (not_lt.mpr (hpclose x hxA))
    have hc : p = circumcenter ((ul.toFinset : Set V3)) :=
      Set.mem_singleton_iff.mp (MHFTTZN3 V ul (k + 1) hV hb ▸ ⟨hpA, hpspan⟩)
    have hpvl : p ∈ voronoiList V ul := by
      rw [hc]
      refine Set.mem_sInter.mpr ?_
      rintro _ ⟨v, hv, rfl⟩ w hw
      by_cases hwS : w ∈ (ul.toFinset : Set V3)
      · rw [HL_PROPERTIES V ul (k + 1) hV hb v hv, HL_PROPERTIES V ul (k + 1) hV hb w hwS]
      · rw [dist_comm _ v, dist_comm _ w]
        exact le_of_lt (XYOFCGX V ((ul.toFinset : Set V3)) (circumcenter ((ul.toFinset : Set V3))) hV
          (BARV_SUBSET V (k + 1) ul hb) (BARV_AFFINE_INDEPENDENT V ul (k + 1) hV hb) rfl hl2
          v w hv ⟨hw, hwS⟩)
    have htrunc : truncateSimplex (k + 1) ul = ul :=
      ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST (k + 1) ul ul).mpr ⟨⟨[], by simp⟩, hb.1⟩).1
    have hfinal : omegaList V ul = p := by
      show omegaListN V ul (ul.length - 1) = p
      rw [show ul.length - 1 = k + 1 by omega, omegaListN, htrunc,
        ← OMEGA_LIST_LEMMA V ul k (by omega), hihr]
      exact p7_closest_point_unique (voronoiList V ul) _ p (CONVEX_VORONOI_LIST V ul) hpvl
        fun z hz => hpclose z (subset_affineSpan ℝ _ hz)
    rw [hfinal, hc]

private theorem p7_sum_dot_left {ι : Type*} (s : Finset ι) (f : ι → V3) (c : V3) :
    ((∑ j ∈ s, f j : V3)) ⬝ᵥ c = ∑ j ∈ s, (f j ⬝ᵥ c) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, WithLp.ofLp_add, add_dotProduct, ih]

theorem AFFINE_HULL_PROJECTION_SEPARATES (S : Set V3) (p : V3) (hfin : S.Finite)
    (hp : p ∈ (affineSpan ℝ S : Set V3)) (hnc : ¬ p ∈ convexHull ℝ S) :
    ∃ u ∈ S, ∀ x n : V3, p = x + n → x ∈ (affineSpan ℝ (S \ {u}) : Set V3) →
      (∀ v ∈ S \ {u}, ∀ w ∈ S \ {u}, (v - w) ⬝ᵥ n = 0) →
        (p - x) ⬝ᵥ (u - x) ≤ 0 := by
  have _ := hfin
  rw [← Subtype.range_val (s := S)] at hp
  obtain ⟨s, w, hwsum, hpw⟩ :=
    (mem_affineSpan_iff_eq_affineCombination (k := ℝ) (V := V3) (P := V3)
      (p := (Subtype.val : S → V3))).mp hp
  have hpc : ∑ j ∈ s, w j • (j : V3) = p :=
    (s.affineCombination_eq_linear_combination (Subtype.val : S → V3) w hwsum).symm.trans hpw.symm
  have hall : ∃ j ∈ s, w j < 0 := by
    by_contra hcon; push Not at hcon
    have hcm := s.centerMass_mem_convexHull hcon (by rw [hwsum]; positivity) fun j _ => j.2
    rw [s.centerMass_eq_of_sum_1 _ hwsum, hpc] at hcm
    exact hnc hcm
  obtain ⟨i, his, hwi⟩ := hall
  refine ⟨(i : V3), i.2, fun x n hpxn hxspan horth => ?_⟩
  have hsubn : n = p - x := by rw [hpxn]; abel
  have hsum : ∑ j ∈ s, w j • ((j : V3) - x) = n := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hpc, hwsum, one_smul, hsubn]
  have hdot : n ⬝ᵥ n = ∑ j ∈ s, w j * (((j : V3) - x) ⬝ᵥ n) := by
    rw [← hsum, p7_sum_dot_left]
    exact Finset.sum_congr rfl fun j _ => smul_dotProduct (w j) _ _
  have hsingle : ∑ j ∈ s, w j * (((j : V3) - x) ⬝ᵥ n) = w i * (((i : V3) - x) ⬝ᵥ n) :=
    Finset.sum_eq_single_of_mem i his fun j _ hjne => by
      have hjS : (j : V3) ∈ S \ {(i : V3)} := ⟨j.2, fun h => hjne (Subtype.ext h)⟩
      rw [(ORTHOGONAL_TO_AFFINE_HULL_EQ (S \ {(i : V3)}) n).mp horth (j : V3)
        (mem_affineSpan ℝ hjS) x hxspan, mul_zero]
  rw [hsingle] at hdot
  have hnn : 0 ≤ n ⬝ᵥ n := by rw [← norm_sq_eq_dot n]; exact sq_nonneg _
  rw [← hsubn, dotProduct_comm]
  by_contra hpos; push Not at hpos
  have hpos' : 0 < ((i : V3) - x) ⬝ᵥ n := by simpa using hpos
  linarith [mul_neg_of_neg_of_pos hwi hpos']

theorem XNHPWAB2 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    omegaList V ul ∈ convexHull ℝ ((ul.toFinset : Set V3)) := by
  by_cases hmem : omegaList V ul ∈ convexHull ℝ ((ul.toFinset : Set V3))
  · exact hmem
  · have hc := XNHPWAB1 V ul k hV hb hl2
    have hind := BARV_AFFINE_INDEPENDENT V ul k hV hb
    have hSV := BARV_SUBSET V k ul hb
    obtain ⟨u, huS, husep⟩ := AFFINE_HULL_PROJECTION_SEPARATES ((ul.toFinset : Set V3))
      (omegaList V ul) ul.toFinset.finite_toSet
      (hc ▸ BARV_CIRCUMCENTER_EXISTS V ul k hV hb) hmem
    by_cases hdel : (ul.toFinset : Set V3) \ {u} = ∅
    · have hSu : (ul.toFinset : Set V3) = {u} := Set.Subset.antisymm
        (fun x hx => by
          by_contra hne
          have hxx : x ∈ (ul.toFinset : Set V3) \ {u} := ⟨hx, hne⟩
          rw [hdel] at hxx; exact hxx)
        (Set.singleton_subset_iff.mpr huS)
      exact absurd (by rw [hc, hSu, CIRCUMCENTER_1, convexHull_singleton]; exact rfl) hmem
    · have hind_t := p7_hind_subset ((ul.toFinset : Set V3)) ((ul.toFinset : Set V3) \ {u}) hind Set.sdiff_subset
      obtain ⟨n0, hdec, hn0⟩ := AFFINE_HULL_CIRCUMCENTER_PROJECTION ((ul.toFinset : Set V3))
        ((ul.toFinset : Set V3) \ {u}) hind Set.sdiff_subset hdel
      obtain ⟨v, hvdel⟩ := Set.ne_empty_iff_nonempty.mp hdel
      set p0 := circumcenter ((ul.toFinset : Set V3) \ {u})
      have hp0mem : p0 ∈ (affineSpan ℝ ((ul.toFinset : Set V3) \ {u}) : Set V3) :=
        OAPVION1 ((ul.toFinset : Set V3) \ {u}) hdel hind_t
      have hpe : omegaList V ul = p0 + n0 := hc.trans hdec
      have hA : dist (omegaList V ul) v ^ 2 = dist p0 v ^ 2 + ‖n0‖ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, show omegaList V ul - v = (p0 - v) + n0 by rw [hpe]; abel,
          norm_add_sq_real, inner_eq_dot,
          (ORTHOGONAL_TO_AFFINE_HULL_EQ _ n0).mp hn0 p0 hp0mem v (mem_affineSpan ℝ hvdel)]
        ring
      have hB : dist (omegaList V ul) u ^ 2 = dist p0 u ^ 2 + ‖n0‖ ^ 2 + 2 * ((p0 - u) ⬝ᵥ n0) := by
        rw [dist_eq_norm, dist_eq_norm, show omegaList V ul - u = (p0 - u) + n0 by rw [hpe]; abel,
          norm_add_sq_real, inner_eq_dot]
        ring
      have hpu2 : dist (omegaList V ul) u ^ 2 = dist (omegaList V ul) v ^ 2 :=
        congrArg (· ^ 2) (by rw [hc, ← OAPVION2_concl _ hind u huS, ← OAPVION2_concl _ hind v hvdel.1])
      have hcross : 0 ≤ (p0 - u) ⬝ᵥ n0 := by
        have hsep := husep p0 n0 hpe hp0mem hn0
        rw [show omegaList V ul - p0 = n0 by rw [hpe]; abel, ← WithLp.ofLp_sub,
          ← inner_eq_dot, real_inner_comm] at hsep
        rw [← inner_eq_dot, show (p0 - u : V3) = -(u - p0) by abel, inner_neg_left]
        linarith
      have hxy := XYOFCGX V ((ul.toFinset : Set V3) \ {u}) p0 hV (Set.sdiff_subset.trans hSV) hind_t rfl
        (lt_of_le_of_lt (RADV_MONO _ _ hind Set.sdiff_subset hdel) hl2)
        v u hvdel ⟨hSV huS, fun h => h.2 rfl⟩
      rw [dist_comm u p0, dist_comm v p0] at hxy
      nlinarith [dist_nonneg (x := p0) (y := u), dist_nonneg (x := p0) (y := v)]

theorem XNHPWAB4 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    ∀ i j : ℕ, i < j → j ≤ k →
      hl (truncateSimplex i ul) < hl (truncateSimplex j ul) := by
  intro i j hij hjk
  have hblen : ul.length = k + 1 := hb.1
  have hbj := TRUNCATE_SIMPLEX_BARV V j k ul hb hjk
  have hbi := TRUNCATE_SIMPLEX_BARV V i k ul hb (by omega)
  have hsub : ((truncateSimplex i ul).toFinset : Set V3) ⊆ ((truncateSimplex j ul).toFinset : Set V3) := by
    rw [← TRUNCATE_TRUNCATE_SIMPLEX ul i j hij.le (by omega)]
    exact SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET (truncateSimplex j ul) i (by rw [hbj.1]; omega)
  have hyne : ((truncateSimplex i ul).toFinset : Set V3) ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨hdV _, HD_IN_SET_OF_LIST _ (by rw [hbi.1]; omega)⟩
  have hinx := BARV_AFFINE_INDEPENDENT V (truncateSimplex j ul) j hV hbj
  have hiny := BARV_AFFINE_INDEPENDENT V (truncateSimplex i ul) i hV hbi
  obtain ⟨v, hvx, hvy⟩ : ∃ v ∈ ((truncateSimplex j ul).toFinset : Set V3),
      v ∉ ((truncateSimplex i ul).toFinset : Set V3) := by
    by_contra hcon; push Not at hcon
    have h1 := MHFTTZN1 V (truncateSimplex j ul) j hV hbj
    have h2 := MHFTTZN1 V (truncateSimplex i ul) i hV hbi
    rw [Set.Subset.antisymm hcon hsub] at h1; omega
  by_cases hd0 : dist (circumcenter (((truncateSimplex i ul).toFinset : Set V3)))
      (circumcenter (((truncateSimplex j ul).toFinset : Set V3))) = 0
  · have hcxy := dist_eq_zero.mp hd0
    have hxy := XYOFCGX V (((truncateSimplex i ul).toFinset : Set V3))
      (circumcenter (((truncateSimplex i ul).toFinset : Set V3))) hV
      (BARV_SUBSET V i _ hbi) hiny rfl
      (lt_of_le_of_lt (HL_DECREASE V ul k i hV hb (by omega)) hl2)
      (hdV (truncateSimplex i ul)) v (HD_IN_SET_OF_LIST _ (by rw [hbi.1]; omega))
      ⟨BARV_SUBSET V j _ hbj hvx, hvy⟩
    show radV (((truncateSimplex i ul).toFinset : Set V3)) < radV (((truncateSimplex j ul).toFinset : Set V3))
    rw [OAPVION2_concl _ hiny _ (HD_IN_SET_OF_LIST _ (by rw [hbi.1]; omega)),
      OAPVION2_concl _ hinx _ hvx, ← hcxy, dist_comm _ (hdV _), dist_comm _ v]
    exact hxy
  · obtain ⟨hsq, hs0, ht0⟩ := AFFINE_HULL_RADV (((truncateSimplex j ul).toFinset : Set V3))
      (((truncateSimplex i ul).toFinset : Set V3)) hinx hsub hyne
    have hpos : 0 < dist (circumcenter (((truncateSimplex i ul).toFinset : Set V3)))
        (circumcenter (((truncateSimplex j ul).toFinset : Set V3))) :=
      lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    show radV (((truncateSimplex i ul).toFinset : Set V3)) < radV (((truncateSimplex j ul).toFinset : Set V3))
    nlinarith

theorem OMEGA_LIST_N_IN_CONVEX_HULL (V : Set V3) (ul : List V3) (k i : ℕ)
    (hV : Packing V) (hb : barV V k ul) (hik : i ≤ k)
    (hl2 : hl ul < Real.sqrt 2) :
    omegaListN V ul i ∈ convexHull ℝ ((ul.toFinset : Set V3)) := by
  have hblen : ul.length = k + 1 := hb.1
  rw [← OMEGA_LIST_LEMMA V ul i (by omega)]
  exact convexHull_mono (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul i (by omega))
    (XNHPWAB2 V (truncateSimplex i ul) i hV (TRUNCATE_SIMPLEX_BARV V i k ul hb hik)
      (lt_of_le_of_lt (HL_DECREASE V ul k i hV hb hik) hl2))

theorem WAUFCHE1 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) : hl ul ≤ dist (omegaList V ul) (hdV ul) := by
  have hdVmem := HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega)
  have hind := BARV_AFFINE_INDEPENDENT V ul k hV hb
  obtain ⟨x, n, hp, hx, hn⟩ := AFFINE_HULL_PROJECTION_EXISTS ((ul.toFinset : Set V3))
    (omegaList V ul) (Set.ne_empty_iff_nonempty.mpr ⟨hdV ul, hdVmem⟩)
  have homem := OMEGA_LIST_IN_VORONOI_LIST V ul k hb
  have hxc : x = circumcenter ((ul.toFinset : Set V3)) :=
    OAPVION3_concl ((ul.toFinset : Set V3)) hind x hx ⟨dist x (hdV ul), fun v hv =>
      AFFINE_HULL_PROJECTION_DIST_EQ ((ul.toFinset : Set V3)) (omegaList V ul) v (hdV ul) x n hv hdVmem
        (le_antisymm
          ((homem _ ⟨v, hv, rfl⟩) _ (BARV_SUBSET V k ul hb hdVmem))
          ((homem _ ⟨hdV ul, hdVmem, rfl⟩) _ (BARV_SUBSET V k ul hb hv))) hp hn⟩
  show radV ((ul.toFinset : Set V3)) ≤ dist (omegaList V ul) (hdV ul)
  rw [OAPVION2_concl ((ul.toFinset : Set V3)) hind (hdV ul) hdVmem, ← hxc]
  exact AFFINE_HULL_PROJECTION_DIST_LE ((ul.toFinset : Set V3)) (omegaList V ul) (hdV ul) x n hdVmem hp hx hn

theorem WAUFCHE2 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    hl ul = dist (omegaList V ul) (hdV ul) := by
  rw [HL_EQ_DIST0 V k ul hV hb, XNHPWAB1 V ul k hV hb hl2]

theorem CIRCUMCENTER_IN_VORONOI_SET (V S : Set V3) (hV : Packing V)
    (hSV : S ⊆ V) (hind : ¬ affineDependent S) (hr : radV S < Real.sqrt 2) :
    circumcenter S ∈ voronoiSet V S := by
  refine Set.mem_sInter.mpr ?_
  rintro _ ⟨w, hwS, rfl⟩ w' hw'
  by_cases hmem : w' ∈ S
  · rw [← OAPVION2_concl S hind w hwS, ← OAPVION2_concl S hind w' hmem]
  · rw [dist_comm _ w, dist_comm _ w']
    exact le_of_lt (XYOFCGX V S (circumcenter S) hV hSV hind rfl hr w w' hwS ⟨hw', hmem⟩)

theorem NEIGHBORHOOD_lemma (V S : Set V3) (p : V3) (hV : Packing V)
    (hSV : S ⊆ V)
    (hgap : ∀ u ∈ S, ∀ v ∈ V \ S, dist v p > dist u p) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball p r, ∀ u ∈ S, ∀ v ∈ V \ S,
      dist v x > dist u x := by
  by_cases hSE : S = ∅
  · exact ⟨1, one_pos, fun _ _ _ hu => absurd hu (hSE ▸ Set.notMem_empty _)⟩
  by_cases hVE : V \ S = ∅
  · exact ⟨1, one_pos, fun _ _ _ _ _ hv => absurd hv (hVE ▸ Set.notMem_empty _)⟩
  obtain ⟨u0, hu0⟩ := Set.ne_empty_iff_nonempty.mp hSE
  obtain ⟨v0, hv0⟩ := Set.ne_empty_iff_nonempty.mp hVE
  have hR : ∀ u ∈ S, dist u p < dist v0 p := fun u hu => hgap u hu v0 hv0
  set W : Set V3 := (V \ S) ∩ Metric.ball p (dist v0 p + 2)
  have hSfin : S.Finite := (KIUMVTC p (dist v0 p) V hV).subset fun u hu =>
    ⟨hSV hu, Metric.mem_ball.mpr (hR u hu)⟩
  have hWfin : W.Finite := (KIUMVTC p (dist v0 p + 2) V hV).subset fun _ hz => ⟨hz.1.1, hz.2⟩
  have hPW : (S ×ˢ W).Finite := hSfin.prod hWfin
  have hmem0 : (u0, v0) ∈ S ×ˢ W := ⟨hu0, hv0, Metric.mem_ball.mpr (by linarith)⟩
  set f : V3 × V3 → ℝ := fun z => dist z.2 p - dist z.1 p
  set gaps : Finset ℝ := hPW.toFinset.image f
  have hgne : gaps.Nonempty := ⟨f (u0, v0), Finset.mem_image_of_mem f (hPW.mem_toFinset.mpr hmem0)⟩
  set d : ℝ := gaps.min' hgne
  obtain ⟨w, hwU, hdw⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgne)
  have hwP := hPW.mem_toFinset.mp hwU
  have hdpos : 0 < d := by linarith [hgap w.1 hwP.1 w.2 hwP.2.1]
  refine ⟨min (d / 2) (1 / 2), lt_min (by linarith) (by norm_num), fun x hx u hu v hv => ?_⟩
  have hxp : dist x p < min (d / 2) (1 / 2) := Metric.mem_ball.mp hx
  have hxd : dist x p < d / 2 := lt_of_lt_of_le hxp (min_le_left _ _)
  have hxh : dist x p < 1 / 2 := lt_of_lt_of_le hxp (min_le_right _ _)
  have h1 := dist_triangle v x p
  have h2 := dist_triangle u p x
  rw [dist_comm p x] at h2
  by_cases hvin : v ∈ W
  · have hd' : d ≤ dist v p - dist u p :=
      Finset.min'_le gaps (f (u, v)) (Finset.mem_image_of_mem f (hPW.mem_toFinset.mpr ⟨hu, hvin⟩))
    linarith
  · have hfar : dist v0 p + 2 ≤ dist v p :=
      le_of_not_gt fun h => hvin ⟨hv, Metric.mem_ball.mpr h⟩
    linarith [hR u hu]

theorem SUBSPACES_INTER_BALL_EQ_IMP_EQ (s t : Set V3) (r : ℝ)
    (hs : ∃ K : Submodule ℝ V3, (K : Set V3) = s)
    (ht : ∃ K : Submodule ℝ V3, (K : Set V3) = t)
    (hr : 0 < r) (heq : s ∩ Metric.ball 0 r = t ∩ Metric.ball 0 r) :
    s = t := by
  obtain ⟨Ks, rfl⟩ := hs
  obtain ⟨Kt, rfl⟩ := ht
  have key : ∀ K₁ K₂ : Submodule ℝ V3,
      (K₁ : Set V3) ∩ Metric.ball 0 r = (K₂ : Set V3) ∩ Metric.ball 0 r →
      (K₁ : Set V3) ⊆ K₂ := fun K₁ K₂ h' v hv => by
    rcases eq_or_ne v 0 with rfl | h0
    · exact K₂.zero_mem
    · set c := r / (‖v‖ + 1)
      have hcpos : 0 < c := div_pos hr (by positivity)
      have hmem : c • v ∈ (K₁ : Set V3) ∩ Metric.ball 0 r := ⟨K₁.smul_mem c hv, by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos,
          div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith⟩
      have h3 : c • v ∈ K₂ := (h' ▸ hmem).1
      simpa [inv_smul_smul₀ hcpos.ne'] using K₂.smul_mem c⁻¹ h3
  exact Set.Subset.antisymm (key Ks Kt heq) (key Kt Ks heq.symm)

theorem AFFINES_INTER_BALL_EQ_IMP_EQ (s t : Set V3) (x : V3) (r : ℝ)
    (hs : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = s)
    (ht : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = t)
    (hr : 0 < r) (heq : s ∩ Metric.ball x r = t ∩ Metric.ball x r)
    (hx : x ∈ s) : s = t := by
  have hxt : x ∈ t := ((Set.ext_iff.mp heq x).mp ⟨hx, Metric.mem_ball_self hr⟩).1
  obtain ⟨Ks, rfl⟩ := hs
  obtain ⟨Kt, rfl⟩ := ht
  have shift : ∀ K : AffineSubspace ℝ V3, x ∈ K →
      ∃ L : Submodule ℝ V3, (L : Set V3) = (· - x) '' (K : Set V3) := fun K hxK =>
    ⟨K.direction, Set.ext fun q =>
      ⟨fun hq => ⟨q + x, AffineSubspace.vadd_mem_of_mem_direction hq hxK, by simp⟩,
       fun ⟨p, hp, hq⟩ => hq ▸ AffineSubspace.vsub_mem_direction hp hxK⟩⟩
  have hsubspace := SUBSPACES_INTER_BALL_EQ_IMP_EQ
    ((· - x) '' (Ks : Set V3)) ((· - x) '' (Kt : Set V3)) r
    (shift Ks hx) (shift Kt hxt) hr (Set.ext fun q => by
      simp only [Set.mem_inter_iff, Set.mem_image, Metric.mem_ball, dist_zero_right]
      constructor <;> rintro ⟨⟨p, hp, rfl⟩, hqb⟩
      · exact ⟨⟨p, ((Set.ext_iff.mp heq p).mp ⟨hp, by simpa [dist_eq_norm] using hqb⟩).1, rfl⟩, hqb⟩
      · exact ⟨⟨p, ((Set.ext_iff.mp heq p).mpr ⟨hp, by simpa [dist_eq_norm] using hqb⟩).1, rfl⟩, hqb⟩)
  exact Set.image_injective.mpr (fun _ _ h => sub_left_inj.mp h) hsubspace

theorem VORONOI_LIST_EQ_INTERS_BIS (V : Set V3) (ul : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) (h1 : 1 ≤ ul.length) :
    voronoiList V ul =
      voronoiClosed V (hdV ul) ∩ ⋂₀ {bis (hdV ul) u | u ∈ (ul.toFinset : Set V3)} := by
  have hhd_mem := HD_IN_SET_OF_LIST ul h1
  ext x
  refine ⟨fun hx => ?_, fun ⟨hx1, hxI⟩ => ?_⟩
  · have hA : x ∈ voronoiClosed V (hdV ul) := Set.mem_sInter.mp hx _ ⟨hdV ul, hhd_mem, rfl⟩
    refine ⟨hA, Set.mem_sInter.mpr ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact le_antisymm (hA u (hsub hu)) ((Set.mem_sInter.mp hx _ ⟨u, hu, rfl⟩) (hdV ul) (hsub hhd_mem))
  · refine Set.mem_sInter.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ w hw
    have hC : dist x (hdV ul) = dist x u := Set.mem_sInter.mp hxI _ ⟨u, hu, rfl⟩
    exact hC ▸ hx1 w hw

theorem AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS (V : Set V3) (ul : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) :
    (affineSpan ℝ (voronoiList V ul) : Set V3) ⊆
      ⋂₀ {bis (hdV ul) u | u ∈ (ul.toFinset : Set V3)} := by
  cases ul with
  | nil => intro z _ T hT; exact absurd hT (by simp)
  | cons a t =>
    rw [VORONOI_LIST_EQ_INTERS_BIS V (a :: t) hsub (Nat.succ_pos _)]
    intro z hz
    refine Set.mem_sInter.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨K, hK⟩ := AFFINE_BIS (hdV (a :: t)) u
    exact hK ▸ (affineSpan_le.mpr fun _ hw => hK.symm ▸ Set.mem_sInter.mp hw.2 _ ⟨u, hu, rfl⟩) hz

end Kepler.Text
