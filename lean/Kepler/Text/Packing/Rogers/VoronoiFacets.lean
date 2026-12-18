module

public import Kepler.Text.Packing.PackDefs.PolytopeGltvhum
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Fan.Polytope
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Set.Operations
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Rogers Simplices: Bisector Faces, Voronoi Facets, and `GLTVHUM` (`Rogers.hl`, Part 1A)
-/

namespace Kepler.Text

open Kepler.Geom Set Classical EuclideanGeometry

/-! ## Rogers.hl:35-521 — faces of the bisector halfspace -/

theorem BIS_FACE_OF_BIS_LE (u v : V3) : FaceOf (bis u v) (bisLe u v) := by
  refine ⟨fun x hx => le_of_eq hx, CONVEX_BIS u v, fun a b x ha hb hx hseg => ?_⟩
  rw [BIS_EQ_HYPERPLANE] at hx ⊢
  rw [BIS_LE_EQ_HALFSPACE] at ha hb
  obtain ⟨t1, t2, ht1, ht2, ht12, rfl⟩ := hseg
  simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at ha hb hx ⊢
  have hnn1 : 0 ≤ t1 * ((v ⬝ᵥ v - u ⬝ᵥ u) - 2 * ((v - u) ⬝ᵥ a)) := mul_nonneg ht1.le (by linarith)
  have hnn2 : 0 ≤ t2 * ((v ⬝ᵥ v - u ⬝ᵥ u) - 2 * ((v - u) ⬝ᵥ b)) := mul_nonneg ht2.le (by linarith)
  have hsum : t1 * ((v ⬝ᵥ v - u ⬝ᵥ u) - 2 * ((v - u) ⬝ᵥ a)) +
      t2 * ((v ⬝ᵥ v - u ⬝ᵥ u) - 2 * ((v - u) ⬝ᵥ b)) = 0 := by
    linear_combination ht12 * (v ⬝ᵥ v - u ⬝ᵥ u) - hx
  exact ⟨by nlinarith, by nlinarith⟩

private theorem barV_zero (V : Set V3) (hP : Packing V) (v : V3) (hv : v ∈ V) :
    barV V 0 [v] := by
  refine ⟨by simp, ?_⟩
  rintro wl ⟨⟨yl, heq⟩, hpos⟩
  have hyl : yl = [] := List.length_eq_zero_iff.mp (by
    have := congrArg List.length heq; simp at this; omega)
  subst hyl; simp only [List.append_nil] at heq; subst heq
  refine ⟨by simp, fun z hz => ?_, ?_⟩
  · have : z = v := by simpa using hz
    exact this ▸ hv
  rw [VORONOI_LIST_SING]
  have := AFF_DIM_VORONOI_CLOSED V v hP
  simp only [List.length_cons, List.length_nil]; omega

private theorem voronoiList_eq_inters_bis (V : Set V3) (ul : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) (h1 : 1 ≤ ul.length) :
    voronoiList V ul = voronoiClosed V (hdV ul) ∩ ⋂₀ {bis (hdV ul) u | u ∈ (ul.toFinset : Set V3)} := by
  have hhd_mem : hdV ul ∈ (ul.toFinset : Set V3) := by
    cases ul with
    | nil => simp at h1
    | cons a t => simp [hdV]
  ext x
  simp only [voronoiList, voronoiSet, Set.mem_inter_iff, Set.mem_sInter, Set.mem_ofPred_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hx
    have hA : x ∈ voronoiClosed V (hdV ul) := hx (hdV ul) hhd_mem
    exact ⟨hA, fun u hu => le_antisymm (hA u (hsub hu)) (hx u hu (hdV ul) (hsub hhd_mem))⟩
  · rintro ⟨hA, hB⟩ u hu w hw
    rw [← hB u hu]; exact hA w hw

theorem KHEJKCI_GEN (V : Set V3) (k r : ℕ) (ul vl : List V3)
    (hs : saturated V) (hP : Packing V) (hk : barV V k ul) (hr : barV V r vl)
    (hinit : initialSublist ul vl) :
    FaceOf (voronoiList V vl) (voronoiList V ul) := by
  have _ := hs; have _ := hP
  obtain ⟨h, t, rfl, -⟩ := BARV_CONS V k ul hk
  obtain ⟨yl, rfl⟩ := hinit
  have hsubU : ((h :: t).toFinset : Set V3) ⊆ V := BARV_SUBSET V k _ hk
  have hsubV : (((h :: t) ++ yl).toFinset : Set V3) ⊆ V := BARV_SUBSET V r _ hr
  rw [voronoiList_eq_inters_bis V (h :: t) hsubU (by simp),
    voronoiList_eq_inters_bis V ((h :: t) ++ yl) hsubV (by simp)]
  change FaceOf (voronoiClosed V h ∩ ⋂₀ {bis h u | u ∈ (((h :: t) ++ yl).toFinset : Set V3)})
    (voronoiClosed V h ∩ ⋂₀ {bis h u | u ∈ ((h :: t).toFinset : Set V3)})
  refine ⟨fun x ⟨hx1, hx2⟩ => ⟨hx1, Set.mem_sInter.2 fun _ ⟨u, hu, hT⟩ =>
      hT ▸ hx2 _ ⟨u, by
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.mem_append] at hu ⊢
        tauto, rfl⟩⟩,
    (CONVEX_VORONOI_CLOSED V h).inter
      (convex_sInter fun _ ⟨_, _, hT⟩ => hT ▸ CONVEX_BIS _ _),
    fun a b x ⟨ha1, _⟩ ⟨hb1, _⟩ ⟨_, hx2⟩ hseg => ?_⟩
  have hstep : ∀ u ∈ (((h :: t) ++ yl).toFinset : Set V3), a ∈ bis h u ∧ b ∈ bis h u := fun u hu =>
    (BIS_FACE_OF_BIS_LE h u).2.2 a b x (ha1 u (hsubV hu)) (hb1 u (hsubV hu))
      (hx2 _ ⟨u, hu, rfl⟩) hseg
  exact ⟨⟨ha1, Set.mem_sInter.2 fun _ ⟨u, hu, hT⟩ => hT ▸ (hstep u hu).1⟩,
    ⟨hb1, Set.mem_sInter.2 fun _ ⟨u, hu, hT⟩ => hT ▸ (hstep u hu).2⟩⟩

theorem KHEJKCI (V : Set V3) (k : ℕ) (ul : List V3) (hs : saturated V)
    (hP : Packing V) (hk : barV V k ul) :
    FaceOf (voronoiList V ul) (voronoiClosed V (hdV ul)) := by
  obtain ⟨h, t, rfl, -⟩ := BARV_CONS V k ul hk
  have h0V : h ∈ V := BARV_SUBSET V k _ hk (by simp)
  simpa [VORONOI_LIST_SING, hdV] using KHEJKCI_GEN V 0 k [h] (h :: t) hs hP (barV_zero V hP h h0V) hk ⟨t, rfl⟩

theorem VORONOI_BARV_CANONICAL (V : Set V3) (k : ℕ) (ul : List V3)
    (hP : Packing V) (hs : saturated V) (hk : barV V k ul) :
    ∃ K : Set (Set V3), K.Finite ∧
      voronoiList V ul = (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K ∧
      (∀ a ∈ K, ∃ v ∈ V, v ≠ hdV ul ∧ (a = bisLe v (hdV ul) ∨ a = bisLe (hdV ul) v)) ∧
      ∀ K' ⊂ K, voronoiList V ul ⊂
        (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K' := by
  obtain ⟨h, t, rfl, -⟩ := BARV_CONS V k ul hk
  exact VORONOI_LIST_CANONICAL V (h :: t) h t hP hs (BARV_SUBSET V k _ hk) rfl

theorem REAL_LINE_BOUNDED (a b : ℝ) (h : ∀ t : ℝ, t * a ≤ b) : a = 0 := by
  by_contra hne
  have h1 : (b + 1) / a * a = b + 1 := by field_simp
  linarith [h ((b + 1) / a)]

theorem REAL_NEG_LE_RMUL (x y z : ℝ) (hz : z < 0) : x ≤ y ↔ y * z ≤ x * z :=
  ⟨fun h => mul_le_mul_of_nonpos_right h hz.le,
   fun h => by_contra fun hxy => not_lt.2 h (mul_lt_mul_of_neg_right (not_le.mp hxy) hz)⟩

private theorem dot_self_eq_zero_imp {y : V3} (h : (y : Fin 3 → ℝ) ⬝ᵥ y = 0) : y = 0 :=
  WithLp.ofLp_injective _ (by simpa using dotProduct_self_eq_zero.mp h)

theorem HALFSPACE_EQ (a : V3) (b : ℝ) (c : V3) (d : ℝ) :
    {x : V3 | a ⬝ᵥ x ≤ b} = {x : V3 | c ⬝ᵥ x ≤ d} ↔
      (∃ t : ℝ, c = t • a ∧ d = t * b ∧ 0 < t) ∨
        (a = 0 ∧ c = 0 ∧ ((0 ≤ b ∧ 0 ≤ d) ∨ (b < 0 ∧ d < 0))) := by
  constructor
  · intro heq
    have hiff : ∀ x : V3, a ⬝ᵥ x ≤ b ↔ c ⬝ᵥ x ≤ d := fun x => by
      simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp heq x
    by_cases ha : a = 0
    · subst ha
      have hiff0 : ∀ x : V3, 0 ≤ b ↔ c ⬝ᵥ x ≤ d := fun x => by
        simpa [zero_dotProduct] using hiff x
      by_cases hc : c = 0
      · subst hc
        refine Or.inr ⟨rfl, rfl, ?_⟩
        have hz : 0 ≤ b ↔ 0 ≤ d := by simpa [zero_dotProduct] using hiff0 0
        rcases le_or_gt 0 b with hb | hb
        · exact Or.inl ⟨hb, hz.1 hb⟩
        · exact Or.inr ⟨hb, lt_of_not_ge fun hd => not_le_of_gt hb (hz.2 hd)⟩
      · exfalso
        have hcc : (c : Fin 3 → ℝ) ⬝ᵥ c ≠ 0 := fun h0 => hc (dot_self_eq_zero_imp h0)
        rcases le_or_gt 0 b with hb | hb
        · have hx := (hiff0 (((d + 1) / (c ⬝ᵥ c)) • c)).1 hb
          rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcc] at hx
          linarith
        · have hx : (c : Fin 3 → ℝ) ⬝ᵥ ((d / (c ⬝ᵥ c)) • c : V3) ≤ d := by
            rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcc]
          linarith [(hiff0 _).2 hx]
    · have haa : (a : Fin 3 → ℝ) ⬝ᵥ a ≠ 0 := fun h0 => ha (dot_self_eq_zero_imp h0)
      have hge0 : 0 ≤ (a : Fin 3 → ℝ) ⬝ᵥ a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hsample : ∀ r : ℝ, (a : Fin 3 → ℝ) ⬝ᵥ ((r / (a ⬝ᵥ a)) • a : V3) = r := fun r => by
        rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ haa]
      have key : ∀ u : ℝ, u * ((a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ c)) ≤
          d * (a ⬝ᵥ a) - b * (a ⬝ᵥ c) := fun u => by
        set w := (b - u * (a ⬝ᵥ c)) / (a ⬝ᵥ a)
        have hwaa : w * (a ⬝ᵥ a) = b - u * (a ⬝ᵥ c) := div_mul_cancel₀ _ haa
        have hax : (a : Fin 3 → ℝ) ⬝ᵥ (w • a + u • c : V3) = b := by
          rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, dotProduct_add,
            dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hwaa]; ring
        have hcx : (c : Fin 3 → ℝ) ⬝ᵥ (w • a + u • c : V3) ≤ d := (hiff _).1 hax.le
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm (c : Fin 3 → ℝ)] at hcx
        have h3 := mul_le_mul_of_nonneg_right hcx hge0
        have e1 : w * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (b - u * (a ⬝ᵥ c)) * (a ⬝ᵥ c) := by
          rw [← hwaa]; ring
        nlinarith
      have hCauchy : (a ⬝ᵥ a) * (c ⬝ᵥ c) = (a ⬝ᵥ c) * (a ⬝ᵥ c) := by
        linarith [REAL_LINE_BOUNDED _ _ key]
      set s : ℝ := (a ⬝ᵥ c) / (a ⬝ᵥ a)
      have hSab : s * (a ⬝ᵥ a) = a ⬝ᵥ c := div_mul_cancel₀ _ haa
      have hcc' : (c : Fin 3 → ℝ) ⬝ᵥ c = s * (a ⬝ᵥ c) := by
        have h2 : s * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (a ⬝ᵥ c) * (a ⬝ᵥ c) := by
          rw [show s * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (s * (a ⬝ᵥ a)) * (a ⬝ᵥ c) by ring, hSab]
        exact (mul_right_cancel₀ haa (by nlinarith : s * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (c ⬝ᵥ c) * (a ⬝ᵥ a))).symm
      have hceq : c = s • a := sub_eq_zero.mp (dot_self_eq_zero_imp (by
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, sub_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm (c : Fin 3 → ℝ)]
        linear_combination hcc' + s * hSab))
      have hc_sample : ∀ r : ℝ, (c : Fin 3 → ℝ) ⬝ᵥ ((r / (a ⬝ᵥ a)) • a : V3) = s * r := fun r => by
        rw [hceq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hsample]
      have hs0 : s ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hceq
        have h1 : 0 ≤ d := by
          have := (hiff (((b - 1) / (a ⬝ᵥ a)) • a)).1 (by rw [hsample]; linarith)
          simpa [hceq, zero_dotProduct] using this
        have h2 := (hiff (((b + 1) / (a ⬝ᵥ a)) • a)).2 (by simpa [hceq, zero_dotProduct] using h1)
        rw [hsample] at h2; linarith
      have h1 : s * b ≤ d := by
        have := (hiff ((b / (a ⬝ᵥ a)) • a)).1 (hsample b).le
        rwa [hc_sample] at this
      have h4 : d / s ≤ b := by
        have := (hiff (((d / s) / (a ⬝ᵥ a)) • a)).2 (by rw [hc_sample, mul_div_cancel₀ _ hs0])
        rwa [hsample] at this
      rcases lt_or_gt_of_ne hs0 with hsneg | hpos
      · exfalso
        have hnot : ¬ ((c : Fin 3 → ℝ) ⬝ᵥ (((b + 1) / (a ⬝ᵥ a)) • a : V3) ≤ d) := fun h => by
          have := (hiff _).2 h; rw [hsample] at this; linarith
        rw [hc_sample] at hnot; linarith
      · exact Or.inl ⟨s, hceq, le_antisymm ((div_le_iff₀ hpos).mp h4 |> fun h => by linarith) h1, hpos⟩
  · rintro (⟨t, rfl, rfl, ht⟩ | ⟨rfl, rfl, hsign⟩)
    · ext x
      simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
      exact (mul_le_mul_iff_of_pos_left ht).symm
    · ext x
      simp only [Set.mem_ofPred_eq, WithLp.ofLp_zero, zero_dotProduct]
      rcases hsign with ⟨hb, hd⟩ | ⟨hb, hd⟩
      · exact ⟨fun _ => hd, fun _ => hb⟩
      · exact iff_of_false (not_le.2 hb) (not_le.2 hd)

theorem HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a v w : V3) (b : ℝ) (ha : a ≠ 0)
    (h : {x : V3 | a ⬝ᵥ x ≤ b} = bisLe v w) :
    {x : V3 | a ⬝ᵥ x = b} = bis v w := by
  have h2 : {x : V3 | a ⬝ᵥ x ≤ b} =
      {y : V3 | ((2 : ℝ) • (w - v)) ⬝ᵥ y ≤ w ⬝ᵥ w - v ⬝ᵥ v} := by
    rw [h, BIS_LE_EQ_HALFSPACE]
    ext y; simp [smul_dotProduct]
  rcases (HALFSPACE_EQ a b ((2 : ℝ) • (w - v)) (w ⬝ᵥ w - v ⬝ᵥ v)).1 h2 with
    ⟨t, ht1, ht2, ht3⟩ | hcase
  · rw [BIS_EQ_HYPERPLANE v w]
    ext y
    have e1 : 2 * ((w - v) ⬝ᵥ y) = t * (a ⬝ᵥ y) := by
      have := congrArg (fun z : V3 => (z : Fin 3 → ℝ) ⬝ᵥ y) ht1
      simpa [smul_dotProduct] using this
    simp only [Set.mem_ofPred_eq, e1, ht2]
    exact ⟨fun hh => by rw [hh], fun hh => mul_left_cancel₀ ht3.ne' hh⟩
  · exact absurd hcase.1 ha

theorem FACET_OF_POLYHEDRON_EXPLICIT_BIS (V : Set V3) (K : Set (Set V3)) (s : Set V3)
    (u : V3) (h1 : K.Finite) (h2 : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ K)
    (h3 : ∀ a ∈ K, ∃ v ∈ V, v ≠ u ∧ (a = bisLe v u ∨ a = bisLe u v))
    (h4 : ∀ K' ⊂ K, s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ K') :
    ∀ c : Set V3, FacetOf c s ↔
      ∃ v ∈ V, (bisLe v u ∈ K ∨ bisLe u v ∈ K) ∧ c = s ∩ bis u v := by
  classical
  intro c
  have hbisRep : ∀ p q : V3, p ≠ q →
      (2 : ℝ) • (q - p) ≠ 0 ∧ bisLe p q = {x : V3 | ((2 : ℝ) • (q - p)) ⬝ᵥ x ≤ q ⬝ᵥ q - p ⬝ᵥ p} :=
    fun p q hpq => ⟨smul_ne_zero (by norm_num) (sub_ne_zero.mpr hpq.symm), by
      rw [BIS_LE_EQ_HALFSPACE]; ext x; simp [smul_dotProduct]⟩
  obtain ⟨a, b, hab⟩ : ∃ a : Set V3 → V3, ∃ b : Set V3 → ℝ,
      ∀ h ∈ K, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h} := by
    have hsk : ∀ h : Set V3, ∃ a : V3, ∃ b : ℝ, h ∈ K → (a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b}) := fun h => by
      by_cases hK : h ∈ K
      · obtain ⟨v, _, hvu, rfl | rfl⟩ := h3 h hK
        · exact ⟨_, _, fun _ => hbisRep v u hvu⟩
        · exact ⟨_, _, fun _ => hbisRep u v hvu.symm⟩
      · exact ⟨0, 0, fun hm => absurd hm hK⟩
    choose a b hab using hsk
    exact ⟨a, b, fun h hK => hab h hK⟩
  rw [FACET_OF_POLYHEDRON_EXPLICIT (s := s) (F := K) a b h1 h2 hab h4 c]
  constructor
  · rintro ⟨h, hK, rfl⟩
    obtain ⟨v, hvV, _, rfl | rfl⟩ := h3 h hK
    · have hp := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ v u _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨v, hvV, Or.inl hK, by rw [hp, BIS_SYM]⟩
    · have hp := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ u v _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨v, hvV, Or.inr hK, by rw [hp]⟩
  · rintro ⟨v, _, hK | hK, rfl⟩
    · have hp := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ v u _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨bisLe v u, hK, by rw [hp, BIS_SYM]⟩
    · have hp := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ u v _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨bisLe u v, hK, by rw [hp]⟩

/-! ## Rogers.hl:523-825 — facets of Voronoi lists, existence of barV lists -/

private theorem initialSublist_prefix {w u z : List V3}
    (h1 : initialSublist w z) (h2 : initialSublist u z) (hlen : w.length ≤ u.length) :
    initialSublist w u := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  rcases List.append_eq_append_iff.mp (ht1.symm.trans ht2) with ⟨t, hw, -⟩ | ⟨t, hu, -⟩
  · exact ⟨t, hw⟩
  · have ht0 : t = [] := List.length_eq_zero_iff.mp (by
      have := congrArg List.length hu; simp at this; omega)
    subst ht0; exact ⟨[], by simpa using hu.symm⟩

theorem IDBEZAL (V : Set V3) (ul : List V3) (k : ℕ) (F : Set V3) (hs : saturated V)
    (hP : Packing V) (hbar : barV V k ul) (h3 : k < 3) :
    FacetOf F (voronoiList V ul) ↔
      ∃ vl : List V3, F = voronoiList V vl ∧ barV V (k + 1) vl ∧
        truncateSimplex k vl = ul := by
  constructor
  · intro hF
    obtain ⟨h, t, hcons, hhd⟩ := BARV_CONS V k ul hbar
    have hcons' : ul = hdV ul :: t := hcons.trans (by rw [← hhd])
    have hsub : (ul.toFinset : Set V3) ⊆ V := BARV_SUBSET V k ul hbar
    obtain ⟨K, hKfin, hKeq, hKprop, hKmin⟩ := VORONOI_BARV_CANONICAL V k ul hP hs hbar
    obtain ⟨v, hvV, -, hFv⟩ :=
      (FACET_OF_POLYHEDRON_EXPLICIT_BIS V K (voronoiList V ul) (hdV ul) hKfin hKeq
        hKprop hKmin F).mp hF
    have hts : truncateSimplex k (ul ++ [v]) = ul :=
      ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul (ul ++ [v])).2
        ⟨INITIAL_SUBLIST_APPEND ul [v], hbar.1⟩).1
    have hFext : voronoiList V (ul ++ [v]) = F := by
      rw [← VORONOI_LIST_INTER_BIS V ul v (hdV ul) t hsub hvV hcons', hFv]
    refine ⟨ul ++ [v], hFext.symm, ⟨by simp [hbar.1], ?_⟩, hts⟩
    rintro w ⟨hwinit, hwpos⟩
    by_cases hlen : w.length ≤ k + 1
    · exact hbar.2 w ⟨initialSublist_prefix hwinit (INITIAL_SUBLIST_APPEND ul [v]) (hbar.1 ▸ hlen), hwpos⟩
    · have hwle := INITIAL_SUBLIST_LENGTH_LE hwinit
      simp only [List.length_append, List.length_singleton, hbar.1] at hwle
      have hwEq : w = ul ++ [v] :=
        INITIAL_SUBLIST_UNIQUE hwinit (INITIAL_SUBLIST_REFL _) (by simp [hbar.1]; omega) rfl
      subst hwEq
      refine ⟨by simp [hbar.1]; omega, fun z hz => ?_, ?_⟩
      · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hsub (by simp [hz])
        · exact hvV
      · have h1 := hF.2.2
        rw [AFF_DIM_VORONOI_LIST V ul k hbar] at h1
        rw [hFext]; simp only [List.length_append, List.length_singleton, hbar.1]; omega
  · rintro ⟨vl, rfl, hbarvl, hts⟩
    obtain ⟨hinit, -⟩ := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul vl).1 ⟨hts, by have := hbarvl.1; omega⟩
    refine ⟨KHEJKCI_GEN V k (k + 1) ul vl hs hP hbar hbarvl hinit,
      BARV_IMP_VORONOI_LIST_NOT_EMPTY V vl (k + 1) hbarvl, ?_⟩
    rw [AFF_DIM_VORONOI_LIST V vl (k + 1) hbarvl, AFF_DIM_VORONOI_LIST V ul k hbar]; omega

private theorem mem_hull_insert_facet (s : Set V3) (p0 v : V3)
    (hsp : polyhedron s) (hcomp : _root_.IsCompact s) (hp0 : p0 ∈ s) (hv : v ∈ s) :
    v = p0 ∨ ∃ f : Set V3, FacetOf f s ∧ v ∈ convexHull ℝ (insert p0 f) := by
  classical
  by_cases hv0 : v = p0
  · exact Or.inl hv0
  · right
    have hnormpos : (0 : ℝ) < ‖v - p0‖ := norm_pos_iff.2 (sub_ne_zero.2 hv0)
    set I : Set ℝ := {t : ℝ | p0 + t • (v - p0) ∈ s}
    have hIcl : IsClosed I := hcomp.isClosed.preimage (by fun_prop)
    have hone : (1 : ℝ) ∈ I := by simpa [I] using hv
    have hzero : (0 : ℝ) ∈ I := by simpa [I] using hp0
    have hbdd : BddAbove I := by
      obtain ⟨C, hC⟩ := hcomp.exists_isMaxOn ⟨p0, hp0⟩ (f := fun x : V3 => ‖x‖) (by fun_prop)
      refine ⟨(2 * ‖C‖) / ‖v - p0‖, fun t ht => (le_div_iff₀ hnormpos).2 ?_⟩
      have h1 : |t| * ‖v - p0‖ ≤ ‖C‖ + ‖p0‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul, ← add_sub_cancel_left p0 (t • (v - p0))]
        exact (norm_sub_le _ _).trans (add_le_add (hC.2 ht) le_rfl)
      have h2 : t * ‖v - p0‖ ≤ |t| * ‖v - p0‖ := mul_le_mul_of_nonneg_right (le_abs_self t) hnormpos.le
      have h3 : ‖p0‖ ≤ ‖C‖ := hC.2 hp0
      linarith
    set T := sSup I
    have hTmem : p0 + T • (v - p0) ∈ s := hIcl.csSup_mem ⟨0, hzero⟩ hbdd
    have hT1 : (1 : ℝ) ≤ T := le_csSup hbdd hone
    have haff : ∀ r : ℝ, p0 + r • (v - p0) ∈ (affineSpan ℝ s : Set V3) := fun r => by
      have hv2 := AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ r (direction_affineSpan ℝ s ▸ vsub_mem_vectorSpan ℝ hv hp0))
        (subset_affineSpan ℝ s hp0)
      simpa [vadd_eq_add, add_comm] using hv2
    have hwint : p0 + T • (v - p0) ∉ intrinsicInterior ℝ s := fun hm => by
      obtain ⟨-, ε, hε, hball⟩ := mem_rint_iff.1 hm
      have hpos : 0 < ε / (2 * ‖v - p0‖) := div_pos hε (by linarith)
      have hd : dist (p0 + (T + ε / (2 * ‖v - p0‖)) • (v - p0)) (p0 + T • (v - p0)) < ε := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
        field_simp; linarith
      have hle := le_csSup hbdd (hball ⟨hd, haff _⟩)
      linarith
    rw [RELATIVE_INTERIOR_OF_POLYHEDRON hsp] at hwint
    have hU : p0 + T • (v - p0) ∈ ⋃₀ {f : Set V3 | FacetOf f s} :=
      by_contra fun hcon => hwint ⟨hTmem, hcon⟩
    obtain ⟨f, hf, hwf⟩ := Set.mem_sUnion.1 hU
    refine ⟨f, hf, convexHull_mono (Set.pair_subset (Set.mem_insert p0 f) (Set.mem_insert_of_mem _ hwf)) ?_⟩
    rw [convexHull_pair, segment_eq_image']
    refine ⟨1 / T, ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).2 hT1⟩, ?_⟩
    show p0 + (1 / T) • ((p0 + T • (v - p0)) - p0) = v
    rw [add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ (by linarith), one_smul, add_sub_cancel]

private theorem union_convexHull_facets (s : Set V3) (p : V3) (hsp : polyhedron s)
    (hcomp : _root_.IsCompact s) (hdim : 0 < affDim s) (hp : p ∈ s) :
    s = ⋃₀ {convexHull ℝ (insert p f) | f ∈ {f : Set V3 | FacetOf f s}} := by
  classical
  have htwo : ∃ y ∈ s, y ≠ p := by
    by_contra hall
    push Not at hall
    have hseq : s = {p} := Set.eq_singleton_iff_unique_mem.2 ⟨hp, hall⟩
    rw [hseq, affDim_singleton] at hdim; omega
  obtain ⟨y, hy, hyp⟩ := htwo
  obtain ⟨f0, hf0, -⟩ := (mem_hull_insert_facet s p y hsp hcomp hp hy).resolve_left hyp
  ext v
  constructor
  · intro hv
    by_cases hv0 : v = p
    · subst hv0
      exact ⟨_, ⟨f0, hf0, rfl⟩, subset_convexHull ℝ _ (Set.mem_insert v f0)⟩
    · obtain ⟨f, hf, hvm⟩ := (mem_hull_insert_facet s p v hsp hcomp hp hv).resolve_left hv0
      exact ⟨_, ⟨f, hf, rfl⟩, hvm⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, hvT⟩
    exact convexHull_min (Set.insert_subset hp hf.1.1) (POLYHEDRON_IMP_CONVEX hsp) hvT

theorem VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS (V : Set V3) (ul : List V3) (k : ℕ)
    (p : V3) (hP : Packing V) (hs : saturated V) (hbar : barV V k ul) (hk3 : k < 3)
    (hp : p ∈ voronoiList V ul) :
    voronoiList V ul =
      ⋃₀ {convexHull ℝ (insert p (voronoiList V vl)) | vl ∈ {vl : List V3 |
        barV V (k + 1) vl ∧ truncateSimplex k vl = ul}} := by
  have hdim : 0 < affDim (voronoiList V ul) := by rw [AFF_DIM_VORONOI_LIST V ul k hbar]; omega
  rw [union_convexHull_facets (voronoiList V ul) p
    (POLYHEDRON_VORONOI_LIST V ul hP hs (BARV_SUBSET V k ul hbar))
    (POLYTOPE_IMP_COMPACT (POLYTOPE_VORONOI_LIST_BARV V ul k hP hs hbar)) hdim hp]
  congr 1; ext T
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨vl, rfl, h2, h3⟩ := (IDBEZAL V ul k f hs hP hbar hk3).mp hf
    exact ⟨vl, ⟨h2, h3⟩, rfl⟩
  · rintro ⟨vl, ⟨h2, h3⟩, rfl⟩
    exact ⟨voronoiList V vl, (IDBEZAL V ul k _ hs hP hbar hk3).mpr ⟨vl, rfl, h2, h3⟩, rfl⟩

theorem NUMSEG_SUBSET_INDUCT (s : Set ℕ) (a b : ℕ) (ha : a ∈ s)
    (hstep : ∀ k, a ≤ k → k + 1 ≤ b → k ∈ s → k + 1 ∈ s) :
    Set.Icc a b ⊆ s := by
  intro m ⟨hma, hmb⟩
  have key : ∀ d : ℕ, a + d ≤ b → a + d ∈ s := fun d => by
    induction d with
    | zero => intro _; simpa using ha
    | succ d ih => intro h; exact hstep (a + d) (by omega) (by omega) (ih (by omega))
  have hm' : a + (m - a) = m := by omega
  rw [← hm']; exact key (m - a) (by omega)

theorem BARV_EXISTS (V : Set V3) (wl : List V3) (k : ℕ) (hP : Packing V)
    (hs : saturated V) (hk3 : k < 3) (hbar : barV V k wl) :
    ∃ vl : List V3, barV V (k + 1) vl ∧ truncateSimplex k vl = wl := by
  obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.1 (BARV_IMP_VORONOI_LIST_NOT_EMPTY V wl k hbar)
  have hpmem := hp
  rw [VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS V wl k p hP hs hbar hk3 hp] at hpmem
  obtain ⟨_, ⟨vl, hv, rfl⟩, -⟩ := Set.mem_sUnion.1 hpmem
  exact ⟨vl, hv.1, hv.2⟩

theorem BARV_EXISTS_ALT (V : Set V3) (k : ℕ) (hP : Packing V) (hs : saturated V)
    (hk3 : k ≤ 3) : ∃ ul : List V3, barV V k ul := by
  induction k with
  | zero =>
    obtain ⟨v, hv, -⟩ := TIWWFYQ V 0 hP hs
    exact ⟨[v], barV_zero V hP v hv⟩
  | succ k ih =>
    obtain ⟨ul, hul⟩ := ih (by omega)
    obtain ⟨vl, hv2, -⟩ := BARV_EXISTS V ul k hP hs (by omega) hul
    exact ⟨vl, hv2⟩

/-! ## Rogers.hl:826-1255 — GLTVHUM (Rogers simplex covering) -/

private theorem convexHull_union_hull (A B : Set V3) :
    convexHull ℝ (A ∪ convexHull ℝ B) = convexHull ℝ (A ∪ B) :=
  subset_antisymm
    (convexHull_min (Set.union_subset (Set.subset_union_left.trans (subset_convexHull ℝ _))
      (convexHull_mono Set.subset_union_right)) (convex_convexHull ℝ _))
    (convexHull_mono (Set.union_subset_union_right A (subset_convexHull ℝ B)))

private theorem convexHull_sUnion_left (S : Set V3) (𝒞 : Set (Set V3))
    (hne : 𝒞.Nonempty) (hconv : Convex ℝ (⋃₀ 𝒞)) :
    convexHull ℝ (S ∪ ⋃₀ 𝒞) = ⋃₀ {convexHull ℝ (S ∪ c) | c ∈ 𝒞} := by
  classical
  obtain ⟨c₀, hc₀⟩ := hne
  refine subset_antisymm (fun x hx => ?_)
    (Set.sUnion_subset fun _ ⟨c, hc, hT⟩ => hT ▸ convexHull_mono
      (Set.union_subset_union_right S (Set.subset_sUnion_of_mem hc)))
  by_cases hSe : S.Nonempty
  · by_cases hUe : (⋃₀ 𝒞).Nonempty
    · rw [convexHull_union hSe hUe] at hx
      obtain ⟨p, hp, q, hq, θ, ϑ, hθ0, hϑ0, hsum, rfl⟩ := mem_convexJoin.1 hx
      obtain ⟨c₁, hc₁, hqc₁⟩ := Set.mem_sUnion.1 (hconv.convexHull_eq ▸ hq)
      exact ⟨_, ⟨c₁, hc₁, rfl⟩, convex_convexHull ℝ (S ∪ c₁)
        (convexHull_mono Set.subset_union_left hp)
        (subset_convexHull ℝ _ (Set.mem_union_right _ hqc₁)) hθ0 hϑ0 hsum⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 hUe, Set.union_empty] at hx
      exact ⟨_, ⟨c₀, hc₀, rfl⟩, convexHull_mono Set.subset_union_left hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hSe, Set.empty_union] at hx
    obtain ⟨c₁, hc₁, xc₁⟩ := Set.mem_sUnion.1 (hconv.convexHull_eq ▸ hx)
    exact ⟨_, ⟨c₁, hc₁, rfl⟩, by
      rw [Set.not_nonempty_iff_eq_empty.1 hSe, Set.empty_union]; exact subset_convexHull ℝ c₁ xc₁⟩

private theorem gltvhum_union_g (V : Set V3) (wl : List V3) (k : ℕ) (hP : Packing V)
    (hs : saturated V) (hk3 : k < 3) (hbar : barV V k wl) :
    ⋃₀ {convexHull ℝ (insert (omegaListN V vl k) (voronoiList V vl)) | vl ∈
      {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} =
    voronoiList V wl := by
  have hp : omegaListN V wl k ∈ voronoiList V wl := by
    simpa [TRUNCATE_SIMPLEX_REFL k wl hbar.1] using OMEGA_LIST_N_IN_VORONOI_LIST V wl k k hbar le_rfl
  rw [VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS V wl k (omegaListN V wl k) hP hs hbar hk3 hp]
  congr 1; ext T
  simp only [Set.mem_ofPred_eq]
  have hom : ∀ vl : List V3, barV V (k + 1) vl → truncateSimplex k vl = wl →
      omegaListN V vl k = omegaListN V wl k := fun vl hbv hts => by
    have h5 := OMEGA_LIST_N_LEMMA V vl k 0 (by have := hbv.1; omega)
    simpa [hts] using h5
  constructor <;> rintro ⟨vl, ⟨hbv, hts⟩, rfl⟩ <;> exact ⟨vl, ⟨hbv, hts⟩, by rw [hom vl hbv hts]⟩

private theorem image_Icc_succ (f : ℕ → V3) (j k : ℕ) (hjk : j ≤ k) :
    {f i | i ∈ Finset.Icc j (k - 1)} ∪ {f k} = {f i | i ∈ Finset.Icc j k} := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.mem_Icc]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨k, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases eq_or_ne i k with rfl | hik
    · exact Or.inr rfl
    · exact Or.inl ⟨i, by omega, rfl⟩

private theorem sUnion_image_congr {α : Type*} {F : Set α} {f g : α → Set V3}
    (h : ∀ x ∈ F, f x = g x) : ⋃₀ {f x | x ∈ F} = ⋃₀ {g x | x ∈ F} := by
  ext z; simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ => ⟨g x, ⟨x, hx, rfl⟩, h x hx ▸ hz⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ => ⟨f x, ⟨x, hx, rfl⟩, (h x hx).symm ▸ hz⟩⟩

private theorem union_split (V : Set V3) (ul : List V3) (j k : ℕ) (hjk : j ≤ k)
    (Q : List V3 → Set V3) :
    ⋃₀ {Q vl | vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex j vl = ul}} =
    ⋃₀ {⋃₀ {Q vl | vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} |
      wl ∈ {wl : List V3 | barV V k wl ∧ truncateSimplex j wl = ul}} := by
  ext z
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨vl, ⟨hb, ht⟩, rfl⟩, hzT⟩
    have hlen : vl.length = k + 2 := hb.1
    exact ⟨_, ⟨truncateSimplex k vl, ⟨TRUNCATE_SIMPLEX_BARV V k (k + 1) vl hb (by omega),
      (TRUNCATE_TRUNCATE_SIMPLEX vl j k hjk (by omega)).trans ht⟩, rfl⟩,
      ⟨Q vl, ⟨vl, ⟨hb, rfl⟩, rfl⟩, hzT⟩⟩
  · rintro ⟨_, ⟨wl, ⟨_, htw⟩, rfl⟩, _, ⟨v, ⟨hb, hvw⟩, rfl⟩, hzT⟩
    have hlen : v.length = k + 2 := hb.1
    exact ⟨Q v, ⟨v, ⟨hb, (TRUNCATE_TRUNCATE_SIMPLEX v j k hjk (by omega)).symm.trans
      (hvw.symm ▸ htw)⟩, rfl⟩, hzT⟩

theorem GLTVHUM_lemma1 (V : Set V3) (ul : List V3) (j : ℕ) (hP : Packing V)
    (hs : saturated V) (hj : j < 3) (hbar : barV V j ul) :
    {k : ℕ | k ∈ (Finset.Icc j 3 : Set ℕ) ∧ voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V k vl ∧ truncateSimplex j vl = ul}}} = (Finset.Icc j 3 : Set ℕ) := by
  have hbase : voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (j - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V j vl ∧ truncateSimplex j vl = ul}} := by
    have hsing : {vl : List V3 | barV V j vl ∧ truncateSimplex j vl = ul} = {ul} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨hbv, hts⟩ =>
          ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST j v v).2 ⟨INITIAL_SUBLIST_REFL v, hbv.1⟩).1.symm.trans hts,
        by rintro rfl; exact ⟨hbar, TRUNCATE_SIMPLEX_REFL _ _ hbar.1⟩⟩
    rw [hsing]
    have hsu : ∀ (q : List V3 → Set V3), ⋃₀ {q v | v ∈ ({ul} : Set (List V3))} = q ul := fun q => by
      ext z; simp
    rw [hsu]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hbar.1
      have h0 : {omegaListN V [y] i | i ∈ Finset.Icc 0 (0 - 1)} = {y} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.zero_sub, Finset.mem_Icc]
        exact ⟨fun ⟨i, hi, h⟩ => by
            have hi0 : i = 0 := by omega
            subst hi0; exact h.symm,
          fun h => ⟨0, ⟨le_rfl, le_rfl⟩, h.symm⟩⟩
      rw [VORONOI_LIST_SING, h0, Set.singleton_union,
        Set.insert_eq_of_mem (CENTER_IN_VORONOI_CELL V y).1,
        (CONVEX_VORONOI_CLOSED V y).convexHull_eq]
    · have hempty : {omegaListN V ul i | i ∈ Finset.Icc j (j - 1)} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, hi, -⟩; omega
      rw [hempty, Set.empty_union, (CONVEX_VORONOI_LIST V ul).convexHull_eq]
  have hstep : ∀ k : ℕ, j ≤ k → k + 1 ≤ 3 →
      (voronoiList V ul =
        ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
          voronoiList V vl) | vl ∈ {vl : List V3 |
          barV V k vl ∧ truncateSimplex j vl = ul}}) →
      (voronoiList V ul =
        ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j k} ∪
          voronoiList V vl) | vl ∈ {vl : List V3 |
          barV V (k + 1) vl ∧ truncateSimplex j vl = ul}}) := fun k hjk hk2 ih => by
    rw [union_split V ul j k hjk]
    refine ih.trans (sUnion_image_congr fun wl hwl => ?_).symm
    have hbw := hwl.1
    have hkC := gltvhum_union_g V wl k hP hs (by omega) hbw
    obtain ⟨v0, hv0, hv0t⟩ := BARV_EXISTS V wl k hP hs (by omega) hbw
    have hstar := convexHull_sUnion_left {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)}
      {convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
        v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}}
      ⟨_, ⟨v0, ⟨hv0, hv0t⟩, rfl⟩⟩ (hkC.symm ▸ CONVEX_VORONOI_LIST V wl)
    have hpt : ∀ v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl},
        convexHull ℝ ({omegaListN V v i | i ∈ Finset.Icc j k} ∪ voronoiList V v) =
        convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪
          convexHull ℝ (insert (omegaListN V v k) (voronoiList V v))) := fun v ⟨hb, htk⟩ => by
      rw [convexHull_union_hull, Set.insert_eq, ← Set.union_assoc,
        ← image_Icc_succ (omegaListN V v) j k hjk]
      have hwin : {omegaListN V v i | i ∈ Finset.Icc j (k - 1)} =
          {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} := by
        ext z; simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
        have hom : ∀ i, j ≤ i → i ≤ k - 1 → omegaListN V v i = omegaListN V wl i := fun i h1 h2 => by
          have hlen := hb.1
          have h5 := OMEGA_LIST_N_LEMMA V v i (k - i) (by omega)
          rwa [show i + (k - i) = k by omega, htk] at h5
        exact ⟨fun ⟨i, hi, hz⟩ => ⟨i, hi, hom i hi.1 hi.2 ▸ hz⟩,
          fun ⟨i, hi, hz⟩ => ⟨i, hi, (hom i hi.1 hi.2).symm ▸ hz⟩⟩
      rw [hwin]
    have himg2 : ⋃₀ {convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪
        convexHull ℝ (insert (omegaListN V v k) (voronoiList V v))) |
        v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}} =
      ⋃₀ {convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪ c) |
        c ∈ {convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
          v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}}} := by
      ext z; simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hz⟩ => ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hz⟩,
        fun ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hz⟩ => ⟨_, ⟨v, hv, rfl⟩, hz⟩⟩
    exact (sUnion_image_congr hpt).trans (himg2.trans (hstar.symm.trans (by rw [hkC])))
  ext k
  refine ⟨fun h => h.1, fun hk => ?_⟩
  have hkle : j ≤ k ∧ k ≤ 3 := Finset.mem_Icc.1 (Finset.mem_coe.1 hk)
  exact NUMSEG_SUBSET_INDUCT
    {k : ℕ | k ∈ (Finset.Icc j 3 : Set ℕ) ∧ voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 | barV V k vl ∧ truncateSimplex j vl = ul}}}
    j 3
    ⟨Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨le_rfl, hj.le⟩), hbase⟩
    (fun k hk1 hk2 hmem =>
      ⟨Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Nat.le_succ_of_le hk1, hk2⟩), hstep k hk1 hk2 hmem.2⟩)
    (Set.mem_Icc.2 hkle)

theorem GLTVHUM (V : Set V3) (u0 p : V3) (h : Packing V ∧ saturated V) (hu0 : u0 ∈ V) :
    p ∈ voronoiClosed V u0 ↔
      ∃ vl : List V3, barV V 3 vl ∧ p ∈ rogers V vl ∧ truncateSimplex 0 vl = [u0] :=
  GLTVHUM_concl V u0 p h hu0

end Kepler.Text
