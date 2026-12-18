module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.ClosestPointCapstones
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.CellCovering
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Marchal Cells: Null-Boundary Coordinate Kit and `mcell {0,2} ∩ mcell 3` (`SLTSTLO.hl`, Part 2)

Port of Flyspeck `packing/SLTSTLO.hl` (Part 2):
* Shared affine/linear coordinate uniqueness framework (`p13t_li_triple`,
  `p13t_hull_ky5`, `p13t_omega_coords_unique`, `p13t_circ2_notMem_aff_pair`).
* Proof that `mcell 2 ∩ mcell 3 ⊆ sltZ` (`p13t_mcell2_mcell3_subset_Z`) and
  `mcell 0 ∩ mcell 3 ⊆ sltZ` (`p13t_mcell0_mcell3_subset_Z`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

/-! ## Shared affine/linear coordinate uniqueness framework -/

/-- If a zero-sum linear combination of four affinely independent points vanishes,
all four coefficients vanish. -/
private theorem p13t_aff_eq_zero {a b c d : V3}
    (hli : LinearIndependent ℝ ![a - c, b - c, d - c])
    {A B C D : ℝ} (hsum : A + B + C + D = 0)
    (h : A • a + B • b + C • c + D • d = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hrel : A • (a - c) + B • (b - c) + D • (d - c) = 0 := by
    have hC : C = -(A + B + D) := by linarith
    rw [hC] at h
    simp only [smul_sub, neg_smul, add_smul] at h ⊢
    abel_nf at h ⊢; exact h
  have hz := (Fintype.linearIndependent_iff.mp hli) ![A, B, D]
    (by rw [Fin.sum_univ_three]; simpa using hrel)
  have hA : A = 0 := by simpa using hz 0
  have hB : B = 0 := by simpa using hz 1
  have hD : D = 0 := by simpa using hz 2
  exact ⟨hA, hB, by linarith, hD⟩

private theorem p13t_aff_coords_unique {a b c d p : V3}
    (hli : LinearIndependent ℝ ![a - d, b - d, c - d])
    {k1 k2 k3 k4 m1 m2 m3 m4 : ℝ}
    (hsum : k1 + k2 + k3 + k4 = 1) (hsum' : m1 + m2 + m3 + m4 = 1)
    (hp : p = k1 • a + k2 • b + k3 • c + k4 • d)
    (hp' : p = m1 • a + m2 • b + m3 • c + m4 • d) :
    k1 = m1 ∧ k2 = m2 ∧ k3 = m3 ∧ k4 = m4 := by
  have h0 : (k1 - m1) • a + (k2 - m2) • b + (k4 - m4) • d + (k3 - m3) • c = 0 := by
    have hsub : (k1 • a + k2 • b + k3 • c + k4 • d) - (m1 • a + m2 • b + m3 • c + m4 • d) = 0 := by
      rw [← hp, ← hp', sub_self]
    simp only [sub_smul]; abel_nf at hsub ⊢; exact hsub
  obtain ⟨h1, h2, h4, h3⟩ := p13t_aff_eq_zero hli (by linarith) h0
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem p13t_affDim_insert (S : Set V3) (y : V3) (hne : S.Nonempty)
    (hy : y ∉ (affineSpan ℝ S : Set V3)) :
    affDim (insert y S) = affDim S + 1 := by
  obtain ⟨y0, hy0⟩ := hne
  set D := vectorSpan ℝ S
  have mD : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ D := fun a ha b hb =>
    Submodule.subset_span (Set.mem_vsub.mpr ⟨a, ha, b, hb, rfl⟩)
  have hvec : vectorSpan ℝ (insert y S) = D ⊔ Submodule.span ℝ {y - y0} := by
    refine le_antisymm ?_ (sup_le (vectorSpan_mono (k := ℝ) (Set.subset_insert y S))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.subset_span (Set.mem_vsub.mpr ⟨y, Set.mem_insert _ _, y0, Set.mem_insert_of_mem _ hy0, rfl⟩))))
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, x', hx', rfl⟩
    change x - x' ∈ D ⊔ Submodule.span ℝ {y - y0}
    rcases Set.mem_insert_iff.mp hx with hxe | hx <;> rcases Set.mem_insert_iff.mp hx' with hxe' | hx'
    · rw [hxe, hxe', sub_self]; exact Submodule.zero_mem _
    · rw [hxe, show y - x' = (y - y0) - (x' - y0) by abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left (mD x' hx' y0 hy0))
    · rw [hxe', show x - y = (x - y0) - (y - y0) by abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (mD x hx y0 hy0))
        (Submodule.mem_sup_right (Submodule.subset_span rfl))
    · exact Submodule.mem_sup_left (mD x hx x' hx')
  have hvD : y - y0 ∉ D := fun h => hy <| by
    have hm := AffineSubspace.vadd_mem_of_mem_direction
      (by rw [direction_affineSpan]; exact h) (subset_affineSpan ℝ S hy0)
    rwa [vadd_eq_add, sub_add_cancel] at hm
  have hinf : D ⊓ Submodule.span ℝ {y - y0} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w ⟨hwD, hwS⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hwS
    by_cases hs : s = 0
    · simp [hs]
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hs] using Submodule.smul_mem D s⁻¹ hwD) hvD
  have hvyne : y - y0 ≠ 0 := fun h0 => hvD (h0 ▸ Submodule.zero_mem D)
  have hfr : Module.finrank ℝ (vectorSpan ℝ (insert y S)) = Module.finrank ℝ (vectorSpan ℝ S) + 1 := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span ℝ {y - y0})
    rw [hinf, finrank_bot, finrank_span_singleton hvyne, ← hvec] at h2
    omega
  have hneS : S ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨y0, hy0⟩
  have hneI : insert y S ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨y0, Set.mem_insert_of_mem _ hy0⟩
  simp only [affDim, hneI, hneS, ↓reduceIte, hfr]
  omega

theorem p13t_voronoiList_mono {V : Set V3} {vl ul : List V3}
    (h : setOfList vl ⊆ setOfList ul) : voronoiList V ul ⊆ voronoiList V vl :=
  fun _ hx _ ⟨v, hv, hs⟩ => hx _ ⟨v, h hv, hs⟩

theorem p13t_barV2_ne (V : Set V3) (a b c : V3) (hb : barV V 2 [a, b, c]) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h3 : affDim (voronoiList V [a, b, c]) + 3 = 4 := (hb.2 [a, b, c] ⟨⟨[], by simp⟩, by simp⟩).2.2
  have h2 : affDim (voronoiList V [a, b]) + 2 = 4 := (hb.2 [a, b] ⟨⟨[c], rfl⟩, by simp⟩).2.2
  have h1 : affDim (voronoiList V [a]) + 1 = 4 := (hb.2 [a] ⟨⟨[b, c], rfl⟩, by simp⟩).2.2
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩ <;> subst he
  · have : voronoiList V [a, a] = voronoiList V [a] := congrArg (voronoiSet V) (by ext x; simp [setOfList])
    rw [this] at h2; omega
  · have : voronoiList V [a, b, a] = voronoiList V [a, b] :=
      congrArg (voronoiSet V) (by ext x; simp [setOfList]; tauto)
    rw [this] at h3; omega
  · have : voronoiList V [a, b, b] = voronoiList V [a, b] :=
      congrArg (voronoiSet V) (by ext x; simp [setOfList])
    rw [this] at h3; omega

theorem p13t_omega2_cc (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hbar2 : barV V 2 [u0, u1, u2]) (h2lt : hl [u0, u1, u2] < Real.sqrt 2) :
    omegaListN V [u0, u1, u2, u3] 2 = circumcenter (setOfList [u0, u1, u2]) := by
  rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3]
  exact XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 h2lt

theorem p13t_omega2_dist (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hbar2 : barV V 2 [u0, u1, u2]) (h2lt : hl [u0, u1, u2] < Real.sqrt 2) :
    dist u0 (omegaListN V [u0, u1, u2, u3] 2) = hl [u0, u1, u2] := by
  rw [p13t_omega2_cc V u0 u1 u2 u3 hp hbar2 h2lt, dist_comm]
  exact (HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2).symm

private theorem p13t_omega3_cc_dist (V : Set V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) :
    omegaListN V [u0, u1, u2, u3] 3 = circumcenter (setOfList [u0, u1, u2, u3]) ∧
      dist u0 (omegaListN V [u0, u1, u2, u3] 3) = hl [u0, u1, u2, u3] := by
  obtain ⟨a, hsing, hacc, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V [u0, u1, u2, u3] hp hs hb
  have hcc : omegaListN V [u0, u1, u2, u3] 3 = circumcenter (setOfList [u0, u1, u2, u3]) := by
    show closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 2) = _
    rw [TRUNCATE_SIMPLEX_REFL 3 _ hb.1, hsing, CLOSEST_POINT_SING, hacc]
  exact ⟨hcc, by rw [hcc, dist_comm]; exact (HL_EQ_DIST0 V 3 [u0, u1, u2, u3] hp hb).symm⟩

theorem p13t_notMem_aff_of_vor (V : Set V3) (u0 u1 u2 : V3) (x : V3)
    (hp : Packing V) (hbar2 : barV V 2 [u0, u1, u2])
    (hxvor : x ∈ voronoiList V [u0, u1, u2])
    (hxfar : hl [u0, u1, u2] < dist u0 x) :
    x ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
  intro hmem
  have hset : ({u0, u1, u2} : Set V3) = setOfList [u0, u1, u2] := by ext y; simp [setOfList]
  have hperp := MHFTTZN4 V [u0, u1, u2] 2 x x hp hbar2 (subset_affineSpan ℝ _ hxvor) (hset ▸ hmem)
  have hxcc : x = circumcenter (setOfList [u0, u1, u2]) :=
    sub_eq_zero.mp (inner_self_eq_zero.mp (by rw [inner_eq_dot]; exact hperp))
  have hd : dist u0 x = hl [u0, u1, u2] := by
    rw [hxcc, dist_comm]; exact (HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2).symm
  linarith

theorem p13t_li_triple (u0 u1 u2 s : V3)
    (hdim3 : affDim ({u0, u1, u2} : Set V3) = 2)
    (hsnot : s ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3))
    (hu02 : u0 ≠ u2) (hu12 : u1 ≠ u2) (hs2 : s ≠ u2) (hu01 : u0 ≠ u1)
    (hs0 : u0 ≠ s) (hs1 : u1 ≠ s) :
    LinearIndependent ℝ ![u0 - u2, u1 - u2, s - u2] := by
  have hnat : Nat.card ({u0, u1, u2, s} : Set V3) ≤ 4 := by
    have hE : ({u0, u1, u2, s} : Set V3) = (({u0, u1, u2, s} : Finset V3) : Set V3) := by ext x; simp
    rw [hE, Nat.card_coe_set_eq, ncard_coe_finset]
    exact (Finset.card_le_card (fun x hx => by simp_all)).trans (List.toFinset_card_le [u0, u1, u2, s])
  have hd4 : affDim ({u0, u1, u2, s} : Set V3) = 3 := by
    rw [show ({u0, u1, u2, s} : Set V3) = insert s {u0, u1, u2} by ext x; simp; tauto,
      p13t_affDim_insert _ _ ⟨u0, by simp⟩ hsnot, hdim3]; norm_num
  have hliSet := AFFINE_INDEPENDENT_IMP_INDEPENDENT ({u0, u1, u2, s} : Set V3)
    (p6_affdep_of_dim _ (by simp) (by omega)) u2 (by simp)
  let e : Fin 3 ↪ {y // y ∈ ({u0, u1, u2, s} : Set V3) \ {u2}} :=
    ⟨fun i => match i with
      | 0 => ⟨u0, by simp [hu02]⟩
      | 1 => ⟨u1, by simp [hu12]⟩
      | 2 => ⟨s, by simp [hs2]⟩,
     fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  have hcomp := hliSet.comp e e.injective
  have hfun : ((fun y : {y // y ∈ ({u0, u1, u2, s} : Set V3) \ {u2}} => (y : V3) - u2) ∘ e)
      = ![u0 - u2, u1 - u2, s - u2] := funext fun i => by fin_cases i <;> rfl
  rwa [hfun] at hcomp

theorem p13t_li_base_swap {a b c d : V3}
    (hli : LinearIndependent ℝ ![a - c, b - c, d - c]) :
    LinearIndependent ℝ ![a - d, b - d, c - d] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have hrel : g 0 • (a - c) + g 1 • (b - c) + (-(g 0) - g 1 - g 2) • (d - c) = 0 := by
    simp only [smul_sub, sub_smul, neg_smul]
    have hg' : g 0 • (a - d) + g 1 • (b - d) + g 2 • (c - d) = 0 := by simpa using hg
    simp only [smul_sub] at hg'
    abel_nf at hg' ⊢; exact hg'
  have hz := hli ![g 0, g 1, -(g 0) - g 1 - g 2] (by rw [Fin.sum_univ_three]; simpa using hrel)
  have h0 : g 0 = 0 := by simpa using hz 0
  have h1 : g 1 = 0 := by simpa using hz 1
  have h2 : g 2 = 0 := by
    have hz2 := hz 2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hz2
    linarith
  intro i; fin_cases i <;> assumption

theorem p13t_hull_ky5 (a b c d x y p : V3)
    (hli : LinearIndependent ℝ ![a - d, b - d, c - d])
    (hdx : d ≠ x)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set V3))
    (hxab : x ∉ (affineSpan ℝ ({a, b} : Set V3) : Set V3))
    (hseg : d ∈ segment ℝ x y)
    (hpd : p ∈ convexHull ℝ ({a, b, c, d} : Set V3))
    (hpxy : p ∈ convexHull ℝ ({a, b, x, y} : Set V3)) :
    p ∈ convexHull ℝ ({a, b, x, d} : Set V3) := by
  have hx4 : x ∈ convexHull ℝ ({a, b, c, c} : Set V3) := by
    rwa [show ({a, b, c, c} : Set V3) = {a, b, c} by ext z; simp]
  rw [CONVEX_HULL_4] at hx4 hpxy hpd
  obtain ⟨νa, νb, νc, νc', hνa, hνb, hνc, hνc', hνsum, hxeq⟩ := hx4
  have hxrepr : x = νa • a + νb • b + (νc + νc') • c := by rw [hxeq, add_smul, add_assoc]
  obtain ⟨lA, lB, lX, lY, hlA, hlB, hlX, hlY, hlsum, hpeq⟩ := hpxy
  obtain ⟨α, β, hα, hβ, hαβ, hdiv⟩ := mem_segment_iff_div.mp hseg
  set τ : ℝ := α / (α + β)
  set η : ℝ := β / (α + β)
  have hτη : τ + η = 1 := by simp only [τ, η]; rw [← add_div, div_self hαβ.ne']
  have hηpos : 0 < η := lt_of_le_of_ne (div_nonneg hβ hαβ.le) fun h0 => hdx <| by
    have hτ1 : τ = 1 := by linarith
    rw [← hdiv, hτ1, ← h0, one_smul, zero_smul, add_zero]
  have hyeq : y = η⁻¹ • (d - τ • x) := by
    have h2 : η • y = d - τ • x := by rw [← hdiv]; abel
    rw [← h2, smul_smul, inv_mul_cancel₀ hηpos.ne', one_smul]
  set μx : ℝ := lX - lY * τ / η
  have hp1 : p = lA • a + lB • b + μx • x + (lY / η) • d := by
    rw [hpeq, hyeq, smul_smul, smul_sub, smul_smul]
    simp only [μx, sub_smul, div_eq_mul_inv, mul_comm lY, mul_assoc, mul_left_comm τ]
    abel
  have hsumμ : lA + lB + μx + lY / η = 1 := by
    have : lY / η - lY * τ / η = lY := by
      rw [show lY / η - lY * τ / η = lY * (1 - τ) / η by ring, show 1 - τ = η by linarith,
        mul_div_cancel_right₀ lY hηpos.ne']
    linarith
  obtain ⟨κa, κb, κc, κd, hκa, hκb, hκc, hκd, hκsum, hκeq⟩ := hpd
  have hp2 : p = (lA + μx * νa) • a + (lB + μx * νb) • b
      + (μx * (νc + νc')) • c + (lY / η) • d := by
    rw [hp1, hxrepr]; simp only [smul_add, add_smul, smul_smul, mul_add]; abel
  have hsum2 : (lA + μx * νa) + (lB + μx * νb) + (μx * (νc + νc')) + (lY / η) = 1 := by
    linear_combination hsumμ + μx * hνsum
  have hμν : μx * (νc + νc') = κc := (p13t_aff_coords_unique hli hsum2 hκsum hp2 hκeq).2.2.1
  have hνcpos : 0 < νc + νc' := lt_of_le_of_ne (add_nonneg hνc hνc') fun h0 => hxab <| by
    have hcz : νc + νc' = 0 := h0.symm
    have hab : x = νa • a + νb • b := by rw [hxrepr, hcz, zero_smul, add_zero]
    exact convexHull_subset_affineSpan _ (by
      rw [convexHull_pair]; exact ⟨νa, νb, hνa, hνb, by linarith, hab.symm⟩)
  rw [CONVEX_HULL_4]
  exact ⟨lA, lB, μx, lY / η, hlA, hlB, nonneg_of_mul_nonneg_left (hμν ▸ hκc) hνcpos,
    div_nonneg hlY hηpos.le, hsumμ, hp1⟩

theorem p13t_omega_coords_unique {u0 u1 u2 s1 s2 s3 p : V3}
    (hli : LinearIndependent ℝ ![u0 - u2, u1 - u2, s3 - u2])
    (hs1 : s1 = midpoint ℝ u0 u1)
    {m0 m1 m2 : ℝ} (hm2 : m2 ≠ 0) (hmsum : m0 + m1 + m2 = 1)
    (hs2 : s2 = m0 • u0 + m1 • u1 + m2 • u2)
    {k0 k1 k2 k3 l0 l1 l2 l3 : ℝ}
    (hsumk : k0 + k1 + k2 + k3 = 1) (hsuml : l0 + l1 + l2 + l3 = 1)
    (hpk : p = k0 • u0 + k1 • s1 + k2 • s2 + k3 • s3)
    (hpl : p = l0 • u0 + l1 • s1 + l2 • s2 + l3 • s3) :
    k0 = l0 ∧ k1 = l1 ∧ k2 = l2 ∧ k3 = l3 := by
  have hs1half : s1 = (1 / 2 : ℝ) • u0 + (1 / 2 : ℝ) • u1 := by
    rw [hs1, midpoint_eq_smul_add, show (⅟(2 : ℝ)) = (1 / 2 : ℝ) by norm_num, smul_add]
  have hrel' : ((k0 - l0) + (k1 - l1) / 2 + (k2 - l2) * m0) • u0
      + ((k1 - l1) / 2 + (k2 - l2) * m1) • u1
      + ((k2 - l2) * m2) • u2 + (k3 - l3) • s3 = 0 := by
    have hsub : (k0 • u0 + k1 • s1 + k2 • s2 + k3 • s3) -
        (l0 • u0 + l1 • s1 + l2 • s2 + l3 • s3) = 0 := by rw [← hpk, ← hpl, sub_self]
    rw [hs1half, hs2] at hsub
    simp only [smul_add, add_smul, sub_smul, smul_smul, div_eq_mul_inv, sub_mul, one_mul] at hsub ⊢
    abel_nf at hsub ⊢; exact hsub
  have hsum0 : ((k0 - l0) + (k1 - l1) / 2 + (k2 - l2) * m0)
      + ((k1 - l1) / 2 + (k2 - l2) * m1) + ((k2 - l2) * m2) + (k3 - l3) = 0 := by
    linear_combination hsumk - hsuml + (k2 - l2) * hmsum
  obtain ⟨hA, hB, hC, hD⟩ := p13t_aff_eq_zero hli hsum0 hrel'
  have h2eq : k2 = l2 := sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right hm2)
  rw [h2eq, sub_self, zero_mul, add_zero] at hA hB
  exact ⟨by linarith, by linarith, h2eq, by linarith⟩

theorem p13t_circ2_notMem_aff_pair (V : Set V3) (u0 u1 u2 : V3)
    (hp : Packing V) (hbar2 : barV V 2 [u0, u1, u2])
    (hlt : hl [u0, u1, u2] < Real.sqrt 2) (hu01 : u0 ≠ u1) :
    circumcenter (setOfList [u0, u1, u2]) ∉
      (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := by
  intro hmem
  obtain ⟨c, hc⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (p₁ := u0) (p₂ := u1)).mp hmem
  set cc := circumcenter (setOfList [u0, u1, u2])
  have hc' : cc = (1 - c) • u0 + c • u1 := by rw [← hc, AffineMap.lineMap_apply_module]
  have hd0 := HL_PROPERTIES V [u0, u1, u2] 2 hp hbar2 u0 (by simp [setOfList])
  have hd1 := HL_PROPERTIES V [u0, u1, u2] 2 hp hbar2 u1 (by simp [setOfList])
  have e0 : dist cc u0 = |c| * dist u1 u0 := by
    rw [hc', dist_eq_norm, dist_eq_norm,
      show (1 - c) • u0 + c • u1 - u0 = c • (u1 - u0) by simp [sub_smul, smul_sub]; abel,
      norm_smul, Real.norm_eq_abs]
  have e1 : dist cc u1 = |1 - c| * dist u1 u0 := by
    rw [hc', dist_eq_norm, dist_eq_norm,
      show (1 - c) • u0 + c • u1 - u1 = -((1 - c) • (u1 - u0)) by simp [sub_smul, smul_sub]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs]
  have habs : |c| = |1 - c| := mul_right_cancel₀ (dist_pos.mpr hu01.symm).ne' (by linarith)
  have hc12 : c = 1 / 2 := by rcases abs_eq_abs.mp habs with h | h <;> linarith
  have hstrict : hl [u0, u1] < hl [u0, u1, u2] := by
    simpa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u2).1] using
      XNHPWAB4 V [u0, u1, u2] 2 hp hbar2 hlt 1 2 (by omega) le_rfl
  rw [p13_hl_pair u0 u1, dist_comm u0 u1] at hstrict
  rw [hc12, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at e0
  linarith

/-! ## `mcell 2 ∩ mcell 3 ⊆ sltZ` -/

theorem p13t_mcell2_mcell3_subset_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (h2 : p ∈ mcell 2 V ul) (h3 : p ∈ mcell 3 V ul) : p ∈ sltZ V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rw [(MCELL_EXPLICIT 2 V _).2.2.1, mcell2] at h2
  rw [(MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3] at h3
  split_ifs at h2 with hcond2; swap; · exact absurd h2 (Set.notMem_empty _)
  split_ifs at h3 with hcond3; swap; · exact absurd h3 (Set.notMem_empty _)
  have hTR2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hbar2 : barV V 2 [u0, u1, u2] := hTR2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 _ hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := hTR2 ▸ hcond3.1
  obtain ⟨s, hseg, hdist, hsm⟩ :=
    MXI_EXPLICIT_OLD V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl hcond3.1 hcond3.2
  have h3h : p ∈ convexHull ℝ ({u0, u1, u2, s} : Set V3) := by
    have hset : setOfList (truncateSimplex 2 [u0, u1, u2, u3]) ∪ {mxi V [u0, u1, u2, u3]}
        = ({u0, u1, u2, s} : Set V3) := by rw [hTR2, ← hsm]; ext x; simp [setOfList]; tauto
    rwa [hset] at h3
  have hs2dist := p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2hull : omegaListN V [u0, u1, u2, u3] 2 ∈ convexHull ℝ ({u0, u1, u2, u2} : Set V3) := by
    rw [show ({u0, u1, u2, u2} : Set V3) = setOfList [u0, u1, u2] by ext x; simp [setOfList],
      OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3]
    exact XNHPWAB2 V [u0, u1, u2] 2 hp hbar2 h2lt
  rw [CONVEX_HULL_4] at hs2hull h3h
  obtain ⟨m0, m1, m2, m3, hm0, hm1, hm2, hm3, hmsum, hs2eq⟩ := hs2hull
  have hs2repr : omegaListN V [u0, u1, u2, u3] 2 = m0 • u0 + m1 • u1 + (m2 + m3) • u2 := by
    rw [hs2eq, add_smul, add_assoc]
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hksum, hkeq⟩ := h3h
  have hs2vor : omegaListN V [u0, u1, u2, u3] 2 ∈ voronoiList V [u0, u1, u2] :=
    hTR2 ▸ OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hb (by omega)
  have hs3vor : omegaListN V [u0, u1, u2, u3] 3 ∈ voronoiList V [u0, u1, u2] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hb le_rfl
    rw [TRUNCATE_SIMPLEX_REFL 3 _ hb.1] at h
    exact p13t_voronoiList_mono (fun x hx => by simp [setOfList] at hx ⊢; tauto) h
  obtain ⟨α, β, hα, hβ, hαβpos, hsdiv⟩ := mem_segment_iff_div.mp hseg
  set A : ℝ := α / (α + β)
  set B : ℝ := β / (α + β)
  have hA0 : 0 ≤ A := div_nonneg hα hαβpos.le
  have hB0 : 0 ≤ B := div_nonneg hβ hαβpos.le
  have hAB : A + B = 1 := by simp only [A, B]; rw [← add_div, div_self hαβpos.ne']
  have hsegdiv : s = A • omegaListN V [u0, u1, u2, u3] 2 + B • omegaListN V [u0, u1, u2, u3] 3 := hsdiv.symm
  have hsnot : s ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    p13t_notMem_aff_of_vor V u0 u1 u2 s hp hbar2
      (hsegdiv ▸ CONVEX_VORONOI_LIST V [u0, u1, u2] hs2vor hs3vor hA0 hB0 hAB)
      (by linarith)
  have hs3not : omegaListN V [u0, u1, u2, u3] 3 ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    p13t_notMem_aff_of_vor V u0 u1 u2 _ hp hbar2 hs3vor
      (by rw [(p13t_omega3_cc_dist V u0 u1 u2 u3 hs hp hb).2]; linarith [hcond3.2])
  have hdis : Disjoint ({u0, u1} : Set V3) ({s, omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
    rw [Set.disjoint_left]
    rintro x (hx1 | hx1) (hx2 | hx2)
    · exact hsnot (hx2 ▸ hx1 ▸ subset_affineSpan ℝ _ (by simp))
    · exact hs3not (hx2 ▸ hx1 ▸ subset_affineSpan ℝ _ (by simp))
    · exact hsnot (hx2 ▸ hx1 ▸ subset_affineSpan ℝ _ (by simp))
    · exact hs3not (hx2 ▸ hx1 ▸ subset_affineSpan ℝ _ (by simp))
  have h2aff : p ∈ affGe ({u0, u1} : Set V3) ({s, omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
    simpa [hdV, ← hsm] using h2.2
  rw [AFF_GE_2_2 u0 u1 s _ hdis] at h2aff
  obtain ⟨t1, t2, t3, t4, ht3, ht4, htsum, hpeq⟩ := h2aff
  have hBpos : 0 < B := lt_of_le_of_ne hB0 fun h0 => by
    have hA1 : A = 1 := by linarith
    have hs2e : s = omegaListN V [u0, u1, u2, u3] 2 := by
      rw [hsegdiv, hA1, ← h0, one_smul, zero_smul, add_zero]
    linarith [hs2e ▸ hs2dist]
  set b1 : ℝ := B⁻¹
  set r : ℝ := -(A * b1)
  have hb1B : b1 * B = 1 := inv_mul_cancel₀ hBpos.ne'
  have hs3repr : omegaListN V [u0, u1, u2, u3] 3 = b1 • s + r • omegaListN V [u0, u1, u2, u3] 2 := by
    rw [hsegdiv, smul_add, smul_smul, smul_smul, hb1B, one_smul, add_comm, ← add_assoc, ← add_smul,
      show r + b1 * A = 0 by simp only [r]; ring, zero_smul, zero_add]
  have hpc1 : p = (t1 + t4 * r * m0) • u0 + (t2 + t4 * r * m1) • u1
      + (t3 + t4 * b1) • s + (t4 * r * (m2 + m3)) • u2 := by
    rw [hpeq, hs3repr, hs2repr]; simp only [smul_add, add_smul, smul_smul, mul_add, mul_assoc]; abel
  have hpc2 : p = k0 • u0 + k1 • u1 + k3 • s + k2 • u2 := by rw [hkeq]; abel
  have hsum3 : b1 + r = 1 := by
    have : b1 + r = b1 * (1 - A) := by simp only [r]; ring
    rw [this, show 1 - A = B by linarith, hb1B]
  have hsum1 : (t1 + t4 * r * m0) + (t2 + t4 * r * m1) + (t3 + t4 * b1) + (t4 * r * (m2 + m3)) = 1 := by
    linear_combination htsum + t4 * hsum3 + t4 * r * hmsum
  obtain ⟨hu01, hu02, hu12⟩ := p13t_barV2_ne V u0 u1 u2 hbar2
  have hli := p13t_li_triple u0 u1 u2 s
    (by rw [show ({u0, u1, u2} : Set V3) = setOfList [u0, u1, u2] by ext x; simp [setOfList]]
        exact MHFTTZN1 V [u0, u1, u2] 2 hp hbar2)
    hsnot hu02 hu12
    (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp))) hu01
    (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp)))
    (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp)))
  have hcoef := (p13t_aff_coords_unique hli hsum1 (by linarith) hpc1 hpc2).2.2.2
  have hk2z : k2 = 0 := by
    have hrle : r ≤ 0 := neg_nonpos.mpr (mul_nonneg hA0 (inv_nonneg.mpr hB0))
    have : t4 * (r * (m2 + m3)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht4 (mul_nonpos_of_nonpos_of_nonneg hrle (add_nonneg hm2 hm3))
    linarith
  have hB4 : p ∈ (affineSpan ℝ ({u0, u1, s} : Set V3) : Set V3) := by
    have hdir : p - u0 ∈ (affineSpan ℝ ({u0, u1, s} : Set V3)).direction := by
      have he : p - u0 = k1 • (u1 - u0) + k3 • (s - u0) := by
        rw [hkeq, hk2z, zero_smul, add_zero, show k0 = 1 - k1 - k3 by linarith]
        simp only [sub_smul, smul_sub, one_smul]; abel
      rw [he]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))))
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))))
    simpa using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ (by simp : u0 ∈ _))
  exact Or.inl (Or.inl (Or.inl (Or.inr (by simpa [hdV, ← hsm] using hB4))))

/-! ## `mcell 0 ∩ mcell 3 ⊆ sltZ` -/

theorem p13t_mcell0_mcell3_subset_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (h0 : p ∈ mcell 0 V ul) (h3 : p ∈ mcell 3 V ul) : p ∈ sltZ V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rw [(MCELL_EXPLICIT 0 V _).1, mcell0] at h0
  rw [(MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3] at h3
  split_ifs at h3 with hcond3; swap; · exact absurd h3 (Set.notMem_empty _)
  have hTR2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hbar2 : barV V 2 [u0, u1, u2] := hTR2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 _ hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := hTR2 ▸ hcond3.1
  set s1 := omegaListN V [u0, u1, u2, u3] 1
  set s2 := omegaListN V [u0, u1, u2, u3] 2
  set s3 := omegaListN V [u0, u1, u2, u3] 3
  set s := mxi V [u0, u1, u2, u3]
  obtain ⟨s', hseg0, hdist0, hsm⟩ :=
    MXI_EXPLICIT_OLD V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl hcond3.1 hcond3.2
  have hsm' : s' = s := hsm
  have hseg : s ∈ segment ℝ s2 s3 := by rw [← hsm']; exact hseg0
  have hdist : dist u0 s = Real.sqrt 2 := by rw [← hsm']; exact hdist0
  have h3h : p ∈ convexHull ℝ ({u0, u1, u2, s} : Set V3) := by
    have hset : setOfList (truncateSimplex 2 [u0, u1, u2, u3]) ∪ {s} = ({u0, u1, u2, s} : Set V3) := by
      rw [hTR2]; ext x; simp [setOfList]; tauto
    rwa [hset] at h3
  have hfar : Real.sqrt 2 ≤ dist p u0 := by simpa [Metric.mem_ball, not_lt, hdV] using h0.2
  have hrog4 : p ∈ convexHull ℝ ({u0, s1, s2, s3} : Set V3) := by
    have h := h0.1; rw [ROGERS_EXPLICIT V _ hs hp hb] at h; exact h
  have hTR1 : truncateSimplex 1 [u0, u1, u2] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).2.1
  have hbar1 : barV V 1 [u0, u1] := hTR1 ▸ TRUNCATE_SIMPLEX_BARV V 1 2 [u0, u1, u2] hbar2 (by omega)
  have hhh : hl [u0, u1] < Real.sqrt 2 :=
    lt_of_le_of_lt (hTR1 ▸ HL_DECREASE V [u0, u1, u2] 2 1 hp hbar2 (by omega)) h2lt
  have hs1mid : s1 = midpoint ℝ u0 u1 := by
    show omegaListN V [u0, u1, u2, u3] 1 = midpoint ℝ u0 u1
    rw [OMEGA_LIST_TRUNCATE_1 V u0 u1 u2 u3, XNHPWAB1 V [u0, u1] 1 hp hbar1 hhh,
      show setOfList [u0, u1] = ({u0, u1} : Set V3) by ext x; simp [setOfList], CIRCUMCENTER_2]
  have hs2cc : s2 = circumcenter (setOfList [u0, u1, u2]) := p13t_omega2_cc V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2dist : dist u0 s2 = hl [u0, u1, u2] := p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt
  have hset2 : ({u0, u1, u2} : Set V3) = setOfList [u0, u1, u2] := by ext x; simp [setOfList]
  have hs2P : s2 ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    hs2cc ▸ hset2 ▸ BARV_CIRCUMCENTER_EXISTS V [u0, u1, u2] 2 hp hbar2
  have hs1P : s1 ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    affineSpan_mono ℝ (by intro z hz; simp at hz ⊢; tauto : ({u0, u1} : Set V3) ⊆ {u0, u1, u2})
      (convexHull_subset_affineSpan _ (hs1mid ▸ Convex.midpoint_mem (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))))
  obtain ⟨hs3cc, hd03⟩ : s3 = circumcenter (setOfList [u0, u1, u2, u3]) ∧
      dist u0 s3 = hl [u0, u1, u2, u3] := p13t_omega3_cc_dist V u0 u1 u2 u3 hs hp hb
  obtain ⟨n, hn, horth⟩ := BARV_CIRCUMCENTER_PROJECTION V [u0, u1, u2, u3] 3 2 hp hb (by omega)
  have hs3n : s3 = s2 + n := by rw [hs3cc, hn, hTR2, ← hs2cc]
  have hnne : n ≠ 0 := fun hn0 => by
    have : dist u0 s3 = dist u0 s2 := by rw [hs3n, hn0, add_zero]
    linarith [hcond3.2]
  have hnnI : 0 < inner ℝ n n := by rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hnne) 2
  have hPorthI : ∀ x ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3), inner ℝ (x - s2) n = 0 := fun x hx => by
    rw [inner_eq_dot]
    exact (ORTHOGONAL_TO_AFFINE_HULL_EQ ({u0, u1, u2} : Set V3) n).mp
      (fun v hv w hw => horth v (by rw [hTR2, ← hset2]; exact hv) w (by rw [hTR2, ← hset2]; exact hw))
      x hx s2 hs2P
  obtain ⟨α, β, hα, hβ, hαβpos, hsdiv⟩ := mem_segment_iff_div.mp hseg
  set B : ℝ := β / (α + β)
  have hB0 : 0 ≤ B := div_nonneg hβ hαβpos.le
  have hss2 : s - s2 = B • n := by
    have h1 : α / (α + β) = 1 - B := by simp only [B]; field_simp; ring
    rw [← hsdiv, h1, hs3n]; simp only [sub_smul, smul_add, one_smul]; abel
  rw [CONVEX_HULL_4] at hrog4 h3h
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hasum, haeq⟩ := hrog4
  obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hcsum, hceq⟩ := h3h
  have hdotrog : inner ℝ (p - s2) n = a3 * inner ℝ n n := by
    have hps2 : p - s2 = a0 • (u0 - s2) + a1 • (s1 - s2) + a3 • n := by
      rw [haeq, hs3n, show a2 = 1 - a0 - a1 - a3 by linarith]
      simp only [sub_smul, smul_sub, smul_add, one_smul]; abel
    rw [hps2]
    simp only [inner_add_left, real_inner_smul_left,
      hPorthI u0 (subset_affineSpan ℝ _ (by simp)), hPorthI s1 hs1P, mul_zero, zero_add]
  have hdot3 : inner ℝ (p - s2) n = (B * c3) * inner ℝ n n := by
    have hps2 : p - s2 = c0 • (u0 - s2) + c1 • (u1 - s2) + c2 • (u2 - s2) + c3 • (B • n) := by
      rw [← hss2, hceq, show c0 = 1 - c1 - c2 - c3 by linarith]
      simp only [sub_smul, smul_sub, one_smul]; abel
    rw [hps2]
    simp only [inner_add_left, real_inner_smul_left,
      hPorthI u0 (subset_affineSpan ℝ _ (by simp)),
      hPorthI u1 (subset_affineSpan ℝ _ (by simp)),
      hPorthI u2 (subset_affineSpan ℝ _ (by simp)), mul_zero, zero_add, mul_assoc]
    ring
  have ha3le : a3 ≤ B := by
    have ha3eq : a3 = B * c3 := mul_right_cancel₀ hnnI.ne' (hdotrog.symm.trans hdot3)
    rw [ha3eq]; exact mul_le_of_le_one_right hB0 (by linarith)
  -- Orthogonal decomposition of `p - u0` along `s1 - s2`, `u0 - s1`, and `n`
  obtain ⟨m, hm, hmorth⟩ := BARV_CIRCUMCENTER_PROJECTION V [u0, u1, u2] 2 1 hp hbar2 (by omega)
  have hs2m : s2 = s1 + m := by
    rw [hs2cc, hm, hTR1, show setOfList [u0, u1] = ({u0, u1} : Set V3) by ext x; simp [setOfList],
      CIRCUMCENTER_2, ← hs1mid]
  have hperp_yz : inner ℝ (s1 - s2) (u0 - s1) = 0 := by
    have hm0 : inner ℝ m (u1 - u0) = 0 := by
      rw [inner_eq_dot, dotProduct_comm]
      exact hmorth u1 (by rw [hTR1]; simp [setOfList]) u0 (by rw [hTR1]; simp [setOfList])
    rw [show s1 - s2 = -m by rw [hs2m]; abel,
      show u0 - s1 = (-(1 / 2 : ℝ)) • (u1 - u0) by
        rw [hs1mid, left_sub_midpoint, show (⅟(2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
          show u0 - u1 = -(u1 - u0) by abel, smul_neg, neg_smul],
      real_inner_smul_right, inner_neg_left, hm0, neg_zero, mul_zero]
  have hYaddZ : ‖u0 - s2‖ ^ 2 = ‖s1 - s2‖ ^ 2 + ‖u0 - s1‖ ^ 2 := by
    rw [show u0 - s2 = (s1 - s2) + (u0 - s1) by abel, norm_add_sq_real, hperp_yz, mul_zero, add_zero]
  set q : V3 := (a0 + a1 - 1) • (s1 - s2) + (a0 - 1) • (u0 - s1)
  have hp_u0 : p - u0 = q + a3 • n := by
    rw [haeq, hs3n, show a2 = 1 - a0 - a1 - a3 by linarith]
    simp only [q, add_smul, sub_smul, smul_add, smul_sub, one_smul]; abel
  have hqn : inner ℝ q n = 0 := by
    have hu01n : inner ℝ (u0 - s1) n = 0 := by
      rw [show u0 - s1 = (u0 - s2) - (s1 - s2) by abel, inner_sub_left,
        hPorthI u0 (subset_affineSpan ℝ _ (by simp)), hPorthI s1 hs1P, sub_zero]
    simp only [q, inner_add_left, real_inner_smul_left, hPorthI s1 hs1P, hu01n, mul_zero, add_zero]
  have hdistp : dist p u0 ^ 2 = ‖q‖ ^ 2 + a3 ^ 2 * ‖n‖ ^ 2 := by
    rw [dist_eq_norm, hp_u0, norm_add_sq_real, real_inner_smul_right, hqn, mul_zero, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha3, mul_pow]
  have hnormq : ‖q‖ ^ 2 = (a0 + a1 - 1) ^ 2 * ‖s1 - s2‖ ^ 2 + (a0 - 1) ^ 2 * ‖u0 - s1‖ ^ 2 := by
    simp only [q, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hperp_yz,
      mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsnorm : dist u0 s ^ 2 = ‖u0 - s2‖ ^ 2 + B ^ 2 * ‖n‖ ^ 2 := by
    rw [dist_eq_norm, show u0 - s = (u0 - s2) - B • n by rw [← hss2]; abel, norm_sub_sq_real,
      real_inner_smul_right, hPorthI u0 (subset_affineSpan ℝ _ (by simp)), mul_zero, mul_zero,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB0, mul_pow]
  have hcA : (a0 + a1 - 1) ^ 2 ≤ 1 := by nlinarith only [ha0, ha1, ha2, ha3, hasum]
  have hcB : (a0 - 1) ^ 2 ≤ 1 := by nlinarith only [ha0, ha1, ha2, ha3, hasum]
  have hqle1 : (a0 + a1 - 1) ^ 2 * ‖s1 - s2‖ ^ 2 ≤ ‖s1 - s2‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hcA
  have hqle2 : (a0 - 1) ^ 2 * ‖u0 - s1‖ ^ 2 ≤ ‖u0 - s1‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hcB
  have h1 : a3 ^ 2 * ‖n‖ ^ 2 ≤ B ^ 2 * ‖n‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha3 ha3le 2) (sq_nonneg _)
  have hfar2 : 2 ≤ dist p u0 ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith only [hfar, hsq2, hnn]
  have hdist2 : dist u0 s ^ 2 = 2 := by rw [hdist, Real.sq_sqrt (by norm_num)]
  have hAeq : (a0 + a1 - 1) ^ 2 * ‖s1 - s2‖ ^ 2 = ‖s1 - s2‖ ^ 2 := by
    linarith only [hdistp, hnormq, hsnorm, hYaddZ, hqle1, hqle2, h1, hfar2, hdist2]
  have hBeq : (a0 - 1) ^ 2 * ‖u0 - s1‖ ^ 2 = ‖u0 - s1‖ ^ 2 := by
    linarith only [hdistp, hnormq, hsnorm, hYaddZ, hqle1, hqle2, h1, hfar2, hdist2]
  have hu0s1_ne : ‖u0 - s1‖ ^ 2 ≠ 0 := fun h0 => by
    have hz : u0 = s1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have h12 : u0 = u1 := by
      have := congrArg (fun v => (2 : ℝ) • v) (hz.trans hs1mid)
      rw [midpoint_eq_smul_add, smul_smul, show (2 : ℝ) * ⅟(2 : ℝ) = 1 by norm_num, one_smul] at this
      have : u0 + u0 = u0 + u1 := by simpa [two_smul] using this
      exact add_left_cancel this
    exact (p13t_barV2_ne V u0 u1 u2 hbar2).1 h12
  have ha0z : a0 = 0 := by
    have hsqB : (a0 - 1) ^ 2 = 1 := mul_right_cancel₀ hu0s1_ne (by simpa using hBeq)
    rcases sq_eq_one_iff.mp hsqB with h | h <;> linarith only [h, ha0, ha1, ha2, ha3, hasum]
  have ha1s : a1 • (s1 - s2) = 0 := by
    by_cases hY0 : ‖s1 - s2‖ ^ 2 = 0
    · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hY0), smul_zero]
    · have hsqA : (a0 + a1 - 1) ^ 2 = 1 := mul_right_cancel₀ hY0 (by simpa using hAeq)
      have ha1z : a1 = 0 := by rcases sq_eq_one_iff.mp hsqA with h | h <;> linarith only [h, ha0z, ha1, ha2, ha3, hasum]
      rw [ha1z, zero_smul]
  have hpseg : p = (1 - a3) • s2 + a3 • s3 := by
    have hq_eq : q = -(u0 - s2) := by
      simp only [q, ha0z, zero_add, zero_sub, neg_one_smul, sub_smul, one_smul, ha1s, zero_sub]
      abel
    have : p - u0 = s2 - u0 + a3 • n := by rw [hp_u0, hq_eq]; abel
    rw [show p = (p - u0) + u0 by abel, this, hs3n, sub_smul, smul_add, one_smul]; abel
  have hB5 : p ∈ convexHull ℝ ({s2, s3} : Set V3) := by
    rw [convexHull_pair]
    exact ⟨1 - a3, a3, by linarith only [ha0, ha1, ha2, hasum], ha3, by ring, hpseg.symm⟩
  exact Or.inl (Or.inl (Or.inr hB5))

end Kepler.Text
