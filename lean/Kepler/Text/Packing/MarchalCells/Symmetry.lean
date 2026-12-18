module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Fan.Polytope
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

@[expose] public section

/-!
# Marchal-Cell Permutation Symmetries and Vertex Characterization (`RVFXZBU`, `HDTFNFZ`, `YNHYJIT`)

Port of Flyspeck `packing/RVFXZBU.hl`, `packing/HDTFNFZ.hl`, and `packing/YNHYJIT.hl`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ### Tail-fixed permutation kit -/

private theorem mem_iff_getD {α : Type*} [Inhabited α] {ul : List α} {x : α} :
    x ∈ ul ↔ ∃ k, k < ul.length ∧ ul.getD k default = x := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, by simpa [List.getD_eq_getElem?_getD, hk] using h⟩,
    fun ⟨k, hk, h⟩ => ⟨k, hk, by simpa [List.getD_eq_getElem?_getD, hk] using h⟩⟩

private theorem perm_lt_iff {p : Equiv.Perm ℕ} {i : ℕ}
    (hperm : permutes p (Set.Icc 0 (i - 1))) (hfix : ∀ j, i ≤ j → p j = j) (m : ℕ) :
    m < i ↔ p m < i := by
  constructor
  · intro hm
    have hp := (hperm m).mp ⟨Nat.zero_le _, by omega⟩
    simp only [Set.mem_Icc] at hp
    omega
  · intro hm
    by_contra hge
    rw [hfix m (by omega)] at hm
    omega

private theorem perm_symm_lt {p : Equiv.Perm ℕ} {i : ℕ}
    (hfix : ∀ j, i ≤ j → p j = j) {m : ℕ} (hm : m < i) : p.symm m < i := by
  by_contra hge
  have h1 := hfix (p.symm m) (by omega)
  rw [Equiv.apply_symm_apply] at h1
  omega

private theorem toFinset_leftActionList_fix {p : Equiv.Perm ℕ} {ul : List V3} {i : ℕ}
    (hlen : ul.length = i) (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j) :
    ((leftActionList p ul).toFinset : Set V3) = (ul.toFinset : Set V3) := by
  ext x
  simp only [Finset.mem_coe, List.mem_toFinset, leftActionList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, hx⟩
    exact mem_iff_getD.2 ⟨p.symm j, hlen ▸ perm_symm_lt hfix (hlen ▸ hj), hx⟩
  · intro hx
    obtain ⟨k, hk, hkx⟩ := mem_iff_getD.1 hx
    exact ⟨p k, hlen ▸ (perm_lt_iff hperm hfix k).1 (hlen ▸ hk), by rwa [Equiv.symm_apply_apply]⟩

private theorem leftActionList_refl {α : Type*} [Inhabited α] (ul : List α) :
    leftActionList (Equiv.refl ℕ) ul = ul := by
  apply List.ext_get
  · simp [leftActionList]
  · intro n _ h2; simp [leftActionList, h2]

private theorem eq_refl_of_fix {p : Equiv.Perm ℕ}
    (h0 : p 0 = 0) (hfix : ∀ j, 1 ≤ j → p j = j) : p = Equiv.refl ℕ :=
  Equiv.ext fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact h0
    · simpa using hfix j hj

private theorem perm_pair_cases {p : Equiv.Perm ℕ}
    (hperm : permutes p (Set.Icc 0 1)) (hfix : ∀ j, 2 ≤ j → p j = j) :
    p = Equiv.refl ℕ ∨
      ∀ u0 u1 u2 u3 : V3, leftActionList p [u0, u1, u2, u3] = [u1, u0, u2, u3] := by
  have hp0 : p 0 ≤ 1 := ((hperm 0).mp ⟨Nat.zero_le _, by omega⟩).2
  have hp1 : p 1 ≤ 1 := ((hperm 1).mp ⟨Nat.zero_le _, by omega⟩).2
  have hne : p 0 ≠ p 1 := fun h => absurd (p.injective h) (by decide)
  rcases Nat.eq_zero_or_pos (p 0) with h0 | h0pos
  · left
    exact eq_refl_of_fix h0 fun j hj => by
      rcases Nat.lt_or_ge j 2 with hlt | hge
      · have : j = 1 := by omega
        subst this; omega
      · exact hfix j hge
  · right
    have h0 : p 0 = 1 := by omega
    have h1 : p 1 = 0 := by omega
    have hs0 : p.symm 0 = 1 := by rw [← h1, Equiv.symm_apply_apply]
    have hs1 : p.symm 1 = 0 := by rw [← h0, Equiv.symm_apply_apply]
    have hs2 : p.symm 2 = 2 := p.symm_apply_eq.mpr (hfix 2 le_rfl).symm
    have hs3 : p.symm 3 = 3 := p.symm_apply_eq.mpr (hfix 3 (by omega)).symm
    intro u0 u1 u2 u3
    simp [leftActionList, List.range_succ, hs0, hs1, hs2, hs3]

/-! ### Voronoi & `{0,1}`-swap invariance kit -/

private theorem closestPoint_congr {K : Set V3} {x x' : V3}
    (h : ∀ y ∈ K, dist x y = dist x' y) : closestPoint K x = closestPoint K x' := by
  refine congrArg Classical.epsilon (funext fun y => propext ?_)
  constructor <;> rintro ⟨hy, hmin⟩ <;> refine ⟨hy, fun z hz => ?_⟩
  · rw [← h y hy, ← h z hz]; exact hmin z hz
  · rw [h y hy, h z hz]; exact hmin z hz

private theorem voronoiList_eq_of_toFinset {V : Set V3} {ul vl : List V3}
    (h : (ul.toFinset : Set V3) = (vl.toFinset : Set V3)) : voronoiList V ul = voronoiList V vl :=
  congrArg (voronoiSet V) h

private theorem toFinset_swap_head {a b : V3} {l : List V3} :
    ((a :: b :: l).toFinset : Set V3) = ((b :: a :: l).toFinset : Set V3) := by
  ext x; simp; tauto

private theorem voronoiList_mono {V : Set V3} {ul vl : List V3}
    (hsub : (ul.toFinset : Set V3) ⊆ (vl.toFinset : Set V3)) : voronoiList V vl ⊆ voronoiList V ul := by
  intro x hx
  refine Set.mem_sInter.2 fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := hw
  exact Set.mem_sInter.1 hx _ ⟨v, hsub hv, rfl⟩

private theorem voronoiList_dist_eq {V : Set V3} {ul : List V3} {a b x : V3}
    (hx : x ∈ voronoiList V ul) (ha : a ∈ (ul.toFinset : Set V3)) (hb : b ∈ (ul.toFinset : Set V3))
    (haV : a ∈ V) (hbV : b ∈ V) : dist x a = dist x b :=
  le_antisymm
    ((Set.mem_sInter.1 hx _ ⟨a, ha, rfl⟩) b hbV)
    ((Set.mem_sInter.1 hx _ ⟨b, hb, rfl⟩) a haV)

private theorem seg_dist_eq {a b x y : V3} (h1 : dist a x = dist a y)
    (h2 : dist b x = dist b y) {p : V3} (hp : p ∈ segment ℝ a b) : dist p x = dist p y := by
  change a ∈ bis x y at h1
  change b ∈ bis x y at h2
  change p ∈ bis x y
  rw [BIS_EQ_HYPERPLANE] at h1 h2 ⊢
  obtain ⟨α, β, _, _, hαβ, rfl⟩ := hp
  simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
  linear_combination α * h1 + β * h2 + hαβ * ((y : Fin 3 → ℝ) ⬝ᵥ y - (x : Fin 3 → ℝ) ⬝ᵥ x)

private theorem omegaListN1_swap (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    omegaListN V [u1, u0, u2, u3] 1 = omegaListN V [u0, u1, u2, u3] 1 := by
  show closestPoint (voronoiList V (truncateSimplex 1 [u1, u0, u2, u3])) u1 =
    closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3])) u0
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2,
    (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2,
    voronoiList_eq_of_toFinset toFinset_swap_head]
  refine closestPoint_congr fun y hy => ?_
  rw [dist_comm u1 y, dist_comm u0 y]
  exact (voronoiList_dist_eq hy (by simp) (by simp) hu0 hu1).symm

private theorem omegaListN2_swap (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    omegaListN V [u1, u0, u2, u3] 2 = omegaListN V [u0, u1, u2, u3] 2 := by
  show closestPoint (voronoiList V (truncateSimplex 2 [u1, u0, u2, u3]))
      (omegaListN V [u1, u0, u2, u3] 1) =
    closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 1)
  rw [omegaListN1_swap V u0 u1 u2 u3 hu0 hu1,
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2,
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2,
    voronoiList_eq_of_toFinset toFinset_swap_head]

private theorem omegaListN3_swap (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    omegaListN V [u1, u0, u2, u3] 3 = omegaListN V [u0, u1, u2, u3] 3 := by
  show closestPoint (voronoiList V (truncateSimplex 3 [u1, u0, u2, u3]))
      (omegaListN V [u1, u0, u2, u3] 2) =
    closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 2)
  rw [omegaListN2_swap V u0 u1 u2 u3 hu0 hu1,
    TRUNCATE_SIMPLEX_EXPLICIT_3 u1 u0 u2 u3,
    TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3,
    voronoiList_eq_of_toFinset toFinset_swap_head]

private theorem mxi_congr {V : Set V3} {ul xl : List V3}
    (hhl2 : hl (truncateSimplex 2 xl) = hl (truncateSimplex 2 ul))
    (hω2 : omegaListN V xl 2 = omegaListN V ul 2)
    (hω3 : omegaListN V xl 3 = omegaListN V ul 3)
    (hseg : ∀ q ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3),
      dist q (hdV xl) = dist q (hdV ul)) :
    mxi V xl = mxi V ul := by
  unfold mxi
  rw [hhl2, hω2, hω3]
  split_ifs with hcond
  · rfl
  · refine congrArg Classical.epsilon (funext fun q => propext ?_)
    rw [convexHull_pair]
    exact ⟨fun ⟨hq, hd⟩ => ⟨hq, by rwa [← hseg q hq]⟩,
      fun ⟨hq, hd⟩ => ⟨hq, by rwa [hseg q hq]⟩⟩

private theorem mxi_swap (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hbar : barV V 3 [u0, u1, u2, u3]) :
    mxi V [u1, u0, u2, u3] = mxi V [u0, u1, u2, u3] := by
  have hω2 : omegaListN V [u0, u1, u2, u3] 2 ∈ voronoiList V [u0, u1] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hbar (by omega)
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
    exact voronoiList_mono (by simp [Set.subset_def]) h
  have hω3 : omegaListN V [u0, u1, u2, u3] 3 ∈ voronoiList V [u0, u1] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hbar le_rfl
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3] at h
    exact voronoiList_mono (by simp [Set.subset_def]) h
  refine mxi_congr ?_ (omegaListN2_swap V u0 u1 u2 u3 hu0 hu1)
    (omegaListN3_swap V u0 u1 u2 u3 hu0 hu1) fun q hq => ?_
  · simp only [hl, (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2]
    exact congrArg radV toFinset_swap_head
  · exact seg_dist_eq
      (voronoiList_dist_eq hω2 (by simp) (by simp) hu1 hu0)
      (voronoiList_dist_eq hω3 (by simp) (by simp) hu1 hu0) hq

private theorem mcell2_swap (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hbar : barV V 3 [u0, u1, u2, u3]) :
    mcell 2 V [u1, u0, u2, u3] = mcell 2 V [u0, u1, u2, u3] := by
  have hhl1 : hl (truncateSimplex 1 [u1, u0, u2, u3]) = hl (truncateSimplex 1 [u0, u1, u2, u3]) := by
    simp only [hl, (TRUNCATE_SIMPLEX_EXPLICIT_1 _ _ _ _).2.2]
    exact congrArg radV toFinset_swap_head
  have hhl0 : hl [u1, u0, u2, u3] = hl [u0, u1, u2, u3] := congrArg radV toFinset_swap_head
  simp only [mcell, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
    mcell2, List.tail_cons, hdV, List.headD_cons, hhl1, hhl0]
  split_ifs
  · rw [mxi_swap V u0 u1 u2 u3 hu0 hu1 hbar, omegaListN3_swap V u0 u1 u2 u3 hu0 hu1,
      Set.inter_comm (rconeGe u1 u0 _) (rconeGe u0 u1 _), Set.pair_comm u1 u0]
  · rfl

/-! ### The `S₃` left-action kit -/

private theorem permutes_four {p : Equiv.Perm ℕ} (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) : permutes p {i : ℕ | i < 4} := by
  intro x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    by_cases hx3 : x < 3
    · have hp := (hperm x).1 ⟨Nat.zero_le _, by omega⟩
      exact Nat.lt_of_le_of_lt hp.2 (by decide)
    · have : x = 3 := by omega
      subst this; rw [hfix 3 le_rfl]; decide
  · intro hpx
    by_contra hx
    rw [hfix x (by omega)] at hpx
    omega

private theorem leftActionList_four (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3) :
    leftActionList p [u0, u1, u2, u3] =
      [[u0, u1, u2, u3].getD (p.symm 0) default, [u0, u1, u2, u3].getD (p.symm 1) default,
       [u0, u1, u2, u3].getD (p.symm 2) default, [u0, u1, u2, u3].getD (p.symm 3) default] := by
  simp [leftActionList, List.range_succ]

private theorem getD_symm_mem {p : Equiv.Perm ℕ} (u0 u1 u2 u3 : V3)
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) {j : ℕ} (hj : j < 3) :
    [u0, u1, u2, u3].getD (p.symm j) default ∈ ({u0, u1, u2} : Set V3) := by
  have hs := perm_symm_lt hfix hj
  interval_cases h : p.symm j <;> simp

private theorem toFinset_trunc2_leftAction {p : Equiv.Perm ℕ} (u0 u1 u2 u3 : V3)
    (hperm : permutes p (Set.Icc 0 2)) (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) :
    ((truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])).toFinset : Set V3) = {u0, u1, u2} := by
  rw [leftActionList_four, (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2]
  ext x
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact getD_symm_mem u0 u1 u2 u3 hfix (by decide)
    · exact getD_symm_mem u0 u1 u2 u3 hfix (by decide)
    · exact getD_symm_mem u0 u1 u2 u3 hfix (by decide)
  · have hmem : ∀ k < 3, ∃ j < 3, [u0, u1, u2, u3].getD (p.symm j) default =
        [u0, u1, u2, u3].getD k default := fun k hk =>
      ⟨p k, Nat.lt_of_le_of_lt ((hperm k).1 ⟨Nat.zero_le _, by omega⟩).2 (by decide),
        by rw [Equiv.symm_apply_apply]⟩
    rintro (rfl | rfl | rfl)
    · obtain ⟨j, hj, he⟩ := hmem 0 (by decide)
      interval_cases j
      · exact Or.inl he.symm
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr he.symm)
    · obtain ⟨j, hj, he⟩ := hmem 1 (by decide)
      interval_cases j
      · exact Or.inl he.symm
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr he.symm)
    · obtain ⟨j, hj, he⟩ := hmem 2 (by decide)
      interval_cases j
      · exact Or.inl he.symm
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr he.symm)

private theorem affDim_voronoiList_pair (V : Set V3) (a b : V3)
    (hp : Packing V) (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b)
    (hhl : hl [a, b] < Real.sqrt 2) :
    affDim (voronoiList V [a, b]) = 2 := by
  have hpair : ([a, b].toFinset : Set V3) = ({a, b} : Set V3) := by simp
  have hsub : ([a, b].toFinset : Set V3) ⊆ V := by rw [hpair]; exact Set.pair_subset ha hb
  have hind : ¬ affineDependent (([a, b].toFinset : Set V3)) := by
    rw [affineDependent, not_not, hpair]
    have : Fintype ↥({a, b} : Set V3) := (Set.toFinite _).fintype
    have hcard : Fintype.card ↥({a, b} : Set V3) = 0 + 2 := by
      have hn : Nat.card ({a, b} : Set V3) = 2 := by
        change ({a, b} : Set V3).ncard = 2
        rw [Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]
      rw [Nat.card_eq_fintype_card] at hn; omega
    rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ
      (fun x : ↥({a, b} : Set V3) => (x : V3)) hcard, Subtype.range_coe,
      vectorSpan_pair, finrank_span_singleton (show (a -ᵥ b : V3) ≠ 0 from sub_ne_zero.mpr hne)]
    norm_num
  rw [YIFVQDV_lemma_aff_dim V [a, b] hp hsub hind hhl]
  have hinter : (⋂₀ {bis (hdV [a, b]) v | v ∈ ([a, b].toFinset : Set V3)}) = bis a b := by
    ext q
    simp only [hdV, List.headD_cons, hpair, Set.mem_sInter, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h _ ⟨b, Or.inr rfl, rfl⟩,
      fun h _ ⟨w, hw, hwT⟩ => hwT ▸ hw.elim (fun hwa => hwa ▸ rfl) (fun hwb => hwb ▸ h)⟩
  rw [hinter, BIS_EQ_HYPERPLANE]
  have heq : {x : V3 | 2 * ((b - a) ⬝ᵥ x) = b ⬝ᵥ b - a ⬝ᵥ a} =
      {x : V3 | (b - a) ⬝ᵥ x = (b ⬝ᵥ b - a ⬝ᵥ a) / 2} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [heq]
  exact affDim_hyperplane (sub_ne_zero.mpr (Ne.symm hne)) _

private theorem barV_three_leftAction {V : Set V3} {ul : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hperm : permutes p (Set.Icc 0 2)) (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) :
    barV V 3 (leftActionList p ul) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
  set yl := leftActionList p [u0, u1, u2, u3] with hyl
  set g : ℕ → V3 := fun j => [u0, u1, u2, u3].getD (p.symm j) default
  have hyllen : yl.length = 4 := by rw [hyl, LENGTH_LEFT_ACTION_LIST]; rfl
  have hyl_exp : yl = [g 0, g 1, g 2, g 3] := leftActionList_four p u0 u1 u2 u3
  have hVsub : ([u0, u1, u2, u3].toFinset : Set V3) ⊆ V := BARV_SUBSET V 3 _ hbar
  have htri : ({u0, u1, u2} : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by simp
  have htriV : ({u0, u1, u2} : Set V3) ⊆ V := fun x hx =>
    hVsub (by simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢; tauto)
  have hg0V : g 0 ∈ V := htriV (getD_symm_mem u0 u1 u2 u3 hfix (by decide))
  have hg1V : g 1 ∈ V := htriV (getD_symm_mem u0 u1 u2 u3 hfix (by decide))
  have hg01 : g 0 ≠ g 1 := fun he =>
    (CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT [u0, u1, u2, u3]
      (BARV_IMP_LENGTH_EQ_CARD V _ 3 hpack hbar).2 (p.symm 0) (p.symm 1)
      (by have := perm_symm_lt hfix (m := 0) (by decide); change p.symm 0 < 4; omega)
      (by have := perm_symm_lt hfix (m := 1) (by decide); change p.symm 1 < 4; omega)
      (fun h => absurd (p.symm.injective h) (by decide))) he
  have hbar2 : barV V 2 [u0, u1, u2] := by
    have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hbar (by decide)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
  have hhl2 : hl [g 0, g 1] < Real.sqrt 2 := by
    have hsub_t : ([g 0, g 1].toFinset : Set V3) ⊆ ({u0, u1, u2} : Set V3) := by
      intro x hx
      rcases (by simpa using hx : x = g 0 ∨ x = g 1) with rfl | rfl
      · exact getD_symm_mem u0 u1 u2 u3 hfix (by decide)
      · exact getD_symm_mem u0 u1 u2 u3 hfix (by decide)
    have hrad := RADV_MONO ({u0, u1, u2} : Set V3) (([g 0, g 1].toFinset : Set V3))
      (htri ▸ BARV_AFFINE_INDEPENDENT V [u0, u1, u2] 2 hpack hbar2)
      hsub_t (fun h => by
        have hm : g 0 ∈ ([g 0, g 1].toFinset : Set V3) := by simp
        rw [h] at hm; exact hm)
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h1
    exact lt_of_le_of_lt hrad (by rwa [htri])
  have hsetf : (yl.toFinset : Set V3) = ([u0, u1, u2, u3].toFinset : Set V3) :=
    SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p (by simpa using permutes_four hperm hfix)
  refine ⟨hyllen, ?_⟩
  rintro vl ⟨hinit, hpos⟩
  have hle : vl.length ≤ 4 := by have := INITIAL_SUBLIST_LENGTH_LE hinit; omega
  have hvltrunc := INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX hinit (by omega : 1 ≤ vl.length)
  refine ⟨by omega, fun x hx => hVsub (hsetf ▸ SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit hx), ?_⟩
  interval_cases hlen : vl.length
  · have hv : vl = [g 0] := by
      rw [hvltrunc.1]; change truncateSimplex 0 yl = [g 0]
      rw [hyl_exp, TRUNCATE_0_EQ_HEAD _ (by simp)]; rfl
    rw [hv, VORONOI_LIST_SING, AFF_DIM_VORONOI_CLOSED V (g 0) hpack]; norm_num
  · have hv : vl = [g 0, g 1] := by
      rw [hvltrunc.1]; change truncateSimplex 1 yl = [g 0, g 1]
      rw [hyl_exp]; exact (TRUNCATE_SIMPLEX_EXPLICIT_1 (g 0) (g 1) (g 2) (g 3)).2.2
    rw [hv, affDim_voronoiList_pair V (g 0) (g 1) hpack hg0V hg1V hg01 hhl2]; norm_num
  · have hset3 : (vl.toFinset : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by
      rw [hvltrunc.1, hyl, toFinset_trunc2_leftAction u0 u1 u2 u3 hperm hfix, htri]
    rw [voronoiList_eq_of_toFinset hset3]
    exact (hbar2.2 [u0, u1, u2] ⟨INITIAL_SUBLIST_REFL _, by simp⟩).2.2
  · have hv : vl = yl := by
      rw [hvltrunc.1]; exact TRUNCATE_SIMPLEX_REFL 3 yl hyllen
    rw [hv, voronoiList_eq_of_toFinset hsetf]
    exact (hbar.2 [u0, u1, u2, u3] ⟨INITIAL_SUBLIST_REFL _, by simp⟩).2.2

private theorem omega2_eq_circumcenter (V : Set V3) (u0 u1 u2 u3 : V3)
    (hpack : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (h1 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2) :
    omegaListN V [u0, u1, u2, u3] 2 = circumcenter (((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3)) := by
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h1 ⊢
  have hbar2 : barV V 2 [u0, u1, u2] := by
    have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by decide)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
  rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3, XNHPWAB1 V [u0, u1, u2] 2 hpack hbar2 h1]

private theorem omega3_eq_of_set {V : Set V3} {wl zl : List V3}
    (hlen : wl.length = 4) (hlen2 : zl.length = 4)
    (hset : (wl.toFinset : Set V3) = (zl.toFinset : Set V3))
    (hω2 : omegaListN V wl 2 = omegaListN V zl 2) :
    omegaListN V wl 3 = omegaListN V zl 3 := by
  show closestPoint (voronoiList V (truncateSimplex 3 wl)) (omegaListN V wl 2) =
    closestPoint (voronoiList V (truncateSimplex 3 zl)) (omegaListN V zl 2)
  rw [TRUNCATE_SIMPLEX_REFL 3 wl hlen, TRUNCATE_SIMPLEX_REFL 3 zl hlen2,
    hω2, voronoiList_eq_of_toFinset hset]

/-- HOL `LEFT_ACTION_LIST_PROPERTIES` (marchal2.hl:4460-4474): the `S₃` action on
`leftActionList p ul` preserves `barV V 3`, the omega points 2 and 3, and `mxi`. -/
theorem LEFT_ACTION_LIST_PROPERTIES {V : Set V3} {ul xl : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hsat : saturated V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hxl : xl = leftActionList p ul) :
    barV V 3 xl ∧
      omegaListN V xl 2 = omegaListN V ul 2 ∧
      omegaListN V xl 3 = omegaListN V ul 3 ∧
      mxi V xl = mxi V ul := by
  subst hxl
  have _ := hsat; have _ := h2
  have hbxl := barV_three_leftAction hpack hbar h1 hperm hfix
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
  obtain ⟨w0, w1, w2, w3, hwl⟩ := BARV_3_EXPLICIT V (leftActionList p [u0, u1, u2, u3]) hbxl
  rw [hwl] at hbxl ⊢
  have hset_pref3 : ([w0, w1, w2].toFinset : Set V3) = ({u0, u1, u2} : Set V3) := by
    rw [← (TRUNCATE_SIMPLEX_EXPLICIT_2 w0 w1 w2 w3).2, ← hwl]
    exact toFinset_trunc2_leftAction u0 u1 u2 u3 hperm hfix
  have hset_pref3u : ([u0, u1, u2].toFinset : Set V3) = ({u0, u1, u2} : Set V3) := by
    ext x; simp
  have hset_tr2 : ((truncateSimplex 2 [w0, w1, w2, w3]).toFinset : Set V3) =
      ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 w0 w1 w2 w3).2,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, hset_pref3, hset_pref3u]
  have hset_full : ([w0, w1, w2, w3].toFinset : Set V3) = ([u0, u1, u2, u3].toFinset : Set V3) := by
    rw [← hwl]
    exact SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p
      (by simpa using permutes_four hperm hfix)
  have hhl2 : hl (truncateSimplex 2 [w0, w1, w2, w3]) =
      hl (truncateSimplex 2 [u0, u1, u2, u3]) := congrArg radV hset_tr2
  have hω2 : omegaListN V [w0, w1, w2, w3] 2 = omegaListN V [u0, u1, u2, u3] 2 := by
    rw [omega2_eq_circumcenter V w0 w1 w2 w3 hpack hbxl (hhl2.symm ▸ h1),
      omega2_eq_circumcenter V u0 u1 u2 u3 hpack hbar h1, hset_tr2]
  have hω3 : omegaListN V [w0, w1, w2, w3] 3 = omegaListN V [u0, u1, u2, u3] 3 :=
    omega3_eq_of_set hbxl.1 hbar.1 hset_full hω2
  have htriV : ({u0, u1, u2} : Set V3) ⊆ V := fun x hx =>
    BARV_SUBSET V 3 _ hbar (by simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  have hw0_tri : w0 ∈ ({u0, u1, u2} : Set V3) := hset_pref3 ▸ (by simp)
  have hw0V : w0 ∈ V := htriV hw0_tri
  have hu0V : u0 ∈ V := htriV (by simp)
  have hw0_pref : w0 ∈ ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, hset_pref3u]; exact hw0_tri
  have hu0_pref : u0 ∈ ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]; simp
  have hmxi : mxi V [w0, w1, w2, w3] = mxi V [u0, u1, u2, u3] :=
    mxi_congr hhl2 hω2 hω3 fun q hq => seg_dist_eq
      (voronoiList_dist_eq (OMEGA_LIST_N_IN_VORONOI_LIST V _ 3 2 hbar (by decide))
        hw0_pref hu0_pref hw0V hu0V)
      (voronoiList_dist_eq (OMEGA_LIST_N_IN_VORONOI_LIST V _ 3 3 hbar le_rfl)
        (by rw [TRUNCATE_SIMPLEX_EXPLICIT_3, ← hset_full]; simp)
        (by rw [TRUNCATE_SIMPLEX_EXPLICIT_3]; simp) hw0V hu0V)
      hq
  exact ⟨hbxl, hω2, hω3, hmxi⟩

/-! ## RVFXZBU: cell invariance under the left action -/

/-- HOL `RVFXZBU_concl` (RVFXZBU.hl:32-36): permuting the first `i` points
of a `barV V 3` list by `p` leaves the cell `mcell i` unchanged. -/
theorem RVFXZBU {V : Set V3} {ul : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hi : i ∈ ({0, 1, 2, 3, 4} : Set ℕ))
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j) :
    mcell i V (leftActionList p ul) = mcell i V ul := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · rw [eq_refl_of_fix (hfix 0 le_rfl) (fun j _ => hfix j (Nat.zero_le j)), leftActionList_refl]
  · have h0 : p 0 = 0 := by
      have hp0 := (hperm 0).mp ⟨le_rfl, le_rfl⟩
      simp only [Set.mem_Icc] at hp0; omega
    rw [eq_refl_of_fix h0 hfix, leftActionList_refl]
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rcases perm_pair_cases hperm hfix with rfl | hswap
    · rw [leftActionList_refl]
    · have hVsub := BARV_SUBSET V 3 _ hbar
      rw [hswap u0 u1 u2 u3]
      exact mcell2_swap V u0 u1 u2 u3 (hVsub (by simp)) (hVsub (by simp)) hbar
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    have hsetFull : ((leftActionList p [u0, u1, u2, u3]).toFinset : Set V3) = ([u0, u1, u2, u3].toFinset : Set V3) :=
      SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p (by simpa using permutes_four hperm hfix)
    have hsetTr2 : ((truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])).toFinset : Set V3) =
        ((truncateSimplex 2 [u0, u1, u2, u3]).toFinset : Set V3) := by
      rw [toFinset_trunc2_leftAction u0 u1 u2 u3 hperm hfix,
        (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
      ext x; simp
    have hhlFull : hl (leftActionList p [u0, u1, u2, u3]) = hl [u0, u1, u2, u3] :=
      congrArg radV hsetFull
    have hhlTr2 : hl (truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])) =
        hl (truncateSimplex 2 [u0, u1, u2, u3]) := congrArg radV hsetTr2
    simp only [mcell, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, mcell3, hhlTr2, hhlFull]
    split_ifs with hcond
    · obtain ⟨-, -, -, hmxi⟩ :=
        LEFT_ACTION_LIST_PROPERTIES (V := V) (p := p) hpack hsat hbar hcond.1 hcond.2 hperm hfix rfl
      rw [hsetTr2, hmxi]
    · rfl
  · have hset := toFinset_leftActionList_fix hbar.1 hperm hfix
    have hhl : hl (leftActionList p ul) = hl ul := congrArg radV hset
    simp only [mcell, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, mcell4, hhl, hset]

/-! ## HDTFNFZ: vertices of a non-null cell -/

/-- HOL `HDTFNFZ_concl` (HDTFNFZ.hl:32-38): for a non-null cell, `VX V X = V ∩ X`. -/
theorem HDTFNFZ {V : Set V3} {ul : List V3} {k : ℕ} {v : V3} {X : Set V3}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hX : X = mcell k V ul) (hnull : ¬nullSet X) :
    VX V X = V ∩ X := by
  classical
  let _ := v
  have hwit : (min k 4 : ℕ) ≤ 4 ∧ barV V 3 ul ∧ X = mcell (min k 4) V ul := by
    refine ⟨Nat.min_le_right k 4, hbar, ?_⟩
    rcases le_or_gt k 4 with hle | hgt
    · rwa [min_eq_left hle]
    · rw [min_eq_right (by omega : 4 ≤ k), hX]
      simp [mcell, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
  set pp := cellParams V X
  have hsel : pp.1 ≤ 4 ∧ barV V 3 pp.2 ∧ X = mcell pp.1 V pp.2 :=
    Classical.epsilon_spec
      (p := fun p : ℕ × List V3 => p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2)
      ⟨(min k 4, ul), hwit⟩
  have hXne : X ≠ ∅ := fun he => hnull (by rw [nullSet, he]; exact MeasureTheory.measure_empty)
  by_cases hm0 : pp.1 = 0
  · have hvx : VX V X = ∅ := by simp [VX, hnull, hm0, pp]
    rw [hvx, hsel.2.2, hm0]
    exact (LEPJBDJ_0 V pp.2 hsat hpack hsel.2.1).symm
  · have hne : mcell pp.1 V pp.2 ≠ ∅ := hsel.2.2 ▸ hXne
    have hvx : VX V X = ((truncateSimplex (pp.1 - 1) pp.2).toFinset : Set V3) := by
      simp [VX, hnull, hm0, pp]
    rw [hvx, hsel.2.2]
    exact (LEPJBDJ V pp.2 pp.1 hsat hpack hsel.2.1 (by omega) hsel.1 hne).symm

/-! ## YNHYJIT: left-action invariance of omega points -/

/-- HOL `YNHYJIT_concl` (YNHYJIT.hl:33-40): when the level `i-1` truncation is small and the
whole simplex is large, the left action of a permutation of `0..i-1` preserves `barV` and the
omega points at levels `i-1..3`. -/
theorem YNHYJIT {V : Set V3} {ul vl : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hi : i ∈ ({2, 3, 4} : Set ℕ))
    (h1 : hl (truncateSimplex (i - 1) ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j)
    (hvl : vl = leftActionList p ul) :
    barV V 3 vl ∧
      ∀ j : ℕ, i - 1 ≤ j → j ≤ 3 → omegaListN V vl j = omegaListN V ul j := by
  subst hvl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rcases perm_pair_cases hperm hfix with rfl | hswap
    · rw [leftActionList_refl]; exact ⟨hbar, fun _ _ _ => rfl⟩
    · have hVsub := BARV_SUBSET V 3 _ hbar
      have hu0 : u0 ∈ V := hVsub (by simp)
      have hu1 : u1 ∈ V := hVsub (by simp)
      rw [hswap u0 u1 u2 u3]
      refine ⟨⟨rfl, ?_⟩, fun j hj1 hj3 => ?_⟩
      · rintro wl ⟨hinit, hpos⟩
        have hle : wl.length ≤ 4 := INITIAL_SUBLIST_LENGTH_LE hinit
        have htr := INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX hinit hpos
        refine ⟨by omega,
          fun x hx => hVsub (toFinset_swap_head ▸ SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit hx), ?_⟩
        interval_cases hlen : wl.length
        · have hv : wl = [u1] := by
            rw [htr.1]; change truncateSimplex 0 [u1, u0, u2, u3] = [u1]
            rw [TRUNCATE_0_EQ_HEAD _ (by simp)]; rfl
          rw [hv, VORONOI_LIST_SING, AFF_DIM_VORONOI_CLOSED V u1 hpack]; norm_num
        · rw [htr.1, (TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2,
            voronoiList_eq_of_toFinset toFinset_swap_head]
          exact (hbar.2 [u0, u1] ⟨INITIAL_SUBLIST_APPEND [u0, u1] [u2, u3], by simp⟩).2.2
        · rw [htr.1, (TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2,
            voronoiList_eq_of_toFinset toFinset_swap_head]
          exact (hbar.2 [u0, u1, u2] ⟨INITIAL_SUBLIST_APPEND [u0, u1, u2] [u3], by simp⟩).2.2
        · rw [htr.1]; change affDim (voronoiList V (truncateSimplex 3 [u1, u0, u2, u3])) + 4 = 4
          rw [TRUNCATE_SIMPLEX_REFL 3 _ (by simp), voronoiList_eq_of_toFinset toFinset_swap_head]
          exact (hbar.2 [u0, u1, u2, u3] ⟨INITIAL_SUBLIST_REFL _, by simp⟩).2.2
      · interval_cases j
        · exact omegaListN1_swap V u0 u1 u2 u3 hu0 hu1
        · exact omegaListN2_swap V u0 u1 u2 u3 hu0 hu1
        · exact omegaListN3_swap V u0 u1 u2 u3 hu0 hu1
  · obtain ⟨hbxl, hω2, hω3, -⟩ :=
      LEFT_ACTION_LIST_PROPERTIES (V := V) (p := p) hpack hsat hbar h1 h2 hperm hfix rfl
    refine ⟨hbxl, fun j hj1 hj3 => ?_⟩
    interval_cases j
    · exact hω2
    · exact hω3
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3] at h1
    linarith

end Kepler.Text
