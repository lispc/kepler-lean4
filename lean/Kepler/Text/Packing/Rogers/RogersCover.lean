module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Packing.Rogers.VoronoiFacets
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rogers Simplices: `ODIGPXU`, `DUUNHOR`, and Circumcenter `OAPVION1..3` (`Rogers.hl`, Part 1B)

Port of Flyspeck `packing/Rogers.hl` (lines 1256–4046).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical EuclideanGeometry

/-! ## Rogers.hl:1256-1681 — Voronoi cells, ODIGPXU, omega/truncate kit -/

/-- Rogers.hl:1256 `VORONOI_CLOSED_EQ_LEMMA`. -/
theorem VORONOI_CLOSED_EQ_LEMMA (V : Set V3) (u v : V3) (_hP : Packing V) (hu : u ∈ V)
    (_hv : v ∈ V) (h : voronoiClosed V u = voronoiClosed V v) : u = v := by
  have h1 := (CENTER_IN_VORONOI_CELL V u).1
  rw [h] at h1
  exact dist_le_zero.mp (by simpa using h1 u hu)

/-- Auxiliary: `closest_point K x = x` when `x ∈ K`. -/
theorem CLOSEST_POINT_MEM (K : Set V3) (x : V3) (hx : x ∈ K) : closestPoint K x = x := by
  have h := Classical.epsilon_spec
    (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z)
    ⟨x, hx, fun _ _ => by rw [dist_self]; exact dist_nonneg⟩
  exact (dist_le_zero.mp ((h.2 x hx).trans (by rw [dist_self]))).symm

/-- Rogers.hl:1342 `OMEGA_LIST_N_EQ`. -/
theorem OMEGA_LIST_N_EQ (V : Set V3) (ul : List V3) (i : ℕ)
    (h : omegaListN V ul i ∈ voronoiList V (truncateSimplex (i + 1) ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i :=
  CLOSEST_POINT_MEM _ _ h

/-- Rogers.hl:1267 `ODIGPXU_lemma`. -/
theorem ODIGPXU_lemma (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (_hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s ≤ t := by
  by_contra hcon
  have hst : t < s := lt_of_not_ge hcon
  have hsnz : s ≠ 0 := hs.ne'
  have hq2 : q = (1 - t / s) • p0 + (t / s) • p := smul_right_injective V3 hsnz <| by
    dsimp only
    have hsq : s • q = (s - t) • p0 + t • p := by
      have e1 : s • q + (1 - s) • p0 = (1 - t) • p0 + t • p := by rw [heq]; abel
      linear_combination (norm := module) e1
    rw [hsq, smul_add, smul_smul, smul_smul, show s * (1 - t / s) = s - t by field_simp,
      mul_div_cancel₀ _ hsnz]
  have hseg : q ∈ openSegment ℝ p0 p :=
    ⟨1 - t / s, t / s, sub_pos.mpr ((div_lt_one hs).mpr hst), div_pos ht hs, by ring, hq2.symm⟩
  exact hf (Or.inr (h2.1.2.2 p0 p q hp0 (h1.1.1 hp) hq hseg).1)

/-- Rogers.hl:1321 `ODIGPXU`. -/
theorem ODIGPXU (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s = t :=
  le_antisymm (ODIGPXU_lemma P f f' p0 p q t s hP hp0 hf h1 h2 hp hq ht hs heq)
    (ODIGPXU_lemma P f' f p0 q p s t hP hp0 (Set.union_comm f f' ▸ hf) h2 h1 hq hp hs ht heq.symm)

/-- Rogers.hl:1462 `VORONOI_SET_SUBSET`. -/
theorem VORONOI_SET_SUBSET (V : Set V3) (s t : Set V3) (h : s ⊆ t) :
    voronoiSet V t ⊆ voronoiSet V s := by
  rintro x hx _ ⟨v, hv, rfl⟩
  exact hx _ ⟨v, h hv, rfl⟩

private theorem initialSublist_truncate_truncate (ul : List V3) {i j : ℕ} (hij : i ≤ j)
    (hj : j + 1 ≤ ul.length) :
    initialSublist (truncateSimplex i ul) (truncateSimplex j ul) := by
  rw [← TRUNCATE_TRUNCATE_SIMPLEX ul i j hij hj]
  exact ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST i _ _).mp
    ⟨rfl, by rw [LENGTH_TRUNCATE_SIMPLEX j ul hj]; omega⟩).1

private theorem voronoiList_initialSublist_mono (V : Set V3) (t u : List V3)
    (h : initialSublist t u) : voronoiList V u ⊆ voronoiList V t :=
  VORONOI_SET_SUBSET V (setOfList t) (setOfList u) (SET_OF_LIST_INITIAL_SUBLIST_SUBSET h)

/-- Rogers.hl:1360 `OMEGA_LIST_N_IN_FACET`. -/
theorem OMEGA_LIST_N_IN_FACET (V : Set V3) (ul : List V3) (k i : ℕ) (hP : Packing V)
    (hs : saturated V) (hbar : barV V k ul) (hik : i < k) :
    ∃ F : Set V3, FacetOf F (voronoiList V (truncateSimplex i ul)) ∧
      voronoiList V (truncateSimplex (i + 1) ul) = F ∧
      ∀ j, i < j → j ≤ k → omegaListN V ul j ∈ F := by
  have hkle := BARV_IMP_K_LE_3 V ul k hbar
  refine ⟨voronoiList V (truncateSimplex (i + 1) ul), ?_, rfl, fun j hj hjk =>
    voronoiList_initialSublist_mono V _ _ (initialSublist_truncate_truncate ul (by omega)
      (by have := hbar.1; omega)) (OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)⟩
  rw [IDBEZAL V (truncateSimplex i ul) i _ hs hP (TRUNCATE_SIMPLEX_BARV V i k ul hbar (by omega))
    (by omega)]
  exact ⟨truncateSimplex (i + 1) ul, rfl, TRUNCATE_SIMPLEX_BARV V (i + 1) k ul hbar (by omega),
    TRUNCATE_TRUNCATE_SIMPLEX ul i (i + 1) (by omega) (by have := hbar.1; omega)⟩

/-- Rogers.hl:1433 `OMEGA_LIST_N_IN_VORONOI_LIST_GEN`. -/
theorem OMEGA_LIST_N_IN_VORONOI_LIST_GEN (V : Set V3) (ul : List V3) (k i j : ℕ)
    (_hP : Packing V) (_hs : saturated V) (hbar : barV V k ul) (hij : i ≤ j) (hjk : j ≤ k) :
    omegaListN V ul j ∈ voronoiList V (truncateSimplex i ul) :=
  voronoiList_initialSublist_mono V _ _
    (initialSublist_truncate_truncate ul hij (by have := hbar.1; omega))
    (OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)

/-- Rogers.hl:1468 `TRUNCATE_SIMPLEX_SUBSET`. -/
theorem TRUNCATE_SIMPLEX_SUBSET (ul : List V3) (i j : ℕ) (hji : j ≤ i)
    (hi : i + 1 ≤ ul.length) :
    setOfList (truncateSimplex j ul) ⊆ setOfList (truncateSimplex i ul) :=
  SET_OF_LIST_INITIAL_SUBLIST_SUBSET (initialSublist_truncate_truncate ul hji hi)

/-- Rogers.hl:1484 `OMEGA_LIST_N_EQ_GEN`. -/
theorem OMEGA_LIST_N_EQ_GEN (V : Set V3) (ul : List V3) (k i j : ℕ) (_hP : Packing V)
    (_hs : saturated V) (hbar : barV V k ul) (hij : i < j) (hjk : j ≤ k)
    (hmem : omegaListN V ul i ∈ voronoiList V (truncateSimplex j ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i :=
  OMEGA_LIST_N_EQ V ul i <| voronoiList_initialSublist_mono V _ _
    (initialSublist_truncate_truncate ul (by omega) (by have := hbar.1; omega)) hmem

/-- Rogers.hl:1551 `SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET`. -/
theorem SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET (ul : List V3) (k : ℕ)
    (h : k + 1 ≤ ul.length) : setOfList (truncateSimplex k ul) ⊆ setOfList ul :=
  SET_OF_LIST_INITIAL_SUBLIST_SUBSET
    ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST k (truncateSimplex k ul) ul).mp ⟨rfl, h⟩).1

/-- Rogers.hl:1641 `VORONOI_LIST_AFF_DIM`. -/
theorem VORONOI_LIST_AFF_DIM (V : Set V3) (ul : List V3) (k i : ℕ) (hbar : barV V k ul)
    (hi : i ≤ k) : affDim (voronoiList V (truncateSimplex i ul)) = 3 - i :=
  AFF_DIM_VORONOI_LIST V (truncateSimplex i ul) i (TRUNCATE_SIMPLEX_BARV V i k ul hbar hi)

/-- Rogers.hl:1499 `CARD_LE_3`. -/
theorem CARD_LE_3 {α : Type*} (s : Set α) (h1 : s ≠ ∅) (h2 : s.Finite)
    (h3 : Nat.card s ≤ 3) : ∃ x y z : α, s = {x, y, z} := by
  classical
  let := h2.fintype
  have hle : h2.toFinset.card ≤ 3 := by rwa [h2.card_toFinset, ← Nat.card_eq_fintype_card]
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp h1
  have hxF : x ∈ h2.toFinset := h2.mem_toFinset.mpr hx
  have hins : h2.toFinset = insert x (h2.toFinset.erase x) := (Finset.insert_erase hxF).symm
  have hgc := Finset.card_erase_of_mem hxF
  rcases (by omega : (h2.toFinset.erase x).card = 0 ∨ (h2.toFinset.erase x).card = 1 ∨
      (h2.toFinset.erase x).card = 2) with h0 | h1' | h2'
  · exact ⟨x, x, x, by rw [← h2.coe_toFinset, hins, Finset.card_eq_zero.mp h0]; simp⟩
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1'
    exact ⟨x, y, y, by rw [← h2.coe_toFinset, hins, hy]; simp⟩
  · obtain ⟨y, z, -, hyz⟩ := Finset.card_eq_two.mp h2'
    exact ⟨x, y, z, by rw [← h2.coe_toFinset, hins, hyz]; simp⟩

/-! ## Rogers.hl:1521-1681 — dimension/coplanarity; Rogers.hl:1682 DUUNHOR -/

private theorem p6b_affineSpan_subset {s t : Set V3} {p : V3} (hps : p ∈ s) (hpt : p ∈ t)
    (hdir : vectorSpan ℝ s ≤ vectorSpan ℝ t) : s ⊆ (affineSpan ℝ t : Set V3) := fun x hx => by
  have hv := AffineSubspace.vadd_mem_of_mem_direction
    (direction_affineSpan ℝ t ▸ hdir (vsub_mem_vectorSpan ℝ hx hps))
    (SetLike.mem_coe.mpr (mem_affineSpan ℝ hpt))
  rwa [vsub_vadd] at hv

private theorem p6b_finrank_sup_le (M N : Submodule ℝ V3) :
    Module.finrank ℝ ↥(M ⊔ N) ≤ Module.finrank ℝ ↥M + Module.finrank ℝ ↥N := by
  have := Submodule.finrank_sup_add_finrank_inf_eq M N; omega

private theorem p6b_span_two_of_finrank {W : Submodule ℝ V3}
    (hfr : Module.finrank ℝ ↥W ≤ 2) :
    ∃ d : Fin 2 → V3, W ≤ Submodule.span ℝ (Set.range d) := by
  classical
  set B := Module.finBasis ℝ ↥W
  set n := Module.finrank ℝ ↥W
  set g : Fin n → V3 := fun j => (B j : V3)
  set d : Fin 2 → V3 := fun i => if h : (i : ℕ) < n then g ⟨i, h⟩ else 0
  refine ⟨d, ?_⟩
  have hspan : W = Submodule.span ℝ (Set.range g) := by
    conv_lhs => rw [← Submodule.map_subtype_top W, ← B.span_eq, LinearMap.map_span]
    congr 1; ext z; simp [g]
  rw [hspan]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, lt_of_lt_of_le i.isLt hfr⟩, by simp [d, i.isLt]⟩

/-- Rogers.hl:1521 `AFF_DIM_LE_2_IMP_COPLANAR`. -/
theorem AFF_DIM_LE_2_IMP_COPLANAR (s : Set V3) (h : affDim s ≤ 2) : Coplanar s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p0, hp0s⟩
  · exact ⟨0, 0, 0, Set.empty_subset _⟩
  · simp only [affDim, Set.Nonempty.ne_empty ⟨p0, hp0s⟩, ↓reduceIte] at h
    obtain ⟨d, hd⟩ := p6b_span_two_of_finrank (Int.ofNat_le.mp h)
    refine ⟨p0, p0 + d 0, p0 + d 1, p6b_affineSpan_subset hp0s (by simp) (hd.trans ?_)⟩
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show p0 ∈ ({p0, p0 + d 0, p0 + d 1} : Set V3) by simp)]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨p0 + d i, by fin_cases i <;> simp, by simp [vsub_eq_sub]⟩

/-- Rogers.hl:1559 `ROGERS_AFF_DIM_FULL`. -/
theorem ROGERS_AFF_DIM_FULL (V : Set V3) (ul : List V3) (hbar : barV V 3 ul)
    (hdim : affDim (rogers V ul) = 3) :
    ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → omegaListN V ul i ≠ omegaListN V ul j := by
  classical
  have h4len : ul.length = 4 := hbar.1
  intro i j hi4 hj4 hij hcol
  set u := omegaListN V ul i
  set S : Set V3 := omegaListN V ul '' {k : ℕ | k < 4}
  set TT : Finset ℕ := ((Finset.range 4).erase i).erase j
  have hTTcard : TT.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_range.2 hj4⟩),
      Finset.card_erase_of_mem (Finset.mem_range.2 hi4)]; simp
  have h2 : vectorSpan ℝ S ≤ Submodule.span ℝ ↑(TT.image fun k => omegaListN V ul k -ᵥ u) := by
    rw [vectorSpan_eq_span_vsub_set_right_ne ℝ (show u ∈ S from ⟨i, hi4, rfl⟩)]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨⟨m, hm4, rfl⟩, hxne⟩, rfl⟩
    have hmi : m ≠ i := fun h => hxne (by simp [h, u])
    have hmj : m ≠ j := fun h => hxne (by simp [h, hcol, u])
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨m,
      Finset.mem_erase.2 ⟨hmj, Finset.mem_erase.2 ⟨hmi, Finset.mem_range.2 hm4⟩⟩, rfl⟩)
  have hmono : vectorSpan ℝ (convexHull ℝ S) ≤ vectorSpan ℝ S := by
    have h := vectorSpan_mono ℝ (convexHull_subset_affineSpan (𝕜 := ℝ) S)
    rwa [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan] at h
  have h3 : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ S)) ≤ 2 := by
    have hF : Module.finrank ℝ (Submodule.span ℝ (↑(TT.image fun k => omegaListN V ul k -ᵥ u) : Set V3)) ≤
        (TT.image fun k => omegaListN V ul k -ᵥ u).card := finrank_span_finset_le_card _
    exact (Submodule.finrank_mono (hmono.trans h2)).trans (hF.trans (Finset.card_image_le.trans_eq hTTcard))
  have hcne : convexHull ℝ S ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨u, subset_convexHull ℝ S ⟨i, hi4, rfl⟩⟩
  have hrogers : rogers V ul = convexHull ℝ S := by rw [rogers, h4len]
  rw [hrogers, affDim] at hdim
  simp only [hcne, ↓reduceIte] at hdim
  omega

/-- Rogers.hl:1657 `AFF_DIM_FINITE_UNION_LE`. -/
theorem AFF_DIM_FINITE_UNION_LE (s t : Set V3) (hs : s.Finite) :
    affDim (s ∪ t) ≤ (Nat.card s : ℤ) + affDim t := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨y0, hy0s⟩
  · rw [Set.empty_union]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · have hsne : s ≠ ∅ := Set.Nonempty.ne_empty ⟨y0, hy0s⟩
    let := hs.fintype
    set A : Finset V3 := (hs.toFinset.erase y0).image (· -ᵥ y0)
    have hcard : Nat.card s = hs.toFinset.card := by rw [Nat.card_eq_fintype_card, hs.card_toFinset]
    have hAcard : (A.card : ℤ) ≤ (Nat.card s : ℤ) - 1 := by
      have h1 : A.card ≤ (hs.toFinset.erase y0).card := Finset.card_image_le
      have h2 := Finset.card_erase_add_one (hs.mem_toFinset.mpr hy0s)
      omega
    have hAdiff : ∀ x ∈ s, (x -ᵥ y0 : V3) ∈ Submodule.span ℝ (A : Set V3) := fun x hx => by
      by_cases hxy : x = y0
      · subst hxy; simp
      · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
          ⟨x, Finset.mem_erase.2 ⟨hxy, hs.mem_toFinset.mpr hx⟩, rfl⟩))
    rcases t.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · rw [Set.union_empty, affDim_empty, affDim]
      simp only [hsne, ↓reduceIte]
      rw [vectorSpan_eq_span_vsub_set_right ℝ hy0s]
      have hsub : Submodule.span ℝ ((· -ᵥ y0) '' s) ≤ Submodule.span ℝ (A : Set V3) :=
        Submodule.span_le.mpr fun _ ⟨x, hx, hEq⟩ => hEq ▸ hAdiff x hx
      have hfr := (Submodule.finrank_mono hsub).trans (finrank_span_finset_le_card A)
      omega
    · have htne : t ≠ ∅ := Set.Nonempty.ne_empty ⟨x0, hx0⟩
      set M : Submodule ℝ V3 :=
        Submodule.span ℝ (A : Set V3) ⊔ vectorSpan ℝ t ⊔ Submodule.span ℝ ({x0 -ᵥ y0} : Set V3)
      have hA_le : Submodule.span ℝ (A : Set V3) ≤ M := le_sup_left.trans le_sup_left
      have hT_le : vectorSpan ℝ t ≤ M := le_sup_right.trans le_sup_left
      have hD_le : Submodule.span ℝ ({x0 -ᵥ y0} : Set V3) ≤ M := le_sup_right
      have hkey : vectorSpan ℝ (s ∪ t) ≤ M := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨p, hp, q, hq, rfl⟩
        dsimp only
        have hxy : (x0 -ᵥ y0 : V3) ∈ M := hD_le (Submodule.subset_span rfl)
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · rw [show (p -ᵥ q : V3) = (p -ᵥ y0) - (q -ᵥ y0) by simp [vsub_eq_sub]]
          exact M.sub_mem (hA_le (hAdiff p hp)) (hA_le (hAdiff q hq))
        · rw [show (p -ᵥ q : V3) = (p -ᵥ y0) - (x0 -ᵥ y0) - (q -ᵥ x0) by simp only [vsub_eq_sub]; abel]
          exact M.sub_mem (M.sub_mem (hA_le (hAdiff p hp)) hxy)
            (hT_le (vsub_mem_vectorSpan ℝ hq hx0))
        · rw [show (p -ᵥ q : V3) = (p -ᵥ x0) + (x0 -ᵥ y0) - (q -ᵥ y0) by simp only [vsub_eq_sub]; abel]
          exact M.sub_mem (M.add_mem (hT_le (vsub_mem_vectorSpan ℝ hp hx0)) hxy)
            (hA_le (hAdiff q hq))
        · exact hT_le (vsub_mem_vectorSpan ℝ hp hq)
      have hfrD : Module.finrank ℝ (Submodule.span ℝ ({x0 -ᵥ y0} : Set V3)) ≤ 1 := by
        by_cases h0 : (x0 -ᵥ y0 : V3) = 0
        · rw [h0, Submodule.span_singleton_eq_bot.mpr rfl]; simp
        · exact (finrank_span_singleton h0).le
      have hfrM : Module.finrank ℝ M ≤ A.card + Module.finrank ℝ (vectorSpan ℝ t) + 1 := by
        have e1 := p6b_finrank_sup_le (Submodule.span ℝ (A : Set V3) ⊔ vectorSpan ℝ t)
          (Submodule.span ℝ ({x0 -ᵥ y0} : Set V3))
        have e2 := p6b_finrank_sup_le (Submodule.span ℝ (A : Set V3)) (vectorSpan ℝ t)
        have hAfr : Module.finrank ℝ (Submodule.span ℝ (A : Set V3)) ≤ A.card :=
          finrank_span_finset_le_card A
        show Module.finrank ℝ ↥(Submodule.span ℝ (A : Set V3) ⊔ vectorSpan ℝ t ⊔
          Submodule.span ℝ ({x0 -ᵥ y0} : Set V3)) ≤ _
        omega
      have hunion : (s ∪ t) ≠ ∅ := Set.Nonempty.ne_empty ⟨y0, Set.mem_union_left _ hy0s⟩
      simp only [affDim, hunion, htne, ↓reduceIte]
      have hmono := (Submodule.finrank_mono hkey).trans hfrM
      omega

/-- Rogers.hl:1682 `DUUNHOR`. -/
theorem DUUNHOR (V : Set V3) (ul vl : List V3) (hP : Packing V) (hs : saturated V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl) (hne : rogers V ul ≠ rogers V vl) :
    Coplanar (rogers V ul ∩ rogers V vl) :=
  DUUNHOR_concl V ul vl hP hs hul hvl hne

/-! ## Rogers.hl:3106-4046 — linear algebra and circumcenter kit -/

/-- Rogers.hl:3106 `AFFINE_INDEPENDENT_IMP_INDEPENDENT`. -/
theorem AFFINE_INDEPENDENT_IMP_INDEPENDENT (S : Set V3) (hS : ¬affineDependent S) :
    ∀ x ∈ S, LinearIndependent ℝ (fun y : (S \ {x} : Set V3) => (y : V3) - x) := fun x hx => by
  rw [affineDependent, not_not, affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) hx] at hS
  have hcoee : ((fun v : ↥((· -ᵥ x) '' (S \ {x})) => (v : V3)) ∘
      Equiv.Set.image (· - x) (S \ {x}) sub_left_injective) =
      (fun y : (S \ {x} : Set V3) => (y : V3) - x) := by funext y; rfl
  exact (linearIndependent_equiv' (Equiv.Set.image (· - x) (S \ {x}) sub_left_injective) hcoee).mpr hS

/-- Rogers.hl:3141 `ORTHOGONAL_TO_SPAN_EXISTS`. -/
theorem ORTHOGONAL_TO_SPAN_EXISTS (s t : Set V3)
    (h1 : s ⊆ (Submodule.span ℝ t : Set V3))
    (h2 : Module.finrank ℝ (Submodule.span ℝ s) < Module.finrank ℝ (Submodule.span ℝ t)) :
    ∃ v : V3, v ≠ 0 ∧ v ∈ Submodule.span ℝ t ∧ ∀ x ∈ s, x ⬝ᵥ v = 0 := by
  have hKfr := Submodule.finrank_add_inf_finrank_orthogonal' (Submodule.span_le.2 h1)
    (by omega : Module.finrank ℝ (Submodule.span ℝ s) +
      (Module.finrank ℝ (Submodule.span ℝ t) - Module.finrank ℝ (Submodule.span ℝ s)) =
      Module.finrank ℝ (Submodule.span ℝ t))
  have hKne : ((Submodule.span ℝ s)ᗮ ⊓ Submodule.span ℝ t : Submodule ℝ V3) ≠ ⊥ := fun hc => by
    rw [hc, finrank_bot] at hKfr; omega
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  exact ⟨v, hv0, hvK.2, fun x hx =>
    (inner_eq_dot x v).symm.trans ((Submodule.mem_orthogonal _ v).1 hvK.1 x (Submodule.subset_span hx))⟩

/-- Rogers.hl:3286 `ORTHOGONAL_TO_ALL_IMP_ZERO`. -/
theorem ORTHOGONAL_TO_ALL_IMP_ZERO (v : V3) (s : Set V3)
    (h1 : v ∈ Submodule.span ℝ s) (h2 : ∀ x ∈ s, v ⬝ᵥ x = 0) : v = 0 := by
  have hss : Submodule.span ℝ s ≤ LinearMap.ker (innerSL ℝ v).toLinearMap :=
    Submodule.span_le.mpr fun x hx => by
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      rw [inner_eq_dot]; exact h2 x hx
  exact inner_self_eq_zero.mp (hss h1)

/-- Rogers.hl:3224 `INDEPENDENT_EXPLICIT_NUMSEG`. -/
theorem INDEPENDENT_EXPLICIT_NUMSEG (v : ℕ → V3) (f : ℕ → ℝ) (n : ℕ)
    (_h1 : ∀ i j : ℕ, i ∈ Finset.Icc 1 n → j ∈ Finset.Icc 1 n → v i = v j → i = j)
    (h2 : LinearIndependent ℝ (fun i : (Finset.Icc (1 : ℕ) n : Finset ℕ) => v (i : ℕ)))
    (h3 : (∑ i ∈ Finset.Icc (1 : ℕ) n, f i • v (i : ℕ)) = 0) :
    ∀ i ∈ Finset.Icc (1 : ℕ) n, f i = 0 := fun i hi =>
  Fintype.linearIndependent_iff.mp h2 (fun j => f j)
    (by rwa [Finset.sum_coe_sort (Finset.Icc 1 n) (fun j => f j • v j)]) ⟨i, hi⟩

/-- Rogers.hl:3325 `UNIQUE_SOLUTION_lemma`. -/
theorem UNIQUE_SOLUTION_lemma (S : Set V3) (b : V3 → ℝ)
    (hS : LinearIndependent ℝ (fun x : S => (x : V3))) :
    ∃! p : V3, p ∈ Submodule.span ℝ S ∧ ∀ x ∈ S, p ⬝ᵥ x = b x := by
  classical
  let : Fintype ↥S := hS.setFinite.fintype
  have hfrU : Module.finrank ℝ (Submodule.span ℝ S) = Fintype.card ↥S := by
    have h := finrank_span_eq_card hS; rwa [Subtype.range_coe] at h
  let g : Submodule.span ℝ S →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun p x => inner ℝ (p : V3) (x : V3)
      map_add' := fun p q => funext fun x => by simp [inner_add_left]
      map_smul' := fun r p => funext fun x => by simp [real_inner_smul_left] }
  have hkinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    exact Subtype.ext <| ORTHOGONAL_TO_ALL_IMP_ZERO p S p.2 fun x hx =>
      (inner_eq_dot _ _).symm.trans (congrFun hp ⟨x, hx⟩)
  have hsurj : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_pi ℝ, hfrU])).1 hkinj
  obtain ⟨p, hp⟩ := hsurj (fun x : ↥S => b x)
  have hpPair : ∀ x ∈ S, (p : V3) ⬝ᵥ x = b x := fun x hx =>
    (inner_eq_dot _ _).symm.trans (congrFun hp ⟨x, hx⟩)
  refine ⟨p, ⟨p.2, hpPair⟩, fun q ⟨hqU, hq⟩ => sub_eq_zero.mp <|
    ORTHOGONAL_TO_ALL_IMP_ZERO (q - p) S (Submodule.sub_mem _ hqU p.2) fun x hx => ?_⟩
  rw [← inner_eq_dot, inner_sub_left, inner_eq_dot, inner_eq_dot, hq x hx, hpPair x hx, sub_self]

/-- Rogers.hl:3609 `UNIQUE_SOLUTION_AFFINE_INDEPENDENT`. -/
theorem UNIQUE_SOLUTION_AFFINE_INDEPENDENT (S : Set V3) (b : V3 → ℝ)
    (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    ∃! p : V3, p ∈ (affineSpan ℝ S : Set V3) ∧
      ∀ x ∈ S, ∀ y ∈ S, p ⬝ᵥ (x - y) = b x - b y := by
  classical
  obtain ⟨s0, hs0⟩ := Set.ne_empty_iff_nonempty.mp h1
  have hli := AFFINE_INDEPENDENT_IMP_INDEPENDENT S h2 s0 hs0
  set T0 : Set V3 := (· - s0) '' (S \ {s0})
  have hT0li : LinearIndependent ℝ (fun w : T0 => (w : V3)) :=
    (linearIndependent_equiv' (Equiv.Set.image (· - s0) (S \ {s0}) sub_left_injective) rfl).mp hli
  set cb : V3 → ℝ := fun w => b (w + s0) - b s0 - inner ℝ s0 w
  obtain ⟨q, ⟨hqmem, hqpair⟩, hquniq⟩ := UNIQUE_SOLUTION_lemma T0 cb hT0li
  have hspanT0 : Submodule.span ℝ T0 = vectorSpan ℝ S := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hs0]
    refine le_antisymm (Submodule.span_le.2 fun _ ⟨x, hx, hEq⟩ => hEq ▸ Submodule.subset_span ⟨x, hx.1, rfl⟩)
      (Submodule.span_le.2 fun _ ⟨x, hx, hEq⟩ => ?_)
    subst hEq; by_cases hxs : x = s0
    · subst hxs; simp
    · exact Submodule.subset_span ⟨x, ⟨hx, hxs⟩, rfl⟩
  refine ⟨s0 + q, ⟨?_, ?_⟩, ?_⟩
  · have hdir : (s0 + q -ᵥ s0 : V3) ∈ (affineSpan ℝ S).direction := by
      rw [direction_affineSpan, ← hspanT0]; simpa [vsub_eq_sub] using hqmem
    have hv := AffineSubspace.vadd_mem_of_mem_direction hdir (SetLike.mem_coe.mpr (mem_affineSpan ℝ hs0))
    rwa [vsub_vadd] at hv
  · have hpairI : ∀ z ∈ S, inner ℝ (s0 + q) (z - s0) = b z - b s0 := fun z hz => by
      by_cases hz0 : z = s0
      · subst hz0; simp
      · have hqp : inner ℝ q (z - s0) = cb (z - s0) :=
          (inner_eq_dot _ _).trans (hqpair (z - s0) ⟨z, ⟨hz, hz0⟩, rfl⟩)
        rw [inner_add_left, hqp]; simp only [cb, sub_add_cancel]; ring
    intro x hx y hy
    rw [← inner_eq_dot]
    change inner ℝ (s0 + q) (x - y) = b x - b y
    rw [show x - y = (x - s0) - (y - s0) by abel, inner_sub_right, hpairI x hx, hpairI y hy]; ring
  · rintro p' ⟨hp'mem, hp'pair⟩
    have hq'mem : p' -ᵥ s0 ∈ Submodule.span ℝ T0 := by
      rw [hspanT0, ← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hp'mem (mem_affineSpan ℝ hs0)
    have hq'cb : ∀ w ∈ T0, (p' -ᵥ s0) ⬝ᵥ w = cb w := fun _ ⟨z, hzS, hEq⟩ => by
      subst hEq
      have hkey : inner ℝ p' (z - s0) = b z - b s0 := (inner_eq_dot _ _).trans (hp'pair z hzS.1 s0 hs0)
      rw [← inner_eq_dot]
      change inner ℝ (p' - s0) (z - s0) = b ((z - s0) + s0) - b s0 - inner ℝ s0 (z - s0)
      rw [inner_sub_left, hkey, sub_add_cancel]
    have hfin := hquniq (p' -ᵥ s0) ⟨hq'mem, hq'cb⟩
    rw [vsub_eq_sub, sub_eq_iff_eq_add] at hfin; rw [hfin, add_comm]

/-- Rogers.hl:3802 `CIRCUMCENTER_lemma`. -/
theorem CIRCUMCENTER_lemma (S : Set V3) (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    ∃! p : V3, p ∈ (affineSpan ℝ S : Set V3) ∧ ∀ x ∈ S, ∀ y ∈ S, dist p x = dist p y := by
  obtain ⟨y0, hy0⟩ := Set.ne_empty_iff_nonempty.mp h1
  exact ⟨circumcenter S,
    ⟨OAPVION1_concl S h1 h2, fun x hx y hy => (OAPVION2_concl S h2 x hx).symm.trans (OAPVION2_concl S h2 y hy)⟩,
    fun q ⟨hqm, hq⟩ => OAPVION3_concl S h2 q hqm ⟨dist q y0, fun w hw => (hq y0 hy0 w hw).symm⟩⟩

/-- Rogers.hl:3816 `CIRCUMCENTER_LEMMA`. -/
theorem CIRCUMCENTER_LEMMA (S : Set V3) (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    ∃! p : V3, p ∈ (affineSpan ℝ S : Set V3) ∧ ∃ c : ℝ, ∀ w ∈ S, c = dist p w :=
  ⟨circumcenter S, ⟨OAPVION1_concl S h1 h2, ⟨radV S, OAPVION2_concl S h2⟩⟩,
    fun q ⟨hqm, c, hc⟩ => OAPVION3_concl S h2 q hqm ⟨c, fun w hw => (hc w hw).symm⟩⟩

/-- Rogers.hl:3843 `OAPVION1`. -/
theorem OAPVION1 (S : Set V3) (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    circumcenter S ∈ (affineSpan ℝ S : Set V3) :=
  OAPVION1_concl S h1 h2

/-- Rogers.hl:3851 `OAPVION2`. -/
theorem OAPVION2 (S : Set V3) (h2 : ¬affineDependent S) :
    ∀ w ∈ S, radV S = dist (circumcenter S) w :=
  OAPVION2_concl S h2

/-- Rogers.hl:3892 `OAPVION3`. -/
theorem OAPVION3 (S : Set V3) (h2 : ¬affineDependent S) :
    ∀ p : V3, p ∈ (affineSpan ℝ S : Set V3) → (∃ c : ℝ, ∀ w ∈ S, dist p w = c) →
      p = circumcenter S :=
  OAPVION3_concl S h2

/-- Rogers.hl:3935 `CIRCUMCENTER_1`. -/
theorem CIRCUMCENTER_1 (x : V3) : circumcenter {x} = x := by
  have h := Classical.epsilon_spec
    (p := fun v : V3 => v ∈ (affineSpan ℝ ({x} : Set V3) : Set V3) ∧
      ∃ c : ℝ, ∀ w ∈ ({x} : Set V3), c = dist v w)
    ⟨x, mem_affineSpan ℝ (Set.mem_singleton x), 0, by simp⟩
  exact (AffineSubspace.mem_affineSpan_singleton ℝ V3).mp h.1

/-- Rogers.hl:3945 `CIRCUMCENTER_NOT_EQ`. -/
theorem CIRCUMCENTER_NOT_EQ (S : Set V3) (h1 : ¬affineDependent S)
    (h2 : 1 < Nat.card S) : ∀ x ∈ S, circumcenter S ≠ x := fun x hx hcc => by
  have hwne : ∃ w ∈ S, w ≠ x := by
    by_contra hcon
    have hsub : S ⊆ {x} := fun y hy => by_contra fun hne => hcon ⟨y, hy, hne⟩
    have hcard : Nat.card S ≤ 1 :=
      (Nat.card_mono (Set.finite_singleton x) hsub).trans (by simp)
    omega
  obtain ⟨w, hwS, hwx⟩ := hwne
  have hrw := hcc ▸ OAPVION2_concl S h1 w hwS
  have hrx := hcc ▸ OAPVION2_concl S h1 x hx
  exact hwx (dist_eq_zero.mp (by rw [← hrw, hrx, dist_self])).symm

private theorem p6_not_affdep_image (s : Set V3) (a : V3) (h2 : ¬affineDependent s) :
    ¬affineDependent ((a + ·) '' s) := by
  let hidx : ↥s ≃ ↥((a + ·) '' s : Set V3) :=
    Equiv.Set.image (a + ·) s (add_right_injective a)
  rw [affineDependent, not_not]
  exact (affineIndependent_equiv hidx).mp <|
    (AffineEquiv.constVAdd ℝ V3 a).affineIndependent_iff.mpr (not_not.mp h2)

/-- Rogers.hl:3972 `CIRCUMCENTER_TRANSLATION`. -/
theorem CIRCUMCENTER_TRANSLATION (s : Set V3) (a : V3) (h1 : s ≠ ∅)
    (h2 : ¬affineDependent s) :
    circumcenter ((fun x : V3 => a + x) '' s) = a + circumcenter s := by
  have hmem : a + circumcenter s ∈ (affineSpan ℝ ((a + ·) '' s) : Set V3) := by
    have h1' : a + circumcenter s ∈ AffineSubspace.map (AffineEquiv.constVAdd ℝ V3 a) (affineSpan ℝ s) :=
      AffineSubspace.mem_map.mpr ⟨circumcenter s, OAPVION1_concl s h1 h2, rfl⟩
    rwa [AffineSubspace.map_span] at h1'
  refine (OAPVION3_concl _ (p6_not_affdep_image s a h2) _ hmem ⟨radV s, ?_⟩).symm
  rintro _ ⟨z, hz, rfl⟩
  rw [dist_add_left, OAPVION2_concl s h2 z hz]

/-- Rogers.hl:4002 `RADV_TRANSLATION`. -/
theorem RADV_TRANSLATION (s : Set V3) (a : V3) (h : ¬affineDependent s) :
    radV ((fun x : V3 => a + x) '' s) = radV s := by
  rcases eq_or_ne s ∅ with rfl | hse
  · simp
  · obtain ⟨z, hzs⟩ := Set.ne_empty_iff_nonempty.mp hse
    rw [OAPVION2_concl _ (p6_not_affdep_image s a h) (a + z) ⟨z, hzs, rfl⟩,
      CIRCUMCENTER_TRANSLATION s a hse h, OAPVION2_concl s h z hzs, dist_add_left]

/-- Rogers.hl:4046 `AFF_INTER_SUBSET_INTER_AFF`. -/
theorem AFF_INTER_SUBSET_INTER_AFF (s t : Set V3) :
    (affineSpan ℝ (s ∩ t) : Set V3) ⊆
      (affineSpan ℝ s : Set V3) ∩ (affineSpan ℝ t : Set V3) := fun _ hx =>
  ⟨affineSpan_mono ℝ Set.inter_subset_left hx, affineSpan_mono ℝ Set.inter_subset_right hx⟩

end Kepler.Text
