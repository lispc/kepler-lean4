module

public import Kepler.Text.Packing.PackDefs.VoronoiHalfspace

@[expose] public section

/-!
# Compact Polyhedra, Rogers Covering (`GLTVHUM_concl`), and `ODIGPXU`

Compact polyhedra are polytopes (`POLYTOPE_VORONOI_LIST`), the Rogers covering
theorem `GLTVHUM_concl` (`Rogers.hl:1152`), and the `ODIGPXU` / `AFF_DIM_FINITE_UNION_LE`
dimension kit supporting `DUUNHOR_concl`.
-/

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ### §4.5 Polytope kit: compact polyhedra are polytopes (`polytope.ml:531`) -/

private theorem p2g_mem_hull_insert_facet (s : Set V3) (p0 v : V3)
    (hsp : polyhedron s) (hcomp : _root_.IsCompact s) (hp0 : p0 ∈ s) (hv : v ∈ s) :
    v = p0 ∨ ∃ f : Set V3, FacetOf f s ∧ v ∈ convexHull ℝ (insert p0 f) := by
  classical
  by_cases hv0 : v = p0; · exact Or.inl hv0
  right
  have hnormpos : (0 : ℝ) < ‖v - p0‖ := norm_pos_iff.2 (sub_ne_zero.2 hv0)
  set I : Set ℝ := {t : ℝ | p0 + t • (v - p0) ∈ s}
  have hIcl : IsClosed I := hcomp.isClosed.preimage (by fun_prop)
  have hone : (1 : ℝ) ∈ I := by simp [I, hv]
  have hzero : (0 : ℝ) ∈ I := by simp [I, hp0]
  have hbdd : BddAbove I := by
    obtain ⟨C, -, hC⟩ := hcomp.exists_isMaxOn ⟨p0, hp0⟩ (by fun_prop : ContinuousOn (fun x : V3 => ‖x‖) s)
    refine ⟨(2 * ‖C‖) / ‖v - p0‖, fun t ht => (le_div_iff₀ hnormpos).2 ?_⟩
    have h1 : |t| * ‖v - p0‖ ≤ ‖C‖ + ‖p0‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul, ← add_sub_cancel_left p0 (t • (v - p0))]
      exact (norm_sub_le _ _).trans (add_le_add (hC ht) le_rfl)
    have h2 : t * ‖v - p0‖ ≤ |t| * ‖v - p0‖ := mul_le_mul_of_nonneg_right (le_abs_self t) hnormpos.le
    have hC0 : ‖p0‖ ≤ ‖C‖ := hC hp0
    linarith
  set T := sSup I
  have hTmem : p0 + T • (v - p0) ∈ s := hIcl.csSup_mem ⟨0, hzero⟩ hbdd
  have hT1 : (1 : ℝ) ≤ T := le_csSup hbdd hone
  have haff : ∀ r : ℝ, p0 + r • (v - p0) ∈ (affineSpan ℝ s : Set V3) := fun r => by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ r (direction_affineSpan ℝ s ▸ vsub_mem_vectorSpan ℝ hv hp0))
      (subset_affineSpan ℝ s hp0)
  have hwint : p0 + T • (v - p0) ∉ intrinsicInterior ℝ s := fun hm => by
    obtain ⟨-, ε, hε, hball⟩ := mem_rint_iff.1 hm
    set δ := ε / (2 * ‖v - p0‖)
    have hδ : 0 < δ := by positivity
    have hd : dist (p0 + (T + δ) • (v - p0)) (p0 + T • (v - p0)) < ε := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      dsimp only [δ]; field_simp; linarith
    linarith [le_csSup hbdd (show T + δ ∈ I from hball ⟨hd, haff _⟩)]
  rw [RELATIVE_INTERIOR_OF_POLYHEDRON hsp] at hwint
  have hU : p0 + T • (v - p0) ∈ ⋃₀ {f : Set V3 | FacetOf f s} := by
    by_contra hcon; exact hwint ⟨hTmem, hcon⟩
  obtain ⟨f, hf, hwf⟩ := Set.mem_sUnion.1 hU
  refine ⟨f, hf, convexHull_mono (s := {p0, p0 + T • (v - p0)}) (fun z hz => ?_) ?_⟩
  · rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_singleton_iff.1 hz ▸ hwf)
  · rw [convexHull_pair, segment_eq_image']
    have hTpos : (0 : ℝ) < T := by linarith
    refine ⟨1 / T, ⟨by positivity, (div_le_one hTpos).2 hT1⟩, ?_⟩
    simp [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hTpos.ne']

private theorem p2g_convexHull_union_hull (A B : Set V3) :
    convexHull ℝ (A ∪ convexHull ℝ B) = convexHull ℝ (A ∪ B) :=
  subset_antisymm
    (convexHull_min (Set.union_subset (Set.subset_union_left.trans (subset_convexHull ℝ _))
      (convexHull_mono Set.subset_union_right)) (convex_convexHull ℝ _))
    (convexHull_mono (Set.union_subset_union_right A (subset_convexHull ℝ B)))

private theorem p2g_affDim_of_nonempty {s : Set V3} (hs : s ≠ ∅) : 0 ≤ affDim s := by
  rw [affDim, ite_eq_right hs]; exact Nat.cast_nonneg _

private theorem p2g_polytope_of_compact_polyhedron_aux :
    ∀ (d : ℕ) (s : Set V3), polyhedron s → _root_.IsCompact s → affDim s ≤ (d : ℤ) →
      polytope s := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s hsp hcomp hle
    classical
    by_cases hs0 : s = ∅; · exact ⟨∅, Set.finite_empty, by rw [hs0, convexHull_empty]⟩
    obtain ⟨p₀, hp₀s⟩ := Set.ne_empty_iff_nonempty.1 hs0
    by_cases hsingle : ∀ v ∈ s, v = p₀
    · exact ⟨{p₀}, Set.finite_singleton _, by
        rw [convexHull_singleton]; exact (Set.eq_singleton_iff_unique_mem.2 ⟨hp₀s, hsingle⟩).symm⟩
    have hfacpoly : ∀ f ∈ {f : Set V3 | FacetOf f s}, polytope f := fun f hf => by
      have hfp := FACE_OF_POLYHEDRON_POLYHEDRON hsp hf.1
      have hfc := Metric.isCompact_of_isClosed_isBounded (POLYHEDRON_IMP_CLOSED hfp)
        (hcomp.isBounded.subset hf.1.1)
      have := p2g_affDim_of_nonempty hf.2.1; have := hf.2.2
      exact ih (d - 1) (by omega) f hfp hfc (by omega)
    let Gfam : Set V3 → Set V3 := fun f => if hf : FacetOf f s then (hfacpoly f hf).choose else ∅
    have hG1 : ∀ f, FacetOf f s → (Gfam f).Finite := fun f hf => by
      simp only [Gfam, dite_eq_left hf]; exact (hfacpoly f hf).choose_spec.1
    have hG2 : ∀ f, FacetOf f s → convexHull ℝ (Gfam f) = f := fun f hf => by
      simp only [Gfam, dite_eq_left hf]; exact (hfacpoly f hf).choose_spec.2
    have hGfin : (insert p₀ (⋃₀ (Gfam '' {f | FacetOf f s}))).Finite :=
      ((FINITE_POLYHEDRON_FACETS hsp).image Gfam).sUnion (by rintro _ ⟨f, hf, rfl⟩; exact hG1 f hf) |>.insert p₀
    refine ⟨_, hGfin, subset_antisymm (convexHull_min ?_ (POLYHEDRON_IMP_CONVEX hsp)) ?_⟩
    · rintro z (rfl | ⟨_, ⟨f, hf, rfl⟩, hzT⟩)
      · exact hp₀s
      · exact hf.1.1 (hG2 f hf ▸ subset_convexHull ℝ _ hzT)
    · intro v hv
      rcases p2g_mem_hull_insert_facet s p₀ v hsp hcomp hp₀s hv with rfl | ⟨f, hf, hvf⟩
      · exact subset_convexHull ℝ _ (Or.inl rfl)
      · rw [← hG2 f hf, Set.insert_eq, p2g_convexHull_union_hull, ← Set.insert_eq] at hvf
        exact convexHull_mono (fun z hz => by
          rcases Set.mem_insert_iff.1 hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr ⟨Gfam f, ⟨f, hf, rfl⟩, hz⟩) hvf

private theorem p2g_polytope_of_compact_polyhedron {s : Set V3} (hsp : polyhedron s)
    (hcomp : _root_.IsCompact s) : polytope s := by
  by_cases hs0 : s = ∅
  · exact ⟨∅, Set.finite_empty, by rw [hs0, convexHull_empty]⟩
  exact p2g_polytope_of_compact_polyhedron_aux (affDim s).toNat s hsp hcomp
    (by rw [Int.toNat_of_nonneg (p2g_affDim_of_nonempty hs0)])

/-- pack3.hl:1274 `HD_IN_SET_OF_LIST`. -/
theorem p2g_HD_IN_SET_OF_LIST (ul : List V3) (h : 1 ≤ ul.length) :
    hdV ul ∈ setOfList ul := by
  cases ul with
  | nil => simp at h
  | cons a t => simp [setOfList, hdV]

private theorem p2g_POLYTOPE_VORONOI_LIST_BARV (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hs : saturated V) (hbar : barV V k ul) :
    polytope (voronoiList V ul) := by
  have h1 : 1 ≤ ul.length := by have := hbar.1; omega
  have hbdd : Bornology.IsBounded (voronoiList V ul) :=
    (Metric.isBounded_ball (x := hdV ul) (r := (2 : ℝ))).subset fun x hx =>
      p2g_VORONOI_BALL2 V (hdV ul) hs (hx _ ⟨hdV ul, p2g_HD_IN_SET_OF_LIST ul h1, rfl⟩)
  exact p2g_polytope_of_compact_polyhedron
    (p2g_POLYHEDRON_VORONOI_LIST V ul hV hs (p2g_BARV_SUBSET V k ul hbar))
    (Metric.isCompact_of_isClosed_isBounded (p2g_CLOSED_VORONOI_LIST V ul) hbdd)

private theorem p2g_union_convex_hull_facets (s : Set V3) (p : V3) (hsp : polyhedron s)
    (hcomp : _root_.IsCompact s) (hdim : 0 < affDim s) (hp : p ∈ s) :
    s = ⋃₀ {convexHull ℝ (insert p f) | f ∈ {f : Set V3 | FacetOf f s}} := by
  classical
  have hfacet : ∃ f : Set V3, FacetOf f s := by
    obtain ⟨q, hqs, hqp⟩ : ∃ q ∈ s, q ≠ p := by
      by_contra hall; push Not at hall
      rw [Set.eq_singleton_iff_unique_mem.2 ⟨hp, hall⟩, affDim_singleton] at hdim; omega
    obtain ⟨f, hf, -⟩ := (p2g_mem_hull_insert_facet s p q hsp hcomp hp hqs).resolve_left hqp
    exact ⟨f, hf⟩
  ext v
  constructor
  · intro hv
    rcases p2g_mem_hull_insert_facet s p v hsp hcomp hp hv with rfl | ⟨f, hf, hvm⟩
    · obtain ⟨f, hf⟩ := hfacet
      exact ⟨_, ⟨f, hf, rfl⟩, subset_convexHull ℝ _ (Or.inl rfl)⟩
    · exact ⟨_, ⟨f, hf, rfl⟩, hvm⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, hvT⟩
    exact convexHull_min (Set.insert_subset hp hf.1.1) (POLYHEDRON_IMP_CONVEX hsp) hvT

private theorem p2g_VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS (V : Set V3) (ul : List V3)
    (k : ℕ) (p : V3) (hP : Packing V) (hs : saturated V) (hbar : barV V k ul) (hk3 : k < 3)
    (hp : p ∈ voronoiList V ul) :
    voronoiList V ul =
      ⋃₀ {convexHull ℝ (insert p (voronoiList V vl)) | vl ∈ {vl : List V3 |
        barV V (k + 1) vl ∧ truncateSimplex k vl = ul}} := by
  have hdim : 0 < affDim (voronoiList V ul) := by
    rw [p2g_AFF_DIM_VORONOI_LIST V ul k hbar]; omega
  rw [p2g_union_convex_hull_facets _ p
    (p2g_POLYHEDRON_VORONOI_LIST V ul hP hs (p2g_BARV_SUBSET V k ul hbar))
    (POLYTOPE_IMP_COMPACT (p2g_POLYTOPE_VORONOI_LIST_BARV V ul k hP hs hbar)) hdim hp]
  congr 1; ext T; constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨vl, rfl, h2, h3⟩ := (p2g_IDBEZAL V ul k f hs hP hbar hk3).1 hf
    exact ⟨vl, ⟨h2, h3⟩, rfl⟩
  · rintro ⟨vl, ⟨h2, h3⟩, rfl⟩
    exact ⟨voronoiList V vl, (p2g_IDBEZAL V ul k _ hs hP hbar hk3).2 ⟨vl, rfl, h2, h3⟩, rfl⟩

/-! ### §5 `sUnion` bookkeeping and `GLTVHUM_lemma1` (`Rogers.hl:826`) -/

private theorem p2g_convexHull_sUnion_left (S : Set V3) (𝒞 : Set (Set V3))
    (hne : 𝒞.Nonempty) (hconv : Convex ℝ (⋃₀ 𝒞)) :
    convexHull ℝ (S ∪ ⋃₀ 𝒞) = ⋃₀ {convexHull ℝ (S ∪ c) | c ∈ 𝒞} := by
  classical
  obtain ⟨c₀, hc₀⟩ := hne
  refine subset_antisymm (fun x hx => ?_) (by
    rintro x ⟨_, ⟨c, hc, rfl⟩, hx⟩
    exact convexHull_mono (Set.union_subset_union_right S (Set.subset_sUnion_of_mem hc)) hx)
  by_cases hSe : S.Nonempty
  · by_cases hUe : (⋃₀ 𝒞).Nonempty
    · rw [convexHull_union hSe hUe] at hx
      obtain ⟨p, hp, q, hq, hseg⟩ := mem_convexJoin.1 hx
      obtain ⟨c₁, hc₁, hqc₁⟩ := Set.mem_sUnion.1 (hconv.convexHull_eq ▸ hq)
      exact ⟨_, ⟨c₁, hc₁, rfl⟩,
        (convex_convexHull ℝ (S ∪ c₁)).segment_subset
          (convexHull_mono Set.subset_union_left hp)
          (subset_convexHull ℝ _ (Or.inr hqc₁)) hseg⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 hUe, Set.union_empty] at hx
      exact ⟨_, ⟨c₀, hc₀, rfl⟩, convexHull_mono Set.subset_union_left hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hSe, Set.empty_union] at hx
    obtain ⟨c₁, hc₁, xc₁⟩ := Set.mem_sUnion.1 (hconv.convexHull_eq ▸ hx)
    exact ⟨_, ⟨c₁, hc₁, rfl⟩, subset_convexHull ℝ _ (Or.inr xc₁)⟩

private theorem p2g_gltvhum_union_g (V : Set V3) (wl : List V3) (k : ℕ) (hP : Packing V)
    (hs : saturated V) (hk3 : k < 3) (hbar : barV V k wl) :
    ⋃₀ {convexHull ℝ (insert (omegaListN V vl k) (voronoiList V vl)) | vl ∈
      {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} =
    voronoiList V wl := by
  have hp : omegaListN V wl k ∈ voronoiList V wl := by
    have h1 := p2g_OMEGA_LIST_N_IN_VORONOI_LIST V wl k k hbar le_rfl
    rwa [p2g_TRUNCATE_SIMPLEX_REFL k wl hbar.1] at h1
  rw [p2g_VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS V wl k (omegaListN V wl k) hP hs hbar hk3 hp]
  congr 1; ext T; simp only [Set.mem_ofPred_eq]
  have hom : ∀ vl, barV V (k + 1) vl → truncateSimplex k vl = wl →
      omegaListN V vl k = omegaListN V wl k := fun vl hb hts => by
    have h5 := p2g_OMEGA_LIST_N_LEMMA V vl k 0 (by have := hb.1; omega)
    simpa [hts] using h5
  exact ⟨fun ⟨vl, ⟨h1, h2⟩, h3⟩ => ⟨vl, ⟨h1, h2⟩, hom vl h1 h2 ▸ h3⟩,
    fun ⟨vl, ⟨h1, h2⟩, h3⟩ => ⟨vl, ⟨h1, h2⟩, (hom vl h1 h2).symm ▸ h3⟩⟩

private theorem p2g_GLTVHUM_lemma1 (V : Set V3) (ul : List V3) (j : ℕ) (hP : Packing V)
    (hs : saturated V) (hj : j < 3) (hbar : barV V j ul) :
    ∀ k, j ≤ k → k ≤ 3 → voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V k vl ∧ truncateSimplex j vl = ul}} := by
  intro k hjk hk3
  induction k, hjk using Nat.le_induction with
  | base =>
    have hsing : {vl : List V3 | barV V j vl ∧ truncateSimplex j vl = ul} = {ul} :=
      Set.ext fun vl => ⟨fun ⟨hb, hts⟩ => (p2g_TRUNCATE_SIMPLEX_REFL j vl hb.1).symm.trans hts,
        fun h => by rw [Set.mem_singleton_iff.1 h]; exact ⟨hbar, p2g_TRUNCATE_SIMPLEX_REFL j ul hbar.1⟩⟩
    have hsU : ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (j - 1)} ∪
        voronoiList V vl) | vl ∈ ({ul} : Set (List V3))} =
        convexHull ℝ ({omegaListN V ul i | i ∈ Finset.Icc j (j - 1)} ∪ voronoiList V ul) := by
      ext z; simp
    rw [hsing, hsU]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hbar.1
      rw [p2g_VORONOI_LIST_SING]
      have h0 : {omegaListN V [y] i | i ∈ Finset.Icc 0 (0 - 1)} = {y} :=
        Set.ext fun z => by simp [omegaListN, hdV]
      rw [h0, Set.singleton_union, Set.insert_eq_of_mem (p2g_CENTER_IN_VORONOI_CELL V y).1,
        (p2g_CONVEX_VORONOI_CLOSED V y).convexHull_eq]
    · have himge : {omegaListN V ul i | i ∈ Finset.Icc j (j - 1)} = ∅ :=
        Set.ext fun z => by simp; intro x hx1 hx2; omega
      rw [himge, Set.empty_union, (p2g_CONVEX_VORONOI_LIST V ul).convexHull_eq]
  | succ k hjk ih =>
    have hklt : k < 3 := by omega
    rw [ih (by omega)]
    have hsplit : ∀ Q : List V3 → Set V3,
        ⋃₀ {Q vl | vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex j vl = ul}} =
        ⋃₀ {⋃₀ {Q vl | vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} |
          wl ∈ {wl : List V3 | barV V k wl ∧ truncateSimplex j wl = ul}} := fun Q => Set.ext fun z => by
      constructor
      · rintro ⟨_, ⟨vl, ⟨hb, ht⟩, rfl⟩, hz⟩
        have hlen := hb.1
        exact ⟨_, ⟨truncateSimplex k vl, ⟨p2g_TRUNCATE_SIMPLEX_BARV V k (k + 1) vl hb (by omega),
          (p2g_TRUNCATE_TRUNCATE_SIMPLEX vl j k hjk (by omega)).trans ht⟩, rfl⟩,
          ⟨_, ⟨vl, ⟨hb, rfl⟩, rfl⟩, hz⟩⟩
      · rintro ⟨_, ⟨wl, ⟨_, htw⟩, rfl⟩, _, ⟨v, ⟨hb, hvw⟩, rfl⟩, hz⟩
        have hlen := hb.1
        exact ⟨_, ⟨v, ⟨hb, (p2g_TRUNCATE_TRUNCATE_SIMPLEX v j k hjk (by omega)).symm.trans
          (hvw.symm ▸ htw)⟩, rfl⟩, hz⟩
    rw [Nat.add_sub_cancel, hsplit]
    congr 1; ext T; simp only [Set.mem_ofPred_eq]
    have hwl : ∀ wl, barV V k wl →
        ⋃₀ {convexHull ℝ ({omegaListN V v i | i ∈ Finset.Icc j k} ∪ voronoiList V v) |
            v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}} =
        convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪ voronoiList V wl) := fun wl hbw => by
      have hkC := p2g_gltvhum_union_g V wl k hP hs hklt hbw
      obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.1 (p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V wl k hbw)
      obtain ⟨_, ⟨v0, hv0, rfl⟩, -⟩ := Set.mem_sUnion.1 (hkC.symm ▸ hp)
      have hstar := p2g_convexHull_sUnion_left
        {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)}
        {convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
          v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}}
        ⟨_, ⟨v0, hv0, rfl⟩⟩ (hkC.symm ▸ p2g_CONVEX_VORONOI_LIST V wl)
      rw [← hkC, hstar]
      refine Set.ext fun z => ⟨?_, ?_⟩ <;> rintro ⟨_, hT, hz⟩
      · obtain ⟨v, ⟨hb, htk⟩, rfl⟩ := hT
        have hwin : {omegaListN V v i | i ∈ Finset.Icc j k} =
            {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪ {omegaListN V v k} := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Finset.mem_Icc]
          constructor
          · rintro ⟨i, hi, rfl⟩
            rcases eq_or_ne i k with rfl | hik; · exact Or.inr rfl
            have h5 := p2g_OMEGA_LIST_N_LEMMA V v i (k - i) (by have := hb.1; omega)
            rw [show i + (k - i) = k by omega, htk] at h5
            exact Or.inl ⟨i, by omega, h5.symm⟩
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · have h5 := p2g_OMEGA_LIST_N_LEMMA V v i (k - i) (by have := hb.1; omega)
              rw [show i + (k - i) = k by omega, htk] at h5
              exact ⟨i, by omega, h5⟩
            · exact ⟨k, ⟨hjk, le_rfl⟩, rfl⟩
        rw [hwin, Set.union_assoc, ← Set.insert_eq, ← p2g_convexHull_union_hull] at hz
        exact ⟨_, ⟨_, ⟨v, ⟨hb, htk⟩, rfl⟩, rfl⟩, hz⟩
      · obtain ⟨_, ⟨v, ⟨hb, htk⟩, rfl⟩, rfl⟩ := hT
        have hwin : {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪ {omegaListN V v k} =
            {omegaListN V v i | i ∈ Finset.Icc j k} := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Finset.mem_Icc]
          constructor
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · have h5 := p2g_OMEGA_LIST_N_LEMMA V v i (k - i) (by have := hb.1; omega)
              rw [show i + (k - i) = k by omega, htk] at h5
              exact ⟨i, by omega, h5⟩
            · exact ⟨k, ⟨hjk, le_rfl⟩, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            rcases eq_or_ne i k with rfl | hik; · exact Or.inr rfl
            have h5 := p2g_OMEGA_LIST_N_LEMMA V v i (k - i) (by have := hb.1; omega)
            rw [show i + (k - i) = k by omega, htk] at h5
            exact Or.inl ⟨i, by omega, h5.symm⟩
        rw [p2g_convexHull_union_hull, Set.insert_eq, ← Set.union_assoc, hwin] at hz
        exact ⟨_, ⟨v, ⟨hb, htk⟩, rfl⟩, hz⟩
    exact ⟨fun ⟨wl, h1, h2⟩ => ⟨wl, h1, hwl wl h1.1 ▸ h2⟩,
      fun ⟨wl, h1, h2⟩ => ⟨wl, h1, (hwl wl h1.1).symm ▸ h2⟩⟩

/-! ### §6 Rogers window lemma and dimension helpers -/

private theorem p2g_barV_0 (V : Set V3) (hP : Packing V) (v : V3) (hv : v ∈ V) :
    barV V 0 [v] := by
  refine ⟨rfl, ?_⟩
  rintro wl ⟨⟨yl, heq⟩, hpos⟩
  have hlen : wl.length + yl.length = 1 := by rw [← List.length_append, ← heq]; rfl
  have hyl : yl = [] := List.length_eq_zero_iff.1 (by omega)
  rw [hyl, List.append_nil] at heq; subst heq
  refine ⟨by simp, fun z hz => (by simpa [setOfList] using hz : z = v) ▸ hv, ?_⟩
  rw [p2g_VORONOI_LIST_SING, p2g_AFF_DIM_VORONOI_CLOSED V v hP]; simp

private theorem p2g_rogers_window (V : Set V3) (vl : List V3) (hbar : barV V 3 vl) :
    convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 0 2} ∪ voronoiList V vl) =
      rogers V vl := by
  have hdim : affDim (voronoiList V vl) = 0 := by
    rw [p2g_AFF_DIM_VORONOI_LIST V vl 3 hbar]; omega
  have hne := p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V vl 3 hbar
  have h3 : omegaListN V vl 3 ∈ voronoiList V vl := by
    have h1 := p2g_OMEGA_LIST_N_IN_VORONOI_LIST V vl 3 3 hbar le_rfl
    rwa [p2g_TRUNCATE_SIMPLEX_REFL 3 vl hbar.1] at h1
  have hbot : vectorSpan ℝ (voronoiList V vl) = ⊥ := by
    rw [affDim, ite_eq_right hne] at hdim
    have h0 : Module.finrank ℝ (vectorSpan ℝ (voronoiList V vl)) = 0 := by omega
    exact Submodule.eq_bot_iff _ |>.2 fun z hz =>
      congrArg Subtype.val ((Module.finrank_zero_iff.1 h0).elim ⟨z, hz⟩ 0)
  have hcell : voronoiList V vl = {omegaListN V vl 3} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨h3, fun z hz => by
      have hgen : z - omegaListN V vl 3 ∈ vectorSpan ℝ (voronoiList V vl) :=
        vectorSpan_eq_span_vsub_set_right ℝ h3 ▸ Submodule.subset_span ⟨z, hz, rfl⟩
      exact sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 (hbot ▸ hgen))⟩
  have himg : ({omegaListN V vl i | i ∈ Finset.Icc 0 2} ∪ {omegaListN V vl 3} : Set V3) =
      omegaListN V vl '' {j : ℕ | j < 4} := Set.ext fun z => by
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_image, Finset.mem_Icc]
    exact ⟨by rintro (⟨i, hi, rfl⟩ | rfl) <;> exact ⟨_, by omega, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; rcases eq_or_ne x 3 with rfl | h
         · exact Or.inr rfl
         · exact Or.inl ⟨x, by omega, rfl⟩⟩
  rw [hcell, himg, rogers, hbar.1]

/-! ### §6.6 `DUUNHOR` dimension and convex-hull kit -/

theorem p2g_mem_convexHull_finset {s : Finset V3} {x : V3} :
    x ∈ convexHull ℝ (s : Set V3) ↔
      ∃ w : V3 → ℝ, (∀ y ∈ s, 0 ≤ w y) ∧ (∑ y ∈ s, w y = 1) ∧ (∑ y ∈ s, w y • y = x) := by
  rw [Finset.convexHull_eq]
  exact ⟨fun ⟨w, h0, h1, hcm⟩ => ⟨w, h0, h1, by rwa [Finset.centerMass, h1, inv_one, one_smul] at hcm⟩,
    fun ⟨w, h0, h1, hsum⟩ => ⟨w, h0, h1, by rw [Finset.centerMass, h1, inv_one, one_smul]; exact hsum⟩⟩

private theorem p2g_finrank_sup_le (M N : Submodule ℝ V3) :
    Module.finrank ℝ ↥(M ⊔ N) ≤ Module.finrank ℝ ↥M + Module.finrank ℝ ↥N := by
  have := Submodule.finrank_sup_add_finrank_inf_eq M N; omega

theorem p2g_AFF_DIM_LE_2_IMP_COPLANAR (s : Set V3) (h : affDim s ≤ 2) : Coplanar s := by
  classical
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨p0, hp0s⟩
  · exact ⟨0, 0, 0, Set.empty_subset _⟩
  have hsne : s ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨p0, hp0s⟩
  rw [affDim, ite_eq_right hsne] at h
  set W := vectorSpan ℝ s
  set B := Module.finBasis ℝ W
  set n := Module.finrank ℝ W
  set d : Fin 2 → V3 := fun i => if hi : (i : ℕ) < n then ((B ⟨i, hi⟩ : W) : V3) else 0
  have hle : W ≤ Submodule.span ℝ (Set.range d) := by
    conv_lhs => rw [← Submodule.map_subtype_top W, ← B.span_eq, LinearMap.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨⟨j, lt_of_lt_of_le j.isLt (Int.ofNat_le.1 h)⟩, by simp [d, j.isLt]⟩
  refine ⟨p0, p0 + d 0, p0 + d 1, fun x hx => ?_⟩
  have hdir : x -ᵥ p0 ∈ (affineSpan ℝ ({p0, p0 + d 0, p0 + d 1} : Set V3)).direction := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (by simp : p0 ∈ ({p0, p0 + d 0, p0 + d 1} : Set V3))]
    refine (hle (vsub_mem_vectorSpan ℝ hx hp0s)) |> Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨p0 + d i, by fin_cases i <;> simp, by simp [vsub_eq_sub]⟩
  have hv := AffineSubspace.vadd_mem_of_mem_direction hdir
    (mem_affineSpan ℝ (Set.mem_insert p0 ({p0 + d 0, p0 + d 1} : Set V3)))
  rwa [vsub_vadd] at hv

private theorem p2g_span_image_le_ncard (u : Set V3) (hu : u.Finite) (p : V3) :
    Module.finrank ℝ (Submodule.span ℝ ((fun x : V3 => x -ᵥ p) '' u)) ≤ Nat.card u := by
  obtain ⟨F, rfl⟩ := hu.exists_finset_coe
  calc Module.finrank ℝ (Submodule.span ℝ ((fun x : V3 => x -ᵥ p) '' (F : Set V3)))
      = Module.finrank ℝ (Submodule.span ℝ ((F.image (fun x : V3 => x -ᵥ p) : Finset V3) : Set V3)) := by
        rw [Finset.coe_image]
    _ ≤ (F.image (fun x : V3 => x -ᵥ p)).card := by
        simpa using finrank_span_le_card (R := ℝ) (M := V3) ((F.image (fun x : V3 => x -ᵥ p) : Finset V3) : Set V3)
    _ ≤ F.card := Finset.card_image_le
    _ = Nat.card (F : Set V3) := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- `convexHull ℝ` preserves `affDim`. -/
theorem p2g_affDim_convexHull (s : Set V3) : affDim (convexHull ℝ s) = affDim s := by
  by_cases hs : s = ∅
  · rw [hs, convexHull_empty, affDim_empty]
  have hsne : convexHull ℝ s ≠ ∅ :=
    Set.ne_empty_iff_nonempty.2 ((Set.ne_empty_iff_nonempty.1 hs).convexHull)
  have hmono : vectorSpan ℝ (convexHull ℝ s) ≤ vectorSpan ℝ s := by
    have h := vectorSpan_mono ℝ (convexHull_subset_affineSpan (𝕜 := ℝ) s)
    rwa [← AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s), direction_affineSpan] at h
  rw [affDim, ite_eq_right hsne, affDim, ite_eq_right hs]
  exact le_antisymm (Nat.cast_le.2 (Submodule.finrank_mono hmono))
    (Nat.cast_le.2 (Submodule.finrank_mono (vectorSpan_mono ℝ (subset_convexHull ℝ s))))

/-! ### §6.5 `DUUNHOR` Rogers-simplex and `ODIGPXU` kit -/

/-- HOL `INTER_VORONOI_SUBSET_BISECTOR` (`pack2.hl:337`). -/
theorem p2g_INTER_VORONOI_SUBSET_BISECTOR (V : Set V3) (u v : V3) (hu : u ∈ V)
    (hv : v ∈ V) :
    voronoiClosed V u ∩ voronoiClosed V v ⊆
      {x : V3 | ((2 : ℝ) • (u - v)) ⬝ᵥ x = ‖u‖ ^ 2 - ‖v‖ ^ 2} := fun x ⟨h1, h2⟩ => by
  have hdot := (p2g_bis_mem_eq v u x).1 (le_antisymm (h2 u hu) (h1 v hv))
  have hnorm : ∀ w : V3, ‖w‖ ^ 2 = w ⬝ᵥ w := fun w => by
    rw [← inner_eq_dot, real_inner_self_eq_norm_sq]
  show ((2 : ℝ) • (u - v)) ⬝ᵥ x = ‖u‖ ^ 2 - ‖v‖ ^ 2
  simpa only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hnorm] using hdot

/-- Rogers.hl:1256 `VORONOI_CLOSED_EQ_LEMMA`. -/
theorem p2g_VORONOI_CLOSED_EQ_LEMMA (V : Set V3) (u v : V3) (hP : Packing V) (hu : u ∈ V)
    (hv : v ∈ V) (h : voronoiClosed V u = voronoiClosed V v) : u = v := by
  have _ := hP; have _ := hv
  have h1 := h ▸ (p2g_CENTER_IN_VORONOI_CELL V u).1
  exact dist_le_zero.1 (by simpa using h1 u hu)

/-- `closestPoint K x = x` whenever `x ∈ K`. -/
theorem p2g_CLOSEST_POINT_MEM (K : Set V3) (x : V3) (hx : x ∈ K) : closestPoint K x = x := by
  have h := Classical.epsilon_spec
    (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z)
    ⟨x, hx, fun _ _ => by rw [dist_self]; exact dist_nonneg⟩
  exact (dist_le_zero.1 ((h.2 x hx).trans (by rw [dist_self]))).symm

/-- Rogers.hl:1342 `OMEGA_LIST_N_EQ`. -/
theorem p2g_OMEGA_LIST_N_EQ (V : Set V3) (ul : List V3) (i : ℕ)
    (h : omegaListN V ul i ∈ voronoiList V (truncateSimplex (i + 1) ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i :=
  p2g_CLOSEST_POINT_MEM _ _ h

/-- Rogers.hl:1267 `ODIGPXU_lemma`. -/
theorem p2g_ODIGPXU_lemma (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s ≤ t := by
  have _ := hP
  by_contra hcon
  have hst : t < s := lt_of_not_ge hcon
  have hq2 : (1 - t / s) • p0 + (t / s) • p = q := smul_right_injective V3 hs.ne' (by
    dsimp only
    rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ hs.ne']
    linear_combination (norm := module) heq)
  have hseg : q ∈ openSegment ℝ p0 p :=
    ⟨1 - t / s, t / s, sub_pos.2 ((div_lt_one hs).2 hst), div_pos ht hs, by ring, hq2⟩
  exact hf (Or.inr (h2.1.2.2 p0 p q hp0 (h1.1.1 hp) hq hseg).1)

/-- Rogers.hl:1321 `ODIGPXU`. -/
theorem p2g_ODIGPXU (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s = t :=
  le_antisymm (p2g_ODIGPXU_lemma P f f' p0 p q t s hP hp0 hf h1 h2 hp hq ht hs heq)
    (p2g_ODIGPXU_lemma P f' f p0 q p s t hP hp0 (Set.union_comm f f' ▸ hf) h2 h1 hq hp hs ht heq.symm)

private theorem p2g_voronoiList_truncate_mono (V : Set V3) (ul : List V3) {i j : ℕ}
    (hij : i ≤ j) (hj : j + 1 ≤ ul.length) :
    voronoiList V (truncateSimplex j ul) ⊆ voronoiList V (truncateSimplex i ul) := by
  have hinit : initialSublist (truncateSimplex i ul) (truncateSimplex j ul) := by
    rw [← p2g_TRUNCATE_TRUNCATE_SIMPLEX ul i j hij hj]
    have hlen := ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST j _ ul).1 ⟨rfl, hj⟩).2
    exact ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST i _ (truncateSimplex j ul)).1 ⟨rfl, by omega⟩).1
  have hsub := p2g_SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit
  rintro x hx _ ⟨v, hv, rfl⟩; exact hx _ ⟨v, hsub hv, rfl⟩

/-- Rogers.hl:1360 `OMEGA_LIST_N_IN_FACET`. -/
theorem p2g_OMEGA_LIST_N_IN_FACET (V : Set V3) (ul : List V3) (k i : ℕ) (hP : Packing V)
    (hs : saturated V) (hbar : barV V k ul) (hik : i < k) :
    ∃ F : Set V3, FacetOf F (voronoiList V (truncateSimplex i ul)) ∧
      voronoiList V (truncateSimplex (i + 1) ul) = F ∧
      ∀ j, i < j → j ≤ k → omegaListN V ul j ∈ F := by
  have hkle := p2g_BARV_IMP_K_LE_3 V ul k hbar
  refine ⟨voronoiList V (truncateSimplex (i + 1) ul), ?_, rfl, fun j hj hjk =>
    p2g_voronoiList_truncate_mono V ul (by omega) (by have := hbar.1; omega)
      (p2g_OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)⟩
  rw [p2g_IDBEZAL V _ i _ hs hP (p2g_TRUNCATE_SIMPLEX_BARV V i k ul hbar (by omega)) (by omega)]
  exact ⟨truncateSimplex (i + 1) ul, rfl,
    p2g_TRUNCATE_SIMPLEX_BARV V (i + 1) k ul hbar (by omega),
    p2g_TRUNCATE_TRUNCATE_SIMPLEX ul i (i + 1) (by omega) (by have := hbar.1; omega)⟩

/-- Rogers.hl:1433 `OMEGA_LIST_N_IN_VORONOI_LIST_GEN`. -/
theorem p2g_OMEGA_LIST_N_IN_VORONOI_LIST_GEN (V : Set V3) (ul : List V3) (k i j : ℕ)
    (hP : Packing V) (hs : saturated V) (hbar : barV V k ul) (hij : i ≤ j) (hjk : j ≤ k) :
    omegaListN V ul j ∈ voronoiList V (truncateSimplex i ul) := by
  have _ := hP; have _ := hs
  exact p2g_voronoiList_truncate_mono V ul hij (by have := hbar.1; omega)
    (p2g_OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)

/-- Rogers.hl:1484 `OMEGA_LIST_N_EQ_GEN`. -/
theorem p2g_OMEGA_LIST_N_EQ_GEN (V : Set V3) (ul : List V3) (k i j : ℕ) (hP : Packing V)
    (hs : saturated V) (hbar : barV V k ul) (hij : i < j) (hjk : j ≤ k)
    (hmem : omegaListN V ul i ∈ voronoiList V (truncateSimplex j ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i := by
  have _ := hP; have _ := hs
  exact p2g_OMEGA_LIST_N_EQ V ul i
    (p2g_voronoiList_truncate_mono V ul (by omega) (by have := hbar.1; omega) hmem)

/-- Rogers.hl:1551 `SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET`. -/
theorem p2g_SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET (ul : List V3) (k : ℕ)
    (h : k + 1 ≤ ul.length) : setOfList (truncateSimplex k ul) ⊆ setOfList ul :=
  p2g_SET_OF_LIST_INITIAL_SUBLIST_SUBSET
    ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k (truncateSimplex k ul) ul).1 ⟨rfl, h⟩).1

/-- Rogers.hl:1559 `ROGERS_AFF_DIM_FULL`. -/
theorem p2g_ROGERS_AFF_DIM_FULL (V : Set V3) (ul : List V3) (hbar : barV V 3 ul)
    (hdim : affDim (rogers V ul) = 3) :
    ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → omegaListN V ul i ≠ omegaListN V ul j := by
  classical
  intro i j hi4 hj4 hij hcol
  set u := omegaListN V ul i
  set S := omegaListN V ul '' {k : ℕ | k < 4}
  set TT : Finset ℕ := ((Finset.range 4).erase i).erase j
  have hTTcard : TT.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_range.2 hj4⟩),
      Finset.card_erase_of_mem (Finset.mem_range.2 hi4)]; simp
  have h2 : vectorSpan ℝ S ≤
      Submodule.span ℝ (↑(TT.image (fun k : ℕ => omegaListN V ul k -ᵥ u)) : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right_ne ℝ (⟨i, hi4, rfl⟩ : u ∈ S)]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨⟨m, hm4, rfl⟩, hxne⟩, rfl⟩
    have hmi : m ≠ i := fun h => hxne (h ▸ rfl)
    have hmj : m ≠ j := fun h => hxne (h ▸ hcol.symm)
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨m, Finset.mem_erase.2 ⟨hmj, Finset.mem_erase.2 ⟨hmi, Finset.mem_range.2 hm4⟩⟩, rfl⟩)
  have h3 : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 := by
    have hsp : Module.finrank ℝ (Submodule.span ℝ (↑(TT.image (fun k : ℕ => omegaListN V ul k -ᵥ u)) : Set V3)) ≤
        (TT.image (fun k : ℕ => omegaListN V ul k -ᵥ u)).card := by
      simpa using finrank_span_le_card (R := ℝ) (M := V3) (↑(TT.image (fun k : ℕ => omegaListN V ul k -ᵥ u)) : Set V3)
    exact (Submodule.finrank_mono h2).trans (hsp.trans (Finset.card_image_le.trans hTTcard.le))
  have hdimS : affDim (convexHull ℝ S) = 3 := by
    have hlen4 : ul.length = 4 := hbar.1
    rw [rogers, hlen4] at hdim; exact hdim
  have hSne : S ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨u, ⟨i, hi4, rfl⟩⟩
  rw [p2g_affDim_convexHull, affDim, ite_eq_right hSne] at hdimS
  omega

/-- HOL `AFF_DIM_FINITE_UNION_LE` (`Rogers.hl:1657`). -/
theorem p2g_AFF_DIM_FINITE_UNION_LE (s t : Set V3) (hs : s.Finite) :
    affDim (s ∪ t) ≤ (Nat.card s : ℤ) + affDim t := by
  have hspanUnion : ∀ (p0 : V3), p0 ∈ s ∪ t →
      vectorSpan ℝ (s ∪ t) ≤
        Submodule.span ℝ ((· -ᵥ p0) '' (s \ {p0})) ⊔ Submodule.span ℝ ((· -ᵥ p0) '' (t \ {p0})) :=
    fun p0 hp0 => by
      rw [vectorSpan_eq_span_vsub_set_right_ne ℝ hp0, Submodule.span_le]
      rintro _ ⟨x, ⟨hx | hx, hne⟩, rfl⟩
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, ⟨hx, hne⟩, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, ⟨hx, hne⟩, rfl⟩)
  by_cases hA : s ∪ t = ∅
  · rw [hA, affDim_empty]
    by_cases ht : t = ∅
    · rw [ht, affDim_empty]; omega
    · have := p2g_affDim_of_nonempty ht; omega
  obtain ⟨p0, hp0A⟩ := Set.ne_empty_iff_nonempty.1 hA
  have hsd : (s \ {p0}).Finite := hs.sdiff
  have hcardle : Nat.card (s \ {p0} : Set V3) ≤ Nat.card s := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact Set.ncard_le_ncard Set.sdiff_subset hs
  by_cases hp0t : p0 ∈ t
  · have htne : t ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨p0, hp0t⟩
    have hvt := vectorSpan_eq_span_vsub_set_right_ne ℝ hp0t
    have hchain : Module.finrank ℝ (vectorSpan ℝ (s ∪ t)) ≤
        Nat.card s + Module.finrank ℝ (vectorSpan ℝ t) := by
      have h1 := Submodule.finrank_mono (hspanUnion p0 hp0A)
      have h2 := p2g_finrank_sup_le (Submodule.span ℝ ((· -ᵥ p0) '' (s \ {p0})))
        (Submodule.span ℝ ((· -ᵥ p0) '' (t \ {p0})))
      have h3 := (p2g_span_image_le_ncard (s \ {p0}) hsd p0).trans hcardle
      rw [← hvt] at h1 h2; omega
    rw [affDim, ite_eq_right hA, affDim, ite_eq_right htne]; omega
  · have hp0s : p0 ∈ s := hp0A.resolve_right hp0t
    have hcnt : Nat.card (s \ {p0} : Set V3) + 1 = Nat.card s := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
        ← Set.ncard_insert_of_notMem (a := p0) (s := s \ {p0}) (by simp) hsd,
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp0s]
    rcases Set.eq_empty_or_nonempty t with rfl | ⟨p1, hp1⟩
    · have hsne : s ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨p0, hp0s⟩
      rw [Set.union_empty, affDim, affDim_empty, ite_eq_right hsne,
        vectorSpan_eq_span_vsub_set_right_ne ℝ hp0s]
      have := p2g_span_image_le_ncard (s \ {p0}) hsd p0; omega
    · have hvt2 := vectorSpan_eq_span_vsub_set_right_ne ℝ hp1
      have hsubUt : Submodule.span ℝ ((· -ᵥ p0) '' (t \ {p0})) ≤
          vectorSpan ℝ t ⊔ (ℝ ∙ (p1 -ᵥ p0)) := by
        rw [Submodule.span_le, hvt2]
        rintro _ ⟨x, ⟨hxt, -⟩, rfl⟩
        dsimp only
        by_cases hxp1 : x = p1
        · exact Submodule.mem_sup_right (Submodule.subset_span (hxp1 ▸ rfl))
        · rw [show (x -ᵥ p0 : V3) = (x -ᵥ p1) + (p1 -ᵥ p0) by simp [vsub_eq_sub]]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.subset_span ⟨x, ⟨hxt, hxp1⟩, rfl⟩))
            (Submodule.mem_sup_right (Submodule.subset_span rfl))
      have h1le : Module.finrank ℝ (ℝ ∙ (p1 -ᵥ p0 : V3)) ≤ 1 := by
        by_cases hc : p1 -ᵥ p0 = 0
        · rw [Submodule.span_singleton_eq_bot.2 hc, finrank_bot]; omega
        · rw [finrank_span_singleton hc]
      have hchain : Module.finrank ℝ (vectorSpan ℝ (s ∪ t)) ≤
          Nat.card (s \ {p0} : Set V3) + (Module.finrank ℝ (vectorSpan ℝ t) + 1) := by
        have h1 := Submodule.finrank_mono (hspanUnion p0 hp0A)
        have h2 := p2g_finrank_sup_le (Submodule.span ℝ ((· -ᵥ p0) '' (s \ {p0})))
          (Submodule.span ℝ ((· -ᵥ p0) '' (t \ {p0})))
        have h3 := p2g_span_image_le_ncard (s \ {p0}) hsd p0
        have h4 := (Submodule.finrank_mono hsubUt).trans (p2g_finrank_sup_le (vectorSpan ℝ t) (ℝ ∙ (p1 -ᵥ p0)))
        omega
      rw [affDim, ite_eq_right hA, affDim, ite_eq_right (Set.ne_empty_iff_nonempty.2 ⟨p1, hp1⟩)]
      omega

/-- HOL `GLTVHUM_concl` (pack_concl.hl:17-19). -/
theorem GLTVHUM_concl : ∀ (V : Set V3) (u0 p : V3), Packing V ∧ saturated V → u0 ∈ V →
    (p ∈ voronoiClosed V u0 ↔
      ∃ vl : List V3, barV V 3 vl ∧ p ∈ rogers V vl ∧ truncateSimplex 0 vl = [u0]) := by
  rintro V u0 p ⟨hP, hs⟩ hu0
  have hset := p2g_GLTVHUM_lemma1 V [u0] 0 hP hs (by omega) (p2g_barV_0 V hP u0 hu0) 3 (by omega) le_rfl
  rw [← p2g_VORONOI_LIST_SING V u0, hset]
  constructor
  · rintro ⟨_, ⟨vl, ⟨hb, ht⟩, rfl⟩, hpT⟩
    exact ⟨vl, hb, p2g_rogers_window V vl hb ▸ hpT, ht⟩
  · rintro ⟨vl, hb, hp, ht⟩
    exact ⟨_, ⟨vl, ⟨hb, ht⟩, rfl⟩, (p2g_rogers_window V vl hb).symm ▸ hp⟩

end Kepler.Text
