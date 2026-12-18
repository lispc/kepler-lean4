module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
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
public import Mathlib.Data.Set.Operations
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
public import Kepler.Text.Packing.Rogers.VoronoiFacets
public import Kepler.Text.Packing.Rogers.RogersCover

@[expose] public section

/-!
# Rogers Simplices: Voronoi Affine Dimension `MHFTTZN1..4` and Base Angle Cases (`Rogers.hl`, Part 1C)

Port of Flyspeck `packing/Rogers.hl` (lines 4050–5365):
* Affine dimension of `barV` point sets and Voronoi lists (`MHFTTZN_lemma`,
  `MHFTTZN_lemma2`, `MHFTTZN1..4`).
* Obtuse-angle arc/angle criteria and 1–2 point circumcenter base cases
  (`ARCV_GT_PI2`, `XYOFCGX_1`, `CIRCUMCENTER_2`, `XYOFCGX_2`, `ANGLE_GT_PI2`,
  `AZIM_COMPL_EXT`, `AZIM_EQ_SYM`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical EuclideanGeometry

private def p6dot (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' x y := dotProduct_add a.ofLp x.ofLp y.ofLp
  map_smul' r x := by simp [dotProduct_smul]

private theorem p6_bis_dot (p q x : V3) :
    x ∈ bis p q ↔ 2 * ((q - p) ⬝ᵥ x) = q ⬝ᵥ q - p ⬝ᵥ p := by
  have hsq : ∀ z : V3, dist x z ^ 2 = x ⬝ᵥ x - 2 * (z ⬝ᵥ x) + z ⬝ᵥ z := fun z => by
    rw [dist_eq_norm, norm_sq_eq_dot]
    show (x.ofLp - z.ofLp) ⬝ᵥ (x.ofLp - z.ofLp) = _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm x.ofLp z.ofLp]; ring
  have hsub : 2 * ((q - p) ⬝ᵥ x) = 2 * (q ⬝ᵥ x) - 2 * (p ⬝ᵥ x) := by
    show 2 * ((q.ofLp - p.ofLp) ⬝ᵥ x.ofLp) = _; rw [sub_dotProduct]; ring
  constructor
  · intro h; have h2 : dist x p ^ 2 = dist x q ^ 2 := congrArg (· ^ 2) h
    rw [hsq p, hsq q] at h2; linarith
  · intro h; refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [hsq p, hsq q]; linarith

private theorem p6_bis_affspan (p q : V3) :
    (affineSpan ℝ (bis p q) : Set V3) = bis p q := by
  by_cases hpq : p = q
  · subst hpq
    have hb : bis p p = Set.univ := by ext x; simp [bis]
    rw [hb, AffineSubspace.span_univ]; rfl
  · set c : V3 := (2 : ℝ) • (q - p)
    have hcne : c ≠ 0 := smul_ne_zero two_ne_zero (sub_ne_zero.2 (Ne.symm hpq))
    have hcc : c ⬝ᵥ c ≠ 0 := fun h => hcne (by have hz := dotProduct_self_eq_zero.1 h; rwa [WithLp.ofLp_eq_zero] at hz)
    have hcxdot : ∀ x : V3, c ⬝ᵥ x = 2 * ((q - p) ⬝ᵥ x) := fun x => by
      show ((2 : ℝ) • (q - p).ofLp) ⬝ᵥ x.ofLp = _; rw [smul_dotProduct, smul_eq_mul]
    set x0 : V3 := ((q ⬝ᵥ q - p ⬝ᵥ p) / (c ⬝ᵥ c)) • c
    have hx0 : c ⬝ᵥ x0 = q ⬝ᵥ q - p ⬝ᵥ p := by
      show c.ofLp ⬝ᵥ (((q ⬝ᵥ q - p ⬝ᵥ p) / (c ⬝ᵥ c)) • c.ofLp) = _
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcc]
    have hW : bis p q = ↑(AffineSubspace.mk' x0 (LinearMap.ker (p6dot c))) := by
      ext x; rw [p6_bis_dot, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
      show 2 * ((q - p) ⬝ᵥ x) = q ⬝ᵥ q - p ⬝ᵥ p ↔ c ⬝ᵥ (x - x0) = 0
      rw [show c ⬝ᵥ (x - x0) = c ⬝ᵥ x - c ⬝ᵥ x0 from dotProduct_sub c.ofLp x.ofLp x0.ofLp,
        hx0, hcxdot x, sub_eq_zero]
    rw [hW, AffineSubspace.affineSpan_coe]

private theorem p6_affDim_affineSpan (s : Set V3) :
    affDim ((affineSpan ℝ s : Set V3)) = affDim s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [affDim_empty, AffineSubspace.span_empty]
  · have hne : s ≠ ∅ := Set.ne_empty_iff_nonempty.mpr hs
    have hne2 : (affineSpan ℝ s : Set V3) ≠ ∅ :=
      Set.ne_empty_iff_nonempty.mpr (hs.mono (subset_affineSpan ℝ s))
    simp only [affDim, hne, hne2, ↓reduceIte]
    rw [← AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s), direction_affineSpan]

private theorem p6_affspan_eq_of_dim (s t : Set V3) (hs : s.Nonempty) (hsub : s ⊆ t)
    (ht : (affineSpan ℝ t : Set V3) = t) (hd : affDim s = affDim t) :
    (affineSpan ℝ s : Set V3) = t := by
  have hle : affineSpan ℝ s ≤ affineSpan ℝ t := affineSpan_le.2 (ht.symm ▸ hsub)
  have hdirs : (affineSpan ℝ s).direction = (affineSpan ℝ t).direction := by
    rw [direction_affineSpan, direction_affineSpan]
    have hfr : Module.finrank ℝ (vectorSpan ℝ t) ≤ Module.finrank ℝ (vectorSpan ℝ s) := by
      simp only [affDim, Set.ne_empty_iff_nonempty.mpr hs,
        Set.ne_empty_iff_nonempty.mpr (hs.mono hsub), ↓reduceIte] at hd
      exact (Nat.cast_injective hd).ge
    exact Submodule.eq_of_le_of_finrank_le (vectorSpan_mono (k := ℝ) hsub) hfr
  rw [AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirs (hs.mono (subset_affineSpan ℝ s)) hle, ht]

private theorem p6_affDim_inter_hyper (A H : Set V3) (c : V3) (d : ℝ)
    (hH : ∀ x : V3, x ∈ H ↔ c ⬝ᵥ x = d)
    (hA : (affineSpan ℝ A : Set V3) = A) (hIntNe : (A ∩ H).Nonempty)
    (hnot : ¬ A ⊆ H) : affDim (A ∩ H) = affDim A - 1 := by
  classical
  obtain ⟨p0, hp0A, hp0H⟩ := hIntNe
  have hp0H' : c ⬝ᵥ p0 = d := (hH p0).1 hp0H
  obtain ⟨z, hzA, hzH⟩ := Set.not_subset.mp hnot
  have hu_ex : ∃ u ∈ vectorSpan ℝ A, c ⬝ᵥ u ≠ 0 := by
    refine ⟨z - p0, Submodule.subset_span (Set.mem_vsub.2 ⟨z, hzA, p0, hp0A, rfl⟩), fun h0 => hzH ((hH z).2 ?_)⟩
    have : c ⬝ᵥ z - c ⬝ᵥ p0 = 0 := Eq.trans (dotProduct_sub c.ofLp z.ofLp p0.ofLp).symm h0
    linarith
  obtain ⟨u, huD, hu0⟩ := hu_ex
  set K : Submodule ℝ V3 := vectorSpan ℝ (A ∩ H)
  have hKkerle : K ≤ LinearMap.ker (p6dot c) := by
    dsimp only [K]; rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show c ⬝ᵥ (x - y) = 0
    rw [show c ⬝ᵥ (x - y) = c ⬝ᵥ x - c ⬝ᵥ y from dotProduct_sub c.ofLp x.ofLp y.ofLp,
      (hH x).1 hx.2, (hH y).1 hy.2, sub_self]
  have hKle : K ≤ vectorSpan ℝ A := vectorSpan_mono (k := ℝ) Set.inter_subset_left
  have hkerD : ∀ w ∈ vectorSpan ℝ A, c ⬝ᵥ w = 0 → w ∈ K := fun w hwD hw0 => by
    have hmemA : w +ᵥ p0 ∈ A := hA ▸ AffineSubspace.vadd_mem_of_mem_direction
      (direction_affineSpan ℝ A ▸ hwD) (subset_affineSpan ℝ A hp0A)
    have hmemH : c ⬝ᵥ (w +ᵥ p0) = d := by
      show c.ofLp ⬝ᵥ (w.ofLp + p0.ofLp) = d
      rw [dotProduct_add, hw0, hp0H', zero_add]
    exact Submodule.subset_span (Set.mem_vsub.2 ⟨w +ᵥ p0, ⟨hmemA, (hH _).2 hmemH⟩, p0, ⟨hp0A, hp0H⟩, by simp⟩)
  have hsup : vectorSpan ℝ A = K ⊔ Submodule.span ℝ {u} := by
    refine le_antisymm (fun w hwD => ?_) (sup_le hKle (Submodule.span_le.2 (Set.singleton_subset_iff.2 huD)))
    refine Submodule.mem_sup.2 ⟨w - (c ⬝ᵥ w / c ⬝ᵥ u) • u, hkerD _
      (sub_mem hwD (Submodule.smul_mem _ _ huD)) ?_,
      (c ⬝ᵥ w / c ⬝ᵥ u) • u, Submodule.mem_span_singleton.2 ⟨_, rfl⟩, sub_add_cancel _ _⟩
    show c.ofLp ⬝ᵥ (w.ofLp - (c ⬝ᵥ w / c ⬝ᵥ u) • u.ofLp) = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hu0, sub_self]
  have hinf : K ⊓ Submodule.span ℝ {u} = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨hwK, hwS⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hwS
    have h1 : s * (c ⬝ᵥ u) = 0 := by
      have hk : c.ofLp ⬝ᵥ (s • u.ofLp) = 0 := hKkerle hwK
      rwa [dotProduct_smul, smul_eq_mul] at hk
    rw [(mul_eq_zero.mp h1).resolve_right hu0, zero_smul]
  have hune : u ≠ 0 := fun h => hu0 (by simp [h])
  have hfr : Module.finrank ℝ K + 1 = Module.finrank ℝ (vectorSpan ℝ A) := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span ℝ {u})
    rw [hinf, finrank_bot, finrank_span_singleton hune, ← hsup] at h2; omega
  have hne' : A ∩ H ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨p0, hp0A, hp0H⟩
  have hneA' : A ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨p0, hp0A⟩
  simp only [affDim, hne', hneA', ↓reduceIte]
  change (Module.finrank ℝ K : ℤ) = (Module.finrank ℝ (vectorSpan ℝ A) : ℤ) - 1; omega

private theorem p6_affDim_inter_bis (A : Set V3) (p q : V3)
    (hA : (affineSpan ℝ A : Set V3) = A) (hIntNe : (A ∩ bis p q).Nonempty)
    (hnot : ¬ A ⊆ bis p q) : affDim (A ∩ bis p q) = affDim A - 1 :=
  p6_affDim_inter_hyper A (bis p q) ((2 : ℝ) • (q - p)) (q ⬝ᵥ q - p ⬝ᵥ p)
    (fun x => by rw [p6_bis_dot]; show _ ↔ ((2 : ℝ) • (q - p).ofLp) ⬝ᵥ x.ofLp = _; rw [smul_dotProduct, smul_eq_mul])
    hA hIntNe hnot

private theorem p6_voronoiList_nonempty (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : (voronoiList V ul).Nonempty := by
  by_contra h0
  have hkle := BARV_IMP_K_LE_3 V ul k hbar
  have hdim := AFF_DIM_VORONOI_LIST V ul k hbar
  rw [Set.not_nonempty_iff_eq_empty.mp h0, affDim_empty] at hdim; omega

private theorem p6_sInter_bis_insert (p y : V3) (S : Set V3) :
    ⋂₀ {bis p u | u ∈ insert y S} = bis p y ∩ ⋂₀ {bis p u | u ∈ S} := by
  have himg : {bis p u | u ∈ insert y S} = insert (bis p y) {bis p u | u ∈ S} := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact ⟨by rintro ⟨u, rfl | hu, rfl⟩; exacts [Or.inl rfl, Or.inr ⟨u, hu, rfl⟩],
      by rintro (rfl | ⟨u, hu, rfl⟩); exacts [⟨y, Or.inl rfl, rfl⟩, ⟨u, Or.inr hu, rfl⟩]⟩
  rw [himg, Set.sInter_insert]

private theorem p6_list_step {V : Set V3} {ul : List V3} {k : ℕ} (hbar : barV V (k + 1) ul) :
    barV V k ul.dropLast ∧ hdV ul.dropLast = hdV ul ∧
    ul = ul.dropLast ++ [elV ul (ul.length - 1)] ∧
    setOfList ul = insert (elV ul (ul.length - 1)) (setOfList ul.dropLast) ∧
    elV ul (ul.length - 1) ∈ V := by
  have hlen : ul.length = k + 1 + 1 := hbar.1
  have htr : truncateSimplex k ul = ul.dropLast := by
    have h := TRUNCATE_SIMPLEX_EQ_BUTLAST ul (by omega)
    rwa [show ul.length - 2 = k by omega] at h
  have hbarvl : barV V k ul.dropLast := htr ▸ TRUNCATE_SIMPLEX_BARV V k (k + 1) ul hbar (by omega)
  have hhdv : hdV ul.dropLast = hdV ul := htr ▸ HD_TRUNCATE_SIMPLEX ul k (by omega)
  have happ : ul = ul.dropLast ++ [elV ul (ul.length - 1)] := by
    have h := LIST_EQ_TRUNCATE_SIMPLEX_APPEND_LAST ul (by omega)
    rwa [show ul.length - 2 = k by omega, htr] at h
  have hset : setOfList ul = insert (elV ul (ul.length - 1)) (setOfList ul.dropLast) := by
    conv_lhs => rw [happ]
    ext x; simp only [setOfList, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, Set.mem_insert_iff]; tauto
  have hlastV : elV ul (ul.length - 1) ∈ V := BARV_SUBSET V (k + 1) ul hbar (by rw [hset]; simp)
  exact ⟨hbarvl, hhdv, happ, hset, hlastV⟩

/-- Rogers.hl:4053 `MHFTTZN_lemma`. -/
theorem MHFTTZN_lemma (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    (affineSpan ℝ (voronoiList V ul) : Set V3) =
      ⋂₀ {bis (hdV ul) u | u ∈ setOfList ul} := by
  revert ul
  induction k with
  | zero =>
    intro ul hbar
    have hVh : hdV ul ∈ V := BARV_SUBSET V 0 ul hbar (HD_IN_SET_OF_LIST ul (by have := hbar.1; omega))
    have hball : Metric.ball (hdV ul) 1 ⊆ voronoiClosed V (hdV ul) := fun x hx w hw => by
      rcases eq_or_ne w (hdV ul) with rfl | hne
      · exact le_rfl
      · have hge : 2 ≤ dist w (hdV ul) := by
          by_contra hc; exact hne ((packing_lt V).mp hP w (hdV ul) hw hVh (not_le.1 hc))
        linarith [Metric.mem_ball.1 hx, dist_triangle w x (hdV ul), dist_comm w x]
    rw [LENGTH_1_LEMMA ul hbar.1, VORONOI_LIST_SING,
      CONTAINS_BALL_AFFINE_HULL _ (hdV ul) 1 one_pos hball, AffineSubspace.top_coe]
    have hset : setOfList [hdV ul] = {hdV ul} := by simp [setOfList]
    rw [hset]; symm; ext x; simp [bis, hdV]
  | succ k ih =>
    intro ul hbar
    obtain ⟨hbarvl, hhdv, happ, hsetsplit, hlastV⟩ := p6_list_step hbar
    have ihvl := hhdv ▸ ih ul.dropLast hbarvl
    have hdl1 : 1 ≤ ul.dropLast.length := by
      have hlen := hbar.1; have := LENGTH_BUTLAST ul (by omega); omega
    obtain ⟨h0, tl0, hcons0⟩ := LENGTH_IMP_CONS ul.dropLast hdl1
    have hB1 := VORONOI_LIST_INTER_BIS V ul.dropLast (elV ul (ul.length - 1)) h0 tl0
      (BARV_SUBSET V k ul.dropLast hbarvl) hlastV hcons0
    rw [show h0 = hdV ul from by rw [← hhdv, hcons0]; simp [hdV], ← happ] at hB1
    set y := elV ul (ul.length - 1)
    set A0 := (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3)
    rw [← hB1, hsetsplit, p6_sInter_bis_insert]
    by_cases hcase : A0 ⊆ bis (hdV ul) y
    · rw [Set.inter_eq_self_of_subset_left (fun x hx => hcase (subset_affineSpan ℝ _ hx)),
        show (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3) = A0 from rfl, ihvl,
        Set.inter_comm, Set.inter_eq_self_of_subset_left (ihvl ▸ hcase)]
    · have hsubA1 : voronoiList V ul.dropLast ∩ bis (hdV ul) y ⊆ A0 ∩ bis (hdV ul) y :=
        Set.inter_subset_inter (subset_affineSpan ℝ _) Subset.rfl
      have hvne2 : (voronoiList V ul.dropLast ∩ bis (hdV ul) y).Nonempty :=
        hB1.symm ▸ p6_voronoiList_nonempty V ul (k + 1) hbar
      have hAaff : (affineSpan ℝ A0 : Set V3) = A0 := by rw [AffineSubspace.affineSpan_coe]
      have hdimA0 : affDim A0 = 3 - k := by
        rw [p6_affDim_affineSpan]; exact AFF_DIM_VORONOI_LIST V ul.dropLast k hbarvl
      refine (p6_affspan_eq_of_dim _ _ hvne2 hsubA1 ?_ ?_).trans (by rw [ihvl, Set.inter_comm])
      · refine le_antisymm (fun x hx => ⟨?_, ?_⟩) (subset_affineSpan ℝ _)
        · exact hAaff ▸ (AffineSubspace.le_def _ _).mp (affineSpan_mono ℝ Set.inter_subset_left) hx
        · exact p6_bis_affspan (hdV ul) y ▸ (AffineSubspace.le_def _ _).mp (affineSpan_mono ℝ Set.inter_subset_right) hx
      · rw [hB1, AFF_DIM_VORONOI_LIST V ul (k + 1) hbar,
          p6_affDim_inter_bis A0 (hdV ul) y hAaff (hvne2.mono hsubA1) hcase, hdimA0]; omega

private theorem p6_affDim_le_card (S : Set V3) (hfin : S.Finite) (hne : S.Nonempty) :
    affDim S + 1 ≤ (Nat.card S : ℤ) := by
  have : Fintype ↥S := hfin.fintype
  have : Nonempty ↥S := hne.to_subtype
  have h1 := finrank_vectorSpan_range_add_one_le (k := ℝ) (V := V3) (P := V3) (fun x : ↥S => (x : V3))
  rw [Subtype.range_coe] at h1
  simp only [affDim, Set.ne_empty_iff_nonempty.mpr hne, ↓reduceIte, Nat.card_eq_fintype_card]; omega

/-- HOL `AFFINE_INDEPENDENT_IFF_CARD` direction. -/
theorem p6_affdep_of_dim (S : Set V3) (hfin : S.Finite)
    (h : (Nat.card S : ℤ) ≤ affDim S + 1) : ¬affineDependent S := by
  rw [affineDependent, not_not]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact affineIndependent_of_subsingleton ℝ _
  · have : Fintype ↥S := hfin.fintype
    have : Nonempty ↥S := hne.to_subtype
    have hpos : 0 < Fintype.card ↥S := Fintype.card_pos
    simp only [affDim, Set.ne_empty_iff_nonempty.mpr hne, ↓reduceIte, Nat.card_eq_fintype_card] at h
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ (fun x : ↥S => (x : V3))
      (show Fintype.card ↥S = Fintype.card ↥S - 1 + 1 by omega), Subtype.range_coe]
    omega

private theorem p6_affDim_insert (S : Set V3) (y : V3) (hne : S.Nonempty)
    (hy : y ∉ (affineSpan ℝ S : Set V3)) :
    affDim (insert y S) = affDim S + 1 := by
  obtain ⟨y0, hy0⟩ := hne
  set D := vectorSpan ℝ S
  have mD : ∀ a ∈ S, ∀ b ∈ S, (a - b) ∈ D := fun a ha b hb =>
    Submodule.subset_span (Set.mem_vsub.2 ⟨a, ha, b, hb, rfl⟩)
  have hvec : vectorSpan ℝ (insert y S) = D ⊔ Submodule.span ℝ {y - y0} := by
    have hgen : y - y0 ∈ vectorSpan ℝ (insert y S) :=
      Submodule.subset_span (Set.mem_vsub.2 ⟨y, Set.mem_insert _ _, y0, Set.mem_insert_of_mem _ hy0, rfl⟩)
    refine le_antisymm ?_ (sup_le (vectorSpan_mono (k := ℝ) (Set.subset_insert y S))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 hgen)))
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, x', hx', rfl⟩
    rcases hx with rfl | hx <;> rcases hx' with rfl | hx'
    · simp
    · dsimp only; rw [vsub_eq_sub, show x - x' = (x - y0) - (x' - y0) by abel]
      exact sub_mem (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.mem_sup_left (mD x' hx' y0 hy0))
    · dsimp only; rw [vsub_eq_sub, show x - x' = (x - y0) - (x' - y0) by abel]
      exact sub_mem (Submodule.mem_sup_left (mD x hx y0 hy0))
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    · exact Submodule.mem_sup_left (mD x hx x' hx')
  have hvD : y - y0 ∉ D := fun h => hy (by
    have hmem := AffineSubspace.vadd_mem_of_mem_direction (by rw [direction_affineSpan]; exact h) (subset_affineSpan ℝ S hy0)
    rwa [vadd_eq_add, sub_add_cancel] at hmem)
  have hinf : D ⊓ Submodule.span ℝ {y - y0} = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨hwK, hwS⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hwS
    by_cases hs0 : s = 0
    · simp [hs0]
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hs0] using Submodule.smul_mem D s⁻¹ hwK) hvD
  have hvyne : y - y0 ≠ 0 := fun h => hvD (h ▸ Submodule.zero_mem D)
  have hfr : Module.finrank ℝ (vectorSpan ℝ (insert y S)) = Module.finrank ℝ D + 1 := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span ℝ {y - y0})
    rw [hinf, finrank_bot, finrank_span_singleton hvyne, ← hvec] at h2; omega
  simp only [affDim, Set.ne_empty_iff_nonempty.mpr ⟨y0, Set.mem_insert_of_mem _ hy0⟩,
    Set.ne_empty_iff_nonempty.mpr ⟨y0, hy0⟩, ↓reduceIte, hfr]
  change (Module.finrank ℝ D : ℤ) + 1 = (Module.finrank ℝ D : ℤ) + 1; rfl

/-- Rogers.hl:4340 `MHFTTZN_lemma2`. -/
theorem MHFTTZN_lemma2 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    affDim (setOfList ul) = (k : ℤ) ∧
      ∀ u v : V3, u ∈ (affineSpan ℝ (voronoiList V ul) : Set V3) →
        v ∈ (affineSpan ℝ (setOfList ul) : Set V3) →
          (u - circumcenter (setOfList ul)) ⬝ᵥ (v - circumcenter (setOfList ul)) = 0 := by
  revert ul
  induction k with
  | zero =>
    intro ul hbar
    rw [LENGTH_1_LEMMA ul hbar.1]
    have hset : setOfList [hdV ul] = {hdV ul} := by simp [setOfList]
    refine ⟨by rw [hset, affDim_singleton]; rfl, fun u v _ hv => ?_⟩
    rw [hset, CIRCUMCENTER_1]
    rw [hset, show (affineSpan ℝ ({hdV ul} : Set V3) : Set V3) = {hdV ul} by ext z; simp] at hv
    rw [hv, sub_self, dotProduct_zero]
  | succ k ih =>
    intro ul hbar
    obtain ⟨hbarvl, hhdv, -, hsetsplit, -⟩ := p6_list_step hbar
    have ihvl := ih ul.dropLast hbarvl
    have hsub : setOfList ul.dropLast ⊆ setOfList ul := by rw [hsetsplit]; exact Set.subset_insert _ _
    have hdl1 : 1 ≤ ul.dropLast.length := by
      have hlen := hbar.1; have := LENGTH_BUTLAST ul (by omega); omega
    have hneSvl : (setOfList ul.dropLast).Nonempty := ⟨hdV ul.dropLast, HD_IN_SET_OF_LIST _ hdl1⟩
    have hE : (setOfList ul : Set V3) = (ul.toFinset : Set V3) := by ext x; simp [setOfList]
    have hfinS : (setOfList ul).Finite := hE ▸ ul.toFinset.finite_toSet
    have hcardle : Nat.card (setOfList ul) ≤ k + 1 + 1 := by
      rw [hE, Nat.card_coe_set_eq, ncard_coe_finset]
      exact (List.toFinset_card_le ul).trans (le_of_eq hbar.1)
    have hSne : (setOfList ul).Nonempty := ⟨hdV ul, HD_IN_SET_OF_LIST ul (by have := hbar.1; omega)⟩
    have hA1 : affDim (setOfList ul) = (k : ℤ) + 1 := by
      have hle : affDim (setOfList ul) ≤ (k : ℤ) + 1 := by
        have := p6_affDim_le_card _ hfinS hSne; omega
      by_contra hne_dim
      set y := elV ul (ul.length - 1); set HD := hdV ul
      have hyin : y ∈ (affineSpan ℝ (setOfList ul.dropLast) : Set V3) := by
        by_contra hcon
        have hins := p6_affDim_insert (setOfList ul.dropLast) y hneSvl hcon
        rw [← hsetsplit] at hins; have := ihvl.1; omega
      set A0 := (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3)
      have hA0ih : A0 = ⋂₀ {bis HD u | u ∈ setOfList ul.dropLast} :=
        hhdv ▸ MHFTTZN_lemma V ul.dropLast k hP hbarvl
      have hHDmem : HD ∈ (affineSpan ℝ (setOfList ul.dropLast) : Set V3) :=
        subset_affineSpan ℝ _ (hhdv ▸ HD_IN_SET_OF_LIST ul.dropLast hdl1)
      have hconst : ∀ p ∈ A0, (y - HD) ⬝ᵥ p = (y - HD) ⬝ᵥ circumcenter (setOfList ul.dropLast) := fun p hp => by
        have h1 := ihvl.2 p y hp hyin; have h2 := ihvl.2 p HD hp hHDmem
        have h3 : (y - HD) ⬝ᵥ (p - circumcenter (setOfList ul.dropLast)) = 0 := by
          show (y.ofLp - HD.ofLp) ⬝ᵥ (p.ofLp - (circumcenter (setOfList ul.dropLast)).ofLp) = 0
          rw [WithLp.ofLp_sub, dotProduct_comm, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h1 h2
          rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]; linarith
        have h4 : (y - HD) ⬝ᵥ (p - circumcenter (setOfList ul.dropLast)) =
            (y - HD) ⬝ᵥ p - (y - HD) ⬝ᵥ circumcenter (setOfList ul.dropLast) :=
          dotProduct_sub (y - HD).ofLp p.ofLp _
        linarith
      have hsplitA1 : (affineSpan ℝ (voronoiList V ul) : Set V3) = A0 ∩ bis HD y := by
        rw [MHFTTZN_lemma V ul (k + 1) hP hbar, hsetsplit, p6_sInter_bis_insert, ← hA0ih, Set.inter_comm]
      have hwne := p6_voronoiList_nonempty V ul (k + 1) hbar
      have hw2 : hwne.choose ∈ A0 ∩ bis HD y := hsplitA1 ▸ subset_affineSpan ℝ _ hwne.choose_spec
      have hsubhull : A0 ⊆ (affineSpan ℝ (voronoiList V ul) : Set V3) := fun p hp => by
        rw [hsplitA1]
        exact ⟨hp, (p6_bis_dot HD y p).2 (by rw [hconst p hp, ← hconst _ hw2.1, (p6_bis_dot HD y _).1 hw2.2])⟩
      have hsubdim := affDim_mono hsubhull ((p6_voronoiList_nonempty V ul.dropLast k hbarvl).mono (subset_affineSpan ℝ _))
      rw [p6_affDim_affineSpan, p6_affDim_affineSpan, AFF_DIM_VORONOI_LIST V ul.dropLast k hbarvl,
        AFF_DIM_VORONOI_LIST V ul (k + 1) hbar] at hsubdim; omega
    refine ⟨hA1, fun u v hu hv => ?_⟩
    have hdep : ¬affineDependent (setOfList ul) :=
      p6_affdep_of_dim _ hfinS (by rw [hA1]; omega)
    set qc := circumcenter (setOfList ul); set HD := hdV ul
    have hHDmem : HD ∈ setOfList ul := hsub (hhdv ▸ HD_IN_SET_OF_LIST ul.dropLast hdl1)
    have hqcHull : qc ∈ (affineSpan ℝ (setOfList ul) : Set V3) :=
      OAPVION1 _ (Set.ne_empty_iff_nonempty.mpr hSne) hdep
    rw [MHFTTZN_lemma V ul (k + 1) hP hbar] at hu
    have key0 : ∀ y' ∈ setOfList ul, (u - qc) ⬝ᵥ (y' - HD) = 0 := fun y' hy' => by
      have h1 := (p6_bis_dot HD y' u).1 (hu _ ⟨y', hy', rfl⟩)
      have h2 := (p6_bis_dot HD y' qc).1 (show dist qc HD = dist qc y' by
        rw [← OAPVION2 _ hdep HD hHDmem, ← OAPVION2 _ hdep y' hy'])
      show (u.ofLp - qc.ofLp) ⬝ᵥ (y' - HD).ofLp = 0
      rw [sub_dotProduct, dotProduct_comm u.ofLp, dotProduct_comm qc.ofLp]; linarith
    have hKle : vectorSpan ℝ (setOfList ul) ≤ LinearMap.ker (p6dot (u - qc)) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y', hy', rfl⟩
      show (u - qc) ⬝ᵥ (x - y') = 0
      have hx' := key0 x hx; have hy'' := key0 y' hy'
      rw [show (u - qc) ⬝ᵥ (x - HD) = (u - qc) ⬝ᵥ x - (u - qc) ⬝ᵥ HD from dotProduct_sub _ _ _] at hx'
      rw [show (u - qc) ⬝ᵥ (y' - HD) = (u - qc) ⬝ᵥ y' - (u - qc) ⬝ᵥ HD from dotProduct_sub _ _ _] at hy''
      rw [show (u - qc) ⬝ᵥ (x - y') = (u - qc) ⬝ᵥ x - (u - qc) ⬝ᵥ y' from dotProduct_sub _ _ _]; linarith
    exact hKle (direction_affineSpan ℝ (setOfList ul) ▸ AffineSubspace.vsub_mem_direction hv hqcHull)

/-- Rogers.hl:4862 `MHFTTZN1`. -/
theorem MHFTTZN1 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) : affDim (setOfList ul) = (k : ℤ) :=
  (MHFTTZN_lemma2 V ul k hP hbar).1

/-- Rogers.hl:4871 `MHFTTZN2`. -/
theorem MHFTTZN2 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    ∀ p : V3, p ∈ (affineSpan ℝ (voronoiList V ul) : Set V3) ↔
      ∀ u ∈ setOfList ul, p ∈ bis (hdV ul) u := by
  rw [MHFTTZN_lemma V ul k hP hbar]
  intro p; simp only [Set.mem_sInter]
  exact ⟨fun hp u hu => hp _ ⟨u, hu, rfl⟩, fun hp _ ⟨u, hu, h⟩ => h ▸ hp u hu⟩

/-- Rogers.hl:4881 `MHFTTZN3`. -/
theorem MHFTTZN3 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    (affineSpan ℝ (voronoiList V ul) : Set V3) ∩
      (affineSpan ℝ (setOfList ul) : Set V3) = {circumcenter (setOfList ul)} := by
  have hhd : hdV ul ∈ setOfList ul := HD_IN_SET_OF_LIST ul (by have := hbar.1; omega)
  have hne : (setOfList ul).Nonempty := ⟨hdV ul, hhd⟩
  have hE : (setOfList ul : Set V3) = (ul.toFinset : Set V3) := by ext x; simp [setOfList]
  have hfinS : (setOfList ul).Finite := hE ▸ ul.toFinset.finite_toSet
  have hcard_le : Nat.card (setOfList ul) ≤ k + 1 := by
    rw [hE, Nat.card_coe_set_eq, ncard_coe_finset]
    exact (List.toFinset_card_le ul).trans (le_of_eq hbar.1)
  have hdep : ¬affineDependent (setOfList ul) :=
    p6_affdep_of_dim _ hfinS (by rw [MHFTTZN1 V ul k hP hbar]; omega)
  ext w; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw1, hw2⟩
    have h0 : inner ℝ (w - circumcenter (setOfList ul)) (w - circumcenter (setOfList ul)) = 0 :=
      (inner_eq_dot _ _).trans ((MHFTTZN_lemma2 V ul k hP hbar).2 w w hw1 hw2)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  · rintro rfl
    refine ⟨(MHFTTZN2 V ul k hP hbar _).mpr fun u hu => ?_, OAPVION1 _ (Set.ne_empty_iff_nonempty.mpr hne) hdep⟩
    show dist (circumcenter (setOfList ul)) (hdV ul) = dist (circumcenter (setOfList ul)) u
    rw [← OAPVION2 _ hdep u hu, ← OAPVION2 _ hdep (hdV ul) hhd]

/-- Rogers.hl:4985 `MHFTTZN4`. -/
theorem MHFTTZN4 (V : Set V3) (ul : List V3) (k : ℕ) (u v : V3) (hP : Packing V)
    (hbar : barV V k ul)
    (hu : u ∈ (affineSpan ℝ (voronoiList V ul) : Set V3))
    (hv : v ∈ (affineSpan ℝ (setOfList ul) : Set V3)) :
    (u - circumcenter (setOfList ul)) ⬝ᵥ (v - circumcenter (setOfList ul)) = 0 :=
  (MHFTTZN_lemma2 V ul k hP hbar).2 u v hu hv

private theorem p6_pi2_cos (a : ℝ) (h0 : 0 ≤ a) (hp : a ≤ Real.pi) :
    Real.pi / 2 < a ↔ Real.cos a < 0 := by
  constructor
  · intro h
    simpa [Real.cos_pi_div_two] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hp h
  · intro h; by_contra hc
    have h2 := Real.strictAntiOn_cos.antitoneOn ⟨h0, hp⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (le_of_not_gt hc)
    rw [Real.cos_pi_div_two] at h2; linarith

private theorem p6_vec_pi2_dot (x y : V3) :
    Real.pi / 2 < InnerProductGeometry.angle x y ↔ x ⬝ᵥ y < 0 := by
  rw [p6_pi2_cos _ (InnerProductGeometry.angle_nonneg x y) (InnerProductGeometry.angle_le_pi x y),
    InnerProductGeometry.cos_angle, inner_eq_dot]
  by_cases hnorm : ‖x‖ * ‖y‖ = 0
  · rw [hnorm, div_zero]
    have hx0 : x ⬝ᵥ y = 0 := by
      rcases mul_eq_zero.mp hnorm with hx | hy
      · simp [norm_eq_zero.mp hx]
      · simp [norm_eq_zero.mp hy]
    simp [hx0]
  · have hpos : 0 < ‖x‖ * ‖y‖ := lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hnorm)
    exact div_neg_iff.trans
      ⟨fun h => h.elim (fun h1 => absurd h1.2 (not_lt.mpr hpos.le)) (fun h2 => h2.1),
       fun h => Or.inr ⟨h, hpos⟩⟩

/-- Rogers.hl:5003 `ARCV_GT_PI2`. -/
theorem ARCV_GT_PI2 (p u v : V3) :
    Real.pi / 2 < arcV p u v ↔ Real.cos (arcV p u v) < 0 := by
  have hcs : |(u - p) ⬝ᵥ (v - p)| ≤ dist u p * dist v p := by
    simpa [inner_eq_dot, Real.norm_eq_abs, dist_eq_norm] using norm_inner_le_norm (𝕜 := ℝ) (u - p) (v - p)
  set q : ℝ := (u - p) ⬝ᵥ (v - p) / (dist u p * dist v p)
  have hq : -1 ≤ q ∧ q ≤ 1 := by
    by_cases h0 : dist u p * dist v p = 0
    · simp [q, h0]
    · have hpos : 0 < dist u p * dist v p := lt_of_le_of_ne (mul_nonneg dist_nonneg dist_nonneg) (Ne.symm h0)
      rw [le_div_iff₀ hpos, div_le_iff₀ hpos]; constructor <;> linarith [(abs_le.mp hcs).1, (abs_le.mp hcs).2]
  show Real.pi / 2 < Real.arccos q ↔ Real.cos (Real.arccos q) < 0
  rw [Real.cos_arccos hq.1 hq.2]
  have hkey : Real.pi / 2 < Real.arccos q ↔ Real.arccos (-q) < Real.pi / 2 := by
    rw [Real.arccos_neg]; constructor <;> intro h <;> linarith
  exact hkey.trans ((Real.arccos_lt_pi_div_two (x := -q)).trans (by simp))

/-- Rogers.hl:5022 `XYOFCGX_lemma0`. -/
theorem XYOFCGX_lemma0 (V S : Set V3) (p w : V3) (hV : Packing V) (hSV : S ⊆ V)
    (hS : ¬affineDependent S) (hp : p = circumcenter S) (hr : radV S < Real.sqrt 2)
    (hw : w ∈ V \ S) (hdw : dist p w ≤ radV S) (hcard : 1 < Nat.card S) :
    (∀ u ∈ S, Real.pi / 2 < arcV p w u) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Real.pi / 2 < arcV p u v := by
  have key : ∀ a b c : V3, a ≠ b → a ≠ c → dist a b < Real.sqrt 2 →
      dist a c < Real.sqrt 2 → 2 ≤ dist b c → Real.pi / 2 < arcV a b c := by
    intro a b c hab hac hdb hdc hbc
    rw [ARCV_GT_PI2]
    have hid : 2 * ((b - a) ⬝ᵥ (c - a)) = dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2 := by
      have h := norm_sub_sq_real (b - a) (c - a)
      rw [inner_eq_dot, show (b - a) - (c - a) = b - c by abel] at h
      simp only [WithLp.ofLp_sub] at h ⊢
      rw [dist_eq_norm, norm_sub_rev a b, dist_eq_norm, norm_sub_rev a c, dist_eq_norm]; linarith
    have h1 : dist a b ^ 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), dist_nonneg (x := a) (y := b)]
    have h3 : dist a c ^ 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), dist_nonneg (x := a) (y := c)]
    have hdot : (b - a) ⬝ᵥ (c - a) < 0 := by nlinarith [dist_nonneg (x := b) (y := c)]
    have hcs : |(b - a) ⬝ᵥ (c - a)| ≤ dist b a * dist c a := by
      simpa [inner_eq_dot, Real.norm_eq_abs, dist_eq_norm] using norm_inner_le_norm (𝕜 := ℝ) (b - a) (c - a)
    have hden : 0 < dist b a * dist c a := mul_pos (dist_pos.mpr (Ne.symm hab)) (dist_pos.mpr (Ne.symm hac))
    rw [arcV, Real.cos_arccos (by rw [le_div_iff₀ hden]; nlinarith [(abs_le.mp hcs).1])
      (by rw [div_le_iff₀ hden]; nlinarith [(abs_le.mp hcs).2])]
    exact div_neg_of_neg_of_pos hdot hden
  have hSne : S.Nonempty := Set.ne_empty_iff_nonempty.mp fun h => by simp [h] at hcard
  have hp_ne (u : V3) (hu : u ∈ S) : p ≠ u := hp ▸ CIRCUMCENTER_NOT_EQ S hS hcard u hu
  have hp_dist (u : V3) (hu : u ∈ S) : dist p u < Real.sqrt 2 := by rw [hp, ← OAPVION2 S hS u hu]; exact hr
  have hpw : p ≠ w := fun hpeq => by
    obtain ⟨u₀, hu₀⟩ := hSne
    have h1 : dist w u₀ < Real.sqrt 2 := hpeq ▸ hp_dist u₀ hu₀
    have h2 := hV.dist_ge_two hw.1 (hSV hu₀) (by rintro rfl; exact hw.2 hu₀)
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine ⟨fun u hu => ?_, fun u hu v hv huv =>
    key p u v (hp_ne u hu) (hp_ne v hv) (hp_dist u hu) (hp_dist v hv) (hV.dist_ge_two (hSV hu) (hSV hv) huv)⟩
  have hcomm : arcV p w u = arcV p u w := by unfold arcV; simp only [WithLp.ofLp_sub]; rw [dotProduct_comm, mul_comm]
  rw [hcomm]
  exact key p u w (hp_ne u hu) hpw (hp_dist u hu) (lt_of_le_of_lt hdw hr)
    (hV.dist_ge_two (hSV hu) hw.1 (by rintro rfl; exact hw.2 hu))

/-- Rogers.hl:5180 `CARD_1_IMP_SING`. -/
theorem CARD_1_IMP_SING {α : Type*} (s : Set α) (h1 : s.Finite) (h2 : Nat.card s = 1) :
    ∃ x : α, s = {x} := by
  have := h1.fintype
  have hc : h1.toFinset.card = 1 := by rw [h1.card_toFinset, ← Nat.card_eq_fintype_card]; exact h2
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  exact ⟨x, by rw [← h1.coe_toFinset, hx]; simp⟩

/-- Rogers.hl:5195 `XYOFCGX_1`. -/
theorem XYOFCGX_1 (V S : Set V3) (p : V3) (_hV : Packing V) (_hSV : S ⊆ V)
    (hS : ¬affineDependent S) (hp : p = circumcenter S) (_hr : radV S < Real.sqrt 2)
    (hcard : Nat.card S ≤ 1) :
    ∀ u ∈ S, ∀ v ∈ V \ S, dist v p > dist u p := by
  intro u hu v hv
  have hfin : S.Finite := (finite_vectorSpan_iff_setFinite ℝ (not_not.mp hS)).mp inferInstance
  have hpos : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨u, hu⟩, hfin⟩
  obtain ⟨x, rfl⟩ := CARD_1_IMP_SING S hfin (by omega)
  have hux : u = x := Set.mem_singleton_iff.mp hu
  have hvx : v ≠ x := fun h => hv.2 (h ▸ Set.mem_singleton x)
  rw [hp, CIRCUMCENTER_1, hux, dist_self]; exact dist_pos.mpr hvx

/-- Rogers.hl:5222 `CIRCUMCENTER_2`. -/
theorem CIRCUMCENTER_2 (a b : V3) : circumcenter {a, b} = midpoint ℝ a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [CIRCUMCENTER_1]
  · have hsing : ({a, b} : Set V3) \ {a} = {b} := by
      ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
    have key : AffineIndependent ℝ (fun x : ({a, b} : Set V3) => (x : V3)) := by
      rw [affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) (Set.mem_insert a {b}),
        hsing, Set.image_singleton, vsub_eq_sub, linearIndependent_unique_iff]
      exact sub_ne_zero.mpr (Ne.symm hab)
    have hmid : midpoint ℝ a b ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3) :=
      Convex.midpoint_mem (AffineSubspace.convex _)
        (mem_affineSpan ℝ (Set.mem_insert a {b})) (mem_affineSpan ℝ (by simp))
    refine (OAPVION3_concl _ (not_not_intro key) _ hmid ⟨dist a b / 2, fun w hw => ?_⟩).symm
    rcases hw with rfl | rfl
    · rw [dist_midpoint_left]; norm_num; ring
    · rw [dist_midpoint_right]; norm_num; ring

/-- Rogers.hl:5243 `CARD_2_IMP_DOUBLE`. -/
theorem CARD_2_IMP_DOUBLE {α : Type*} (s : Set α) (h1 : s.Finite) (h2 : Nat.card s = 2) :
    ∃ a b : α, s = {a, b} ∧ a ≠ b := by
  have := h1.fintype
  have hc : h1.toFinset.card = 2 := by rw [h1.card_toFinset, ← Nat.card_eq_fintype_card]; exact h2
  obtain ⟨x, y, hxy, hcard⟩ := Finset.card_eq_two.mp hc
  exact ⟨x, y, by rw [← h1.coe_toFinset, hcard]; simp, hxy⟩

/-- Rogers.hl:5252 `XYOFCGX_2`. -/
theorem XYOFCGX_2 (V S : Set V3) (p : V3) (hV : Packing V) (hSV : S ⊆ V)
    (hS : ¬affineDependent S) (hp : p = circumcenter S) (hr : radV S < Real.sqrt 2)
    (hcard : Nat.card S = 2) :
    ∀ u ∈ S, ∀ v ∈ V \ S, dist v p > dist u p := by
  intro u hu v hv; by_contra hcon
  have hdv : dist p v ≤ radV S := by
    rw [dist_comm p v, hp, OAPVION2 S hS u hu, dist_comm (circumcenter S) u, ← hp]
    exact le_of_not_gt hcon
  have h0 := (XYOFCGX_lemma0 V S p v hV hSV hS hp hr hv hdv (by omega)).1
  have hfin : S.Finite := (finite_vectorSpan_iff_setFinite ℝ (not_not.mp hS)).mp inferInstance
  obtain ⟨a, b, rfl, -⟩ := CARD_2_IMP_DOUBLE S hfin hcard
  have hpa : p = midpoint ℝ a b := hp.trans (CIRCUMCENTER_2 a b)
  have hA := h0 a (by simp); have hB := h0 b (by simp)
  have hrel : arcV p v b = Real.pi - arcV p v a := by
    rw [hpa]; set m := midpoint ℝ a b
    have hsub : b - m = -(a - m) := by rw [left_sub_midpoint, right_sub_midpoint, ← smul_neg, neg_sub]
    have hdist : dist b m = dist a m := by rw [dist_comm b, dist_comm a, dist_midpoint_left, dist_midpoint_right]
    have hdot : ∀ x : V3, (v - m) ⬝ᵥ (x - m) = inner ℝ (v - m) (x - m) := fun x => (inner_eq_dot _ _).symm
    unfold arcV; rw [hdot b, hdot a, hsub, hdist, inner_neg_right, neg_div, Real.arccos_neg]
  linarith

/-- Rogers.hl:5292 `ANGLE_GT_PI2`. -/
theorem ANGLE_GT_PI2 (a b c : V3) :
    Real.pi / 2 < EuclideanGeometry.angle a b c ↔ (a - b) ⬝ᵥ (c - b) < 0 :=
  p6_vec_pi2_dot (a - b) (c - b)

/-- Rogers.hl:5348 `AZIM_COMPL_EXT`. -/
theorem AZIM_COMPL_EXT (v w a b : V3) :
    azim v w b a =
      if azim v w a b = 0 then 0 else 2 * Real.pi - azim v w a b := by
  by_cases ha : Collinear3 v w a
  · simp [azim, ha]
  · by_cases hb : Collinear3 v w b
    · simp [azim, hb]
    · exact azim_compl ha hb

/-- Rogers.hl:5365 `AZIM_EQ_SYM`. -/
theorem AZIM_EQ_SYM (v w a b c : V3) :
    azim v w b a = azim v w c a ↔ azim v w a b = azim v w a c := by
  by_cases ha : Collinear3 v w a
  · simp [azim, ha]
  · by_cases hb : Collinear3 v w b <;> by_cases hc : Collinear3 v w c
    · simp [azim, hb, hc]
    · simp only [show azim v w b a = 0 by simp [azim, hb], show azim v w a b = 0 by simp [azim, hb],
        eq_comm (a := (0 : ℝ))]
      exact azim_eq_zero_symm hc ha
    · simp only [show azim v w c a = 0 by simp [azim, hc], show azim v w a c = 0 by simp [azim, hc]]
      exact azim_eq_zero_symm hb ha
    · exact ⟨fun h => by rw [azim_compl hb ha, azim_compl hc ha, h],
        fun h => by rw [azim_compl ha hb, azim_compl ha hc, h]⟩

end Kepler.Text
