module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Packing.Rogers.CircumcenterProjection
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rogers Simplices: Bisector Affine Dimension and Permutation Invariance (`Rogers.hl`, Part 3)

Port of Flyspeck `packing/Rogers.hl` (`YIFVQDV_lemma_aff_dim` and `YIFVQDV_1`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

private theorem p7_affDim_affineSpan (s : Set V3) :
    affDim ((affineSpan ℝ s : Set V3)) = affDim s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [affDim_empty]
  · have hne : s ≠ ∅ := hs.ne_empty
    have hne2 : (affineSpan ℝ s : Set V3) ≠ ∅ :=
      fun h0 => hne (Set.subset_empty_iff.1 (h0 ▸ subset_affineSpan ℝ s))
    simp only [affDim, hne, hne2, ↓reduceIte]
    rw [← AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s), direction_affineSpan]

/-- HL `YIFVQDV_lemma_aff_dim` (Rogers.hl:8656). -/
theorem YIFVQDV_lemma_aff_dim (V : Set V3) (vl : List V3) (hV : Packing V)
    (hsub : setOfList vl ⊆ V) (hind : ¬ affineDependent (setOfList vl))
    (hl2 : hl vl < Real.sqrt 2) :
    affDim (voronoiList V vl) =
      affDim (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}) := by
  classical
  cases vl with
  | nil =>
    have h1 : voronoiList V ([] : List V3) = univ := by ext; simp [voronoiList, voronoiSet, setOfList]
    have h2 : (⋂₀ {bis (hdV ([] : List V3)) v | v ∈ setOfList ([] : List V3)}) = univ := by
      ext; simp [setOfList]
    rw [h1, h2]
  | cons a t =>
    set vl := a :: t
    have hgap : ∀ u ∈ setOfList vl, ∀ v ∈ V \ setOfList vl,
        dist v (circumcenter (setOfList vl)) > dist u (circumcenter (setOfList vl)) :=
      fun u hu v hv => XYOFCGX V (setOfList vl) (circumcenter (setOfList vl)) hV hsub hind rfl hl2 u v hu hv
    obtain ⟨r, hrpos, hrgap⟩ := NEIGHBORHOOD_lemma V (setOfList vl) (circumcenter (setOfList vl)) hV hsub hgap
    have hdm : hdV vl ∈ setOfList vl := by simp [vl, setOfList, hdV]
    have hpH : circumcenter (setOfList vl) ∈ (affineSpan ℝ (voronoiList V vl) : Set V3) :=
      subset_affineSpan ℝ _ (CIRCUMCENTER_IN_VORONOI_SET V (setOfList vl) hV hsub hind hl2)
    have heq : (affineSpan ℝ (voronoiList V vl) : Set V3) ∩ Metric.ball (circumcenter (setOfList vl)) r =
        (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}) ∩ Metric.ball (circumcenter (setOfList vl)) r := by
      ext q
      refine ⟨fun ⟨hqa, hqb⟩ => ⟨AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS V vl hsub hqa, hqb⟩,
        fun ⟨hqt, hqb⟩ => ⟨subset_affineSpan ℝ _ ?_, hqb⟩⟩
      rw [VORONOI_LIST_EQ_INTERS_BIS V vl hsub (by simp [vl])]
      refine ⟨fun w hw => ?_, hqt⟩
      by_cases hwS : w ∈ setOfList vl
      · exact (Set.mem_sInter.mp hqt _ ⟨w, hwS, rfl⟩).le
      · have hg := hrgap q hqb (hdV vl) hdm w ⟨hw, hwS⟩
        rw [dist_comm w q, dist_comm (hdV vl) q] at hg; exact hg.le
    have hspaneq := AFFINES_INTER_BALL_EQ_IMP_EQ _ _ _ r
      ⟨affineSpan ℝ (voronoiList V vl), rfl⟩
      ⟨affineSpan ℝ (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}), AFFINE_HULL_INTERS_BIS (hdV vl) (setOfList vl)⟩
      hrpos heq hpH
    rw [← p7_affDim_affineSpan (voronoiList V vl), hspaneq]

private theorem p7_voronoiNondg_congr {V : Set V3} {a b : List V3}
    (hset : setOfList a = setOfList b) (hlen : a.length = b.length) :
    voronoiNondg V a ↔ voronoiNondg V b := by
  simp only [voronoiNondg, voronoiList, hset, hlen]

private noncomputable def p7_dotR (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := inner ℝ a x
  map_add' := inner_add_right a
  map_smul' r x := real_inner_smul_right a x r

private theorem p7_range_coe {S : Set V3} : Set.range (fun x : ↥S => (x : V3)) = S :=
  Subtype.range_coe

private theorem p7_finrank_ker_dot {a : V3} (ha : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (p7_dotR a)) = 2 := by
  have hrange_ne : LinearMap.range (p7_dotR a) ≠ ⊥ := fun hbot => by
    have hx : p7_dotR a a ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ ⟨a, rfl⟩
    have hpos : (0 : ℝ) < inner ℝ a a := by rw [real_inner_self_eq_norm_sq]; positivity
    have h0 : p7_dotR a a = 0 := (Submodule.mem_bot (R := ℝ)).mp hx
    exact hpos.ne' h0
  have hnk := LinearMap.finrank_range_add_finrank_ker (p7_dotR a)
  rw [finrank_euclideanSpace_fin] at hnk
  have hle : Module.finrank ℝ (LinearMap.range (p7_dotR a)) ≤ 1 :=
    (Submodule.finrank_mono le_top).trans (by simp)
  have hne : Module.finrank ℝ (LinearMap.range (p7_dotR a)) ≠ 0 :=
    fun h => hrange_ne (Submodule.finrank_eq_zero.mp h)
  omega

private theorem p7_bis_mk' (a b : V3) :
    (AffineSubspace.mk' ((2⁻¹ : ℝ) • (a + b)) (LinearMap.ker (p7_dotR (b - a))) : Set V3) = bis a b := by
  ext x
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
  show inner ℝ (b - a) (x - (2⁻¹ : ℝ) • (a + b)) = 0 ↔ dist x a = dist x b
  have hsq : ‖x - a‖ = ‖x - b‖ ↔ ‖x - a‖ ^ 2 = ‖x - b‖ ^ 2 :=
    ⟨fun h => by rw [h], fun h => by nlinarith [norm_nonneg (x - a), norm_nonneg (x - b)]⟩
  rw [inner_sub_right, real_inner_smul_right, dist_eq_norm, dist_eq_norm, hsq,
    norm_sub_sq_real x a, norm_sub_sq_real x b, inner_sub_left b a x, inner_add_right,
    inner_sub_left, inner_sub_left, real_inner_comm b a,
    real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq b]
  have ha := real_inner_comm x a
  have hb := real_inner_comm x b
  constructor <;> intro h <;> linarith

private theorem p7_vectorSpan_triple (x y z : V3) :
    vectorSpan ℝ ({x, y, z} : Set V3) = Submodule.span ℝ ({y - x, z - x} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x, y, z} : Set V3) by simp)]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro q ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · rintro q (rfl | rfl)
    · exact Submodule.subset_span ⟨y, by simp, rfl⟩
    · exact Submodule.subset_span ⟨z, by simp, rfl⟩

private theorem p7_affDim_bis_pair {u0 u1 : V3} (hne : u0 ≠ u1) :
    affDim (bis u0 u1) = 2 := by
  rw [BIS_EQ_HYPERPLANE, show {x : V3 | 2 * ((u1 - u0) ⬝ᵥ x) = u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0} =
    {x : V3 | (u1 - u0) ⬝ᵥ x = (u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0) / 2} by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  exact affDim_hyperplane (sub_ne_zero.mpr hne.symm) _

private theorem p7_affDim_bis2 {u v w : V3} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hind3 : ¬ affineDependent ({u, v, w} : Set V3)) :
    affDim (bis u v ∩ bis u w) = 1 := by
  classical
  have hfin : ({u, v, w} : Set V3).Finite := by simp
  let : Fintype ↥({u, v, w} : Set V3) := hfin.fintype
  have hcf : Fintype.card ↥({u, v, w} : Set V3) = 1 + 2 := by
    rw [← Nat.card_eq_fintype_card]; change ({u, v, w} : Set V3).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [huv, huw]), Set.ncard_pair hvw]
  have hnc : Module.finrank ℝ (vectorSpan ℝ ({u, v, w} : Set V3)) = 2 := by
    have hfr := (affineIndependent_iff_finrank_vectorSpan_eq ℝ
      (fun x : ↥({u, v, w} : Set V3) => (x : V3)) hcf).mp (not_not.mp hind3)
    rwa [p7_range_coe] at hfr
  have d0 := OAPVION2_concl ({u, v, w} : Set V3) hind3 u (by simp)
  have d1 := OAPVION2_concl ({u, v, w} : Set V3) hind3 v (by simp)
  have d2 := OAPVION2_concl ({u, v, w} : Set V3) hind3 w (by simp)
  have hc0 : circumcenter ({u, v, w} : Set V3) ∈ bis u v ∩ bis u w :=
    ⟨by show dist _ u = dist _ v; linarith, by show dist _ u = dist _ w; linarith⟩
  set K1 := AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + v)) (LinearMap.ker (p7_dotR (v - u)))
  set K2 := AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + w)) (LinearMap.ker (p7_dotR (w - u)))
  have hK1 : (K1 : Set V3) = bis u v := p7_bis_mk' u v
  have hK2 : (K2 : Set V3) = bis u w := p7_bis_mk' u w
  have hc0mem : circumcenter ({u, v, w} : Set V3) ∈ ↑(K1 ⊓ K2) :=
    ⟨hK1.symm ▸ hc0.1, hK2.symm ▸ hc0.2⟩
  have hcarrier : (bis u v ∩ bis u w : Set V3) = ↑(K1 ⊓ K2) := by
    rw [← hK1, ← hK2, ← AffineSubspace.coe_inf]
  have hne2 : (bis u v ∩ bis u w : Set V3) ≠ ∅ := Set.Nonempty.ne_empty ⟨_, hc0⟩
  simp only [affDim, hne2, ↓reduceIte]
  rw [hcarrier, ← AffineSubspace.direction_eq_vectorSpan,
    AffineSubspace.direction_inf_of_mem_inf hc0mem,
    AffineSubspace.direction_mk', AffineSubspace.direction_mk']
  have hle : LinearMap.ker (p7_dotR (v - u)) ⊓ LinearMap.ker (p7_dotR (w - u)) ≤
      (Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ := fun q hq =>
    (Submodule.mem_orthogonal _ _).mpr fun y hy => by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
      have hq1 : inner ℝ (v - u) q = 0 := LinearMap.mem_ker.mp hq.1
      have hq2 : inner ℝ (w - u) q = 0 := LinearMap.mem_ker.mp hq.2
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hq1, hq2]; ring
  have horth : Module.finrank ℝ ((Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ) = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v - u, w - u} : Set V3))
    have h3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    rw [← p7_vectorSpan_triple] at h ⊢
    rw [hnc, h3] at h; omega
  have hleFr := (Submodule.finrank_mono hle).trans_eq horth
  have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (p7_dotR (v - u))) (LinearMap.ker (p7_dotR (w - u)))
  have htop : Module.finrank ℝ ↥(LinearMap.ker (p7_dotR (v - u)) ⊔ LinearMap.ker (p7_dotR (w - u))) ≤ 3 :=
    (Submodule.finrank_mono le_top).trans (by rw [finrank_top, finrank_euclideanSpace_fin])
  rw [p7_finrank_ker_dot (sub_ne_zero.mpr huv.symm),
    p7_finrank_ker_dot (sub_ne_zero.mpr huw.symm)] at hsubmod
  omega

/-- HL `YIFVQDV_1` (Rogers.hl:8777). -/
theorem YIFVQDV_1 (V : Set V3) (ul : List V3) (k : ℕ) (p : Equiv.Perm ℕ)
    (hV : Packing V) (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2)
    (hperm : permutes p (Set.Icc 0 k)) :
    barV V k (leftActionList p ul) := by
  classical
  have hlenu : ul.length = k + 1 := hb.1
  have hk3 : k ≤ 3 := BARV_IMP_K_LE_3 V ul k hb
  have hcardu : Nat.card (setOfList ul) = k + 1 := (BARV_IMP_LENGTH_EQ_CARD V ul k hV hb).2
  set wl := leftActionList p ul
  have hlenw : wl.length = k + 1 := by rw [LENGTH_LEFT_ACTION_LIST, hlenu]
  have hpermL : permutes p {i : ℕ | i < ul.length} := fun x => by
    have hx := hperm x; simp only [Set.mem_Icc, Set.mem_ofPred_eq] at hx ⊢; omega
  have hset : setOfList wl = setOfList ul := SET_OF_LIST_LEFT_ACTION_LIST ul p hpermL
  have hsubu : setOfList ul ⊆ V := BARV_SUBSET V k ul hb
  have hindu : ¬ affineDependent (setOfList ul) := BARV_AFFINE_INDEPENDENT V ul k hV hb
  have hfullu : voronoiNondg V ul := hb.2 ul ⟨INITIAL_SUBLIST_REFL ul, by omega⟩
  have hdistw := CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT wl (by rw [hset, hcardu, hlenw])
  refine ⟨hlenw, fun vl' ⟨hinit, hpos⟩ => ?_⟩
  have hle : vl'.length ≤ wl.length := INITIAL_SUBLIST_LENGTH_LE hinit
  by_cases heqlen : vl'.length = wl.length
  · have hvl' : vl' = wl := INITIAL_SUBLIST_UNIQUE hinit (INITIAL_SUBLIST_REFL wl) heqlen rfl
    exact hvl' ▸ (p7_voronoiNondg_congr hset (hlenw.trans hlenu.symm)).2 hfullu
  · have hsub_ul : setOfList vl' ⊆ setOfList ul :=
      (SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit).trans hset.subset
    have hsubV : setOfList vl' ⊆ V := hsub_ul.trans hsubu
    have hind' : ¬ affineDependent (setOfList vl') :=
      fun h => hindu fun hti => h (AffineIndependent.mono hti hsub_ul)
    have hhl' : ∀ x ∈ setOfList vl', hl vl' < Real.sqrt 2 := fun x hx => by
      have hleR := RADV_MONO (setOfList ul) (setOfList vl') hindu hsub_ul
        (Set.Nonempty.ne_empty ⟨x, hx⟩)
      rw [hl] at hl2 ⊢; linarith
    obtain ⟨tail, htail⟩ := hinit
    have hel : ∀ i < vl'.length, elV vl' i = elV wl i := fun i hi => by
      simp only [elV, htail, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    rcases vl' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp at hpos
    · refine ⟨by norm_num, hsubV, ?_⟩
      show affDim (voronoiList V [a]) + ((1 : ℕ) : ℤ) = 4
      rw [VORONOI_LIST_SING V a, AFF_DIM_VORONOI_CLOSED V a hV]; norm_num
    · have hab : a ≠ b := by
        have h0 := hel 0 (by simp); have h1 := hel 1 (by simp)
        simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
        rw [h0, h1]; exact hdistw 0 1 (by simp at hle; omega) (by simp at hle; omega) (by omega)
      refine ⟨by norm_num, hsubV, ?_⟩
      have hpair : setOfList [a, b] = ({a, b} : Set V3) := by ext; simp [setOfList]
      have hdim := YIFVQDV_lemma_aff_dim V [a, b] hV hsubV hind' (hhl' a (by simp [setOfList]))
      have hinter : (⋂₀ {bis a v | v ∈ ({a, b} : Set V3)}) = bis a b := by
        ext q; simp only [Set.mem_sInter, Set.mem_ofPred_eq, forall_exists_index, and_imp]
        refine ⟨fun h => h _ b (by simp) rfl, fun h _ w hw hEq => ?_⟩
        subst hEq; rcases hw with rfl | rfl; exact rfl; exact h
      show affDim (voronoiList V [a, b]) + ((2 : ℕ) : ℤ) = 4
      rw [hdim, show hdV [a, b] = a from rfl, hpair, hinter, p7_affDim_bis_pair hab]; norm_num
    · have hlt3 : 3 ≤ wl.length := by simp at hle; exact hle
      have h0 := hel 0 (by simp); have h1 := hel 1 (by simp); have h2 := hel 2 (by simp)
      simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
      have hab : a ≠ b := by rw [h0, h1]; exact hdistw 0 1 (by omega) (by omega) (by omega)
      have hac : a ≠ c := by rw [h0, h2]; exact hdistw 0 2 (by omega) (by omega) (by omega)
      have hbc : b ≠ c := by rw [h1, h2]; exact hdistw 1 2 (by omega) (by omega) (by omega)
      refine ⟨by norm_num, hsubV, ?_⟩
      have htri : setOfList [a, b, c] = ({a, b, c} : Set V3) := by ext; simp [setOfList]
      have hdim := YIFVQDV_lemma_aff_dim V [a, b, c] hV hsubV hind' (hhl' a (by simp [setOfList]))
      have hinter : (⋂₀ {bis a v | v ∈ ({a, b, c} : Set V3)}) = bis a b ∩ bis a c := by
        ext q; simp only [Set.mem_sInter, Set.mem_inter_iff, Set.mem_ofPred_eq, forall_exists_index, and_imp]
        refine ⟨fun h => ⟨h _ b (by simp) rfl, h _ c (by simp) rfl⟩, fun ⟨h1, h2⟩ _ w hw hEq => ?_⟩
        subst hEq; rcases hw with rfl | rfl | rfl; exact rfl; exact h1; exact h2
      show affDim (voronoiList V [a, b, c]) + ((3 : ℕ) : ℤ) = 4
      rw [hdim, show hdV [a, b, c] = a from rfl, htri, hinter,
        p7_affDim_bis2 hab hac hbc (htri ▸ hind')]; norm_num
    · simp at hle heqlen; omega

end Kepler.Text
