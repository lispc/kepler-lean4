module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.QzksykgCover
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Fan.Polytope
public import Kepler.Geom.LuneVolume
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary

@[expose] public section

/-!
# Marchal Cells: Permutation Rigidity of `omegaListN` and `mxi`

Flyspeck source: `packing/marchal3.hl` (lines 1264–2170 and 4172).

Proves that two non-null Marchal cells sharing the same set must agree on their
prefix circumcenters (`MCELL_ID_OMEGA_LIST_N`) and on their truncation apexes
`mxi` (`MCELL_ID_MXI` and `MCELL_ID_MXI_2`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Finite index permutations -/

noncomputable def p15_natEquiv (n : ℕ) : Fin n ⊕ ℕ ≃ ℕ :=
  Equiv.ofBijective (Sum.elim (fun i : Fin n => (i : ℕ)) (fun k : ℕ => n + k)) <| by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (Fin.ext h)
      · have := i.isLt; simp only [Sum.elim_inl, Sum.elim_inr] at h; omega
      · have := j.isLt; simp only [Sum.elim_inl, Sum.elim_inr] at h; omega
      · exact congrArg Sum.inr (Nat.add_left_cancel h)
    · intro m
      by_cases hm : m < n
      · exact ⟨Sum.inl ⟨m, hm⟩, rfl⟩
      · exact ⟨Sum.inr (m - n), by simp [Sum.elim]; omega⟩

private theorem p15_natEquiv_symm_apply_lt (n : ℕ) (i : Fin n) :
    (p15_natEquiv n).symm (i : ℕ) = Sum.inl i :=
  (p15_natEquiv n).symm_apply_apply (Sum.inl i)

private theorem p15_natEquiv_symm_apply_ge (n : ℕ) {j : ℕ} (hj : n ≤ j) :
    (p15_natEquiv n).symm j = Sum.inr (j - n) := by
  have h : p15_natEquiv n (Sum.inr (j - n)) = j := by
    simp [p15_natEquiv]; omega
  exact (congrArg (p15_natEquiv n).symm h.symm).trans ((p15_natEquiv n).symm_apply_apply _)

noncomputable def p15_natPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ :=
  ((p15_natEquiv n).symm.trans (σ.sumCongr (Equiv.refl ℕ))).trans (p15_natEquiv n)

theorem p15_natPerm_apply_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    p15_natPerm σ (i : ℕ) = (σ i : ℕ) := by
  simp only [p15_natPerm, Equiv.trans_apply, p15_natEquiv_symm_apply_lt,
    Equiv.sumCongr_apply, Sum.map_inl]; rfl

theorem p15_natPerm_apply_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) {j : ℕ}
    (hj : n ≤ j) : p15_natPerm σ j = j := by
  simp only [p15_natPerm, Equiv.trans_apply, p15_natEquiv_symm_apply_ge n hj,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
  change n + (j - n) = j; omega

theorem p15_natPerm_permutes {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permutes (p15_natPerm σ) {j : ℕ | j < n} := fun j => by
  constructor
  · intro hj; rw [p15_natPerm_apply_lt σ ⟨j, hj⟩]; exact (σ ⟨j, hj⟩).isLt
  · intro hj; by_contra hcon
    rw [p15_natPerm_apply_ge σ (Nat.le_of_not_lt hcon)] at hj
    exact hcon hj

theorem p15_Icc_eq_Iio (n : ℕ) (hn : 1 ≤ n) :
    Set.Icc 0 (n - 1) = {j : ℕ | j < n} := by
  ext j; simp only [Set.mem_Icc, Set.mem_ofPred_eq]; omega

private theorem p15_finite_tailfix_perms (n : ℕ) (hn : 1 ≤ n) :
    {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (n - 1)) ∧ ∀ j : ℕ, n ≤ j → p j = j}.Finite := by
  refine (Set.finite_range (fun σ : Equiv.Perm (Fin n) => p15_natPerm σ)).subset ?_
  rintro p ⟨hp, hfix⟩
  have hp' : permutes p {j : ℕ | j < n} := p15_Icc_eq_Iio n hn ▸ hp
  let f : Fin n → Fin n := fun i => ⟨p i, (hp' i).1 i.isLt⟩
  have hinj : Function.Injective f := fun a b h => Fin.ext (p.injective (congrArg Fin.val h))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, Equiv.ext fun j => ?_⟩
  by_cases hj : j < n
  · exact p15_natPerm_apply_lt σ ⟨j, hj⟩
  · rw [p15_natPerm_apply_ge σ (Nat.le_of_not_lt hj), hfix j (Nat.le_of_not_lt hj)]

/-! ## Measure / dimension helpers and common Rogers simplex -/

private theorem p15_coplanar_null {s t : Set V3} (hcop : Coplanar s) (hsub : t ⊆ s) :
    volume t = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hvs : vectorSpan ℝ ({u, v, w} : Set V3) = Submodule.span ℝ ({v - u, w - u} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show u ∈ ({u, v, w} : Set V3) from by simp)]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
      · simp
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.subset_span (Or.inr rfl)
    · rintro _ (rfl | rfl)
      · exact Submodule.subset_span ⟨v, by simp, rfl⟩
      · exact Submodule.subset_span ⟨w, by simp, rfl⟩
  have hne : (affineSpan ℝ ({u, v, w} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := fun htop => by
    have hle : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
      rw [direction_affineSpan, hvs]
      have h2 := finrank_span_finset_le_card (R := ℝ) ({v - u, w - u} : Finset V3)
      unfold Set.finrank at h2
      rw [Finset.coe_insert, Finset.coe_singleton] at h2
      exact h2.trans ((Finset.card_insert_le _ _).trans (by simp))
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hle
    omega
  exact measure_mono_null (hsub.trans hsp) (Measure.addHaar_affineSubspace volume _ hne)

private theorem p15_pick_pos {X : Set V3} {fam : Set (Set V3)}
    (hcover : X ⊆ ⋃₀ fam) (hfin : fam.Finite) (hpos : 0 < volume X) :
    ∃ T ∈ fam, 0 < volume T := by
  by_contra hcon
  push Not at hcon
  have hzero : volume (⋃₀ fam) = 0 := by
    refine le_antisymm ((measure_mono fun x hx => ?_).trans ((measure_biUnion_finset_le hfin.toFinset id).trans ?_)) zero_le
    · obtain ⟨T, hT, hxT⟩ := Set.mem_sUnion.1 hx
      exact Set.mem_biUnion (hfin.mem_toFinset.mpr hT) hxT
    · exact le_of_eq (Finset.sum_eq_zero fun T hT => le_antisymm (hcon T (hfin.mem_toFinset.mp hT)) zero_le)
  exact hpos.ne' (le_antisymm ((measure_mono hcover).trans_eq hzero) zero_le)

private theorem p15_volPosLtAffDim3 (S : Set V3) (hv : 0 < volume S) : affDim S = 3 := by
  have hne : S ≠ ∅ := fun h => hv.ne' (by rw [h, measure_empty])
  have hV3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
  have hle : Module.finrank ℝ (vectorSpan ℝ S) ≤ 3 := by
    simpa [hV3] using Submodule.finrank_le (vectorSpan ℝ S)
  have hge : 3 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
    by_contra hlt
    have htop : (affineSpan ℝ S : AffineSubspace ℝ V3) ≠ ⊤ := fun hE => by
      have hvtop := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 hE
      rw [hvtop, finrank_top, hV3] at hlt
      omega
    have h0 := measure_mono_null (subset_affineSpan ℝ S)
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ S) htop)
    exact hv.ne' h0
  rw [affDim_ne_empty hne]
  exact_mod_cast le_antisymm hle hge

/-- Common-permutation Rogers simplex extracted from a non-null cell. -/
theorem p15_rogers_common (V : Set V3) (i : ℕ) (ul vl : List V3)
    (hp : Packing V) (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hcell : mcell i V ul = mcell i V vl) (hnull : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3, 4} : Set ℕ)) :
    ∃ p q : Equiv.Perm ℕ,
      permutes p (Set.Icc 0 (i - 1)) ∧ (∀ n : ℕ, i ≤ n → p n = n) ∧
      permutes q (Set.Icc 0 (i - 1)) ∧ (∀ n : ℕ, i ≤ n → q n = n) ∧
      barV V 3 (leftActionList p ul) ∧ barV V 3 (leftActionList q vl) ∧
      rogers V (leftActionList p ul) = rogers V (leftActionList q vl) ∧
      affDim (rogers V (leftActionList p ul)) = 3 := by
  have hi4 : i ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢; omega
  have hpos : 0 < volume (mcell i V ul) := lt_of_le_of_ne zero_le (Ne.symm hnull)
  have hne : mcell i V ul ≠ ∅ := fun hc => hnull (by rw [hc]; exact measure_empty)
  have hne' : mcell i V vl ≠ ∅ := fun hc => hne (hcell.trans hc)
  have hPfin : {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (i - 1)) ∧ ∀ j : ℕ, i ≤ j → p j = j}.Finite :=
    p15_finite_tailfix_perms i (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega)
  have hcovu := QZKSYKG2 (V := V) (ul := ul) (k := i) hs hp hul hi4
  have hcovu' : mcell i V ul ⊆ ⋃₀ ((fun R => mcell i V ul ∩ R) ''
      ((fun p => rogers V (leftActionList p ul)) '' _)) := fun x hx => by
    obtain ⟨R, hR, hxR⟩ := Set.mem_sUnion.1 (hcovu hx)
    exact Set.mem_sUnion.2 ⟨mcell i V ul ∩ R, Set.mem_image_of_mem _ hR, hx, hxR⟩
  obtain ⟨S1, ⟨_, ⟨p, hpu, rfl⟩, rfl⟩, hS1pos⟩ := p15_pick_pos hcovu' ((hPfin.image _).image _) hpos
  have hcovv := QZKSYKG2 (V := V) (ul := vl) (k := i) hs hp hvl hi4
  have hcovv' : mcell i V ul ∩ rogers V (leftActionList p ul) ⊆
      ⋃₀ ((fun R => (mcell i V ul ∩ rogers V (leftActionList p ul)) ∩ R) ''
        ((fun q => rogers V (leftActionList q vl)) '' _)) := fun x hx => by
    obtain ⟨R, hR, hxR⟩ := Set.mem_sUnion.1 (hcovv (hcell ▸ hx.1))
    exact Set.mem_sUnion.2 ⟨_, Set.mem_image_of_mem _ hR, hx, hxR⟩
  obtain ⟨S2, ⟨_, ⟨q, hqv, rfl⟩, rfl⟩, hS2pos⟩ := p15_pick_pos hcovv' ((hPfin.image _).image _) hS1pos
  have hbaru : barV V 3 (leftActionList p ul) := QZKSYKG1 hs hp hul hi4 hne hpu.1 hpu.2 rfl
  have hbarv : barV V 3 (leftActionList q vl) := QZKSYKG1 hs hp hvl hi4 hne' hqv.1 hqv.2 rfl
  have hReq : rogers V (leftActionList p ul) = rogers V (leftActionList q vl) := by
    by_contra hneR
    have hzero : volume ((mcell i V ul ∩ rogers V (leftActionList p ul)) ∩ rogers V (leftActionList q vl)) = 0 :=
      p15_coplanar_null (DUUNHOR V _ _ hp hs hbaru hbarv hneR)
        (Set.subset_inter (Set.inter_subset_left.trans Set.inter_subset_right) Set.inter_subset_right)
    exact hS2pos.ne' hzero
  have hdim := p15_volPosLtAffDim3 _ (lt_of_lt_of_le hS1pos (measure_mono Set.inter_subset_right))
  exact ⟨p, q, hpu.1, hpu.2, hqv.1, hqv.2, hbaru, hbarv, hReq, hdim⟩

/-! ## `MCELL_ID_OMEGA_LIST_N` -/

private theorem p15_mcell2_cond {V : Set V3} {ul : List V3} (hne : mcell 2 V ul ≠ ∅) :
    hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
  by_contra hc
  exact hne (by rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2, ite_eq_right hc])

private theorem p15_mcell3_cond {V : Set V3} {ul : List V3} (hne : mcell 3 V ul ≠ ∅) :
    hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
  by_contra hc
  exact hne (by rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3, ite_eq_right hc])

private theorem p15_mcell4_cond {V : Set V3} {ul : List V3} (hne : mcell 4 V ul ≠ ∅) :
    hl ul < Real.sqrt 2 := by
  by_contra hc
  exact hne (by rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl, mcell4, ite_eq_right hc])

/-- marchal3.hl:1264 `MCELL_ID_OMEGA_LIST_N`. -/
theorem MCELL_ID_OMEGA_LIST_N (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3, 4} : Set ℕ)) (hj : j ∈ ({2, 3, 4} : Set ℕ)) :
    i = j ∧ ∀ k : ℕ, i - 1 ≤ k ∧ k ≤ 3 → omegaListN V ul k = omegaListN V vl k := by
  have hi4 : i ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢; omega
  have hj4 : j ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj ⊢; omega
  obtain ⟨rfl, hcell⟩ := AJRIPQN V ul vl i j hs hp hul hvl hi4 hj4 (by simpa [heq] using hnel)
  refine ⟨rfl, ?_⟩
  have hne : mcell i V ul ≠ ∅ := fun hc => hnel (by rw [hc]; exact measure_empty)
  have hne' : mcell i V vl ≠ ∅ := fun hc => hne (hcell.trans hc)
  obtain ⟨p, q, hperm_p, hfix_p, hperm_q, hfix_q, hbar_p, hbar_q, hrog, hdim⟩ :=
    p15_rogers_common V i ul vl hp hs hul hvl hcell hnel hi
  have homegpq := NJIUTIU V (leftActionList p ul) (leftActionList q vl) hs hp hbar_p hbar_q hrog hdim
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl
  · have hbru := p15_mcell2_cond hne; have hbrv := p15_mcell2_cond hne'
    have hI : Set.Icc 0 (2 - 1) = ({0, 1} : Set ℕ) := by ext x; simp; omega
    have hPu := LEFT_ACTION_LIST_1_PROPERTIES_ALT V ul _ p hp hs hul (hI ▸ hperm_p) hfix_p hbru.1 hbru.2 rfl
    have hQv := LEFT_ACTION_LIST_1_PROPERTIES_ALT V vl _ q hp hs hvl (hI ▸ hperm_q) hfix_q hbrv.1 hbrv.2 rfl
    intro k hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · exact hPu.2.1.symm.trans ((homegpq 1 (by omega)).trans hQv.2.1)
    · exact hPu.2.2.1.symm.trans ((homegpq 2 (by omega)).trans hQv.2.2.1)
    · exact hPu.2.2.2.1.symm.trans ((homegpq 3 (by omega)).trans hQv.2.2.2.1)
  · have hbru := p15_mcell3_cond hne; have hbrv := p15_mcell3_cond hne'
    have hPu := ynhyjit_i3_p14 (V := V) (ul := ul) (vl := leftActionList p ul) (p := p)
      hs hp hul hbru.1 hbru.2 hperm_p hfix_p rfl
    have hQv := ynhyjit_i3_p14 (V := V) (ul := vl) (vl := leftActionList q vl) (p := q)
      hs hp hvl hbrv.1 hbrv.2 hperm_q hfix_q rfl
    intro k hk
    exact (hPu.2 k (by omega) hk.2).symm.trans ((homegpq k hk.2).trans (hQv.2 k (by omega) hk.2))
  · have hbru := p15_mcell4_cond hne; have hbrv := p15_mcell4_cond hne'
    have hI4 : Set.Icc 0 (4 - 1) = {n : ℕ | n < 4} := p15_Icc_eq_Iio 4 (by omega)
    have hset_p : ((leftActionList p ul).toFinset : Set V3) = (ul.toFinset : Set V3) :=
      SET_OF_LIST_LEFT_ACTION_LIST ul p (by rwa [hul.1, ← hI4])
    have hset_q : ((leftActionList q vl).toFinset : Set V3) = (vl.toFinset : Set V3) :=
      SET_OF_LIST_LEFT_ACTION_LIST vl q (by rwa [hvl.1, ← hI4])
    have htr_p := TRUNCATE_SIMPLEX_REFL 3 (leftActionList p ul) (by simp [leftActionList, hul.1])
    have htr_q := TRUNCATE_SIMPLEX_REFL 3 (leftActionList q vl) (by simp [leftActionList, hvl.1])
    have hltp : hl (truncateSimplex 3 (leftActionList p ul)) < Real.sqrt 2 := by
      rw [htr_p]; show radV ((leftActionList p ul).toFinset : Set V3) < _; rwa [hset_p]
    have hlist : leftActionList p ul = leftActionList q vl := by
      rw [← htr_p, ← htr_q]
      exact TEZFFSK V _ _ 3 hs hp hbar_p hbar_q hrog hdim (by omega) hltp
    have hset_eq : (ul.toFinset : Set V3) = (vl.toFinset : Set V3) := by rw [← hset_p, ← hset_q, hlist]
    intro k hk
    obtain rfl : k = 3 := by omega
    have hu : omegaListN V ul 3 = circumcenter ((ul.toFinset : Set V3)) := by
      simpa [omegaList, hul.1] using XNHPWAB1 V ul 3 hp hul hbru
    have hv : omegaListN V vl 3 = circumcenter ((vl.toFinset : Set V3)) := by
      simpa [omegaList, hvl.1] using XNHPWAB1 V vl 3 hp hvl hbrv
    rw [hu, hv, hset_eq]

/-! ## `MCELL_ID_MXI` and `MCELL_ID_MXI_2` -/

private theorem p15w1_trunc_leftAction (p : Equiv.Perm ℕ) (ul : List V3) (k : ℕ)
    (hk : k < ul.length) (hperm : permutes p (Set.Icc 0 k)) :
    ((truncateSimplex k (leftActionList p ul)).toFinset : Set V3) = ((truncateSimplex k ul).toFinset : Set V3) := by
  have hlenp : (leftActionList p ul).length = ul.length := by simp [leftActionList]
  have htr : ∀ (L : List V3), k < L.length →
      ((truncateSimplex k L).toFinset : Set V3) = {x : V3 | ∃ j ≤ k, L.getD j default = x} := fun L hL => by
    obtain ⟨⟨yl, hyl⟩, hlen⟩ := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST k (truncateSimplex k L) L).1 ⟨rfl, hL⟩
    have hget : ∀ j ≤ k, (truncateSimplex k L).getD j default = L.getD j default := fun j hjk => by
      have hj : j < (truncateSimplex k L).length := by omega
      have := congrArg (fun l : List V3 => l[j]?) hyl
      simp only [List.getD_eq_getElem?_getD, this, List.getElem?_append_left hj]
    ext x
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjk : j ≤ k := by omega
      exact ⟨j, hjk, by rw [← hget j hjk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
    · rintro ⟨j, hjk, rfl⟩
      have hj : j < (truncateSimplex k L).length := by omega
      exact ⟨j, hj, by rw [← hget j hjk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
  rw [htr _ (hlenp ▸ hk), htr _ hk]
  ext x; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hjk, rfl⟩
    have hjL : j < ul.length := by omega
    have hpsj : p.symm j ≤ k := by
      have h := (hperm (p.symm j)).2 (by simpa using (show j ∈ Set.Icc 0 k from ⟨Nat.zero_le _, hjk⟩))
      exact (Set.mem_Icc.mp h).2
    refine ⟨p.symm j, hpsj, ?_⟩
    simp [leftActionList, List.getD_eq_getElem?_getD, hjL]
  · rintro ⟨i, hik, rfl⟩
    have hpi : p i ≤ k := (Set.mem_Icc.mp ((hperm i).1 ⟨Nat.zero_le _, hik⟩)).2
    have hpiL : p i < ul.length := by omega
    refine ⟨p i, hpi, ?_⟩
    simp [leftActionList, List.getD_eq_getElem?_getD, hpiL]

theorem p15w1_trunc_set_eq (V : Set V3) (i : ℕ) (ul vl : List V3)
    (hp : Packing V) (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hcell : mcell i V ul = mcell i V vl) (hnull : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) :
    ((truncateSimplex (i - 1) ul).toFinset : Set V3) = ((truncateSimplex (i - 1) vl).toFinset : Set V3) := by
  have hi234 : i ∈ ({2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢; omega
  obtain ⟨p, q, hperm_p, _, hperm_q, _, hbar_p, hbar_q, hrog, hdim⟩ :=
    p15_rogers_common V i ul vl hp hs hul hvl hcell hnull hi234
  have hne : mcell i V ul ≠ ∅ := fun hc => hnull (by rw [hc]; exact measure_empty)
  have hlt : hl (truncateSimplex (i - 1) ul) < Real.sqrt 2 := by
    rcases (by simpa using hi : i = 2 ∨ i = 3) with rfl | rfl
    · exact (p15_mcell2_cond hne).1
    · exact (p15_mcell3_cond hne).1
  have hik : i - 1 < ul.length := by
    rw [hul.1]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega
  have hsetp := p15w1_trunc_leftAction p ul (i - 1) hik hperm_p
  have hsetq := p15w1_trunc_leftAction q vl (i - 1) (by rw [hvl.1, ← hul.1]; exact hik) hperm_q
  have hhlp : hl (truncateSimplex (i - 1) (leftActionList p ul)) = hl (truncateSimplex (i - 1) ul) := by
    simp only [hl, hsetp]
  have htr := TEZFFSK V (leftActionList p ul) (leftActionList q vl) (i - 1) hs hp
    hbar_p hbar_q hrog hdim (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega)
    (by rwa [hhlp])
  rw [← hsetp, ← hsetq, htr]

private theorem p15w1_mxi_eq_of_lt (V : Set V3) (ul vl : List V3) (_hp : Packing V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hω2 : omegaListN V ul 2 = omegaListN V vl 2)
    (hω3 : omegaListN V ul 3 = omegaListN V vl 3)
    (hbu : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2)
    (humem : hdV ul ∈ ((truncateSimplex 2 vl).toFinset : Set V3)) :
    mxi V ul = mxi V vl := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hul
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hvl
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2] at humem
  have huV : u0 ∈ V := BARV_SUBSET V 3 [u0, u1, u2, u3] hul (by simp)
  have hvV : v0 ∈ V := BARV_SUBSET V 3 [v0, v1, v2, v3] hvl (by simp)
  have hcellmem : convexHull ℝ
      ({omegaListN V [v0, v1, v2, v3] 2, omegaListN V [v0, v1, v2, v3] 3} : Set V3) ⊆
      voronoiList V [v0, v1, v2] := by
    refine convexHull_min ?_ (CONVEX_VORONOI_LIST V [v0, v1, v2])
    rintro _ (rfl | rfl)
    · have h2 := OMEGA_LIST_N_IN_VORONOI_LIST V [v0, v1, v2, v3] 3 2 hvl (by omega)
      rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2] at h2
    · have h3 := OMEGA_LIST_N_IN_VORONOI_LIST V [v0, v1, v2, v3] 3 3 hvl le_rfl
      rw [TRUNCATE_SIMPLEX_EXPLICIT_3 v0 v1 v2 v3] at h3
      intro T ⟨v, hv, hT⟩
      exact h3 T ⟨v, by simp at hv ⊢; tauto, hT⟩
  simp only [mxi, ite_eq_right (not_le.mpr hbu), ite_eq_right (not_le.mpr hbv)]
  refine congrArg Classical.epsilon (funext fun q => propext ?_)
  simp only [hω2, hω3, hdV]
  have heq : ∀ hq : q ∈ convexHull ℝ
      ({omegaListN V [v0, v1, v2, v3] 2, omegaListN V [v0, v1, v2, v3] 3} : Set V3),
      dist q u0 = dist q v0 := fun hq => by
    have hqv := hcellmem hq
    have h1 : q ∈ voronoiClosed V v0 := Set.mem_sInter.1 hqv _ ⟨v0, by simp, rfl⟩
    have h2 : q ∈ voronoiClosed V u0 := Set.mem_sInter.1 hqv _ ⟨u0, humem, rfl⟩
    exact le_antisymm (h2 v0 hvV) (h1 u0 huV)
  exact ⟨fun ⟨hq, hd⟩ => ⟨hq, by change dist q v0 = _; rw [← heq hq]; exact hd⟩,
    fun ⟨hq, hd⟩ => ⟨hq, by change dist q u0 = _; rw [heq hq]; exact hd⟩⟩

private theorem p15w1_mxi_mixed_contra (V : Set V3) (ul vl : List V3) (hp : Packing V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hω2 : omegaListN V ul 2 = omegaListN V vl 2)
    (hhdmem : hdV vl ∈ ((truncateSimplex 2 ul).toFinset : Set V3))
    (hlt : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hge : Real.sqrt 2 ≤ hl (truncateSimplex 2 vl)) : False := by
  have hbaru2 := TRUNCATE_SIMPLEX_BARV V 2 3 ul hul (by omega)
  have hbarl2 := TRUNCATE_SIMPLEX_BARV V 2 3 vl hvl (by omega)
  have hprop := HL_PROPERTIES V (truncateSimplex 2 ul) 2 hp hbaru2
  rw [← XNHPWAB1 V (truncateSimplex 2 ul) 2 hp hbaru2 hlt,
    OMEGA_LIST_LEMMA V ul 2 (by rw [hul.1]; omega), hω2] at hprop
  have hle := WAUFCHE1 V (truncateSimplex 2 vl) 2 hp hbarl2
  rw [OMEGA_LIST_LEMMA V vl 2 (by rw [hvl.1]; omega),
    HD_TRUNCATE_SIMPLEX vl 2 (by rw [hvl.1]; omega)] at hle
  linarith [hprop (hdV vl) hhdmem]

theorem p15w1_mxi_2_main (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    mxi V ul = mxi V vl := by
  have hi34 : i ∈ ({2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢; omega
  have hj34 : j ∈ ({2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj ⊢; omega
  obtain ⟨rfl, homega⟩ := MCELL_ID_OMEGA_LIST_N V i j ul vl hp hs hul hvl heq hnel hi34 hj34
  have htrunc := p15w1_trunc_set_eq V i ul vl hp hs hul hvl heq hnel hi
  have hω2 : omegaListN V ul 2 = omegaListN V vl 2 :=
    homega 2 ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega, by omega⟩
  have hω3 : omegaListN V ul 3 = omegaListN V vl 3 :=
    homega 3 ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega, le_rfl⟩
  have hhdmem : ∀ (L : List V3), L.length = 4 → hdV L ∈ ((truncateSimplex (i - 1) L).toFinset : Set V3) := fun L hL => by
    have hik : i - 1 < L.length := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega
    rw [← HD_TRUNCATE_SIMPLEX L (i - 1) hik]
    exact HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX (i - 1) L hik]; omega)
  have humem : hdV ul ∈ ((truncateSimplex 2 vl).toFinset : Set V3) :=
    TRUNCATE_SIMPLEX_SUBSET vl 2 (i - 1)
      (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega)
      (by rw [hvl.1]; omega) (htrunc ▸ hhdmem ul hul.1)
  have hvdmem : hdV vl ∈ ((truncateSimplex 2 ul).toFinset : Set V3) :=
    TRUNCATE_SIMPLEX_SUBSET ul 2 (i - 1)
      (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega)
      (by rw [hul.1]; omega) (htrunc.symm ▸ hhdmem vl hvl.1)
  by_cases hbu : hl (truncateSimplex 2 ul) < Real.sqrt 2
  · by_cases hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2
    · exact p15w1_mxi_eq_of_lt V ul vl hp hul hvl hω2 hω3 hbu hbv humem
    · exact (p15w1_mxi_mixed_contra V ul vl hp hul hvl hω2 hvdmem hbu (le_of_not_gt hbv)).elim
  · by_cases hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2
    · exact (p15w1_mxi_mixed_contra V vl ul hp hvl hul hω2.symm humem hbv (le_of_not_gt hbu)).elim
    · simp only [mxi, ite_eq_left (le_of_not_gt hbu), ite_eq_left (le_of_not_gt hbv), hω2]

/-- marchal3.hl:1636 `MCELL_ID_MXI`. -/
theorem MCELL_ID_MXI (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl) (hhd : hdV ul = hdV vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    mxi V ul = mxi V vl := by
  let _ := hhd
  exact p15w1_mxi_2_main V i j ul vl hp hs hul hvl heq hnel hi hj

/-- Flyspeck (`marchal3.hl:4172` `MCELL_ID_MXI_2`): `mxi` rigidity without requiring `hdV ul = hdV vl`. -/
theorem MCELL_ID_MXI_2 (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    mxi V ul = mxi V vl :=
  p15w1_mxi_2_main V i j ul vl hp hs hul hvl heq hnel hi hj

end Kepler.Text
