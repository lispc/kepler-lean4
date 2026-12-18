module

public import Kepler.Text.Hypermap.Loops

@[expose] public section

/-!
# Quotient Hypermaps and Hypermap Isomorphism

Quotient hypermap construction by normal loop families and hypermap isomorphisms
ported from Flyspeck `hypermap/hypermap.hl`.
-/

namespace Kepler.Text

namespace Hypermap

variable {α : Type*} [DecidableEq α]
variable {H : Hypermap α} {x y z : α} {β : Type*} [DecidableEq β] {γ : Type*} [DecidableEq γ]

/-! ## Atom Head and Tail (`hypermap.hl`:8385–8543) -/

/-- `hypermap.hl`:8385 `lemma_border_of_atom2`. -/
theorem exists_head_tail (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    ∃ p : α × α, p.1 ∈ H.atom L x ∧ p.2 ∈ H.atom L x ∧
      L.map p.1 ≠ H.nodeMap.symm p.1 ∧ p.2 ≠ H.nodeMap.symm (L.invMap p.2) := by
  obtain ⟨h, hh, t, ht, h1, h2⟩ := H.exists_border_of_atom L x hx (hnf.2.1 L hL)
  exact ⟨(h, t), hh, ht, h1, h2⟩

/-- `hypermap.hl`:8414 `heads_and_tails`. -/
noncomputable def headTailOfAtom (H : Hypermap α) (NF : Set (Loop α)) (x : α) : α × α :=
  open Classical in
  if h : x ∈ dartsOfFamily NF ∧ H.IsNormalFamily NF then
    Classical.choose
      (H.exists_head_tail h.2 (Classical.choose_spec h.1).1 (Classical.choose_spec h.1).2)
  else (x, x)

/-- `hypermap.hl`:8414 `head_of_atom`. -/
noncomputable def headOfAtom (H : Hypermap α) (NF : Set (Loop α)) (x : α) : α :=
  (H.headTailOfAtom NF x).1

/-- `hypermap.hl`:8414 `tail_of_atom`. -/
noncomputable def tailOfAtom (H : Hypermap α) (NF : Set (Loop α)) (x : α) : α :=
  (H.headTailOfAtom NF x).2

/-- `lemma_border_of_atom2` outside support. -/
theorem headTailOfAtom_of_not_mem (H : Hypermap α) {NF : Set (Loop α)}
    (hx : x ∉ dartsOfFamily NF) :
    H.headOfAtom NF x = x ∧ H.tailOfAtom NF x = x := by
  have h : ¬ (x ∈ dartsOfFamily NF ∧ H.IsNormalFamily NF) := fun hh => hx hh.1
  simp [headOfAtom, tailOfAtom, headTailOfAtom, h]

/-- `heads_and_tails` specification on support. -/
theorem headTailOfAtom_spec (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    ∃ L ∈ NF, x ∈ L.darts ∧
      H.headOfAtom NF x ∈ H.atom L x ∧ H.tailOfAtom NF x ∈ H.atom L x ∧
      L.map (H.headOfAtom NF x) ≠ H.nodeMap.symm (H.headOfAtom NF x) ∧
      H.tailOfAtom NF x ≠ H.nodeMap.symm (L.invMap (H.tailOfAtom NF x)) := by
  have h : x ∈ dartsOfFamily NF ∧ H.IsNormalFamily NF := ⟨hx, hnf⟩
  have hspec := Classical.choose_spec
    (H.exists_head_tail h.2 (Classical.choose_spec h.1).1 (Classical.choose_spec h.1).2)
  unfold headOfAtom tailOfAtom headTailOfAtom
  simp only [h]
  exact ⟨Classical.choose h.1, (Classical.choose_spec h.1).1, (Classical.choose_spec h.1).2, hspec⟩

private theorem eq_nodeMap_symm_invMap_of_pow (H : Hypermap α) {L : Loop α} {y z : α} {k : ℕ}
    (hk0 : 0 < k) (hk : z = (L.map ^ k) y)
    (hagree : ∀ i ≤ k, (L.map ^ i) y = (H.nodeMap.symm ^ i) y) :
    z = H.nodeMap.symm (L.invMap z) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hinv : L.invMap z = (L.map ^ d) y := by
    have := congrArg L.invMap hk
    rwa [pow_succ', Equiv.Perm.mul_apply, (L.inverse_evaluation _).1] at this
  calc z = (H.nodeMap.symm ^ (d + 1)) y := hk.trans (hagree (d + 1) le_rfl)
    _ = H.nodeMap.symm ((H.nodeMap.symm ^ d) y) := by rw [pow_succ', Equiv.Perm.mul_apply]
    _ = H.nodeMap.symm (L.invMap z) := by rw [← hagree d (by omega), ← hinv]

private theorem map_eq_nodeMap_symm_of_pow (H : Hypermap α) {L : Loop α} {u v : α} {n k : ℕ}
    (hle : n + 1 ≤ k) (hv : v = (L.map ^ n) u)
    (hagree : ∀ i ≤ k, (L.map ^ i) u = (H.nodeMap.symm ^ i) u) :
    L.map v = H.nodeMap.symm v := by
  rw [hv, ← Equiv.Perm.mul_apply, ← pow_succ', hagree (n + 1) hle, pow_succ',
    Equiv.Perm.mul_apply, ← hagree n (by omega)]

/-- `hypermap.hl`:8416 `lemma_unique_head_of_atom`. -/
theorem headOfAtom_eq (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {y : α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) (hne : L.map y ≠ H.nodeMap.symm y) :
    H.headOfAtom NF x = y := by
  obtain ⟨L', hL', hx', hh, -, hmap, -⟩ := H.headTailOfAtom_spec hnf ⟨L, hL, hx⟩
  have := hnf.eq_of_mem_of_mem hL' hL hx' hx; subst L'
  rcases H.atom_eq_of_mem hy ▸ hh with ⟨k, hk, hagree⟩ | ⟨k, hk, hagree⟩ <;>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa using hk
  · exact absurd (by simpa using hagree 1 hk0) hne
  · simpa using hk.symm
  · exact absurd (by simpa using hagree 1 hk0) hmap

/-- `hypermap.hl`:8455 `lemma_unique_tail_of_atom`. -/
theorem tailOfAtom_eq (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {y : α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) (hne : y ≠ H.nodeMap.symm (L.invMap y)) :
    H.tailOfAtom NF x = y := by
  obtain ⟨L', hL', hx', -, ht, -, htinv⟩ := H.headTailOfAtom_spec hnf ⟨L, hL, hx⟩
  have := hnf.eq_of_mem_of_mem hL' hL hx' hx; subst L'
  rcases H.atom_eq_of_mem hy ▸ ht with ⟨k, hk, hagree⟩ | ⟨k, hk, hagree⟩ <;>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa using hk
  · exact absurd (eq_nodeMap_symm_invMap_of_pow H hk0 hk hagree) htinv
  · simpa using hk.symm
  · exact absurd (eq_nodeMap_symm_invMap_of_pow H hk0 hk hagree) hne

/-- `hypermap.hl`:8514 `head_of_atom_on_loop`. -/
theorem headOfAtom_mem_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.headOfAtom NF x ∈ H.atom L x ∧
    L.map (H.headOfAtom NF x) ≠ H.nodeMap.symm (H.headOfAtom NF x) := by
  obtain ⟨L', hL', hx', hh, -, hmap, -⟩ := H.headTailOfAtom_spec hnf ⟨L, hL, hx⟩
  have := hnf.eq_of_mem_of_mem hL' hL hx' hx; subst L'; exact ⟨hh, hmap⟩

/-- `hypermap.hl`:8529 `tail_of_atom_on_loop`. -/
theorem tailOfAtom_mem_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.tailOfAtom NF x ∈ H.atom L x ∧
    H.tailOfAtom NF x ≠ H.nodeMap.symm (L.invMap (H.tailOfAtom NF x)) := by
  obtain ⟨L', hL', hx', -, ht, -, htinv⟩ := H.headTailOfAtom_spec hnf ⟨L, hL, hx⟩
  have := hnf.eq_of_mem_of_mem hL' hL hx' hx; subst L'; exact ⟨ht, htinv⟩

/-! ## Margin Lemmas (`hypermap.hl`:8544–8759) -/

/-- `hypermap.hl`:8545 `change_to_margin`. -/
theorem atom_eq_atom_margin (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.atom L x = H.atom L (H.tailOfAtom NF x) ∧
    H.atom L x = H.atom L (H.headOfAtom NF x) :=
  ⟨H.atom_eq_of_mem (H.tailOfAtom_mem_atom hnf hL hx).1,
   H.atom_eq_of_mem (H.headOfAtom_mem_atom hnf hL hx).1⟩

/-- `hypermap.hl`:8555 `change_parameters`. -/
theorem headTailOfAtom_congr (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) :
    H.headOfAtom NF y = H.headOfAtom NF x ∧ H.tailOfAtom NF y = H.tailOfAtom NF x := by
  have hyL := H.mem_darts_of_mem_atom hx hy
  have hatom := (H.atom_eq_of_mem hy).symm
  exact ⟨H.headOfAtom_eq hnf hL hyL (hatom ▸ (H.headOfAtom_mem_atom hnf hL hx).1)
      (H.headOfAtom_mem_atom hnf hL hx).2,
    H.tailOfAtom_eq hnf hL hyL (hatom ▸ (H.tailOfAtom_mem_atom hnf hL hx).1)
      (H.tailOfAtom_mem_atom hnf hL hx).2⟩

/-- `hypermap.hl`:8575 `margin_in_loop`. -/
theorem headTailOfAtom_mem_darts (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.headOfAtom NF x ∈ L.darts ∧ H.tailOfAtom NF x ∈ L.darts :=
  ⟨H.mem_darts_of_mem_atom hx (H.headOfAtom_mem_atom hnf hL hx).1,
   H.mem_darts_of_mem_atom hx (H.tailOfAtom_mem_atom hnf hL hx).1⟩

/-- `hypermap.hl`:8585/8983 `lemma_map_loop_map`. -/
theorem map_eq_nodeMap_symm_of_map_mem_atom (H : Hypermap α) {NF : Set (Loop α)}
    {L : Loop α} (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hmem : L.map x ∈ H.atom L x) : L.map x = H.nodeMap.symm x := by
  have hnotsub := H.not_darts_subset_node_of_isNormalFamily hnf hL x
  rcases hmem with ⟨k, hk, hagree⟩ | ⟨k, hk, hagree⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exfalso; apply hnotsub
      rw [L.eq_orbitMap_of_mem hx, orbitMap_eq_singleton (by simpa using hk)]
      rintro y rfl; exact mem_orbitMap_self _ _
    · simpa using hagree 1 hk0
  · exfalso; apply hnotsub
    have hnode := (H.node_eq_of_mem (H.atom_subset_node L x (Or.inr ⟨k, hk, hagree⟩))).symm
    have hfix : (L.map ^ (k + 1)) (L.map x) = L.map x := by
      rw [pow_succ', Equiv.Perm.mul_apply, ← hk]
    rintro y hy
    rw [L.eq_orbitMap_of_mem (L.map_mem hx), orbit_cyclic L.map (Nat.succ_ne_zero k) hfix] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    have h4 : (L.map ^ i) (L.map x) ∈ orbitMap H.nodeMap (L.map x) :=
      PermutesOn.orbitMap_symm H.nodeMap_permutes (L.map x) ▸
        (⟨i, (hagree i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm⟩ :
          (L.map ^ i) (L.map x) ∈ orbitMap H.nodeMap.symm (L.map x))
    show (L.map ^ i) (L.map x) ∈ H.node x
    rwa [← hnode]

/-- `hypermap.hl`:8633 `value_loop_map_of_head_of_atom`. -/
theorem map_headOfAtom_eq_faceMap (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    L.map (H.headOfAtom NF x) = H.faceMap (H.headOfAtom NF x) :=
  ((hnf.1 L hL).1 _ (H.headTailOfAtom_mem_darts hnf hL hx).1).resolve_right
    (H.headOfAtom_mem_atom hnf hL hx).2

/-- `hypermap.hl`:8644 `face_map_on_margin`. -/
theorem faceMap_on_margin (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.faceMap (H.headOfAtom NF x) ∈ L.darts ∧
    H.faceMap.symm (H.tailOfAtom NF x) ∈ L.darts ∧
    H.faceMap (H.headOfAtom NF x) = H.tailOfAtom NF (H.faceMap (H.headOfAtom NF x)) ∧
    H.faceMap.symm (H.tailOfAtom NF x) = H.headOfAtom NF (H.faceMap.symm (H.tailOfAtom NF x)) := by
  have hhead := H.headOfAtom_mem_atom hnf hL hx
  have htail := H.tailOfAtom_mem_atom hnf hL hx
  have ⟨hheadL, htailL⟩ := H.headTailOfAtom_mem_darts hnf hL hx
  have hval := H.map_headOfAtom_eq_faceMap hnf hL hx
  have h1 : H.faceMap (H.headOfAtom NF x) ∈ L.darts := hval ▸ L.map_mem hheadL
  have hloop2 := (hnf.1 L hL).1 _ (L.invMap_mem htailL)
  rw [(L.inverse_evaluation _).2] at hloop2
  have hfs : H.faceMap.symm (H.tailOfAtom NF x) = L.invMap (H.tailOfAtom NF x) :=
    ((H.faceMap_inverse_representation _ _).mp (hloop2.resolve_right htail.2)).symm
  have h2 : H.faceMap.symm (H.tailOfAtom NF x) ∈ L.darts := hfs ▸ L.invMap_mem htailL
  refine ⟨h1, h2, (H.tailOfAtom_eq hnf hL h1 (H.atom_reflect _ _) ?_).symm,
    (H.headOfAtom_eq hnf hL h2 (H.atom_reflect _ _) ?_).symm⟩
  · rw [← hval, (L.inverse_evaluation _).1]; exact hhead.2
  · rw [hfs, (L.inverse_evaluation _).2]; exact htail.2

/-- `hypermap.hl`:8688 `node_map_on_margin` (part 1). -/
theorem nodeMap_tail_eq_headOfAtom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    ∃ L' ∈ NF, H.nodeMap (H.tailOfAtom NF x) ∈ L'.darts ∧
      H.nodeMap (H.tailOfAtom NF x) = H.headOfAtom NF (H.nodeMap (H.tailOfAtom NF x)) := by
  have htail := H.tailOfAtom_mem_atom hnf hL hx
  have htailL := (H.headTailOfAtom_mem_darts hnf hL hx).2
  obtain ⟨L', hL', hm⟩ := hnf.2.2.2 L hL _ _ htailL (apply_mem_orbitMap _ _)
  refine ⟨L', hL', hm, (H.headOfAtom_eq hnf hL' hm (H.atom_reflect _ _) fun hcon => htail.2 ?_).symm⟩
  have h1 : L'.map (H.nodeMap (H.tailOfAtom NF x)) ∈ L'.darts := L'.map_mem hm
  rw [hcon, Equiv.symm_apply_apply] at h1
  have h3 : L.map (H.nodeMap (H.tailOfAtom NF x)) = H.tailOfAtom NF x := by
    rw [← hnf.eq_of_mem_of_mem hL' hL h1 htailL, hcon, Equiv.symm_apply_apply]
  have h4 := congrArg L.invMap h3
  rw [(L.inverse_evaluation _).1] at h4
  rw [← h4, Equiv.symm_apply_apply]

/-- `hypermap.hl`:8688 `node_map_on_margin` (part 2). -/
theorem nodeMap_symm_head_eq_tailOfAtom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    ∃ P ∈ NF, H.nodeMap.symm (H.headOfAtom NF x) ∈ P.darts ∧
      H.nodeMap.symm (H.headOfAtom NF x) = H.tailOfAtom NF (H.nodeMap.symm (H.headOfAtom NF x)) := by
  have hhead := H.headOfAtom_mem_atom hnf hL hx
  have hheadL := (H.headTailOfAtom_mem_darts hnf hL hx).1
  obtain ⟨P, hP, hm⟩ := hnf.2.2.2 L hL _ _ hheadL (H.nodeMap_permutes.symm_apply_mem_orbitMap _)
  refine ⟨P, hP, hm, (H.tailOfAtom_eq hnf hP hm (H.atom_reflect _ _) fun hcon => hhead.2 ?_).symm⟩
  have h1 : H.headOfAtom NF x = P.invMap (H.nodeMap.symm (H.headOfAtom NF x)) :=
    H.nodeMap.symm.injective hcon
  rw [hnf.eq_of_mem_of_mem hL hP hheadL (h1 ▸ P.invMap_mem hm)]
  conv_lhs => rw [h1]
  exact (P.inverse_evaluation _).2

/-- `hypermap.hl`:8758 `node_map_free_loop`. -/
theorem nodeMap_free_loop (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.nodeMap (H.tailOfAtom NF x) = H.headOfAtom NF (H.nodeMap (H.tailOfAtom NF x)) ∧
    H.nodeMap.symm (H.headOfAtom NF x) = H.tailOfAtom NF (H.nodeMap.symm (H.headOfAtom NF x)) :=
  ⟨(H.nodeMap_tail_eq_headOfAtom hnf hL hx).choose_spec.2.2,
   (H.nodeMap_symm_head_eq_tailOfAtom hnf hL hx).choose_spec.2.2⟩

/-! ## Consistency Starting from Atom Tails (`hypermap.hl`:8761–8981) -/

/-- `hypermap.hl`:8761 `from_tail_of_atom`. -/
theorem from_tail_of_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {y : α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) (i : ℕ)
    (hi : i ≤ L.index (H.tailOfAtom NF x) y) :
    (L.map ^ i) (H.tailOfAtom NF x) = (H.nodeMap.symm ^ i) (H.tailOfAtom NF x) := by
  have htailL := (H.headTailOfAtom_mem_darts hnf hL hx).2
  have hyL := H.mem_darts_of_mem_atom hx hy
  rcases (H.atom_eq_atom_margin hnf hL hx).1 ▸ hy with ⟨k, hk, hagree⟩ | ⟨k, hk, hagree⟩
  · have hidx := (L.index_spec htailL hyL).1
    by_cases hkn : k ≤ L.preCard
    · exact hagree i (L.index_eq_of_pow_apply htailL hkn hk ▸ hi)
    · exact hagree i (by omega)
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hidx0 : L.index (H.tailOfAtom NF x) y = 0 :=
        L.index_eq_of_pow_apply htailL (Nat.zero_le _) (by simpa using hk.symm)
      rw [hidx0, Nat.le_zero] at hi; rw [hi, pow_zero, pow_zero]
    · exact absurd (eq_nodeMap_symm_invMap_of_pow H hk0 hk hagree)
        (H.tailOfAtom_mem_atom hnf hL hx).2

/-- `hypermap.hl`:8806 `add_steps`. -/
theorem index_add_index (L : Loop α) (hx : x ∈ L.darts) (hy : y ∈ L.darts)
    (hz : z ∈ L.darts) (hle : L.index x y ≤ L.index x z) :
    L.index x y + L.index y z = L.index x z := by
  obtain ⟨h1, h2⟩ := L.index_spec hx hy
  obtain ⟨h3, h4⟩ := L.index_spec hx hz
  obtain ⟨h5, h6⟩ := L.index_spec hy hz
  have h7 : z = (L.map ^ (L.index y z + L.index x y)) x := by
    rw [pow_add, Equiv.Perm.mul_apply, ← h2, ← h6]
  obtain ⟨q, hq⟩ := L.congruence hx h3 (h4.symm.trans h7)
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · omega
  · have hc := L.card_pos.2.2
    have hqcard : L.card ≤ q * L.card := Nat.le_mul_of_pos_left _ hq0
    omega

/-- `hypermap.hl`:8840 `add_steps_in_atom`. -/
theorem index_add_index_in_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {y : α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) :
    L.index (H.tailOfAtom NF x) y + L.index y (H.headOfAtom NF x) =
      L.index (H.tailOfAtom NF x) (H.headOfAtom NF x) := by
  have ⟨hheadL, htailL⟩ := H.headTailOfAtom_mem_darts hnf hL hx
  refine index_add_index L htailL (H.mem_darts_of_mem_atom hx hy) hheadL (by_contra fun hcon => ?_)
  exact (H.headOfAtom_mem_atom hnf hL hx).2
    (map_eq_nodeMap_symm_of_pow H (by omega) (L.index_spec htailL hheadL).2
      (fun i hi => H.from_tail_of_atom hnf hL hx hy i hi))

/-- `hypermap.hl`:8867 `lemma_in_atom`. -/
theorem pow_map_mem_atom_of_agree (H : Hypermap α) (L : Loop α) (x : α) (m : ℕ)
    (hagree : ∀ i ≤ m, (L.map ^ i) x = (H.nodeMap.symm ^ i) x) :
    (L.map ^ m) x ∈ H.atom L x := by
  by_cases hx : x ∈ L.darts
  · exact Or.inl ⟨m, rfl, hagree⟩
  · rw [(L.pow_fix_of_not_mem hx m).2]; exact H.atom_reflect L x

/-- `hypermap.hl`:8881 `atomic_particles`. -/
theorem atomic_particles (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.atom L x = {y | ∃ i ≤ L.index (H.tailOfAtom NF x) (H.headOfAtom NF x),
        y = (L.map ^ i) (H.tailOfAtom NF x)} ∧
    (∀ i ≤ L.index (H.tailOfAtom NF x) (H.headOfAtom NF x),
      (L.map ^ i) (H.tailOfAtom NF x) = (H.nodeMap.symm ^ i) (H.tailOfAtom NF x)) ∧
    H.atom L x = {y | ∃ i ≤ L.index (H.tailOfAtom NF x) (H.headOfAtom NF x),
        y = (H.nodeMap.symm ^ i) (H.tailOfAtom NF x)} := by
  have ⟨hheadL, htailL⟩ := H.headTailOfAtom_mem_darts hnf hL hx
  set u := H.tailOfAtom NF x; set v := H.headOfAtom NF x
  obtain ⟨hidx_le, hidx_eq⟩ := L.index_spec htailL hheadL
  have step1 : ∃ n : ℕ, (∀ j ≤ n, (L.map ^ j) u = (H.nodeMap.symm ^ j) u) ∧
      L.map ((L.map ^ n) u) ≠ H.nodeMap.symm ((L.map ^ n) u) := by
    by_contra hcon
    have hagree : ∀ n j : ℕ, j ≤ n → (L.map ^ j) u = (H.nodeMap.symm ^ j) u := by
      intro n; induction n with
      | zero => intro j hj; simp [Nat.le_zero.mp hj]
      | succ k ih =>
        intro j hj
        by_cases hjk : j ≤ k
        · exact ih j hjk
        · rw [show j = k + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
            by_contra fun hne => hcon ⟨k, ih, hne⟩, ih k le_rfl, pow_succ', Equiv.Perm.mul_apply]
    have hsub : (↑L.darts : Set α) ⊆ H.node u := by
      rw [L.eq_orbitMap_of_mem htailL,
        orbitMap_eq_of_pow_apply_eq L.map H.nodeMap.symm u (fun n => hagree n n le_rfl),
        PermutesOn.orbitMap_symm H.nodeMap_permutes]
      exact Set.Subset.rfl
    exact H.not_darts_subset_node_of_isNormalFamily hnf hL u hsub
  obtain ⟨n, hn_agree, hn_viol⟩ := step1
  have hn_le : n ≤ L.index u v := by_contra fun hcon =>
    (H.headOfAtom_mem_atom hnf hL hx).2 (map_eq_nodeMap_symm_of_pow H (by omega) hidx_eq hn_agree)
  have hw_head : (L.map ^ n) u = v := by
    have e1 := H.headOfAtom_eq hnf hL (L.pow_map_mem htailL n) (H.atom_reflect _ _) hn_viol
    have e2 := (H.headTailOfAtom_congr hnf hL htailL (H.pow_map_mem_atom_of_agree L u n hn_agree)).1
    have e3 := (H.headTailOfAtom_congr hnf hL hx (H.tailOfAtom_mem_atom hnf hL hx).1).1
    rw [← e1, e2, e3]
  have hidx_n : L.index u v = n :=
    L.index_eq_of_pow_apply htailL (hn_le.trans hidx_le) hw_head.symm
  have hagree2 : ∀ i ≤ L.index u v, (L.map ^ i) u = (H.nodeMap.symm ^ i) u :=
    fun i hi => hn_agree i (hidx_n ▸ hi)
  have hatom1 : H.atom L x = {y | ∃ i ≤ L.index u v, y = (L.map ^ i) u} := by
    ext y; constructor
    · intro hy
      have hadd : L.index u y + L.index y v = L.index u v :=
        H.index_add_index_in_atom hnf hL hx hy
      exact ⟨L.index u y, by omega, (L.index_spec htailL (H.mem_darts_of_mem_atom hx hy)).2⟩
    · rintro ⟨i, hi, rfl⟩
      exact (H.atom_eq_atom_margin hnf hL hx).1.symm ▸
        H.pow_map_mem_atom_of_agree L u i (fun j hj => hagree2 j (hj.trans hi))
  refine ⟨hatom1, hagree2, hatom1.trans ?_⟩
  ext y; exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.trans (hagree2 i hi)⟩,
    fun ⟨i, hi, h⟩ => ⟨i, hi, h.trans (hagree2 i hi).symm⟩⟩

/-- `hypermap.hl`:8967 `atom_one_point`. -/
theorem atom_one_point (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hht : H.headOfAtom NF x = H.tailOfAtom NF x) :
    H.atom L x = {x} := by
  have hidx : L.index (H.tailOfAtom NF x) (H.headOfAtom NF x) = 0 :=
    L.index_eq_of_pow_apply (H.headTailOfAtom_mem_darts hnf hL hx).2 (Nat.zero_le _) (by simpa using hht)
  have h2 : H.atom L x = {H.tailOfAtom NF x} := by
    rw [(H.atomic_particles hnf hL hx).1, hidx]
    ext y; simp
  have hxm : x = H.tailOfAtom NF x := Set.mem_singleton_iff.mp (h2 ▸ H.atom_reflect L x)
  rw [h2, ← hxm]

/-! ## Quotient Maps `fQuotient` and `nQuotient` (`hypermap.hl`:9031–9326) -/

/-- `hypermap.hl`:9080 `f_quotient`. -/
noncomputable def fQuotient (H : Hypermap α) (NF : Set (Loop α)) (s : Set α) : Set α :=
  open Classical in
  if h : s ∈ H.atomsOfFamily NF then
    H.atomChoice NF (H.faceMap (H.headOfAtom NF (Classical.choose (Classical.choose_spec h).2)))
  else s

/-- `hypermap.hl`:9082 `n_quotient`. -/
noncomputable def nQuotient (H : Hypermap α) (NF : Set (Loop α)) (s : Set α) : Set α :=
  open Classical in
  if h : s ∈ H.atomsOfFamily NF then
    H.atomChoice NF (H.nodeMap (H.tailOfAtom NF (Classical.choose (Classical.choose_spec h).2)))
  else s

/-- `hypermap.hl`:9084 `unique_f_quotient`. -/
theorem fQuotient_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.fQuotient NF (H.atom L x) = H.atom L (H.faceMap (H.headOfAtom NF x)) := by
  have hmem := H.atom_mem_atomsOfFamily hL hx
  obtain ⟨-, h0⟩ := Classical.choose_spec (Classical.choose_spec hmem).2
  unfold fQuotient; simp only [hmem, ↓reduceDIte]
  generalize hx0d : Classical.choose (Classical.choose_spec hmem).2 = x0
  rw [hx0d] at h0
  rw [(H.headTailOfAtom_congr hnf hL hx (h0.symm ▸ H.atom_reflect _ x0)).1]
  exact H.atomChoice_eq_atom hnf hL (H.faceMap_on_margin hnf hL hx).1

/-- `hypermap.hl`:9104 `unique_n_quotient`. -/
theorem nQuotient_atom (H : Hypermap α) {NF : Set (Loop α)} {L L' : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hL' : L' ∈ NF) (hx : x ∈ L.darts)
    (hm : H.nodeMap (H.tailOfAtom NF x) ∈ L'.darts) :
    H.nQuotient NF (H.atom L x) = H.atom L' (H.nodeMap (H.tailOfAtom NF x)) := by
  have hmem := H.atom_mem_atomsOfFamily hL hx
  obtain ⟨-, h0⟩ := Classical.choose_spec (Classical.choose_spec hmem).2
  unfold nQuotient; simp only [hmem, ↓reduceDIte]
  generalize hx0d : Classical.choose (Classical.choose_spec hmem).2 = x0
  rw [hx0d] at h0
  rw [(H.headTailOfAtom_congr hnf hL hx (h0.symm ▸ H.atom_reflect _ x0)).2]
  exact H.atomChoice_eq_atom hnf hL' hm

/-- `hypermap.hl`:9129 `f_quotient_permute`. -/
theorem fQuotient_permutes (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) :
    (∀ s : Set α, s ∉ H.atomsOfFamily NF → H.fQuotient NF s = s) ∧
    ∀ t : Set α, ∃! s : Set α, H.fQuotient NF s = t := by
  have hoff : ∀ s, s ∉ H.atomsOfFamily NF → H.fQuotient NF s = s := fun s hs => by
    simp [fQuotient, hs]
  refine ⟨hoff, fun t => ?_⟩
  by_cases ht : t ∈ H.atomsOfFamily NF
  · obtain ⟨L, hL, x, hx, rfl⟩ := ht
    obtain ⟨-, hf2, -, hf4⟩ := H.faceMap_on_margin hnf hL hx
    refine ⟨H.atom L (H.faceMap.symm (H.tailOfAtom NF x)), ?_, fun s' hs' => ?_⟩
    · dsimp only; rw [H.fQuotient_atom hnf hL hf2, hf4.symm, Equiv.apply_symm_apply]
      exact (H.atom_eq_atom_margin hnf hL hx).1.symm
    · dsimp only at hs'
      by_cases hs'a : s' ∈ H.atomsOfFamily NF
      · obtain ⟨L', hL', y, hy, rfl⟩ := hs'a
        rw [H.fQuotient_atom hnf hL' hy] at hs'
        have hxL' := H.mem_darts_of_mem_atom (H.faceMap_on_margin hnf hL' hy).1
          (hs'.symm ▸ H.atom_reflect _ _)
        have := hnf.eq_of_mem_of_mem hL' hL hxL' hx; subst L'
        have hty := (H.headTailOfAtom_congr hnf hL hx (hs' ▸ H.atom_reflect _ _)).2
        have hfh := (H.faceMap_on_margin hnf hL hy).2.2.1.trans hty
        have hhy : H.headOfAtom NF y = H.faceMap.symm (H.tailOfAtom NF x) :=
          (Equiv.symm_apply_apply _ _).symm.trans (congrArg H.faceMap.symm hfh)
        rw [(H.atom_eq_atom_margin hnf hL hy).2, hhy]
      · rw [hoff s' hs'a] at hs'
        exact absurd (hs'.symm ▸ H.atom_mem_atomsOfFamily hL hx) hs'a
  · refine ⟨t, hoff t ht, fun s' hs' => ?_⟩
    dsimp only at hs'
    by_cases hs'a : s' ∈ H.atomsOfFamily NF
    · obtain ⟨L, hL, x, hx, rfl⟩ := hs'a
      rw [H.fQuotient_atom hnf hL hx] at hs'
      exact absurd (hs' ▸ H.atom_mem_atomsOfFamily hL (H.faceMap_on_margin hnf hL hx).1) ht
    · rwa [hoff s' hs'a] at hs'

/-- `hypermap.hl`:9206 `n_quotient_permute`. -/
theorem nQuotient_permutes (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) :
    (∀ s : Set α, s ∉ H.atomsOfFamily NF → H.nQuotient NF s = s) ∧
    ∀ t : Set α, ∃! s : Set α, H.nQuotient NF s = t := by
  have hoff : ∀ s, s ∉ H.atomsOfFamily NF → H.nQuotient NF s = s := fun s hs => by
    simp [nQuotient, hs]
  refine ⟨hoff, fun t => ?_⟩
  by_cases ht : t ∈ H.atomsOfFamily NF
  · obtain ⟨L, hL, x, hx, rfl⟩ := ht
    obtain ⟨P0, hP0, hm0, hteq0⟩ := H.nodeMap_symm_head_eq_tailOfAtom hnf hL hx
    have hheadL := (H.headTailOfAtom_mem_darts hnf hL hx).1
    refine ⟨H.atom P0 (H.nodeMap.symm (H.headOfAtom NF x)), ?_, fun s' hs' => ?_⟩
    · dsimp only
      have e1 : H.nodeMap (H.tailOfAtom NF (H.nodeMap.symm (H.headOfAtom NF x))) = H.headOfAtom NF x :=
        (congrArg H.nodeMap hteq0.symm).trans (Equiv.apply_symm_apply _ _)
      rw [H.nQuotient_atom hnf hP0 hL hm0 (e1.symm ▸ hheadL), e1]
      exact (H.atom_eq_atom_margin hnf hL hx).2.symm
    · dsimp only at hs'
      by_cases hs'a : s' ∈ H.atomsOfFamily NF
      · obtain ⟨P, hP, z, hz, rfl⟩ := hs'a
        obtain ⟨Q, hQ, hmQ, hQeq⟩ := H.nodeMap_tail_eq_headOfAtom hnf hP hz
        rw [H.nQuotient_atom hnf hP hQ hz hmQ] at hs'
        have hxQ := H.mem_darts_of_mem_atom hmQ (hs'.symm ▸ H.atom_reflect _ _)
        have := hnf.eq_of_mem_of_mem hQ hL hxQ hx; subst Q
        have h2 := hQeq.trans (H.headTailOfAtom_congr hnf hL hx (hs' ▸ H.atom_reflect _ _)).1
        have h3 : H.tailOfAtom NF z = H.nodeMap.symm (H.headOfAtom NF x) :=
          (Equiv.symm_apply_apply _ _).symm.trans (congrArg H.nodeMap.symm h2)
        have htzP := (H.headTailOfAtom_mem_darts hnf hP hz).2
        rw [(H.atom_eq_atom_margin hnf hP hz).1, h3, hnf.eq_of_mem_of_mem hP hP0 (h3 ▸ htzP) hm0]
      · rw [hoff s' hs'a] at hs'
        exact absurd (hs'.symm ▸ H.atom_mem_atomsOfFamily hL hx) hs'a
  · refine ⟨t, hoff t ht, fun s' hs' => ?_⟩
    dsimp only at hs'
    by_cases hs'a : s' ∈ H.atomsOfFamily NF
    · obtain ⟨L, hL, x, hx, rfl⟩ := hs'a
      obtain ⟨L', hL', hmL', -⟩ := H.nodeMap_tail_eq_headOfAtom hnf hL hx
      rw [H.nQuotient_atom hnf hL hL' hx hmL'] at hs'
      exact absurd (hs' ▸ H.atom_mem_atomsOfFamily hL' hmL') ht
    · rwa [hoff s' hs'a] at hs'

/-! ## Quotient Hypermap Construction (`hypermap.hl`:9330–9456) -/

/-- Permutation version of `fQuotient`. -/
noncomputable def fQuotientPerm (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : Equiv.Perm (Set α) :=
  Equiv.permOfUniquePreimage (H.fQuotient NF) (H.fQuotient_permutes hnf).2

/-- Permutation version of `nQuotient`. -/
noncomputable def nQuotientPerm (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : Equiv.Perm (Set α) :=
  Equiv.permOfUniquePreimage (H.nQuotient NF) (H.nQuotient_permutes hnf).2

theorem fQuotientPerm_apply (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (s : Set α) :
    (H.fQuotientPerm hnf) s = H.fQuotient NF s := rfl

theorem nQuotientPerm_apply (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (s : Set α) :
    (H.nQuotientPerm hnf) s = H.nQuotient NF s := rfl

/-- `hypermap.hl`:9332 `e_quotient_permute`. -/
theorem quotientPerm_inv_apply (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) {s : Set α} (hs : s ∉ H.atomsOfFamily NF) :
    (H.fQuotientPerm hnf)⁻¹ s = s ∧ (H.nQuotientPerm hnf)⁻¹ s = s :=
  ⟨Equiv.symm_apply_eq _ |>.mpr ((H.fQuotient_permutes hnf).1 s hs).symm,
   Equiv.symm_apply_eq _ |>.mpr ((H.nQuotient_permutes hnf).1 s hs).symm⟩

/-- `hypermap.hl`:9342 `quotient`. -/
noncomputable def quotientHypermap (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : Hypermap (Set α) :=
  letI := Classical.decEq (Set α)
  { darts := (H.atomsOfFamily_finite hnf).toFinset
    edgeMap := (H.fQuotientPerm hnf)⁻¹ * (H.nQuotientPerm hnf)⁻¹
    nodeMap := H.nQuotientPerm hnf
    faceMap := H.fQuotientPerm hnf
    edgeMap_permutes := fun s hs => by
      have h : s ∉ H.atomsOfFamily NF := fun hh => hs ((H.atomsOfFamily_finite hnf).mem_toFinset.mpr hh)
      rw [Equiv.Perm.mul_apply, (H.quotientPerm_inv_apply hnf h).2, (H.quotientPerm_inv_apply hnf h).1]
    nodeMap_permutes := fun s hs => (H.nQuotient_permutes hnf).1 s
      (fun hh => hs ((H.atomsOfFamily_finite hnf).mem_toFinset.mpr hh))
    faceMap_permutes := fun s hs => (H.fQuotient_permutes hnf).1 s
      (fun hh => hs ((H.atomsOfFamily_finite hnf).mem_toFinset.mpr hh))
    comp_eq_one := by rw [← mul_inv_rev, mul_assoc, inv_mul_cancel] }

/-- `hypermap.hl`:9344 `lemma_quotient`. -/
theorem quotientHypermap_spec (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) :
    ↑(H.quotientHypermap hnf).darts = H.atomsOfFamily NF ∧
    (H.quotientHypermap hnf).edgeMap = (H.fQuotientPerm hnf)⁻¹ * (H.nQuotientPerm hnf)⁻¹ ∧
    (H.quotientHypermap hnf).nodeMap = H.nQuotientPerm hnf ∧
    (H.quotientHypermap hnf).faceMap = H.fQuotientPerm hnf :=
  ⟨Set.Finite.coe_toFinset _, rfl, rfl, rfl⟩

/-- `hypermap.hl`:9363 `atom_choice_reflect`. -/
theorem atomChoice_self_mem (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (x : α) : x ∈ H.atomChoice NF x := by
  by_cases hx : x ∈ dartsOfFamily NF
  · obtain ⟨L, hL, hxL⟩ := hx
    rw [H.atomChoice_eq_atom hnf hL hxL]; exact H.atom_reflect L x
  · rw [H.atomChoice_of_not_mem hx]; exact Set.mem_singleton x

/-- `hypermap.hl`:9375 `lemma_atom_choice_in_quotient`. -/
theorem atomChoice_mem_atomsOfFamily_iff (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (x : α) :
    H.atomChoice NF x ∈ H.atomsOfFamily NF ↔ x ∈ dartsOfFamily NF :=
  ⟨fun ⟨L, hL, y, hy, heq⟩ => ⟨L, hL, H.mem_darts_of_mem_atom hy (heq ▸ H.atomChoice_self_mem hnf x)⟩,
   fun ⟨L, hL, hx⟩ => by rw [H.atomChoice_eq_atom hnf hL hx]; exact H.atom_mem_atomsOfFamily hL hx⟩

/-- `hypermap.hl`:9394 `atom_via_atom_choice`. -/
theorem atom_iff_eq_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (a : Set α) :
    a ∈ H.atomsOfFamily NF ↔ ∃ x ∈ dartsOfFamily NF, a = H.atomChoice NF x :=
  ⟨fun ⟨L, hL, x, hx, ha⟩ => ⟨x, ⟨L, hL, hx⟩, ha.trans (H.atomChoice_eq_atom hnf hL hx).symm⟩,
   fun ⟨x, hx, ha⟩ => ha ▸ (H.atomChoice_mem_atomsOfFamily_iff hnf x).mpr hx⟩

/-- `hypermap.hl`:9408 `atom_choice_identity`. -/
theorem atomChoice_eq_of_mem (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) {x y : α} (hy : y ∈ H.atomChoice NF x) :
    H.atomChoice NF y = H.atomChoice NF x := by
  by_cases hx : x ∈ dartsOfFamily NF
  · obtain ⟨L, hL, hxL⟩ := hx
    rw [H.atomChoice_eq_atom hnf hL hxL] at hy
    rw [H.atomChoice_eq_atom hnf hL (H.mem_darts_of_mem_atom hxL hy),
      H.atomChoice_eq_atom hnf hL hxL]
    exact (H.atom_eq_of_mem hy).symm
  · rw [H.atomChoice_of_not_mem hx] at hy; rw [Set.mem_singleton_iff.mp hy]

/-- `hypermap.hl`:9430 `atom_choice_at_margin`. -/
theorem atomChoice_at_margin (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (x : α) :
    H.atomChoice NF x = H.atomChoice NF (H.tailOfAtom NF x) ∧
    H.atomChoice NF x = H.atomChoice NF (H.headOfAtom NF x) := by
  by_cases hx : x ∈ dartsOfFamily NF
  · obtain ⟨L, hL, hxL⟩ := hx
    exact ⟨(H.atomChoice_eq_of_mem hnf (by rw [H.atomChoice_eq_atom hnf hL hxL]; exact (H.tailOfAtom_mem_atom hnf hL hxL).1)).symm,
      (H.atomChoice_eq_of_mem hnf (by rw [H.atomChoice_eq_atom hnf hL hxL]; exact (H.headOfAtom_mem_atom hnf hL hxL).1)).symm⟩
  · have hht := H.headTailOfAtom_of_not_mem hx; simp [hht.1, hht.2]

/-- `hypermap.hl`:9447 `atom_choice_and_head_of_atom_tail_of_atom`. -/
theorem headTail_mem_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (x : α) :
    H.tailOfAtom NF x ∈ H.atomChoice NF x ∧ H.headOfAtom NF x ∈ H.atomChoice NF x :=
  ⟨(H.atomChoice_at_margin hnf x).1.symm ▸ H.atomChoice_self_mem hnf _,
   (H.atomChoice_at_margin hnf x).2.symm ▸ H.atomChoice_self_mem hnf _⟩

/-! ## Evaluating Quotient Maps via `atomChoice` (`hypermap.hl`:9459–9514) -/

/-- `hypermap.hl`:9459 `f_quotient_via_atom_choice`. -/
theorem fQuotient_via_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    H.faceMap (H.headOfAtom NF x) ∈ dartsOfFamily NF ∧
    H.faceMap (H.headOfAtom NF x) = H.tailOfAtom NF (H.faceMap (H.headOfAtom NF x)) ∧
    H.fQuotient NF (H.atomChoice NF x) = H.atomChoice NF (H.faceMap (H.headOfAtom NF x)) := by
  obtain ⟨L, hL, hxL⟩ := hx
  obtain ⟨hf1, -, hf3, -⟩ := H.faceMap_on_margin hnf hL hxL
  exact ⟨⟨L, hL, hf1⟩, hf3, by
    rw [H.atomChoice_eq_atom hnf hL hxL, H.fQuotient_atom hnf hL hxL,
      H.atomChoice_eq_atom hnf hL hf1]⟩

/-- `hypermap.hl`:9474 `n_quotient_via_atom_choice`. -/
theorem nQuotient_via_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    H.nodeMap (H.tailOfAtom NF x) ∈ dartsOfFamily NF ∧
    H.nodeMap (H.tailOfAtom NF x) = H.headOfAtom NF (H.nodeMap (H.tailOfAtom NF x)) ∧
    H.nQuotient NF (H.atomChoice NF x) = H.atomChoice NF (H.nodeMap (H.tailOfAtom NF x)) := by
  obtain ⟨L, hL, hxL⟩ := hx
  obtain ⟨L', hL', hm, heq⟩ := H.nodeMap_tail_eq_headOfAtom hnf hL hxL
  exact ⟨⟨L', hL', hm⟩, heq, by
    rw [H.atomChoice_eq_atom hnf hL hxL, H.nQuotient_atom hnf hL hL' hxL hm,
      H.atomChoice_eq_atom hnf hL' hm]⟩

/-- `hypermap.hl`:9489 `e_quotient_via_atom_choice`. -/
theorem eQuotientPerm_via_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    H.edgeMap (H.headOfAtom NF x) ∈ dartsOfFamily NF ∧
    H.edgeMap (H.headOfAtom NF x) = H.headOfAtom NF (H.edgeMap (H.headOfAtom NF x)) ∧
    ((H.fQuotientPerm hnf)⁻¹ * (H.nQuotientPerm hnf)⁻¹) (H.atomChoice NF x) =
      H.atomChoice NF (H.edgeMap (H.headOfAtom NF x)) := by
  obtain ⟨L, hL, hxL⟩ := hx
  have hheadL := (H.headTailOfAtom_mem_darts hnf hL hxL).1
  set w := H.nodeMap.symm (H.headOfAtom NF x)
  obtain ⟨P0, hP0, hm0, hteq0⟩ := H.nodeMap_symm_head_eq_tailOfAtom hnf hL hxL
  have e1 : H.nodeMap (H.tailOfAtom NF w) = H.headOfAtom NF x :=
    (congrArg H.nodeMap hteq0.symm).trans (Equiv.apply_symm_apply _ _)
  have hedge : H.edgeMap (H.headOfAtom NF x) = H.faceMap.symm w := by
    rw [H.inverse2_hypermap_maps.1, Equiv.Perm.mul_apply]; rfl
  have hzP : H.faceMap.symm w ∈ P0.darts := by
    have e := (H.faceMap_on_margin hnf hP0 hm0).2.1; rwa [← hteq0] at e
  have e2 : H.headOfAtom NF (H.faceMap.symm w) = H.faceMap.symm w := by
    have e := (H.faceMap_on_margin hnf hP0 hm0).2.2.2; rw [← hteq0] at e; exact e.symm
  have hninv : (H.nQuotientPerm hnf)⁻¹ (H.atomChoice NF x) = H.atomChoice NF w := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    rw [H.nQuotientPerm_apply, H.atomChoice_eq_atom hnf hP0 hm0,
      H.nQuotient_atom hnf hP0 hL hm0 (e1.symm ▸ hheadL), e1,
      ← H.atomChoice_eq_atom hnf hL hheadL, (H.atomChoice_at_margin hnf x).2]
  have hfinv : (H.fQuotientPerm hnf)⁻¹ (H.atomChoice NF w) = H.atomChoice NF (H.faceMap.symm w) := by
    refine (Equiv.symm_apply_eq _).mpr ?_
    rw [H.fQuotientPerm_apply, H.atomChoice_eq_atom hnf hP0 hzP, H.fQuotient_atom hnf hP0 hzP,
      e2, Equiv.apply_symm_apply, H.atomChoice_eq_atom hnf hP0 hm0]
  rw [hedge]
  exact ⟨⟨P0, hP0, hzP⟩, e2.symm, by rw [Equiv.Perm.mul_apply, hninv, hfinv]⟩

/-! ## Faces of the Quotient Hypermap (`hypermap.hl`:9685–9825) -/

/-- `hypermap.hl`:9688 `atoms_of_loop`. -/
def atomsOfLoop (H : Hypermap α) (L : Loop α) : Set (Set α) :=
  {a | ∃ x ∈ L.darts, a = H.atom L x}

/-- `hypermap.hl`:9690 `lemma_in_atoms_of_loop2`. -/
theorem atom_mem_atomsOfLoop (H : Hypermap α) (L : Loop α) (hx : x ∈ L.darts) :
    H.atom L x ∈ H.atomsOfLoop L := ⟨x, hx, rfl⟩

/-- `hypermap.hl`:9693 `lemma_atoms_of_loop_eq`. -/
theorem atomsOfLoop_inj (H : Hypermap α) {NF : Set (Loop α)} {L L' : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hL' : L' ∈ NF)
    (heq : H.atomsOfLoop L = H.atomsOfLoop L') : L = L' := by
  obtain ⟨-, x, -, hxL⟩ := hnf.1 L hL
  obtain ⟨y, hyL', hy⟩ := heq ▸ H.atom_mem_atomsOfLoop L hxL
  exact hnf.eq_of_mem_of_mem hL hL' (H.mem_darts_of_mem_atom hxL (hy ▸ H.atom_reflect L' y)) hyL'

/-- `hypermap.hl`:9715 `lemma_atoms_of_loop_is_face`. -/
theorem atomsOfLoop_eq_orbitMap_fQuotientPerm (H : Hypermap α) {NF : Set (Loop α)}
    {L : Loop α} (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.atomsOfLoop L = orbitMap (H.fQuotientPerm hnf) (H.atom L x) := by
  have stepA : ∀ m u v, u ∈ L.darts → v ∈ L.darts → v = (L.map ^ m) u →
      ∃ j : ℕ, H.atom L v = ((H.fQuotientPerm hnf) ^ j) (H.atom L u) := by
    intro m; induction m with
    | zero => intro u v _ _ huv; exact ⟨0, by simpa using congrArg (H.atom L) huv⟩
    | succ m ih =>
      intro u v hu hv huv
      have hvw : v = (L.map ^ m) (L.map u) := by rwa [pow_succ, Equiv.Perm.mul_apply] at huv
      obtain ⟨j, hj⟩ := ih (L.map u) v (L.map_mem hu) hv hvw
      by_cases hcase : L.map u = H.nodeMap.symm u
      · exact ⟨j, by rwa [(H.atom_eq_of_mem (H.map_mem_atom_of_eq_node_symm (H.atom_reflect L u) hcase)).symm] at hj⟩
      · have hhu := H.headOfAtom_eq hnf hL hu (H.atom_reflect L u) hcase
        have hfu : H.faceMap u = L.map u := by simpa [hhu] using (H.map_headOfAtom_eq_faceMap hnf hL hu).symm
        refine ⟨j + 1, ?_⟩
        rw [pow_succ, Equiv.Perm.mul_apply, H.fQuotientPerm_apply, H.fQuotient_atom hnf hL hu, hhu, hfu, ← hj]
  have stepB : ∀ m u, u ∈ L.darts → ∃ y ∈ L.darts,
      ((H.fQuotientPerm hnf) ^ m) (H.atom L u) = H.atom L y := by
    intro m; induction m with
    | zero => intro u hu; exact ⟨u, hu, by simp⟩
    | succ m ih =>
      intro u hu; obtain ⟨y, hy, hy'⟩ := ih u hu
      exact ⟨H.faceMap (H.headOfAtom NF y), (H.faceMap_on_margin hnf hL hy).1, by
        rw [pow_succ', Equiv.Perm.mul_apply, hy', H.fQuotientPerm_apply, H.fQuotient_atom hnf hL hy]⟩
  ext a; constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨n, -, hn⟩ := L.exists_pow_apply hx hy
    obtain ⟨j, hj⟩ := stepA n x y hx hy hn
    exact ⟨j, hj.symm⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨y, hy, hy'⟩ := stepB n x hx
    exact hy' ▸ H.atom_mem_atomsOfLoop L hy

/-- `hypermap.hl`:9783 `lemma_atoms_of_loop_finite`. -/
theorem atomsOfLoop_finite (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) : (H.atomsOfLoop L).Finite := by
  obtain ⟨-, x, -, hxL⟩ := hnf.1 L hL
  rw [H.atomsOfLoop_eq_orbitMap_fQuotientPerm hnf hL hxL]
  exact orbitMap_finite (H.quotientHypermap hnf).faceMap_permutes _

/-- `hypermap.hl`:9792 `lemmaQuotientFace`. -/
theorem faceSet_quotient (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) :
    (H.quotientHypermap hnf).faceSet = {a | ∃ L ∈ NF, a = H.atomsOfLoop L} := by
  ext a; constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨L, hL, x, hx, rfl⟩ := (H.atomsOfFamily_finite hnf).mem_toFinset.mp hb
    exact ⟨L, hL, (H.atomsOfLoop_eq_orbitMap_fQuotientPerm hnf hL hx).symm⟩
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨-, x, -, hxL⟩ := hnf.1 L hL
    exact ⟨H.atom L x, (H.atomsOfFamily_finite hnf).mem_toFinset.mpr (H.atom_mem_atomsOfFamily hL hxL),
      (H.atomsOfLoop_eq_orbitMap_fQuotientPerm hnf hL hxL).symm⟩

/-- `hypermap.hl`:9816 `lemmaQF`. -/
theorem face_quotient_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    (H.quotientHypermap hnf).face (H.atom L x) = H.atomsOfLoop L :=
  (H.atomsOfLoop_eq_orbitMap_fQuotientPerm hnf hL hx).symm

/-! ## Nodes of the Quotient Hypermap (`hypermap.hl`:9827–10000) -/

/-- `hypermap.hl`:9831 `lemma_node_sub_darts_of_family`. -/
theorem node_subset_dartsOfFamily (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    H.node x ⊆ dartsOfFamily NF := by
  rintro y ⟨n, rfl⟩; exact H.nodeMap_pow_mem_dartsOfFamily hnf hx n

/-- `hypermap.hl`:9839/9842 `lemma_in_node`/`lemma_in_node2`. -/
theorem mem_node_iff (H : Hypermap α) (x y : α) :
    y ∈ H.node x ↔ ∃ n : ℕ, y = (H.nodeMap ^ n) x :=
  ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩

/-- `hypermap.hl`:10005 `lemma_in_face`. -/
theorem pow_faceMap_mem_face (H : Hypermap α) (x : α) (n : ℕ) :
    (H.faceMap ^ n) x ∈ H.face x := pow_apply_mem_orbitMap _ _ _

theorem pow_nodeMap_mem_node (H : Hypermap α) (x : α) (n : ℕ) :
    (H.nodeMap ^ n) x ∈ H.node x := pow_apply_mem_orbitMap _ _ _

/-- `hypermap.hl`:9844 `lemma_atom_choice_sub_node`. -/
theorem atomChoice_subset_node (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (x : α) : H.atomChoice NF x ⊆ H.node x := by
  by_cases hx : x ∈ dartsOfFamily NF
  · obtain ⟨L, hL, hxL⟩ := hx
    rw [H.atomChoice_eq_atom hnf hL hxL]; exact H.atom_subset_node L x
  · rw [H.atomChoice_of_not_mem hx]; exact Set.singleton_subset_iff.mpr (mem_orbitMap_self _ _)

/-- `hypermap.hl`:9829 `support_node`. -/
noncomputable def supportNode (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (a : Set α) : Set α :=
  ⋃₀ ((H.quotientHypermap hnf).node a)

/-- `hypermap.hl`:9860 `lemma_support_QN`. -/
theorem supportNode_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    H.supportNode hnf (H.atomChoice NF x) = H.node x := by
  have hxa : H.atomChoice NF x ∈ (H.atomsOfFamily_finite hnf).toFinset :=
    (H.atomsOfFamily_finite hnf).mem_toFinset.mpr ((H.atomChoice_mem_atomsOfFamily_iff hnf x).mpr hx)
  have hpow_atom : ∀ k : ℕ, ∃ y' ∈ dartsOfFamily NF,
      ((H.nQuotientPerm hnf) ^ k) (H.atomChoice NF x) = H.atomChoice NF y' := fun k =>
    (H.atom_iff_eq_atomChoice hnf _).mp ((H.atomsOfFamily_finite hnf).mem_toFinset.mp
      ((H.quotientHypermap hnf).nodeMap_permutes.pow_apply_mem k hxa))
  ext y; constructor
  · rintro ⟨t, ⟨n, rfl⟩, hyt⟩
    suffices ∀ i : ℕ, ((H.nQuotientPerm hnf) ^ i) (H.atomChoice NF x) ⊆ H.node x from this n hyt
    intro i; induction i with
    | zero => simpa using H.atomChoice_subset_node hnf x
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨y', hy', heq⟩ := hpow_atom i
      rw [heq, H.nQuotientPerm_apply, (H.nQuotient_via_atomChoice hnf hy').2.2]
      have hy'x := H.node_eq_of_mem (ih (heq ▸ H.atomChoice_self_mem hnf y'))
      have hn1 := H.node_eq_of_mem (apply_mem_orbitMap H.nodeMap (H.tailOfAtom NF y'))
      have hn2 := H.node_eq_of_mem ((H.atomChoice_subset_node hnf y') (H.headTail_mem_atomChoice hnf y').1)
      rw [hy'x, hn2, hn1]; exact H.atomChoice_subset_node hnf _
  · intro hy; obtain ⟨i, rfl⟩ := (H.mem_node_iff x y).mp hy
    suffices ∀ i : ℕ, ∃ j : ℕ, (H.nodeMap ^ i) x ∈ ((H.nQuotientPerm hnf) ^ j) (H.atomChoice NF x) by
      obtain ⟨j, hj⟩ := this i; exact ⟨_, ⟨j, rfl⟩, hj⟩
    intro i; induction i with
    | zero => exact ⟨0, by simpa using H.atomChoice_self_mem hnf x⟩
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨y', hy', heq⟩ := hpow_atom k
      obtain ⟨L, hL, hy'L⟩ := hy'
      have hy'mem : (H.nodeMap ^ i) x ∈ H.atom L y' := by
        rwa [heq, H.atomChoice_eq_atom hnf hL hy'L] at hk
      by_cases hcase : (H.nodeMap ^ i) x = H.nodeMap.symm (L.invMap ((H.nodeMap ^ i) x))
      · refine ⟨k, ?_⟩
        have e1 : L.invMap ((H.nodeMap ^ i) x) = (H.nodeMap ^ (i + 1)) x := by
          have e := congrArg H.nodeMap hcase
          rw [Equiv.apply_symm_apply] at e
          rw [pow_succ', Equiv.Perm.mul_apply, e]
        rw [← e1, heq, H.atomChoice_eq_atom hnf hL hy'L]
        exact H.invMap_mem_atom_of_eq hy'mem hcase
      · refine ⟨k + 1, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, heq, H.nQuotientPerm_apply,
          (H.nQuotient_via_atomChoice hnf ⟨L, hL, hy'L⟩).2.2,
          H.tailOfAtom_eq hnf hL hy'L hy'mem hcase, ← Equiv.Perm.mul_apply, ← pow_succ']
        exact H.atomChoice_self_mem hnf _

/-- `hypermap.hl`:9944 `lemma_QuotientNode`. -/
theorem node_quotient_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    (H.quotientHypermap hnf).node (H.atomChoice NF x) =
      {a | ∃ y ∈ H.node x, a = H.atomChoice NF y} := by
  have hsub : (H.quotientHypermap hnf).node (H.atomChoice NF x) ⊆
      ↑((H.atomsOfFamily_finite hnf).toFinset) :=
    orbitMap_subset_of_permutesOn (H.quotientHypermap hnf).nodeMap_permutes
      ((H.atomsOfFamily_finite hnf).mem_toFinset.mpr ((H.atomChoice_mem_atomsOfFamily_iff hnf x).mpr hx))
  ext a; constructor
  · intro ha
    obtain ⟨y, -, rfl⟩ := (H.atom_iff_eq_atomChoice hnf a).mp
      ((H.atomsOfFamily_finite hnf).mem_toFinset.mp (hsub ha))
    exact ⟨y, H.supportNode_atomChoice hnf hx ▸ ⟨_, ha, H.atomChoice_self_mem hnf y⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, hyt⟩ := (H.supportNode_atomChoice hnf hx).symm ▸ hy
    obtain ⟨z, -, rfl⟩ := (H.atom_iff_eq_atomChoice hnf t).mp
      ((H.atomsOfFamily_finite hnf).mem_toFinset.mp (hsub ht))
    rwa [H.atomChoice_eq_of_mem hnf hyt]

/-- `hypermap.hl`:9980 `lemma_in_QN`. -/
theorem atomChoice_mem_node_quotient_iff (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) (y : α) :
    H.atomChoice NF y ∈ (H.quotientHypermap hnf).node (H.atomChoice NF x) ↔ y ∈ H.node x := by
  rw [H.node_quotient_atomChoice hnf hx]
  exact ⟨fun ⟨a, ha, heq⟩ => (H.node_eq_of_mem ha).symm ▸
      H.atomChoice_subset_node hnf a (heq ▸ H.atomChoice_self_mem hnf y),
    fun hy => ⟨y, hy, rfl⟩⟩

/-- `hypermap.hl`:9998 `lemma_in_node3`. -/
theorem mem_node_of_atomChoice_mem_node_quotient (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) {y : α}
    (h : H.atomChoice NF y ∈ (H.quotientHypermap hnf).node (H.atomChoice NF x)) :
    y ∈ H.node x :=
  (H.atomChoice_mem_node_quotient_iff hnf hx y).mp h

/-! ## Hypermap Isomorphism (`hypermap.hl`:9612–9684) -/

/-- `hypermap.hl`:9614 `iso`. -/
def Iso (H : Hypermap α) (G : Hypermap β) : Prop :=
  ∃ f : α → β, Set.BijOn f ↑H.darts ↑G.darts ∧
    ∀ x ∈ H.darts, G.edgeMap (f x) = f (H.edgeMap x) ∧
      G.nodeMap (f x) = f (H.nodeMap x) ∧ G.faceMap (f x) = f (H.faceMap x)

/-- `hypermap.hl`:9612 `I_BIJ`. -/
theorem Iso.refl (H : Hypermap α) : H.Iso H :=
  ⟨id, ⟨Set.mapsTo_id _, Set.injOn_id _, Set.surjOn_id _⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- `hypermap.hl`:9617 `iso_sym`. -/
theorem Iso.symm {H : Hypermap α} {G : Hypermap β} [Nonempty α] (h : H.Iso G) : G.Iso H := by
  classical
  obtain ⟨f, hbij, hmaps⟩ := h
  refine ⟨bijOnInvFun hbij, bijOnInvFun_bijOn hbij, fun y hy => ?_⟩
  have hgy := (bijOnInvFun_spec hbij hy).1
  have hfg := (bijOnInvFun_spec hbij hy).2
  obtain ⟨he, hn, hf⟩ := hmaps _ hgy
  rw [hfg] at he hn hf
  exact ⟨by rw [he, bijOnInvFun_apply hbij (H.edgeMap_permutes.apply_mem hgy)],
    by rw [hn, bijOnInvFun_apply hbij (H.nodeMap_permutes.apply_mem hgy)],
    by rw [hf, bijOnInvFun_apply hbij (H.faceMap_permutes.apply_mem hgy)]⟩

/-- `hypermap.hl`:9660 `iso_trans`. -/
theorem Iso.trans {H : Hypermap α} {G : Hypermap β} {W : Hypermap γ}
    (h1 : H.Iso G) (h2 : G.Iso W) : H.Iso W := by
  obtain ⟨f, hf, hmaps1⟩ := h1; obtain ⟨g, hg, hmaps2⟩ := h2
  refine ⟨g ∘ f, hg.comp hf, fun x hx => ?_⟩
  obtain ⟨he1, hn1, hf1⟩ := hmaps1 x hx
  obtain ⟨he2, hn2, hf2⟩ := hmaps2 (f x) (hf.mapsTo hx)
  exact ⟨by simp [he2, he1], by simp [hn2, hn1], by simp [hf2, hf1]⟩

/-- `hypermap.hl`:10233–10252 helper. -/
theorem symm_pow_mem_orbitMap' {p : Equiv.Perm α} {s : Finset α}
    (hp : PermutesOn p s) {x y : α} (hy : y ∈ orbitMap p x) (n : ℕ) :
    (p.symm ^ n) y ∈ orbitMap p x := by
  let _ := ‹DecidableEq α›
  have h3 : (p.symm ^ n) y ∈ orbitMap p.symm y := pow_apply_mem_orbitMap _ _ _
  rwa [hp.orbitMap_symm y, orbitMap_eq_of_mem hp hy] at h3

/-- `hypermap.hl`:10233 `lemma_inverse_in_face`. -/
theorem faceMap_symm_mem_face (H : Hypermap α) {x y : α} (hy : y ∈ H.face x) :
    H.faceMap.symm y ∈ H.face x := by
  have h := symm_pow_mem_orbitMap' H.faceMap_permutes hy 1; rwa [pow_one] at h

/-- Inverse face map preserves face membership. -/
theorem face_symm_mem {x z : α} (H : Hypermap α) (hz : z ∈ H.face x) :
    H.faceMap.symm z ∈ H.face x :=
  H.faceMap_symm_mem_face hz

end Hypermap

end Kepler.Text
