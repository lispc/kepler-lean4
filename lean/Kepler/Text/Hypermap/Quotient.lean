module

public import Kepler.Text.Hypermap.Moebius

@[expose] public section

/-! ### Section: `Loops` (Part 2: Hypermap Loop & Atom Theory) -/
section
namespace Kepler.Text

namespace Hypermap

variable {α : Type*} [DecidableEq α]

theorem first_last_step_exclusive (H : Hypermap α) (L : Loop α) (p : ℕ → α) (k : ℕ)
    (hloop : Loop.IsLoopOf H L) (hinj : H.isInjContour p k) (hk : 2 ≤ k)
    (hp0 : p 0 ∈ L.darts) (hpk : p k ∈ L.darts)
    (hmid : ∀ i : ℕ, 0 < i → i < k → p i ∉ L.darts)
    (hmoeb : ∀ (q : ℕ → α) (m : ℕ), ¬ H.IsMoebiusContour q m) :
    (p 1 = H.nodeMap.symm (p 0) → p k ≠ H.faceMap (p (k - 1))) ∧
    (p 1 = H.faceMap (p 0) → p k ≠ H.nodeMap.symm (p (k - 1))) := by
  have hpw := ((H.isInjContour_iff p k).mp hinj).2
  constructor
  · intro h10 hkn
    have hG10 : p 0 = H.nodeMap (p 1) := (H.nodeMap_inverse_representation _ _).mpr h10
    have hG15 : L.pathOf (p k) 0 = p k := by simp [Loop.pathOf]
    have hG4 := (L.mem_darts_iff_mem_pathSupport hpk (p 0)).mp hp0
    have hG6 : ∀ i, 0 < i → i < k → p i ∉ Loop.pathSupport (L.pathOf (p k)) L.preCard :=
      fun i h1 h2 hm => hmid i h1 h2 ((L.mem_darts_iff_mem_pathSupport hpk _).mpr hm)
    obtain ⟨hG16, hclose⟩ := Loop.isInjContour_pathOf hloop hpk
    rw [hG15] at hclose
    rcases hclose with hA | hB
    · exact hG6 (k - 1) (by omega) (by omega)
        (H.faceMap.injective (hA.symm.trans hkn) ▸ Loop.mem_pathSupport.mpr ⟨L.preCard, le_rfl, rfl⟩)
    · have hG17 := (H.nodeMap_inverse_representation _ _).mpr hB
      have hG18 := H.isInjContour_shiftPath hinj 1 (by omega)
      have hG20 : shiftPath p 1 (k - 1) = L.pathOf (p k) 0 := by
        rw [hG15]; show p (1 + (k - 1)) = p k; rw [show 1 + (k - 1) = k by omega]
      have hdisj : ∀ j, 0 < j → j ≤ L.preCard → ∀ i ≤ k - 1, L.pathOf (p k) j ≠ shiftPath p 1 i := by
        intro j hj0 hjn i hik heq
        rcases eq_or_lt_of_le hik with rfl | hilt
        · exact ((H.isInjContour_iff _ _).mp hG16).2 j 0 hjn hj0 (heq.trans hG20).symm
        · exact hG6 (i + 1) (by omega) (by omega)
            (Loop.mem_pathSupport.mpr ⟨j, hjn, heq.trans (by show p (1 + i) = p (i + 1); congr 1; omega)⟩)
      obtain ⟨g, hg0, hgm, hginj, hg1, hg2⟩ := H.concatenate_two_contours hG18 hG16 hG20 hdisj
      obtain ⟨j, hjn, hjeq⟩ := Loop.mem_pathSupport.mp hG4
      have hG30 : j < L.preCard := lt_of_le_of_ne hjn fun h => by
        subst h
        exact hpw k 1 le_rfl (by omega) (H.nodeMap.injective ((hjeq.symm.trans hG17).symm.trans hG10)).symm
      exact hmoeb g (k - 1 + L.preCard)
        ⟨hginj, k - 1, k - 1 + j, by omega, Nat.le_add_right _ _, Nat.add_lt_add_left hG30 _,
          by rw [hg2 j hjn, hjeq, hG10]; exact congrArg H.nodeMap hg0.symm,
          by rw [hgm, hG17, hg1 (k - 1) le_rfl, hG20, hG15]⟩
  · intro h10 hkn
    have hG12 : p (k - 1) = H.nodeMap (p k) := hkn ▸ (Equiv.apply_symm_apply _ _).symm
    have hTP := L.map_mem hp0
    obtain ⟨hG16, hclose⟩ := Loop.isInjContour_pathOf hloop hTP
    have hF4 : L.pathOf (L.map (p 0)) L.preCard = p 0 := by
      have e1 : (L.map ^ (L.preCard + 1)) (p 0) = p 0 := by
        rw [← L.card_pos.2.2, L.pow_card_eq_one, Equiv.Perm.one_apply]
      rwa [pow_succ, Equiv.Perm.mul_apply] at e1
    have hG5 := (L.mem_darts_iff_mem_pathSupport hTP (p k)).mp hpk
    have hG6 : ∀ i, 0 < i → i < k → p i ∉ Loop.pathSupport (L.pathOf (L.map (p 0))) L.preCard :=
      fun i h1 h2 hm => hmid i h1 h2 ((L.mem_darts_iff_mem_pathSupport hTP _).mpr hm)
    rw [hF4] at hclose
    rcases hclose with hA | hB
    · exact hG6 1 (by omega) (by omega) (Loop.mem_pathSupport.mpr ⟨0, Nat.zero_le _, hA.trans h10.symm⟩)
    · have hG17 := (H.nodeMap_inverse_representation _ _).mpr hB
      have hdisj : ∀ j, 0 < j → j ≤ k - 1 → ∀ i ≤ L.preCard, p j ≠ L.pathOf (L.map (p 0)) i :=
        fun j hj0 hjk i hi heq => hG6 j hj0 (by omega) (Loop.mem_pathSupport.mpr ⟨i, hi, heq.symm⟩)
      obtain ⟨g, hg0, hgm, hginj, hg1, hg2⟩ :=
        H.concatenate_two_contours hG16 (H.isInjContour_mono hinj (by omega)) hF4 hdisj
      obtain ⟨j, hjn, hjeq⟩ := Loop.mem_pathSupport.mp hG5
      have hG29 : 0 < j := Nat.pos_of_ne_zero fun h => by
        subst h; exact hpw (k - 1) 0 (by omega) (by omega) ((hjeq ▸ hG12).trans hG17.symm).symm
      exact hmoeb g (L.preCard + (k - 1))
        ⟨hginj, j, L.preCard, hG29, hjn, Nat.lt_add_of_pos_right (by omega),
          by rw [hg1 _ le_rfl, hF4, hG17, hg0],
          by rw [hgm, hg1 j hjn, hjeq, hG12]⟩

/-! ## Face/Node Loop Lemmas and `lemmaICJHAOQ` (`hypermap.hl`:7465–7757) -/

theorem isInjContour_faceContour_of_injOrbit (H : Hypermap α) (x : α) {k : ℕ}
    (h : injOrbit H.faceMap x k) : H.isInjContour (H.faceContour x) k := by
  rw [H.isInjContour_iff]; rw [injOrbit_iff] at h
  exact ⟨H.isContour_faceContour x k, fun i j hi hj => (h i j hi hj).symm⟩

theorem isInjContour_faceContour (H : Hypermap α) (x : α) {k : ℕ}
    (hk : k < (H.face x).ncard) : H.isInjContour (H.faceContour x) k :=
  H.isInjContour_faceContour_of_injOrbit x (H.faceMap_permutes.injOrbit_of_lt_ncard hk)

theorem pow_card_face_apply_self (H : Hypermap α) (x : α) :
    (H.faceMap ^ (H.face x).ncard) x = x :=
  H.faceMap_permutes.pow_ncard_orbitMap_apply_self x

theorem isInjContour_nodeContour_of_injOrbit (H : Hypermap α) (x : α) {k : ℕ}
    (h : injOrbit H.nodeMap.symm x k) : H.isInjContour (H.nodeContour x) k := by
  rw [H.isInjContour_iff]; rw [injOrbit_iff] at h
  exact ⟨H.isContour_nodeContour x k, fun i j hi hj => (h i j hi hj).symm⟩

theorem isInjContour_nodeContour (H : Hypermap α) (x : α) {k : ℕ}
    (hk : k < (H.node x).ncard) : H.isInjContour (H.nodeContour x) k :=
  H.isInjContour_nodeContour_of_injOrbit x
    (H.nodeMap_permutes.symm.injOrbit_of_lt_ncard (PermutesOn.orbitMap_symm H.nodeMap_permutes x ▸ hk))

theorem pow_card_node_apply_self (H : Hypermap α) (x : α) :
    (H.nodeMap ^ (H.node x).ncard) x = x :=
  H.nodeMap_permutes.pow_ncard_orbitMap_apply_self x

theorem pow_card_node_symm_apply_self (H : Hypermap α) (x : α) :
    (H.nodeMap.symm ^ (H.node x).ncard) x = x :=
  ((pow_apply_iff_inv_pow_apply H.nodeMap (H.node x).ncard x x).mp (H.pow_card_node_apply_self x).symm).symm

theorem nodeContour_connection (H : Hypermap α) {x y : α} (hy : y ∈ H.node x) :
    ∃ k : ℕ, k < (H.node x).ncard ∧ H.nodeContour x 0 = x ∧ H.nodeContour x k = y ∧
      H.isInjContour (H.nodeContour x) k := by
  have horb : orbitMap H.nodeMap.symm x = H.node x := PermutesOn.orbitMap_symm H.nodeMap_permutes x
  obtain ⟨k, hk, hkeq⟩ := H.nodeMap_permutes.symm.exists_lt_ncard_pow_apply (horb.symm ▸ hy)
  have hk' : k < (H.node x).ncard := horb ▸ hk
  exact ⟨k, hk', H.nodeContour_zero x, hkeq.symm, H.isInjContour_nodeContour x hk'⟩

theorem exists_pow_nodeMap_symm_apply_of_mem_node (H : Hypermap α) {x y : α}
    (hy : y ∈ H.node x) :
    ∃ j : ℕ, j < (H.node x).ncard ∧ y = (H.nodeMap.symm ^ j) x := by
  obtain ⟨j, hj, -, hjk, -⟩ := H.nodeContour_connection hy
  exact ⟨j, hj, hjk.symm⟩

theorem not_exists_face_step_contour_meeting_node (H : Hypermap α) (L : Loop α)
    (hloop : Loop.IsLoopOf H L)
    (hmoeb : ∀ (q : ℕ → α) (m : ℕ), ¬ H.IsMoebiusContour q m) :
    ¬ ∃ (p : ℕ → α) (k : ℕ), 1 ≤ k ∧ H.isContour p k ∧ p 0 ∈ L.darts ∧
      (∀ i : ℕ, 0 < i → i ≤ k → p i ∉ L.darts) ∧
      p 1 = H.faceMap (p 0) ∧ H.node (p 0) ≠ H.node (p k) ∧
      ∃ y : α, y ∈ H.node (p k) ∧ y ∈ L.darts := by
  classical
  rintro ⟨p, k, hk1, hcont, hp0, hmid, h1f, hne, y, hy1, hy2⟩
  have hex : ∃ s : ℕ, s ≤ k ∧ p s ∈ H.node (p k) := ⟨k, le_rfl, mem_orbitMap_self _ _⟩
  set s := Nat.find hex
  obtain ⟨hsk, hps⟩ := Nat.find_spec hex
  have hmin : ∀ m < s, ¬ (m ≤ k ∧ p m ∈ H.node (p k)) := fun _ hm => Nat.find_min hex hm
  have hnodes : H.node (p k) = H.node (p s) := H.node_eq_of_mem hps
  have h0s : p 0 ≠ p s := fun hc => hne (hc ▸ hnodes.symm)
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => h0s (by rw [h])
  have hpsL : p s ∉ L.darts := hmid s hs0 hsk
  have hex2 : ∃ u : ℕ, u < (H.node (p s)).ncard ∧ H.nodeContour (p s) u ∈ L.darts := by
    obtain ⟨u, hu1, -, hu3, -⟩ := H.nodeContour_connection (hnodes ▸ hy1)
    exact ⟨u, hu1, hu3.symm ▸ hy2⟩
  set t := Nat.find hex2
  obtain ⟨ht1, ht2⟩ := Nat.find_spec hex2
  have hmin2 : ∀ m < t, ¬ (m < (H.node (p s)).ncard ∧ H.nodeContour (p s) m ∈ L.darts) :=
    fun _ hm => Nat.find_min hex2 hm
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => hpsL (by
    have ht2' : H.nodeContour (p s) t ∈ L.darts := ht2
    rwa [h, H.nodeContour_zero] at ht2')
  obtain ⟨w, d, hds, hw0, hwd, hwinj, hseg⟩ := H.exists_injContour_of_isContour (H.isContour_mono hcont hsk)
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => h0s (hw0 ▸ (h ▸ hwd))
  have hw0L : w 0 ∈ L.darts := hw0.symm ▸ hp0
  have hF27 : ∀ i, 0 < i → i ≤ d → w i ∉ L.darts := fun i hi0 hid hmem => by
    rcases eq_or_lt_of_le hid with rfl | h
    · exact hpsL (hwd ▸ hmem)
    · obtain ⟨j, hij, hjs, hwi, -⟩ := hseg i h
      exact hmid j (by omega) (by omega) (hwi ▸ hmem)
  have hF28 : w 1 = H.faceMap (w 0) := by
    have hstep1 := (H.isContour_iff w d).mp ((H.isInjContour_iff w d).mp hwinj).1 0 hd0
    rcases hloop (w 0) hw0L with hA | hB
    · have hp1 : p 1 = L.map (w 0) := by rw [h1f, ← hw0, hA]
      exact absurd (hp1 ▸ L.map_mem hw0L) (hmid 1 (by omega) hk1)
    · exact hstep1.resolve_right fun h1 => hF27 1 (by omega) (by omega) ((h1.trans hB.symm) ▸ L.map_mem hw0L)
  have hF29 : H.isInjContour (H.nodeContour (w d)) t := H.isInjContour_nodeContour _ (hwd.symm ▸ ht1)
  have hF30 : H.nodeContour (w d) 0 = w d := H.nodeContour_zero _
  have hdisj : ∀ j, 0 < j → j ≤ t → ∀ i ≤ d, H.nodeContour (w d) j ≠ w i := fun j hj0 hjt i hid heq => by
    rcases eq_or_lt_of_le hid with rfl | h
    · exact ((H.isInjContour_iff _ _).mp hF29).2 j 0 hjt hj0 (heq.trans hF30.symm).symm
    · obtain ⟨u, hiu, hus, hwi, -⟩ := hseg i h
      have hmem : p u ∈ H.node (p k) := by
        rw [← hwi, ← heq, hnodes, ← hwd]
        have h1 : H.nodeContour (w d) j ∈ orbitMap H.nodeMap.symm (w d) := pow_apply_mem_orbitMap _ _ _
        rwa [PermutesOn.orbitMap_symm H.nodeMap_permutes] at h1
      exact hmin u (by omega) ⟨by omega, hmem⟩
  obtain ⟨g, hg0, hgm, hginj, hg1, hg2⟩ := H.concatenate_two_contours hwinj hF29 hF30.symm hdisj
  have hM6 : ∀ i, 0 < i → i < d + t → g i ∉ L.darts := fun i hi0 hidt hmem => by
    rcases le_or_gt i d with hid | hid
    · exact hF27 i hi0 hid (hg1 i hid ▸ hmem)
    · obtain ⟨l, rfl⟩ : ∃ l, i = d + (l + 1) := ⟨i - d - 1, by omega⟩
      exact hmin2 (l + 1) (by omega) ⟨by omega, hwd ▸ (hg2 (l + 1) (by omega) ▸ hmem)⟩
  have hgdt : g (d + t) = H.nodeMap.symm (g (d + t - 1)) := by
    rw [hgm, show d + t - 1 = d + (t - 1) by omega, hg2 (t - 1) (by omega)]
    show (H.nodeMap.symm ^ t) (w d) = H.nodeMap.symm ((H.nodeMap.symm ^ (t - 1)) (w d))
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [pow_succ', Equiv.Perm.mul_apply]
  exact (H.first_last_step_exclusive L g (d + t) hloop hginj (by omega)
    (hg0.symm ▸ hw0L) (hgm.symm ▸ (hwd.symm ▸ ht2)) hM6 hmoeb).2
    (by rw [hg1 1 (by omega), hF28, hg0]) hgdt

/-! ## Atoms: Partitioning Loops (`hypermap.hl`:7758–8118) -/

variable {H : Hypermap α} {x y z : α} {β : Type*} [DecidableEq β] {γ : Type*} [DecidableEq γ]

def IsNodeGoing (H : Hypermap α) (L : Loop α) (x y : α) : Prop :=
  ∃ k : ℕ, y = (L.map ^ k) x ∧ ∀ i ≤ k, (L.map ^ i) x = (H.nodeMap.symm ^ i) x

def atom (H : Hypermap α) (L : Loop α) (x : α) : Set α :=
  {y | H.IsNodeGoing L x y ∨ H.IsNodeGoing L y x}

theorem atom_reflect (H : Hypermap α) (L : Loop α) (x : α) : x ∈ H.atom L x :=
  Or.inl ⟨0, rfl, fun i hi => by rw [Nat.le_zero.mp hi, pow_zero, pow_zero]⟩

theorem atom_sym (H : Hypermap α) {L : Loop α} {x y : α} (h : y ∈ H.atom L x) :
    x ∈ H.atom L y := h.symm

theorem IsNodeGoing.trans {L : Loop α} (h1 : H.IsNodeGoing L x y)
    (h2 : H.IsNodeGoing L y z) : H.IsNodeGoing L x z := by
  obtain ⟨m, hm1, hm2⟩ := h1; obtain ⟨k, hk1, hk2⟩ := h2
  refine ⟨k + m, by rw [pow_add, Equiv.Perm.mul_apply, ← hm1, hk1], fun i hi => ?_⟩
  rcases le_or_gt i m with him | him
  · exact hm2 i him
  · obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
    rw [Nat.add_comm m j, pow_add, Equiv.Perm.mul_apply, ← hm1, hk2 j (by omega),
      hm1, hm2 m le_rfl, ← Equiv.Perm.mul_apply, ← pow_add]

theorem IsNodeGoing.on_way {L : Loop α} (h1 : H.IsNodeGoing L x y)
    (h2 : H.IsNodeGoing L x z) : H.IsNodeGoing L y z ∨ H.IsNodeGoing L z y := by
  have step : ∀ {a b : α} {m k : ℕ}, m ≤ k → a = (L.map ^ m) x →
      (∀ i ≤ m, (L.map ^ i) x = (H.nodeMap.symm ^ i) x) → b = (L.map ^ k) x →
      (∀ i ≤ k, (L.map ^ i) x = (H.nodeMap.symm ^ i) x) → H.IsNodeGoing L a b := by
    intro a b m k hmk ha1 ha2 hb1 hb2
    obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
    refine ⟨d, by rwa [Nat.add_comm m d, pow_add, Equiv.Perm.mul_apply, ← ha1] at hb1, fun i hi => ?_⟩
    rw [ha1, ← Equiv.Perm.mul_apply, ← pow_add, hb2 (i + m) (by omega),
      ha2 m le_rfl, ← Equiv.Perm.mul_apply, ← pow_add]
  obtain ⟨m, hm1, hm2⟩ := h1; obtain ⟨k, hk1, hk2⟩ := h2
  rcases le_or_gt m k with hmk | hmk
  · exact Or.inl (step hmk hm1 hm2 hk1 hk2)
  · exact Or.inr (step hmk.le hk1 hk2 hm1 hm2)

theorem IsNodeGoing.second_on_way {L : Loop α} (h1 : H.IsNodeGoing L x z)
    (h2 : H.IsNodeGoing L y z) : H.IsNodeGoing L x y ∨ H.IsNodeGoing L y x := by
  have step : ∀ {a b : α} {m k : ℕ}, m ≤ k → z = (L.map ^ m) a →
      z = (L.map ^ k) b → (∀ i ≤ k, (L.map ^ i) b = (H.nodeMap.symm ^ i) b) →
      H.IsNodeGoing L b a := by
    intro a b m k hmk ha hb1 hb2
    obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
    refine ⟨d, ?_, fun i hi => hb2 i (by omega)⟩
    have e2 : (L.map ^ m) a = (L.map ^ m) ((L.map ^ d) b) := by
      have e := ha.symm.trans hb1; rwa [pow_add, Equiv.Perm.mul_apply] at e
    exact (L.map ^ m).injective e2
  obtain ⟨m, hm1, hm2⟩ := h1; obtain ⟨k, hk1, hk2⟩ := h2
  rcases le_or_gt m k with hmk | hmk
  · exact Or.inr (step hmk hm1 hk1 hk2)
  · exact Or.inl (step hmk.le hk1 hm1 hm2)

theorem atom_trans (H : Hypermap α) {L : Loop α} {x y z : α} (h1 : x ∈ H.atom L y)
    (h2 : y ∈ H.atom L z) : x ∈ H.atom L z := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h2.trans h1)
  · exact (h1.on_way h2).symm
  · exact (h1.second_on_way h2).symm
  · exact Or.inr (h1.trans h2)

theorem atom_subset_darts (H : Hypermap α) (L : Loop α) (hx : x ∈ L.darts) :
    H.atom L x ⊆ ↑L.darts := by
  rintro y (⟨k, rfl, -⟩ | ⟨k, hk, -⟩)
  · exact L.pow_map_mem hx k
  · by_cases hy : y ∈ L.darts
    · exact hy
    · exact (hk.trans (L.pow_fix_of_not_mem hy k).2) ▸ hx

theorem atom_eq_singleton_of_not_mem (H : Hypermap α) (L : Loop α)
    (hx : x ∉ L.darts) : H.atom L x = {x} := by
  ext y; simp only [Set.mem_singleton_iff]
  refine ⟨?_, fun h => h ▸ H.atom_reflect L x⟩
  rintro (⟨k, rfl, -⟩ | ⟨k, hk, -⟩)
  · exact (L.pow_fix_of_not_mem hx k).2
  · have h := congrArg (⇑(L.invMap ^ k)) hk
    rw [(L.pow_inverse_evaluation y k).2, (L.pow_fix_of_not_mem hx k).1] at h
    exact h.symm

theorem atom_subset_node (H : Hypermap α) (L : Loop α) (x : α) :
    H.atom L x ⊆ H.node x := by
  rintro y (⟨k, hk, hagree⟩ | ⟨k, hk, hagree⟩)
  · have h2 : y ∈ orbitMap H.nodeMap.symm x := ⟨k, (hk.trans (hagree k le_rfl)).symm⟩
    rwa [PermutesOn.orbitMap_symm H.nodeMap_permutes x] at h2
  · exact ⟨k, ((pow_apply_iff_inv_pow_apply H.nodeMap k x y).mpr (hk.trans (hagree k le_rfl))).symm⟩

theorem atom_finite (H : Hypermap α) (L : Loop α) (x : α) :
    (H.atom L x).Finite ∧ 1 ≤ (H.atom L x).ncard :=
  have hfin := (orbitMap_finite H.nodeMap_permutes x).subset (H.atom_subset_node L x)
  ⟨hfin, (Set.ncard_pos hfin).mpr ⟨x, H.atom_reflect L x⟩⟩

theorem atom_eq_of_mem (H : Hypermap α) {L : Loop α} {x y : α}
    (h : y ∈ H.atom L x) : H.atom L x = H.atom L y :=
  Set.ext fun _ => ⟨fun hz => H.atom_trans hz (H.atom_sym h), fun hz => H.atom_trans hz h⟩

theorem map_mem_atom_of_eq_node_symm (H : Hypermap α) {L : Loop α} {x y : α}
    (h : y ∈ H.atom L x) (hqn : L.map y = H.nodeMap.symm y) :
    L.map y ∈ H.atom L x := by
  rw [H.atom_eq_of_mem h]
  refine Or.inl ⟨1, by rw [pow_one], fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hqn]

theorem invMap_mem_atom_of_eq (H : Hypermap α) {L : Loop α} {x y : α}
    (h : y ∈ H.atom L x) (hqn : y = H.nodeMap.symm (L.invMap y)) :
    L.invMap y ∈ H.atom L x := by
  rw [H.atom_eq_of_mem h]
  refine Or.inr ⟨1, by rw [pow_one, (L.inverse_evaluation y).2], fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [pow_zero, pow_zero]
  · rw [pow_one, pow_one, (L.inverse_evaluation y).2]; exact hqn

theorem exists_border_of_atom (H : Hypermap α) (L : Loop α) (x : α)
    (hx : x ∈ L.darts)
    (hyz : ∃ y ∈ L.darts, ∃ z ∈ L.darts, H.node y ≠ H.node z) :
    ∃ h ∈ H.atom L x, ∃ t ∈ H.atom L x,
      L.map h ≠ H.nodeMap.symm h ∧ t ≠ H.nodeMap.symm (L.invMap t) := by
  have hne_all : (↑L.darts : Set α) ⊆ H.atom L x → False := fun hsub => by
    obtain ⟨y, hy, z, hz, hne⟩ := hyz
    exact hne ((H.node_eq_of_mem (H.atom_subset_node L x (hsub hy))).symm.trans
      (H.node_eq_of_mem (H.atom_subset_node L x (hsub hz))))
  have hexh : ∃ a ∈ H.atom L x, L.map a ≠ H.nodeMap.symm a := by
    by_contra hcon; push Not at hcon
    have hall : ∀ k, (L.map ^ k) x ∈ H.atom L x := fun k => by
      induction k with
      | zero => exact H.atom_reflect L x
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact H.map_mem_atom_of_eq_node_symm ih (hcon _ ih)
    exact hne_all fun y hy => by
      obtain ⟨k, -, rfl⟩ := L.exists_pow_apply hx hy; exact hall k
  have hext : ∃ a ∈ H.atom L x, a ≠ H.nodeMap.symm (L.invMap a) := by
    by_contra hcon; push Not at hcon
    have hall : ∀ k, (L.invMap ^ k) x ∈ H.atom L x := fun k => by
      induction k with
      | zero => exact H.atom_reflect L x
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact H.invMap_mem_atom_of_eq ih (hcon _ ih)
    exact hne_all fun y hy => by
      obtain ⟨k, -, rfl⟩ := L.exists_pow_apply hx hy
      have hperm : PermutesOn L.invMap L.darts := L.map_permutes.symm
      obtain ⟨j, hj⟩ := hperm.exists_pow_apply_eq_inv_pow k x
      rw [L.inverse_on_loop.1, hj]; exact hall j
  obtain ⟨h, hh, h1⟩ := hexh; obtain ⟨t, ht, h2⟩ := hext
  exact ⟨h, hh, t, ht, h1, h2⟩

/-! ## Normal Loop Families and Quotient Preliminaries (`hypermap.hl`:8120–8383) -/

def IsNormalFamily (H : Hypermap α) (NF : Set (Loop α)) : Prop :=
  (∀ L ∈ NF, Loop.IsLoopOf H L ∧ ∃ x ∈ H.darts, x ∈ L.darts) ∧
  (∀ L ∈ NF, ∃ y ∈ L.darts, ∃ z ∈ L.darts, H.node y ≠ H.node z) ∧
  (∀ L ∈ NF, ∀ L' ∈ NF, ∀ x : α, x ∈ L.darts → x ∈ L'.darts → L = L') ∧
  (∀ L ∈ NF, ∀ x y : α, x ∈ L.darts → y ∈ H.node x → ∃ L' ∈ NF, y ∈ L'.darts)

theorem darts_subset_darts_of_isNormalFamily (H : Hypermap α) {NF : Set (Loop α)}
    {L : Loop α} (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) : ↑L.darts ⊆ ↑H.darts :=
  let ⟨hloop, _, hxH, hxL⟩ := hnf.1 L hL
  Finset.coe_subset.mpr (Loop.darts_subset_of_isLoopOf hloop hxH hxL)

def atomsOfFamily (H : Hypermap α) (NF : Set (Loop α)) : Set (Set α) :=
  {a | ∃ L ∈ NF, ∃ x ∈ L.darts, a = H.atom L x}

def dartsOfFamily (NF : Set (Loop α)) : Set α := {x | ∃ L ∈ NF, x ∈ L.darts}

theorem mem_darts_of_mem_atom (H : Hypermap α) {L : Loop α} (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) : y ∈ L.darts :=
  Finset.mem_coe.mp (H.atom_subset_darts L hx hy)

theorem mem_darts_of_isNormalFamily (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) : x ∈ H.darts :=
  Finset.mem_coe.mp (H.darts_subset_darts_of_isNormalFamily hnf hL (Finset.mem_coe.mpr hx))

theorem mem_dartsOfFamily {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hL : L ∈ NF) (hx : x ∈ L.darts) : x ∈ dartsOfFamily NF := ⟨L, hL, hx⟩

theorem mem_dartsOfFamily_iff {NF : Set (Loop α)} {x : α} :
    x ∈ dartsOfFamily NF ↔ ∃ L ∈ NF, x ∈ L.darts := Iff.rfl

theorem dartsOfFamily_eq_sUnion_atomsOfFamily (H : Hypermap α) {NF : Set (Loop α)} :
    dartsOfFamily NF = ⋃₀ H.atomsOfFamily NF :=
  Set.ext fun y => ⟨fun ⟨L, hL, hy⟩ => ⟨H.atom L y, ⟨L, hL, y, hy, rfl⟩, H.atom_reflect L y⟩,
    fun ⟨_, ⟨L, hL, _, hx, hEq⟩, hy⟩ => ⟨L, hL, H.mem_darts_of_mem_atom hx (hEq ▸ hy)⟩⟩

theorem dartsOfFamily_subset_darts (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : dartsOfFamily NF ⊆ ↑H.darts :=
  fun _ ⟨_, hL, hy⟩ => H.mem_darts_of_isNormalFamily hnf hL hy

theorem dartsOfFamily_finite (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : (dartsOfFamily NF).Finite :=
  H.darts.finite_toSet.subset (H.dartsOfFamily_subset_darts hnf)

theorem nodeMap_pow_mem_dartsOfFamily (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) (n : ℕ) :
    (H.nodeMap ^ n) x ∈ dartsOfFamily NF := by
  induction n with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨L, hL, hik⟩ := ih
    exact hnf.2.2.2 L hL _ _ hik (apply_mem_orbitMap _ _)

theorem not_darts_subset_node_of_isNormalFamily (H : Hypermap α) {NF : Set (Loop α)}
    {L : Loop α} (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (x : α) :
    ¬ (↑L.darts : Set α) ⊆ H.node x := fun hsub => by
  obtain ⟨y, hy, z, hz, hne⟩ := hnf.2.1 L hL
  exact hne ((H.node_eq_of_mem (hsub hy)).symm.trans (H.node_eq_of_mem (hsub hz)))

theorem IsNormalFamily.eq_of_mem_of_mem {NF : Set (Loop α)} {L L' : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hL' : L' ∈ NF)
    (hx : x ∈ L.darts) (hx' : x ∈ L'.darts) : L = L' :=
  hnf.2.2.1 L hL L' hL' x hx hx'

noncomputable def atomChoice (H : Hypermap α) (NF : Set (Loop α)) (x : α) : Set α :=
  open Classical in
  if h : x ∈ dartsOfFamily NF then H.atom (Classical.choose h) x else {x}

theorem atomChoice_of_not_mem (H : Hypermap α) {NF : Set (Loop α)}
    (hx : x ∉ dartsOfFamily NF) : H.atomChoice NF x = {x} := by
  simp [atomChoice, hx]

theorem atomChoice_eq_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.atomChoice NF x = H.atom L x := by
  have hmem : x ∈ dartsOfFamily NF := ⟨L, hL, hx⟩
  simp only [atomChoice, hmem, ↓reduceDIte]
  obtain ⟨hL', hx'⟩ := Classical.choose_spec hmem
  rw [hnf.eq_of_mem_of_mem hL' hL hx' hx]

theorem atom_mem_atomsOfFamily (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hL : L ∈ NF) (hx : x ∈ L.darts) : H.atom L x ∈ H.atomsOfFamily NF :=
  ⟨L, hL, x, hx, rfl⟩

theorem atomsOfFamily_finite (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : (H.atomsOfFamily NF).Finite := by
  have himg : H.atomChoice NF '' dartsOfFamily NF = H.atomsOfFamily NF := by
    ext a
    exact ⟨fun ⟨_, ⟨L, hL, hyL⟩, h⟩ => h ▸ (H.atomChoice_eq_atom hnf hL hyL ▸ H.atom_mem_atomsOfFamily hL hyL),
      fun ⟨L, hL, y, hyL, h⟩ => ⟨y, mem_dartsOfFamily hL hyL, H.atomChoice_eq_atom hnf hL hyL |>.trans h.symm⟩⟩
  exact himg ▸ (H.dartsOfFamily_finite hnf).image _

theorem isNormalFamily_finite_and_card_le (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : NF.Finite ∧ NF.ncard ≤ H.darts.card := by
  classical
  set f : dartsOfFamily NF → Loop α := fun x => Classical.choose x.2
  have hf_spec : ∀ x : dartsOfFamily NF, f x ∈ NF ∧ (x : α) ∈ (f x).darts :=
    fun x => Classical.choose_spec x.2
  have hrange : Set.range f = NF := by
    ext L
    refine ⟨fun ⟨x, h⟩ => h ▸ (hf_spec x).1, fun hL => ?_⟩
    obtain ⟨-, y, _, hyL⟩ := hnf.1 L hL
    exact ⟨⟨y, L, hL, hyL⟩, hnf.eq_of_mem_of_mem (hf_spec ⟨y, L, hL, hyL⟩).1 hL (hf_spec ⟨y, L, hL, hyL⟩).2 hyL⟩
  have : Finite (dartsOfFamily NF) := Set.finite_coe_iff.mpr (H.dartsOfFamily_finite hnf)
  refine ⟨hrange ▸ Set.finite_range f, ?_⟩
  rw [← hrange]
  calc (Set.range f).ncard ≤ (Set.univ : Set (dartsOfFamily NF)).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = (dartsOfFamily NF).ncard := by rw [Set.ncard_univ, Nat.card_coe_set_eq]
    _ ≤ H.darts.card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (H.dartsOfFamily_subset_darts hnf) H.darts.finite_toSet

end Hypermap

end Kepler.Text
end

section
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
end
