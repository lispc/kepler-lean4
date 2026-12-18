module

public import Kepler.Text.Hypermap.WalkupOrbits

@[expose] public section

/-!
# Planar Index Monotonicity and Euler Formula for Hypermaps

Euler characteristic and planarity invariance under walkup reductions ported
from Flyspeck `hypermap/hypermap.hl`:
* `planarIndex` change formulas for isolated, degenerate, and non-degenerate darts.
* Edge, node, face, and splitting-component counting under walkups.
* Non-positivity of the planar index (`planarIndex_le_zero`) and preservation
  of planarity under all three walkups (`planar_walkup`).
-/

namespace Kepler.Text

/-- `s \ {x}` 的基数（`hypermap.hl`:3919 `CARD_MINUS_ONE` 的 `Set.ncard` 版）。 -/
theorem ncard_diff_singleton_mem {α : Type*} {s : Set α} {x : α} (hx : x ∈ s) (hf : s.Finite) :
    (s \ {x}).ncard = s.ncard - 1 := by
  have h := Set.ncard_insert_of_notMem (a := x) (s := s \ {x}) (by simp) hf.sdiff
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at h
  omega

/-- `s \ {x, y}` 的基数（`hypermap.hl`:3932 `CARD_MINUS_DIFF_TWO_SET` 的 `Set.ncard` 版）。 -/
theorem ncard_diff_pair_mem {α : Type*} {s : Set α} {x y : α}
    (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) (hf : s.Finite) :
    (s \ {x, y}).ncard = s.ncard - 2 := by
  have _ := hf
  rw [Set.ncard_sdiff (Set.pair_subset hx hy) (Set.toFinite _), Set.ncard_pair hxy]

/-- 轨道是单点集则该点就是轨道的点（`hypermap.hl`:1044 `orbit_single_lemma` 的逆用）。 -/
theorem eq_of_orbit_eq_singleton {α : Type*} {f : Equiv.Perm α} {x y : α}
    (h : orbitMap f y = {x}) : y = x :=
  Set.mem_singleton_iff.mp (h ▸ mem_orbitMap_self f y)

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

private theorem ncard_pos_of_mem {β : Type*} {s : Set β} (hf : s.Finite) {a : β} (ha : a ∈ s) :
    1 ≤ s.ncard :=
  (Set.ncard_pos hf).mpr ⟨a, ha⟩

private theorem ncard_eq_of_sdiff_singleton {β : Type*} {s t : Set β} {a b : β}
    (hs : s.Finite) (ht : t.Finite) (ha : a ∈ s) (hb : b ∈ t) (h : s \ {a} = t \ {b}) :
    s.ncard = t.ncard := by
  have hcard := congrArg Set.ncard h
  rw [ncard_diff_singleton_mem ha hs, ncard_diff_singleton_mem hb ht] at hcard
  have := ncard_pos_of_mem hs ha
  have := ncard_pos_of_mem ht hb
  omega

private theorem ncard_succ_of_sdiff_pair {β : Type*} {s t : Set β} {a b c : β}
    (hs : s.Finite) (ht : t.Finite) (ha : a ∈ s) (hbc : b ≠ c) (hb : b ∈ t) (hc : c ∈ t)
    (h : s \ {a} = t \ {b, c}) :
    s.ncard + 1 = t.ncard := by
  have hcard := congrArg Set.ncard h
  rw [ncard_diff_singleton_mem ha hs, ncard_diff_pair_mem hbc hb hc ht] at hcard
  have := ncard_pos_of_mem hs ha
  have h2 : 2 ≤ t.ncard := by simpa [Set.ncard_pair hbc] using Set.ncard_le_ncard (Set.pair_subset hb hc) ht
  omega

private theorem singleton_not_mem_walkup_edgeSet (H : Hypermap α) (x : α) :
    ({x} : Set α) ∉ (H.edgeWalkup x).edgeSet := by
  rintro ⟨y, hy, hys⟩
  exact (Finset.mem_erase.mp hy).1 (eq_of_orbit_eq_singleton hys)

private theorem singleton_not_mem_walkup_combComponents (H : Hypermap α) (x : α) :
    ({x} : Set α) ∉ (H.edgeWalkup x).setOfComponents := by
  rintro ⟨y, hy, hys⟩
  have h1 : y ∈ (H.edgeWalkup x).combComponent y := (H.edgeWalkup x).mem_combComponent_self y
  rw [hys] at h1
  exact (Finset.mem_erase.mp hy).1 (Set.mem_singleton_iff.mp h1)

/-- `hypermap.hl`:3883 `component_at_isolated_dart`。 -/
theorem combComponent_eq_singleton_of_isolated (H : Hypermap α) (hx : H.IsolatedDart x) :
    H.combComponent x = {x} := by
  obtain ⟨he, hn, hf⟩ := hx
  ext y
  constructor
  · rintro ⟨p, n, hp0, hpn, hp⟩
    have key : ∀ i ≤ n, p i = x := by
      intro i
      induction i with
      | zero => intro _; exact hp0
      | succ k ih =>
        intro hkn
        have hk : p k = x := ih (Nat.le_of_succ_le hkn)
        rcases H.goOneStep_of_isPath hp hkn with h | h | h
        · rw [h, hk, he]
        · rw [h, hk, hn]
        · rw [h, hk, hf]
    rw [Set.mem_singleton_iff, ← hpn]
    exact key n le_rfl
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    exact H.mem_combComponent_self x

/-- `hypermap.hl`:3951 `NODE_NOT_EMPTY`（edge/face 版一并给出）。 -/
theorem one_le_edge_ncard (H : Hypermap α) (x : α) : 1 ≤ (H.edge x).ncard :=
  ncard_pos_of_mem (H.edge_finite x) (H.mem_edge_self x)

theorem one_le_node_ncard (H : Hypermap α) (x : α) : 1 ≤ (H.node x).ncard :=
  ncard_pos_of_mem (H.node_finite x) (H.mem_node_self x)

theorem one_le_face_ncard (H : Hypermap α) (x : α) : 1 ≤ (H.face x).ncard :=
  ncard_pos_of_mem (H.face_finite x) (H.mem_face_self x)

/-- `hypermap.hl`:3989 `WALKUP_EXCEPTION_COMPONENT`。 -/
theorem combComponent_walkup_singleton (H : Hypermap α) (x : α) :
    (H.edgeWalkup x).combComponent x = {x} :=
  (H.edgeWalkup x).combComponent_eq_singleton_of_isolated
    ⟨(H.edgeMap_walkup x x).1, (H.nodeMap_walkup x x).1, (H.faceMap_walkup x x).1⟩

/-- `hypermap.hl`:4003 `lemma_in_components`。 -/
theorem mem_darts_iff_combComponent_mem (H : Hypermap α) (x : α) :
    x ∈ H.darts ↔ H.combComponent x ∈ H.setOfComponents := by
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, h⟩
    exact (h ▸ H.combComponent_subset_darts hy) (H.mem_combComponent_self x)

/-- `hypermap.hl`:4019 `lemma_different_edges`。 -/
theorem edge_ne_of_not_mem (H : Hypermap α) (h : x ∉ H.edge y) : H.edge x ≠ H.edge y :=
  fun hcon => h (hcon ▸ H.mem_edge_self x)

/-- `hypermap.hl`:4029 `lemma_different_nodes`。 -/
theorem node_ne_of_not_mem (H : Hypermap α) (h : x ∉ H.node y) : H.node x ≠ H.node y :=
  fun hcon => h (hcon ▸ H.mem_node_self x)

/-- `hypermap.hl`:4039 `lemma_different_faces`。 -/
theorem face_ne_of_not_mem (H : Hypermap α) (h : x ∉ H.face y) : H.face x ≠ H.face y :=
  fun hcon => h (hcon ▸ H.mem_face_self x)

private theorem card_walkup_eq_succ_of_sdiff_singleton {β : Type*} {s t : Set β} {a : β}
    (hs : s.Finite) (ha : a ∈ s) (hat : a ∉ t) (h : s \ {a} = t \ {a}) :
    s.ncard = t.ncard + 1 := by
  have hcard := congrArg Set.ncard h
  rw [ncard_diff_singleton_mem ha hs, Set.sdiff_singleton_eq_self hat] at hcard
  have := ncard_pos_of_mem hs ha
  omega

/-- `hypermap.hl`:4053 `lemma_planar_index_on_walkup_at_isolated_dart`。 -/
theorem planarIndex_edgeWalkup_isolated (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hiso : H.IsolatedDart x) : H.planarIndex = (H.edgeWalkup x).planarIndex := by
  obtain ⟨he, hn, hf⟩ := hiso
  have he' : (H.edgeWalkup x).edgeMap x = x := (H.edgeMap_walkup x x).1
  have hn' : (H.edgeWalkup x).nodeMap x = x := (H.nodeMap_walkup x x).1
  have hf' : (H.edgeWalkup x).faceMap x = x := (H.faceMap_walkup x x).1
  have hX1 : H.numberOfEdges = (H.edgeWalkup x).numberOfEdges + 1 := by
    have hE1 : H.edge x = {x} := (orbitMap_singleton_iff H.edgeMap x).mpr he
    have hE2 : H.edge (H.nodeMap x) = {x} := by rw [hn]; exact hE1
    have hG2 : (H.edgeWalkup x).edge (H.nodeMap x) = {x} := by
      rw [hn]; exact (orbitMap_singleton_iff (H.edgeWalkup x).edgeMap x).mpr he'
    have hG3 : (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) = {x} := by
      have h3 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp he
      rw [h3]
      exact (orbitMap_singleton_iff (H.edgeWalkup x).edgeMap x).mpr he'
    have hdiff := H.edgeSet_walkup hx
    simp only [hE1, hE2, hG2, hG3, Set.pair_eq_singleton] at hdiff
    exact card_walkup_eq_succ_of_sdiff_singleton H.edgeSet_finite ⟨x, hx, hE1⟩
      (H.singleton_not_mem_walkup_edgeSet x) hdiff
  have hX2 : H.numberOfNodes = (H.edgeWalkup x).numberOfNodes + 1 := by
    have hE1 : H.node x = {x} := (orbitMap_singleton_iff H.nodeMap x).mpr hn
    have hG1 : (H.edgeWalkup x).node (H.nodeMap.symm x) = {x} := by
      rw [(Perm_apply_eq_self_iff_symm _ _).mp hn]
      exact (orbitMap_singleton_iff (H.edgeWalkup x).nodeMap x).mpr hn'
    have hdiff := H.nodeSet_walkup hx
    simp only [hE1, hG1] at hdiff
    refine card_walkup_eq_succ_of_sdiff_singleton H.nodeSet_finite ⟨x, hx, hE1⟩ ?_ hdiff
    rintro ⟨y, hy, hys⟩
    exact (Finset.mem_erase.mp hy).1 (eq_of_orbit_eq_singleton hys)
  have hX3 : H.numberOfFaces = (H.edgeWalkup x).numberOfFaces + 1 := by
    have hE1 : H.face x = {x} := (orbitMap_singleton_iff H.faceMap x).mpr hf
    have hG1 : (H.edgeWalkup x).face (H.faceMap.symm x) = {x} := by
      rw [(Perm_apply_eq_self_iff_symm _ _).mp hf]
      exact (orbitMap_singleton_iff (H.edgeWalkup x).faceMap x).mpr hf'
    have hdiff := H.faceSet_walkup hx
    simp only [hE1, hG1] at hdiff
    refine card_walkup_eq_succ_of_sdiff_singleton H.faceSet_finite ⟨x, hx, hE1⟩ ?_ hdiff
    rintro ⟨y, hy, hys⟩
    exact (Finset.mem_erase.mp hy).1 (eq_of_orbit_eq_singleton hys)
  have hX4 : H.numberOfComponents = (H.edgeWalkup x).numberOfComponents + 1 := by
    have hC1 : H.combComponent x = {x} := H.combComponent_eq_singleton_of_isolated ⟨he, hn, hf⟩
    have hC3 : (H.edgeWalkup x).combComponent (H.nodeMap x) = {x} := by
      rw [hn]; exact H.combComponent_walkup_singleton x
    have hC4 : (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x) = {x} := by
      have h3 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp he
      rw [h3]
      exact H.combComponent_walkup_singleton x
    have hdiff := H.setOfComponents_walkup hx
    simp only [hC1, hC3, hC4, Set.pair_eq_singleton] at hdiff
    exact card_walkup_eq_succ_of_sdiff_singleton H.setOfComponents_finite ⟨x, hx, hC1⟩
      (H.singleton_not_mem_walkup_combComponents x) hdiff
  have hX5 : H.darts.card = (H.edgeWalkup x).darts.card + 1 := by
    change H.darts.card = (H.darts.erase x).card + 1
    rw [Finset.card_erase_of_mem hx]
    have hpos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  unfold planarIndex
  rw [hX1, hX2, hX3, hX4, hX5]
  push_cast
  omega

/-- `hypermap.hl`:4228 `lemma_planar_index_on_walkup_at_edge_degenerate_dart`。 -/
theorem planarIndex_edgeWalkup_edge_degenerate (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hdeg : H.IsEdgeDegenerate x) : H.planarIndex = (H.edgeWalkup x).planarIndex := by
  obtain ⟨he, hn, hf⟩ := hdeg
  have hX1 : H.numberOfEdges = (H.edgeWalkup x).numberOfEdges + 1 := by
    have hE1 : H.edge x = {x} := (orbitMap_singleton_iff H.edgeMap x).mpr he
    have hG1 : (H.edgeWalkup x).edge x = {x} :=
      (orbitMap_singleton_iff (H.edgeWalkup x).edgeMap x).mpr (H.edgeMap_walkup x x).1
    have hEne1 : H.edge (H.nodeMap x) ≠ ({x} : Set α) := fun hcon =>
      hn (eq_of_orbit_eq_singleton hcon)
    have hG3 : (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) = {x} := by
      have h3 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp he
      rw [h3]
      exact hG1
    have hmem1 : ({x} : Set α) ∈ H.edgeSet := ⟨x, hx, hE1⟩
    have hmem2 : H.edge (H.nodeMap x) ∈ H.edgeSet := ⟨H.nodeMap x, H.nodeMap_apply_mem hx, rfl⟩
    have hGmem2 : (H.edgeWalkup x).edge (H.nodeMap x) ∈ (H.edgeWalkup x).edgeSet :=
      ⟨H.nodeMap x, (H.nodeMap_walkup_mem_darts hx hn).1, rfl⟩
    have hdiff := H.edgeSet_walkup hx
    rw [hE1, hG3] at hdiff
    have hncard := congrArg Set.ncard hdiff
    rw [ncard_diff_pair_mem hEne1.symm hmem1 hmem2 H.edgeSet_finite,
      show (H.edgeWalkup x).edgeSet \ {(H.edgeWalkup x).edge (H.nodeMap x), {x}} =
        ((H.edgeWalkup x).edgeSet \ {{x}}) \ {(H.edgeWalkup x).edge (H.nodeMap x)} from by
        ext u; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
      Set.sdiff_singleton_eq_self (H.singleton_not_mem_walkup_edgeSet x),
      ncard_diff_singleton_mem hGmem2 (H.edgeWalkup x).edgeSet_finite] at hncard
    have h2 : 2 ≤ H.edgeSet.ncard := by
      simpa [Set.ncard_pair hEne1.symm] using
        Set.ncard_le_ncard (Set.pair_subset hmem1 hmem2) H.edgeSet_finite
    have h1 := ncard_pos_of_mem (H.edgeWalkup x).edgeSet_finite hGmem2
    unfold numberOfEdges
    omega
  have hX2 : H.numberOfNodes = (H.edgeWalkup x).numberOfNodes :=
    ncard_eq_of_sdiff_singleton H.nodeSet_finite (H.edgeWalkup x).nodeSet_finite
      ⟨x, hx, rfl⟩ ⟨H.nodeMap.symm x, (H.nodeMap_walkup_mem_darts hx hn).2, rfl⟩
      (H.nodeSet_walkup hx)
  have hX4 : H.numberOfFaces = (H.edgeWalkup x).numberOfFaces :=
    ncard_eq_of_sdiff_singleton H.faceSet_finite (H.edgeWalkup x).faceSet_finite
      ⟨x, hx, rfl⟩ ⟨H.faceMap.symm x, (H.faceMap_walkup_mem_darts hx hf).2, rfl⟩
      (H.faceSet_walkup hx)
  have hX5 : H.numberOfComponents = (H.edgeWalkup x).numberOfComponents := by
    have hdiff := H.setOfComponents_walkup hx
    have hG3 : (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x) = {x} := by
      have h3 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp he
      rw [h3]
      exact H.combComponent_walkup_singleton x
    have hmem1 : H.combComponent x ∈ H.setOfComponents := ⟨x, hx, rfl⟩
    have hGmem2 : (H.edgeWalkup x).combComponent (H.nodeMap x) ∈
        (H.edgeWalkup x).setOfComponents :=
      ⟨H.nodeMap x, (H.nodeMap_walkup_mem_darts hx hn).1, rfl⟩
    rw [hG3] at hdiff
    have hncard := congrArg Set.ncard hdiff
    rw [ncard_diff_singleton_mem hmem1 H.setOfComponents_finite,
      show (H.edgeWalkup x).setOfComponents \
          {(H.edgeWalkup x).combComponent (H.nodeMap x), {x}} =
        ((H.edgeWalkup x).setOfComponents \ {{x}}) \
          {(H.edgeWalkup x).combComponent (H.nodeMap x)} from by
        ext u; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
      Set.sdiff_singleton_eq_self (H.singleton_not_mem_walkup_combComponents x),
      ncard_diff_singleton_mem hGmem2 (H.edgeWalkup x).setOfComponents_finite] at hncard
    have := ncard_pos_of_mem H.setOfComponents_finite hmem1
    have := ncard_pos_of_mem (H.edgeWalkup x).setOfComponents_finite hGmem2
    unfold numberOfComponents
    omega
  have hX6 : H.darts.card = (H.edgeWalkup x).darts.card + 1 := by
    change H.darts.card = (H.darts.erase x).card + 1
    rw [Finset.card_erase_of_mem hx]
    have hpos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  unfold planarIndex
  rw [hX1, hX2, hX4, hX5, hX6]
  push_cast
  omega

/-- `hypermap.hl`:4398 `lemma_planar_index_on_walkup_at_degenerate_dart`。 -/
theorem planarIndex_edgeWalkup_degenerate (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hdeg : H.DartDegenerate x) : H.planarIndex = (H.edgeWalkup x).planarIndex := by
  rw [H.dartDegenerate_iff] at hdeg
  rcases hdeg with hiso | hedeg | hndeg | hfdeg
  · exact H.planarIndex_edgeWalkup_isolated hx hiso
  · exact H.planarIndex_edgeWalkup_edge_degenerate hx hedeg
  · obtain ⟨he, hn, hf⟩ := hndeg
    have h1 := (H.shift).planarIndex_edgeWalkup_edge_degenerate hx ⟨hn, hf, he⟩
    have h3 : ((H.shift).edgeWalkup x).planarIndex = (H.nodeWalkup x).planarIndex := by
      change ((H.shift).edgeWalkup x).planarIndex =
        (((H.shift).edgeWalkup x).shift.shift).planarIndex
      rw [← ((H.shift).edgeWalkup x).shift.planarIndex_shift]
      exact ((H.shift).edgeWalkup x).planarIndex_shift
    have h4 : H.nodeWalkup x = H.edgeWalkup x :=
      H.degenerate_walkup_first_eq hx ((H.dartDegenerate_iff x).mpr (Or.inr (Or.inr (Or.inl ⟨he, hn, hf⟩))))
    rw [H.planarIndex_shift, h1, h3, h4]
  · obtain ⟨he, hn, hf⟩ := hfdeg
    have h1 := (H.shift.shift).planarIndex_edgeWalkup_edge_degenerate hx ⟨hf, he, hn⟩
    have h2 : H.planarIndex = (H.shift.shift).planarIndex :=
      H.planarIndex_shift.trans H.shift.planarIndex_shift
    have h3 : ((H.shift.shift).edgeWalkup x).planarIndex = (H.faceWalkup x).planarIndex :=
      ((H.shift.shift).edgeWalkup x).planarIndex_shift
    have h4 : H.faceWalkup x = H.edgeWalkup x :=
      H.degenerate_walkup_second_eq hx ((H.dartDegenerate_iff x).mpr (Or.inr (Or.inr (Or.inr ⟨he, hn, hf⟩))))
    rw [h2, h1, h3, h4]

/-- `hypermap.hl`:4432 `lemma_card_walkup_dart`。 -/
theorem card_walkup_dart (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.darts.card = (H.edgeWalkup x).darts.card + 1 := by
  change H.darts.card = (H.darts.erase x).card + 1
  rw [Finset.card_erase_of_mem hx]
  have hpos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- `hypermap.hl`:4440 `lemma_splitting_case_count_edges`。 -/
theorem splitting_case_count_edges (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hsplit : H.IsEdgeSplit x) : H.numberOfEdges + 1 = (H.edgeWalkup x).numberOfEdges := by
  obtain ⟨hnd, hnx⟩ := hsplit
  have hid : H.edge (H.nodeMap x) = H.edge x := (H.edge_eq_of_mem hnx).symm
  have hpart3 : (H.edgeWalkup x).edgeMap (H.edgeMap⁻¹ x) = H.faceMap⁻¹ x :=
    (H.edgeMap_walkup x x).2.2.1
      ⟨(Perm_apply_ne_self_iff_symm _ _).mp hnd.2.2,
        (Perm_apply_ne_self_iff_symm _ _).mp hnd.1⟩
  have hmem_f : H.faceMap⁻¹ x ∈ (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) := by
    have h1 := (H.edgeWalkup x).pow_edgeMap_mem_edge (H.edgeMap⁻¹ x) 1
    rwa [pow_one, hpart3] at h1
  have hid2 : (H.edgeWalkup x).edge (H.faceMap⁻¹ x) = (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) :=
    ((H.edgeWalkup x).edge_eq_of_mem hmem_f).symm
  have hne : (H.edgeWalkup x).edge (H.nodeMap x) ≠ (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) := by
    intro hcon
    apply (H.edge_split hx ⟨hnd, hnx⟩).1
    have h2 : H.faceMap⁻¹ x ∈ (H.edgeWalkup x).edge (H.faceMap⁻¹ x) :=
      (H.edgeWalkup x).mem_edge_self _
    rwa [hid2, ← hcon] at h2
  have hdiff := H.edgeSet_walkup hx
  rw [hid, Set.pair_eq_singleton] at hdiff
  exact ncard_succ_of_sdiff_pair H.edgeSet_finite (H.edgeWalkup x).edgeSet_finite
    ⟨x, hx, rfl⟩ hne
    ⟨H.nodeMap x, (H.nodeMap_walkup_mem_darts hx hnd.2.1).1, rfl⟩
    ⟨H.edgeMap⁻¹ x, (H.edgeMap_walkup_mem_darts hx hnd.1).2, rfl⟩ hdiff

/-- `hypermap.hl`:4491 `lemma_merge_case_count_edges`。 -/
theorem merge_case_count_edges (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hmerge : H.IsEdgeMerge x) : H.numberOfEdges = (H.edgeWalkup x).numberOfEdges + 1 := by
  obtain ⟨hnd, hnx⟩ := hmerge
  have hne : H.edge x ≠ H.edge (H.nodeMap x) := (H.edge_ne_of_not_mem hnx).symm
  have hinv : H.edgeMap⁻¹ x ∈ H.edge x := H.edgeMap_permutes.symm_apply_mem_orbitMap x
  have hme := H.edge_merge hx ⟨hnd, hnx⟩
  have hid : (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) = (H.edgeWalkup x).edge (H.nodeMap x) := by
    have h1 : H.edgeMap⁻¹ x ∈ ({x} ∪ (H.edgeWalkup x).edge (H.nodeMap x) : Set α) := by
      rw [hme]; exact Set.mem_union_left _ hinv
    rcases h1 with h2 | h2
    · exact absurd (Set.mem_singleton_iff.mp h2) ((Perm_apply_ne_self_iff_symm _ _).mp hnd.1)
    · exact ((H.edgeWalkup x).edge_eq_of_mem h2).symm
  have hdiff := H.edgeSet_walkup hx
  rw [hid, Set.pair_eq_singleton] at hdiff
  exact (ncard_succ_of_sdiff_pair (H.edgeWalkup x).edgeSet_finite H.edgeSet_finite
    ⟨H.nodeMap x, (H.nodeMap_walkup_mem_darts hx hnd.2.1).1, rfl⟩
    hne ⟨x, hx, rfl⟩ ⟨H.nodeMap x, H.nodeMap_apply_mem hx, rfl⟩ hdiff.symm).symm

/-- `hypermap.hl`:4540 `lemma_walkup_count_nodes`。 -/
theorem walkup_count_nodes (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hnd : H.DartNondegenerate x) : H.numberOfNodes = (H.edgeWalkup x).numberOfNodes :=
  ncard_eq_of_sdiff_singleton H.nodeSet_finite (H.edgeWalkup x).nodeSet_finite
    ⟨x, hx, rfl⟩ ⟨H.nodeMap.symm x, (H.nodeMap_walkup_mem_darts hx hnd.2.1).2, rfl⟩
    (H.nodeSet_walkup hx)

/-- `hypermap.hl`:4563 `lemma_walkup_count_faces`。 -/
theorem walkup_count_faces (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hnd : H.DartNondegenerate x) : H.numberOfFaces = (H.edgeWalkup x).numberOfFaces :=
  ncard_eq_of_sdiff_singleton H.faceSet_finite (H.edgeWalkup x).faceSet_finite
    ⟨x, hx, rfl⟩ ⟨H.faceMap.symm x, (H.faceMap_walkup_mem_darts hx hnd.2.2).2, rfl⟩
    (H.faceSet_walkup hx)

/-- `hypermap.hl`:4589 `lemma_walkup_count_splitting_components`。 -/
theorem walkup_count_splitting_components (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hnd : H.DartNondegenerate x)
    (hsplit : (H.edgeWalkup x).combComponent (H.nodeMap x) ≠
      (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x)) :
    H.numberOfComponents + 1 = (H.edgeWalkup x).numberOfComponents :=
  ncard_succ_of_sdiff_pair H.setOfComponents_finite (H.edgeWalkup x).setOfComponents_finite
    ⟨x, hx, rfl⟩ hsplit
    ⟨H.nodeMap x, (H.nodeMap_walkup_mem_darts hx hnd.2.1).1, rfl⟩
    ⟨H.edgeMap⁻¹ x, (H.edgeMap_walkup_mem_darts hx hnd.1).2, rfl⟩
    (H.setOfComponents_walkup hx)

/-- `hypermap.hl`:4616 `lemma_walkup_count_not_splitting_components`。 -/
theorem walkup_count_not_splitting_components (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hnd : H.DartNondegenerate x)
    (hnsplit : (H.edgeWalkup x).combComponent (H.nodeMap x) =
      (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x)) :
    H.numberOfComponents = (H.edgeWalkup x).numberOfComponents := by
  have hdiff := H.setOfComponents_walkup hx
  rw [hnsplit, Set.pair_eq_singleton] at hdiff
  exact ncard_eq_of_sdiff_singleton H.setOfComponents_finite (H.edgeWalkup x).setOfComponents_finite
    ⟨x, hx, rfl⟩ ⟨H.edgeMap⁻¹ x, (H.edgeMap_walkup_mem_darts hx hnd.1).2, rfl⟩ hdiff

/-- `hypermap.hl`:4639 `is_splitting_component`。 -/
def IsSplittingComponent (H : Hypermap α) (x : α) : Prop :=
  (H.edgeWalkup x).combComponent (H.nodeMap x) ≠ (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x)

/-- merge 情形下两个接缝组件相等（`hypermap.hl`:4641 证明中的 `J1`）。 -/
theorem merge_combComponent_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (hmerge : H.IsEdgeMerge x) :
    (H.edgeWalkup x).combComponent (H.nodeMap x) =
      (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x) := by
  obtain ⟨hnd, hnx⟩ := hmerge
  have hinv : H.edgeMap⁻¹ x ∈ H.edge x := H.edgeMap_permutes.symm_apply_mem_orbitMap x
  have h1 : H.edgeMap⁻¹ x ∈ ({x} ∪ (H.edgeWalkup x).edge (H.nodeMap x) : Set α) := by
    rw [H.edge_merge hx ⟨hnd, hnx⟩]; exact Set.mem_union_left _ hinv
  rcases h1 with h2 | h2
  · exact absurd (Set.mem_singleton_iff.mp h2) ((Perm_apply_ne_self_iff_symm _ _).mp hnd.1)
  · exact (H.edgeWalkup x).combComponent_eq_of_mem ((H.edgeWalkup x).edge_subset_component _ h2)

/-- `hypermap.hl`:4641 `lemma_planar_index_on_nondegenerate`。 -/
theorem planarIndex_edgeWalkup_nondegenerate (H : Hypermap α) {x : α}
    (hx : x ∈ H.darts) (hnd : H.DartNondegenerate x) :
    (H.IsEdgeSplit x ∧ ¬ H.IsSplittingComponent x →
      H.planarIndex + 2 = (H.edgeWalkup x).planarIndex) ∧
    (¬(H.IsEdgeSplit x ∧ ¬ H.IsSplittingComponent x) →
      H.planarIndex = (H.edgeWalkup x).planarIndex) := by
  have hN := H.walkup_count_nodes hx hnd
  have hF := H.walkup_count_faces hx hnd
  have hD := H.card_walkup_dart hx
  constructor
  · intro ⟨hsplit, hnsplit⟩
    have hE := H.splitting_case_count_edges hx hsplit
    have hC := H.walkup_count_not_splitting_components hx hnd (not_not.mp hnsplit)
    unfold planarIndex
    omega
  · intro h
    by_cases hsplit : H.IsEdgeSplit x
    · have hsc : H.IsSplittingComponent x := by
        by_contra hcon
        exact h ⟨hsplit, hcon⟩
      have hE := H.splitting_case_count_edges hx hsplit
      have hC := H.walkup_count_splitting_components hx hnd hsc
      unfold planarIndex
      omega
    · have hmerge : H.IsEdgeMerge x := ⟨hnd, fun hcon => hsplit ⟨hnd, hcon⟩⟩
      have hE := H.merge_case_count_edges hx hmerge
      have hC := H.walkup_count_not_splitting_components hx hnd
        (H.merge_combComponent_eq hx hmerge)
      unfold planarIndex
      omega

/-- `hypermap.hl`:4705 `lemma_desc_planar_index`。 -/
theorem planarIndex_le_edgeWalkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.planarIndex ≤ (H.edgeWalkup x).planarIndex := by
  rcases H.dartNondegenerate_or_dartDegenerate x with hnd | hdeg
  · obtain ⟨h1, h2⟩ := H.planarIndex_edgeWalkup_nondegenerate hx hnd
    by_cases h : H.IsEdgeSplit x ∧ ¬ H.IsSplittingComponent x
    · have := h1 h; omega
    · have := h2 h; omega
  · have := H.planarIndex_edgeWalkup_degenerate hx hdeg; omega

/-- `hypermap.hl`:4721 `lemmaBISHKQW`。 -/
theorem planarIndex_le_walkups (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.planarIndex ≤ (H.edgeWalkup x).planarIndex ∧
      H.planarIndex ≤ (H.nodeWalkup x).planarIndex ∧
        H.planarIndex ≤ (H.faceWalkup x).planarIndex := by
  refine ⟨H.planarIndex_le_edgeWalkup hx, ?_, ?_⟩
  · have h1 := (H.shift).planarIndex_le_edgeWalkup hx
    rw [← H.planarIndex_shift] at h1
    have h2 : ((H.shift).edgeWalkup x).planarIndex = (H.nodeWalkup x).planarIndex := by
      change ((H.shift).edgeWalkup x).planarIndex =
        (((H.shift).edgeWalkup x).shift.shift).planarIndex
      rw [← ((H.shift).edgeWalkup x).shift.planarIndex_shift]
      exact ((H.shift).edgeWalkup x).planarIndex_shift
    rwa [h2] at h1
  · have h1 := (H.shift.shift).planarIndex_le_edgeWalkup hx
    rw [← H.planarIndex_shift.trans H.shift.planarIndex_shift] at h1
    have h3 : ((H.shift.shift).edgeWalkup x).planarIndex = (H.faceWalkup x).planarIndex :=
      ((H.shift.shift).edgeWalkup x).planarIndex_shift
    rwa [h3] at h1

/-- `hypermap.hl`:4741 `lemmaFOAGLPA`（Euler 主定理：`planar_index ≤ 0`）。 -/
theorem planarIndex_le_zero (H : Hypermap α) : H.planarIndex ≤ 0 := by
  have key : ∀ n : ℕ, ∀ H : Hypermap α, H.darts.card ≤ n → H.planarIndex ≤ 0 := by
    intro n
    induction n with
    | zero =>
      intro H h
      exact (H.planarIndex_eq_zero_of_darts_card_eq_zero (by omega)).le
    | succ n ihn =>
      intro H h
      by_cases hd : H.darts = ∅
      · exact (H.planarIndex_eq_zero_of_darts_card_eq_zero (Finset.card_eq_zero.mpr hd)).le
      · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hd
        have h1 := H.planarIndex_le_edgeWalkup hx
        have h2 : (H.edgeWalkup x).planarIndex ≤ 0 := ihn _ (by
          change (H.darts.erase x).card ≤ n
          rw [Finset.card_erase_of_mem hx]
          omega)
        omega
  exact key H.darts.card H le_rfl

/-- `hypermap.hl`:4771 `lemmaSGCOSXK`。 -/
theorem planar_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) (hplanar : H.Planar) :
    (H.edgeWalkup x).Planar ∧ (H.nodeWalkup x).Planar ∧ (H.faceWalkup x).Planar := by
  rw [H.planar_iff_planarIndex_eq_zero] at hplanar
  obtain ⟨hE, hN, hF⟩ := H.planarIndex_le_walkups hx
  have h1 := (H.edgeWalkup x).planarIndex_le_zero
  have h2 := (H.nodeWalkup x).planarIndex_le_zero
  have h3 := (H.faceWalkup x).planarIndex_le_zero
  refine ⟨?_, ?_, ?_⟩ <;> rw [planar_iff_planarIndex_eq_zero] <;> omega

end Hypermap
end Kepler.Text
