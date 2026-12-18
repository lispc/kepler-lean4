module

public import Kepler.Text.Local.TameLp.Crttxat

@[expose] public section

/-!
# List Hypermaps (`hypermapOfList`) and `REVERSE`/`MAP` Transport

Combinatorial list-hypermap construction and transport lemmas ported from
Flyspeck `list_hypermap-compiled.hl`, `tame_defs2.hl`, `ELLLNYZ.hl`, and `tame_list.hl`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan Classical

/-! ## 1. `hypermapOfList` Construction (`list_hypermap-compiled.hl`:152–517) -/

section S1HypermapOfList
open Kepler.Assembly (listPairs listOfDarts findFaceDarts eList fList nList nextEl prevEl GoodList)
open Kepler.Graphs (fgraph)

theorem listPairs_nil_iff : listPairs ([] : List ℕ) = [] := by simp [listPairs]

theorem findFaceDarts_none {L : fgraph ℕ} {z : ℕ × ℕ}
    (hn : L.find? (fun l => decide (z ∈ listPairs l)) = none) :
    findFaceDarts L z = [] := by
  simp [findFaceDarts, hn, listPairs_nil_iff]

theorem findFaceDarts_some {L : fgraph ℕ} {z : ℕ × ℕ} {l' : List ℕ}
    (hs : L.find? (fun l => decide (z ∈ listPairs l)) = some l') :
    findFaceDarts L z = listPairs l' ∧ z ∈ listPairs l' ∧ l' ∈ L :=
  ⟨by simp [findFaceDarts, hs], by simpa using List.find?_some hs, List.mem_of_find?_eq_some hs⟩

/-! ### 1a. Generic `getD` and `idxOf` Layer -/

section GenericList
variable {α : Type*}

theorem getD_eq_getElem_of_lt {s : List α} {j : ℕ} (hj : j < s.length) (d : α) :
    s.getD j d = s[j]'hj := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem headD_eq_getD_zero (s : List α) (d : α) : s.headD d = s.getD 0 d := by
  cases s <;> rfl

theorem getD_next {s : List α} {j : ℕ} (hj1 : j + 1 < s.length) (d : α) :
    s.getD ((j + 1) % s.length) d = s.getD (j + 1) d := by
  rw [Nat.mod_eq_of_lt hj1]

theorem getD_prev {s : List α} {j : ℕ} (hj : j < s.length) (hj0 : j ≠ 0) (d : α) :
    s.getD ((j + s.length - 1) % s.length) d = s.getD (j - 1) d := by
  rw [show j + s.length - 1 = (j - 1) + s.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : j - 1 < s.length)]

theorem getD_wrap_next {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getD ((s.length - 1 + 1) % s.length) d = s.getD 0 d := by
  rw [show s.length - 1 + 1 = s.length by omega, Nat.mod_self]

theorem getD_wrap_prev {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getD ((0 + s.length - 1) % s.length) d = s.getD (s.length - 1) d := by
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : s.length - 1 < s.length)]

theorem getD_mem {s : List α} {j : ℕ} (d : α) : s.getD j d ∈ s ∨ s.getD j d = d := by
  by_cases hj : j < s.length
  · exact Or.inl (getD_eq_getElem_of_lt hj d ▸ List.getElem_mem hj)
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)])

theorem getLastD_eq_getElem_last {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getLastD d = s[s.length - 1]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl

theorem li_getD_congr_default {s : List α} {j : ℕ} (hj : j < s.length) {d d' : α} :
    s.getD j d = s.getD j d' := by
  rw [getD_eq_getElem_of_lt hj, getD_eq_getElem_of_lt hj]

theorem li_getLastD_getD {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getLastD d = s.getD (s.length - 1) d := by
  rw [getLastD_eq_getElem_last hpos, getD_eq_getElem_of_lt (by omega : s.length - 1 < s.length)]

theorem li_idxOf_of_lawful {α : Type*} {e f : BEq α}
    (he : @LawfulBEq α e) (hf : @LawfulBEq α f) (s : List α) (x : α) :
    @List.idxOf α e x s = @List.idxOf α f x s := by
  induction s generalizing x with
  | nil => rfl
  | cons b t ih =>
    rw [@List.idxOf_cons α b t x e, @List.idxOf_cons α b t x f]
    by_cases h : b = x
    · subst h
      rw [@beq_self_eq_true α e he.toReflBEq b, @beq_self_eq_true α f hf.toReflBEq b, ih]
    · have hb : ∀ (g : BEq α), @LawfulBEq α g → @BEq.beq α g b x = false := fun g hg =>
        Bool.eq_false_iff.mpr fun ht => h ((@beq_iff_eq α g hg).mp ht)
      rw [hb e he, hb f hf, ih]

theorem flatten_nodup_inj {β : Type*} {S : List (List β)}
    (hn : S.flatten.Nodup) {s₁ s₂ : List β} (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S)
    {d : β} (hd₁ : d ∈ s₁) (hd₂ : d ∈ s₂) : s₁ = s₂ := by
  induction S with
  | nil => cases h₁
  | cons s t ih =>
    rw [List.flatten_cons, List.nodup_append] at hn
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · rfl
    · exact absurd rfl (hn.2.2 d hd₁ d (List.mem_flatten.mpr ⟨s₂, h₂, hd₂⟩))
    · exact absurd rfl (hn.2.2 d hd₂ d (List.mem_flatten.mpr ⟨s₁, h₁, hd₁⟩))
    · exact ih hn.2.1 h₁ h₂

theorem flatten_nodup_mem {β : Type*} {S : List (List β)}
    (hn : S.flatten.Nodup) {s : List β} (hs : s ∈ S) : s.Nodup :=
  (List.nodup_flatten.mp hn).1 s hs

variable [BEq α] [LawfulBEq α]

theorem getElem_idxOf {s : List α} {x : α} (hx : x ∈ s) :
    s[s.idxOf x]'(List.idxOf_lt_length_iff.mpr hx) = x :=
  List.getElem_idxOf _

theorem idxOf_getElem {s : List α} (hn : s.Nodup) {i : ℕ} (hi : i < s.length) :
    s.idxOf s[i] = i :=
  hn.idxOf_getElem i hi

/-! ### 1b. `nextEl` and `prevEl` Layer -/

theorem nextEl_eq_getD {s : List α} {x : α} (hx : x ∈ s) :
    nextEl s x = s.getD ((s.idxOf x + 1) % s.length) x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hlt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  unfold nextEl
  by_cases he : s.idxOf x = s.length - 1
  · simp only [he, ↓reduceIte, getD_wrap_next hpos, headD_eq_getD_zero]
  · simp only [he, ↓reduceIte, getD_next (by omega : s.idxOf x + 1 < s.length)]

theorem nextEl_mem_of_mem {s : List α} {x : α} (hx : x ∈ s) : nextEl s x ∈ s := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  rw [nextEl_eq_getD hx, getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
  exact List.getElem_mem _

variable [DecidableEq α]

omit [BEq α] [LawfulBEq α] in
theorem prevEl_mem_of_mem {s : List α} {x : α} (hx : x ∈ s) : prevEl s x ∈ s := by
  unfold prevEl
  split
  · exact hx
  split
  · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    rcases getD_mem (s := s) (j := s.length - 1) (d := x) with h | h
    · simpa [List.getD_eq_getElem?_getD] using h
    · rw [List.getD_eq_getElem?_getD] at h; rw [h]; exact hx
  · rcases getD_mem (s := s) (d := x) with h | h
    · exact h
    · rw [h]; exact hx

theorem li_idxOf_congr (s : List α) (x : α) :
    @List.idxOf α (instBEqOfDecidableEq (α := α)) x s = List.idxOf x s :=
  li_idxOf_of_lawful inferInstance inferInstance s x

private theorem prevEl_eq_getD_aux {s : List α} {x : α} (hx : x ∈ s) :
    prevEl s x = s.getD ((s.idxOf x + s.length - 1) % s.length) x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hilt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  unfold prevEl
  simp only [hx, not_true_eq_false, ↓reduceIte, li_idxOf_congr]
  split
  · rename_i h0; rw [h0, getD_wrap_prev hpos]; exact li_getLastD_getD hpos x
  · rename_i hne; exact (getD_prev hilt hne x).symm

theorem prevEl_nextEl {s : List α} (hn : s.Nodup) {x : α} (hx : x ∈ s) :
    prevEl s (nextEl s x) = x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hilt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hnext_idx : s.idxOf (nextEl s x) = (s.idxOf x + 1) % s.length := by
    rw [nextEl_eq_getD hx, getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
    exact idxOf_getElem hn (Nat.mod_lt _ hpos)
  rw [prevEl_eq_getD_aux (nextEl_mem_of_mem hx), hnext_idx]
  have hmod : ((s.idxOf x + 1) % s.length + s.length - 1) % s.length = s.idxOf x := by
    rcases eq_or_lt_of_le (show s.idxOf x + 1 ≤ s.length by omega) with h | h
    · rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : s.length - 1 < s.length)]; omega
    · rw [Nat.mod_eq_of_lt h, show s.idxOf x + 1 + s.length - 1 = s.idxOf x + s.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
  rw [hmod, li_getD_congr_default hilt (d' := x), getD_eq_getElem_of_lt hilt, getElem_idxOf hx]

theorem nextEl_prevEl {s : List α} (hn : s.Nodup) {x : α} (hx : x ∈ s) :
    nextEl s (prevEl s x) = x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hilt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hy_idx : s.idxOf (prevEl s x) = (s.idxOf x + s.length - 1) % s.length := by
    rw [prevEl_eq_getD_aux hx, getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
    exact idxOf_getElem hn (Nat.mod_lt _ hpos)
  rw [nextEl_eq_getD (prevEl_mem_of_mem hx), hy_idx]
  have hmod : ((s.idxOf x + s.length - 1) % s.length + 1) % s.length = s.idxOf x := by
    rcases Nat.eq_zero_or_pos (s.idxOf x) with h0 | hp
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : s.length - 1 < s.length),
        show s.length - 1 + 1 = s.length by omega, Nat.mod_self]
    · rw [show s.idxOf x + s.length - 1 = (s.idxOf x - 1) + s.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : s.idxOf x - 1 < s.length),
        show s.idxOf x - 1 + 1 = s.idxOf x by omega, Nat.mod_eq_of_lt hilt]
  rw [hmod, li_getD_congr_default hilt (d' := x), getD_eq_getElem_of_lt hilt, getElem_idxOf hx]

end GenericList

/-! ### 1e. `findFaceDarts` Layer -/

theorem dart_in_face (L : fgraph ℕ) (d : ℕ × ℕ) :
    d ∈ findFaceDarts L d ↔ d ∈ listOfDarts L := by
  cases hval : L.find? (fun l => decide (d ∈ listPairs l)) with
  | none =>
    rw [findFaceDarts_none hval]
    refine ⟨by simp, fun hm => ?_⟩
    obtain ⟨_, hl, hdl⟩ := List.mem_flatten.mp hm
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact absurd (decide_eq_true hdl) (List.find?_eq_none.mp hval l' hl')
  | some l' =>
    obtain ⟨heq, hdl', hl'mem⟩ := findFaceDarts_some hval
    rw [heq]
    exact ⟨fun hm => List.mem_flatten.mpr ⟨listPairs l', List.mem_map.mpr ⟨l', hl'mem, rfl⟩, hm⟩,
      fun _ => hdl'⟩

theorem mem_darts_of_mem_findFace (L : fgraph ℕ) {y d : ℕ × ℕ}
    (h : y ∈ findFaceDarts L d) : y ∈ listOfDarts L := by
  cases hval : L.find? (fun l => decide (d ∈ listPairs l)) with
  | none => rw [findFaceDarts_none hval] at h; simp at h
  | some l' =>
    obtain ⟨heq, _, hl'mem⟩ := findFaceDarts_some hval
    exact List.mem_flatten.mpr ⟨listPairs l', List.mem_map.mpr ⟨l', hl'mem, rfl⟩, heq ▸ h⟩

theorem findFaceDarts_ex_of_self {L : fgraph ℕ} {z : ℕ × ℕ} (hz : z ∈ findFaceDarts L z) :
    ∃ l : List ℕ, l ∈ L ∧ findFaceDarts L z = listPairs l ∧ z ∈ listPairs l := by
  cases hval : L.find? (fun l => decide (z ∈ listPairs l)) with
  | none => rw [findFaceDarts_none hval] at hz; simp at hz
  | some l' =>
    obtain ⟨heq, hzl', hl'mem⟩ := findFaceDarts_some hval
    exact ⟨l', hl'mem, heq, hzl'⟩

theorem findFaceDarts_eq_of_mem {L : fgraph ℕ} (hn : (listOfDarts L).Nodup)
    {l : List ℕ} (hl : l ∈ L) {d : ℕ × ℕ} (hd : d ∈ listPairs l) :
    findFaceDarts L d = listPairs l := by
  cases hval : L.find? (fun l => decide (d ∈ listPairs l)) with
  | none => exact absurd (decide_eq_true hd) (List.find?_eq_none.mp hval l hl)
  | some l' =>
    obtain ⟨heq, hdl', hl'mem⟩ := findFaceDarts_some hval
    rw [heq]
    exact flatten_nodup_inj hn (List.mem_map.mpr ⟨l', hl'mem, rfl⟩)
      (List.mem_map.mpr ⟨l, hl, rfl⟩) hdl' hd

theorem findFaceDarts_congr_of_mem {L : fgraph ℕ} (hn : (listOfDarts L).Nodup)
    {z d : ℕ × ℕ} (hd : d ∈ listOfDarts L) (hz : z ∈ findFaceDarts L d) :
    findFaceDarts L z = findFaceDarts L d := by
  obtain ⟨l1, hl1, e1, hd1⟩ := findFaceDarts_ex_of_self ((dart_in_face L z).mpr (mem_darts_of_mem_findFace L hz))
  obtain ⟨l0, hl0, e0, _⟩ := findFaceDarts_ex_of_self ((dart_in_face L d).mpr hd)
  rw [e1, e0]
  exact flatten_nodup_inj hn (List.mem_map.mpr ⟨l1, hl1, rfl⟩)
    (List.mem_map.mpr ⟨l0, hl0, rfl⟩) hd1 (e0 ▸ hz)

theorem findFaceDarts_nodup {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) (d : ℕ × ℕ) :
    (findFaceDarts L d).Nodup := by
  cases hval : L.find? (fun l => decide (d ∈ listPairs l)) with
  | none => rw [findFaceDarts_none hval]; simp
  | some l' =>
    rw [(findFaceDarts_some hval).1]
    exact flatten_nodup_mem hn (List.mem_map.mpr ⟨l', List.mem_of_find?_eq_some hval, rfl⟩)

/-! ### 1f. `fList`, `nList`, and `eList` Layer -/

theorem findFace_fList {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : findFaceDarts L (fList L d) = findFaceDarts L d :=
  findFaceDarts_congr_of_mem hn hd (nextEl_mem_of_mem ((dart_in_face L d).mpr hd))

theorem fList_mem_darts {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : fList L d ∈ listOfDarts L := by
  have _ := hn
  exact mem_darts_of_mem_findFace L (nextEl_mem_of_mem ((dart_in_face L d).mpr hd))

theorem fList_prev_inverse {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : fList L (prevEl (findFaceDarts L d) d) = d := by
  have hdn := (dart_in_face L d).mpr hd
  show nextEl (findFaceDarts L (prevEl (findFaceDarts L d) d)) (prevEl (findFaceDarts L d) d) = d
  rw [findFaceDarts_congr_of_mem hn hd (prevEl_mem_of_mem hdn)]
  exact nextEl_prevEl (findFaceDarts_nodup hn d) hdn

theorem prev_fList_inverse {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : prevEl (findFaceDarts L (fList L d)) (fList L d) = d := by
  rw [findFace_fList hn hd]
  exact prevEl_nextEl (findFaceDarts_nodup hn d) ((dart_in_face L d).mpr hd)

theorem eList_inj {a b : ℕ × ℕ} (h : eList a = eList b) : a = b :=
  Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem bijOn_eList {L : fgraph ℕ} (hL : GoodList L) :
    Set.BijOn eList {d | d ∈ listOfDarts L} {d | d ∈ listOfDarts L} :=
  ⟨fun d hd => hL.2.2 d hd, fun _ _ _ _ heq => eList_inj heq, fun y hy => ⟨eList y, hL.2.2 y hy, rfl⟩⟩

theorem nList_fList {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : nList L (fList L d) = eList d :=
  congrArg eList (prev_fList_inverse hn hd)

theorem bijOn_fList {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) :
    Set.BijOn (fList L) {d | d ∈ listOfDarts L} {d | d ∈ listOfDarts L} :=
  ⟨fun _ hd => fList_mem_darts hn hd,
   fun a ha b hb heq => by
     rw [← prev_fList_inverse hn ha, ← prev_fList_inverse hn hb, heq],
   fun y hy => ⟨prevEl (findFaceDarts L y) y,
     mem_darts_of_mem_findFace L (prevEl_mem_of_mem ((dart_in_face L y).mpr hy)),
     fList_prev_inverse hn hy⟩⟩

theorem bijOn_nList {L : fgraph ℕ} (hL : GoodList L) :
    Set.BijOn (nList L) {d | d ∈ listOfDarts L} {d | d ∈ listOfDarts L} :=
  ⟨fun d hd => hL.2.2 _ (mem_darts_of_mem_findFace L (prevEl_mem_of_mem ((dart_in_face L d).mpr hd))),
   fun a ha b hb heq => by
     rw [← fList_prev_inverse hL.1 ha, ← fList_prev_inverse hL.1 hb, eList_inj heq],
   fun y hy => ⟨fList L (eList y), fList_mem_darts hL.1 (hL.2.2 y hy),
     by rw [nList_fList hL.1 (show eList y ∈ listOfDarts L from hL.2.2 y hy)]; cases y; rfl⟩⟩

/-! ### 1g. `hypermapOfList` Structure Construction -/

noncomputable def hypermapOfList (L : fgraph ℕ) (hL : GoodList L) : Hypermap (ℕ × ℕ) :=
  have hN : (listOfDarts L).Nodup := hL.1
  have hsd : ((listOfDarts L).toFinset : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L} :=
    Set.ext fun _ => List.mem_toFinset
  have hbe' := bijOn_res hsd (bijOn_eList hL)
  have hbn' := bijOn_res hsd (bijOn_nList hL)
  have hbf' := bijOn_res hsd (bijOn_fList hN)
  { darts := (listOfDarts L).toFinset
    edgeMap := extendPerm (listOfDarts L).toFinset eList hbe'
    nodeMap := extendPerm (listOfDarts L).toFinset (nList L) hbn'
    faceMap := extendPerm (listOfDarts L).toFinset (fList L) hbf'
    edgeMap_permutes := extendPerm_permutes
    nodeMap_permutes := extendPerm_permutes
    faceMap_permutes := extendPerm_permutes
    comp_eq_one := Equiv.Perm.ext fun d => by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases hd : d ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ))
      · have hd' : d ∈ listOfDarts L := List.mem_toFinset.mp hd
        have hfd : fList L d ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ)) :=
          List.mem_toFinset.mpr (fList_mem_darts hN hd')
        have hnd : nList L (fList L d) ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ)) :=
          List.mem_toFinset.mpr (nList_fList hN hd' ▸ hL.2.2 d hd')
        rw [apply_extendPerm_of_mem hd, apply_extendPerm_of_mem hfd, apply_extendPerm_of_mem hnd,
          nList_fList hN hd']; cases d; rfl
      · rw [extendPerm_permutes d hd, extendPerm_permutes d hd, extendPerm_permutes d hd] }

theorem darts_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) :
    (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L} :=
  Set.ext fun _ => List.mem_toFinset

theorem edgeMap_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ (hypermapOfList L hL).darts) : (hypermapOfList L hL).edgeMap d = eList d := by
  dsimp only [hypermapOfList]; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem nodeMap_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ (hypermapOfList L hL).darts) : (hypermapOfList L hL).nodeMap d = nList L d := by
  dsimp only [hypermapOfList]; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem faceMap_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ (hypermapOfList L hL).darts) : (hypermapOfList L hL).faceMap d = fList L d := by
  dsimp only [hypermapOfList]; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

end S1HypermapOfList

open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs (fgraph)

/-! ### 1i. `GoodGraphV4` and `GoodListNodes` Definitions (`tame_defs2.hl`:31–80) -/

def listOfElements (L : fgraph ℕ) : List ℕ := L.flatten.eraseDups

def elementsOfList (L : fgraph ℕ) : Set ℕ := {x | x ∈ listOfElements L}

def nodesOfListSet (L : fgraph ℕ) : Set (Set (ℕ × ℕ)) :=
  (fun x : ℕ => {d | d ∈ listOfDarts L ∧ d.1 = x}) '' {x | x ∈ listOfElements L}

def GoodListNodesTl (L : fgraph ℕ) (hL : GoodList L) : Prop :=
  (hypermapOfList L hL).nodeSet = nodesOfListSet L

/-! ## 2. List Rotation, Reversal, and Map Transport (`ELLLNYZ.hl` & `tame_list.hl`) -/

section LA7ReverseMap
open Kepler.Assembly (listPairs listOfDarts findFaceDarts eList fList nList nextEl prevEl GoodList)
open scoped List
open Kepler.Graphs (fgraph)

variable {α : Type*}

def la7RotOne {α : Type*} (l : List α) : List α := l.rotate 1

theorem la7_eList_involutory (d : ℕ × ℕ) : eList (eList d) = d := by cases d; rfl

theorem la7_nodup_map_on {α β : Type*} {f : α → β} {l : List α}
    (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) (hn : l.Nodup) : (l.map f).Nodup :=
  hn.map_on hinj

theorem la7_mem_rotOne {α : Type*} {l : List α} {z : α} : z ∈ la7RotOne l ↔ z ∈ l :=
  List.mem_rotate

theorem la7_length_rotOne {α : Type*} (l : List α) : (la7RotOne l).length = l.length :=
  List.length_rotate l 1

theorem la7_getElem_rotOne {l : List α} {i : ℕ} (hi : i < l.length) :
    (la7RotOne l)[i]'(Nat.lt_of_lt_of_eq hi (la7_length_rotOne l).symm)
      = l[(i + 1) % l.length]'(Nat.mod_lt (i + 1) (by omega)) :=
  List.getElem_rotate l 1 i _

theorem la7_length_listPairs {α : Type*} (l : List α) : (listPairs l).length = l.length := by
  simp [listPairs]; omega

theorem la7_listPairs_reverse (l : List α) :
    listPairs l.reverse = la7RotOne (((listPairs l).map (fun d : α × α => (d.2, d.1))).reverse) := by
  have hzlp : (l.zip (l.drop 1 ++ l.take 1)).length = l.length := la7_length_listPairs l
  have hlen : (listPairs l.reverse).length =
      (la7RotOne (((listPairs l).map (fun d : α × α => (d.2, d.1))).reverse)).length := by
    simp [la7_length_rotOne, la7_length_listPairs]
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have hilt : i < l.length := by rw [la7_length_listPairs, List.length_reverse] at hi1; exact hi1
  rcases Nat.lt_or_ge i (l.length - 1) with hA | hB
  · have hA1 : i < (l.reverse.drop 1).length := by rw [List.length_drop, List.length_reverse]; omega
    have hA2 : l.length - 1 - (i + 1) < (l.drop 1).length := by rw [List.length_drop]; omega
    simp only [listPairs, la7RotOne, hzlp, List.getElem_zip, List.getElem_rotate,
      Nat.mod_eq_of_lt (by omega : i + 1 < l.length), List.getElem_append_left hA1,
      List.getElem_append_left hA2, List.getElem_drop, Nat.add_comm 1 i,
      Nat.add_comm 1 (l.length - 1 - (i + 1)), List.getElem_reverse, List.length_reverse,
      List.length_map, List.getElem_map, show l.length - 1 - i = l.length - 1 - (i + 1) + 1 by omega]
  · obtain rfl : i = l.length - 1 := by omega
    have hB1 : (l.reverse.drop 1).length ≤ l.length - 1 := by rw [List.length_drop, List.length_reverse]
    have hB2 : (l.drop 1).length ≤ l.length - 1 := by rw [List.length_drop]
    simp only [listPairs, la7RotOne, hzlp, List.getElem_zip, List.getElem_rotate,
      show (l.length - 1 + 1) % l.length = 0 by rw [show l.length - 1 + 1 = l.length by omega, Nat.mod_self],
      List.getElem_append_right hB1, List.getElem_append_right hB2,
      show l.length - 1 - (l.reverse.drop 1).length = 0 by rw [List.length_drop, List.length_reverse]; omega,
      show l.length - 1 - (l.drop 1).length = 0 by rw [List.length_drop]; omega,
      Nat.sub_self, List.getElem_reverse, Nat.sub_zero, List.length_reverse, List.length_map,
      List.getElem_take, List.getElem_map]

theorem la7_mem_listPairs_reverse {l : List α} {d : α × α} :
    d ∈ listPairs l.reverse ↔ (d.2, d.1) ∈ listPairs l := by
  rw [la7_listPairs_reverse, la7_mem_rotOne, List.mem_reverse, List.mem_map]
  exact ⟨fun ⟨_, hc, hcd⟩ => hcd ▸ hc, fun h => ⟨(d.2, d.1), h, rfl⟩⟩

variable [BEq α] [LawfulBEq α]

theorem la7_idxOf_rotOne {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    (la7RotOne l).idxOf x = (l.idxOf x + l.length - 1) % l.length := by
  cases l with
  | nil => cases hx
  | cons y t =>
    have hyt : la7RotOne (y :: t) = t ++ [y] := by
      show (y :: t).rotate 1 = t ++ [y]; rw [List.rotate_cons_succ, List.rotate_zero]
    have hnd : y ∉ t := (List.nodup_cons.mp hn).1
    rw [hyt]
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [List.idxOf_append_of_notMem hnd, List.idxOf_cons_self, List.idxOf_cons_self,
        List.length_cons, Nat.zero_add, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega), Nat.add_zero]
    · have hyx : y ≠ x := fun hc => hnd (hc ▸ hxt)
      have hlt : t.idxOf x < t.length := List.idxOf_lt_length_iff.mpr hxt
      rw [List.idxOf_append_of_mem hxt, List.idxOf_cons_ne t hyx, List.length_cons,
        show t.idxOf x + 1 + (t.length + 1) - 1 = t.idxOf x + (t.length + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem la7_idxOf_rotOne_shift {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    ((la7RotOne l).idxOf x + 1) % l.length = l.idxOf x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  rw [la7_idxOf_rotOne hn hx]
  rcases Nat.eq_zero_or_pos (l.idxOf x) with h0 | hp
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : l.length - 1 < l.length),
      show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
  · rw [show l.idxOf x + l.length - 1 = (l.idxOf x - 1) + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : l.idxOf x - 1 < l.length),
      show l.idxOf x - 1 + 1 = l.idxOf x by omega, Nat.mod_eq_of_lt hilt]

theorem la7_idxOf_map {β : Type*} [BEq β] [LawfulBEq β] {f : α → β}
    {l : List α} (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {d : α} (hd : d ∈ l) :
    (l.map f).idxOf (f d) = l.idxOf d := by
  induction l with
  | nil => cases hd
  | cons a t ih =>
    rw [List.map_cons]
    by_cases hfa : f a = f d
    · have hda : a = d := hinj a List.mem_cons_self d hd hfa
      rw [hda, List.idxOf_cons_self, List.idxOf_cons_self]
    · have had : a ≠ d := fun hc => hfa (hc ▸ rfl)
      have hdt : d ∈ t := (List.mem_cons.mp hd).resolve_left had.symm
      rw [List.idxOf_cons_ne (l := t.map f) hfa, List.idxOf_cons_ne t had]
      exact congrArg Nat.succ (ih (fun u hu v hv => hinj u (List.mem_cons_of_mem _ hu)
        v (List.mem_cons_of_mem _ hv)) hdt)

theorem la7_idxOf_reverse {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    l.reverse.idxOf x = l.length - (l.idxOf x + 1) := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    have hnd := (List.nodup_cons.mp hn).1
    rw [List.reverse_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [List.idxOf_append_of_notMem (List.mem_reverse.not.mpr hnd), List.idxOf_cons_self,
        List.length_reverse, List.idxOf_cons_self, List.length_cons]; omega
    · have hax : a ≠ x := fun hc => hnd (hc ▸ hxt)
      rw [List.idxOf_append_of_mem (List.mem_reverse.mpr hxt), ih (List.nodup_cons.mp hn).2 hxt,
        List.idxOf_cons_ne t hax, List.length_cons]; omega

private theorem nextEl_of_notMem {s : List α} {x : α} (hx : x ∉ s) : nextEl s x = x := by
  unfold nextEl
  cases s with
  | nil => rfl
  | cons a t =>
    have hidx : (a :: t).idxOf x = (a :: t).length := List.idxOf_eq_length_iff.mpr hx
    simp [hidx, List.getD_eq_getElem?_getD]

theorem la7_nextEl_rotOne {l : List α} (hn : l.Nodup) :
    ∀ x, nextEl (la7RotOne l) x = nextEl l x := fun x => by
  by_cases hx : x ∈ l
  · have hpos : 0 < l.length := List.length_pos_of_mem hx
    have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
    rw [nextEl_eq_getD (la7_mem_rotOne.mpr hx), nextEl_eq_getD hx, la7_length_rotOne,
      la7_idxOf_rotOne_shift hn hx, getD_eq_getElem_of_lt (la7_length_rotOne l ▸ hilt),
      la7_getElem_rotOne hilt, getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
  · exact (nextEl_of_notMem (mt la7_mem_rotOne.mp hx)).trans (nextEl_of_notMem hx).symm

theorem la7_nextEl_map {β : Type*} [BEq β] [LawfulBEq β] {f : α → β}
    {l : List α} (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {d : α} (hd : d ∈ l) :
    nextEl (l.map f) (f d) = f (nextEl l d) := by
  have hpos : 0 < l.length := List.length_pos_of_mem hd
  have hj : (l.idxOf d + 1) % l.length < l.length := Nat.mod_lt _ hpos
  rw [nextEl_eq_getD (List.mem_map_of_mem hd), la7_idxOf_map hinj hd, List.length_map,
    nextEl_eq_getD hd, getD_eq_getElem_of_lt (by rw [List.length_map]; exact hj),
    List.getElem_map, getD_eq_getElem_of_lt hj]

variable [DecidableEq α]

theorem la7_prevEl_getD {l : List α} {x : α} (hx : x ∈ l) :
    prevEl l x = l.getD ((l.idxOf x + l.length - 1) % l.length) x :=
  prevEl_eq_getD_aux hx

theorem la7_prevEl_rotOne {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    prevEl (la7RotOne l) x = prevEl l x := by
  have hp : prevEl l x ∈ la7RotOne l := la7_mem_rotOne.mpr (prevEl_mem_of_mem hx)
  calc prevEl (la7RotOne l) x = prevEl (la7RotOne l) (nextEl l (prevEl l x)) := by rw [nextEl_prevEl hn hx]
    _ = prevEl (la7RotOne l) (nextEl (la7RotOne l) (prevEl l x)) := by rw [la7_nextEl_rotOne hn]
    _ = prevEl l x := prevEl_nextEl (List.nodup_rotate.mpr hn) hp

theorem la7_prevEl_map {β : Type*} [BEq β] [LawfulBEq β] [DecidableEq β] {f : α → β}
    {l : List α} (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {d : α} (hd : d ∈ l) :
    prevEl (l.map f) (f d) = f (prevEl l d) := by
  have hpos : 0 < l.length := List.length_pos_of_mem hd
  have hj : (l.idxOf d + l.length - 1) % l.length < l.length := Nat.mod_lt _ hpos
  rw [la7_prevEl_getD (List.mem_map_of_mem hd), la7_idxOf_map hinj hd, List.length_map,
    la7_prevEl_getD hd, getD_eq_getElem_of_lt (by rw [List.length_map]; exact hj),
    List.getElem_map, getD_eq_getElem_of_lt hj]

/-! ### 2b. `REVERSE` Conjugation Chain and `MAP` Transport -/

theorem la7_nextEl_reverse {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    nextEl l.reverse x = prevEl l x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  rw [nextEl_eq_getD (List.mem_reverse.mpr hx), la7_idxOf_reverse hn hx, List.length_reverse,
    la7_prevEl_getD hx]
  rcases Nat.eq_zero_or_pos (l.idxOf x) with h0 | hp
  · rw [h0, show l.length - (0 + 1) + 1 = l.length by omega, getD_wrap_prev hpos, Nat.mod_self,
      getD_eq_getElem_of_lt (by rw [List.length_reverse]; omega), List.getElem_reverse,
      getD_eq_getElem_of_lt (by omega : l.length - 1 < l.length)]
    congr 1
  · rw [show l.length - (l.idxOf x + 1) + 1 = l.length - l.idxOf x by omega,
      Nat.mod_eq_of_lt (by omega : l.length - l.idxOf x < l.length), getD_prev hilt hp.ne',
      getD_eq_getElem_of_lt (by rw [List.length_reverse]; omega), List.getElem_reverse,
      getD_eq_getElem_of_lt (by omega : l.idxOf x - 1 < l.length)]
    congr 1; omega

theorem la7_prevEl_reverse {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    prevEl l.reverse x = nextEl l x := by
  simpa using (la7_nextEl_reverse (List.nodup_reverse.mpr hn) (List.mem_reverse.mpr hx)).symm

private theorem mem_listOfDarts_iff (L : fgraph ℕ) (d : ℕ × ℕ) :
    d ∈ listOfDarts L ↔ ∃ l ∈ L, d ∈ listPairs l := by
  simp [listOfDarts]

theorem la7_listOfDarts_reverse (L : fgraph ℕ) (d : ℕ × ℕ) :
    (d.2, d.1) ∈ listOfDarts (L.map List.reverse) ↔ d ∈ listOfDarts L := by
  simp only [mem_listOfDarts_iff, List.mem_map]
  exact ⟨fun ⟨_, ⟨l, hl, rfl⟩, hm⟩ => ⟨l, hl, la7_mem_listPairs_reverse.mp hm⟩,
    fun ⟨l, hl, hm⟩ => ⟨l.reverse, ⟨l, hl, rfl⟩, la7_mem_listPairs_reverse.mpr hm⟩⟩

theorem la7_dart_in_findFace (L : fgraph ℕ) (d : ℕ × ℕ) (hd : d ∈ listOfDarts L) :
    d ∈ findFaceDarts L d := (dart_in_face L d).mpr hd

theorem la7_findFace_nodup (L : fgraph ℕ) (d : ℕ × ℕ) (hnd : (listOfDarts L).Nodup) :
    (findFaceDarts L d).Nodup := findFaceDarts_nodup hnd d

theorem la7_findFace_reverse (L : fgraph ℕ) (hgood : GoodList L) (p1 p2 : ℕ)
    (hd : (p1, p2) ∈ listOfDarts L) :
    findFaceDarts (L.map List.reverse) (p1, p2)
      = la7RotOne (((findFaceDarts L (p2, p1)).map (fun d : ℕ × ℕ => (d.2, d.1))).reverse) := by
  unfold findFaceDarts
  rw [List.find?_map]
  have hfc : L.find? ((fun l => decide ((p1, p2) ∈ listPairs l)) ∘ List.reverse) =
      L.find? (fun l => decide ((p2, p1) ∈ listPairs l)) :=
    List.find?_congr rfl fun l _ =>
      Bool.decide_congr (la7_mem_listPairs_reverse (l := l) (d := (p1, p2)))
  rw [hfc]
  cases hf : L.find? (fun l => decide ((p2, p1) ∈ listPairs l)) with
  | none =>
    obtain ⟨l, hl, hdl⟩ := (mem_listOfDarts_iff L (p2, p1)).mp (hgood.2.2 _ hd)
    exact absurd (decide_eq_true hdl) (List.find?_eq_none.mp hf l hl)
  | some m => exact la7_listPairs_reverse m

theorem la7_goodList_reverse (L : fgraph ℕ) (hgood : GoodList L) :
    GoodList (L.map List.reverse) := by
  have hperm : listOfDarts (L.map List.reverse) ~ (listOfDarts L).map (fun d : ℕ × ℕ => (d.2, d.1)) := by
    change ((L.map List.reverse).map listPairs).flatten ~ ((L.map listPairs).flatten).map _
    rw [List.map_map, List.map_flatten, List.map_map]
    refine List.Perm.flatten_congr ?_
    clear hgood
    induction L with
    | nil => exact List.Forall₂.nil
    | cons a t ih =>
      exact List.Forall₂.cons
        (by rw [Function.comp_apply, la7_listPairs_reverse]; exact (List.rotate_perm _ 1).trans (List.reverse_perm _))
        ih
  obtain ⟨hnd, hne, hswap⟩ := hgood
  exact ⟨hperm.nodup_iff.mpr (hnd.map_on fun _ _ _ _ h => eList_inj h),
    fun _ hl => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      exact mt List.reverse_eq_nil_iff.mp (hne m hm),
    fun d hd => (la7_listOfDarts_reverse L d).mpr (hswap (d.2, d.1) ((la7_listOfDarts_reverse L (d.2, d.1)).mp hd))⟩

theorem la7_darts_reverse (L : fgraph ℕ) (hgood : GoodList L) :
    {d : ℕ × ℕ | d ∈ listOfDarts (L.map List.reverse)} = {d : ℕ × ℕ | d ∈ listOfDarts L} :=
  Set.ext fun d =>
    ⟨fun h => hgood.2.2 _ ((la7_listOfDarts_reverse L (eList d)).mp h),
     fun h => (la7_listOfDarts_reverse L (d.2, d.1)).mpr (hgood.2.2 d h)⟩

theorem la7_faceMap_reverse (L : fgraph ℕ) (hgood : GoodList L) (d : ℕ × ℕ)
    (hd : d ∈ listOfDarts L) : fList (L.map List.reverse) (eList d) = nList L d := by
  let sw : ℕ × ℕ → ℕ × ℕ := fun x => (x.2, x.1)
  have hFd : d ∈ findFaceDarts L (d.1, d.2) := la7_dart_in_findFace L d hd
  have hmem : (d.2, d.1) ∈ (findFaceDarts L (d.1, d.2)).map sw := List.mem_map.mpr ⟨d, hFd, rfl⟩
  have hinj : ∀ u ∈ findFaceDarts L (d.1, d.2), ∀ v ∈ findFaceDarts L (d.1, d.2), sw u = sw v → u = v :=
    fun _ _ _ _ h => eList_inj h
  have hmapnd : ((findFaceDarts L (d.1, d.2)).map sw).Nodup :=
    (findFaceDarts_nodup hgood.1 _).map_on hinj
  show nextEl (findFaceDarts (L.map List.reverse) (d.2, d.1)) (d.2, d.1) = sw (prevEl (findFaceDarts L d) d)
  rw [la7_findFace_reverse L hgood d.2 d.1 (hgood.2.2 d hd),
    la7_nextEl_rotOne (List.nodup_reverse.mpr hmapnd),
    la7_nextEl_reverse hmapnd hmem, la7_prevEl_map hinj hFd]

theorem la7_nodeMap_reverse (L : fgraph ℕ) (hgood : GoodList L) (d : ℕ × ℕ)
    (hd : d ∈ listOfDarts L) : nList (L.map List.reverse) (eList d) = fList L d := by
  let sw : ℕ × ℕ → ℕ × ℕ := fun x => (x.2, x.1)
  have hFd : d ∈ findFaceDarts L (d.1, d.2) := la7_dart_in_findFace L d hd
  have hmem : (d.2, d.1) ∈ (findFaceDarts L (d.1, d.2)).map sw := List.mem_map.mpr ⟨d, hFd, rfl⟩
  have hinj : ∀ u ∈ findFaceDarts L (d.1, d.2), ∀ v ∈ findFaceDarts L (d.1, d.2), sw u = sw v → u = v :=
    fun _ _ _ _ h => eList_inj h
  have hmapnd : ((findFaceDarts L (d.1, d.2)).map sw).Nodup :=
    (findFaceDarts_nodup hgood.1 _).map_on hinj
  show eList (prevEl (findFaceDarts (L.map List.reverse) (d.2, d.1)) (d.2, d.1)) = nextEl (findFaceDarts L d) d
  rw [la7_findFace_reverse L hgood d.2 d.1 (hgood.2.2 d hd),
    la7_prevEl_rotOne (List.nodup_reverse.mpr hmapnd) (List.mem_reverse.mpr hmem),
    la7_prevEl_reverse hmapnd hmem, la7_nextEl_map hinj hFd]
  exact la7_eList_involutory _

end LA7ReverseMap

/-! ## 3. Hypermap-Level Bridges (`IsHypermapOfListTl`, `REVERSE`, and `MAP`) -/

section HypermapTypeBridge
open Kepler.Assembly (listOfDarts eList fList nList GoodList)
open Kepler.Graphs (fgraph)

structure IsHypermapOfListTl (L : fgraph ℕ) (H : Hypermap (ℕ × ℕ)) : Prop where
  darts_eq : (↑H.darts : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L}
  edgeMap_eq : ∀ d ∈ H.darts, H.edgeMap d = eList d
  nodeMap_eq : ∀ d ∈ H.darts, H.nodeMap d = nList L d
  faceMap_eq : ∀ d ∈ H.darts, H.faceMap d = fList L d

theorem hypermapOfList_isHypermapOfListTl (L : fgraph ℕ) (hL : GoodList L) :
    IsHypermapOfListTl L (hypermapOfList L hL) :=
  ⟨darts_hypermapOfList L hL, fun _ hd => edgeMap_hypermapOfList L hL hd,
    fun _ hd => nodeMap_hypermapOfList L hL hd, fun _ hd => faceMap_hypermapOfList L hL hd⟩

theorem darts_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L) :
    (↑(hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).darts : Set (ℕ × ℕ))
      = (↑(hypermapOfList L hgood).darts : Set (ℕ × ℕ)) := by
  rw [darts_hypermapOfList, darts_hypermapOfList]; exact la7_darts_reverse L hgood

theorem mem_darts_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ (hypermapOfList L hgood).darts) :
    eList d ∈ (hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).darts := by
  have hdL : d ∈ listOfDarts L := List.mem_toFinset.mp hd
  exact Finset.mem_coe.mp (by rw [darts_hypermapOfList_reverse L hgood, darts_hypermapOfList]; exact hgood.2.2 d hdL)

theorem faceMap_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ (hypermapOfList L hgood).darts) :
    (hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).faceMap (eList d)
      = (hypermapOfList L hgood).nodeMap d := by
  rw [faceMap_hypermapOfList _ _ (mem_darts_hypermapOfList_reverse L hgood hd),
    la7_faceMap_reverse L hgood d (List.mem_toFinset.mp hd), nodeMap_hypermapOfList L hgood hd]

theorem nodeMap_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ (hypermapOfList L hgood).darts) :
    (hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).nodeMap (eList d)
      = (hypermapOfList L hgood).faceMap d := by
  rw [nodeMap_hypermapOfList _ _ (mem_darts_hypermapOfList_reverse L hgood hd),
    la7_nodeMap_reverse L hgood d (List.mem_toFinset.mp hd), faceMap_hypermapOfList L hgood hd]

end HypermapTypeBridge

end Kepler.Text.TameLp
