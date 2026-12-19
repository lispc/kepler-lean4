module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-!
# Combinatorial Hypermap Definitions, Orbits, and Connectivity

Core definitions and foundational properties of finite combinatorial hypermaps
ported from Flyspeck `hypermap/hypermap.hl`.
-/

namespace Kepler.Text

section Res

variable {α : Type*} [DecidableEq α]

/-- `hypermap.hl`:29 `res`. -/
def res (f : α → α) (s : Finset α) (x : α) : α := if x ∈ s then f x else x

theorem res_apply_of_mem {f : α → α} {s : Finset α} {x : α} (h : x ∈ s) :
    res f s x = f x := by simp [res, h]

theorem res_apply_of_not_mem {f : α → α} {s : Finset α} {x : α} (h : x ∉ s) :
    res f s x = x := by simp [res, h]

end Res

section Permutations

variable {α : Type*}

/-- `f permutes s`: `Equiv.Perm` that is identity outside `s`. -/
def PermutesOn (f : Equiv.Perm α) (s : Finset α) : Prop := ∀ x ∉ s, f x = x

namespace PermutesOn

variable {f : Equiv.Perm α} {s : Finset α} {x : α}

theorem apply_mem (hf : PermutesOn f s) (hx : x ∈ s) : f x ∈ s :=
  by_contra fun h => h ((f.injective (hf (f x) h)).symm ▸ hx)

theorem symm (hf : PermutesOn f s) : PermutesOn f.symm s := fun x hx => by
  conv_lhs => rw [← hf x hx]
  exact f.symm_apply_apply x

theorem symm_apply_mem (hf : PermutesOn f s) (hx : x ∈ s) : f.symm x ∈ s :=
  hf.symm.apply_mem hx

/-- `hypermap.hl`:222 `iterate_orbit`. -/
theorem pow_apply_mem (hf : PermutesOn f s) (n : ℕ) (hx : x ∈ s) : (f ^ n) x ∈ s := by
  induction n with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hf.apply_mem ih

end PermutesOn

/-- `hypermap.hl`:49 `orbit_map`. -/
def orbitMap (f : Equiv.Perm α) (x : α) : Set α := {y | ∃ n : ℕ, (f ^ n) x = y}

variable {f : Equiv.Perm α} {s : Finset α} {x : α}

theorem mem_orbitMap_self (f : Equiv.Perm α) (x : α) : x ∈ orbitMap f x := ⟨0, rfl⟩

theorem pow_apply_mem_orbitMap (f : Equiv.Perm α) (n : ℕ) (x : α) :
    (f ^ n) x ∈ orbitMap f x := ⟨n, rfl⟩

theorem orbitMap_subset_of_permutesOn (hf : PermutesOn f s) (hx : x ∈ s) :
    orbitMap f x ⊆ ↑s := fun _ ⟨n, h⟩ => h ▸ hf.pow_apply_mem n hx

theorem orbitMap_eq_singleton (h : f x = x) : orbitMap f x = {x} := by
  have key : ∀ n : ℕ, (f ^ n) x = x := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h]
  exact Set.ext fun _ => ⟨fun ⟨n, hy⟩ => hy ▸ key n, fun hy => hy ▸ mem_orbitMap_self _ _⟩

theorem orbitMap_singleton_iff (f : Equiv.Perm α) (x : α) :
    orbitMap f x = {x} ↔ f x = x :=
  ⟨fun h => by simpa [h] using pow_apply_mem_orbitMap f 1 x, orbitMap_eq_singleton⟩

theorem orbitMap_finite (hf : PermutesOn f s) (x : α) : (orbitMap f x).Finite := by
  by_cases hx : x ∈ s
  · exact s.finite_toSet.subset (orbitMap_subset_of_permutesOn hf hx)
  · rw [orbitMap_eq_singleton (hf x hx)]; exact Set.finite_singleton x

end Permutations

/-- `hypermap.hl`:637 `glue`. -/
def gluePaths {α : Type*} (p q : ℕ → α) (n : ℕ) : ℕ → α :=
  fun i => if i ≤ n then p i else q (i - n)

theorem gluePaths_apply_le {α : Type*} {p q : ℕ → α} {n i : ℕ} (h : i ≤ n) :
    gluePaths p q n i = p i := by simp [gluePaths, h]

theorem gluePaths_apply_add {α : Type*} {p q : ℕ → α} {n : ℕ} (h : p n = q 0) (i : ℕ) :
    gluePaths p q n (n + i) = q i := by
  rcases i with _ | i
  · simpa [gluePaths] using h
  · simp [gluePaths, show ¬n + (i + 1) ≤ n by omega]

/-- `hypermap.hl`:92 `hypermap`. -/
structure Hypermap (α : Type*) [DecidableEq α] where
  darts : Finset α
  edgeMap : Equiv.Perm α
  nodeMap : Equiv.Perm α
  faceMap : Equiv.Perm α
  edgeMap_permutes : PermutesOn edgeMap darts
  nodeMap_permutes : PermutesOn nodeMap darts
  faceMap_permutes : PermutesOn faceMap darts
  comp_eq_one : edgeMap * nodeMap * faceMap = 1

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

theorem hypermap_lemma (H : Hypermap α) :
    PermutesOn H.edgeMap H.darts ∧ PermutesOn H.nodeMap H.darts ∧
      PermutesOn H.faceMap H.darts ∧ H.edgeMap * H.nodeMap * H.faceMap = 1 :=
  ⟨H.edgeMap_permutes, H.nodeMap_permutes, H.faceMap_permutes, H.comp_eq_one⟩

theorem edgeMap_and_darts (H : Hypermap α) :
    (↑H.darts : Set α).Finite ∧ PermutesOn H.edgeMap H.darts :=
  ⟨H.darts.finite_toSet, H.edgeMap_permutes⟩

theorem nodeMap_and_darts (H : Hypermap α) :
    (↑H.darts : Set α).Finite ∧ PermutesOn H.nodeMap H.darts :=
  ⟨H.darts.finite_toSet, H.nodeMap_permutes⟩

theorem faceMap_and_darts (H : Hypermap α) :
    (↑H.darts : Set α).Finite ∧ PermutesOn H.faceMap H.darts :=
  ⟨H.darts.finite_toSet, H.faceMap_permutes⟩

theorem edgeMap_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) : H.edgeMap x ∈ H.darts :=
  H.edgeMap_permutes.apply_mem hx

theorem nodeMap_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) : H.nodeMap x ∈ H.darts :=
  H.nodeMap_permutes.apply_mem hx

theorem faceMap_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) : H.faceMap x ∈ H.darts :=
  H.faceMap_permutes.apply_mem hx

theorem edgeMap_symm_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) :
    H.edgeMap.symm x ∈ H.darts := H.edgeMap_permutes.symm_apply_mem hx

theorem nodeMap_symm_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) :
    H.nodeMap.symm x ∈ H.darts := H.nodeMap_permutes.symm_apply_mem hx

theorem faceMap_symm_apply_mem (H : Hypermap α) (hx : x ∈ H.darts) :
    H.faceMap.symm x ∈ H.darts := H.faceMap_permutes.symm_apply_mem hx

theorem faceMap_eq_inv (H : Hypermap α) : H.faceMap = (H.edgeMap * H.nodeMap)⁻¹ :=
  eq_inv_of_mul_eq_one_right H.comp_eq_one

theorem edgeMap_mul_nodeMap (H : Hypermap α) : H.edgeMap * H.nodeMap = H.faceMap⁻¹ :=
  eq_inv_of_mul_eq_one_left H.comp_eq_one

theorem nodeMap_mul_faceMap (H : Hypermap α) : H.nodeMap * H.faceMap = H.edgeMap⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact H.comp_eq_one)

def edge (H : Hypermap α) (x : α) : Set α := orbitMap H.edgeMap x
def node (H : Hypermap α) (x : α) : Set α := orbitMap H.nodeMap x
def face (H : Hypermap α) (x : α) : Set α := orbitMap H.faceMap x

theorem edge_subset_darts (H : Hypermap α) (hx : x ∈ H.darts) : H.edge x ⊆ ↑H.darts :=
  orbitMap_subset_of_permutesOn H.edgeMap_permutes hx

theorem node_subset_darts (H : Hypermap α) (hx : x ∈ H.darts) : H.node x ⊆ ↑H.darts :=
  orbitMap_subset_of_permutesOn H.nodeMap_permutes hx

theorem face_subset_darts (H : Hypermap α) (hx : x ∈ H.darts) : H.face x ⊆ ↑H.darts :=
  orbitMap_subset_of_permutesOn H.faceMap_permutes hx

theorem mem_edge_self (H : Hypermap α) (x : α) : x ∈ H.edge x := mem_orbitMap_self _ _
theorem mem_node_self (H : Hypermap α) (x : α) : x ∈ H.node x := mem_orbitMap_self _ _
theorem mem_face_self (H : Hypermap α) (x : α) : x ∈ H.face x := mem_orbitMap_self _ _

theorem edge_finite (H : Hypermap α) (x : α) : (H.edge x).Finite :=
  orbitMap_finite H.edgeMap_permutes x

theorem node_finite (H : Hypermap α) (x : α) : (H.node x).Finite :=
  orbitMap_finite H.nodeMap_permutes x

theorem face_finite (H : Hypermap α) (x : α) : (H.face x).Finite :=
  orbitMap_finite H.faceMap_permutes x

def goOneStep (H : Hypermap α) (x y : α) : Prop :=
  y = H.edgeMap x ∨ y = H.nodeMap x ∨ y = H.faceMap x

def isPath (H : Hypermap α) (p : ℕ → α) : ℕ → Prop
  | 0 => True
  | n + 1 => isPath H p n ∧ goOneStep H (p n) (p (n + 1))

theorem isPath_succ (H : Hypermap α) (p : ℕ → α) (n : ℕ) :
    H.isPath p (n + 1) ↔ H.isPath p n ∧ H.goOneStep (p n) (p (n + 1)) := Iff.rfl

theorem isPath_congr (H : Hypermap α) {p p' : ℕ → α} {n : ℕ}
    (h : ∀ k ≤ n, p k = p' k) : H.isPath p n ↔ H.isPath p' n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [H.isPath_succ, H.isPath_succ, ih fun i hi => h i (Nat.le_succ_of_le hi),
      h k k.le_succ, h (k + 1) le_rfl]

theorem isPath_mono (H : Hypermap α) {p : ℕ → α} {n m : ℕ}
    (h : H.isPath p n) (hmn : m ≤ n) : H.isPath p m := by
  induction n generalizing m with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn; exact h
  | succ k ih =>
    rcases Nat.le_or_eq_of_le_succ hmn with hle | rfl
    · exact ih h.1 hle
    · exact h

theorem goOneStep_of_isPath (H : Hypermap α) {p : ℕ → α} {n j : ℕ}
    (h : H.isPath p n) (hj : j + 1 ≤ n) : H.goOneStep (p j) (p (j + 1)) :=
  (H.isPath_mono h hj).2

/-- `hypermap.hl`:1292 `lemma_def_path`. -/
theorem isPath_iff (H : Hypermap α) (p : ℕ → α) (n : ℕ) :
    H.isPath p n ↔ ∀ i < n, H.goOneStep (p i) (p (i + 1)) := by
  refine ⟨fun h i hi => H.goOneStep_of_isPath h hi, fun h => ?_⟩
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨ih fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

/-- `hypermap.hl`:1329 `lemma_glue_paths`. -/
theorem isPath_gluePaths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isPath p n) (hq : H.isPath q m) (h : p n = q 0) :
    H.isPath (gluePaths p q n) (n + m) := by
  rw [H.isPath_iff] at hp hq ⊢
  intro i hi
  by_cases hin : i < n
  · rw [gluePaths_apply_le hin.le, gluePaths_apply_le hin]; exact hp i hin
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    rw [gluePaths_apply_add h j, add_assoc, gluePaths_apply_add h (j + 1)]
    exact hq j (by omega)

def isInComponent (H : Hypermap α) (x y : α) : Prop :=
  ∃ p : ℕ → α, ∃ n : ℕ, p 0 = x ∧ p n = y ∧ H.isPath p n

def combComponent (H : Hypermap α) (x : α) : Set α := {y | H.isInComponent x y}

theorem mem_combComponent (H : Hypermap α) (x y : α) :
    y ∈ H.combComponent x ↔ H.isInComponent x y := Iff.rfl

theorem isInComponent_refl (H : Hypermap α) (x : α) : H.isInComponent x x :=
  ⟨fun _ => x, 0, rfl, rfl, trivial⟩

theorem mem_combComponent_self (H : Hypermap α) (x : α) : x ∈ H.combComponent x :=
  H.isInComponent_refl x

theorem isInComponent_trans (H : Hypermap α)
    (hxy : H.isInComponent x y) (hyz : H.isInComponent y z) : H.isInComponent x z := by
  obtain ⟨p, n, hp0, hpn, hp⟩ := hxy; obtain ⟨q, m, hq0, hqm, hq⟩ := hyz
  have hjoin : p n = q 0 := hpn.trans hq0.symm
  exact ⟨gluePaths p q n, n + m, (gluePaths_apply_le (Nat.zero_le n)).trans hp0,
    (gluePaths_apply_add hjoin m).trans hqm, H.isPath_gluePaths hp hq hjoin⟩

end Hypermap

section OrbitSets

variable {α : Type*}

def setOfOrbits (D : Finset α) (f : Equiv.Perm α) : Set (Set α) := {orbitMap f x | x ∈ D}

theorem setOfOrbits_finite (D : Finset α) (f : Equiv.Perm α) : (setOfOrbits D f).Finite :=
  D.finite_toSet.image (orbitMap f)

noncomputable def numberOfOrbits (D : Finset α) (f : Equiv.Perm α) : ℕ :=
  (setOfOrbits D f).ncard

end OrbitSets

namespace Hypermap

variable {α : Type*} [DecidableEq α]

def edgeSet (H : Hypermap α) : Set (Set α) := setOfOrbits H.darts H.edgeMap
def nodeSet (H : Hypermap α) : Set (Set α) := setOfOrbits H.darts H.nodeMap
def faceSet (H : Hypermap α) : Set (Set α) := setOfOrbits H.darts H.faceMap

theorem edgeSet_finite (H : Hypermap α) : H.edgeSet.Finite := setOfOrbits_finite H.darts H.edgeMap
theorem nodeSet_finite (H : Hypermap α) : H.nodeSet.Finite := setOfOrbits_finite H.darts H.nodeMap
theorem faceSet_finite (H : Hypermap α) : H.faceSet.Finite := setOfOrbits_finite H.darts H.faceMap

noncomputable def numberOfEdges (H : Hypermap α) : ℕ := H.edgeSet.ncard
noncomputable def numberOfNodes (H : Hypermap α) : ℕ := H.nodeSet.ncard
noncomputable def numberOfFaces (H : Hypermap α) : ℕ := H.faceSet.ncard

def setPartComponents (H : Hypermap α) (D : Finset α) : Set (Set α) :=
  {H.combComponent x | x ∈ D}

def setOfComponents (H : Hypermap α) : Set (Set α) := H.setPartComponents H.darts

theorem setPartComponents_finite (H : Hypermap α) (D : Finset α) :
    (H.setPartComponents D).Finite := D.finite_toSet.image H.combComponent

theorem setOfComponents_finite (H : Hypermap α) : H.setOfComponents.Finite :=
  H.setPartComponents_finite H.darts

noncomputable def numberOfComponents (H : Hypermap α) : ℕ := H.setOfComponents.ncard

def Plain (H : Hypermap α) : Prop := H.edgeMap * H.edgeMap = 1

def Planar (H : Hypermap α) : Prop :=
  H.numberOfNodes + H.numberOfEdges + H.numberOfFaces =
    H.darts.card + 2 * H.numberOfComponents

def Simple (H : Hypermap α) : Prop := ∀ x ∈ H.darts, H.node x ∩ H.face x = {x}

def DartDegenerate (H : Hypermap α) (x : α) : Prop :=
  H.edgeMap x = x ∨ H.nodeMap x = x ∨ H.faceMap x = x

def DartNondegenerate (H : Hypermap α) (x : α) : Prop :=
  H.edgeMap x ≠ x ∧ H.nodeMap x ≠ x ∧ H.faceMap x ≠ x

def EdgeNondegenerate (H : Hypermap α) : Prop := ∀ x ∈ H.darts, H.edgeMap x ≠ x
def NodeNondegenerate (H : Hypermap α) : Prop := ∀ x ∈ H.darts, H.nodeMap x ≠ x
def FaceNondegenerate (H : Hypermap α) : Prop := ∀ x ∈ H.darts, H.faceMap x ≠ x

end Hypermap

/-! ## Orbit Iteration and Finite Order (`hypermap.hl`:308–881) -/

section PermIteration

variable {α : Type*} {f : Equiv.Perm α} {s : Finset α} {x y z : α}

theorem PermutesOn.pow (hf : PermutesOn f s) : ∀ n : ℕ, PermutesOn (f ^ n) s
  | 0 => fun _ _ => rfl
  | k + 1 => fun x hx => by rw [pow_succ', Equiv.Perm.mul_apply, hf.pow k x hx, hf x hx]

theorem pow_fix_pow (f : Equiv.Perm α) {m : ℕ} (h : (f ^ m) x = x) :
    ∀ q : ℕ, ((f ^ m) ^ q) x = x
  | 0 => rfl
  | q + 1 => by rw [pow_succ', Equiv.Perm.mul_apply, pow_fix_pow f h q, h]

theorem orbit_cyclic (f : Equiv.Perm α) {m : ℕ} (hm : m ≠ 0) (h : (f ^ m) x = x) :
    orbitMap f x = (fun k => (f ^ k) x) '' ↑(Finset.range m) := by
  ext y; refine ⟨fun ⟨n, hy⟩ => ?_, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩
  refine ⟨n % m, Finset.mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero hm)), ?_⟩
  rw [← hy]; conv_rhs => rw [← Nat.mod_add_div n m]
  rw [pow_add, Equiv.Perm.mul_apply, pow_mul, pow_fix_pow f h]

theorem card_orbit_le (f : Equiv.Perm α) {n : ℕ} (hn : n ≠ 0) (h : (f ^ n) x = x) :
    (orbitMap f x).ncard ≤ n := by
  rw [orbit_cyclic f hn h]
  exact (Set.ncard_image_le (Finset.range n).finite_toSet).trans
    (by rw [Set.ncard_coe_finset, Finset.card_range])

theorem PermutesOn.exists_pow_eq_one (hf : PermutesOn f s) : ∃ n : ℕ, n ≠ 0 ∧ f ^ n = 1 := by
  classical
  let fs : Equiv.Perm s := Equiv.subtypeEquiv f fun a =>
    ⟨hf.apply_mem, fun h => by_contra fun ha => ha (hf a ha ▸ h)⟩
  have hpow : ∀ k : ℕ, ∀ a : ↥s, ((fs ^ k) a : α) = (f ^ k) a := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro a; simp only [pow_succ', Equiv.Perm.mul_apply, ← ih a]; rfl
  refine ⟨Fintype.card (Equiv.Perm ↥s), Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨1⟩), ?_⟩
  ext x; rw [Equiv.Perm.one_apply]
  by_cases hx : x ∈ s
  · have := hpow (Fintype.card (Equiv.Perm ↥s)) ⟨x, hx⟩
    rw [pow_card_eq_one] at this; exact this.symm
  · exact hf.pow _ x hx

theorem PermutesOn.exists_pow_eq_inv (hf : PermutesOn f s) : ∃ j : ℕ, f⁻¹ = f ^ j := by
  obtain ⟨n, hn, hfn⟩ := hf.exists_pow_eq_one
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨k, (eq_inv_of_mul_eq_one_right (by rw [← pow_succ']; exact hfn)).symm⟩

theorem PermutesOn.exists_pow_apply_eq (hf : PermutesOn f s) (h : y = f x) :
    ∃ k : ℕ, x = (f ^ k) y := by
  obtain ⟨j, hj⟩ := hf.exists_pow_eq_inv
  exact ⟨j, by rw [← hj, h, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]⟩

theorem PermutesOn.exists_pow_apply_eq_of_pow {n : ℕ} (hf : PermutesOn f s) (h : (f ^ n) x = y) :
    ∃ j : ℕ, x = (f ^ j) y := by
  obtain ⟨j, hj⟩ := (hf.pow n).exists_pow_apply_eq h.symm
  exact ⟨n * j, by rwa [pow_mul]⟩

theorem pow_apply_iff_inv_pow_apply (f : Equiv.Perm α) (n : ℕ) (x y : α) :
    y = (f ^ n) x ↔ x = (f⁻¹ ^ n) y := by
  rw [inv_pow]
  exact ⟨fun h => by rw [h, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply],
    fun h => by rw [h, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]⟩

theorem orbitMap_sym (hf : PermutesOn f s) (h : x ∈ orbitMap f y) : y ∈ orbitMap f x := by
  obtain ⟨n, hn⟩ := h; obtain ⟨j, hj⟩ := hf.exists_pow_apply_eq_of_pow hn; exact ⟨j, hj.symm⟩

theorem orbitMap_trans (h₁ : x ∈ orbitMap f y) (h₂ : y ∈ orbitMap f z) : x ∈ orbitMap f z := by
  obtain ⟨n, rfl⟩ := h₁; obtain ⟨m, hm⟩ := h₂
  exact ⟨n + m, by rw [pow_add, Equiv.Perm.mul_apply, hm]⟩

theorem orbitMap_eq_of_mem (hf : PermutesOn f s) (h : x ∈ orbitMap f y) :
    orbitMap f x = orbitMap f y :=
  Set.ext fun _ => ⟨fun ht => orbitMap_trans ht h, fun ht => orbitMap_trans ht (orbitMap_sym hf h)⟩

theorem orbitMap_disjoint_or_eq (hf : PermutesOn f s) (x y : α) :
    orbitMap f x ∩ orbitMap f y = ∅ ∨ orbitMap f x = orbitMap f y := by
  by_cases h : (orbitMap f x ∩ orbitMap f y).Nonempty
  · obtain ⟨_, htx, hty⟩ := h
    exact Or.inr ((orbitMap_eq_of_mem hf htx).symm.trans (orbitMap_eq_of_mem hf hty))
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

theorem orbitMap_of_mul_self_eq_one (h : f * f = 1) (x : α) :
    orbitMap f x = {x, f x} := by
  have h2 : (f ^ 2) x = x := by rw [pow_two, h, Equiv.Perm.one_apply]
  rw [orbit_cyclic f (m := 2) (by omega) h2, show (Finset.range 2 : Finset ℕ) = {0, 1} from rfl,
    Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  simp

theorem orbitMap_finite_ncard_two (hf : PermutesOn f s) (h2 : f * f = 1)
    (hfix : ∀ x ∈ s, f x ≠ x) (hx : x ∈ s) :
    (orbitMap f x).Finite ∧ (orbitMap f x).ncard = 2 :=
  ⟨orbitMap_finite hf x, by rw [orbitMap_of_mul_self_eq_one h2 x]; exact Set.ncard_pair (hfix x hx).symm⟩

theorem perm_mul_eq_one_rotate {a b c : Equiv.Perm α} (h : a * b * c = 1) : b * c * a = 1 := by
  have hbc : b * c = a⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [← mul_assoc])
  rw [hbc, inv_mul_cancel]

end PermIteration

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

theorem edgeMap_inverse_representation (H : Hypermap α) (x y : α) :
    y = H.edgeMap x ↔ x = H.edgeMap.symm y :=
  ⟨fun h => h ▸ (Equiv.symm_apply_apply _ _).symm, fun h => h ▸ (Equiv.apply_symm_apply _ _).symm⟩

theorem nodeMap_inverse_representation (H : Hypermap α) (x y : α) :
    y = H.nodeMap x ↔ x = H.nodeMap.symm y :=
  ⟨fun h => h ▸ (Equiv.symm_apply_apply _ _).symm, fun h => h ▸ (Equiv.apply_symm_apply _ _).symm⟩

theorem faceMap_inverse_representation (H : Hypermap α) (x y : α) :
    y = H.faceMap x ↔ x = H.faceMap.symm y :=
  ⟨fun h => h ▸ (Equiv.symm_apply_apply _ _).symm, fun h => h ▸ (Equiv.apply_symm_apply _ _).symm⟩

theorem nodeMap_injective (H : Hypermap α) (x y : α) :
    H.nodeMap x = H.nodeMap y ↔ x = y := H.nodeMap.injective.eq_iff

theorem faceMap_injective (H : Hypermap α) (x y : α) :
    H.faceMap x = H.faceMap y ↔ x = y := H.faceMap.injective.eq_iff

theorem dart_invariant (H : Hypermap α) (hx : x ∈ H.darts) :
    H.edgeMap x ∈ H.darts ∧ H.nodeMap x ∈ H.darts ∧ H.faceMap x ∈ H.darts :=
  ⟨H.edgeMap_apply_mem hx, H.nodeMap_apply_mem hx, H.faceMap_apply_mem hx⟩

theorem dart_invariant_power_node (H : Hypermap α) (hx : x ∈ H.darts) (n : ℕ) :
    (H.nodeMap ^ n) x ∈ H.darts := H.nodeMap_permutes.pow_apply_mem n hx

theorem dart_invariant_power_face (H : Hypermap α) (hx : x ∈ H.darts) (n : ℕ) :
    (H.faceMap ^ n) x ∈ H.darts := H.faceMap_permutes.pow_apply_mem n hx

theorem dart_invariant_under_inverse_maps (H : Hypermap α) (hx : x ∈ H.darts) :
    H.edgeMap.symm x ∈ H.darts ∧ H.nodeMap.symm x ∈ H.darts ∧ H.faceMap.symm x ∈ H.darts :=
  ⟨H.edgeMap_symm_apply_mem hx, H.nodeMap_symm_apply_mem hx, H.faceMap_symm_apply_mem hx⟩

theorem hypermap_cyclic (H : Hypermap α) :
    H.nodeMap * H.faceMap * H.edgeMap = 1 ∧ H.faceMap * H.edgeMap * H.nodeMap = 1 :=
  ⟨perm_mul_eq_one_rotate H.comp_eq_one,
   perm_mul_eq_one_rotate (perm_mul_eq_one_rotate H.comp_eq_one)⟩

theorem inverse_hypermap_maps (H : Hypermap α) :
    H.edgeMap⁻¹ = H.nodeMap * H.faceMap ∧ H.nodeMap⁻¹ = H.faceMap * H.edgeMap ∧
      H.faceMap⁻¹ = H.edgeMap * H.nodeMap :=
  ⟨H.nodeMap_mul_faceMap.symm,
   (eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact H.hypermap_cyclic.1)).symm,
   by rw [H.faceMap_eq_inv, inv_inv]⟩

theorem inverse2_hypermap_maps (H : Hypermap α) :
    H.edgeMap = H.faceMap⁻¹ * H.nodeMap⁻¹ ∧ H.nodeMap = H.edgeMap⁻¹ * H.faceMap⁻¹ ∧
      H.faceMap = H.nodeMap⁻¹ * H.edgeMap⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := H.inverse_hypermap_maps
  exact ⟨by rw [← mul_inv_rev, ← h1, inv_inv], by rw [← mul_inv_rev, ← h2, inv_inv],
    by rw [← mul_inv_rev, ← h3, inv_inv]⟩

def edgePath (H : Hypermap α) (x : α) (i : ℕ) : α := (H.edgeMap ^ i) x
def nodePath (H : Hypermap α) (x : α) (i : ℕ) : α := (H.nodeMap ^ i) x
def facePath (H : Hypermap α) (x : α) (i : ℕ) : α := (H.faceMap ^ i) x

theorem edgePath_zero (H : Hypermap α) (x : α) : H.edgePath x 0 = x := rfl
theorem nodePath_zero (H : Hypermap α) (x : α) : H.nodePath x 0 = x := rfl
theorem facePath_zero (H : Hypermap α) (x : α) : H.facePath x 0 = x := rfl

theorem isPath_edgePath (H : Hypermap α) (x : α) (k : ℕ) : H.isPath (H.edgePath x) k :=
  (H.isPath_iff _ _).mpr fun i _ => Or.inl (by rw [edgePath, edgePath, pow_succ', Equiv.Perm.mul_apply])

theorem isPath_nodePath (H : Hypermap α) (x : α) (k : ℕ) : H.isPath (H.nodePath x) k :=
  (H.isPath_iff _ _).mpr fun i _ => Or.inr (Or.inl (by rw [nodePath, nodePath, pow_succ', Equiv.Perm.mul_apply]))

theorem isPath_facePath (H : Hypermap α) (x : α) (k : ℕ) : H.isPath (H.facePath x) k :=
  (H.isPath_iff _ _).mpr fun i _ => Or.inr (Or.inr (by rw [facePath, facePath, pow_succ', Equiv.Perm.mul_apply]))

theorem path_mem_darts (H : Hypermap α) (hx : x ∈ H.darts) {p : ℕ → α} {n : ℕ}
    (hp0 : p 0 = x) (hp : H.isPath p n) : p n ∈ H.darts := by
  induction n with
  | zero => exact hp0.symm ▸ hx
  | succ k ih =>
    rcases hp.2 with h | h | h
    · exact h ▸ H.edgeMap_apply_mem (ih hp.1)
    · exact h ▸ H.nodeMap_apply_mem (ih hp.1)
    · exact h ▸ H.faceMap_apply_mem (ih hp.1)

theorem combComponent_subset_darts (H : Hypermap α) (hx : x ∈ H.darts) :
    H.combComponent x ⊆ ↑H.darts := fun _ ⟨_, _, hp0, hpn, hp⟩ => hpn ▸ H.path_mem_darts hx hp0 hp

theorem concatenate_two_paths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isPath p n) (hq : H.isPath q m) (h : p n = q 0) :
    ∃ g : ℕ → α, g 0 = p 0 ∧ g (n + m) = q m ∧ H.isPath g (n + m) ∧
      (∀ i ≤ n, g i = p i) ∧ (∀ i ≤ m, g (n + i) = q i) :=
  ⟨gluePaths p q n, gluePaths_apply_le (Nat.zero_le n), gluePaths_apply_add h m,
   H.isPath_gluePaths hp hq h, fun _ hi => gluePaths_apply_le hi,
   fun i _ => gluePaths_apply_add h i⟩

theorem concatenate_paths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isPath p n) (hq : H.isPath q m) (h : p n = q 0) :
    ∃ g : ℕ → α, g 0 = p 0 ∧ g (n + m) = q m ∧ H.isPath g (n + m) :=
  let ⟨g, h0, hm, hg, _, _⟩ := H.concatenate_two_paths hp hq h; ⟨g, h0, hm, hg⟩

theorem reverse_path (H : Hypermap α) {p : ℕ → α} {n : ℕ} (hp : H.isPath p n) :
    ∃ q : ℕ → α, ∃ m : ℕ, q 0 = p n ∧ q m = p 0 ∧ H.isPath q m := by
  induction n with
  | zero => exact ⟨p, 0, rfl, rfl, hp⟩
  | succ k ih =>
    obtain ⟨q, m, hq0, hqm, hq⟩ := ih hp.1
    rcases hp.2 with hstep | hstep | hstep
    · obtain ⟨j, hj⟩ := H.edgeMap_permutes.exists_pow_apply_eq hstep
      obtain ⟨g, hg0, hgm, hg⟩ := H.concatenate_paths (H.isPath_edgePath (p (k + 1)) j) hq (hj.symm.trans hq0.symm)
      exact ⟨g, j + m, hg0.trans (H.edgePath_zero _), hgm.trans hqm, hg⟩
    · obtain ⟨j, hj⟩ := H.nodeMap_permutes.exists_pow_apply_eq hstep
      obtain ⟨g, hg0, hgm, hg⟩ := H.concatenate_paths (H.isPath_nodePath (p (k + 1)) j) hq (hj.symm.trans hq0.symm)
      exact ⟨g, j + m, hg0.trans (H.nodePath_zero _), hgm.trans hqm, hg⟩
    · obtain ⟨j, hj⟩ := H.faceMap_permutes.exists_pow_apply_eq hstep
      obtain ⟨g, hg0, hgm, hg⟩ := H.concatenate_paths (H.isPath_facePath (p (k + 1)) j) hq (hj.symm.trans hq0.symm)
      exact ⟨g, j + m, hg0.trans (H.facePath_zero _), hgm.trans hqm, hg⟩

theorem isInComponent_symm (H : Hypermap α) (h : H.isInComponent x y) :
    H.isInComponent y x := by
  obtain ⟨p, n, hp0, hpn, hp⟩ := h
  obtain ⟨q, m, hq0, hqm, hq⟩ := H.reverse_path hp
  exact ⟨q, m, hq0.trans hpn, hqm.trans hp0, hq⟩

theorem combComponent_symmetry (H : Hypermap α) (h : y ∈ H.combComponent x) :
    x ∈ H.combComponent y := H.isInComponent_symm h

theorem isInComponent_equivalence (H : Hypermap α) : Equivalence H.isInComponent :=
  ⟨H.isInComponent_refl, H.isInComponent_symm, H.isInComponent_trans⟩

theorem partition_components (H : Hypermap α) (x y : α) :
    H.combComponent x = H.combComponent y ∨ H.combComponent x ∩ H.combComponent y = ∅ := by
  by_cases h : (H.combComponent x ∩ H.combComponent y).Nonempty
  · obtain ⟨_, htx, hty⟩ := h
    exact Or.inl <| Set.ext fun _ =>
      ⟨fun hu => H.isInComponent_trans (H.isInComponent_trans hty (H.isInComponent_symm htx)) hu,
       fun hu => H.isInComponent_trans (H.isInComponent_trans htx (H.isInComponent_symm hty)) hu⟩
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp h)

theorem combComponent_eq_singleton_of_not_mem (H : Hypermap α) (hx : x ∉ H.darts) :
    H.combComponent x = {x} := by
  ext y; refine ⟨fun ⟨p, n, hp0, hpn, hp⟩ => ?_, fun hy => hy ▸ H.mem_combComponent_self x⟩
  have key : ∀ i ≤ n, p i = x := fun i => by
    induction i with
    | zero => intro _; exact hp0
    | succ k ih =>
      intro hkn; have hk := ih (Nat.le_of_succ_le hkn)
      rcases H.goOneStep_of_isPath hp hkn with h | h | h
      · rw [h, hk, H.edgeMap_permutes x hx]
      · rw [h, hk, H.nodeMap_permutes x hx]
      · rw [h, hk, H.faceMap_permutes x hx]
  exact Set.mem_singleton_iff.mpr (hpn ▸ key n le_rfl)

theorem combComponent_finite (H : Hypermap α) (x : α) : (H.combComponent x).Finite := by
  by_cases hx : x ∈ H.darts
  · exact H.darts.finite_toSet.subset (H.combComponent_subset_darts hx)
  · rw [H.combComponent_eq_singleton_of_not_mem hx]; exact Set.finite_singleton x

theorem sUnion_setOfComponents (H : Hypermap α) : ↑H.darts = ⋃₀ H.setOfComponents :=
  Set.ext fun x => ⟨fun hx => ⟨H.combComponent x, ⟨x, hx, rfl⟩, H.mem_combComponent_self x⟩,
    fun ⟨_, ⟨_, hy, rfl⟩, hxt⟩ => H.combComponent_subset_darts hy hxt⟩

end Hypermap

/-! ## Orbit Counting (`hypermap.hl`:1051–1201) -/

section OrbitCounting

variable {α : Type*} {f : Equiv.Perm α} {s : Finset α} {x : α}

theorem sUnion_setOfOrbits (hf : PermutesOn f s) : (↑s : Set α) = ⋃₀ setOfOrbits s f :=
  Set.ext fun x => ⟨fun hx => ⟨orbitMap f x, ⟨x, hx, rfl⟩, mem_orbitMap_self f x⟩,
    fun ⟨_, ⟨_, hy, rfl⟩, hxt⟩ => orbitMap_subset_of_permutesOn hf hy hxt⟩

theorem ncard_eq_finsum_orbits (hf : PermutesOn f s) :
    (↑s : Set α).ncard = ∑ᶠ u ∈ setOfOrbits s f, u.ncard := by
  have hdisj : (setOfOrbits s f).PairwiseDisjoint id := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    exact (orbitMap_disjoint_or_eq hf x y).elim Set.disjoint_iff_inter_eq_empty.mpr (absurd · hne)
  rw [sUnion_setOfOrbits hf, Set.sUnion_eq_biUnion]
  exact (setOfOrbits_finite s f).ncard_biUnion (fun _ ⟨x, _, hx⟩ => hx ▸ orbitMap_finite hf x) hdisj

theorem ncard_eq_mul_numberOfOrbits (hf : PermutesOn f s) {m : ℕ}
    (h : ∀ x ∈ s, (orbitMap f x).ncard = m) :
    (↑s : Set α).ncard = m * numberOfOrbits s f := by
  classical
  have hfin := setOfOrbits_finite s f
  rw [ncard_eq_finsum_orbits hf, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_congr rfl (g := fun _ => m) fun u hu => by
      obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.mp hu; exact h x hx,
    Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, Nat.mul_comm]
  rfl

theorem mul_numberOfOrbits_le_ncard (hf : PermutesOn f s) {m : ℕ}
    (h : ∀ x ∈ s, m ≤ (orbitMap f x).ncard) :
    m * numberOfOrbits s f ≤ (↑s : Set α).ncard := by
  classical
  have hfin := setOfOrbits_finite s f
  rw [ncard_eq_finsum_orbits hf, finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc m * numberOfOrbits s f = ∑ _ ∈ hfin.toFinset, m := by
        rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, Nat.mul_comm]; rfl
    _ ≤ ∑ u ∈ hfin.toFinset, u.ncard := Finset.sum_le_sum fun u hu => by
        obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.mp hu; exact h x hx

end OrbitCounting

namespace Hypermap

variable {α : Type*} [DecidableEq α]

def Connected (H : Hypermap α) : Prop := H.numberOfComponents = 1

theorem darts_card_le (H : Hypermap α) (hconn : H.Connected) (hplain : H.Plain)
    (hplanar : H.Planar)
    (hnondeg : ∀ x ∈ H.darts, H.edgeMap x ≠ x ∧ 3 ≤ (H.node x).ncard) :
    H.darts.card ≤ 6 * H.numberOfFaces - 12 := by
  have hD : H.darts.card = 2 * H.numberOfEdges := by
    have h := ncard_eq_mul_numberOfOrbits H.edgeMap_permutes fun x hx =>
      (orbitMap_finite_ncard_two H.edgeMap_permutes hplain (fun y hy => (hnondeg y hy).1) hx).2
    rwa [Set.ncard_coe_finset] at h
  have hN : 3 * H.numberOfNodes ≤ H.darts.card := by
    have h := mul_numberOfOrbits_le_ncard H.nodeMap_permutes fun x hx => (hnondeg x hx).2
    rwa [Set.ncard_coe_finset] at h
  unfold Connected at hconn; unfold Planar at hplanar; omega

end Hypermap
end Kepler.Text
