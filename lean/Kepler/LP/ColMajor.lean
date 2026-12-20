-- Consolidated from: Cert, ColMajor
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! ### Section: `Cert` -/
section
namespace Kepler.LP

/-! ## Sparse integer vectors (the checked data layer) -/

/-- Sparse vector: a list of `(column index, coefficient)` pairs.
Duplicate indices are allowed and are summed by the semantics `SparseI.get`. -/
abbrev SparseI := List (ℕ × Int)

/-- Semantics of a sparse vector at column `j`: the sum of all coefficients
with index `j` (0 if absent). -/
def SparseI.get (s : SparseI) (j : ℕ) : Int :=
  s.foldr (fun p acc => if p.1 = j then p.2 + acc else acc) 0

/-- Well-formedness check: every index is a valid column. -/
def SparseI.wf (s : SparseI) (n : ℕ) : Bool :=
  s.all (fun p => decide (p.1 < n))

/-- Boolean `≤` on `Int` with its soundness direction. -/
def rleI (a b : Int) : Bool := decide (a ≤ b)

theorem rleI_true {a b : Int} (h : rleI a b = true) : a ≤ b := of_decide_eq_true h

/-- `getD i` of a list is a member when `i` is in range. -/
theorem getD_mem_of_lt {α : Type*} [Inhabited α] {l : List α} {i : ℕ}
    (h : i < l.length) : l.getD i default ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem _ (ih (Nat.succ_lt_succ_iff.mp h))

/-! ## Dense dot product over `Int` and the LP data -/

/-- Dense dot product over `Int` (truncating; used only with equal lengths). -/
def dotLI : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dotLI as bs

/-- One constraint row: `coeffs · x ≤ rhs`. -/
structure RowI where
  coeffs : SparseI
  rhs : Int
deriving Repr

instance : Inhabited RowI := ⟨⟨[], 0⟩⟩

/-! ## The checkers -/

/-! ## Sharded checking (scale-out of the column loop)

`checkDual`'s expensive conjunct is the column loop `AᵀY ≥ D·c` over
`List.range lp.numVars`: `colDotI` rescans every row's support per column,
so the kernel cost is ~ `numVars × nnz` reductions (measured: 7 h for the
915-var real-graph pilot in one monolithic `decide`). For large LPs we split
the column loop into shards of `k` columns, each closed by its own kernel
`decide` in its own module (⇒ parallel builds, bounded per-process memory),
and reassemble generically — the math below is proved once; per-LP shard
files contain only literals and `by decide`:

- `checkDualBase` — everything except the column loop;
- `checkDualCols lp Y D s len` — the column loop over `[s, s + len)`;
- `checkDualColShards lp Y D n k count` — shards `count-1, …, 0` (shard `i`
  covers `[i·k, i·k + min k (n - i·k))`), chained by `&&`;
- `checkDual_of_shards` — reassembly into `checkDual lp Y D G = true`,
  given coverage `lp.numVars ≤ count * k`.

The checker functions stay structural recursions on the support lists, so
each shard's `decide` needs no well-founded recursion and reduces fast. -/

/-! ## Small pilot cases (kernel `decide` only, no `native_decide`)

### Case 1: max x+y s.t. 2x+y ≤ 4, x+2y ≤ 5 (optimum 3)

The tight rational dual is `y = (1/3, 1/3)`, `γ = 3`; its integerized form
is `Y = (1,1)`, `D = 3`, `G = 9` (checker: `AᵀY = (3,3) ≥ 3c`, `bᵀY = 9 ≤ G`).
The loose dual `y = (1,1)`, `γ = 9` is the `D = 1` certificate with the same
`Y`. The primal point `x = (1,2)` attains the optimum. -/

/-! ### Case 2: max x s.t. x ≤ 5 (one variable, one constraint) -/

/-! ### Case 3: the sharded path on `exLP` (same certificate, k = 1, 2 shards)

Locks the sharded-checking API used by `socert.py --shard-cols`: base checks
and the shard chain are closed independently, then reassembled by
`checkDual_of_shards`; the shard chain links are term-mode (`Bool.and_eq_true_iff.mpr`)
so assembly is O(#shards), not a kernel re-evaluation. -/

theorem getD_map' {α β : Type*} (f : α → β) (dα : α) (dβ : β)
    (hf : f dα = dβ) (l : List α) (i : ℕ) :
    (l.map f).getD i dβ = f (l.getD i dα) := by
  induction l generalizing i with
  | nil => cases i <;> exact hf.symm
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih i

end Kepler.LP
end

/-! ### Section: `ColMajor` -/
section
namespace Kepler.LP

/-! ## Column-major LP data -/

/-- A sparse matrix column: pairs `(row index i, coefficient A_ij)`.
Duplicates are allowed and summed by the `SparseI.get` semantics. -/
abbrev ColI := SparseI

/-- Column-major LP: `max cᵀx s.t. A·x ≤ b, x ≥ 0`, stored as one
`(objective coefficient, sparse column)` pair per variable plus the dense
right-hand side. Sizes are read off the lists (`cs.length` variables,
`b.length` rows); absent entries mean coefficient `0`. -/
structure LPCM where
  /-- per variable: objective coefficient `cⱼ` and the sparse column `Aⱼ` -/
  cs : List (Int × ColI)
  /-- dense right-hand side, one entry per row -/
  b : List Int
deriving Repr

instance : Inhabited LPCM := ⟨⟨[], []⟩⟩

/-- Objective coefficient of variable `j`. -/
def objCoeff (lp : LPCM) (j : ℕ) : Int := (lp.cs.getD j default).1

/-- Column `j` of the constraint matrix (the zero column when absent). -/
def LPCM.col (lp : LPCM) (j : ℕ) : ColI := (lp.cs.getD j default).2

/-- Entry `A_ij` of the matrix described by the column-major data. -/
def cmEntry (lp : LPCM) (i j : ℕ) : Int := (LPCM.col lp j).get i

/-! ## Helper lemmas about `List.getD` -/

theorem getD_eq_default_of_le {α : Type*} [Inhabited α] :
    ∀ (l : List α) (j : ℕ), l.length ≤ j → l.getD j default = default
  | [], _, _ => rfl
  | _ :: t, j + 1, h => by
      have h' : t.length ≤ j := Nat.le_of_succ_le_succ h
      simpa using getD_eq_default_of_le t j h'

theorem getD_take {α : Type*} :
    ∀ (l : List α) (d : α) (n i : ℕ), i < n →
      (l.take n).getD i d = l.getD i d := by
  intro l d n i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi,
    List.getD_eq_getElem?_getD]

/-! ## Complete binary trees of ints (kernel-friendly indexed access) -/

/-- Complete binary tree of `Int` leaves. Indexed access `ITree.getF` is
parameterized by the intended depth and descends by index bits, costing
O(depth) kernel steps instead of `List.getD`'s O(index). Malformed shapes
are harmless: they cannot pass `fullB`, which is part of every checked
conjunction. -/
inductive ITree where
  | leaf : Int → ITree
  | node : ITree → ITree → ITree

/-- Is `t` a full binary tree of depth `d` (i.e. exactly `2^d` leaves)? -/
def ITree.fullB : ℕ → ITree → Bool
  | 0, .leaf _ => true
  | 0, .node _ _ => false
  | _ + 1, .leaf _ => false
  | d + 1, .node l r => ITree.fullB d l && ITree.fullB d r

/-- Indexed access by depth-parameterized descent. -/
def ITree.getF : ℕ → ITree → ℕ → Int
  | 0, .leaf v, _ => v
  | 0, .node _ _, i => Int.ofNat i % 2 -- junk shape; rejected by `fullB 0`
  | _ + 1, .leaf v, _ => v             -- junk shape; rejected by `fullB (_+1)`
  | d + 1, .node l r, i =>
    let m := 2 ^ d
    if i < m then ITree.getF d l i else ITree.getF d r (i - m)

/-- Build the full depth-`d` tree holding `l`'s entries (zero-padded; a
longer `l` is truncated). Used only transiently inside `decide`s. -/
def ITree.ofList : List Int → ℕ → ITree
  | l, 0 => .leaf (l.getD 0 0)
  | l, d + 1 =>
    let m := 2 ^ d
    .node (.ofList (l.take m) d) (.ofList (l.drop m) d)

/-- All leaves nonnegative (the `Y ≥ 0` check). -/
def ITree.allPos : ITree → Bool
  | .leaf v => rleI 0 v
  | .node l r => ITree.allPos l && ITree.allPos r

/-- Flattening — used only on the proof side, never in checked computations. -/
def ITree.toList : ITree → List Int
  | .leaf v => [v]
  | .node l r => ITree.toList l ++ ITree.toList r

@[simp] theorem ITree.toList_leaf (v : Int) :
    (ITree.leaf v : ITree).toList = [v] := rfl

@[simp] theorem ITree.toList_node (l r : ITree) :
    (ITree.node l r : ITree).toList = l.toList ++ r.toList := rfl

theorem ITree.fullB_iff_toList_len :
    ∀ (d : ℕ) (t : ITree), ITree.fullB d t = true → t.toList.length = 2 ^ d := by
  intro d
  induction d with
  | zero =>
    intro t hf
    cases t with
    | leaf v =>
      simp only [ITree.fullB] at hf
      simp
    | node l r => simp [ITree.fullB] at hf
  | succ d ih =>
    intro t hf
    cases t with
    | leaf v => simp [ITree.fullB] at hf
    | node l r =>
      simp only [ITree.fullB, Bool.and_eq_true] at hf
      obtain ⟨hl, hr⟩ := hf
      have ihl := ih l hl
      have ihr := ih r hr
      simp only [ITree.toList_node, ihl, ihr, List.length_append, pow_succ]
      omega

/-- **Bridge lemma**: depth-parameterized tree access agrees with `getD` on
the flattened list. -/
theorem ITree.getF_bridge :
    ∀ (d : ℕ) (t : ITree), ITree.fullB d t = true →
      ∀ i, i < 2 ^ d → (t.toList.getD i 0 : Int) = ITree.getF d t i := by
  intro d
  induction d with
  | zero =>
    intro t hf i hi
    cases t with
    | leaf v =>
      simp only [ITree.fullB] at hf
      simp only [pow_zero, Nat.lt_one_iff] at hi
      subst hi
      rfl
    | node l r => simp [ITree.fullB] at hf
  | succ d ih =>
    intro t hf i hi
    cases t with
    | leaf v => simp [ITree.fullB] at hf
    | node l r =>
      simp only [ITree.fullB, Bool.and_eq_true] at hf
      obtain ⟨hl, hr⟩ := hf
      have hll : l.toList.length = 2 ^ d := ITree.fullB_iff_toList_len d l hl
      have hrl : r.toList.length = 2 ^ d := ITree.fullB_iff_toList_len d r hr
      show ((ITree.toList (ITree.node l r)).getD i 0 : Int) =
        (if i < 2 ^ d then ITree.getF d l i else ITree.getF d r (i - 2 ^ d))
      rw [ITree.toList_node]
      rcases Nat.lt_or_ge i (2 ^ d) with hlt | hge
      · have hi' : i < l.toList.length := by omega
        rw [List.getD_append (α := Int) l.toList r.toList 0 i hi', ite_eq_left hlt]
        exact ih l hl i hlt
      · have hni : l.toList.length ≤ i := by omega
        have hin : i - 2 ^ d < 2 ^ d := by
          have := ITree.fullB_iff_toList_len d r hr
          omega
        have hx := List.getD_append_right (α := Int) l.toList r.toList 0 i hni
        rw [hx, ite_eq_right (by omega), hll]
        exact ih r hr (i - 2 ^ d) hin

/-- Positivity transport: a passing `allPos` makes every entry of the
flattened list nonnegative. -/
theorem ITree.allPos_list :
    ∀ (t : ITree), ITree.allPos t = true → ∀ v ∈ t.toList, 0 ≤ v := by
  intro t
  induction t with
  | leaf v =>
    intro h v' hv'
    simp only [ITree.allPos, rleI] at h
    simp only [ITree.toList_leaf, List.mem_singleton] at hv'
    subst hv'
    exact of_decide_eq_true h
  | node l r ihl ihr =>
    intro h v' hv'
    simp only [ITree.allPos, Bool.and_eq_true] at h
    simp only [ITree.toList_node, List.mem_append] at hv'
    rcases hv' with hmem | hmem
    · exact ihl h.1 v' hmem
    · exact ihr h.2 v' hmem

/-! ## Checked computations against the tree

All accesses are **guard-clamped** at `n = b.length`: positions `≥ n` read
as `0`, so tree padding beyond the real rows is inert — the certificate's
effective dual vector is `padTake`, the `n`-prefix of the flattening
zero-padded to `2^d`. Without clamping, nonzero padding leaves could break
the weak-duality chain on phantom rows. -/

/-- Guarded access: positions `≥ n` read as `0`. -/
def ITree.getPad (d : ℕ) (t : ITree) (n : ℕ) (i : ℕ) : Int :=
  if i < n then ITree.getF d t i else 0

/-- Semantic dual vector: `ITree.getPad` evaluated on the index range
`0…2^d-1`, as a list (proof side only). -/
def padTake (d n : ℕ) (t : ITree) : List Int :=
  (List.range (2 ^ d)).map fun i => ITree.getPad d t n i

theorem padTake_len (d n : ℕ) (t : ITree) :
    (padTake d n t).length = 2 ^ d := by
  simp [padTake, List.length_map, List.length_range]

theorem mapRange_getD {α : Type*} :
    ∀ (m : ℕ) (f : ℕ → α) (d : α) (i : ℕ), i < m →
      (List.map f (List.range m)).getD i d = f i := by
  intro m
  induction m with
  | zero => intro f d i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro f d i hi
    have hlen : (List.map f (List.range m)).length = m := by
      simp [List.length_map, List.length_range]
    rw [List.range_succ, List.map_append]
    rcases Nat.lt_or_ge i m with hlt | hge
    · have hx1 : (List.map f (List.range m) ++ List.map f [m]).getD i d =
        (List.map f (List.range m)).getD i d :=
        List.getD_append _ _ _ i (by rw [hlen]; exact hlt)
      rw [hx1, ih f d i hlt]
    · have him : i = m := by omega
      have hx2 : (List.map f (List.range m) ++ List.map f [m]).getD i d =
          (List.map f [m]).getD (i - (List.map f (List.range m)).length) d :=
        List.getD_append_right _ _ _ i (by rw [him, hlen])
      rw [hx2, him, hlen, Nat.sub_self, List.map_cons, List.map_nil,
        List.getD_cons_zero]

theorem padTake_get (d n : ℕ) (t : ITree) (i : ℕ) (hi : i < 2 ^ d) :
    (padTake d n t).getD i 0 = ITree.getPad d t n i := by
  rw [padTake, mapRange_getD _ _ 0 i hi]

/-- Guarded access agrees with the semantic dual vector everywhere. -/
theorem getPad_eq (d n : ℕ) (t : ITree)
    (_hf : ITree.fullB d t = true) (hn : n ≤ 2 ^ d) (i : ℕ) :
    ITree.getPad d t n i = (padTake d n t).getD i 0 := by
  rcases Nat.lt_or_ge i (2 ^ d) with h2 | h2
  · rw [padTake_get d n t i h2]
  · rw [ITree.getPad, ite_eq_right (by omega)]
    exact Eq.symm (getD_eq_default_of_le (α := Int) (padTake d n t) i
      (by rw [padTake_len]; exact h2))

/-- Sparse column times tree-held dual vector: `Σ_{(i,a) ∈ col} a·Yᵢ`
(padding clamped to zero). -/
def dotCTP (d : ℕ) (n : ℕ) (col : ColI) (t : ITree) : Int :=
  col.foldr (fun p acc => p.2 * ITree.getPad d t n p.1 + acc) 0

/-- Dense right-hand side times tree-held dual vector: `Σᵢ bᵢ·Yᵢ`
(single index-threaded pass, padding clamped to zero). -/
def bDotTP (d n : ℕ) (b : List Int) (t : ITree) (s : ℕ) : Int :=
  match b with
  | [] => 0
  | x :: bs => x * ITree.getPad d t n s + bDotTP d n bs t (s + 1)

/-- Everything except the column loop. -/
def checkDualCMTBase (lp : LPCM) (d : ℕ) (yt : ITree) (D : ℕ) (G : Int) : Bool :=
  decide (0 < D) &&
  decide (lp.b.length ≤ 2 ^ d) &&
  decide (ITree.fullB d yt = true) &&
  lp.cs.all (fun p => SparseI.wf p.2 lp.b.length) &&
  ITree.allPos yt &&
  rleI (bDotTP d lp.b.length lp.b yt 0) G

/-- The column inequalities `D·cⱼ ≤ (AᵀY)ⱼ`: one linear pass over the
support — this is the whole point of the transposed layout. -/
def checkDualCMTCols (lp : LPCM) (d : ℕ) (yt : ITree) (D : ℕ) : Bool :=
  lp.cs.all (fun p => rleI ((D : Int) * p.1) (dotCTP d lp.b.length p.2 yt))

/-- Dual certificate checker for the integerized certificate `(Y, D, G)`
representing the rational dual `y = Y/D` and claimed bound `γ = G/D`;
`yt` is the transient tree holding `Y` (`ITree.ofList certY d`). -/
def checkDualCMT (lp : LPCM) (d : ℕ) (yt : ITree) (D : ℕ) (G : Int) : Bool :=
  checkDualCMTBase lp d yt D G && checkDualCMTCols lp d yt D

/-! ## Bridges from the checked layer to rational semantics -/

/-! ## Soundness (direct weak duality) -/

/-! ## Flat (lockstep) base checker — avoids the tree-index bottleneck

The tree-indexed `bDotTP` costs O(depth) per access, and threading `s+1`
through the recursion builds a unary `Nat.succ` chain that makes each
`getPad` comparison O(s): the whole `bᵀY` pass becomes quadratic in the
number of rows (measured ~146 s on the 3882-row pilot).  The dual vector
is available as a plain list, so `bᵀY` is just the lockstep dense product
`dotLI b certY` (O(n), no indexing).  `checkDualCMTBaseFlat` presents the
base conjuncts against the flat vector; it is a strengthening of the
tree-indexed base on the transient tree `ITree.ofList certY d`, so
soundness reuses `checkDualCMT_sound` verbatim via
`checkDualCMTBaseFlat_implies_tree`.  The column loop still uses the tree
(`dotCTP`), whose sparse entries carry *literal* row indices — no unary-chain
buildup there. -/

theorem drop_cons_of_lt : ∀ (l : List Int) (s : ℕ), s < l.length →
    l.drop s = l.getD s 0 :: l.drop (s + 1) := by
  intro l
  induction l with
  | nil =>
    intro s hs
    simp at hs
  | cons y ys ih =>
    intro s
    cases s with
    | zero =>
      intro hs
      simp
    | succ s =>
      intro hs
      have hs' : s < ys.length := by simpa using hs
      have hrec := ih s hs'
      have hget : (y :: ys).getD (s + 1) 0 = ys.getD s 0 := by
        rw [List.getD_cons_succ]
      rw [List.drop_succ_cons]
      rw [hget, hrec]
      rfl

theorem getD_take_eq (l : List Int) (n i : ℕ) (hi : i < n) :
    (l.take n).getD i 0 = l.getD i 0 := by
  exact getD_take l 0 n i hi

theorem getD_drop_eq (l : List Int) (m i : ℕ) (hm : m ≤ i) :
    (l.drop m).getD (i - m) 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_drop]
  have h : m + (i - m) = i := Nat.add_sub_cancel' hm
  rw [h]

theorem getF_ofList (d : ℕ) (certY : List Int) (i : ℕ) (hi : i < 2 ^ d) :
    ITree.getF d (ITree.ofList certY d) i = certY.getD i 0 := by
  induction d generalizing certY i with
  | zero =>
    simp only [ITree.ofList, ITree.getF, pow_zero] at hi ⊢
    cases i with
    | zero => rfl
    | succ i => simp at hi
  | succ d ih =>
    have him : i < 2 ^ (d + 1) := hi
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
    rcases Nat.lt_or_ge i (2 ^ d) with hlt | hge
    · simp only [ITree.ofList, ITree.getF, ite_eq_left hlt]
      rw [ih (certY.take (2 ^ d)) i hlt]
      exact getD_take_eq certY (2 ^ d) i hlt
    · have hsub : i - 2 ^ d < 2 ^ d := by
        have hi' : i < 2 ^ d + 2 ^ d := by simpa [hpow] using him
        omega
      simp only [ITree.ofList, ITree.getF, ite_eq_right (not_lt_of_ge hge)]
      rw [ih (certY.drop (2 ^ d)) (i - 2 ^ d) hsub]
      exact getD_drop_eq certY (2 ^ d) i hge

theorem getPad_ofList (d n : ℕ) (certY : List Int) (i : ℕ) (hi : i < n)
    (hco : n ≤ 2 ^ d) :
    ITree.getPad d (ITree.ofList certY d) n i = certY.getD i 0 := by
  rw [ITree.getPad, ite_eq_left hi]
  exact getF_ofList d certY i (lt_of_lt_of_le hi hco)

theorem bDotTP_drop_eq (d n : ℕ) (certY : List Int) (b : List Int) (s : ℕ)
    (hs : s + b.length = n) (hco : n ≤ 2 ^ d) (hc : n = certY.length) :
    bDotTP d n b (ITree.ofList certY d) s = dotLI b (certY.drop s) := by
  revert s
  induction b with
  | nil =>
    intro s hs
    simp [bDotTP, dotLI]
  | cons x bs ih =>
    intro s hs
    have hs_lt : s < n := by
      have hsbl : s + (bs.length + 1) = n := by simpa using hs
      omega
    have hs_len : s < certY.length := by rwa [← hc]
    have hds : certY.drop s = certY.getD s 0 :: certY.drop (s + 1) :=
      drop_cons_of_lt certY s hs_len
    have hs' : (s + 1) + bs.length = n := by
      have hsbl : s + (bs.length + 1) = n := by simpa using hs
      omega
    rw [show bDotTP d n (x :: bs) (ITree.ofList certY d) s =
        x * ITree.getPad d (ITree.ofList certY d) n s + bDotTP d n bs (ITree.ofList certY d) (s + 1) by rfl]
    rw [getPad_ofList d n certY s hs_lt hco]
    rw [hds]
    rw [show dotLI (x :: bs) (certY.getD s 0 :: certY.drop (s + 1)) =
        x * certY.getD s 0 + dotLI bs (certY.drop (s + 1)) by rfl]
    have hrec := ih (s + 1) hs'
    rw [hrec]

theorem bDotTP_ofList_eq (d n : ℕ) (certY : List Int) (b : List Int)
    (h : b.length = n) (hco : n ≤ 2 ^ d) (hc : n = certY.length) :
    bDotTP d n b (ITree.ofList certY d) 0 = dotLI b certY := by
  rw [bDotTP_drop_eq d n certY b 0 (by simpa using h) hco hc]
  simp

theorem ofList_fullB (d : ℕ) (l : List Int) :
    ITree.fullB d (ITree.ofList l d) = true := by
  induction d generalizing l with
  | zero => simp [ITree.ofList, ITree.fullB]
  | succ d ih =>
    simp only [ITree.ofList, ITree.fullB, ih, Bool.and_self]

theorem allPos_ofList (d : ℕ) (certY : List Int)
    (h : certY.all (fun v => rleI 0 v) = true) :
    ITree.allPos (ITree.ofList certY d) = true := by
  induction d generalizing certY with
  | zero =>
    simp only [ITree.ofList, ITree.allPos]
    by_cases hlen : certY.length = 0
    · have hd : certY.getD 0 0 = 0 := by
        simpa using (getD_eq_default_of_le (α := Int) certY 0 (by simpa using hlen))
      rw [hd]
      rfl
    · have hlt : 0 < certY.length := Nat.pos_of_ne_zero hlen
      have hmem : certY.getD 0 0 ∈ certY := getD_mem_of_lt hlt
      exact (List.all_eq_true.mp h (certY.getD 0 0) hmem)
  | succ d ih =>
    simp only [ITree.ofList, ITree.allPos, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply ih
      rw [List.all_eq_true]
      intro v hv
      exact List.all_eq_true.mp h v (List.mem_of_mem_take hv)
    · apply ih
      rw [List.all_eq_true]
      intro v hv
      exact List.all_eq_true.mp h v (List.mem_of_mem_drop hv)

/-! ## Flat (lockstep) base checker — avoids the tree-index bottleneck

The tree-indexed `bDotTP` costs O(depth) per access, and threading `s+1`
through the recursion builds a unary `Nat.succ` chain that makes each
`getPad` comparison O(s): the whole `bᵀY` pass becomes quadratic in the
number of rows (measured ~146 s on the 3882-row pilot).  The dual vector
is available as a plain list, so `bᵀY` is just the lockstep dense product
`dotLI b certY` (O(n), no indexing).  `checkDualCMTBaseFlat` presents the
base conjuncts against the flat vector; it is a strengthening of the
tree-indexed base on the transient tree `ITree.ofList certY d`, so
soundness reuses `checkDualCMT_sound` verbatim via
`checkDualCMTBaseFlat_implies_tree`.  The column loop still uses the tree
(`dotCTP`), whose sparse entries carry *literal* row indices — no unary-chain
buildup there. -/

/-- Flat base checker: `D > 0`, sizes, coverage, well-formedness,
`certY ≥ 0` (flat), and the lockstep bound `bᵀcertY ≤ G`. -/
def checkDualCMTBaseFlat (lp : LPCM) (d : ℕ) (certY : List Int) (D : ℕ) (G : Int) : Bool :=
  decide (0 < D) &&
  decide (certY.length = lp.b.length) &&
  decide (lp.b.length ≤ 2 ^ d) &&
  lp.cs.all (fun p => SparseI.wf p.2 lp.b.length) &&
  certY.all (fun v => rleI 0 v) &&
  rleI (dotLI lp.b certY) G

/-- Full flat-base checker: `checkDualCMTBaseFlat` + the tree column loop. -/
def checkDualCMTF (lp : LPCM) (d : ℕ) (yt : ITree) (certY : List Int) (D : ℕ) (G : Int) : Bool :=
  checkDualCMTBaseFlat lp d certY D G && checkDualCMTCols lp d yt D

/-- The flat base implies the tree-indexed base on the `ofList` tree. -/
theorem checkDualCMTBaseFlat_implies_tree (lp : LPCM) (d : ℕ) (certY : List Int)
    (D : ℕ) (G : Int) (h : checkDualCMTBaseFlat lp d certY D G = true) :
    checkDualCMTBase lp d (ITree.ofList certY d) D G = true := by
  simp only [checkDualCMTBaseFlat, Bool.and_eq_true] at h
  rcases h with ⟨h1, hbT⟩
  rcases h1 with ⟨h2, hpos⟩
  rcases h2 with ⟨h3, hwf⟩
  rcases h3 with ⟨h4, hcov⟩
  rcases h4 with ⟨hD, hlen⟩
  simp only [checkDualCMTBase, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨hD, hcov⟩, (ofList_fullB d certY).symm ▸ by decide⟩, hwf⟩,
    allPos_ofList d certY hpos⟩, ?_⟩
  have hlenb : lp.b.length = certY.length := by
    rw [← of_decide_eq_true hlen]
  have hb' : rleI (bDotTP d lp.b.length lp.b (ITree.ofList certY d) 0) G = true := by
    rw [bDotTP_ofList_eq d lp.b.length certY lp.b (by rfl) (of_decide_eq_true hcov) hlenb]
    exact hbT
  exact hb'

/-! ## Small pilot case (kernel `decide` only)

`exLP` from `Cert.lean` (max x+y s.t. 2x+y ≤ 4, x+2y ≤ 5) transposed by hand:
columns paired with objective coefficients, `b = [4, 5]`, tight integerized
certificate `(Y, D, G) = ([1,1], 3, 9)`, transient tree depth 2. Locks the
column-major API end-to-end, including the two-decide decomposition and the
padding-inertness guarantee. -/

/-! ### The flat-base checker on the same small pilot

`exCM` re-verified through `checkDualCMTF`: the base conjuncts against the
flat `certY` (lockstep `dotLI`), the column loop through the transient tree.
Locks the flat API used by `socert.py --col-major` (the O(n) base pass). -/

end Kepler.LP
end
