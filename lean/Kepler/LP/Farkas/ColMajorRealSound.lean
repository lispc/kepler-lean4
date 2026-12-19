-- Consolidated from: PackedCheck, PinKit, ColMajorRealSound
module

public import Kepler.LP.ColMajor
public import Kepler.LP.LPSchema
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! ### Section: `PackedCheck` -/
section
namespace LpSparseCheck

open Kepler.Text.LP

/-! ## §1 Data carrier (column-major sparse; chunked multipliers) -/

/-- Sparse Farkas core: per-column sparse supports `(row, coefficient)` (sorted,
    strictly increasing row index), parallel `rhs` per row, and the row
    multipliers in chunks of 32 (last chunk zero-padded to 32). -/
structure LpFarkasCoreSp where
  /-- columns; entry `(row, coef)` with 10^p-scaled integer coefficient -/
  cols : List (List (Nat × Int))
  /-- right-hand sides, per row -/
  rhs : List Int
  /-- Farkas multipliers (nonnegative), 32 per chunk, last chunk padded with 0 -/
  mults : List (List Nat)
  deriving DecidableEq

/-- Coefficient of row `j` in sparse column `c` (0 if absent). -/
def spLookup (c : List (Nat × Int)) (j : Nat) : Int :=
  match c.find? (fun p => p.1 == j) with
  | some p => p.2
  | none => 0

/-- Dense image of a sparse column (`n` rows; absent rows read 0). -/
def spDense (c : List (Nat × Int)) (n : Nat) : List Int :=
  (List.range n).map (fun j => spLookup c j)

/-- Multiplier of row `j` from the chunked table (0 past the last full slot). -/
def chunkGet (cs : List (List Nat)) (j : Nat) : Nat :=
  (cs.getD (j / 32) []).getD (j % 32) 0

/-- Dense multiplier vector (`n` rows) read from the chunked table. -/
def multsFlat (cs : List (List Nat)) (n : Nat) : List Nat :=
  (List.range n).map (fun j => chunkGet cs j)

/-- Flat-multiplier column dot (proof-side mirror of the checker's `spDot`). -/
def spDotF : List (Nat × Int) → List Nat → Int
  | [], _ => 0
  | (j, a) :: c, ms => a * (ms.getD j 0 : Int) + spDotF c ms

/-- Sparse column · multiplier sum `∑_{(j,a) ∈ c} a · mⱼ` (kernel-evaluable;
    multiplier read is a chunk lookup). -/
def spDot : List (Nat × Int) → List (List Nat) → Int
  | [], _ => 0
  | (j, a) :: c, cs => a * (chunkGet cs j : Int) + spDot c cs

/-- Strictly increasing row indices (Bool, structural, kernel-evaluable). -/
def sortedRows : List (Nat × Int) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => decide (p.1 < q.1) && sortedRows (q :: rest)

/-! ## §2 Sortedness lemmas -/

theorem sortedRows_single (p : Nat × Int) : sortedRows [p] = true := rfl

theorem sortedRows_cons_cons {p q : Nat × Int} {rest : List (Nat × Int)}
    (h : sortedRows (p :: q :: rest) = true) :
    p.1 < q.1 ∧ sortedRows (q :: rest) = true := by
  simp only [sortedRows, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem sortedRows_tail {p : Nat × Int} :
    ∀ {rest : List (Nat × Int)}, sortedRows (p :: rest) = true → sortedRows rest = true
  | [], _ => rfl
  | _ :: _, h => (sortedRows_cons_cons h).2

/-- The head row index is strictly below every later row index. -/
theorem sortedRows_head_lt {p : Nat × Int} :
    ∀ {rest : List (Nat × Int)}, sortedRows (p :: rest) = true → ∀ q ∈ rest, p.1 < q.1
  | [], _, q, hq => by simp at hq
  | q :: rest, h, r, hr => by
      have h1 := (sortedRows_cons_cons h).1
      have h2 := (sortedRows_cons_cons h).2
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact h1
      · exact Nat.lt_trans h1 (sortedRows_head_lt h2 r hr')

/-! ## §3 Lookup lemmas -/

theorem spLookup_cons (p : Nat × Int) (c : List (Nat × Int)) (j : Nat) :
    spLookup (p :: c) j = if p.1 == j then p.2 else spLookup c j := by
  simp only [spLookup, List.find?_cons]
  cases p.1 == j <;> simp

/-- Lookup in a column whose rows are all strictly above `j0` is 0. -/
theorem spLookup_eq_zero_of_gt {j0 : Nat} :
    ∀ {c : List (Nat × Int)}, (∀ p ∈ c, j0 < p.1) → spLookup c j0 = 0
  | [], _ => rfl
  | p :: c, h => by
      rw [spLookup_cons]
      have hlt : j0 < p.1 := h p List.mem_cons_self
      have hne : (p.1 == j0) = false := by
        rw [beq_eq_false_iff_ne]
        omega
      rw [hne]
      simp only [Bool.false_eq_true, ite_false]
      exact spLookup_eq_zero_of_gt (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- Dense image length. -/
theorem spDense_length (c : List (Nat × Int)) (n : Nat) : (spDense c n).length = n := by
  simp [spDense]

/-- Dense image lookup = sparse lookup (in range). -/
theorem spDense_getD (c : List (Nat × Int)) (n j : Nat) (hj : j < n) :
    (spDense c n).getD j 0 = spLookup c j := by
  rw [spDense, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa [spDense] using hj)]
  simp only [Option.getD_some]
  rw [List.getElem_map, List.getElem_range]

/-- Flat multiplier vector lookup = chunk lookup (in range). -/
theorem multsFlat_getD (cs : List (List Nat)) (n j : Nat) (hj : j < n) :
    (multsFlat cs n).getD j 0 = chunkGet cs j := by
  rw [multsFlat, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa [multsFlat] using hj)]
  simp only [Option.getD_some]
  rw [List.getElem_map, List.getElem_range]

/-! ## §4 Core dot product in Finset form -/

theorem coreColDot_eq_sum (a : List Int) (ms : List Nat) :
    coreColDot a ms = ∑ j ∈ Finset.range a.length, (ms.getD j 0 : Int) * (a.getD j 0) := by
  induction a generalizing ms with
  | nil =>
      cases ms with
      | nil => simp [coreColDot]
      | cons m ms => simp [coreColDot]
  | cons x xs ih =>
      cases ms with
      | nil =>
          have h0 : coreColDot (x :: xs) [] = 0 := by simp [coreColDot]
          rw [h0, List.length_cons, Finset.sum_range_succ']
          simp
      | cons m ms =>
          have h0 : coreColDot (x :: xs) (m :: ms) = x * (m : Int) + coreColDot xs ms := by
            simp [coreColDot]
          rw [h0, ih ms, List.length_cons, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          ring

/-! ## §5 Support identity: sparse column dot = dense column dot -/

/-- **Support identity**: for a strictly increasing, in-range sparse column, the
    sparse (flat) multiplier sum equals the dense column dot product. -/
theorem spDense_dot_eq_spDotF (c : List (Nat × Int)) (n : Nat) (ms : List Nat)
    (hsorted : sortedRows c = true) (hbound : ∀ p ∈ c, p.1 < n) :
    coreColDot (spDense c n) ms = spDotF c ms := by
  induction c with
  | nil =>
      rw [spDotF, coreColDot_eq_sum, spDense_length]
      apply Finset.sum_eq_zero
      intro j hj
      rw [spDense_getD [] n j (Finset.mem_range.mp hj)]
      have hz : spLookup ([] : List (Nat × Int)) j = 0 := rfl
      rw [hz, Int.mul_zero]
  | cons p rest ih =>
      have hrest_sorted : sortedRows rest = true := sortedRows_tail hsorted
      have hrest_bound : ∀ q ∈ rest, q.1 < n :=
        fun q hq => hbound q (List.mem_cons_of_mem _ hq)
      have hhead : ∀ q ∈ rest, p.1 < q.1 := sortedRows_head_lt hsorted
      have hzero : spLookup rest p.1 = 0 := spLookup_eq_zero_of_gt hhead
      have hj0 : p.1 < n := hbound p List.mem_cons_self
      have hsum_rest :
          (∑ j ∈ Finset.range n, (ms.getD j 0 : Int) * spLookup rest j) = spDotF rest ms := by
        rw [← ih hrest_sorted hrest_bound, coreColDot_eq_sum, spDense_length]
        apply Finset.sum_congr rfl
        intro j hj
        rw [spDense_getD rest n j (Finset.mem_range.mp hj)]
      have hstep :
          (∑ j ∈ Finset.range n, (ms.getD j 0 : Int) * spLookup (p :: rest) j)
            = (ms.getD p.1 0 : Int) * p.2
              + (∑ j ∈ Finset.range n, (ms.getD j 0 : Int) * spLookup rest j) := by
        have h1 : ∀ j, (ms.getD j 0 : Int) * spLookup (p :: rest) j
            = (if p.1 = j then (ms.getD j 0 : Int) * p.2 else 0)
              + (ms.getD j 0 : Int) * spLookup rest j := by
          intro j
          rw [spLookup_cons]
          by_cases h : p.1 = j
          · subst h
            have hb : (p.1 == p.1) = true := by rw [beq_iff_eq]
            rw [ite_eq_left hb, ite_eq_left rfl, hzero]
            simp
          · have hb : (p.1 == j) = false := by rw [beq_eq_false_iff_ne]; exact h
            have hbf : ¬ ((p.1 == j) = true) := by rw [hb]; simp
            rw [ite_eq_right hbf, ite_eq_right h, zero_add]
        rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib,
          Finset.sum_ite_eq]
        rw [ite_eq_left (Finset.mem_range.mpr hj0)]
      have hpt2 :
          (∑ j ∈ Finset.range n, (ms.getD j 0 : Int) * (spDense (p :: rest) n).getD j 0)
            = (∑ j ∈ Finset.range n, (ms.getD j 0 : Int) * spLookup (p :: rest) j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [spDense_getD (p :: rest) n j (Finset.mem_range.mp hj)]
      rw [spDotF, coreColDot_eq_sum, spDense_length, hpt2, hstep, hsum_rest]
      ring

/-- Flat-multiplier dot = chunk-lookup dot (same row multipliers, in range). -/
theorem spDotF_eq_spDot (c : List (Nat × Int)) (cs : List (List Nat)) (n : Nat)
    (hbound : ∀ p ∈ c, p.1 < n) :
    spDotF c (multsFlat cs n) = spDot c cs := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
      have hp : p.1 < n := hbound p List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < n :=
        fun q hq => hbound q (List.mem_cons_of_mem _ hq)
      simp only [spDotF, spDot, multsFlat_getD cs n p.1 hp, ih hrest]

/-! ## §6 Sparse checker and bridge to the landed checker -/

/-- Per-column invariants: sorted rows and in-range row indices. -/
def spColOk (nrows : Nat) (c : List (Nat × Int)) : Bool :=
  sortedRows c && c.all (fun p => decide (p.1 < nrows))

/-- **O(nnz) sparse Farkas checker**: multiplier coverage + per-column
    sorted/in-range + every sparse column weighted sum zero + rhs weighted sum
    negative.  Kernel-evaluable; column cost is the column's support length. -/
def farkasCheckSp (d : LpFarkasCoreSp) : Bool :=
  decide (d.rhs.length ≤ d.mults.length * 32) &&
  d.cols.all (fun c => spColOk d.rhs.length c) &&
  d.cols.all (fun c => spDot c d.mults == 0) &&
  (coreRhsSum d.rhs (multsFlat d.mults d.rhs.length) < 0)

/-- Scatter the sparse core to the landed dense column-major core. -/
def spToDense (d : LpFarkasCoreSp) : LpFarkasCoreCol :=
  ⟨d.cols.length, d.cols.map (fun c => spDense c d.rhs.length), d.rhs,
    multsFlat d.mults d.rhs.length⟩

/-- `map` getD at an in-range index (local copy; zero API deps). -/
private theorem map_getD {α β : Type} (f : α → β) (d : β) (a : α) :
    ∀ (l : List α) (i : Nat), i < l.length → (l.map f).getD i d = f (l.getD i a) := by
  intro l
  induction l with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons x t ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ k =>
          simp only [List.length_cons] at hi
          simp only [List.map_cons, List.getD_cons_succ]
          exact ih k (by omega)

/-- In-range `getD` membership. -/
private theorem getD_mem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp only [Option.getD_some]
  exact List.getElem_mem h

/-- Column of the scattered dense core at an in-range index. -/
theorem spToDense_cols_getD (d : LpFarkasCoreSp) (i : Nat) (hi : i < d.cols.length) :
    (spToDense d).cols.getD i [] = spDense (d.cols.getD i []) d.rhs.length := by
  simp only [spToDense]
  exact map_getD (fun c => spDense c d.rhs.length) [] [] d.cols i hi

/-- **Bridge**: sparse checker pass ⇒ landed dense checker pass on the scatter. -/
theorem farkasCheckSp_toDense (d : LpFarkasCoreSp) (h : farkasCheckSp d = true) :
    farkasCheckCol (spToDense d) = true := by
  have h' := h
  simp only [farkasCheckSp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  obtain ⟨⟨⟨-, hcolsok⟩, hcolsum⟩, hrhs⟩ := h'
  have hshape : coreShapeCol (spToDense d) = true := by
    rw [coreShapeCol]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · simp [spToDense]
    · simp [spToDense, multsFlat]
    · rw [List.all_eq_true]
      intro c hc
      simp only [spToDense] at hc
      rw [List.mem_map] at hc
      obtain ⟨c0, -, rfl⟩ := hc
      simp [spDense, spToDense]
  have hcol : (List.range (spToDense d).nvars).all
      (fun i => coreColSumCol (spToDense d).cols (spToDense d).mults i == 0) = true := by
    rw [List.all_eq_true]
    intro i hi
    have hi' : i < d.cols.length := by simpa [spToDense] using hi
    have hci_mem : d.cols.getD i [] ∈ d.cols := getD_mem d.cols i [] hi'
    have hok := hcolsok _ hci_mem
    simp only [spColOk, Bool.and_eq_true, List.all_eq_true] at hok
    have hci_of : ∀ p ∈ d.cols.getD i [], p.1 < d.rhs.length :=
      fun p hp => decide_eq_true_eq.mp (hok.2 p hp)
    have hdense : coreColSumCol (spToDense d).cols (spToDense d).mults i
        = spDot (d.cols.getD i []) d.mults := by
      simp only [coreColSumCol]
      rw [spToDense_cols_getD d i hi']
      rw [spDense_dot_eq_spDotF _ _ _ hok.1 hci_of]
      exact spDotF_eq_spDot _ _ _ hci_of
    rw [hdense]
    exact hcolsum _ hci_mem
  have hrhs' : decide (coreRhsSum (spToDense d).rhs (spToDense d).mults < 0) = true := by
    rw [decide_eq_true_eq]
    simpa [spToDense] using hrhs
  simp only [farkasCheckCol, Bool.and_eq_true]
  exact ⟨⟨hshape, hcol⟩, hrhs'⟩

/-! ## §7 Soundness of the sparse system (standard three) -/

/-- Row `j` of the sparse system: `∑ᵢ A[i,j]·wᵢ` (lookup semantics). -/
def spRowSum (d : LpFarkasCoreSp) (j : Nat) (w : Nat → ℚ) : ℚ :=
  ∑ i ∈ Finset.range d.cols.length, ((spLookup (d.cols.getD i []) j : Int) : ℚ) * w i

/-- **Soundness**: checker pass ⇒ no rational assignment satisfies all sparse rows. -/
theorem farkasCheckSp_sound (d : LpFarkasCoreSp) (h : farkasCheckSp d = true)
    (w : Nat → ℚ) :
    ¬ ∀ j < d.rhs.length, spRowSum d j w ≤ (d.rhs.getD j 0 : ℚ) := by
  intro hsat
  have hdense := farkasCheckSp_toDense d h
  apply farkasCheckCol_sound (spToDense d) hdense w
  intro j hj
  have hj' : j < d.rhs.length := by simpa [spToDense] using hj
  have hcongr :
      (∑ i ∈ Finset.range (spToDense d).nvars,
        (((spToDense d).cols.getD i []).getD j 0 : ℚ) * w i)
        = ∑ i ∈ Finset.range d.cols.length,
          ((spLookup (d.cols.getD i []) j : Int) : ℚ) * w i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < d.cols.length := by simpa [spToDense] using (Finset.mem_range.mp hi)
    rw [spToDense_cols_getD d i hi', spDense_getD _ _ _ hj']
  rw [hcongr]
  simpa [spRowSum, spToDense] using hsat j hj'

end LpSparseCheck

/-! ## Packed Sparse Farkas Checker (`LpPackedCheck`) -/

namespace LpPackedCheck

open LpSparseCheck

/-- Zigzag decode: `2k ↦ k`, `2k+1 ↦ -(k+1)`. -/
def unzig (u : Nat) : Int :=
  if u % 2 = 0 then Int.ofNat (u / 2) else Int.negSucc (u / 2)

/-- One-pass entry decoder: `k × (row, coef)` (`Wc = 2^coef-width`). -/
def decEntries (Wc : Nat) (s : Nat) (k : Nat) : List (Nat × Int) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let r := s % 65536
      let s1 := s / 65536
      let u := s1 % Wc
      let s2 := s1 / Wc
      let (rest, s3) := decEntries Wc s2 k
      ((r, unzig u) :: rest, s3)

/-- One-pass column decoder: `k` columns of `count × (row, coef)`. -/
def decCols (Wc : Nat) (s : Nat) (k : Nat) : List (List (Nat × Int)) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let c := s % 65536
      let s1 := s / 65536
      let (es, s2) := decEntries Wc s1 c
      let (rest, s3) := decCols Wc s2 k
      (es :: rest, s3)

/-- One-pass rhs decoder (`k` zigzag fields, `Wr = 2^rhs-width`). -/
def decRhss (Wr : Nat) (s : Nat) (k : Nat) : List Int × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let u := s % Wr
      let s1 := s / Wr
      let (rest, s2) := decRhss Wr s1 k
      (unzig u :: rest, s2)

/-- One-pass multiplier decoder into **chunks of 32** (last chunk padded with 0);
    `k` fields of `Wm = 2^mult-width`, `acc` reversed current chunk, `n` its size. -/
def decMults (Wm : Nat) (s : Nat) (k : Nat) (acc : List Nat) (n : Nat) :
    List (List Nat) × Nat :=
  match k with
  | 0 =>
      if n = 0 then ([], s)
      else ([acc.reverse ++ List.replicate (32 - n) 0], s)
  | k + 1 =>
      let m := s % Wm
      let s1 := s / Wm
      if n + 1 = 32 then
        let (rest, s2) := decMults Wm s1 k [] 0
        ((m :: acc).reverse :: rest, s2)
      else
        decMults Wm s1 k (m :: acc) (n + 1)

/-- **Packed certificate decoder**: header, columns, rhs, multiplier chunks. -/
def decodePacked (Wc Wr Wm : Nat) (s : Nat) : LpFarkasCoreSp :=
  let nr := s % 65536
  let s1 := s / 65536
  let nc := s1 % 65536
  let s2 := s1 / 65536
  let (cols, s3) := decCols Wc s2 nc
  let (rhs, s4) := decRhss Wr s3 nr
  let (mults, _) := decMults Wm s4 nr [] 0
  ⟨cols, rhs, mults⟩

/-- **Packed checker**: decode + the O(nnz) sparse checker. -/
def farkasCheckPacked (Wc Wr Wm : Nat) (s : Nat) : Bool :=
  farkasCheckSp (decodePacked Wc Wr Wm s)

/-- Soundness of the packed check (the decoded sparse system is infeasible). -/
theorem farkasCheckPacked_sound (Wc Wr Wm : Nat) (s : Nat)
    (h : farkasCheckPacked Wc Wr Wm s = true) (w : Nat → ℚ) :
    ¬ ∀ j < (decodePacked Wc Wr Wm s).rhs.length,
      spRowSum (decodePacked Wc Wr Wm s) j w
        ≤ ((decodePacked Wc Wr Wm s).rhs.getD j 0 : ℚ) :=
  farkasCheckSp_sound (decodePacked Wc Wr Wm s) h w

end LpPackedCheck
end

/-! ### Section: `PinKit` -/
section
set_option maxRecDepth 100000

namespace Kepler.LP.M05

open Kepler.LP

/-- Decode `k` columns directly as `(objective, column)` pairs with the
objective coefficient given by the `ln` block `[lnStart, lnStart+lnLen)`. -/
def decCsObj (Wc lnStart lnLen : Nat) (j : Nat) (s : Nat) (k : Nat) :
    List (Int × ColI) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let c := s % 65536
      let s1 := s / 65536
      let (es, s2) := LpPackedCheck.decEntries Wc s1 c
      let (rest, s3) := decCsObj Wc lnStart lnLen (j + 1) s2 k
      ((if lnStart ≤ j ∧ j < lnStart + lnLen then (1 : Int) else 0, es) :: rest, s3)

/-- Decode `k` unsigned multiplier fields directly as `List Int`. -/
def decMultsI (Wm : Nat) (s : Nat) (k : Nat) : List Int × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let m := s % Wm
      let s1 := s / Wm
      let (rest, s2) := decMultsI Wm s1 k
      (Int.ofNat m :: rest, s2)

end Kepler.LP.M05
end

/-! ### Section: `ColMajorRealSound` -/
section
/-- The spike-sum identity over `ℝ` (mirror of `sum_ite_mul_getD`). -/
theorem sum_ite_mul_getDR (n k : ℕ) (b : ℝ) (x : List ℝ) (hk : k < n) :
    ∑ j ∈ Finset.range n, (if j = k then b else 0) * x.getD j 0 = b * x.getD k 0 := by
  have h : ∀ j ∈ Finset.range n, (if j = k then b else 0) * x.getD j 0 =
      if j = k then b * x.getD j 0 else 0 := fun j _ => by
    by_cases hjk : j = k <;> simp [hjk]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hk)]


namespace Kepler.LP

/-- Real-valued dot product of a sparse (integer) vector with a dense real
vector (the ℝ analogue of `SparseI.dotRat`; declared in the landed
`Kepler.LP.SparseI` namespace). -/
def SparseI.dotR (s : SparseI) (x : List ℝ) : ℝ :=
  s.foldr (fun p acc => (p.2 : ℝ) * x.getD p.1 0 + acc) 0

end Kepler.LP

namespace Kepler.LP

/-- Bridge: the real sparse dot product equals the dense `Finset` sum
(mirror of `SparseI.dotRat_eq_sum`). -/
theorem SparseI.dotR_eq_sum (s : SparseI) (x : List ℝ)
    (hwf : ∀ p ∈ s, p.1 < x.length) :
    SparseI.dotR s x = ∑ j ∈ Finset.range x.length, ((s.get j : Int) : ℝ) * x.getD j 0 := by
  induction s with
  | nil => simp [SparseI.dotR, SparseI.get]
  | cons p s ih =>
    obtain ⟨k, b⟩ := p
    have hk : k < x.length := hwf (k, b) List.mem_cons_self
    have hwf' : ∀ q ∈ s, q.1 < x.length := fun q hq => hwf q (List.mem_cons_of_mem _ hq)
    have hget : ∀ j, ((SparseI.get ((k, b) :: s) j : Int) : ℝ) =
        (if j = k then ((b : Int) : ℝ) else 0) + ((SparseI.get s j : Int) : ℝ) := by
      intro j
      by_cases hjk : j = k
      · simp [SparseI.get, List.foldr_cons, hjk, Int.cast_add]
      · have hkj : k ≠ j := fun h => hjk h.symm
        simp [SparseI.get, List.foldr_cons, hjk, hkj]
    show ((b : Int) : ℝ) * x.getD k 0 + SparseI.dotR s x = _
    rw [ih hwf']
    have h2 : ∀ j ∈ Finset.range x.length,
        ((SparseI.get ((k, b) :: s) j : Int) : ℝ) * x.getD j 0 =
          (if j = k then ((b : Int) : ℝ) else 0) * x.getD j 0 +
            ((SparseI.get s j : Int) : ℝ) * x.getD j 0 := by
      intro j _
      rw [hget j, add_mul]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, sum_ite_mul_getDR _ k _ x hk]

end Kepler.LP

namespace Kepler.Text.LP

open Kepler.LP

/-! ## §1 ℝ evaluations of the column-major LP data -/

/-- Real evaluation of constraint row `i` at `x`: `(A·x)ᵢ = Σⱼ A_ij·xⱼ`. -/
def cmRowEvalR (lp : LPCM) (i : ℕ) (x : List ℝ) : ℝ :=
  ∑ j ∈ Finset.range lp.cs.length, ((cmEntry lp i j : Int) : ℝ) * x.getD j 0

/-- Real objective value `cᵀx`. -/
def cmObjR (lp : LPCM) (x : List ℝ) : ℝ :=
  ∑ j ∈ Finset.range lp.cs.length, ((objCoeff lp j : Int) : ℝ) * x.getD j 0

/-- The canonical cast of an integer vector to a real vector. -/
def castLR (x : List Int) : List ℝ := x.map Int.cast

/-- `getD` commutes with the ℝ cast map (specialization of `getD_map'`). -/
theorem getD_castLR (x : List Int) (i : ℕ) :
    (castLR x).getD i 0 = ((x.getD i 0 : Int) : ℝ) := by
  simp only [castLR]
  exact getD_map' (f := Int.cast) (dα := 0) (dβ := 0) Int.cast_zero x i

/-! ## §2 Tree↔vector bridges over ℝ -/

/-- Casting the column·tree product yields the sparse real dot product
against the semantic dual vector (mirror of `dotCTP_cast`). -/
theorem dotCTP_castR (d n : ℕ) (t : ITree)
    (hf : ITree.fullB d t = true) (hn : n ≤ 2 ^ d) :
    ∀ col : ColI, (∀ p ∈ col, p.1 < n) →
      (dotCTP d n col t : ℝ) = SparseI.dotR col (castLR (padTake d n t)) := by
  intro col
  induction col with
  | nil => intro _; simp [dotCTP, SparseI.dotR]
  | cons p col ih =>
    intro hwf
    obtain ⟨k, a⟩ := p
    have hk : k < n := hwf (k, a) List.mem_cons_self
    have hwf' : ∀ q ∈ col, q.1 < n :=
      fun q hq => hwf q (List.mem_cons_of_mem _ hq)
    have hbk : ITree.getPad d t n k = t.toList.getD k 0 := by
      rw [ITree.getPad, ite_eq_left hk]
      exact (ITree.getF_bridge d t hf k (lt_of_lt_of_le hk hn)).symm
    have hto : (castLR (padTake d n t)).getD k 0 =
        ((t.toList.getD k 0 : Int) : ℝ) := by
      rw [getD_castLR]
      rw [padTake_get d n t k (lt_of_lt_of_le hk hn), ITree.getPad, ite_eq_left hk,
        ← ITree.getF_bridge d t hf k (lt_of_lt_of_le hk hn)]
    show ((a * ITree.getPad d t n k + dotCTP d n col t : Int) : ℝ) = _
    rw [Int.cast_add, Int.cast_mul, ih hwf', hbk]
    simp only [SparseI.dotR, List.foldr_cons, hto]

/-- Casting the rhs·tree product yields the dense pairwise sum against the
semantic dual vector (mirror of `bDotTP_cast`). -/
theorem bDotTP_castR (d n : ℕ) (t : ITree) (hf : ITree.fullB d t = true)
    (hn : n ≤ 2 ^ d) :
    ∀ (b : List Int) (s : ℕ), s + b.length ≤ n →
      ((bDotTP d n b t s : Int) : ℝ) =
        ∑ k ∈ Finset.range b.length,
          (((b.getD k 0 : Int) : ℝ)) *
            ((((padTake d n t).getD (s + k) 0 : Int) : ℝ)) := by
  intro b
  induction b with
  | nil => intro s _; simp [bDotTP]
  | cons x bs ih =>
    intro s hs
    have hlen : (x :: bs).length = bs.length + 1 := rfl
    have hs' : s + 1 + bs.length ≤ n := by
      have h1 : s + (bs.length + 1) ≤ n := by rw [← hlen]; exact hs
      omega
    show (((x * ITree.getPad d t n s + bDotTP d n bs t (s + 1) : Int)) : ℝ) = _
    rw [Int.cast_add, Int.cast_mul, ih (s + 1) hs']
    rw [getPad_eq d n t hf hn s]
    rw [hlen, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, Nat.add_zero]
    have hsum : ∀ k ∈ Finset.range bs.length,
        (((bs.getD k 0 : Int) : ℝ)) *
          (((padTake d n t).getD (s + 1 + k) 0 : Int) : ℝ) =
        (((x :: bs).getD (k + 1) 0 : Int) : ℝ) *
          (((padTake d n t).getD (s + (k + 1)) 0 : Int) : ℝ) := by
      intro k hkmem
      have hk1 : (s + 1) + k < n := by
        have h5 := Finset.mem_range.mp hkmem
        omega
      have hb2 : (padTake d n t).getD ((s + 1) + k) 0 =
          ITree.getPad d t n ((s + 1) + k) :=
        padTake_get d n t ((s + 1) + k) (by have := hn; omega)
      have hidx : s + (k + 1) = s + 1 + k := by omega
      rw [List.getD_cons_succ, hidx, hb2]
    rw [Finset.sum_congr rfl hsum, add_comm]

/-! ## §3 Soundness of the (flat) column-major dual checker over ℝ -/

/-- **Soundness of the column-major dual checker over ℝ (weak duality).**
A passing integerized certificate `(Y, D, G)` bounds the objective value of
every real primal-feasible point by `G/D`.  Mirror of `checkDualCMT_sound`
(`ColMajor.lean:440`) with `ℝ` in place of `ℚ`. -/
theorem checkDualCMT_soundR (lp : LPCM) (d : ℕ) (yt : ITree) (D : ℕ) (G : Int)
    (h : checkDualCMT lp d yt D G = true) (x : List ℝ)
    (hxlen : x.length = lp.cs.length)
    (hx0 : ∀ j < lp.cs.length, 0 ≤ x.getD j 0)
    (hxrows : ∀ i < lp.b.length, cmRowEvalR lp i x ≤ (lp.b.getD i 0 : ℝ)) :
    cmObjR lp x ≤ (G : ℝ) / (D : ℝ) := by
  simp only [checkDualCMT, checkDualCMTBase, checkDualCMTCols, Bool.and_eq_true,
    List.all_eq_true, SparseI.wf] at h
  obtain ⟨⟨⟨⟨⟨⟨hD, hcov⟩, hfull⟩, hwf⟩, hpos⟩, hbT⟩, hcols⟩ := h
  have hD' : 0 < D := of_decide_eq_true hD
  have hn : lp.b.length ≤ 2 ^ d := of_decide_eq_true hcov
  have hfull : ITree.fullB d yt = true := of_decide_eq_true hfull
  have hflen : yt.toList.length = 2 ^ d :=
    ITree.fullB_iff_toList_len d yt hfull
  have htlen : (padTake d lp.b.length yt).length = 2 ^ d := padTake_len _ _ _
  have hclen : (castLR (padTake d lp.b.length yt)).length = 2 ^ d := by
    simp only [castLR, List.length_map, htlen]
  have hgetD : ∀ i : ℕ, (castLR (padTake d lp.b.length yt)).getD i 0 =
      (((padTake d lp.b.length yt).getD i 0 : Int) : ℝ) := fun i =>
    getD_castLR _ i
  have hY0' : ∀ i < 2 ^ d, 0 ≤ ((padTake d lp.b.length yt).getD i 0 : ℝ) := by
    intro i hi
    rw [padTake_get d lp.b.length yt i hi]
    rcases Nat.lt_or_ge i lp.b.length with hlt | hge
    · have hmem : yt.toList.getD i 0 ∈ yt.toList :=
        getD_mem_of_lt (by rw [hflen]; exact hi)
      rw [ITree.getPad, ite_eq_left hlt, ← ITree.getF_bridge d yt hfull i hi]
      exact Int.cast_nonneg (ITree.allPos_list yt hpos _ hmem)
    · rw [ITree.getPad, ite_eq_right (by omega)]
      norm_num
  have hpwf : ∀ (j : ℕ) (p : ℕ × Int), p ∈ lp.col j → p.1 < lp.b.length := by
    intro j p hp
    by_cases hj : j < lp.cs.length
    · have hmem : lp.cs.getD j default ∈ lp.cs := getD_mem_of_lt hj
      exact of_decide_eq_true (hwf (lp.cs.getD j default) hmem p hp)
    · exfalso
      have hnil : lp.col j = ([] : ColI) := by
        show (lp.cs.getD j default).2 = []
        rw [getD_eq_default_of_le _ _ (Nat.not_lt.mp hj)]
        rfl
      rw [hnil] at hp
      cases hp
  have hpwf' : ∀ (j : ℕ) (p : ℕ × Int), p ∈ lp.col j →
      p.1 < (castLR (padTake d lp.b.length yt)).length := by
    intro j p hp
    have h2 := hpwf j p hp
    rw [hclen]
    exact lt_of_lt_of_le h2 hn
  have hcolI : ∀ j < lp.cs.length,
      (D : Int) * objCoeff lp j ≤ dotCTP d lp.b.length (lp.col j) yt := by
    intro j hj
    have hmem : lp.cs.getD j default ∈ lp.cs := getD_mem_of_lt hj
    exact rleI_true (hcols (lp.cs.getD j default) hmem)
  have hx0' : ∀ j < x.length, 0 ≤ x.getD j 0 :=
    fun j hj => hx0 j (by rwa [hxlen] at hj)
  have key : (D : ℝ) * cmObjR lp x ≤ (G : ℝ) := by
    calc (D : ℝ) * cmObjR lp x
        = ∑ j ∈ Finset.range x.length,
            (((D : Int) * objCoeff lp j : Int) : ℝ) * x.getD j 0 := by
          rw [hxlen, cmObjR, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          ring
      _ ≤ ∑ j ∈ Finset.range x.length,
            ((dotCTP d lp.b.length (lp.col j) yt : Int) : ℝ) * x.getD j 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjx : j < x.length := Finset.mem_range.mp hj
          have hjn : j < lp.cs.length := by rw [← hxlen]; exact hjx
          exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (hcolI j hjn))
            (hx0' j hjx)
      _ = ∑ j ∈ Finset.range x.length,
            (SparseI.dotR (lp.col j) (castLR (padTake d lp.b.length yt))) *
              x.getD j 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [dotCTP_castR d lp.b.length yt hfull hn (lp.col j) (hpwf j)]
      _ = ∑ j ∈ Finset.range x.length,
            (∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
              (((lp.col j).get i : Int) : ℝ) *
                (castLR (padTake d lp.b.length yt)).getD i 0) *
              x.getD j 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [SparseI.dotR_eq_sum (lp.col j)
            (castLR (padTake d lp.b.length yt)) (hpwf' j)]
      _ = ∑ j ∈ Finset.range x.length,
            ∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
              ((((lp.col j).get i : Int) : ℝ) *
                (castLR (padTake d lp.b.length yt)).getD i 0) *
                x.getD j 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.sum_mul _ _ _
      _ = ∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
            ∑ j ∈ Finset.range x.length,
              ((((lp.col j).get i : Int) : ℝ) *
                (castLR (padTake d lp.b.length yt)).getD i 0) *
                x.getD j 0 :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
            ((castLR (padTake d lp.b.length yt)).getD i 0) *
              ∑ j ∈ Finset.range x.length,
                (((lp.col j).get i : Int) : ℝ) * x.getD j 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
            ((castLR (padTake d lp.b.length yt)).getD i 0) * cmRowEvalR lp i x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hxlen]
          rfl
      _ ≤ ∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
            (((padTake d lp.b.length yt).getD i 0 : Int) : ℝ) *
              (lp.b.getD i 0 : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i < (castLR (padTake d lp.b.length yt)).length :=
            Finset.mem_range.mp hi
          have hid2 : i < 2 ^ d := by rwa [hclen] at hid
          rcases Nat.lt_or_ge i lp.b.length with hlt | hge
          · rw [hgetD i, padTake_get d lp.b.length yt i hid2,
              ITree.getPad, ite_eq_left hlt, ← ITree.getF_bridge d yt hfull i hid2]
            have hmem : yt.toList.getD i 0 ∈ yt.toList :=
              getD_mem_of_lt (by rw [hflen]; exact hid2)
            exact mul_le_mul_of_nonneg_left (hxrows i hlt)
              (Int.cast_nonneg (ITree.allPos_list yt hpos _ hmem))
          · rw [hgetD i, padTake_get d lp.b.length yt i hid2,
              ITree.getPad, ite_eq_right (by omega)]
            norm_num
      _ = ((bDotTP d lp.b.length lp.b yt 0 : Int) : ℝ) := by
          have hbcast := bDotTP_castR d lp.b.length yt hfull hn lp.b 0 (by omega)
          rw [hbcast]
          rw [hclen, show (2 ^ d) = lp.b.length + (2 ^ d - lp.b.length) from by omega,
            Finset.sum_range_add]
          have hpad : ∀ i ∈ Finset.range (2 ^ d - lp.b.length),
              (((padTake d lp.b.length yt).getD (lp.b.length + i) 0 : Int) : ℝ) *
                ((lp.b.getD (lp.b.length + i) 0 : Int) : ℝ) = 0 := by
            intro i himem
            have him : i < 2 ^ d - lp.b.length := Finset.mem_range.mp himem
            have hi2 : lp.b.length + i < 2 ^ d := by omega
            rw [padTake_get d lp.b.length yt (lp.b.length + i) hi2,
              ITree.getPad, ite_eq_right (by omega)]
            norm_num
          rw [Finset.sum_eq_zero hpad, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.zero_add]
          exact mul_comm _ _
      _ ≤ (G : ℝ) := Int.cast_le.mpr (rleI_true hbT)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD'
  rw [le_div_iff₀ hDpos]
  rwa [mul_comm] at key

/-- **Soundness of the flat-base checker over ℝ.**  Mirror of
`checkDualCMTF_sound` (`ColMajor.lean:809`) — reduces to
`checkDualCMT_soundR` on the transient tree. -/
theorem checkDualCMTF_soundR (lp : LPCM) (d : ℕ) (certY : List Int)
    (D : ℕ) (G : Int) (h : checkDualCMTF lp d (ITree.ofList certY d) certY D G = true)
    (x : List ℝ) (hxlen : x.length = lp.cs.length)
    (hx0 : ∀ j < lp.cs.length, 0 ≤ x.getD j 0)
    (hxrows : ∀ i < lp.b.length, cmRowEvalR lp i x ≤ (lp.b.getD i 0 : ℝ)) :
    cmObjR lp x ≤ (G : ℝ) / (D : ℝ) := by
  have hsplit : checkDualCMTBaseFlat lp d certY D G = true ∧
      checkDualCMTCols lp d (ITree.ofList certY d) D = true := by
    simpa [checkDualCMTF] using (Bool.and_eq_true_iff.mp (by simpa [checkDualCMTF] using h))
  have hb : checkDualCMTBase lp d (ITree.ofList certY d) D G = true :=
    checkDualCMTBaseFlat_implies_tree lp d certY D G hsplit.1
  exact checkDualCMT_soundR lp d (ITree.ofList certY d) D G
    (Bool.and_eq_true_iff.mpr ⟨hb, hsplit.2⟩) x hxlen hx0 hxrows

/-! ## §4 Farkas soundness over ℝ (direct ℝ cast bridges) -/

/-- In-range `getD` is a member (lane-local copy; the landed helper in
`LPFarkas` is `private`). -/
private theorem getD_mem_selfR.{u} {α : Type u} :
    ∀ (l : List α) (i : Nat) (d : α), i < l.length → l.getD i d ∈ l
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => List.Mem.head _
  | a :: t, k + 1, d, hi =>
      List.Mem.tail a (getD_mem_selfR t k d (Nat.le_of_succ_le_succ hi))

/-- Column-sum bridge over `ℝ` (direct ℝ mirror of `coreColSum_cast`). -/
theorem coreColSum_castR (rows : List (List Int)) (ms : List Nat)
    (h : rows.length = ms.length) (i : Nat) :
    ((coreColSum rows ms i : Int) : ℝ) =
      ∑ j ∈ Finset.range rows.length,
        (ms.getD j 0 : ℝ) * (((rows.getD j []).getD i 0 : Int) : ℝ) := by
  induction rows generalizing ms with
  | nil =>
    cases ms with
    | nil => simp [coreColSum]
    | cons m ms => simp at h
  | cons r rs ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have hgoal : ((coreColSum (r :: rs) (m :: ms) i : Int) : ℝ)
          = (((r.getD i 0 : Int) : ℝ)) * ((m : Int) : ℝ)
            + ((coreColSum rs ms i : Int) : ℝ) := by
        simp only [coreColSum]
        push_cast
        rfl
      rw [hgoal, ih ms (by omega), List.length_cons,
        Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      push_cast
      ring

/-- rhs-sum bridge over `ℝ` (direct ℝ mirror of `coreRhsSum_cast`). -/
theorem coreRhsSum_castR (b : List Int) (ms : List Nat) (h : b.length = ms.length) :
    ((coreRhsSum b ms : Int) : ℝ) =
      ∑ j ∈ Finset.range b.length,
        (ms.getD j 0 : ℝ) * (((b.getD j 0 : Int) : ℝ)) := by
  induction b generalizing ms with
  | nil =>
    cases ms with
    | nil => simp [coreRhsSum]
    | cons m ms => simp at h
  | cons c cs ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have hgoal : ((coreRhsSum (c :: cs) (m :: ms) : Int) : ℝ)
          = ((c : Int) : ℝ) * ((m : Int) : ℝ) + ((coreRhsSum cs ms : Int) : ℝ) := by
        simp only [coreRhsSum]
        push_cast
        rfl
      rw [hgoal, ih ms (by omega), List.length_cons,
        Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      push_cast
      ring

/-- Column-dot bridge over `ℝ` (direct ℝ mirror of `coreColDot_cast`). -/
theorem coreColDot_castR (a : List Int) (ms : List Nat) :
    ((coreColDot a ms : Int) : ℝ) =
      ∑ j ∈ Finset.range a.length,
        (ms.getD j 0 : ℝ) * (((a.getD j 0 : Int) : ℝ)) := by
  induction a generalizing ms with
  | nil =>
    cases ms with
    | nil => simp [coreColDot]
    | cons m ms => simp [coreColDot]
  | cons x xs ih =>
    cases ms with
    | nil =>
      simp only [coreColDot]
      rw [List.length_cons, Finset.sum_range_succ']
      simp
    | cons m ms =>
      have hgoal : ((coreColDot (x :: xs) (m :: ms) : Int) : ℝ)
          = ((x : Int) : ℝ) * ((m : Int) : ℝ) + ((coreColDot xs ms : Int) : ℝ) := by
        simp only [coreColDot]
        push_cast
        rfl
      rw [hgoal, ih ms, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      push_cast
      ring

/-- Column-major column-sum bridge over `ℝ` (direct ℝ mirror of
`coreColSumCol_cast`). -/
theorem coreColSumCol_castR (cols : List (List Int)) (ms : List Nat) (i : Nat) :
    ((coreColSumCol cols ms i : Int) : ℝ) =
      ∑ j ∈ Finset.range (cols.getD i []).length,
        (ms.getD j 0 : ℝ) * (((cols.getD i []).getD j 0 : Int) : ℝ) := by
  simp only [coreColSumCol]
  exact coreColDot_castR _ ms

/-- Combination evaluation over ℝ (mirror of `farkas_combo_eval`). -/
theorem farkas_combo_evalR (d : LpFarkasCore)
    (hlen : d.rows.length = d.rhs.length ∧ d.rhs.length = d.mults.length)
    (w : Nat → ℝ)
    (hsat : ∀ j < d.rows.length,
      (∑ i ∈ Finset.range d.nvars, (((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i)
        ≤ (((d.rhs.getD j 0 : Int) : ℝ))) :
    (∑ i ∈ Finset.range d.nvars, ((coreColSum d.rows d.mults i : Int) : ℝ) * w i)
      ≤ ((coreRhsSum d.rhs d.mults : Int) : ℝ) := by
  have key : ∀ j ∈ Finset.range d.rows.length,
      (d.mults.getD j 0 : ℝ) * (∑ i ∈ Finset.range d.nvars,
        (((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i)
        ≤ (d.mults.getD j 0 : ℝ) * (((d.rhs.getD j 0 : Int) : ℝ)) := by
    intro j hj
    exact mul_le_mul_of_nonneg_left (hsat j (Finset.mem_range.mp hj)) (Nat.cast_nonneg _)
  have hsum : ∑ j ∈ Finset.range d.rows.length,
      (d.mults.getD j 0 : ℝ) * (∑ i ∈ Finset.range d.nvars,
        (((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i)
      ≤ ∑ j ∈ Finset.range d.rows.length,
          (d.mults.getD j 0 : ℝ) * (((d.rhs.getD j 0 : Int) : ℝ)) :=
    Finset.sum_le_sum key
  have hsum2 : (∑ j ∈ Finset.range d.rows.length,
      (d.mults.getD j 0 : ℝ) * (∑ i ∈ Finset.range d.nvars,
        (((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i))
      ≤ (∑ j ∈ Finset.range d.rhs.length, (d.mults.getD j 0 : ℝ) * (((d.rhs.getD j 0 : Int) : ℝ))) := by
    rw [← hlen.1]
    exact hsum
  have hlhs : ∑ j ∈ Finset.range d.rows.length,
      (d.mults.getD j 0 : ℝ) * (∑ i ∈ Finset.range d.nvars,
        (((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i)
      = ∑ i ∈ Finset.range d.nvars, ((coreColSum d.rows d.mults i : Int) : ℝ) * w i := by
    have step1 : ∑ j ∈ Finset.range d.rows.length,
        (d.mults.getD j 0 : ℝ) * (∑ i ∈ Finset.range d.nvars,
          (((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i)
        = ∑ j ∈ Finset.range d.rows.length, ∑ i ∈ Finset.range d.nvars,
          (d.mults.getD j 0 : ℝ) * ((((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i) :=
      Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    have step2 : ∑ j ∈ Finset.range d.rows.length, ∑ i ∈ Finset.range d.nvars,
        (d.mults.getD j 0 : ℝ) * ((((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i)
        = ∑ i ∈ Finset.range d.nvars, ∑ j ∈ Finset.range d.rows.length,
          (d.mults.getD j 0 : ℝ) * ((((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i) :=
      Finset.sum_comm
    refine step1.trans (step2.trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    have step4 : (∑ j ∈ Finset.range d.rows.length,
        (d.mults.getD j 0 : ℝ) * (((d.rows.getD j []).getD i 0 : Int) : ℝ)) * w i
        = ∑ j ∈ Finset.range d.rows.length,
          ((d.mults.getD j 0 : ℝ) * (((d.rows.getD j []).getD i 0 : Int) : ℝ)) * w i :=
      Finset.sum_mul _ _ _
    calc ∑ j ∈ Finset.range d.rows.length,
        (d.mults.getD j 0 : ℝ) * ((((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i)
        = ∑ j ∈ Finset.range d.rows.length,
          ((d.mults.getD j 0 : ℝ) * (((d.rows.getD j []).getD i 0 : Int) : ℝ)) * w i :=
          Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      _ = (∑ j ∈ Finset.range d.rows.length,
          (d.mults.getD j 0 : ℝ) * (((d.rows.getD j []).getD i 0 : Int) : ℝ)) * w i :=
          step4.symm
      _ = ((coreColSum d.rows d.mults i : Int) : ℝ) * w i := by
          rw [coreColSum_castR d.rows d.mults (hlen.1.trans hlen.2) i]
  rw [← hlhs, coreRhsSum_castR d.rhs d.mults hlen.2]
  exact hsum2

/-- **Farkas soundness over ℝ (row-major)**: mirror of `farkasCheck_sound`
(`LPFarkas.lean:202`). -/
theorem farkasCheck_soundR (d : LpFarkasCore) (h : farkasCheck d = true) (w : Nat → ℝ) :
    ¬ ∀ j < d.rows.length,
      (∑ i ∈ Finset.range d.nvars, (((d.rows.getD j []).getD i 0 : Int) : ℝ) * w i)
        ≤ (((d.rhs.getD j 0 : Int) : ℝ)) := by
  intro hsat
  have h1 : (d.rows.length == d.rhs.length) = true ∧ (d.rhs.length == d.mults.length) = true ∧
      (d.rows.all (fun r => r.length == d.nvars)) = true ∧
      ((List.range d.nvars).all (fun i => coreColSum d.rows d.mults i == 0) = true) ∧
      coreRhsSum d.rhs d.mults < 0 := by
    simp only [farkasCheck, coreShape, Bool.and_assoc, Bool.and_eq_true_iff,
      decide_eq_true_eq] at h
    exact h
  obtain ⟨hab, hbm, -, hall, hrhs⟩ := h1
  have hlen : d.rows.length = d.rhs.length ∧ d.rhs.length = d.mults.length :=
    ⟨beq_iff_eq.mp hab, beq_iff_eq.mp hbm⟩
  have hcolR : ∀ i < d.nvars, (coreColSum d.rows d.mults i : Int) = 0 := by
    intro i hi
    have hi' := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    rw [beq_iff_eq] at hi'
    exact hi'
  have hrhsI : (coreRhsSum d.rhs d.mults : Int) < 0 := hrhs
  have hcombo := farkas_combo_evalR d hlen w hsat
  have hzero : (∑ i ∈ Finset.range d.nvars, ((coreColSum d.rows d.mults i : Int) : ℝ) * w i) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [hcolR i (Finset.mem_range.mp hi), Int.cast_zero, zero_mul]
  have hrhsR : ((coreRhsSum d.rhs d.mults : Int) : ℝ) < 0 := by
    exact_mod_cast hrhsI
  linarith [hzero, hrhsR]

/-- Combination evaluation over ℝ, column-major (mirror of
`farkas_combo_evalCol`). -/
theorem farkas_combo_evalColR (d : LpFarkasCoreCol)
    (hlen : d.rhs.length = d.mults.length)
    (hcols : ∀ i < d.nvars, (d.cols.getD i []).length = d.rhs.length)
    (w : Nat → ℝ)
    (hsat : ∀ j < d.rhs.length,
      (∑ i ∈ Finset.range d.nvars, (((d.cols.getD i []).getD j 0 : Int) : ℝ) * w i)
        ≤ (((d.rhs.getD j 0 : Int) : ℝ))) :
    (∑ i ∈ Finset.range d.nvars, ((coreColSumCol d.cols d.mults i : Int) : ℝ) * w i)
      ≤ ((coreRhsSum d.rhs d.mults : Int) : ℝ) := by
  have key : ∀ j ∈ Finset.range d.rhs.length,
      (d.mults.getD j 0 : ℝ) * (∑ i ∈ Finset.range d.nvars,
        (((d.cols.getD i []).getD j 0 : Int) : ℝ) * w i)
        ≤ (d.mults.getD j 0 : ℝ) * (((d.rhs.getD j 0 : Int) : ℝ)) := by
    intro j hj
    exact mul_le_mul_of_nonneg_left (hsat j (Finset.mem_range.mp hj)) (Nat.cast_nonneg _)
  have hsum2 : (∑ j ∈ Finset.range d.rhs.length,
      (d.mults.getD j 0 : ℝ) * (∑ i ∈ Finset.range d.nvars,
        (((d.cols.getD i []).getD j 0 : Int) : ℝ) * w i))
      ≤ (∑ j ∈ Finset.range d.rhs.length, (d.mults.getD j 0 : ℝ) * (((d.rhs.getD j 0 : Int) : ℝ))) :=
    Finset.sum_le_sum key
  have hlhs : ∑ j ∈ Finset.range d.rhs.length,
      (d.mults.getD j 0 : ℝ) * (∑ i ∈ Finset.range d.nvars,
        (((d.cols.getD i []).getD j 0 : Int) : ℝ) * w i)
      = ∑ i ∈ Finset.range d.nvars, ((coreColSumCol d.cols d.mults i : Int) : ℝ) * w i := by
    have step1 : ∑ j ∈ Finset.range d.rhs.length,
        (d.mults.getD j 0 : ℝ) * (∑ i ∈ Finset.range d.nvars,
          (((d.cols.getD i []).getD j 0 : Int) : ℝ) * w i)
        = ∑ j ∈ Finset.range d.rhs.length, ∑ i ∈ Finset.range d.nvars,
          (d.mults.getD j 0 : ℝ) * ((((d.cols.getD i []).getD j 0 : Int) : ℝ) * w i) :=
      Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    have step2 : ∑ j ∈ Finset.range d.rhs.length, ∑ i ∈ Finset.range d.nvars,
        (d.mults.getD j 0 : ℝ) * ((((d.cols.getD i []).getD j 0 : Int) : ℝ) * w i)
        = ∑ i ∈ Finset.range d.nvars, ∑ j ∈ Finset.range d.rhs.length,
          (d.mults.getD j 0 : ℝ) * ((((d.cols.getD i []).getD j 0 : Int) : ℝ) * w i) :=
      Finset.sum_comm
    refine step1.trans (step2.trans ?_)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hNi : (d.cols.getD i []).length = d.rhs.length := hcols i (Finset.mem_range.mp hi)
    have step4 : (∑ j ∈ Finset.range d.rhs.length,
        (d.mults.getD j 0 : ℝ) * (((d.cols.getD i []).getD j 0 : Int) : ℝ)) * w i
        = ∑ j ∈ Finset.range d.rhs.length,
          ((d.mults.getD j 0 : ℝ) * (((d.cols.getD i []).getD j 0 : Int) : ℝ)) * w i :=
      Finset.sum_mul _ _ _
    calc ∑ j ∈ Finset.range d.rhs.length,
        (d.mults.getD j 0 : ℝ) * ((((d.cols.getD i []).getD j 0 : Int) : ℝ) * w i)
        = ∑ j ∈ Finset.range d.rhs.length,
          ((d.mults.getD j 0 : ℝ) * (((d.cols.getD i []).getD j 0 : Int) : ℝ)) * w i :=
          Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      _ = (∑ j ∈ Finset.range d.rhs.length,
          (d.mults.getD j 0 : ℝ) * (((d.cols.getD i []).getD j 0 : Int) : ℝ)) * w i :=
          step4.symm
      _ = ((coreColSumCol d.cols d.mults i : Int) : ℝ) * w i := by
          rw [coreColSumCol_castR, hNi]
  rw [← hlhs, coreRhsSum_castR d.rhs d.mults hlen]
  exact hsum2

/-- **Farkas soundness over ℝ (column-major)**: mirror of
`farkasCheckCol_sound` (`LPFarkas.lean:443`). -/
theorem farkasCheckCol_soundR (d : LpFarkasCoreCol) (h : farkasCheckCol d = true)
    (w : Nat → ℝ) :
    ¬ ∀ j < d.rhs.length,
      (∑ i ∈ Finset.range d.nvars, (((d.cols.getD i []).getD j 0 : Int) : ℝ) * w i)
        ≤ (((d.rhs.getD j 0 : Int) : ℝ)) := by
  intro hsat
  have h1 : (d.cols.length == d.nvars) = true ∧ (d.rhs.length == d.mults.length) = true ∧
      (d.cols.all (fun c => c.length == d.rhs.length)) = true ∧
      ((List.range d.nvars).all (fun i => coreColSumCol d.cols d.mults i == 0) = true) ∧
      coreRhsSum d.rhs d.mults < 0 := by
    simp only [farkasCheckCol, coreShapeCol, Bool.and_assoc, Bool.and_eq_true_iff,
      decide_eq_true_eq] at h
    exact h
  obtain ⟨hcn, hbm, hlen, hall, hrhs⟩ := h1
  have hcols : ∀ i < d.nvars, (d.cols.getD i []).length = d.rhs.length := by
    intro i hi
    have hic : i < d.cols.length := by
      rw [beq_iff_eq.mp hcn]
      exact hi
    have hmem := List.all_eq_true.mp hlen _ (getD_mem_selfR d.cols i [] hic)
    rw [beq_iff_eq] at hmem
    exact hmem
  have hcolR : ∀ i < d.nvars, (coreColSumCol d.cols d.mults i : Int) = 0 := by
    intro i hi
    have hi' := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    rw [beq_iff_eq] at hi'
    exact hi'
  have hrhsI : (coreRhsSum d.rhs d.mults : Int) < 0 := hrhs
  have hcombo := farkas_combo_evalColR d (beq_iff_eq.mp hbm) hcols w hsat
  have hzero : (∑ i ∈ Finset.range d.nvars, ((coreColSumCol d.cols d.mults i : Int) : ℝ) * w i) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [hcolR i (Finset.mem_range.mp hi), Int.cast_zero, zero_mul]
  have hrhsR : ((coreRhsSum d.rhs d.mults : Int) : ℝ) < 0 := by
    exact_mod_cast hrhsI
  linarith [hzero, hrhsR]

/-- **Decimal scaling exactness over ℝ** (mirror of
`decimal_scale_le_iff`): multiplying the whole system by `10^p > 0`
preserves the inequality exactly. -/
theorem decimal_scale_le_iffR {p : Nat} {n : Nat} (A : Nat → ℝ) (b : ℝ) (w : Nat → ℝ) :
    (∑ i ∈ Finset.range n, (A i / (10 : ℝ) ^ p) * w i) ≤ b / (10 : ℝ) ^ p
      ↔ (∑ i ∈ Finset.range n, A i * w i) ≤ b := by
  have hp : (0 : ℝ) < (10 : ℝ) ^ p := by positivity
  have hsumdiv : (∑ i ∈ Finset.range n, (A i / (10 : ℝ) ^ p) * w i)
      = (∑ i ∈ Finset.range n, A i * w i) / (10 : ℝ) ^ p := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  constructor
  · intro h
    rw [hsumdiv, div_le_iff₀ hp] at h
    field_simp at h
    exact h
  · intro h
    rw [hsumdiv, div_le_iff₀ hp]
    field_simp
    exact h

/-- **Scaled infeasibility over ℝ (column-major)**: mirror of
`farkasCheckCol_scaled_sound` — the integer checker passing implies the
`10^p` decimal system is unsatisfiable over ℝ too. -/
theorem farkasCheckCol_scaled_soundR (d : LpFarkasCoreCol) (h : farkasCheckCol d = true)
    (p : Nat) (w : Nat → ℝ) :
    ¬ ∀ j < d.rhs.length,
      (∑ i ∈ Finset.range d.nvars, (((d.cols.getD i []).getD j 0 : ℝ) / (10 : ℝ) ^ p * w i))
        ≤ ((d.rhs.getD j 0 : ℝ) / (10 : ℝ) ^ p) :=
  fun hsat =>
    farkasCheckCol_soundR d h w fun j hj => (decimal_scale_le_iffR _ _ _).mp (hsat j hj)

end Kepler.Text.LP
end
