-- Consolidated from: TermB, RealSem, TermBound
module

public import Kepler.LP.ColMajor
public import Kepler.LP.Farkas.ColMajorRealSound
public import Kepler.LP.Model.Families
public import Kepler.LP.Model.SemKit
public import Kepler.LP.Tables.LitRowsP3
public import Kepler.LP.Tables.LitRowsP4
public import Kepler.LP.Tables.LitRowsP5
public import Kepler.LP.Tables.LitRowsP6
public import Kepler.LP.Tables.LitRowsP7
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section

/-! ### Section: `TermB` -/
section
namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §6 RowX system: scatter into dense columns + checker soundness -/

/-- Default row entry for `List.getD` (in-range indices always hit). -/
def rowDefX : LpVarX × Int := (LpVarX.dummy, 0)

/-- `getD` of a mapped list. -/
theorem getD_mapX {α β : Type} (l : List α) (f : α → β) (j : Nat) (da : α) :
    (l.map f).getD j (f da) = f (l.getD j da) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : l[j]? <;> rfl

/-- `getD` of a mapped list, in range (any default). -/
theorem getD_map_of_ltX {α β : Type} (l : List α) (f : α → β) {j : Nat} (d : β) (da : α)
    (h : j < l.length) : (l.map f).getD j d = f (l.getD j da) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

/-- `getD` of `List.range` (in range). -/
theorem getD_rangeX {n i : Nat} {d : Nat} (h : i < n) : (List.range n).getD i d = i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range h]
  rfl

/-- `getD` of a mapped `List.range` (in range). -/
theorem getD_range_mapX {β : Type} (n i : Nat) (f : Nat → β) (d : β) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- Membership of an in-range `getD` entry. -/
theorem getD_memX {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-- Sparse row sum (the semantic side): `Σ aᵢ·Pᵢ` over a sparse row. -/
def sparseSumX (P : LpVarX → ℚ) (r : List (LpVarX × Int)) : ℚ :=
  ∑ j ∈ Finset.range r.length, ((r.getD j rowDefX).2 : ℚ) * P (r.getD j rowDefX).1

/-- `lsum` of a mapped row = sparse sum. -/
theorem lsum_eq_sparseSumX (P : LpVarX → ℚ) (r : List (LpVarX × Int)) :
    lsum (r.map (fun t => (t.2 : ℚ) * P t.1)) = sparseSumX P r := by
  rw [lsum_eq_sum_range, List.length_map]
  unfold sparseSumX
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h0 : ((rowDefX.2 : ℚ) * P rowDefX.1) = 0 := by simp [rowDefX, LpVarX.dummy]
  rw [show (0 : ℚ) = ((rowDefX.2 : ℚ) * P rowDefX.1) from h0.symm]
  rw [getD_mapX (da := rowDefX)]

/-- `rowSatX` in sparse-sum form. -/
theorem rowSat_iff_sparseX (P : LpVarX → ℚ) (r : RowX) :
    rowSatX P r ↔ sparseSumX P r.terms ≤ (r.rhs : ℚ) := by
  unfold rowSatX
  rw [lsum_eq_sparseSumX]

/-- Recursive accumulator version of `denseCoeffX`. -/
def denseFoldX (col : LpVarX → Nat) (i : Nat) : List (LpVarX × Int) → Int → Int
  | [], acc => acc
  | t :: ts, acc => denseFoldX col i ts (if col t.1 == i then acc + t.2 else acc)

/-- `denseCoeffX` as an accumulator fold from `0`. -/
def denseCoeffX (col : LpVarX → Nat) (r : List (LpVarX × Int)) (i : Nat) : Int :=
  denseFoldX col i r 0

/-- `denseFoldX` as a Finset sum of conditional entries. -/
theorem denseFold_eq_sumX (col : LpVarX → Nat) (i : Nat) :
    ∀ (r : List (LpVarX × Int)) (acc : Int),
      (denseFoldX col i r acc : ℚ) = (acc : ℚ) +
        ∑ j ∈ Finset.range r.length,
          (if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) else 0) := by
  intro r
  induction r with
  | nil => intro acc; simp [denseFoldX]
  | cons t ts ih =>
    intro acc
    rw [denseFoldX]
    rw [ih]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hstep : (((if col t.1 == i then acc + t.2 else acc : Int)) : ℚ)
        = (acc : ℚ) + (if col t.1 = i then ((t.2 : Int) : ℚ) else 0) := by
      by_cases hc : col t.1 = i
      · rw [ite_eq_left (by simp [hc]), ite_eq_left hc]; push_cast; ring
      · rw [ite_eq_right (by simp [hc]), ite_eq_right hc]; ring
    rw [hstep]; ring

/-- `denseCoeffX` in Finset-sum form (accumulator `0`). -/
theorem denseCoeff_eq_sumX (col : LpVarX → Nat) (r : List (LpVarX × Int)) (i : Nat) :
    (denseCoeffX col r i : ℚ) =
      ∑ j ∈ Finset.range r.length,
        (if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) else 0) := by
  simpa [denseCoeffX] using denseFold_eq_sumX col i r 0

/-- **Scatter identity**: the dense column sum over columns equals the sparse
row sum, for any column map whose values on the row are in range (duplicate
variables accumulate correctly; no injectivity needed). -/
theorem sum_denseCoeffX (col : LpVarX → Nat) (ncols : Nat) (r : List (LpVarX × Int))
    (w : Nat → ℚ) (hcol : ∀ j < r.length, col (r.getD j rowDefX).1 < ncols) :
    (∑ i ∈ Finset.range ncols, (denseCoeffX col r i : ℚ) * w i)
      = sparseSumX (fun v => w (col v)) r := by
  calc ∑ i ∈ Finset.range ncols, (denseCoeffX col r i : ℚ) * w i
      = ∑ i ∈ Finset.range ncols,
          (∑ j ∈ Finset.range r.length,
            (if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) else 0)) * w i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [denseCoeff_eq_sumX]
    _ = ∑ i ∈ Finset.range ncols, ∑ j ∈ Finset.range r.length,
          ((if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) else 0) * w i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_mul]
    _ = ∑ j ∈ Finset.range r.length, ∑ i ∈ Finset.range ncols,
          ((if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) else 0) * w i) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range r.length, ∑ i ∈ Finset.range ncols,
          (if col (r.getD j rowDefX).1 = i then ((r.getD j rowDefX).2 : ℚ) * w i else 0) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        refine Finset.sum_congr rfl ?_
        intro i _
        by_cases h : col (r.getD j rowDefX).1 = i <;> simp
    _ = ∑ j ∈ Finset.range r.length,
          ((r.getD j rowDefX).2 : ℚ) * w (col (r.getD j rowDefX).1) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [Finset.sum_ite_eq]
        rw [ite_eq_left (Finset.mem_range.mpr (hcol j (Finset.mem_range.mp hj)))]
    _ = sparseSumX (fun v => w (col v)) r := rfl

/-- The dense Farkas core built from sparse rows over a concrete column map
(`cols i` = the i-th column's coefficients in row order). -/
def coreOfRowsX (col : LpVarX → Nat) (ncols : Nat) (rows : List (List (LpVarX × Int)))
    (rhs : List Int) (mults : List Nat) : LpFarkasCoreCol :=
  { nvars := ncols,
    cols := (List.range ncols).map (fun i => rows.map (fun r => denseCoeffX col r i)),
    rhs := rhs, mults := mults }

/-- The `j`-th entry of the `i`-th dense column is the row `j`'s coefficient
at column `i`. -/
theorem coreOfRows_cols_getDX (col : LpVarX → Nat) (ncols : Nat)
    (rows : List (List (LpVarX × Int))) (rhs : List Int) (mults : List Nat)
    {i j : Nat} (hi : i < ncols) (hj : j < rows.length) :
    ((coreOfRowsX col ncols rows rhs mults).cols.getD i []).getD j 0
      = denseCoeffX col (rows.getD j []) i := by
  let _ := hj
  have h1 : (coreOfRowsX col ncols rows rhs mults).cols.getD i []
      = rows.map (fun r => denseCoeffX col r i) := by
    show ((List.range ncols).map (fun k => rows.map (fun r => denseCoeffX col r k))).getD i []
        = rows.map (fun r => denseCoeffX col r i)
    exact getD_range_mapX ncols i _ [] hi
  rw [h1]
  rw [show (0 : Int) = (fun r => denseCoeffX col r i) [] from rfl]
  exact getD_mapX rows (fun r => denseCoeffX col r i) j []

/-- Dense row satisfaction (the `farkasCheckCol_sound` conclusion shape). -/
def RowsSatisfyX (d : LpFarkasCoreCol) (w : Nat → ℚ) : Prop :=
  ∀ j < d.rhs.length,
    (∑ i ∈ Finset.range d.nvars, ((d.cols.getD i []).getD j 0 : ℚ) * w i)
      ≤ ((d.rhs.getD j 0 : ℚ))

/-- Dense row satisfaction is sparse row satisfaction. -/
theorem rowsSatisfy_iff_sparseX (col : LpVarX → Nat) (ncols : Nat) (rows : List (List (LpVarX × Int)))
    (rhs : List Int) (mults : List Nat) (w : Nat → ℚ)
    (hcol : ∀ r ∈ rows, ∀ j < r.length, col (r.getD j rowDefX).1 < ncols)
    (hlen : rows.length = rhs.length) :
    RowsSatisfyX (coreOfRowsX col ncols rows rhs mults) w ↔
      ∀ j < rows.length, sparseSumX (fun v => w (col v)) (rows.getD j []) ≤ (rhs.getD j 0 : ℚ) := by
  constructor
  · intro hs j hj
    have hj' : j < (coreOfRowsX col ncols rows rhs mults).rhs.length := by
      rw [show (coreOfRowsX col ncols rows rhs mults).rhs.length = rows.length from hlen.symm]
      exact hj
    have h := hs j hj'
    -- dense sum over columns equals the sparse sum of row j
    have hcol' : ∀ k < (rows.getD j []).length,
        col ((rows.getD j []).getD k rowDefX).1 < ncols := by
      intro k hk
      exact hcol (rows.getD j []) (getD_memX hj) k hk
    have hdense : (∑ i ∈ Finset.range (coreOfRowsX col ncols rows rhs mults).nvars,
        (((coreOfRowsX col ncols rows rhs mults).cols.getD i []).getD j 0 : ℚ) * w i)
        = sparseSumX (fun v => w (col v)) (rows.getD j []) := by
      have hnv : (coreOfRowsX col ncols rows rhs mults).nvars = ncols := rfl
      rw [hnv]
      -- evaluate cols.getD i [] = rows.map (denseCoeffX col · i)
      refine (Finset.sum_congr rfl ?_).trans (sum_denseCoeffX col ncols (rows.getD j []) w hcol')
      intro i hi
      rw [show (((coreOfRowsX col ncols rows rhs mults).cols.getD i []).getD j 0 : ℚ)
          = ((denseCoeffX col (rows.getD j []) i : Int) : ℚ) by
        rw [coreOfRows_cols_getDX col ncols rows rhs mults (Finset.mem_range.mp hi) hj]]
    rw [← hdense]
    exact h
  · intro hs j hj
    have hj' : j < (coreOfRowsX col ncols rows rhs mults).rhs.length := hj
    have hcol' : ∀ k < (rows.getD j []).length,
        col ((rows.getD j []).getD k rowDefX).1 < ncols := by
      intro k hk
      have hj2 : j < rows.length := by rw [hlen]; exact hj
      exact hcol (rows.getD j []) (getD_memX hj2) k hk
    have hdense : (∑ i ∈ Finset.range (coreOfRowsX col ncols rows rhs mults).nvars,
        (((coreOfRowsX col ncols rows rhs mults).cols.getD i []).getD j 0 : ℚ) * w i)
        = sparseSumX (fun v => w (col v)) (rows.getD j []) := by
      have hnv : (coreOfRowsX col ncols rows rhs mults).nvars = ncols := rfl
      rw [hnv]
      refine (Finset.sum_congr rfl ?_).trans (sum_denseCoeffX col ncols (rows.getD j []) w hcol')
      intro i hi
      rw [show (((coreOfRowsX col ncols rows rhs mults).cols.getD i []).getD j 0 : ℚ)
          = ((denseCoeffX col (rows.getD j []) i : Int) : ℚ) by
        rw [coreOfRows_cols_getDX col ncols rows rhs mults (Finset.mem_range.mp hi)
          (by rw [hlen]; exact hj)]]
    rw [hdense]
    have : j < rows.length := by rw [hlen]; exact hj
    exact hs j this

/-- **Sparse Farkas soundness**: if the emitted dense core passes
`farkasCheckCol` and every sparse row is satisfied at a rational point, then
contradiction — the checker's column-sum equations transport to the sparse
rows through the scatter identity. -/
theorem sparseCheck_soundX (col : LpVarX → Nat) (ncols : Nat)
    (rows : List (List (LpVarX × Int))) (rhs : List Int) (mults : List Nat)
    (hncols : 0 < ncols)
    (hcol : ∀ r ∈ rows, ∀ j < r.length, col (r.getD j rowDefX).1 < ncols)
    (hcheck : farkasCheckCol (coreOfRowsX col ncols rows rhs mults) = true)
    (w : Nat → ℚ)
    (hsat : ∀ j < rows.length, sparseSumX (fun v => w (col v)) (rows.getD j []) ≤ (rhs.getD j 0 : ℚ)) :
    False := by
  -- unpack the checker
  have h1 : ((coreOfRowsX col ncols rows rhs mults).cols.length ==
        (coreOfRowsX col ncols rows rhs mults).nvars) = true ∧
      ((coreOfRowsX col ncols rows rhs mults).rhs.length ==
        (coreOfRowsX col ncols rows rhs mults).mults.length) = true ∧
      ((coreOfRowsX col ncols rows rhs mults).cols.all
        (fun c => c.length == (coreOfRowsX col ncols rows rhs mults).rhs.length)) = true ∧
      (((List.range (coreOfRowsX col ncols rows rhs mults).nvars).all
        (fun i => coreColSumCol (coreOfRowsX col ncols rows rhs mults).cols
          (coreOfRowsX col ncols rows rhs mults).mults i == 0)) = true) ∧
      coreRhsSum (coreOfRowsX col ncols rows rhs mults).rhs
        (coreOfRowsX col ncols rows rhs mults).mults < 0 := by
    simpa only [farkasCheckCol, coreShapeCol, Bool.and_assoc, Bool.and_eq_true_iff,
      decide_eq_true_eq] using hcheck
  obtain ⟨-, hbm, hlenall, -, -⟩ := h1
  -- rows.length = rhs.length from a nonempty column
  have hlen : rows.length = rhs.length := by
    have hmem : (rows.map (fun r => denseCoeffX col r 0)) ∈
        (coreOfRowsX col ncols rows rhs mults).cols := by
      show (rows.map (fun r => denseCoeffX col r 0)) ∈
        (List.range ncols).map (fun i => rows.map (fun r => denseCoeffX col r i))
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr hncols, rfl⟩
    have hall := List.all_eq_true.mp hlenall _ hmem
    rw [beq_iff_eq, List.length_map] at hall
    exact hall
  -- dense satisfaction, then the checker's soundness
  apply farkasCheckCol_sound (coreOfRowsX col ncols rows rhs mults) hcheck w
  intro j hj
  have hj' : j < rows.length := by rw [hlen]; exact hj
  have hsparse := hsat j hj'
  have hiff := (rowsSatisfy_iff_sparseX col ncols rows rhs mults w hcol hlen).2
    (fun k hk => hsat k hk)
  exact hiff j hj

/-! ## Column-Major Terminal Bundle (`LpTermB`) -/

/-! ## §1 The bound-route terminal -/

/-- A `.dat` bound terminal over the extended family/variable space.
Same data as `TermX` minus the appended `lnsum` main row (the bound route
carries the main row via the LP objective and the `12·D` bound instead). -/
structure TermB where
  /-- the split-adjusted hypermap (face cycles) -/
  g : GraphData
  /-- the archived precision -/
  p : Nat
  /-- the LP columns used (`.dat` quantity order, then element) -/
  cols : List LpVarX
  /-- expanded family instances, in archived order (`main` NOT included) -/
  insts : List (FamX × Nat)
  /-- archived int64 multipliers, one per instance (the pin's dual `Y`) -/
  mults : List Nat

namespace TermB

/-- Number of columns including the always-free padding slot keeps the
column map total and in range (same convention as `TermX`). -/
def ncols (T : TermB) : Nat := T.cols.length + 1

/-- The column map: position in `cols` (the padding slot for absent ones). -/
def colOf (T : TermB) (v : LpVarX) : Nat := T.cols.idxOf v

/-- `idxOf` never leaves the padded range (lane-local copy of
`LpTermX.idxOf_lt_succ`). -/
theorem idxOf_lt_succ' {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) :
    l.idxOf a < l.length + 1 := by
  by_cases h : a ∈ l
  · exact Nat.lt_succ_of_lt (List.idxOf_lt_length_iff.mpr h)
  · rw [List.idxOf_eq_length h]; omega

/-- Every column is in range. -/
theorem colOf_lt (T : TermB) (v : LpVarX) : T.colOf v < T.ncols := idxOf_lt_succ' T.cols v

/-- The `ln` column test. -/
def isLnVar : LpVarX → Bool
  | .inl (.ln _) => true
  | _ => false

/-- Objective = 1 exactly on the `ln` columns of `cols` (the LP is
`max Σ ln` over the padded range). -/
def lnObj (cols : List LpVarX) (j : Nat) : Int :=
  if isLnVar (cols.getD j LpVarX.dummy) then 1 else 0

/-- The literal rows of a terminal from a family-level row provider. -/
def rowsOf (T : TermB) (lit : FamX → GraphData → Nat → RowX) :
    List (List (LpVarX × Int)) :=
  T.insts.map (fun e => (lit e.1 T.g e.2).terms)

/-- The literal right-hand sides. -/
def rhsOf (T : TermB) (lit : FamX → GraphData → Nat → RowX) : List Int :=
  T.insts.map (fun e => (lit e.1 T.g e.2).rhs)

/-! ## §2 Rows mapped to column indices, and the column-major LP builder -/

/-- Map one sparse row to column indices (one `idxOf` walk per term).
Variables outside `cols` land on the padding slot, which no LP column
reads — a drifted row then shows up as a failing `payload` decide. -/
def mapRow (T : TermB) (r : List (LpVarX × Int)) : List (Nat × Int) :=
  r.map (fun t => (T.colOf t.1, t.2))

/-- The mapped rows of a terminal. -/
def mapRows (T : TermB) (lit : FamX → GraphData → Nat → RowX) :
    List (List (Nat × Int)) :=
  (T.rowsOf lit).map (T.mapRow)

/-- Accumulated coefficient of mapped row `m` at column `j`
(duplicates sum; the padding slot may occur and is only read by column
`cols.length`, which is not part of the LP). -/
def denseFoldM (j : Nat) : List (Nat × Int) → Int → Int
  | [], acc => acc
  | t :: ts, acc => denseFoldM j ts (if t.1 == j then acc + t.2 else acc)

/-- Accumulated coefficient of a mapped row at column `j`, from `0`. -/
def denseCoeffM (m : List (Nat × Int)) (j : Nat) : Int := denseFoldM j m 0

/-- Column `j` of the LP: `(row index, coefficient)` pairs of the mapped
rows whose accumulated coefficient at `j` is nonzero, ascending in row
order. -/
def colEntriesM (j : Nat) : Nat → List (List (Nat × Int)) → List (Nat × Int)
  | _, [] => []
  | i, m :: ms =>
    let a := denseCoeffM m j
    let rest := colEntriesM j (i + 1) ms
    if a = 0 then rest else (i, a) :: rest

/-- The column-major LP built from mapped rows: `ncols` columns, objective
`objFn`, dense rhs.  The mapped rows are `let`-bound so the kernel shares
their (once-forced) value across all `ncols` column builds. -/
def cmOfMapped (objFn : Nat → Int) (ncols : Nat)
    (ms : List (List (Nat × Int))) (rhs : List Int) : Kepler.LP.LPCM :=
  let m := ms
  { cs := (List.range ncols).map (fun j => (objFn j, colEntriesM j 0 m)),
    b := rhs }

/-! ## §4 The precision dispatch of the literal rows -/

/-- The landed per-precision literal rows, dispatched on `p`. -/
noncomputable def litRowB (p : Nat) : FamX → GraphData → Nat → RowX :=
  fun f g i =>
    match p with
    | 3 => litRowP3 f g i
    | 4 => litRowP4 f g i
    | 5 => litRowP5 f g i
    | 6 => litRowP6 f g i
    | _ => litRowP7 f g i

/-- The dispatch is the definitional `.dat` emission at every archived
precision (each branch by the landed `litRowP{p}_spec`). -/
theorem litRowB_spec : ∀ (p : Nat) (f : FamX) (g : GraphData) (i : Nat),
    3 ≤ p → p ≤ 7 → litRowB p f g i = rowOfDatX g p f i := by
  intro p f g i h3 h7
  have hp : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp only [litRowB, litRowP3_spec, litRowP4_spec, litRowP5_spec,
      litRowP6_spec, litRowP7_spec]

/-! ## §3 `coreOfLit` / `coreOfData` -/

/-- Objective helper (partial application to `T`'s columns). -/
def lnObjCols (T : TermB) (j : Nat) : Int := lnObj T.cols j

/-- The record's LP rebuilt from a literal row provider (`litRowB T.p`
for the landed literals, `rowOfDatX` for the definition). -/
def coreOfLitW (T : TermB) (lit : FamX → GraphData → Nat → RowX) :
    Kepler.LP.LPCM :=
  let rows := T.mapRows lit
  let rhs := T.rhsOf lit
  cmOfMapped T.lnObjCols T.cols.length rows rhs

/-- **The record's LP** from the landed literal rows (`litRowP{p}` via the
precision dispatch `litRowB`). -/
noncomputable def coreOfLit (T : TermB) : Kepler.LP.LPCM := T.coreOfLitW (litRowB T.p)

/-- The same LP from the definitional `.dat` emission (`rowOfDatX`). -/
noncomputable def coreOfData (T : TermB) : Kepler.LP.LPCM :=
  T.coreOfLitW (fun f g i => rowOfDatX g T.p f i)

end TermB

/-! ## §5 Decidable equality for `LPCM` (kernel-evaluable) -/

/-- Field-wise extensionality. -/
theorem LPCM_ext {a b : Kepler.LP.LPCM} (h1 : a.cs = b.cs) (h2 : a.b = b.b) :
    a = b := by
  cases a; cases b
  simp only [Kepler.LP.LPCM.mk.injEq]
  exact ⟨h1, h2⟩

/-- Kernel-evaluable equality of column-major LPs (both fields have
standard `DecidableEq`s). -/
instance LPCMdecEq : DecidableEq Kepler.LP.LPCM := fun a b => by
  by_cases h : a.cs = b.cs ∧ a.b = b.b
  · exact isTrue (LPCM_ext h.1 h.2)
  · refine isFalse (fun he => h ?_)
    rw [he]
    exact ⟨rfl, rfl⟩

end Kepler.Text.LP.G5
end

/-! ### Section: `RealSem` -/
section
namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 Real sums and satisfactions -/

/-- Left sum of a real list (mirror of `lsum`). -/
noncomputable def lsumR : List ℝ → ℝ
  | [] => 0
  | x :: t => x + lsumR t

/-- `lsumR` in `Finset.range` form (mirror of `lsum_eq_sum_range`). -/
theorem lsumR_eq_sum_range (l : List ℝ) :
    lsumR l = ∑ j ∈ Finset.range l.length, l.getD j 0 := by
  induction l with
  | nil => simp [lsumR]
  | cons x t ih =>
    rw [lsumR, ih, List.length_cons, Finset.sum_range_succ']
    rw [List.getD_cons_zero]
    simp only [List.getD_cons_succ]
    ring

/-- Pointwise list-sum inequality over `ℝ` (mirror of `lsum_map_le_map`). -/
theorem lsumR_map_le_map {α : Type} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : lsumR (l.map f) ≤ lsumR (l.map g) := by
  induction l with
  | nil => simp [lsumR]
  | cons a t ih =>
    simp only [List.map_cons, lsumR]
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- `lsumR` of a mapped list at a pointwise-equal function. -/
theorem lsumR_map_congr {α : Type} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a = g a) : lsumR (l.map f) = lsumR (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, lsumR]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Model row over the extended quantities at a real point. -/
structure ModelRowXR where
  /-- real coefficients -/
  lc : List (LpVarX × ℝ)
  /-- real right-hand side -/
  rhs : ℝ

/-- The canonical cast of a landed (ℚ) model row to `ℝ`. -/
noncomputable def castModelXR (m : ModelRowX) : ModelRowXR :=
  { lc := m.lc.map (fun t => (t.1, ((t.2 : ℚ) : ℝ))), rhs := ((m.rhs : ℚ) : ℝ) }

/-- The per-instance model row over `ℝ`: the cast of the landed
`modelOfX` (whose 147-family dispatch is untouched). -/
noncomputable def modelOfXR (g : GraphData) (f : FamX) (i : Nat) : ModelRowXR :=
  castModelXR (modelOfX g f i)

/-- Model-row satisfaction over `ℝ` (mirror of `mSatX`). -/
def mSatRX (P : LpVarX → ℝ) (m : ModelRowXR) : Prop :=
  lsumR (m.lc.map (fun t => t.2 * P t.1)) ≤ m.rhs

/-- Row satisfaction over `ℝ` (mirror of `rowSatX`; the emitted row keeps
its landed `RowX` type). -/
def rowSatXR (P : LpVarX → ℝ) (r : RowX) : Prop :=
  lsumR (r.terms.map (fun t => ((t.2 : ℝ)) * P t.1)) ≤ ((r.rhs : ℝ))

/-- **The family's semantic statement at a real point**: the satisfaction
of its (casted) model row.  Defined — not dispatched — so `TermB.sound`'s
`hpre` and the global `ModelSatX` share one interface. -/
noncomputable def semOfXR (g : GraphData) (P : LpVarX → ℝ) (f : FamX) (i : Nat) : Prop :=
  mSatRX P (modelOfXR g f i)

/-! ## §2 The `.dat` rounding over `ℝ` -/

/-- `10^p` as a real (mirror of `q10`). -/
def q10R (p : Nat) : ℝ := (10 : ℝ) ^ p

/-- The emitted row in the `.dat`/HOL convention over `ℝ`: coefficient
`⌊aᵢ·10^p⌋`, whole row times `10^(p·mul)`; rhs `⌈b·10^(p·(mul+1))⌉`.
Mirrors `emitRowDatX` (same integers: the floor/ceil happen at the ℚ
values cast to `ℝ`). -/
noncomputable def emitRowDatXR (mul p : Nat) (m : ModelRowXR) : RowX :=
  { terms := m.lc.map (fun t => (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))),
    rhs := Int.ceil (m.rhs * q10R p * q10R (p * mul)) }

/-- The emitted row of the cast model row equals the landed emission of
the ℚ model row (the rounding is the same integer row). -/
theorem emitRowDatXR_cast (mul p : Nat) (m : ModelRowX) :
    emitRowDatXR mul p (castModelXR m) = emitRowDatX mul p m := by
  have hqR : ∀ n : Nat, q10R n = ((q10 n : ℚ) : ℝ) := by
    intro n
    simp [q10R, q10, Rat.cast_pow, Rat.cast_ofNat]
  have hpt : ∀ t : LpVarX × ℚ,
      ((fun t : LpVarX × ℝ =>
        (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))) ∘
        fun t : LpVarX × ℚ => (t.1, ((t.2 : ℚ) : ℝ))) t =
        (fun t : LpVarX × ℚ =>
          (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))) t := by
    intro t
    show (t.1, Int.floor (((t.2 : ℚ) : ℝ) * q10R p) * (10 : Int) ^ (p * mul)) =
         (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))
    rw [hqR p, ← Rat.cast_mul, Rat.floor_cast]
  have hmap : List.map
      ((fun t : LpVarX × ℝ =>
        (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))) ∘
        fun t : LpVarX × ℚ => (t.1, ((t.2 : ℚ) : ℝ))) m.lc
      = List.map (fun t : LpVarX × ℚ =>
          (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))) m.lc :=
    List.map_congr_left (fun t _ => hpt t)
  unfold emitRowDatXR emitRowDatX castModelXR
  dsimp only
  rw [List.map_map, hmap, hqR p, hqR (p * mul), ← Rat.cast_mul, ← Rat.cast_mul,
    Rat.ceil_cast]

/-- **Outward-rounding bridge over `ℝ`** (mirror of `emitRowDatX_valid`,
`LpSemKitX.lean:94`): a model row satisfied at a nonnegative real point
implies its `.dat` emitted integer row. -/
theorem emitRowDatXR_valid (P : LpVarX → ℝ) (m : ModelRowXR) (mul p : Nat)
    (hP : ∀ v ∈ m.lc.map (fun t => t.1), 0 ≤ P v) (h : mSatRX P m) :
    rowSatXR P (emitRowDatXR mul p m) := by
  set s : ℝ := q10R p with hs
  set s' : ℝ := q10R (p * mul) with hs'
  have hs0 : (0 : ℝ) ≤ s := by rw [hs]; unfold q10R; positivity
  have hs'0 : (0 : ℝ) ≤ s' := by rw [hs']; unfold q10R; positivity
  have hb : lsumR (List.map (fun t => t.2 * P t.1) m.lc) ≤ m.rhs := h
  have key : lsumR (List.map (fun t =>
        (((Int.floor (t.2 * s) : Int) : ℝ)) * s' * P t.1) m.lc)
      ≤ lsumR (List.map (fun t => t.2 * s * s' * P t.1) m.lc) := by
    refine lsumR_map_le_map m.lc _ _ ?_
    intro t ht
    have hPv : 0 ≤ P t.1 := hP t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hfloor : (((Int.floor (t.2 * s) : Int) : ℝ)) ≤ t.2 * s := Int.floor_le _
    have := mul_le_mul_of_nonneg_right hfloor (mul_nonneg hs'0 hPv)
    calc (((Int.floor (t.2 * s) : Int) : ℝ)) * s' * P t.1
        = (((Int.floor (t.2 * s) : Int) : ℝ)) * (s' * P t.1) := by ring
      _ ≤ (t.2 * s) * (s' * P t.1) := this
      _ = t.2 * s * s' * P t.1 := by ring
  have hsum : lsumR (List.map (fun t => t.2 * s * s' * P t.1) m.lc)
      = s * s' * lsumR (List.map (fun t => t.2 * P t.1) m.lc) := by
    induction m.lc with
    | nil => simp [lsumR]
    | cons u t ih =>
      simp only [List.map_cons, lsumR]
      rw [ih]; ring
  have hceil : m.rhs * s * s' ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℝ) := Int.le_ceil _
  have hbound : s * s' * lsumR (List.map (fun t => t.2 * P t.1) m.lc)
      ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℝ) := by
    have h1 : s * s' * lsumR (List.map (fun t => t.2 * P t.1) m.lc) ≤ s * s' * m.rhs := by
      have := mul_le_mul_of_nonneg_left hb (mul_nonneg hs0 hs'0)
      linarith [this]
    have h2 : s * s' * m.rhs = m.rhs * s * s' := by ring
    linarith [hceil, h1, h2]
  have hgoal : lsumR (List.map (fun t =>
        (((Int.floor (t.2 * s) : Int) : ℝ)) * s' * P t.1) m.lc)
      ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℝ) := by
    rw [hsum] at key
    exact key.trans hbound
  rw [rowSatXR, emitRowDatXR, List.map_map]
  have hpt : ∀ t ∈ m.lc,
      ((fun t : LpVarX × Int => ((t.2 : ℝ)) * P t.1) ∘
        fun t : LpVarX × ℝ => (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))) t
        = (((Int.floor (t.2 * q10R p) : Int) : ℝ)) * (((10 : ℝ) ^ (p * mul))) * P t.1 := by
    intro t ht
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [List.map_congr_left hpt]
  rw [← hs, ← hs']
  exact hgoal

/-! ## §3 The `.dat`-emitted row and its validity (all 147 families) -/

/-- **Instance validity over `ℝ`** (mirror of `rowValidOfDatX`,
`LpSemFamX.lean:559`): at any nonnegative real point satisfying the
family's model row (`semOfXR`), the `.dat`-emitted integer row is
satisfied.  One proof for all 147 extended families — the per-family
content is `modelOfX`'s landed dispatch. -/
theorem rowValidOfDatXR (g : GraphData) (p : Nat) (f : FamX) (i : Nat)
    (P : LpVarX → ℝ) (hP : ∀ v, 0 ≤ P v) (h : semOfXR g P f i) :
    rowSatXR P (rowOfDatX g p f i) := by
  simp only [rowOfDatX]
  rw [← emitRowDatXR_cast]
  exact emitRowDatXR_valid P (modelOfXR g f i) (mulOfX f) p (fun v _ => hP v) h

end Kepler.Text.LP.G5
end

/-! ### Section: `TermBound` -/
section
namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open Kepler.LP

/-- Equality of propositions from an equality proof (lane-local). -/
theorem iff_of_eq' {a b : Prop} (h : a = b) : a ↔ b :=
  ⟨fun x => h ▸ x, fun y => h.symm ▸ y⟩

/-- `getD` at the index of a member is the member (lane-local; mirrors
`LpTermX.idxOf_lt_succ`'s toolkit). -/
theorem getD_idxOf_self {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (a d : α), a ∈ l → l.getD (l.idxOf a) d = a := by
  intro l
  induction l with
  | nil => intro a d h; cases h
  | cons b bs ih =>
    intro a d h
    by_cases hba : a = b
    · subst hba
      rw [List.idxOf_cons_self]
      rfl
    · have hb : (b == a) = false := by
        rw [Bool.eq_false_iff]
        intro h'
        exact hba (beq_iff_eq.mp h').symm
      rw [List.idxOf_cons, hb]
      show (b :: bs).getD (List.idxOf a bs + 1) d = a
      rw [List.getD_cons_succ]
      exact ih a d (by
        cases h with
        | head => exact absurd rfl hba
        | tail _ hm => exact hm)

/-! ## §7 Sparse-column semantics of the builder -/

/-- `Kepler.LP.SparseI.get` on a cons with a non-matching key passes
through. -/
theorem get_cons_of_ne {s : Kepler.LP.SparseI} (p : Nat × Int) (k : Nat)
    (h : p.1 ≠ k) :
    Kepler.LP.SparseI.get (p :: s) k = Kepler.LP.SparseI.get s k := by
  simp only [Kepler.LP.SparseI.get, List.foldr_cons, ite_eq_right h]

/-- `Kepler.LP.SparseI.get` on a cons with a matching key adds the
coefficient. -/
theorem get_cons_eq {s : Kepler.LP.SparseI} (i : Nat) (a : Int) (k : Nat)
    (h : i = k) :
    Kepler.LP.SparseI.get ((i, a) :: s) k = a + Kepler.LP.SparseI.get s k := by
  simp only [Kepler.LP.SparseI.get, List.foldr_cons, ite_eq_left h]

/-- Entries of rows `≥ i+1` have keys `≥ i+1`, so a smaller key reads 0. -/
theorem get_colEntriesM_gt (j : Nat) : ∀ (ms : List (List (Nat × Int)))
    (i k : Nat), k < i → Kepler.LP.SparseI.get (TermB.colEntriesM j i ms) k = 0 := by
  intro ms
  induction ms with
  | nil => intro i k _; rfl
  | cons m ms ih =>
    intro i k hk
    simp only [TermB.colEntriesM]
    by_cases ha : TermB.denseCoeffM m j = 0
    · rw [ite_eq_left ha]
      exact ih (i + 1) k (by omega)
    · rw [ite_eq_right ha, get_cons_of_ne (i, TermB.denseCoeffM m j) k (by
        intro h
        simp at h
        omega)]
      exact ih (i + 1) k (by omega)

/-- The self entry of column `j` at row `i` is the row's accumulated
coefficient. -/
theorem get_colEntriesM_self (j : Nat) (m : List (Nat × Int))
    (ms : List (List (Nat × Int))) (i : Nat) :
    Kepler.LP.SparseI.get (TermB.colEntriesM j i (m :: ms)) i
      = TermB.denseCoeffM m j := by
  simp only [TermB.colEntriesM]
  by_cases ha : TermB.denseCoeffM m j = 0
  · rw [ite_eq_left ha, get_colEntriesM_gt j ms (i + 1) i (by omega), ha.symm]
  · rw [ite_eq_right ha, get_cons_eq i (TermB.denseCoeffM m j) i rfl,
      get_colEntriesM_gt j ms (i + 1) i (by omega), add_zero]

/-- **Synchronized shift**: dropping the head mapped row shifts the entry
index and the key together. -/
theorem get_colEntriesM_shiftIdx (j : Nat) :
    ∀ (ms : List (List (Nat × Int))) (i k : Nat),
      Kepler.LP.SparseI.get (TermB.colEntriesM j (i + 1) ms) (k + 1)
        = Kepler.LP.SparseI.get (TermB.colEntriesM j i ms) k := by
  intro ms
  induction ms with
  | nil => intro i k; rfl
  | cons m ms ih =>
    intro i k
    simp only [TermB.colEntriesM]
    by_cases ha : TermB.denseCoeffM m j = 0
    · rw [ite_eq_left ha, ite_eq_left ha, ih (i + 1) k]
    · rw [ite_eq_right ha, ite_eq_right ha]
      by_cases hik : i = k
      · rw [get_cons_eq (i + 1) (TermB.denseCoeffM m j) (k + 1) (by rw [hik]),
          get_cons_eq i (TermB.denseCoeffM m j) k hik,
          ih (i + 1) k]
      · rw [get_cons_of_ne (i + 1, TermB.denseCoeffM m j) (k + 1) (by
          intro hc
          simp at hc
          omega),
          get_cons_of_ne (i, TermB.denseCoeffM m j) k (by
          intro hc
          simp at hc
          omega),
          ih (i + 1) k]

/-- **The builder's sparse-column semantics**: column `j` of the built LP
reads, at row `k`, exactly the accumulated coefficient of the `k`-th
mapped row. -/
theorem get_colEntriesM (j : Nat) :
    ∀ (ms : List (List (Nat × Int))) (k : Nat),
      Kepler.LP.SparseI.get (TermB.colEntriesM j 0 ms) k
        = TermB.denseCoeffM (ms.getD k []) j := by
  intro ms
  induction ms with
  | nil => intro k; rfl
  | cons m ms ih =>
    intro k
    cases k with
    | zero =>
      rw [get_colEntriesM_self j m ms 0]
      rfl
    | succ k =>
      rw [show Kepler.LP.SparseI.get (TermB.colEntriesM j 0 (m :: ms)) (k + 1)
          = Kepler.LP.SparseI.get (TermB.colEntriesM j 1 ms) (k + 1) by
        simp only [TermB.colEntriesM]
        split <;> rfl,
        get_colEntriesM_shiftIdx j ms 0 k, ih k]
      rfl


/-! ## §1 Row evaluation of the built LP -/

/-- The built LP's row evaluation reads each column's sparse entries —
i.e. the accumulated coefficient of the `i`-th mapped row. -/
theorem cmRowEvalR_cmOfMapped (objFn : Nat → Int) (ncols : Nat)
    (ms : List (List (Nat × Int))) (rhs : List Int) (i : Nat) (x : List ℝ) :
    cmRowEvalR (TermB.cmOfMapped objFn ncols ms rhs) i x
      = ∑ j ∈ Finset.range ncols,
          (((Kepler.LP.SparseI.get (TermB.colEntriesM j 0 ms) i : Int) : ℝ)) * x.getD j 0 := by
  unfold cmRowEvalR
  have hlen : (TermB.cmOfMapped objFn ncols ms rhs).cs.length = ncols := by
    simp [TermB.cmOfMapped, List.length_map, List.length_range]
  rw [hlen]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < ncols := Finset.mem_range.mp hj
  show (((Kepler.LP.LPCM.col (TermB.cmOfMapped objFn ncols ms rhs) j).get i : Int) : ℝ)
      * x.getD j 0 = _
  have hcol : (Kepler.LP.LPCM.col (TermB.cmOfMapped objFn ncols ms rhs) j).get i
      = Kepler.LP.SparseI.get (TermB.colEntriesM j 0 ms) i := by
    show Kepler.LP.SparseI.get
        (((List.range ncols).map
          (fun k => (objFn k, TermB.colEntriesM k 0 ms))).getD j default).2 i = _
    rw [getD_range_mapX ncols j _ default hj']
  rw [hcol]

/-- `denseFoldM` as a conditional Finset sum with an explicit default. -/
theorem denseFoldM_eq_sum_d (j : Nat) : ∀ (m : List (Nat × Int)) (acc : Int)
    (d : Nat × Int), (TermB.denseFoldM j m acc : ℝ) = (acc : ℝ) +
      ∑ k ∈ Finset.range m.length,
        (if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0) := by
  intro m
  induction m with
  | nil => intro acc d; simp [TermB.denseFoldM]
  | cons t ts ih =>
    intro acc d
    rw [TermB.denseFoldM, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hstep : (((if t.1 == j then acc + t.2 else acc : Int)) : ℝ)
        = (acc : ℝ) + (if t.1 = j then ((t.2 : ℝ)) else 0) := by
      by_cases hc : t.1 = j
      · rw [ite_eq_left (by simp [hc]), ite_eq_left hc]; push_cast; ring
      · rw [ite_eq_right (by simp [hc]), ite_eq_right hc]; ring
    rw [hstep]; ring

/-- Accumulated coefficient in Finset-sum form with an explicit default. -/
theorem denseCoeffM_eq_sum_d (m : List (Nat × Int)) (j : Nat) (d : Nat × Int) :
    (TermB.denseCoeffM m j : ℝ) =
      ∑ k ∈ Finset.range m.length,
        (if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0) := by
  simpa [TermB.denseCoeffM] using denseFoldM_eq_sum_d j m 0 d

/-- Scatter identity for mapped rows over `ℝ` with an explicit `getD`
default (so it can be matched with the row's own convention). -/
theorem sum_denseCoeffM_d (ncols : Nat) (m : List (Nat × Int)) (x : List ℝ)
    (d : Nat × Int)
    (hj : ∀ k < m.length, (m.getD k d).1 < ncols) :
    (∑ j ∈ Finset.range ncols, ((TermB.denseCoeffM m j : ℝ)) * x.getD j 0)
      = ∑ k ∈ Finset.range m.length,
          (((m.getD k d).2 : ℝ)) * x.getD (m.getD k d).1 0 := by
  calc ∑ j ∈ Finset.range ncols, ((TermB.denseCoeffM m j : ℝ)) * x.getD j 0
      = ∑ j ∈ Finset.range ncols,
          (∑ k ∈ Finset.range m.length,
            (if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0)) *
            x.getD j 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [denseCoeffM_eq_sum_d]
    _ = ∑ j ∈ Finset.range ncols, ∑ k ∈ Finset.range m.length,
          ((if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0) *
            x.getD j 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ k ∈ Finset.range m.length, ∑ j ∈ Finset.range ncols,
          ((if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0) *
            x.getD j 0) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range m.length,
          (((m.getD k d).2 : ℝ)) * x.getD (m.getD k d).1 0 := by
        refine Finset.sum_congr rfl fun k hkmem => ?_
        have hkl : (m.getD k d).1 < ncols := hj k (Finset.mem_range.mp hkmem)
        have hstep : ∀ j ∈ Finset.range ncols,
            ((if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0) *
              x.getD j 0)
            = if (m.getD k d).1 = j then
                (((m.getD k d).2 : ℝ)) * x.getD j 0 else 0 := by
          intro j _
          by_cases h : (m.getD k d).1 = j <;> simp
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq (Finset.range ncols)
          (m.getD k d).1 (fun j => (((m.getD k d).2 : ℝ)) * x.getD j 0),
          ite_eq_left (Finset.mem_range.mpr hkl)]

/-- The built LP's row `i` at `x` is the sparse sum over the `i`-th mapped
row (explicit `getD` default). -/
theorem cmRowEvalR_eq_scatter (objFn : Nat → Int) (ncols : Nat)
    (ms : List (List (Nat × Int))) (rhs : List Int) (i : Nat) (x : List ℝ)
    (d : Nat × Int)
    (hj : ∀ k < (ms.getD i []).length, ((ms.getD i []).getD k d).1 < ncols) :
    cmRowEvalR (TermB.cmOfMapped objFn ncols ms rhs) i x
      = ∑ k ∈ Finset.range (ms.getD i []).length,
          (((ms.getD i []).getD k d).2 : ℝ) * x.getD ((ms.getD i []).getD k d).1 0 := by
  rw [cmRowEvalR_cmOfMapped]
  have hcc : (∑ j ∈ Finset.range ncols,
        (((Kepler.LP.SparseI.get (TermB.colEntriesM j 0 ms) i : Int) : ℝ)) * x.getD j 0)
      = ∑ j ∈ Finset.range ncols,
          ((TermB.denseCoeffM (ms.getD i []) j : ℝ)) * x.getD j 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [get_colEntriesM]
  rw [hcc]
  exact sum_denseCoeffM_d ncols (ms.getD i []) x d hj

/-! ## §2 The LP point of a terminal point -/

/-- The real LP point of a terminal point `P` (value at each column). -/
def pointOf (T : TermB) (P : LpVarX → ℝ) : List ℝ :=
  (List.range T.cols.length).map (fun j => P (T.cols.getD j LpVarX.dummy))

theorem pointOf_getD (T : TermB) (P : LpVarX → ℝ) (j : Nat) (hj : j < T.cols.length) :
    (pointOf T P).getD j 0 = P (T.cols.getD j LpVarX.dummy) :=
  Kepler.LP.mapRange_getD _ _ 0 j hj

theorem pointOf_getD_colOf (T : TermB) (P : LpVarX → ℝ) (v : LpVarX)
    (hv : v ∈ T.cols) : (pointOf T P).getD (T.colOf v) 0 = P v := by
  show (pointOf T P).getD (T.cols.idxOf v) 0 = P v
  rw [pointOf_getD T P _ (List.idxOf_lt_length_iff.mpr hv)]
  rw [getD_idxOf_self T.cols v LpVarX.dummy hv]

/-- `rowSatXR` in sparse Finset form (mirror of `rowSat_iff_sparseX`). -/
theorem rowSatXR_sparse (P : LpVarX → ℝ) (r : RowX) :
    rowSatXR P r ↔ (∑ k ∈ Finset.range r.terms.length,
        (((r.terms.getD k rowDefX).2 : ℝ)) * P ((r.terms.getD k rowDefX).1))
      ≤ ((r.rhs : ℝ)) := by
  unfold rowSatXR
  rw [lsumR_eq_sum_range, List.length_map]
  refine iff_of_eq' (congrArg (fun s => s ≤ ((r.rhs : ℝ))) ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (0 : ℝ) = (fun t => ((t.2 : ℝ)) * P t.1) rowDefX from by
    simp [rowDefX, LpVarX.dummy, LpVar.dummy]]
  rw [getD_mapX r.terms (fun t => ((t.2 : ℝ)) * P t.1) j rowDefX]

/-! ## §3 The objective bridge -/

/-- The objective sum over the `ln`-indicator of `cols` at a point read
through `cols` is the real sum over the `ln` columns of `cols`. -/
theorem objSum_eq_lsumR (cols : List LpVarX) (P : LpVarX → ℝ) :
    ∑ j ∈ Finset.range cols.length,
        (((TermB.lnObj cols j : Int) : ℝ)) * P (cols.getD j LpVarX.dummy)
      = lsumR ((cols.filter TermB.isLnVar).map P) := by
  induction cols with
  | nil => simp [TermB.lnObj, TermB.isLnVar, lsumR]
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have hpre : ∀ j ∈ Finset.range cs.length,
        (((TermB.lnObj (c :: cs) (j + 1) : Int) : ℝ)) * P ((c :: cs).getD (j + 1) LpVarX.dummy)
        = (((TermB.lnObj cs j : Int) : ℝ)) * P (cs.getD j LpVarX.dummy) := fun j _ => rfl
    rw [Finset.sum_congr rfl hpre, ih]
    by_cases hc : TermB.isLnVar c = true
    · rw [List.filter_cons, ite_eq_left hc]
      have h0 : TermB.lnObj (c :: cs) 0 = (1 : Int) := by
        show (if TermB.isLnVar c then (1 : Int) else 0) = 1
        rw [ite_eq_left hc]
      rw [h0, Int.cast_one]
      simp only [lsumR, List.map_cons, one_mul, List.getD_cons_zero]
      ring
    · rw [List.filter_cons, ite_eq_right hc]
      have h0 : TermB.lnObj (c :: cs) 0 = (0 : Int) := by
        show (if TermB.isLnVar c then (1 : Int) else 0) = 0
        rw [ite_eq_right hc]
      rw [h0, Int.cast_zero]
      simp only [zero_mul, List.getD_cons_zero]
      ring

/-- The built LP's objective at the terminal point is the `ln` sum of the
terminal's columns. -/
theorem cmObjR_cmOfMapped_ln (T : TermB) (P : LpVarX → ℝ)
    (lit : FamX → GraphData → Nat → RowX) :
    cmObjR (T.coreOfLitW lit) (pointOf T P)
      = lsumR ((T.cols.filter TermB.isLnVar).map P) := by
  have hlen : (T.coreOfLitW lit).cs.length = T.cols.length := by
    simp [TermB.coreOfLitW, TermB.cmOfMapped, List.length_map, List.length_range]
  have hsum : ∀ j ∈ Finset.range T.cols.length,
      (((Kepler.LP.objCoeff (T.coreOfLitW lit) j : Int) : ℝ)) * (pointOf T P).getD j 0
      = (((TermB.lnObj T.cols j : Int) : ℝ)) * P (T.cols.getD j LpVarX.dummy) := by
    intro j hj
    have hj' : j < T.cols.length := Finset.mem_range.mp hj
    have hobjc : Kepler.LP.objCoeff (T.coreOfLitW lit) j = TermB.lnObj T.cols j := by
      show ((T.coreOfLitW lit).cs.getD j default).1 = _
      rw [show (T.coreOfLitW lit).cs
          = (List.range T.cols.length).map
              (fun k => (T.lnObjCols k, TermB.colEntriesM k 0 (T.mapRows lit)))
          from rfl,
        getD_range_mapX T.cols.length j _ default hj']
      rfl
    rw [hobjc, pointOf_getD T P j hj']
  unfold cmObjR
  rw [hlen, Finset.sum_congr rfl hsum, objSum_eq_lsumR]

/-! ## §4 The literal LP is the definitional LP -/

/-- `coreOfLit` equals `coreOfData` at every archived precision (the
dispatch lands on the landed `litRowP{p}_spec` theorems). -/
theorem coreOfLit_eq_coreOfData (T : TermB) (hp : 3 ≤ T.p ∧ T.p ≤ 7) :
    T.coreOfLit = T.coreOfData := by
  have hfun : ∀ (f : FamX) (g : GraphData) (i : Nat),
      TermB.litRowB T.p f g i = rowOfDatX g T.p f i :=
    fun f g i => TermB.litRowB_spec T.p f g i hp.1 hp.2
  have hrowseq : T.mapRows (TermB.litRowB T.p)
      = T.mapRows (fun f g i => rowOfDatX g T.p f i) := by
    show (T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).terms)).map (T.mapRow)
        = (T.insts.map (fun e => (rowOfDatX T.g T.p e.1 e.2).terms)).map (T.mapRow)
    have hin : T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).terms)
        = T.insts.map (fun e => (rowOfDatX T.g T.p e.1 e.2).terms) :=
      List.map_congr_left (fun e _ => by rw [hfun])
    rw [hin]
  have hrhseq : T.rhsOf (TermB.litRowB T.p)
      = T.rhsOf (fun f g i => rowOfDatX g T.p f i) := by
    show T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).rhs)
        = T.insts.map (fun e => (rowOfDatX T.g T.p e.1 e.2).rhs)
    exact List.map_congr_left (fun e _ => by rw [hfun])
  show TermB.cmOfMapped T.lnObjCols T.cols.length (T.mapRows (TermB.litRowB T.p))
      (T.rhsOf (TermB.litRowB T.p))
    = TermB.cmOfMapped T.lnObjCols T.cols.length
        (T.mapRows (fun f g i => rowOfDatX g T.p f i))
        (T.rhsOf (fun f g i => rowOfDatX g T.p f i))
  rw [hrowseq, hrhseq]

/-! ## §5 `TermBound` and terminal soundness -/

/-- The bound-route certificate attached to a terminal: the landed pin's
payload plus the per-record payload binding. -/
structure TermBound (T : TermB) where
  /-- the decoded LP (`pin.lp`) -/
  lp : Kepler.LP.LPCM
  /-- dual tree depth -/
  d : Nat
  /-- integer dual vector -/
  Y : List Int
  /-- integer denominator -/
  D : Nat
  /-- bound numerator -/
  G : Int
  /-- the landed kernel dual check (`pin.dual_check`) -/
  check : checkDualCMTF lp d (ITree.ofList Y d) Y D G = true
  /-- the landed terminal bound (`pin.gamma_lt`) -/
  bound : (G : Int) < 12 * (D : Int)
  /-- the per-record payload binding (kernel decide in the data module) -/
  payload : lp = T.coreOfLit

/-- Package a landed pin with the record data and the payload binding. -/
def TermB.ofPin (id : String) (T : TermB) (pin : Kepler.Text.LP.LpTerminalPin id)
    (hpay : pin.lp = T.coreOfLit) : TermBound T :=
  { lp := pin.lp, d := pin.d, Y := pin.Y, D := pin.D, G := pin.G,
    check := pin.check, bound := pin.bound, payload := hpay }

/-- **Terminal soundness (bound route).**  If the landed certificate passes
the kernel dual check with `G < 12·D`, the payload binding pins `lp` to
the record's literal rows, and a real point is nonnegative, satisfies
every archived instance (`semOfXR`), has all its row variables inside
`cols`, and reaches the main row `12 ≤ Σ ln` — then no such point exists. -/
theorem TermBound.sound (T : TermB) (tb : TermBound T)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7)
    (P : LpVarX → ℝ) (hpos : ∀ v, 0 ≤ P v)
    (hpre : ∀ e ∈ T.insts, semOfXR T.g P e.1 e.2)
    (hcols : ∀ e ∈ T.insts,
      ∀ t ∈ (rowOfDatX T.g T.p e.1 e.2).terms, t.1 ∈ T.cols)
    (hln : T.cols.filter TermB.isLnVar = T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hmain : 12 ≤ lsumR (T.g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))) :
    False := by
  -- column count and point length
  have hcsl : tb.lp.cs.length = T.cols.length := by
    rw [tb.payload]
    simp [TermB.coreOfLit, TermB.coreOfLitW, TermB.cmOfMapped,
      List.length_map, List.length_range]
  have hxlen : (pointOf T P).length = tb.lp.cs.length := by
    simp [pointOf, List.length_map, List.length_range, hcsl]
  -- the rhs value per row is the instance rhs
  have hbval : ∀ i < tb.lp.b.length,
      (tb.lp.b.getD i 0 : ℝ)
        = ((TermB.litRowB T.p (T.insts.getD i (FamX.main, 0)).1
            T.g (T.insts.getD i (FamX.main, 0)).2).rhs : ℝ) := by
    intro i hi
    have hb' : tb.lp.b = T.rhsOf (TermB.litRowB T.p) := by
      rw [tb.payload]; rfl
    have hilen : i < T.insts.length := by
      have hb : tb.lp.b.length = T.insts.length := by
        rw [tb.payload]
        simp [TermB.coreOfLit, TermB.coreOfLitW, TermB.cmOfMapped, TermB.rhsOf]
      rw [← hb]; exact hi
    rw [hb']
    show ((T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).rhs)).getD i 0 : ℝ)
        = ((TermB.litRowB T.p (T.insts.getD i (FamX.main, 0)).1
            T.g (T.insts.getD i (FamX.main, 0)).2).rhs : ℝ)
    rw [getD_map_of_ltX _ _ (0 : Int) (FamX.main, 0) hilen]
  -- feasibility at every row
  have hfeas : ∀ i < tb.lp.b.length,
      cmRowEvalR tb.lp i (pointOf T P) ≤ (tb.lp.b.getD i 0 : ℝ) := by
    intro i hi
    have hilen : i < T.insts.length := by
      have hb : tb.lp.b.length = T.insts.length := by
        rw [tb.payload]
        simp [TermB.coreOfLit, TermB.coreOfLitW, TermB.cmOfMapped, TermB.rhsOf]
      rw [← hb]; exact hi
    have hm : T.insts.getD i (FamX.main, 0) ∈ T.insts := getD_memX hilen
    set e : FamX × Nat := T.insts.getD i (FamX.main, 0) with he
    have hrwsat : rowSatXR P (rowOfDatX T.g T.p e.1 e.2) :=
      rowValidOfDatXR T.g T.p _ _ P hpos (hpre _ hm)
    rw [rowSatXR_sparse] at hrwsat
    have hfun' : TermB.litRowB T.p e.1 T.g e.2 = rowOfDatX T.g T.p e.1 e.2 :=
      TermB.litRowB_spec T.p e.1 T.g e.2 hp.1 hp.2
    have hmapped : (T.mapRows (TermB.litRowB T.p)).getD i []
        = T.mapRow ((TermB.litRowB T.p e.1 T.g e.2).terms) := by
      show ((T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).terms))
          |>.map (T.mapRow)).getD i [] = _
      rw [getD_map_of_ltX (T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).terms))
        (T.mapRow) ([] : List (Nat × Int)) [] (by simpa using hilen)]
      rw [getD_map_of_ltX T.insts (fun e => (TermB.litRowB T.p e.1 T.g e.2).terms)
        ([] : List (LpVarX × Int)) (FamX.main, 0) hilen]
    -- unfold the payload into the built LP and apply the scatter identity
    rw [tb.payload]
    unfold TermB.coreOfLit TermB.coreOfLitW
    rw [cmRowEvalR_eq_scatter T.lnObjCols T.cols.length
      (T.mapRows (TermB.litRowB T.p)) (T.rhsOf (TermB.litRowB T.p)) i (pointOf T P)
      (T.colOf rowDefX.1, rowDefX.2)]
    · -- match the scatter sum with the sparse row satisfaction
      rw [hmapped, hfun']
      have hmlen : (T.mapRow (rowOfDatX T.g T.p e.1 e.2).terms).length
          = (rowOfDatX T.g T.p e.1 e.2).terms.length := by
        simp [TermB.mapRow]
      have key : ∀ k ∈ Finset.range (T.mapRow (rowOfDatX T.g T.p e.1 e.2).terms).length,
          (((T.mapRow (rowOfDatX T.g T.p e.1 e.2).terms).getD k
              (T.colOf rowDefX.1, rowDefX.2)).2 : ℝ)
            * (pointOf T P).getD ((T.mapRow (rowOfDatX T.g T.p e.1 e.2).terms).getD k
                (T.colOf rowDefX.1, rowDefX.2)).1 0
          = (((rowOfDatX T.g T.p e.1 e.2).terms.getD k rowDefX).2 : ℝ)
            * P ((rowOfDatX T.g T.p e.1 e.2).terms.getD k rowDefX).1 := by
        intro k hkmem
        show (((rowOfDatX T.g T.p e.1 e.2).terms.map
            (fun t => (T.colOf t.1, t.2))).getD k (T.colOf rowDefX.1, rowDefX.2)).2
          * (pointOf T P).getD (((rowOfDatX T.g T.p e.1 e.2).terms.map
            (fun t => (T.colOf t.1, t.2))).getD k (T.colOf rowDefX.1, rowDefX.2)).1 0 = _
        rw [getD_mapX (rowOfDatX T.g T.p e.1 e.2).terms
          (fun t => (T.colOf t.1, t.2)) k rowDefX]
        have hvk : (rowOfDatX T.g T.p e.1 e.2).terms.getD k rowDefX
            ∈ (rowOfDatX T.g T.p e.1 e.2).terms :=
          getD_memX (by rw [hmlen] at hkmem; exact Finset.mem_range.mp hkmem)
        rw [pointOf_getD_colOf T P _ (hcols e hm _ hvk)]
      rw [Finset.sum_congr rfl key, hmlen]
      rw [show (((have rows := T.mapRows (TermB.litRowB T.p);
            have rhs := T.rhsOf (TermB.litRowB T.p);
            TermB.cmOfMapped T.lnObjCols T.cols.length rows rhs).b.getD i 0 : Int) : ℝ)
          = ((rowOfDatX T.g T.p e.1 e.2).rhs : ℝ) from by
        show ((T.rhsOf (TermB.litRowB T.p)).getD i 0 : ℝ) = _
        rw [show T.rhsOf (TermB.litRowB T.p)
            = T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).rhs) from rfl]
        rw [getD_map_of_ltX T.insts (fun e => (TermB.litRowB T.p e.1 T.g e.2).rhs)
          (0 : Int) (FamX.main, 0) hilen]
        rw [hfun']]
      exact hrwsat
    · -- side goal: mapped keys stay inside `cols`
      intro k hk
      have hk' : k < (TermB.litRowB T.p e.1 T.g e.2).terms.length := by
        rw [hmapped] at hk
        simpa [TermB.mapRow] using hk
      rw [hmapped, hfun']
      show (((rowOfDatX T.g T.p e.1 e.2).terms.map
          (fun t => (T.colOf t.1, t.2))).getD k (T.colOf rowDefX.1, rowDefX.2)).1
        < T.cols.length
      rw [getD_mapX (rowOfDatX T.g T.p e.1 e.2).terms
        (fun t => (T.colOf t.1, t.2)) k rowDefX]
      have hvk : (rowOfDatX T.g T.p e.1 e.2).terms.getD k rowDefX
          ∈ (rowOfDatX T.g T.p e.1 e.2).terms :=
        getD_memX (by rw [hfun'] at hk'; exact hk')
      exact List.idxOf_lt_length_iff.mpr (hcols e hm _ hvk)
  -- weak duality over ℝ
  have hdual := checkDualCMTF_soundR tb.lp tb.d tb.Y tb.D tb.G tb.check
    (pointOf T P) hxlen
    (fun j hj => by
      rw [pointOf_getD T P j (by rw [← hcsl]; exact hj)]
      exact hpos _)
    (fun i hi => hfeas i hi)
  -- the objective is the ln sum
  have hobj : cmObjR tb.lp (pointOf T P)
      = lsumR (T.g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x)))) := by
    rw [tb.payload]
    unfold TermB.coreOfLit
    rw [cmObjR_cmOfMapped_ln T P (TermB.litRowB T.p), hln, List.map_map]
    rfl
  rw [hobj] at hdual
  -- the bound closes the contradiction
  have hDpos : (0 : ℝ) < (tb.D : ℝ) := by
    have h1 : 0 < tb.D := by
      have h2 := tb.check
      simp only [checkDualCMTF, checkDualCMTBaseFlat, Bool.and_eq_true,
        decide_eq_true_eq] at h2
      exact (h2.1.1.1.1.1).1
    exact_mod_cast h1
  have hGD : ((tb.G : ℝ)) / ((tb.D : ℝ)) < 12 := by
    rw [div_lt_iff₀ hDpos]
    have h : ((tb.G : Int) : ℝ) < ((12 * (tb.D : Int) : Int) : ℝ) := by
      exact_mod_cast tb.bound
    push_cast at h
    linarith
  -- 12 ≤ lnSum ≤ G/D < 12 is contradictory
  linarith

/-! ## Packed Byte-Equality Lift (`LpPackedEq`) -/

/-! ## §1 The generic decode of a pin-shaped packed triple -/

/-- Column-major LP decoded from a `(packedC, packedB)` pair (the M-05
pin layout: two 16-bit header words stripped, then `PinKit`'s direct
decoders; mirrors every `Kepler.LP.M05.T<id>t<k>` module's `lp` body). -/
def pinLpOf (Wc Wr lnStart lnLen ncols nrows : Nat) (C B : Nat) :
    Kepler.LP.LPCM :=
  { cs := (Kepler.LP.M05.decCsObj Wc lnStart lnLen 0 (C / 65536 / 65536) ncols).1,
    b := (LpPackedCheck.decRhss Wr (B / 65536) nrows).1 }

/-- The decoded integer dual vector from a packed multiplier payload. -/
def pinYOf (Wm nrows : Nat) (M : Nat) : List Int :=
  (Kepler.LP.M05.decMultsI Wm (M / 65536) nrows).1

/-- Decode face, congruence form: equal packed bytes decode to equal
LPs (per-record cost ≈0 — pure congruence, no decoder re-run). -/
theorem pinLpOf_congr {Wc Wr ls ll nC nR C B C' B' : Nat}
    (hC : C = C') (hB : B = B') :
    pinLpOf Wc Wr ls ll nC nR C B = pinLpOf Wc Wr ls ll nC nR C' B' := by
  rw [hC, hB]

/-- Decode face, dual-vector form. -/
theorem pinYOf_congr {Wm nR M M' : Nat} (hM : M = M') :
    pinYOf Wm nR M = pinYOf Wm nR M' := by
  rw [hM]

/-! ## §2 The payload slot on the packed route -/

/-- **Packed-route payload decomposition** (WO-2 wiring).  The Phase A
payload slot `pin.lp = T.coreOfLit` is produced from

* `hdec` — the per-record decode face (`rfl` in the pin module),
* `hC`/`hB` — the per-record packed face (the landed batch `packedEq`
  decide),
* `hasm` — the assembly face (generator SELFCHECK per the 2026-12-07
  trust basis; explicit hypothesis, never silent),
* `hp` — the archived precision, firing the landed `litRowP{p}_spec`
  chain (`coreOfLit_eq_coreOfData`). -/
theorem payload_of_packedEq {T : TermB} {id : String}
    (pin : Kepler.Text.LP.LpTerminalPin id)
    {Wc Wr ls ll nC nR C B PC PB : Nat}
    (hdec : pin.lp = pinLpOf Wc Wr ls ll nC nR PC PB)
    (hC : PC = C) (hB : PB = B)
    (hasm : pinLpOf Wc Wr ls ll nC nR C B = T.coreOfData)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7) :
    pin.lp = T.coreOfLit := by
  rw [hdec, hC, hB, hasm]
  exact (coreOfLit_eq_coreOfData T hp).symm

/-- Package a landed pin + the packed chain into the Phase A `TermBound`
(`TermB.ofPin` at the packed route), so `TermBound.sound` consumes it
unchanged.  `PC`/`PB` are the pin module's `packedC`/`packedB` defs (the
`LpTerminalPin` structure carries only the decoded payload; the packed
bytes live in the record namespace), `hasm` is the generator-carried
assembly slot (see §0 face 3). -/
def TermB.ofPinPacked (id : String) (T : TermB)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7) (pin : Kepler.Text.LP.LpTerminalPin id)
    {Wc Wr ls ll nC nR C B PC PB : Nat}
    (hdec : pin.lp = pinLpOf Wc Wr ls ll nC nR PC PB)
    (hC : PC = C) (hB : PB = B)
    (hasm : pinLpOf Wc Wr ls ll nC nR C B = T.coreOfData) :
    TermBound T :=
  { lp := pin.lp, d := pin.d, Y := pin.Y, D := pin.D, G := pin.G,
    check := pin.check, bound := pin.bound,
    payload := payload_of_packedEq pin hdec hC hB hasm hp }

/-- **Terminal soundness, packed-route packaging**: `TermBound.sound`
applied to `TermB.ofPinPacked`, stated directly on the chain facts so a
WO-3 consumer needs nothing else. -/
theorem TermBound.sound_packed {T : TermB} {id : String}
    (hp : 3 ≤ T.p ∧ T.p ≤ 7) (pin : Kepler.Text.LP.LpTerminalPin id)
    {Wc Wr ls ll nC nR C B PC PB : Nat}
    (hdec : pin.lp = pinLpOf Wc Wr ls ll nC nR PC PB)
    (hC : PC = C) (hB : PB = B)
    (hasm : pinLpOf Wc Wr ls ll nC nR C B = T.coreOfData)
    (P : LpVarX → ℝ) (hpos : ∀ v, 0 ≤ P v)
    (hpre : ∀ e ∈ T.insts, semOfXR T.g P e.1 e.2)
    (hcols : ∀ e ∈ T.insts,
      ∀ t ∈ (rowOfDatX T.g T.p e.1 e.2).terms, t.1 ∈ T.cols)
    (hln : T.cols.filter TermB.isLnVar = T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hmain : 12 ≤ lsumR (T.g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))) :
    False :=
  TermBound.sound T (TermB.ofPinPacked id T hp pin hdec hC hB hasm) hp
    P hpos hpre hcols hln hmain

end Kepler.Text.LP.G5
end
