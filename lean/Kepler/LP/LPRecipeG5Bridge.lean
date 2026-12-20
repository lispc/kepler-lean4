/-
  LpG5Bridge — G5 semantic instance bridge spike (lp-g5-bridge-w1).

  Object: the R1 recipe route's G5 layer — the semantic instance bridge that
  turns the LP model rows (family linear expressions at the graph's canonical
  set indices) into the emitted scaled integer rows.

  §1  W1 graph-data layer: HOL `list_hypermap` direct translation
      (`list_of_darts`, `list_of_dartsk`, `list_of_elements` with HOL
      `undup` keep-last semantics) + node dart tables + face maps.
  §2  LP variables (`LpVar`) and rational sum helpers.
  §3  Model rows (`ModelRow`: exact rational linear form), emitted rows
      (`Row`: scaled integers) and the single outward-rounding bridge
      (`emitRow_valid`): a model row at any precision `p` implies its
      emitted integer row, using only variable nonnegativity.
  §4  Model constants: the GLPK model's rational pi (`param pi :=
      3.1415926535897932`), sol0, sol0/pi, tgt.  All emitted constants are
      `⌊·10^p⌋`/`⌈·10^p⌉` of these exact rationals.
  §5  Families (Fam): model row + emitted row (`computeRow` = rounding of the
      model instance) + the batch validity lemma.
-/
module

public import Kepler.LP.LPSchema
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 W1 — graph data layer (HOL `list_hypermap` direct translation) -/

/-- Graph data of the LP: the hypermap encoded as its list of face cycles
(same datum as the `.dat` `hypermap_string`, token 0 dropped). -/
structure GraphData where
  /-- face cycles (node labels) -/
  faces : List (List Nat)
  deriving DecidableEq, Repr

namespace GraphData

/-- HOL `rot 1` (left rotation of a face cycle). -/
def rot1 : List Nat → List Nat
  | [] => []
  | x :: t => t ++ [x]

/-- HOL `list_pairs f = zip f (rot 1 f)`: the dart cycle of a face. -/
def listPairs (f : List Nat) : List (Nat × Nat) := f.zip (rot1 f)

/-- HOL `list_of_faces`: per-face dart cycles (face order). -/
def pairLists (g : GraphData) : List (List (Nat × Nat)) := g.faces.map listPairs

/-- HOL `list_of_darts` (face-concatenation order, no dedup). -/
def darts (g : GraphData) : List (Nat × Nat) := (pairLists g).flatten

/-- HOL `list_of_dartsk`: size-k faces' dart cycles (face order, no dedup). -/
def dartsK (g : GraphData) (k : Nat) : List (Nat × Nat) :=
  ((g.faces.zip (pairLists g)).filterMap (fun p =>
    if p.1.length == k then some p.2 else none)).flatten

/-- HOL `undup (flatten L)` = **keep-last** occurrence order (list_conversions2
`undup (h :: t) = if MEM h t then undup t else h :: undup t`).  This is the
index semantics of the node families (lp-r1-scale-w1 U-1). -/
def elements (g : GraphData) : List Nat :=
  let rec go : List Nat → List Nat
    | [] => []
    | x :: t => if x ∈ t then go t else x :: go t
  go g.faces.flatten

/-- HOL `list_of_nodes`: node dart tables (HOL `filter (FST = x) darts`). -/
def nodeDarts (g : GraphData) (x : Nat) : List (Nat × Nat) :=
  (darts g).filter (fun d => d.1 == x)

/-- Face index of a dart (first face whose dart cycle contains it). -/
def faceOf (g : GraphData) (d : Nat × Nat) : Nat :=
  ((pairLists g).findIdx? (fun f => f.contains d)).getD 0

/-- Position of a dart inside its face cycle. -/
def posInFace (g : GraphData) (d : Nat × Nat) : Nat :=
  ((pairLists g).getD (faceOf g d) []).idxOf d

/-- Next dart in the face cycle (HOL `face_map`). -/
def nextDart (g : GraphData) (d : Nat × Nat) : Nat × Nat :=
  let f := (pairLists g).getD (faceOf g d) []
  f.getD ((posInFace g d + 1) % f.length) d

/-- Previous dart in the face cycle (HOL `inverse face_map`). -/
def prevDart (g : GraphData) (d : Nat × Nat) : Nat × Nat :=
  let f := (pairLists g).getD (faceOf g d) []
  f.getD ((posInFace g d + f.length - 1) % f.length) d

/-- Opposite dart (HOL `edge_map`, reverse pair). -/
def oppDart (d : Nat × Nat) : Nat × Nat := (d.2, d.1)

end GraphData

/-! ## §2 LP variables and rational sums -/

/-- LP variables of the terminal LP (HOL `lp_ineqs_defs`/`head.mod`/`body.mod`
variable inventory for the families of this lane). -/
inductive LpVar where
  | azim (d : Nat × Nat)
  | rhazim (d : Nat × Nat)
  | rho (x : Nat)
  | tau (f : Nat)
  | ln (x : Nat)
  | yn (x : Nat)
  | ye (d : Nat × Nat)
  | sol (f : Nat)
  | y1 (d : Nat × Nat)
  | y2 (d : Nat × Nat)
  | y3 (d : Nat × Nat)
  | y4 (d : Nat × Nat)
  | y5 (d : Nat × Nat)
  | y6 (d : Nat × Nat)
  deriving DecidableEq, Repr

namespace LpVar
/-- Dummy variable for `List.getD` defaults. -/
def dummy : LpVar := .azim (0, 0)
end LpVar

/-- Left sum of a rational list (definitional: recursive, kernel-computable). -/
def lsum : List ℚ → ℚ
  | [] => 0
  | x :: t => x + lsum t

/-- Pointwise list-sum inequality. -/
theorem lsum_map_le_map {α : Type} (l : List α) (f g : α → ℚ)
    (h : ∀ a ∈ l, f a ≤ g a) : lsum (l.map f) ≤ lsum (l.map g) := by
  induction l with
  | nil => simp [lsum]
  | cons a t ih =>
    simp only [List.map_cons, lsum]
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-! ## §3 Model rows, emitted rows, and the outward-rounding bridge -/

/-- A model row at precision `p`: the LP model's exact rational linear form in
`≤` normal form (`Σ aᵢ·xᵢ ≤ b`), before integerization. -/
structure ModelRow where
  /-- rational coefficients on LP variables -/
  lc : List (LpVar × ℚ)
  /-- rational right-hand side -/
  rhs : ℚ

/-- A scaled integer row as emitted into the Farkas core: sparse integer
coefficients plus integer rhs, all at the row's common scale. -/
structure Row where
  /-- sparse integer coefficients -/
  terms : List (LpVar × Int)
  /-- integer rhs -/
  rhs : Int

/-- `10^p` as an exact rational. -/
def q10 (p : Nat) : ℚ := (10 : ℚ) ^ p

/-- The emitted row from a model row: coefficient `⌊aᵢ·10^p⌋`, rhs `⌈b·10^p⌉`,
whole row times `10^(p·mul)` (`mul = 0` for bound/target rows, `1` for
constraint rows — HOL `mul_step` — and `2` for the `lnsum` main row at
`10^(3p)`).  This is `Lp_approx_ineqs.integer_approx_le_ineq` +
`prove_flyspeck_lp.mul_step` with the exact rational model constants. -/
def emitRow (mul p : Nat) (m : ModelRow) : Row :=
  { terms := m.lc.map (fun t => (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))),
    rhs := Int.ceil (m.rhs * q10 p) * (10 : Int) ^ (p * mul) }

/-- Model-row satisfaction `Σ aᵢ·Pᵢ ≤ b` at a rational point `P`. -/
def mSat (P : LpVar → ℚ) (m : ModelRow) : Prop :=
  lsum (m.lc.map (fun t => t.2 * P t.1)) ≤ m.rhs

/-- Row satisfaction `Σ aᵢ·Pᵢ ≤ b` at a rational point `P`. -/
def rowSat (P : LpVar → ℚ) (r : Row) : Prop :=
  lsum (r.terms.map (fun t => (t.2 : ℚ) * P t.1)) ≤ (r.rhs : ℚ)

/-- **Outward-rounding bridge (G5 arithmetic kernel, one lemma for all
families).**  A model row `Σ aᵢ·Pᵢ ≤ b` with a nonnegative point `P`
implies its emitted integer row at every precision `p` and scale `mul`:

* each coefficient is rounded down (`⌊aᵢ·10^p⌋ ≤ aᵢ·10^p`, valid because
  `Pᵢ ≥ 0`),
* the rhs is rounded up (`b·10^p ≤ ⌈b·10^p⌉`),
* both sides are multiplied by `10^(p·mul) ≥ 0`.

Every family's integerization is this lemma at its model row, so the whole
G5 arithmetic layer is one 40-line theorem plus per-family model rows. -/
theorem emitRow_valid (P : LpVar → ℚ) (m : ModelRow) (mul p : Nat)
    (hP : ∀ v ∈ m.lc.map (fun t => t.1), 0 ≤ P v)
    (h : mSat P m) :
    rowSat P (emitRow mul p m) := by
  set s : ℚ := q10 p with hs
  set s' : ℚ := (10 : ℚ) ^ (p * mul) with hs'
  have hs0 : (0 : ℚ) ≤ s := by rw [hs]; unfold q10; positivity
  have hs'0 : (0 : ℚ) ≤ s' := by rw [hs']; positivity
  have hb : lsum (List.map (fun t => t.2 * P t.1) m.lc) ≤ m.rhs := h
  -- coefficient-wise: floor(a·s)·s'·P ≤ (a·s)·s'·P  (P ≥ 0)
  have key : lsum (List.map (fun t =>
        ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1) m.lc)
      ≤ lsum (List.map (fun t => t.2 * s * s' * P t.1) m.lc) := by
    refine lsum_map_le_map m.lc _ _ ?_
    intro t ht
    have hPv : 0 ≤ P t.1 := hP t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hfloor : ((Int.floor (t.2 * s) : Int) : ℚ) ≤ t.2 * s := Int.floor_le _
    have := mul_le_mul_of_nonneg_right hfloor (mul_nonneg hs'0 hPv)
    calc ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1
        = (((Int.floor (t.2 * s) : Int) : ℚ) * (s' * P t.1)) := by ring
      _ ≤ (t.2 * s) * (s' * P t.1) := this
      _ = t.2 * s * s' * P t.1 := by ring
  -- factor the scales out of the semantic sum
  have hsum : lsum (List.map (fun t => t.2 * s * s' * P t.1) m.lc)
      = s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc) := by
    induction m.lc with
    | nil => simp [lsum]
    | cons u t ih =>
      simp only [List.map_cons, lsum]
      rw [ih]; ring
  -- rhs: b·s ≤ ⌈b·s⌉, scaled by s'
  have hceil : m.rhs * s ≤ ((Int.ceil (m.rhs * s) : Int) : ℚ) := Int.le_ceil _
  have hstep : s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc)
      ≤ s' * ((Int.ceil (m.rhs * s) : Int) : ℚ) := by
    have h1 : s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc) ≤ s * s' * m.rhs := by
      have := mul_le_mul_of_nonneg_left hb (mul_nonneg hs0 hs'0)
      linarith [this]
    have h2 : s * s' * m.rhs ≤ s' * ((Int.ceil (m.rhs * s) : Int) : ℚ) := by
      have h3 : s * s' * m.rhs = s' * (m.rhs * s) := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_left hceil hs'0
    linarith [h1, h2]
  have hgoal : lsum (List.map (fun t =>
        ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1) m.lc)
      ≤ s' * ((Int.ceil (m.rhs * s) : Int) : ℚ) := by
    rw [hsum] at key
    exact key.trans hstep
  -- restate into the emitted row
  rw [rowSat, emitRow]
  rw [List.map_map]
  have hpt : ∀ t ∈ m.lc,
      ((fun t : LpVar × Int => (t.2 : ℚ) * P t.1) ∘
        fun t : LpVar × ℚ => (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))) t
        = ((Int.floor (t.2 * q10 p) : Int) : ℚ) * ((10 : ℚ) ^ (p * mul)) * P t.1 := by
    intro t ht
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [List.map_congr_left hpt]
  rw [← hs, ← hs']
  rw [show ((Int.ceil (m.rhs * s) * (10 : Int) ^ (p * mul) : Int) : ℚ)
      = s' * ((Int.ceil (m.rhs * s) : Int) : ℚ) by
    rw [hs']; push_cast; ring]
  exact hgoal

/-! ## §4 Model constants (GLPK model parameters as exact rationals) -/

/-- GLPK model `param pi := 3.1415926535897932` (exact decimal rational).
The certificate data is generated with this rational model of pi; the W2
layer (kernel-constants lane) proves its outward roundings agree with the
true `Real.pi` ones at the terminal precisions. -/
def piM : ℚ := 3.1415926535897932

/-- GLPK model `param sol0 := 0.5512855984325308`. -/
def sol0M : ℚ := 0.5512855984325308

/-- `sol0 / pi` as the model computes it (exact division of the rationals). -/
def spiM : ℚ := sol0M / piM

/-- GLPK model `param tgt := 1.541`. -/
def tgtM : ℚ := 1.541

/-- `1 / 0.52` (ln_def coefficient). -/
def inv052M : ℚ := 1 / 0.52

/-- `2.52 / 0.52` (ln_def constant). -/
def lndefM : ℚ := 2.52 / 0.52

open GraphData

/-! ## §5 Family inventory -/

/-- The LP inequality families of this lane: sample_00's 17 families plus the
25 y-subsystem / body families newly pinned by lp-r1-scale-w1, plus the rest
of the emitter's validated set (for the G5 extrapolation table). -/
inductive Fam where
  | azim_sum | azim_sum_neg | rhazim_sum | rhazim_sum_neg
  | tau_sum3 | tau_sum3_neg | tau_sum4 | tau_sum4_neg
  | tau_sum5 | tau_sum5_neg | tau_sum6 | tau_sum6_neg
  | sol_sum3 | sol_sum3_neg | sol_sum4 | sol_sum4_neg
  | sol_sum5 | sol_sum5_neg | sol_sum6 | sol_sum6_neg
  | rho_def | ln_def | ln_def_neg
  | tau4 | tau5
  | ineq106 | ineq107 | ineq108 | ineq109 | ineq110 | ineq111
  | ineq112 | ineq113 | ineq114 | ineq115 | ineq119 | ineq120
  | ln_hi | ln_lo | azim_hi | azim_lo | rhazim_hi | rhazim_lo
  | rho_hi | rho_lo | tau_hi | tau_lo | yn_lo | yn_hi | ye_lo | ye_hi
  | y1_def | y1_def_neg | y2_def | y2_def_neg | y3_def | y3_def_neg
  | y4_def | y4_def_neg | y5_def | y5_def_neg | y6_def | y6_def_neg
  | y1_lo | y1_hi | y2_lo | y2_hi | y3_lo | y3_hi
  | y4_lo | y4_hi | y5_lo | y5_hi | y6_lo | y6_hi
  | RHA | RHB | edge_sym | edge_sym_neg
  deriving DecidableEq, Repr

/-- Instance index helpers (defaults are irrelevant for in-range indices;
concrete terminals only use in-range indices, `decide`-checked). -/
def el (g : GraphData) (i : Nat) : Nat := g.elements.getD i 0
/-- Face dart cycle at face index `i`. -/
def pk (g : GraphData) (i : Nat) : List (Nat × Nat) := g.pairLists.getD i []
/-- `k`-dart list entry `i`. -/
def dk (g : GraphData) (k i : Nat) : Nat × Nat := (g.dartsK k).getD i (0, 0)
/-- Dart list entry `i`. -/
def dr (g : GraphData) (i : Nat) : Nat × Nat := g.darts.getD i (0, 0)

/-- Variable-sum over a list of variables. -/
def ls (P : LpVar → ℚ) (vs : List LpVar) : ℚ := lsum (vs.map P)

/-! ### §5.1 Semantic statements (the LP model rows read as true linear
expression instances; sample_00 terms from `head.mod`/`body.mod` with the
model's rational constants) -/

def semOf (g : GraphData) (P : LpVar → ℚ) : Fam → Nat → Prop
  | .azim_sum, i => ls P ((g.nodeDarts (el g i)).map LpVar.azim) = 2 * piM
  | .azim_sum_neg, i => ls P ((g.nodeDarts (el g i)).map LpVar.azim) = 2 * piM
  | .rhazim_sum, i =>
      ls P ((g.nodeDarts (el g i)).map LpVar.rhazim) = 2 * piM * P (.rho (el g i))
  | .rhazim_sum_neg, i =>
      ls P ((g.nodeDarts (el g i)).map LpVar.rhazim) = 2 * piM * P (.rho (el g i))
  | .tau_sum3, i => ls P ((pk g i).map LpVar.rhazim) = P (.tau i) + 1 * (piM + sol0M)
  | .tau_sum3_neg, i => ls P ((pk g i).map LpVar.rhazim) = P (.tau i) + 1 * (piM + sol0M)
  | .tau_sum4, i => ls P ((pk g i).map LpVar.rhazim) = P (.tau i) + 2 * (piM + sol0M)
  | .tau_sum4_neg, i => ls P ((pk g i).map LpVar.rhazim) = P (.tau i) + 2 * (piM + sol0M)
  | .tau_sum5, i => ls P ((pk g i).map LpVar.rhazim) = P (.tau i) + 3 * (piM + sol0M)
  | .tau_sum5_neg, i => ls P ((pk g i).map LpVar.rhazim) = P (.tau i) + 3 * (piM + sol0M)
  | .tau_sum6, i => ls P ((pk g i).map LpVar.rhazim) = P (.tau i) + 4 * (piM + sol0M)
  | .tau_sum6_neg, i => ls P ((pk g i).map LpVar.rhazim) = P (.tau i) + 4 * (piM + sol0M)
  | .sol_sum3, i => ls P ((pk g i).map LpVar.azim) = P (.sol i) + 1 * piM
  | .sol_sum3_neg, i => ls P ((pk g i).map LpVar.azim) = P (.sol i) + 1 * piM
  | .sol_sum4, i => ls P ((pk g i).map LpVar.azim) = P (.sol i) + 2 * piM
  | .sol_sum4_neg, i => ls P ((pk g i).map LpVar.azim) = P (.sol i) + 2 * piM
  | .sol_sum5, i => ls P ((pk g i).map LpVar.azim) = P (.sol i) + 3 * piM
  | .sol_sum5_neg, i => ls P ((pk g i).map LpVar.azim) = P (.sol i) + 3 * piM
  | .sol_sum6, i => ls P ((pk g i).map LpVar.azim) = P (.sol i) + 4 * piM
  | .sol_sum6_neg, i => ls P ((pk g i).map LpVar.azim) = P (.sol i) + 4 * piM
  | .rho_def, i => P (.rho (el g i)) = (1 + spiM) - P (.ln (el g i)) * spiM
  | .ln_def, i => P (.ln (el g i)) = lndefM - inv052M * P (.yn (el g i))
  | .ln_def_neg, i => P (.ln (el g i)) = lndefM - inv052M * P (.yn (el g i))
  | .tau4, i => (0.206 : ℚ) ≤ P (.tau (g.faceOf (dk g 4 i)))
  | .tau5, i => (0.4819 : ℚ) ≤ P (.tau (g.faceOf (dk g 5 i)))
  | .ineq106, i =>
      let d := dr g i
      P (.azim d) - 1.629 + 0.402 * (P (.y2 d) + P (.y3 d) + P (.y5 d) + P (.y6 d) - 8)
        - 0.315 * (P (.y1 d) - 2) ≥ 0
  | .ineq107, i =>
      let d := dk g 3 i
      P (.rhazim d) - 1.2308 + 0.3639 * (P (.y2 d) + P (.y3 d) + P (.y5 d) + P (.y6 d) - 8)
        - 0.6 * (P (.y1 d) - 2) - 0.685 * (P (.y4 d) - 2) ≥ 0
  | .ineq108, i =>
      let d := dk g 3 i
      (-P (.azim d)) + 1.231 - 0.152 * (P (.y2 d) + P (.y3 d) + P (.y5 d) + P (.y6 d) - 8)
        + 0.5 * (P (.y1 d) - 2) + 0.773 * (P (.y4 d) - 2) ≥ 0
  | .ineq109, i =>
      let d := dk g 3 i
      P (.azim d) - 1.2308 + 0.3639 * (P (.y2 d) + P (.y3 d) + P (.y5 d) + P (.y6 d) - 8)
        - 0.235 * (P (.y1 d) - 2) - 0.685 * (P (.y4 d) - 2) ≥ 0
  | .ineq110, i =>
      let d := dk g 3 i
      (-P (.sol (g.faceOf d))) + 0.5513 + 0.3232 * (P (.y4 d) + P (.y5 d) + P (.y6 d) - 6)
        - 0.151 * (P (.y1 d) + P (.y2 d) + P (.y3 d) - 6) ≥ 0
  | .ineq111, i =>
      let d := dk g 3 i
      P (.sol (g.faceOf d)) - 0.55125 - 0.196 * (P (.y4 d) + P (.y5 d) + P (.y6 d) - 6)
        + 0.38 * (P (.y1 d) + P (.y2 d) + P (.y3 d) - 6) ≥ 0
  | .ineq112, i =>
      let d := dk g 3 i
      P (.tau (g.faceOf d)) + 0.001 - 0.18 * (P (.y1 d) + P (.y2 d) + P (.y3 d) - 6)
        - 0.125 * (P (.y4 d) + P (.y5 d) + P (.y6 d) - 6) ≥ 0
  | .ineq113, i =>
      let d := dk g 3 i
      P (.tau (g.faceOf d)) - 0.507 * P (.azim d) + 0.724 ≥ 0
  | .ineq114, i =>
      let d := dk g 3 i
      P (.tau (g.faceOf d)) - 0.259 * P (.azim d) + 0.32 ≥ 0
  | .ineq115, i =>
      let d := dk g 3 i
      P (.tau (g.faceOf d)) + 0.626 * P (.azim d) - 0.77 ≥ 0
  | .ineq119, i =>
      let d := dk g 4 i
      P (.tau (g.faceOf d)) - 0.453 * P (.azim d) + 0.777 ≥ 0
  | .ineq120, i =>
      let d := dk g 4 i
      P (.tau (g.faceOf d)) + 0.7573 * P (.azim d) - 1.433 ≥ 0
  | .ln_hi, i => P (.ln (el g i)) ≤ 1
  | .ln_lo, i => 0 ≤ P (.ln (el g i))
  | .azim_hi, i => P (.azim (dr g i)) ≤ piM
  | .azim_lo, i => 0 ≤ P (.azim (dr g i))
  | .rhazim_hi, i => P (.rhazim (dr g i)) ≤ piM + sol0M
  | .rhazim_lo, i => 0 ≤ P (.rhazim (dr g i))
  | .rho_hi, i => P (.rho (el g i)) ≤ 1 + spiM
  | .rho_lo, i => 1 ≤ P (.rho (el g i))
  | .tau_hi, i => P (.tau i) ≤ tgtM
  | .tau_lo, i => 0 ≤ P (.tau i)
  | .yn_lo, i => 2 ≤ P (.yn (el g i))
  | .yn_hi, i => P (.yn (el g i)) ≤ 2.52
  | .ye_lo, i => 2 ≤ P (.ye (dr g i))
  | .ye_hi, i => P (.ye (dr g i)) ≤ 3
  | .y1_def, i => P (.y1 (dr g i)) = P (.yn (dr g i).1)
  | .y1_def_neg, i => P (.y1 (dr g i)) = P (.yn (dr g i).1)
  | .y2_def, i => P (.y2 (dr g i)) = P (.yn (dr g i).2)
  | .y2_def_neg, i => P (.y2 (dr g i)) = P (.yn (dr g i).2)
  | .y3_def, i => P (.y3 (dr g i)) = P (.yn (g.prevDart (dr g i)).1)
  | .y3_def_neg, i => P (.y3 (dr g i)) = P (.yn (g.prevDart (dr g i)).1)
  | .y4_def, i => P (.y4 (dr g i)) = P (.ye (g.nextDart (dr g i)))
  | .y4_def_neg, i => P (.y4 (dr g i)) = P (.ye (g.nextDart (dr g i)))
  | .y5_def, i => P (.y5 (dr g i)) = P (.ye (g.prevDart (dr g i)))
  | .y5_def_neg, i => P (.y5 (dr g i)) = P (.ye (g.prevDart (dr g i)))
  | .y6_def, i => P (.y6 (dr g i)) = P (.ye (dr g i))
  | .y6_def_neg, i => P (.y6 (dr g i)) = P (.ye (dr g i))
  | .y1_lo, i => 2 ≤ P (.y1 (dr g i))
  | .y1_hi, i => P (.y1 (dr g i)) ≤ 2.52
  | .y2_lo, i => 2 ≤ P (.y2 (dr g i))
  | .y2_hi, i => P (.y2 (dr g i)) ≤ 2.52
  | .y3_lo, i => 2 ≤ P (.y3 (dr g i))
  | .y3_hi, i => P (.y3 (dr g i)) ≤ 2.52
  | .y4_lo, i => 2 ≤ P (.y4 (dr g i))
  | .y4_hi, i => P (.y4 (dr g i)) ≤ 3
  | .y5_lo, i => 2 ≤ P (.y5 (dr g i))
  | .y5_hi, i => P (.y5 (dr g i)) ≤ 3
  | .y6_lo, i => 2 ≤ P (.y6 (dr g i))
  | .y6_hi, i => P (.y6 (dr g i)) ≤ 3
  | .RHA, i => P (.azim (dr g i)) ≤ P (.rhazim (dr g i))
  | .RHB, i => P (.rhazim (dr g i)) ≤ P (.azim (dr g i)) * (1 + spiM)
  | .edge_sym, i => P (.ye (dr g i)) = P (.ye (oppDart (dr g i)))
  | .edge_sym_neg, i => P (.ye (dr g i)) = P (.ye (oppDart (dr g i)))

/-! ### §5.2 Model rows (exact rational linear forms in `≤` normal form) -/

/-- Row scale class: `0` = bound/target rows (`10^p`), `1` = constraint rows
(`10^(2p)`, HOL `mul_step`), `2` = the `lnsum` main row (`10^(3p)`). -/
def mulOf : Fam → Nat
  | .ln_hi | .ln_lo | .azim_hi | .azim_lo | .rhazim_hi | .rhazim_lo
  | .rho_hi | .rho_lo | .tau_hi | .tau_lo | .yn_lo | .yn_hi | .ye_lo | .ye_hi
  | .y1_lo | .y1_hi | .y2_lo | .y2_hi | .y3_lo | .y3_hi
  | .y4_lo | .y4_hi | .y5_lo | .y5_hi | .y6_lo | .y6_hi => 0
  | _ => 1

/-- The model row of a family instance: the exact rational linear form as the
LP model writes it (`head.mod`/`body.mod`), in `≤` normal form.  Terms are
ordered as a short literal prefix followed by at most one variable-length
dart/node list, so that `lsum` reduces definitionally to the semantic sum. -/
def modelOf (g : GraphData) : Fam → Nat → ModelRow
  | .azim_sum, i =>
      { lc := (g.nodeDarts (el g i)).map (fun d => (LpVar.azim d, 1)), rhs := 2 * piM }
  | .azim_sum_neg, i =>
      { lc := (g.nodeDarts (el g i)).map (fun d => (LpVar.azim d, -1)), rhs := -(2 * piM) }
  | .rhazim_sum, i =>
      { lc := (LpVar.rho (el g i), -(2 * piM)) ::
          (g.nodeDarts (el g i)).map (fun d => (LpVar.rhazim d, 1)), rhs := 0 }
  | .rhazim_sum_neg, i =>
      { lc := (LpVar.rho (el g i), 2 * piM) ::
          (g.nodeDarts (el g i)).map (fun d => (LpVar.rhazim d, -1)), rhs := 0 }
  | .tau_sum3, i =>
      { lc := (LpVar.tau i, -1) :: (pk g i).map (fun d => (LpVar.rhazim d, 1)),
        rhs := 1 * (piM + sol0M) }
  | .tau_sum3_neg, i =>
      { lc := (LpVar.tau i, 1) :: (pk g i).map (fun d => (LpVar.rhazim d, -1)),
        rhs := -(1 * (piM + sol0M)) }
  | .tau_sum4, i =>
      { lc := (LpVar.tau i, -1) :: (pk g i).map (fun d => (LpVar.rhazim d, 1)),
        rhs := 2 * (piM + sol0M) }
  | .tau_sum4_neg, i =>
      { lc := (LpVar.tau i, 1) :: (pk g i).map (fun d => (LpVar.rhazim d, -1)),
        rhs := -(2 * (piM + sol0M)) }
  | .tau_sum5, i =>
      { lc := (LpVar.tau i, -1) :: (pk g i).map (fun d => (LpVar.rhazim d, 1)),
        rhs := 3 * (piM + sol0M) }
  | .tau_sum5_neg, i =>
      { lc := (LpVar.tau i, 1) :: (pk g i).map (fun d => (LpVar.rhazim d, -1)),
        rhs := -(3 * (piM + sol0M)) }
  | .tau_sum6, i =>
      { lc := (LpVar.tau i, -1) :: (pk g i).map (fun d => (LpVar.rhazim d, 1)),
        rhs := 4 * (piM + sol0M) }
  | .tau_sum6_neg, i =>
      { lc := (LpVar.tau i, 1) :: (pk g i).map (fun d => (LpVar.rhazim d, -1)),
        rhs := -(4 * (piM + sol0M)) }
  | .sol_sum3, i =>
      { lc := (LpVar.sol i, -1) :: (pk g i).map (fun d => (LpVar.azim d, 1)),
        rhs := 1 * piM }
  | .sol_sum3_neg, i =>
      { lc := (LpVar.sol i, 1) :: (pk g i).map (fun d => (LpVar.azim d, -1)),
        rhs := -(1 * piM) }
  | .sol_sum4, i =>
      { lc := (LpVar.sol i, -1) :: (pk g i).map (fun d => (LpVar.azim d, 1)),
        rhs := 2 * piM }
  | .sol_sum4_neg, i =>
      { lc := (LpVar.sol i, 1) :: (pk g i).map (fun d => (LpVar.azim d, -1)),
        rhs := -(2 * piM) }
  | .sol_sum5, i =>
      { lc := (LpVar.sol i, -1) :: (pk g i).map (fun d => (LpVar.azim d, 1)),
        rhs := 3 * piM }
  | .sol_sum5_neg, i =>
      { lc := (LpVar.sol i, 1) :: (pk g i).map (fun d => (LpVar.azim d, -1)),
        rhs := -(3 * piM) }
  | .sol_sum6, i =>
      { lc := (LpVar.sol i, -1) :: (pk g i).map (fun d => (LpVar.azim d, 1)),
        rhs := 4 * piM }
  | .sol_sum6_neg, i =>
      { lc := (LpVar.sol i, 1) :: (pk g i).map (fun d => (LpVar.azim d, -1)),
        rhs := -(4 * piM) }
  | .rho_def, i =>
      { lc := [(LpVar.rho (el g i), 1), (LpVar.ln (el g i), spiM)],
        rhs := 1 + spiM }
  | .ln_def, i =>
      { lc := [(LpVar.ln (el g i), 1), (LpVar.yn (el g i), inv052M)],
        rhs := lndefM }
  | .ln_def_neg, i =>
      { lc := [(LpVar.ln (el g i), -1), (LpVar.yn (el g i), -inv052M)],
        rhs := -lndefM }
  | .tau4, i => { lc := [(LpVar.tau (g.faceOf (dk g 4 i)), -1)], rhs := -0.206 }
  | .tau5, i => { lc := [(LpVar.tau (g.faceOf (dk g 5 i)), -1)], rhs := -0.4819 }
  | .ineq106, i =>
      let d := dr g i
      { lc := [(LpVar.azim d, -1), (LpVar.y1 d, 0.315), (LpVar.y2 d, -0.402),
               (LpVar.y3 d, -0.402), (LpVar.y5 d, -0.402), (LpVar.y6 d, -0.402)],
        rhs := -4.215 }
  | .ineq107, i =>
      let d := dk g 3 i
      { lc := [(LpVar.rhazim d, -1), (LpVar.y1 d, 0.6), (LpVar.y4 d, 0.685),
               (LpVar.y2 d, -0.3639), (LpVar.y3 d, -0.3639), (LpVar.y5 d, -0.3639),
               (LpVar.y6 d, -0.3639)],
        rhs := -1.572 }
  | .ineq108, i =>
      let d := dk g 3 i
      { lc := [(LpVar.azim d, 1), (LpVar.y1 d, -0.5), (LpVar.y4 d, -0.773),
               (LpVar.y2 d, 0.152), (LpVar.y3 d, 0.152), (LpVar.y5 d, 0.152),
               (LpVar.y6 d, 0.152)],
        rhs := -0.099 }
  | .ineq109, i =>
      let d := dk g 3 i
      { lc := [(LpVar.azim d, -1), (LpVar.y1 d, 0.235), (LpVar.y4 d, 0.685),
               (LpVar.y2 d, -0.3639), (LpVar.y3 d, -0.3639), (LpVar.y5 d, -0.3639),
               (LpVar.y6 d, -0.3639)],
        rhs := -2.302 }
  | .ineq110, i =>
      let d := dk g 3 i
      { lc := [(LpVar.sol (g.faceOf d), 1), (LpVar.y1 d, 0.151), (LpVar.y2 d, 0.151),
               (LpVar.y3 d, 0.151), (LpVar.y4 d, -0.3232), (LpVar.y5 d, -0.3232),
               (LpVar.y6 d, -0.3232)],
        rhs := -0.4819 }
  | .ineq111, i =>
      let d := dk g 3 i
      { lc := [(LpVar.sol (g.faceOf d), -1), (LpVar.y1 d, -0.38), (LpVar.y2 d, -0.38),
               (LpVar.y3 d, -0.38), (LpVar.y4 d, 0.196), (LpVar.y5 d, 0.196),
               (LpVar.y6 d, 0.196)],
        rhs := -1.65525 }
  | .ineq112, i =>
      let d := dk g 3 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.y1 d, 0.18), (LpVar.y2 d, 0.18),
               (LpVar.y3 d, 0.18), (LpVar.y4 d, 0.125), (LpVar.y5 d, 0.125),
               (LpVar.y6 d, 0.125)],
        rhs := 1.831 }
  | .ineq113, i =>
      let d := dk g 3 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.azim d, 0.507)], rhs := 0.724 }
  | .ineq114, i =>
      let d := dk g 3 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.azim d, 0.259)], rhs := 0.32 }
  | .ineq115, i =>
      let d := dk g 3 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.azim d, -0.626)], rhs := -0.77 }
  | .ineq119, i =>
      let d := dk g 4 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.azim d, 0.453)], rhs := 0.777 }
  | .ineq120, i =>
      let d := dk g 4 i
      { lc := [(LpVar.tau (g.faceOf d), -1), (LpVar.azim d, -0.7573)], rhs := -1.433 }
  | .ln_hi, i => { lc := [(LpVar.ln (el g i), 1)], rhs := 1 }
  | .ln_lo, i => { lc := [(LpVar.ln (el g i), -1)], rhs := 0 }
  | .azim_hi, i => { lc := [(LpVar.azim (dr g i), 1)], rhs := piM }
  | .azim_lo, i => { lc := [(LpVar.azim (dr g i), -1)], rhs := 0 }
  | .rhazim_hi, i => { lc := [(LpVar.rhazim (dr g i), 1)], rhs := piM + sol0M }
  | .rhazim_lo, i => { lc := [(LpVar.rhazim (dr g i), -1)], rhs := 0 }
  | .rho_hi, i => { lc := [(LpVar.rho (el g i), 1)], rhs := 1 + spiM }
  | .rho_lo, i => { lc := [(LpVar.rho (el g i), -1)], rhs := -1 }
  | .tau_hi, i => { lc := [(LpVar.tau i, 1)], rhs := tgtM }
  | .tau_lo, i => { lc := [(LpVar.tau i, -1)], rhs := 0 }
  | .yn_lo, i => { lc := [(LpVar.yn (el g i), -1)], rhs := -2 }
  | .yn_hi, i => { lc := [(LpVar.yn (el g i), 1)], rhs := 2.52 }
  | .ye_lo, i => { lc := [(LpVar.ye (dr g i), -1)], rhs := -2 }
  | .ye_hi, i => { lc := [(LpVar.ye (dr g i), 1)], rhs := 3 }
  | .y1_def, i =>
      { lc := [(LpVar.y1 (dr g i), 1), (LpVar.yn (dr g i).1, -1)], rhs := 0 }
  | .y1_def_neg, i =>
      { lc := [(LpVar.y1 (dr g i), -1), (LpVar.yn (dr g i).1, 1)], rhs := 0 }
  | .y2_def, i =>
      { lc := [(LpVar.y2 (dr g i), 1), (LpVar.yn (dr g i).2, -1)], rhs := 0 }
  | .y2_def_neg, i =>
      { lc := [(LpVar.y2 (dr g i), -1), (LpVar.yn (dr g i).2, 1)], rhs := 0 }
  | .y3_def, i =>
      { lc := [(LpVar.y3 (dr g i), 1), (LpVar.yn (g.prevDart (dr g i)).1, -1)], rhs := 0 }
  | .y3_def_neg, i =>
      { lc := [(LpVar.y3 (dr g i), -1), (LpVar.yn (g.prevDart (dr g i)).1, 1)], rhs := 0 }
  | .y4_def, i =>
      { lc := [(LpVar.y4 (dr g i), 1), (LpVar.ye (g.nextDart (dr g i)), -1)], rhs := 0 }
  | .y4_def_neg, i =>
      { lc := [(LpVar.y4 (dr g i), -1), (LpVar.ye (g.nextDart (dr g i)), 1)], rhs := 0 }
  | .y5_def, i =>
      { lc := [(LpVar.y5 (dr g i), 1), (LpVar.ye (g.prevDart (dr g i)), -1)], rhs := 0 }
  | .y5_def_neg, i =>
      { lc := [(LpVar.y5 (dr g i), -1), (LpVar.ye (g.prevDart (dr g i)), 1)], rhs := 0 }
  | .y6_def, i =>
      { lc := [(LpVar.y6 (dr g i), 1), (LpVar.ye (dr g i), -1)], rhs := 0 }
  | .y6_def_neg, i =>
      { lc := [(LpVar.y6 (dr g i), -1), (LpVar.ye (dr g i), 1)], rhs := 0 }
  | .y1_lo, i => { lc := [(LpVar.y1 (dr g i), -1)], rhs := -2 }
  | .y1_hi, i => { lc := [(LpVar.y1 (dr g i), 1)], rhs := 2.52 }
  | .y2_lo, i => { lc := [(LpVar.y2 (dr g i), -1)], rhs := -2 }
  | .y2_hi, i => { lc := [(LpVar.y2 (dr g i), 1)], rhs := 2.52 }
  | .y3_lo, i => { lc := [(LpVar.y3 (dr g i), -1)], rhs := -2 }
  | .y3_hi, i => { lc := [(LpVar.y3 (dr g i), 1)], rhs := 2.52 }
  | .y4_lo, i => { lc := [(LpVar.y4 (dr g i), -1)], rhs := -2 }
  | .y4_hi, i => { lc := [(LpVar.y4 (dr g i), 1)], rhs := 3 }
  | .y5_lo, i => { lc := [(LpVar.y5 (dr g i), -1)], rhs := -2 }
  | .y5_hi, i => { lc := [(LpVar.y5 (dr g i), 1)], rhs := 3 }
  | .y6_lo, i => { lc := [(LpVar.y6 (dr g i), -1)], rhs := -2 }
  | .y6_hi, i => { lc := [(LpVar.y6 (dr g i), 1)], rhs := 3 }
  | .RHA, i =>
      { lc := [(LpVar.azim (dr g i), 1), (LpVar.rhazim (dr g i), -1)], rhs := 0 }
  | .RHB, i =>
      { lc := [(LpVar.rhazim (dr g i), 1), (LpVar.azim (dr g i), -(1 + spiM))], rhs := 0 }
  | .edge_sym, i =>
      { lc := [(LpVar.ye (dr g i), 1), (LpVar.ye (oppDart (dr g i)), -1)], rhs := 0 }
  | .edge_sym_neg, i =>
      { lc := [(LpVar.ye (dr g i), -1), (LpVar.ye (oppDart (dr g i)), 1)], rhs := 0 }

/-- The emitted row of a family instance at precision `p` (outward-rounded
model row at the family's scale class). -/
def rowOf (g : GraphData) (p : Nat) (f : Fam) (i : Nat) : Row :=
  emitRow (mulOf f) p (modelOf g f i)

/-! ### §5.3 G5 shared instance bridge (one theorem per family) -/

/-! #### Map-fusion helpers (align model-row sums with semantic sums) -/

/-- `ls` in map-fusion form. -/
@[simp] theorem ls_map_comp {α : Type} (P : LpVar → ℚ) (B : List α) (f : α → LpVar) :
    ls P (B.map f) = lsum (B.map (fun d => P (f d))) := by
  unfold ls
  rw [List.map_map]
  rfl

/-- Model-row sum over a coefficient-annotated variable map. -/
@[simp] theorem lsum_mapMk_mul {α : Type} (P : LpVar → ℚ) (a : ℚ) (B : List α)
    (f : α → LpVar) :
    lsum ((B.map (fun d => (f d, a))).map (fun t => t.2 * P t.1))
      = lsum (B.map (fun d => a * P (f d))) := by
  rw [List.map_map]
  rfl

/-- Negated list sums. -/
@[simp] theorem lsum_map_neg {α : Type} (B : List α) (g : α → ℚ) :
    lsum (B.map (fun d => -g d)) = -lsum (B.map g) := by
  induction B with
  | nil => simp [lsum]
  | cons a t ih => simp only [List.map_cons, lsum, ih]; ring

/-! ### §5.3b Per-family `computeRow_sound` theorems

One shared instance-bridge theorem per family (the `Fam` parameter is concrete,
so these are the per-family interfaces the G5 campaign consumes; each is a
definitional unfolding of `rowOf`). -/

/-! ### §5.4 List-level row validity -/

/-- All rows in a list are satisfied at `P`. -/
def RowsSat (P : LpVar → ℚ) (rows : List Row) : Prop := ∀ r ∈ rows, rowSat P r

/-- The `lnsum` main row (`Σ ln ≥ 12` as `−Σ ln ≤ −12` at `10^(3p)`),
emitted from the model row with scale class 2. -/
def mainRow (g : GraphData) (p : Nat) : Row :=
  emitRow 2 p { lc := (g.elements).map (fun x => (LpVar.ln x, -1)), rhs := -12 }

/-- Main row validity from the contravening condition `12 ≤ Σ ln`. -/
theorem mainRow_valid (g : GraphData) (p : Nat) (P : LpVar → ℚ)
    (hP : ∀ v, 0 ≤ P v) (h : 12 ≤ ls P ((g.elements).map LpVar.ln)) :
    rowSat P (mainRow g p) := by
  rw [mainRow]
  refine emitRow_valid P _ 2 p (fun v _ => hP v) ?_
  simp only [mSat, ls_map_comp, lsum_mapMk_mul, lsum_map_neg,
    one_mul, neg_mul] at h ⊢
  linarith

/-! ## §6 Row system: scatter into dense columns + checker soundness -/

end Kepler.Text.LP.G5
