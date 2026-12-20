-- Consolidated from: LPCoverBridge, FamIndex, TreeCoverBridge
module

public import Kepler.Graphs.GoodList.GoodListDefs
public import Kepler.LP.Farkas.TermBound
public import Kepler.LP.LPRecipeG5Bridge
public import Kepler.LP.LPSchema
public import Kepler.Text.Capstone
public import Kepler.Text.Local.Scs.MainEstimate

@[expose] public section

/-! ### Section: `LPCoverBridge` -/
section
namespace Kepler.Text.LP.Cover

open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

/-! ## §1 Real Semantic Layer -/

/-- 实数列表左结合和（与 G5 `lsum` 同构，ℝ 版）。 -/
def lsumR : List ℝ → ℝ
  | [] => 0
  | x :: t => x + lsumR t

/-! ## §2 Model Instance Set and Full Model Satisfaction -/

/-- 节点族实例集（`list_of_elements` 序；HOL `list_of_elements` 的
keep-last 语义已在 G5 W1 层钉死）。 -/
def nodeIdx (g : GraphData) : List Nat := List.range g.elements.length

/-- 面族实例集。 -/
def faceIdx (g : GraphData) : List Nat := List.range g.faces.length

/-- k 边面族实例集（tau_sumk/sol_sumk 只挂在 k 边面上）。 -/
def faceKIdx (g : GraphData) (k : Nat) : List Nat :=
  (List.range g.faces.length).filter (fun i => (g.faces.getD i []).length == k)

/-- dart 族实例集。 -/
def dartIdx (g : GraphData) : List Nat := List.range g.darts.length

/-- k 边面 dart 族实例集（ineq107–115 挂 3-dart，ineq119/120/tau4 挂
4-dart，tau5 挂 5-dart）。 -/
def dartKIdx (g : GraphData) (k : Nat) : List Nat := List.range (g.dartsK k).length

/-! ## §3 Terminal Tree Walk -/

/-! ## §4 Per-Graph Certificate Semantics and Root-Form Assembly -/

/-! ## §5 Toy Demo (Two-Level Tree Verifying `TreeOK`/`treeWalk`, Not a Real Graph) -/

section Demo

end Demo

/-! ## §6 Frozen Statement Bridge -/

end Kepler.Text.LP.Cover
end

/-! ### Section: `FamIndex` -/
section
namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 The X point type and instance index sets -/

/-- The real point of the X bridge (all 20 quantities; WO-3 consumes it). -/
abbrev LpPointX := LpVarX → ℝ

/-- Nonnegativity on the X point (mirror of `LPCoverBridge.Nonneg`). -/
def NonnegX (P : LpPointX) : Prop := ∀ v, 0 ≤ P v

/-- Node family instance set (`nodeIdx`, mirror of
`LPCoverBridge.lean:94`; HOL `list_of_elements` keep-last order). -/
def nodeIdx (g : GraphData) : List Nat := List.range g.elements.length

/-- Face family instance set (mirror of `LPCoverBridge.lean:97`). -/
def faceIdx (g : GraphData) : List Nat := List.range g.faces.length

/-- `k`-edge face family instance set (mirror of `LPCoverBridge.lean:100`;
`tau_sumk`/`sol_sumk` only on `k`-edge faces). -/
def faceKIdx (g : GraphData) (k : Nat) : List Nat :=
  (List.range g.faces.length).filter (fun i => (g.faces.getD i []).length == k)

/-- Dart family instance set (mirror of `LPCoverBridge.lean:104`). -/
def dartIdx (g : GraphData) : List Nat := List.range g.darts.length

/-- `k`-dart face family instance set (mirror of `LPCoverBridge.lean:108`). -/
def dartKIdx (g : GraphData) (k : Nat) : List Nat := List.range (g.dartsK k).length

/-! ## §2 The landed 79-family rule, transcribed explicitly -/

/-- The instance universe of the landed 79 `Fam` families: the exact rule of
`Kepler.Text.LP.Cover.famIndices` (`Kepler/Text/LP/LPCoverBridge.lean:112-125`),
transcribed with all 79 names listed (no catch-all, so any inventory drift is
a compile error rather than a silent empty set). -/
def famIdxInl (g : GraphData) : Fam → List Nat
  | .azim_sum | .azim_sum_neg | .rhazim_sum | .rhazim_sum_neg
  | .rho_def | .ln_def | .ln_def_neg | .ln_hi | .ln_lo
  | .rho_hi | .rho_lo | .yn_lo | .yn_hi => nodeIdx g
  | .tau_sum3 | .tau_sum3_neg | .sol_sum3 | .sol_sum3_neg => faceKIdx g 3
  | .tau_sum4 | .tau_sum4_neg | .sol_sum4 | .sol_sum4_neg => faceKIdx g 4
  | .tau_sum5 | .tau_sum5_neg | .sol_sum5 | .sol_sum5_neg => faceKIdx g 5
  | .tau_sum6 | .tau_sum6_neg | .sol_sum6 | .sol_sum6_neg => faceKIdx g 6
  | .tau_hi | .tau_lo => faceIdx g
  | .tau4 | .ineq119 | .ineq120 => dartKIdx g 4
  | .tau5 => dartKIdx g 5
  | .ineq107 | .ineq108 | .ineq109 | .ineq110 | .ineq111 | .ineq112
  | .ineq113 | .ineq114 | .ineq115 => dartKIdx g 3
  | .ineq106 | .azim_hi | .azim_lo | .rhazim_hi | .rhazim_lo
  | .ye_lo | .ye_hi
  | .y1_def | .y1_def_neg | .y2_def | .y2_def_neg | .y3_def | .y3_def_neg
  | .y4_def | .y4_def_neg | .y5_def | .y5_def_neg | .y6_def | .y6_def_neg
  | .y1_lo | .y1_hi | .y2_lo | .y2_hi | .y3_lo | .y3_hi
  | .y4_lo | .y4_hi | .y5_lo | .y5_hi | .y6_lo | .y6_hi
  | .RHA | .RHB | .edge_sym | .edge_sym_neg => dartIdx g

/-! ## §3 The full `FamX` instance universe -/

/-- **The instance universe of every `FamX` family** (148 constructor
classes; 226 expanded values).  Rules are the `semOfX` index use points
(`LpSemFamX.lean:214-362`), with the `inl` arm deferred to the landed
79-family rule.  `main` has the empty universe (the `lnsum` row is the root
path condition `MainSatX`, not a model row). -/
def famIndicesX (g : GraphData) : FamX → List Nat
  | .inl f => famIdxInl g f
  | .main => []
  -- nodeIdx (6)
  | .rho_def_neg => nodeIdx g
  -- faceIdx (2)
  | .sol_hi | .sol_lo => faceIdx g
  -- dartIdx (20)
  | .RHBHI | .RHBLO
  | .y8_hi | .y9_hi | .yy10
  | .ineq105 => dartIdx g
  -- dartKIdx 4 (6)
  | .perimZ | .tauB4h | .ineq73 | .ineq74 | .ineq104 | .ineq118 => dartKIdx g 4
  -- dartKIdx 5 (1)
  | .tau5h => dartKIdx g 5
  -- dartKIdx 6 (1)
  | .tau6 => dartKIdx g 6
  -- dartKIdx 3 (110)
  | .crossdiag
  | .yy1 | .yy2
  | .ineq0 | .ineq1 | .ineq3 | .ineq6
  | .ineq8 | .ineq10 | .ineq11 | .ineq13
  | .ineq15 | .ineq16 | .ineq17 | .ineq18 | .ineq21
  | .ineq22 | .ineq23 | .ineq25 | .ineq27
  | .ineq31 | .ineq32 | .ineq33 | .ineq35
  | .ineq38 | .ineq40 | .ineq42
  | .ineq43 | .ineq45 | .ineq47 | .ineq48 | .ineq49
  | .ineq50 | .ineq53 | .ineq54 | .ineq55
  | .ineq57 | .ineq61 | .ineq63
  | .ineq68 | .ineq69
  | .ineq75 | .ineq76 | .ineq79 | .ineq80 | .ineq81
  | .ineq82 | .ineq85 | .ineq86
  | .ineq95 | .ineq96 | .ineq98 | .ineq99 | .ineq100 | .ineq101
  | .ineq102 | .ineq103
  | .ineq117 => dartKIdx g 3

/-- The `inl` arm is the landed 79-family rule. -/
theorem famIndicesX_inl (g : GraphData) (f : Fam) :
    famIndicesX g (.inl f) = famIdxInl g f := rfl

/-! ## §4 The global model predicate and its terminal bridge -/

/-- Sum of `ln` over the elements (mirror of `LPCoverBridge.LnSum`). -/
noncomputable def LnSumX (g : GraphData) (P : LpPointX) : ℝ :=
  lsumR (g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))

/-- The `lnsum` main row at a real point (mirror of `LPCoverBridge.MainSat`;
the tree root path condition, not a model row). -/
def MainSatX (g : GraphData) (P : LpPointX) : Prop := 12 ≤ LnSumX g P

/-- **Global model satisfaction over the X family space**: every family
instance in its legal universe satisfies its model row.  The `main` arm is
vacuous (`famIndicesX g .main = []`), so this is exactly the 225 non-`main`
expanded families — the 79 landed `Fam` values (deferred to the landed rule)
plus all 146 `.dat`-only families. -/
def ModelSatX (g : GraphData) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f, semOfXR g P f i

/-- **The global-to-terminal bridge**: an archived instance whose index lies
in the family's `famIndicesX` universe satisfies its semantic statement
(`semOfXR`, the `hpre` assumption shape of `TermB.sound`,
`LpTermBBound.lean:427`).  `_he` keeps the `hpre` membership shape. -/
theorem ModelSatX.toSem {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    {insts : List (FamX × Nat)} {e : FamX × Nat} (_he : e ∈ insts)
    (hi : e.2 ∈ famIndicesX g e.1) : semOfXR g P e.1 e.2 :=
  h e.1 e.2 hi

/-- **`hpre` production**: if every archived instance's index is in the
family's legal universe, the global model supplies the whole terminal-level
`hpre`. -/
theorem ModelSatX.hpre {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    (insts : List (FamX × Nat))
    (hi : ∀ e ∈ insts, e.2 ∈ famIndicesX g e.1) :
    ∀ e ∈ insts, semOfXR g P e.1 e.2 :=
  fun e he => h.toSem he (hi e he)

/-! ## §5 The 79-family projection (WO-3 interface) -/

/-- Real satisfaction of a landed (rational) `ModelRow` at a real point on
the landed 14 quantities.  This is definitionally the landed
`LPCoverBridge.mSatR` (same body, same `lsumR` recursion), so WO-3 can use
it as the `ModelSat` row without importing `LPCoverBridge` here. -/
def mSatRXModel (P : LpVar → ℝ) (m : ModelRow) : Prop :=
  lsumR (m.lc.map (fun t => ((t.2 : ℚ) : ℝ) * P t.1)) ≤ ((m.rhs : ℚ) : ℝ)

/-- Real satisfaction of the lifted model row is the projected real
satisfaction of the landed row (cast bridge for `ModelSatX.inl`). -/
theorem mSatRX_castModelXR_liftModel (P : LpPointX) (m : ModelRow) :
    mSatRX P (castModelXR (liftModel m)) ↔
      mSatRXModel (fun v => P (LpVarX.inl v)) m := by
  unfold mSatRX mSatRXModel castModelXR liftModel
  simp only [List.map_map, Function.comp_def]

/-- **The 79-family projection of `ModelSatX`**: at any landed-family
instance in the legal universe, the projected real point satisfies the
landed rational model row `modelOf` (in the `mSatRXModel` form, definitionally
`LPCoverBridge.mSatR`).  WO-3 uses `famIndicesX g (.inl f) = famIdxInl g f =
Cover.famIndices g f` to assemble `LPCoverBridge.ModelSat` from `ModelSatX`. -/
theorem ModelSatX.inl {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    (f : Fam) (i : Nat) (hi : i ∈ famIdxInl g f) :
    mSatRXModel (fun v => P (LpVarX.inl v)) (modelOf g f i) := by
  have h1 : semOfXR g P (.inl f) i :=
    h (.inl f) i (by simpa only [famIndicesX_inl] using hi)
  have h2 : mSatRX P (castModelXR (liftModel (modelOf g f i))) := h1
  exact (mSatRX_castModelXR_liftModel P (modelOf g f i)).mp h2

/-! ## Reconciliation with `LPCoverBridge` (`LpFamIdxRecon`) -/

end Kepler.Text.LP.G5
end

/-! ### Section: `TreeCoverBridge` -/
section
namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

/-! ## §1 The X tree walk (mirror of `Kepler.Text.LP.Cover` §3) -/

/-! ## §2 The X per-graph certificate (mirror of `Kepler.Text.LP.Cover` §4) -/

/-! ## §3 The X geo core, archive certificate and bridge (mirror of
`Kepler.Text.LP.Cover` §6, same shape per charter §1) -/

/-- **几何核（X 版）**：`Kepler.Text.LP.Cover.LpGeoCore` 的镜像，
结论中的点与全模型行换成 X 版（225 族）。消费冻结假设
`Kepler.Assembly.LpIneqs` 与 `lp_main_estimate` 不变。 -/
def LpGeoCoreX : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ ModelSatX ⟨L⟩ P ∧ MainSatX ⟨L⟩ P

/-! ## §4 The 79-family compatibility layer (old defs untouched) -/

/-! ## §5 The frozen-signature wiring shape (S2 evidence; Assembly untouched) -/

/-! ## §6 Axiom probes (all main theorems; orchestrator re-runs) -/

end Kepler.Text.LP.G5
end
