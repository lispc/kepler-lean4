/-
  Kepler/LP/DenseCore/SoundAlignCore.lean

  Parametric alignment helpers for `SoundAlignA..F`:
  - `RhsMode` & `AlignTermSpec` parameterize `PNTree8` row-step soundness over
    precision `p ∈ [3, 7]` without 5-way proof duplication or `linarith`.
  - Per-cache-table wrappers (`dk3`, `dk4`, `dk5`, `dk6`, `dartInfo`, `nodeInfo`,
    `faceInfo`) factor guard, cache-spec unpacking, and `rowSatXR` bridging.

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import Kepler.LP.DenseCore.SoundCache

@[expose] public section

namespace Kepler.Text.LP.DenseCore.AlignCore

open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.RealEmit (modelOfReal rowValidOfReal)
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.DenseCore.Core
open Kepler.Text.LP.DenseCore.Sound

/-! ## §1 Precision dispatch & `RowX` / `PNTree8.StepBound` core bridge -/

theorem forall_p34567 {P : Nat → Prop}
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) :
    ∀ p, 3 ≤ p → p ≤ 7 → P p := by
  intro p h3p h7p
  have hp : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

noncomputable def litRowFamB (p : Nat) : Fam → GraphData → Nat → Row
  | f, g, i =>
    match p with
    | 3 => litRowFam3 f g i
    | 4 => litRowFam4 f g i
    | 5 => litRowFam5 f g i
    | 6 => litRowFam6 f g i
    | _ => litRowFam7 f g i

theorem litRowB_inl_eq (p : Nat) (h3 : 3 ≤ p) (h7 : p ≤ 7)
    (f : Fam) (g : GraphData) (i : Nat) :
    TermB.litRowB p (.inl f) g i = liftRow (litRowFamB p f g i) := by
  have hp : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem rowSatXR_liftRow_iff (P : LpVarX → ℝ) (r : Row) :
    rowSatXR P (liftRow r) ↔
      lsumR (r.terms.map (fun t => (t.2 : ℝ) * P (.inl t.1))) ≤ (r.rhs : ℝ) := by
  simp only [rowSatXR, liftRow, List.map_map, Function.comp_def]

inductive RhsMode where
  | zero : RhsMode
  | pos  : Nat → Nat → Nat → Nat → Nat → RhsMode
  | neg  : Nat → Nat → Nat → Nat → Nat → RhsMode

@[inline] noncomputable def RhsMode.intRhs (p : Nat) : RhsMode → Int
  | .zero => 0
  | .pos v3 v4 v5 v6 v7 => (selP p v3 v4 v5 v6 v7 : Int)
  | .neg v3 v4 v5 v6 v7 => -(selP p v3 v4 v5 v6 v7 : Int)

@[inline] noncomputable def RhsMode.nextGp (p mult gp : Nat) : RhsMode → Nat
  | .pos v3 v4 v5 v6 v7 => Nat.add gp (Nat.mul mult (selP p v3 v4 v5 v6 v7))
  | _ => gp

@[inline] noncomputable def RhsMode.nextGn (p mult gn : Nat) : RhsMode → Nat
  | .neg v3 v4 v5 v6 v7 => Nat.add gn (Nat.mul mult (selP p v3 v4 v5 v6 v7))
  | _ => gn

theorem rhsMode_diff (p mult gp gn : Nat) (rm : RhsMode) :
    ((rm.nextGp p mult gp : ℝ) - (rm.nextGn p mult gn : ℝ)) - ((gp : ℝ) - (gn : ℝ)) =
      (mult : ℝ) * (rm.intRhs p : ℝ) := by
  cases rm with
  | zero => simp [RhsMode.nextGp, RhsMode.nextGn, RhsMode.intRhs]
  | pos _ _ _ _ _ =>
    simp only [RhsMode.nextGp, RhsMode.nextGn, RhsMode.intRhs,
      nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Int.cast_natCast]
    ring
  | neg _ _ _ _ _ =>
    simp only [RhsMode.nextGp, RhsMode.nextGn, RhsMode.intRhs,
      nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Int.cast_neg, Int.cast_natCast]
    ring

structure AlignTermSpec (V : Type) where
  var   : V
  isPos : Bool
  c3    : Nat
  c4    : Nat
  c5    : Nat
  c6    : Nat
  c7    : Nat

noncomputable def applySpec {V : Type} (idOf : V → Nat) (p mult : Nat) (t : PNTree8) :
    List (AlignTermSpec V) → PNTree8
  | [] => t
  | a :: rest =>
    let d := Nat.mul mult (selP p a.c3 a.c4 a.c5 a.c6 a.c7)
    let t1 := if a.isPos then PNTree8.addP (idOf a.var) d t
              else PNTree8.addN (idOf a.var) d t
    applySpec idOf p mult t1 rest

noncomputable def specRowTerms {V : Type} (varOf : V → LpVarX) (p : Nat) :
    List (AlignTermSpec V) → List (LpVarX × Int)
  | [] => []
  | a :: rest =>
    let c : Int := ((10 ^ p * selP p a.c3 a.c4 a.c5 a.c6 a.c7 : Nat) : Int)
    (varOf a.var, if a.isPos then c else -c) :: specRowTerms varOf p rest

noncomputable def specSum {V : Type} (P : LpVarX → ℝ) (varOf : V → LpVarX) (p mult : Nat) :
    List (AlignTermSpec V) → ℝ
  | [] => 0
  | a :: rest =>
    let term : ℝ := ((Nat.mul mult (selP p a.c3 a.c4 a.c5 a.c6 a.c7) : Nat) : ℝ) * P (varOf a.var)
    (if a.isPos then term else -term) + specSum P varOf p mult rest

theorem stepBoundAcc_applySpec
    {nVars : Nat} {val : Nat → ℝ} {P : LpVarX → ℝ}
    {V : Type} (idOf : V → Nat) (varOf : V → LpVarX)
    (p mult : Nat) (t0 : PNTree8) (spec : List (AlignTermSpec V))
    (hids : ∀ a ∈ spec, idOf a.var < nVars ∧ val (idOf a.var) = P (varOf a.var)) :
    ∀ {t_in : PNTree8} {acc : ℝ} {gp gn gp' gn' : Nat},
      PNTree8.StepBoundAcc nVars val t0 t_in (specSum P varOf p mult spec + acc) p gp gn gp' gn' →
      PNTree8.StepBoundAcc nVars val t0 (applySpec idOf p mult t_in spec) acc p gp gn gp' gn' := by
  induction spec with
  | nil =>
    intro t_in acc gp gn gp' gn' hcont
    simpa only [applySpec, specSum, zero_add] using hcont
  | cons a rest ih =>
    intro t_in acc gp gn gp' gn' hcont
    have ha := hids a (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, idOf b.var < nVars ∧ val (idOf b.var) = P (varOf b.var) :=
      fun b hb => hids b (List.mem_cons_of_mem _ hb)
    dsimp only [applySpec]
    cases hpos : a.isPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih hrest
      refine PNTree8.peel_addN ha.1 ?_
      rw [ha.2]
      simpa only [specSum, hpos, Bool.false_eq_true, ↓reduceIte, add_assoc] using hcont
    · simp only [↓reduceIte]
      apply ih hrest
      refine PNTree8.peel_addP ha.1 ?_
      rw [ha.2]
      simpa only [specSum, hpos, ↓reduceIte, add_assoc] using hcont

theorem specSum_mul_pow10
    {V : Type} (P : LpVarX → ℝ) (varOf : V → LpVarX) (p mult : Nat)
    (spec : List (AlignTermSpec V)) :
    (10 : ℝ) ^ p * specSum P varOf p mult spec =
      (mult : ℝ) * lsumR ((specRowTerms varOf p spec).map (fun t => (t.2 : ℝ) * P t.1)) := by
  induction spec with
  | nil => simp [specSum, specRowTerms, lsumR]
  | cons a rest ih =>
    simp only [specSum, specRowTerms, List.map_cons, lsumR, mul_add, ih]
    cases a.isPos <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq]
        push_cast
        ring

theorem stepBound_applySpec
    {nVars : Nat} {val : Nat → ℝ} {P : LpVarX → ℝ}
    {V : Type} (idOf : V → Nat) (varOf : V → LpVarX)
    (p mult : Nat) (t : PNTree8) (gp gn : Nat)
    (spec : List (AlignTermSpec V)) (rm : RhsMode)
    (hids : ∀ a ∈ spec, idOf a.var < nVars ∧ val (idOf a.var) = P (varOf a.var))
    (hsat : rowSatXR P { terms := specRowTerms varOf p spec, rhs := rm.intRhs p }) :
    PNTree8.StepBound nVars val t (applySpec idOf p mult t spec)
      p gp gn (rm.nextGp p mult gp) (rm.nextGn p mult gn) := by
  refine PNTree8.stepBound_start ?_
  refine stepBoundAcc_applySpec idOf varOf p mult t spec hids ?_
  refine PNTree8.stepBound_finish ?_
  rw [add_zero, specSum_mul_pow10, rhsMode_diff]
  exact mul_le_mul_of_nonneg_left hsat (Nat.cast_nonneg mult)

/-! ## §2 `Dk3Var` & `align_dk3` -/

inductive Dk3Var where
  | y1 | y2 | y3 | y4 | y5 | y6 | y4prv
  | az1 | az2 | az3 | rh1 | rh2 | rh3
  | sol | tau
  | oppNextY2 | oppNextY6 | oppNextAz
  | yapexY5 | yapexY6

@[inline] def dk3Id (d3 : DenseD3Info) : Dk3Var → Nat
  | .y1 => d3.y1Id
  | .y2 => d3.y2Id
  | .y3 => d3.y3Id
  | .y4 => d3.y4Id
  | .y5 => d3.y5Id
  | .y6 => d3.y6Id
  | .y4prv => d3.y6Id
  | .az1 => d3.az1Id
  | .az2 => d3.az2Id
  | .az3 => d3.az3Id
  | .rh1 => d3.rh1Id
  | .rh2 => d3.rh2Id
  | .rh3 => d3.rh3Id
  | .sol => d3.solId
  | .tau => d3.tauId
  | .oppNextY2 => d3.oppNextY2Id
  | .oppNextY6 => d3.oppNextY6Id
  | .oppNextAz => d3.oppNextAzId
  | .yapexY5 => d3.yapexY5Id
  | .yapexY6 => d3.yapexY6Id

@[inline] def dk3Var (g : GraphData) (i : Nat) : Dk3Var → LpVarX
  | .y1 => .inl (.y1 (dk g 3 i))
  | .y2 => .inl (.y2 (dk g 3 i))
  | .y3 => .inl (.y3 (dk g 3 i))
  | .y4 => .inl (.y4 (dk g 3 i))
  | .y5 => .inl (.y5 (dk g 3 i))
  | .y6 => .inl (.y6 (dk g 3 i))
  | .y4prv => .inl (.y4 (g.prevDart (dk g 3 i)))
  | .az1 => .inl (.azim (dk g 3 i))
  | .az2 => .azim2 (dk g 3 i)
  | .az3 => .azim3 (dk g 3 i)
  | .rh1 => .inl (.rhazim (dk g 3 i))
  | .rh2 => .rhazim2 (dk g 3 i)
  | .rh3 => .rhazim3 (dk g 3 i)
  | .sol => .inl (.sol (g.faceOf (dk g 3 i)))
  | .tau => .inl (.tau (g.faceOf (dk g 3 i)))
  | .oppNextY2 => .inl (.y2 (g.nextDart (GraphData.oppDart (dk g 3 i))))
  | .oppNextY6 => .inl (.y6 (g.nextDart (GraphData.oppDart (dk g 3 i))))
  | .oppNextAz => .inl (.azim (g.nextDart (GraphData.oppDart (dk g 3 i))))
  | .yapexY5 => .inl (.y5 (g.prevDart (GraphData.oppDart (g.nextDart (dk g 3 i)))))
  | .yapexY6 => .inl (.y6 (g.prevDart (GraphData.oppDart (g.nextDart (dk g 3 i)))))

theorem dk3Var_spec {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) {i : Nat} (hi : i < dgc.nD3) (v : Dk3Var) :
    let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
    dk3Id d3 v < dgc.nVars ∧ denseVal st dgc (dk3Id d3 v) = st.ctx.P (dk3Var st.ctx.gdata i v) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_y1_lt, h_y2_lt, h_y3_lt, h_y4_lt, h_y5_lt, h_y6_lt, h_az1_lt, h_az2_lt, h_az3_lt, h_rh1_lt, h_rh2_lt, h_rh3_lt, h_sol_lt, h_tau_lt, h_onY2_lt, h_onY6_lt, h_onAz_lt, h_yaY5_lt, h_yaY6_lt, h_y1, h_y2, h_y3, h_y4, h_y5, h_y6, h_y4prv, h_az1, h_az2, h_az3, h_rh1, h_rh2, h_rh3, h_sol, h_tau, h_onY2, h_onY6, h_onAz, h_yaY5, h_yaY6, _, _⟩ := hcv.dk3_spec i hi
  cases v <;> exact ⟨‹_›, ‹_›⟩

theorem align_dk3
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : FamX) (grd : Bool)
    (spec : List (AlignTermSpec Dk3Var)) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nD3 then
        let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
        if grd then some (applySpec (dk3Id d3) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult gn)
        else none
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3), grd = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      TermB.litRowB p fam g i = { terms := specRowTerms (dk3Var g i) p spec, rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nD3
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    by_cases hgrd : grd = true
    · rw [ite_eq_left hgrd] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      have hsat : rowSatXR st.ctx.P { terms := specRowTerms (dk3Var st.ctx.gdata i) p spec, rhs := rm.intRhs p } := by
        rw [← hrow p hp.1 hp.2 st.ctx.gdata i, TermB.litRowB_spec p fam st.ctx.gdata i hp.1 hp.2]
        exact rowValidOfReal st.ctx.gdata p hp fam i st.ctx.P st.ctx.nonnegP (hreal hi hgrd)
      exact stepBound_applySpec (dk3Id _) (dk3Var st.ctx.gdata i) p mult t gp gn spec rm
        (fun a _ => dk3Var_spec hcv hi a.var) hsat
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

/-! ## §3 `Dk4Var`, `DartVar`, `NodeVar`, `Dk5`, `Dk6` wrappers -/

inductive Dk4Var where
  | y1 | y2 | y3 | y5 | y6
  | y5Prev | y6Prev | y5Next | y6Next
  | az | tau

@[inline] def dk4Id (d4 : DenseD4Info) : Dk4Var → Nat
  | .y1 => d4.y1Id
  | .y2 => d4.y2Id
  | .y3 => d4.y3Id
  | .y5 => d4.y5Id
  | .y6 => d4.y6Id
  | .y5Prev => d4.y5PrevId
  | .y6Prev => d4.y6PrevId
  | .y5Next => d4.y5NextId
  | .y6Next => d4.y6NextId
  | .az => d4.azId
  | .tau => d4.tauId

@[inline] def dk4Var (g : GraphData) (i : Nat) : Dk4Var → LpVarX
  | .y1 => .inl (.y1 (dk g 4 i))
  | .y2 => .inl (.y2 (dk g 4 i))
  | .y3 => .inl (.y3 (dk g 4 i))
  | .y5 => .inl (.y5 (dk g 4 i))
  | .y6 => .inl (.y6 (dk g 4 i))
  | .y5Prev => .inl (.y5 (g.prevDart (dk g 4 i)))
  | .y6Prev => .inl (.y6 (g.prevDart (dk g 4 i)))
  | .y5Next => .inl (.y5 (g.nextDart (dk g 4 i)))
  | .y6Next => .inl (.y6 (g.nextDart (dk g 4 i)))
  | .az => .inl (.azim (dk g 4 i))
  | .tau => .inl (.tau (g.faceOf (dk g 4 i)))

theorem dk4Var_spec {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) {i : Nat} (hi : i < dgc.nD4) (v : Dk4Var) :
    let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
    dk4Id d4 v < dgc.nVars ∧ denseVal st dgc (dk4Id d4 v) = st.ctx.P (dk4Var st.ctx.gdata i v) := by
  obtain ⟨_, _, _, h_y1_lt, h_y2_lt, h_y3_lt, h_y5_lt, h_y6_lt, h_y5p_lt, h_y6p_lt, h_y5n_lt, h_y6n_lt, h_az_lt, h_tau_lt, h_y1, h_y2, h_y3, h_y5, h_y6, h_y5p, h_y6p, h_y5n, h_y6n, h_az, h_tau, _, _, _, _, _, _⟩ := hcv.dk4_spec i hi
  cases v <;> exact ⟨‹_›, ‹_›⟩

theorem align_dk4
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : FamX) (grd : Bool)
    (spec : List (AlignTermSpec Dk4Var)) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nD4 then
        let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
        if grd then some (applySpec (dk4Id d4) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult gn)
        else none
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4), grd = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      TermB.litRowB p fam g i = { terms := specRowTerms (dk4Var g i) p spec, rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nD4
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    by_cases hgrd : grd = true
    · rw [ite_eq_left hgrd] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      have hsat : rowSatXR st.ctx.P { terms := specRowTerms (dk4Var st.ctx.gdata i) p spec, rhs := rm.intRhs p } := by
        rw [← hrow p hp.1 hp.2 st.ctx.gdata i, TermB.litRowB_spec p fam st.ctx.gdata i hp.1 hp.2]
        exact rowValidOfReal st.ctx.gdata p hp fam i st.ctx.P st.ctx.nonnegP (hreal hi hgrd)
      exact stepBound_applySpec (dk4Id _) (dk4Var st.ctx.gdata i) p mult t gp gn spec rm
        (fun a _ => dk4Var_spec hcv hi a.var) hsat
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

inductive DartVar where
  | y1 | y2 | y3 | y5 | y6 | az | rh

@[inline] def dartId (di : DenseDartInfo) : DartVar → Nat
  | .y1 => di.y1Id
  | .y2 => di.y2Id
  | .y3 => di.y3Id
  | .y5 => di.y5Id
  | .y6 => di.y6Id
  | .az => di.azId
  | .rh => di.rhId

@[inline] def dartVar (g : GraphData) (i : Nat) : DartVar → LpVarX
  | .y1 => .inl (.y1 (dr g i))
  | .y2 => .inl (.y2 (dr g i))
  | .y3 => .inl (.y3 (dr g i))
  | .y5 => .inl (.y5 (dr g i))
  | .y6 => .inl (.y6 (dr g i))
  | .az => .inl (.azim (dr g i))
  | .rh => .inl (.rhazim (dr g i))

theorem dartVar_spec {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) {i : Nat} (hi : i < dgc.nD) (v : DartVar) :
    let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
    dartId di v < dgc.nVars ∧ denseVal st dgc (dartId di v) = st.ctx.P (dartVar st.ctx.gdata i v) := by
  obtain ⟨_, _, _, _, _, h_y1_lt, h_y2_lt, h_y3_lt, h_y5_lt, h_y6_lt, h_az_lt, h_rh_lt, h_y1, h_y2, h_y3, h_y5, h_y6, h_az, h_rh, _, _, _, _⟩ := hcv.dartInfo_spec i hi
  cases v <;> exact ⟨‹_›, ‹_›⟩

theorem align_dart
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : FamX) (grd : Bool)
    (spec : List (AlignTermSpec DartVar)) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nD then
        let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
        if grd then some (applySpec (dartId di) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult gn)
        else none
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD), grd = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      TermB.litRowB p fam g i = { terms := specRowTerms (dartVar g i) p spec, rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nD
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    by_cases hgrd : grd = true
    · rw [ite_eq_left hgrd] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      have hsat : rowSatXR st.ctx.P { terms := specRowTerms (dartVar st.ctx.gdata i) p spec, rhs := rm.intRhs p } := by
        rw [← hrow p hp.1 hp.2 st.ctx.gdata i, TermB.litRowB_spec p fam st.ctx.gdata i hp.1 hp.2]
        exact rowValidOfReal st.ctx.gdata p hp fam i st.ctx.P st.ctx.nonnegP (hreal hi hgrd)
      exact stepBound_applySpec (dartId _) (dartVar st.ctx.gdata i) p mult t gp gn spec rm
        (fun a _ => dartVar_spec hcv hi a.var) hsat
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

theorem align_dart_unguarded
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : FamX)
    (spec : List (AlignTermSpec DartVar)) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nD then
        let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
        some (applySpec (dartId di) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult gn)
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD), mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      TermB.litRowB p fam g i = { terms := specRowTerms (dartVar g i) p spec, rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' :=
  align_dart hcv p hp i mult t gp gn t' gp' gn' fam true spec rm
    (by simpa only [↓reduceIte] using hstep) (fun hi _ => hreal hi) hrow

inductive NodeVar where
  | yn | ln | rho

@[inline] def nodeId (ni : DenseNodeInfo) : NodeVar → Nat
  | .yn => ni.ynId
  | .ln => ni.lnId
  | .rho => ni.rhoId

@[inline] def nodeVar (g : GraphData) (i : Nat) : NodeVar → LpVarX
  | .yn => .inl (.yn (el g i))
  | .ln => .inl (.ln (el g i))
  | .rho => .inl (.rho (el g i))

theorem nodeVar_spec {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) {i : Nat} (hi : i < dgc.nE) (v : NodeVar) :
    let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
    nodeId ni v < dgc.nVars ∧ denseVal st dgc (nodeId ni v) = st.ctx.P (nodeVar st.ctx.gdata i v) := by
  obtain ⟨_, h_yn_lt, h_ln_lt, h_rho_lt, h_yn, h_ln, h_rho, _, _, _, _⟩ := hcv.nodeInfo_spec i hi
  cases v <;> exact ⟨‹_›, ‹_›⟩

theorem align_node
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : FamX)
    (spec : List (AlignTermSpec NodeVar)) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nE then
        let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
        some (applySpec (nodeId ni) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult gn)
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE), mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      TermB.litRowB p fam g i = { terms := specRowTerms (nodeVar g i) p spec, rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nE
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl, rfl⟩ := hstep
    have hsat : rowSatXR st.ctx.P { terms := specRowTerms (nodeVar st.ctx.gdata i) p spec, rhs := rm.intRhs p } := by
      rw [← hrow p hp.1 hp.2 st.ctx.gdata i, TermB.litRowB_spec p fam st.ctx.gdata i hp.1 hp.2]
      exact rowValidOfReal st.ctx.gdata p hp fam i st.ctx.P st.ctx.nonnegP (hreal hi)
    exact stepBound_applySpec (nodeId _) (nodeVar st.ctx.gdata i) p mult t gp gn spec rm
      (fun a _ => nodeVar_spec hcv hi a.var) hsat
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

inductive Dk5Var where
  | tau

@[inline] def dk5Id (d5 : DenseD5Info) : Dk5Var → Nat
  | .tau => d5.tauId

@[inline] def dk5Var (g : GraphData) (i : Nat) : Dk5Var → LpVarX
  | .tau => .inl (.tau (g.faceOf (dk g 5 i)))

theorem align_dk5_tau
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : FamX) (grd : Bool)
    (spec : List (AlignTermSpec Dk5Var)) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nD5 then
        let d5 := dgc.dk5Tree.getD 3 i defaultD5Info
        if grd then some (applySpec (dk5Id d5) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult gn)
        else none
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD5), grd = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      TermB.litRowB p fam g i = { terms := specRowTerms (dk5Var g i) p spec, rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nD5
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    by_cases hgrd : grd = true
    · rw [ite_eq_left hgrd] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      obtain ⟨_, _, _, h_tau_lt, h_tau, _⟩ := hcv.dk5_spec i hi
      have hsat : rowSatXR st.ctx.P { terms := specRowTerms (dk5Var st.ctx.gdata i) p spec, rhs := rm.intRhs p } := by
        rw [← hrow p hp.1 hp.2 st.ctx.gdata i, TermB.litRowB_spec p fam st.ctx.gdata i hp.1 hp.2]
        exact rowValidOfReal st.ctx.gdata p hp fam i st.ctx.P st.ctx.nonnegP (hreal hi hgrd)
      exact stepBound_applySpec (dk5Id _) (dk5Var st.ctx.gdata i) p mult t gp gn spec rm
        (fun a _ => by cases a.var; exact ⟨h_tau_lt, h_tau⟩) hsat
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

inductive Dk6Var where
  | tau

@[inline] def dk6Id (d6 : DenseD6Info) : Dk6Var → Nat
  | .tau => d6.tauId

@[inline] def dk6Var (g : GraphData) (i : Nat) : Dk6Var → LpVarX
  | .tau => .inl (.tau (g.faceOf (dk g 6 i)))

theorem align_dk6_tau
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : FamX) (grd : Bool)
    (spec : List (AlignTermSpec Dk6Var)) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nD6 then
        let d6 := dgc.dk6Tree.getD 3 i defaultD6Info
        if grd then some (applySpec (dk6Id d6) p mult t spec, rm.nextGp p mult gp, rm.nextGn p mult gn)
        else none
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD6), grd = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata fam i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      TermB.litRowB p fam g i = { terms := specRowTerms (dk6Var g i) p spec, rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nD6
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    by_cases hgrd : grd = true
    · rw [ite_eq_left hgrd] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      obtain ⟨_, _, _, h_tau_lt, h_tau⟩ := hcv.dk6_spec i hi
      have hsat : rowSatXR st.ctx.P { terms := specRowTerms (dk6Var st.ctx.gdata i) p spec, rhs := rm.intRhs p } := by
        rw [← hrow p hp.1 hp.2 st.ctx.gdata i, TermB.litRowB_spec p fam st.ctx.gdata i hp.1 hp.2]
        exact rowValidOfReal st.ctx.gdata p hp fam i st.ctx.P st.ctx.nonnegP (hreal hi hgrd)
      exact stepBound_applySpec (dk6Id _) (dk6Var st.ctx.gdata i) p mult t gp gn spec rm
        (fun a _ => by cases a.var; exact ⟨h_tau_lt, h_tau⟩) hsat
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

/-! ## §4 List-sum alignment (`azim_sum*`, `rhazim_sum*`, `sol_sum*`, `tau_sum*`) -/

theorem lsumR_map_pair_const {α : Type} (l : List α) (vf : α → LpVar) (P : LpVarX → ℝ) (c : Int) :
    lsumR ((l.map (fun d => (vf d, c))).map (fun t => (t.2 : ℝ) * P (.inl t.1))) =
      (c : ℝ) * (l.map (fun d => P (.inl (vf d)))).sum := by
  induction l with
  | nil => simp [lsumR]
  | cons x xs ih => simp only [List.map_cons, lsumR, List.sum_cons, ih]; ring

theorem lsumR_cons_map_pair_const {α : Type} (v0 : LpVar) (c0 : Int)
    (l : List α) (vf : α → LpVar) (P : LpVarX → ℝ) (c1 : Int) :
    lsumR (([(v0, c0)] ++ l.map (fun d => (vf d, c1))).map (fun t => (t.2 : ℝ) * P (.inl t.1))) =
      (c0 : ℝ) * P (.inl v0) + (c1 : ℝ) * (l.map (fun d => P (.inl (vf d)))).sum := by
  simp only [List.singleton_append, List.map_cons, lsumR, lsumR_map_pair_const]

@[inline] def signedInt (isPos : Bool) (c : Nat) : Int :=
  if isPos then (c : Int) else -(c : Int)

theorem stepBound_listOnly
    {nVars : Nat} {val : Nat → ℝ} {P : LpVarX → ℝ} {α : Type}
    (p mult : Nat) (t : PNTree8) (gp gn : Nat)
    (lIsPos : Bool) (ids : List Nat) (cL : Nat)
    (ds : List α) (vf : α → LpVar) (rm : RhsMode)
    (hids : ∀ k ∈ ids, k < nVars)
    (hsum : (ids.map val).sum = (ds.map (fun d => P (.inl (vf d)))).sum)
    (hsat : lsumR ((ds.map (fun d => (vf d, signedInt lIsPos (10 ^ p * cL)))).map
        (fun t => (t.2 : ℝ) * P (.inl t.1))) ≤ (rm.intRhs p : ℝ)) :
    PNTree8.StepBound nVars val t
      (if lIsPos then addPList ids (Nat.mul mult cL) t else addNList ids (Nat.mul mult cL) t)
      p gp gn (rm.nextGp p mult gp) (rm.nextGn p mult gn) := by
  refine PNTree8.stepBound_start ?_
  have hle : (10 : ℝ) ^ p * ((if lIsPos then ((Nat.mul mult cL : Nat) : ℝ) * (ds.map (fun d => P (.inl (vf d)))).sum
      else -(((Nat.mul mult cL : Nat) : ℝ) * (ds.map (fun d => P (.inl (vf d)))).sum)) + 0)
      ≤ ((rm.nextGp p mult gp : ℝ) - (rm.nextGn p mult gn : ℝ)) - ((gp : ℝ) - (gn : ℝ)) := by
    rw [lsumR_map_pair_const] at hsat
    have hmul := mul_le_mul_of_nonneg_left hsat (Nat.cast_nonneg mult)
    rw [rhsMode_diff]
    cases lIsPos <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, signedInt, nat_mul_eq] at hmul ⊢
        push_cast at hmul ⊢
        linarith
  cases lIsPos
  · simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢
    refine PNTree8.peel_addNList hids ?_
    rw [hsum]
    exact PNTree8.stepBound_finish hle
  · simp only [↓reduceIte] at hle ⊢
    refine PNTree8.peel_addPList hids ?_
    rw [hsum]
    exact PNTree8.stepBound_finish hle

theorem stepBound_scalarList
    {nVars : Nat} {val : Nat → ℝ} {P : LpVarX → ℝ} {α : Type}
    (p mult : Nat) (t : PNTree8) (gp gn : Nat)
    (sIsPos : Bool) (sId : Nat) (sC : Nat) (v0 : LpVar)
    (lIsPos : Bool) (ids : List Nat) (cL : Nat)
    (ds : List α) (vf : α → LpVar) (rm : RhsMode)
    (hsId : sId < nVars) (hsVal : val sId = P (.inl v0))
    (hids : ∀ k ∈ ids, k < nVars)
    (hsum : (ids.map val).sum = (ds.map (fun d => P (.inl (vf d)))).sum)
    (hsat : lsumR (([(v0, signedInt sIsPos (10 ^ p * sC))] ++
        ds.map (fun d => (vf d, signedInt lIsPos (10 ^ p * cL)))).map
        (fun t => (t.2 : ℝ) * P (.inl t.1))) ≤ (rm.intRhs p : ℝ)) :
    PNTree8.StepBound nVars val t
      (let t1 := if sIsPos then PNTree8.addP sId (Nat.mul mult sC) t else PNTree8.addN sId (Nat.mul mult sC) t
       if lIsPos then addPList ids (Nat.mul mult cL) t1 else addNList ids (Nat.mul mult cL) t1)
      p gp gn (rm.nextGp p mult gp) (rm.nextGn p mult gn) := by
  refine PNTree8.stepBound_start ?_
  rw [lsumR_cons_map_pair_const] at hsat
  have hmul := mul_le_mul_of_nonneg_left hsat (Nat.cast_nonneg mult)
  cases lIsPos <;> cases sIsPos
  · simp only [Bool.false_eq_true, ↓reduceIte, signedInt, nat_mul_eq] at hmul ⊢
    refine PNTree8.peel_addNList hids ?_; rw [hsum]
    refine PNTree8.peel_addN hsId ?_; rw [hsVal]
    refine PNTree8.stepBound_finish ?_
    rw [rhsMode_diff]; push_cast at hmul ⊢; linarith
  · simp only [Bool.false_eq_true, ↓reduceIte, signedInt, nat_mul_eq] at hmul ⊢
    refine PNTree8.peel_addNList hids ?_; rw [hsum]
    refine PNTree8.peel_addP hsId ?_; rw [hsVal]
    refine PNTree8.stepBound_finish ?_
    rw [rhsMode_diff]; push_cast at hmul ⊢; linarith
  · simp only [Bool.false_eq_true, ↓reduceIte, signedInt, nat_mul_eq] at hmul ⊢
    refine PNTree8.peel_addPList hids ?_; rw [hsum]
    refine PNTree8.peel_addN hsId ?_; rw [hsVal]
    refine PNTree8.stepBound_finish ?_
    rw [rhsMode_diff]; push_cast at hmul ⊢; linarith
  · simp only [↓reduceIte, signedInt, nat_mul_eq] at hmul ⊢
    refine PNTree8.peel_addPList hids ?_; rw [hsum]
    refine PNTree8.peel_addP hsId ?_; rw [hsVal]
    refine PNTree8.stepBound_finish ?_
    rw [rhsMode_diff]; push_cast at hmul ⊢; linarith

theorem align_node_azim_list
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : Fam) (lIsPos : Bool)
    (c3 c4 c5 c6 c7 : Nat) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nE then
        let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
        let d := Nat.mul mult (selP p c3 c4 c5 c6 c7)
        let t1 := if lIsPos then addPList ni.azimIds d t else addNList ni.azimIds d t
        some (t1, rm.nextGp p mult gp, rm.nextGn p mult gn)
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE), mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl fam) i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      litRowFamB p fam g i = {
        terms := (g.nodeDarts (el g i)).map (fun d => (.azim d, signedInt lIsPos (10 ^ p * selP p c3 c4 c5 c6 c7))),
        rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nE
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl, rfl⟩ := hstep
    obtain ⟨_, _, _, _, _, _, _, h_az_lt, _, h_az_sum, _⟩ := hcv.nodeInfo_spec i hi
    have hsat : rowSatXR st.ctx.P (TermB.litRowB p (.inl fam) st.ctx.gdata i) := by
      rw [TermB.litRowB_spec p (.inl fam) st.ctx.gdata i hp.1 hp.2]
      exact rowValidOfReal st.ctx.gdata p hp (.inl fam) i st.ctx.P st.ctx.nonnegP (hreal hi)
    rw [litRowB_inl_eq p hp.1 hp.2, hrow p hp.1 hp.2, rowSatXR_liftRow_iff] at hsat
    exact stepBound_listOnly p mult t gp gn lIsPos _ (selP p c3 c4 c5 c6 c7)
      (st.ctx.gdata.nodeDarts (el st.ctx.gdata i)) .azim rm h_az_lt h_az_sum hsat
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

theorem align_node_rhazim_list
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : Fam) (sIsPos lIsPos : Bool)
    (s3 s4 s5 s6 s7 l3 l4 l5 l6 l7 : Nat) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nE then
        let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo
        let t1 := if sIsPos then PNTree8.addP ni.rhoId (Nat.mul mult (selP p s3 s4 s5 s6 s7)) t
                  else PNTree8.addN ni.rhoId (Nat.mul mult (selP p s3 s4 s5 s6 s7)) t
        let t2 := if lIsPos then addPList ni.rhazimIds (Nat.mul mult (selP p l3 l4 l5 l6 l7)) t1
                  else addNList ni.rhazimIds (Nat.mul mult (selP p l3 l4 l5 l6 l7)) t1
        some (t2, rm.nextGp p mult gp, rm.nextGn p mult gn)
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE), mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl fam) i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      litRowFamB p fam g i = {
        terms := [(.rho (el g i), signedInt sIsPos (10 ^ p * selP p s3 s4 s5 s6 s7))] ++
          (g.nodeDarts (el g i)).map (fun d => (.rhazim d, signedInt lIsPos (10 ^ p * selP p l3 l4 l5 l6 l7))),
        rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nE
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl, rfl⟩ := hstep
    obtain ⟨_, _, _, h_rho_lt, _, _, h_rho, _, h_rh_lt, _, h_rh_sum⟩ := hcv.nodeInfo_spec i hi
    have hsat : rowSatXR st.ctx.P (TermB.litRowB p (.inl fam) st.ctx.gdata i) := by
      rw [TermB.litRowB_spec p (.inl fam) st.ctx.gdata i hp.1 hp.2]
      exact rowValidOfReal st.ctx.gdata p hp (.inl fam) i st.ctx.P st.ctx.nonnegP (hreal hi)
    rw [litRowB_inl_eq p hp.1 hp.2, hrow p hp.1 hp.2, rowSatXR_liftRow_iff] at hsat
    exact stepBound_scalarList p mult t gp gn sIsPos _ (selP p s3 s4 s5 s6 s7)
      (.rho (el st.ctx.gdata i)) lIsPos _ (selP p l3 l4 l5 l6 l7)
      (st.ctx.gdata.nodeDarts (el st.ctx.gdata i)) .rhazim rm h_rho_lt h_rho h_rh_lt h_rh_sum hsat
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

theorem align_face_sol_list
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : Fam) (k : Nat) (sIsPos lIsPos : Bool)
    (s3 s4 s5 s6 s7 l3 l4 l5 l6 l7 : Nat) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nF then
        let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
        if Nat.beq fi.flen k then
          let t1 := if sIsPos then PNTree8.addP fi.solId (Nat.mul mult (selP p s3 s4 s5 s6 s7)) t
                    else PNTree8.addN fi.solId (Nat.mul mult (selP p s3 s4 s5 s6 s7)) t
          let t2 := if lIsPos then addPList fi.azimIds (Nat.mul mult (selP p l3 l4 l5 l6 l7)) t1
                    else addNList fi.azimIds (Nat.mul mult (selP p l3 l4 l5 l6 l7)) t1
          some (t2, rm.nextGp p mult gp, rm.nextGn p mult gn)
        else none
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      Nat.beq fi.flen k = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl fam) i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      litRowFamB p fam g i = {
        terms := [(.sol i, signedInt sIsPos (10 ^ p * selP p s3 s4 s5 s6 s7))] ++
          (pk g i).map (fun d => (.azim d, signedInt lIsPos (10 ^ p * selP p l3 l4 l5 l6 l7))),
        rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nF
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    set fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
    by_cases hgrd : Nat.beq fi.flen k = true
    · rw [ite_eq_left hgrd] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      obtain ⟨_, _, h_sol_lt, _, h_sol, _, h_az_lt, _, h_az_sum, _⟩ := hcv.faceInfo_spec i hi
      have hsat : rowSatXR st.ctx.P (TermB.litRowB p (.inl fam) st.ctx.gdata i) := by
        rw [TermB.litRowB_spec p (.inl fam) st.ctx.gdata i hp.1 hp.2]
        exact rowValidOfReal st.ctx.gdata p hp (.inl fam) i st.ctx.P st.ctx.nonnegP (hreal hi hgrd)
      rw [litRowB_inl_eq p hp.1 hp.2, hrow p hp.1 hp.2, rowSatXR_liftRow_iff] at hsat
      exact stepBound_scalarList p mult t gp gn sIsPos _ (selP p s3 s4 s5 s6 s7)
        (.sol i) lIsPos _ (selP p l3 l4 l5 l6 l7)
        (pk st.ctx.gdata i) .azim rm h_sol_lt h_sol h_az_lt h_az_sum hsat
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

theorem align_face_tau_list
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (fam : Fam) (k : Nat) (sIsPos lIsPos : Bool)
    (s3 s4 s5 s6 s7 l3 l4 l5 l6 l7 : Nat) (rm : RhsMode)
    (hstep : (if Nat.blt i dgc.nF then
        let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
        if Nat.beq fi.flen k then
          let t1 := if sIsPos then PNTree8.addP fi.tauId (Nat.mul mult (selP p s3 s4 s5 s6 s7)) t
                    else PNTree8.addN fi.tauId (Nat.mul mult (selP p s3 s4 s5 s6 s7)) t
          let t2 := if lIsPos then addPList fi.rhazimIds (Nat.mul mult (selP p l3 l4 l5 l6 l7)) t1
                    else addNList fi.rhazimIds (Nat.mul mult (selP p l3 l4 l5 l6 l7)) t1
          some (t2, rm.nextGp p mult gp, rm.nextGn p mult gn)
        else none
      else none) = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      Nat.beq fi.flen k = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (.inl fam) i))
    (hrow : ∀ p, 3 ≤ p → p ≤ 7 → ∀ g i,
      litRowFamB p fam g i = {
        terms := [(.tau i, signedInt sIsPos (10 ^ p * selP p s3 s4 s5 s6 s7))] ++
          (pk g i).map (fun d => (.rhazim d, signedInt lIsPos (10 ^ p * selP p l3 l4 l5 l6 l7))),
        rhs := rm.intRhs p }) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  by_cases hi : i < dgc.nF
  · rw [ite_eq_left (Nat.blt_eq.mpr hi)] at hstep
    set fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
    by_cases hgrd : Nat.beq fi.flen k = true
    · rw [ite_eq_left hgrd] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      obtain ⟨_, _, _, h_tau_lt, _, h_tau, _, h_rh_lt, _, h_rh_sum⟩ := hcv.faceInfo_spec i hi
      have hsat : rowSatXR st.ctx.P (TermB.litRowB p (.inl fam) st.ctx.gdata i) := by
        rw [TermB.litRowB_spec p (.inl fam) st.ctx.gdata i hp.1 hp.2]
        exact rowValidOfReal st.ctx.gdata p hp (.inl fam) i st.ctx.P st.ctx.nonnegP (hreal hi hgrd)
      rw [litRowB_inl_eq p hp.1 hp.2, hrow p hp.1 hp.2, rowSatXR_liftRow_iff] at hsat
      exact stepBound_scalarList p mult t gp gn sIsPos _ (selP p s3 s4 s5 s6 s7)
        (.tau i) lIsPos _ (selP p l3 l4 l5 l6 l7)
        (pk st.ctx.gdata i) .rhazim rm h_tau_lt h_tau h_rh_lt h_rh_sum hsat
    · rw [ite_eq_right hgrd] at hstep; cases hstep
  · rw [ite_eq_right (by simp [Nat.blt_eq, hi])] at hstep; cases hstep

end Kepler.Text.LP.DenseCore.AlignCore
