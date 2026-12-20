-- Consolidated from: LpModelSatXDebt, LpModelSatXGapDict, LpModelSatXPerimZ
module

public import Kepler.LP.GeoCore.LpGeoD1Assembly
public import Kepler.LP.GeoCore.LpModelSatX
public import Kepler.LP.M25.FamExtract
public import Kepler.LP.M25.FamFgWire
public import Kepler.Text.Local.TameLp.ConvexLocalAssembly
public import Mathlib.Geometry.Euclidean.Inversion.Basic

@[expose] public section

/-! ### Section: `LpModelSatXDebt` -/
section
namespace Kepler.Text.LP.GeoCore.ModelX.Debt

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.M25.FamExtract Kepler.Text.LP.M25.FamFg
open Kepler.Text.LP.M25.FamFgWire
open Kepler.Text.LP.M25.FamSupply3 Kepler.Text.LP.M25.FamBridge
open Kepler.Text.LP.GeoCore.Quad

/-! ## §0 The `hmain` numeric-core projections (documentation pins) -/

/-- `ineq118` numeric core = 6th conjunct of `lp_main_estimate`
(`JEJTVGB_quad_diag_concl`, HOL `appendix.hl:180`). -/
theorem ineq118CoreField (hmain : lp_main_estimate) : JEJTVGB_quad_diag_concl :=
  hmain.2.2.2.2.2

/-- `tau5h` numeric core = 3rd conjunct (`JEJTVGB_pent_diag_concl`,
`appendix.hl:142`). -/
theorem tau5hCoreField (hmain : lp_main_estimate) : JEJTVGB_pent_diag_concl :=
  hmain.2.2.1

/-- `tauB4h` numeric core = 5th conjunct (`JEJTVGB_quad_pro_concl`,
`appendix.hl:166`). -/
theorem tauB4hCoreField (hmain : lp_main_estimate) : JEJTVGB_quad_pro_concl :=
  hmain.2.2.2.2.1

/-! ## §1 `ineq118` — TRUE-SUPPLY (explicit split-face / y4′ premises) -/

/-- **`ineq118` supply, y4′ form** (consumes `LpGeoQuadSupply`, whose premises
`hy4 : 3 ≤ y4' d` and `hy4f : 3 ≤ y4' (f d)` are exactly the HOL
`ineq_tau4_diag3` guard). -/
theorem mSatRX_ineq118_of_y4p (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    (hy4 : (3 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
    (hy4f : (3 : ℝ) ≤ y4pFan ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) :=
  Kepler.Text.LP.GeoCore.Quad.mSatRX_ineq118_supply ctx hE hmain hi hy4 hy4f

/-- **`ineq118` supply, split-face-list form** (the M3 wiring premise: the
split node's 4-vertex list + the two diagonal equalities `= 3`). -/
theorem mSatRX_ineq118_of_faceList (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate) {i a b c e : Nat}
    {l : List Nat} (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e]) (hdart : dk ctx.gdata 4 i = (a, b))
    (hfind : Kepler.Assembly.findFaceDarts ctx.L (a, b) = Kepler.Assembly.listPairs l)
    (hsf : ∀ k, sfVert ctx n k = ctx.h (l.getD k 0))
    (hnext : GraphData.nextDart ctx.gdata (a, b) = (b, c))
    (hprev : GraphData.prevDart ctx.gdata (a, b) = (e, a))
    (hprev2 : GraphData.prevDart ctx.gdata (b, c) = (a, b))
    (hg1 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))) = 3)
    (hg2 : y4pFan ctx.V ctx.E (ctx.g (a, b)) = 3) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) :=
  Kepler.Text.LP.M25.FamExtract.mSatRX_ineq118_of_faceList ctx n hE hmain hi
    hl hlen hdart hfind hsf hnext hprev hprev2 hg1 hg2

/-! ## §2 `tau5h` — TRUE-SUPPLY (explicit non-edge / face-list premises) -/

/-- **`tau5h` supply, local non-edge form** (consumes `M25.FamSupply3`; the
premise is HOL `ineq_tau5_diags`'s five `√8 ≤ y4'` bounds in local-fan form). -/
theorem mSatRX_tau5h_of_hnonedge (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .tau5h)
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 ctx.V
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 5 i))) →
      w ∈ vPrime_p2 ctx.V
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 5 i))) →
      {v, w} ∉ ePrime_p2 ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 5 i))) →
      Real.sqrt 8 ≤ dist v w) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tau5h i) :=
  Kepler.Text.LP.M25.FamSupply3.mSatRX_tau5h_of_diags ctx hE hmain hi hnonedge

/-- **`tau5h` supply, split-face-list form** (the M3 wiring premise: the split
node's 5-vertex list + the five diagonal equalities `= √8`). -/
theorem mSatRX_tau5h_of_faceList (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate) {i a b c e f : Nat}
    {l : List Nat} (hi : i ∈ famIndicesX ctx.gdata .tau5h)
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e, f])
    (hdart : dk ctx.gdata 5 i = (a, b))
    (hfind : Kepler.Assembly.findFaceDarts ctx.L (a, b) = Kepler.Assembly.listPairs l)
    (hsf : ∀ k, sfVert ctx n k = ctx.h (l.getD k 0))
    (hnext1 : GraphData.nextDart ctx.gdata (a, b) = (b, c))
    (hnext2 : GraphData.nextDart ctx.gdata (b, c) = (c, e))
    (hnext3 : GraphData.nextDart ctx.gdata (c, e) = (e, f))
    (hnext4 : GraphData.nextDart ctx.gdata (e, f) = (f, a))
    (hprev1 : GraphData.prevDart ctx.gdata (a, b) = (f, a))
    (hprev2 : GraphData.prevDart ctx.gdata (b, c) = (a, b))
    (hprev3 : GraphData.prevDart ctx.gdata (c, e) = (b, c))
    (hprev4 : GraphData.prevDart ctx.gdata (e, f) = (c, e))
    (hprev5 : GraphData.prevDart ctx.gdata (f, a) = (e, f))
    (hg1 : y4pFan ctx.V ctx.E (ctx.g (a, b)) = Real.sqrt 8)
    (hg2 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))) = Real.sqrt 8)
    (hg3 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))) = Real.sqrt 8)
    (hg4 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))))) = Real.sqrt 8)
    (hg5 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))))))
      = Real.sqrt 8) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tau5h i) :=
  Kepler.Text.LP.M25.FamExtract.mSatRX_tau5h_of_faceList ctx n hE hmain hi
    hl hlen hdart hfind hsf hnext1 hnext2 hnext3 hnext4
    hprev1 hprev2 hprev3 hprev4 hprev5 hg1 hg2 hg3 hg4 hg5

/-- **`ineq118` supply, `TreeOKR2F.fg` shape** (the final M3-facing interface
of the M25 D8 chain, consuming `FamFgWire`). -/
theorem mSatRX_ineq118_of_fgQuad (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate)
    {i a b c e : Nat} (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    (h : fgQuadData ctx n a b c e) (hdart : dk ctx.gdata 4 i = (a, b)) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) :=
  Kepler.Text.LP.M25.FamFgWire.mSatRX_ineq118_of_fgQuad ctx n hE hmain hi h hdart

/-- **`tau5h` supply, `TreeOKR2F.fg` shape** (M25 D8 final interface). -/
theorem mSatRX_tau5h_of_fgPent (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate)
    {i a b c e f : Nat} (hi : i ∈ famIndicesX ctx.gdata .tau5h)
    (h : fgPentData ctx n a b c e f) (hdart : dk ctx.gdata 5 i = (a, b)) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tau5h i) :=
  Kepler.Text.LP.M25.FamFgWire.mSatRX_tau5h_of_fgPent ctx n hE hmain hi h hdart

/-! ## §3 `tauB4h` — NEEDS-MAIN-ESTIMATE (template + target signature) -/

/-- The numeric conclusion needed for `tauB4h`: HOL `ineq_tau4_pro`'s
`0.477 ≤ tauVEF` at the quad dart (`lp_main_estimate-compiled.hl:1184`). -/
def Tau4ProCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (0.477 : ℝ) ≤ tauVEF_p2 ctx.V ctx.E
    ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))

/-- **`tauB4h` template**: the numeric core (HOL `ineq_tau4_pro`'s conclusion)
plus nonnegativity implies the model row.  This is the exact interface the
missing Part02 wrapper must fill. -/
theorem mSatRX_tauB4h_of_core (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .tauB4h)
    (hcore : Tau4ProCore ctx i)
    (hnn : 0 ≤ tauVEF_p2 ctx.V ctx.E
      ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tauB4h i) := by
  have hdL := ctx.dk_mem_darts hi
  unfold Tau4ProCore at hcore
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL]
  unfold lptauFan
  rw [abs_of_nonneg hnn]
  norm_num
  linarith

/-- **The exact missing wrapper signature** (HOL `ineq_tau4_pro_tauVEF`,
`lp_main_estimate-compiled.hl:1184`; aux at `:1134`): the quad-pro numeric
core `JEJTVGB_quad_pro_concl` (`hmain.2.2.2.2.1`) instantiated at a 4-dart,
with the exceptional edge witness (`quad_pro_concl`'s `∃ v0 w0`, the `y6`
edge in `[2.52, √8]`) and the diagonal non-edge bound `√8 ≤ dist`.
To be proved by porting `yk10_tau4_diag3_aux`'s pattern (Part02:4753) with
`quad_pro_concl` + `quad_diags_imp`; not in the tree at HEAD. -/
def Tau4ProVEFTarget : Prop :=
  ∀ (V : Set V3) (hlpfan : LpFan V (ESTD V)) (d : V3 × V3),
    d ∈ dartsK 4 (hypermapOfFanTl V (ESTD V) hlpfan.1) →
    (∃ v0 w0 : V3,
      (∀ v w : V3, {v, w} ∈ ePrime_p2 (ESTD V)
          ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
        {v, w} ≠ ({v0, w0} : Set V3) → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧
      {v0, w0} ∈ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) ∧
      2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Real.sqrt 8) →
    (∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      w ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      {v, w} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      Real.sqrt 8 ≤ dist v w) →
    (0.477 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d)

/-! ## §4 `perimZ` — BLOCKED-LP-LEMMA (template + core pin)

Core = HOL `perimZ_std` (`lp_ineqs_proofs2-compiled.hl:477`) conclusion at the
fan darts; its HOL proof consumes `Lp_details.LEMMA_5691615370`
(`lp_details.hl:1096`, id `"5691615370"` = registry statement 095), whose Lean
transcription `Kepler.Text.LEMMA_5691615370` is sorry'd (`LocalAuto11.lean:9,
109` DISCHARGES pending).  Using it would inject `sorryAx`, so it is NOT
imported here. -/

/-- HOL `perimZ_std` conclusion at `ctx` (the quad perimeter at the previous
and next fan darts): `8.472 ≤ y5 f⁻¹ + y6 f⁻¹ + y5 f + y6 f`. -/
def PerimZStdCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (8.472 : ℝ) ≤ y5Fan ctx.V ctx.E
      (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dk ctx.gdata 4 i)))
    + y6Fan (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dk ctx.gdata 4 i)))
    + y5Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
    + y6Fan (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))

/-- **`perimZ` template**: the `perimZ_std` conclusion implies the row
(the graph darts `prevDart`/`nextDart` map to the fan `f⁻¹`/`f`). -/
theorem mSatRX_perimZ_of_core (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .perimZ)
    (hcore : PerimZStdCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .perimZ i) := by
  have hdL := ctx.dk_mem_darts hi
  unfold PerimZStdCore at hcore
  unpack_row
  rw [ctx.g_prevDart hdL, ctx.g_nextDart hdL]
  norm_num
  linarith

/-! ## §5 `crossdiag` — BLOCKED-LIST-LEVEL (template + core pin)

Core = the conclusion of HOL `crossdiag_list`
(`lp_ineqs_proofs2-compiled.hl:1301`) instantiated at the row's atoms
(`azim d + azim (nextDart (oppDart d)) - 1.903 - 0.4(y1 d - 2) +
0.49688(y2 d' + y3 d + y5 d + y6 d' - 8) - (y4 (prevDart d) - √8) ≥ 0`).
The list↔fan dictionary (`f_list_ext ∘ e_list ∘ f_list_ext` vs
`nextDart ∘ oppDart`, and `inverse f` vs `prevDart`) is not ported. -/

/-- HOL `crossdiag_list` conclusion at the row's atoms. -/
def CrossdiagListCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (1.903 : ℝ) ≤
    azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
    + azimDart ctx.V ctx.E
        (ctx.g (ctx.gdata.nextDart (GraphData.oppDart (dk ctx.gdata 3 i))))
    - 0.4 * (y1Fan (ctx.g (dk ctx.gdata 3 i)) - 2)
    + 0.49688 * (y2Fan (ctx.g (ctx.gdata.nextDart (GraphData.oppDart (dk ctx.gdata 3 i))))
        + y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
        + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
        + y6Fan (ctx.g (ctx.gdata.nextDart (GraphData.oppDart (dk ctx.gdata 3 i)))) - 8)
    - (y4Fan ctx.V ctx.E (ctx.g (ctx.gdata.prevDart (dk ctx.gdata 3 i))) - sqrt8)

/-- **`crossdiag` template**: the list statement's conclusion implies the row. -/
theorem mSatRX_crossdiag_of_core (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hcore : CrossdiagListCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .crossdiag i) := by
  let _ := hi
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  unfold CrossdiagListCore at hcore
  rw [hs8] at hcore
  unpack_row
  norm_num
  linarith

/-! ## §6 `yapex_sup_flat` — BLOCKED-LIST-LEVEL (template + core pin)

Core = conclusion of HOL `yapex_sup_flat_list` (`lp_ineqs_proofs2-compiled.hl:572`)
at the row's atoms (`2.75(y4 d - √8) ≤ y5 d + y6 d + y5 d₂ + y6 d₂ - 7.99`
with `d₂ = inverse (f (e (f d)))` at graph level
`prevDart (oppDart (nextDart d))`).  The list-level statement and the
`e_list`/`f_list_ext` dictionary are not ported. -/

/-- HOL `yapex_sup_flat_list` conclusion at the row's atoms. -/
def YapexSupFlatListCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (2.75 : ℝ) * (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) - sqrt8) ≤
    y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y6Fan (ctx.g (dk ctx.gdata 3 i))
    + y5Fan ctx.V ctx.E
        (ctx.g (ctx.gdata.prevDart
          (GraphData.oppDart (ctx.gdata.nextDart (dk ctx.gdata 3 i)))))
    + y6Fan
        (ctx.g (ctx.gdata.prevDart
          (GraphData.oppDart (ctx.gdata.nextDart (dk ctx.gdata 3 i))))) - 7.99

/-- **`yapex_sup_flat` template**: the list statement's conclusion implies the
row. -/
theorem mSatRX_yapex_sup_flat_of_core (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hcore : YapexSupFlatListCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .yapex_sup_flat i) := by
  let _ := hi
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  unfold YapexSupFlatListCore at hcore
  rw [hs8] at hcore
  unpack_row
  norm_num
  linarith


end Kepler.Text.LP.GeoCore.ModelX.Debt
end

/-! ### Section: `LpModelSatXGapDict` -/
section
namespace Kepler.Text.LP.GeoCore.ModelX.GapDict

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Assembly
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.ModelX.Debt

/-! ## §1 `e_list` / `oppDart` transport through `g` -/

/-- `e_list`/`oppDart` transport: `g (oppDart d) = (g d).2, (g d).1`
(pointwise form of the list edge-reversal map). -/
theorem g_oppDart (ctx : LpGeoCtx) (d : Nat × Nat) :
    ctx.g (GraphData.oppDart d) = ((ctx.g d).2, (ctx.g d).1) := by
  unfold GraphData.oppDart
  rw [ctx.hgdec, ctx.hgdec]

/-- `oppDart` preserves the good-list dart set (`GoodList` swap field). -/
theorem oppDart_mem (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    GraphData.oppDart d ∈ listOfDarts ctx.L :=
  ctx.hL.2.2 d hd

/-- `nextDart` preserves the good-list dart set. -/
theorem nextDart_mem (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    ctx.gdata.nextDart d ∈ listOfDarts ctx.L := by
  have h : ctx.gdata.nextDart d = fList ctx.L d :=
    graphData_nextDart_eq_fList hd
  rw [h]
  exact fList_mem_darts ctx.hL.1 hd

/-! ## §2 The two `d2` dictionaries -/

/-- **`crossdiag` dictionary**: `g (nextDart (oppDart d)) = f (e (g d))`
(HOL `crossdiag_fan`'s `d2 = f_fan_pair_ext (e_fan_pair_ext d)`,
`lp_ineqs_proofs2-compiled.hl:1209`; list side `f_list_ext ∘ e_list`). -/
theorem crossdiag_d2 (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    ctx.g (ctx.gdata.nextDart (GraphData.oppDart d))
      = fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g d)) := by
  rw [ctx.g_nextDart (oppDart_mem ctx hd), g_oppDart]
  have hgd1 : ctx.g d ∈ dart1OfFan ctx.V ctx.E := ctx.g_mem_dart1 hd
  have hE : eFanPairExt ctx.V ctx.E (ctx.g d) = ((ctx.g d).2, (ctx.g d).1) := by
    unfold eFanPairExt eFanPair
    rw [ite_eq_left hgd1]
  rw [hE]

/-- **`yapex_sup_flat` dictionary**:
`g (prevDart (oppDart (nextDart d)))
= f⁻¹ (e (f (g d)))` (HOL `yapex_sup_flat_fan`'s
`d2 = inverse (f_fan_pair_ext) (e_fan_pair_ext (f_fan_pair_ext d))`,
`lp_ineqs_proofs2-compiled.hl:507`; list side
`inverse ∘ f_list_ext ∘ e_list ∘ f_list_ext`). -/
theorem yapex_d2 (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    ctx.g (ctx.gdata.prevDart (GraphData.oppDart (ctx.gdata.nextDart d)))
      = Function.invFun (fFanPairExt 0 ctx.V ctx.E)
          (eFanPairExt ctx.V ctx.E
            (fFanPairExt 0 ctx.V ctx.E (ctx.g d))) := by
  have hnm : ctx.gdata.nextDart d ∈ listOfDarts ctx.L := nextDart_mem ctx hd
  have hom : GraphData.oppDart (ctx.gdata.nextDart d) ∈ listOfDarts ctx.L :=
    oppDart_mem ctx hnm
  rw [ctx.g_prevDart hom, g_oppDart, ctx.g_nextDart hd]
  have hfd1 : fFanPairExt 0 ctx.V ctx.E (ctx.g d) ∈ dart1OfFan ctx.V ctx.E :=
    yk_fd_in ctx.hfan (ctx.g_mem_dart1 hd)
  have hE : eFanPairExt ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g d))
      = ((fFanPairExt 0 ctx.V ctx.E (ctx.g d)).2,
          (fFanPairExt 0 ctx.V ctx.E (ctx.g d)).1) := by
    unfold eFanPairExt eFanPair
    rw [ite_eq_left hfd1]
  rw [hE]

/-! ## §3 The fan-level cores (the true remaining statements) -/

/-- **`crossdiag` fan core** — the conclusion of HOL `crossdiag_fan`
(`lp_ineqs_proofs2-compiled.hl:1209`) at the geometric fan darts
`d = g (dk 3 i)`, `d2 = f (e d)`, `d' = f⁻¹ d`. -/
def CrossdiagFanCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (1.903 : ℝ) ≤
    azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
    + azimDart ctx.V ctx.E
        (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))
    - 0.4 * (y1Fan (ctx.g (dk ctx.gdata 3 i)) - 2)
    + 0.49688 *
        (y2Fan (fFanPairExt 0 ctx.V ctx.E
            (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))
          + y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
          + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
          + y6Fan (fFanPairExt 0 ctx.V ctx.E
              (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))) - 8)
    - (y4Fan ctx.V ctx.E
        (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
          (ctx.g (dk ctx.gdata 3 i))) - sqrt8)

/-- **`yapex_sup_flat` fan core** — the conclusion of HOL
`yapex_sup_flat_fan` (`lp_ineqs_proofs2-compiled.hl:507`) at the geometric
fan darts `d = g (dk 3 i)`, `d2 = f⁻¹ (e (f d))`. -/
def YapexFanCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (2.75 : ℝ) * (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) - sqrt8) ≤
    y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
    + y6Fan (ctx.g (dk ctx.gdata 3 i))
    + y5Fan ctx.V ctx.E
        (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
          (eFanPairExt ctx.V ctx.E
            (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
    + y6Fan
        (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
          (eFanPairExt ctx.V ctx.E
            (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))) - 7.99

/-! ## §4 The list cores follow from the fan cores (dictionary application) -/

/-- `crossdiag`: the Debt list-core at the row atoms follows from the fan
core.  This is the exact reduction the missing `crossdiag_fan` kit must
discharge. -/
theorem crossdiagListCore_of_fanCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hcore : CrossdiagFanCore ctx i) :
    CrossdiagListCore ctx i := by
  have hd := ctx.dk_mem_darts hi
  unfold CrossdiagFanCore at hcore
  unfold CrossdiagListCore
  rw [crossdiag_d2 ctx hd, ctx.g_prevDart hd]
  exact hcore

/-- `yapex_sup_flat`: the Debt list-core at the row atoms follows from the
fan core.  This is the exact reduction the missing `yapex_sup_flat_fan`
proof must discharge. -/
theorem yapexListCore_of_fanCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hcore : YapexFanCore ctx i) :
    YapexSupFlatListCore ctx i := by
  have hd := ctx.dk_mem_darts hi
  unfold YapexFanCore at hcore
  unfold YapexSupFlatListCore
  rw [← yapex_d2 ctx hd] at hcore
  exact hcore

/-! ## §5 Row supplies on the fan cores -/

/-- **`crossdiag` row supply** on the fan core (consumes the landed Debt row
template; the only missing input is HOL `crossdiag_fan`). -/
theorem mSatRX_crossdiag_of_fanCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hcore : CrossdiagFanCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .crossdiag i) :=
  mSatRX_crossdiag_of_core ctx hi (crossdiagListCore_of_fanCore ctx hi hcore)

/-- **`yapex_sup_flat` row supply** on the fan core (consumes the landed Debt
row template; the only missing input is HOL `yapex_sup_flat_fan`, whose
real-analysis core is the IVT chain cited in the module header). -/
theorem mSatRX_yapex_of_fanCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hcore : YapexFanCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .yapex_sup_flat i) :=
  mSatRX_yapex_sup_flat_of_core ctx hi (yapexListCore_of_fanCore ctx hi hcore)


end Kepler.Text.LP.GeoCore.ModelX.GapDict
end

/-! ### Section: `LpModelSatXPerimZ` -/
section
namespace Kepler.Text.LP.GeoCore.ModelX.PerimZ

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.Quad

/-! ## §1 The numeric core (AM-GM + `4 + √20` slack) -/

/-- **Numeric core**: four edges in `[2, 2.52]` with perimeter `≤ 8.472`
have `y6*y8 + y9*y5 < 9` (sharp: the box maximum is `8.9997`). -/
theorem perimZ_numeric_core {y5 y6 y8 y9 : ℝ}
    (h5a : (2 : ℝ) ≤ y5) (h5b : y5 ≤ 2.52)
    (h6a : (2 : ℝ) ≤ y6) (h6b : y6 ≤ 2.52)
    (h8a : (2 : ℝ) ≤ y8) (h8b : y8 ≤ 2.52)
    (h9a : (2 : ℝ) ≤ y9) (h9b : y9 ≤ 2.52)
    (hs : y5 + y6 + y8 + y9 ≤ (8.472 : ℝ)) :
    y6 * y8 + y9 * y5 < (9 : ℝ) := by
  let _ := h5b
  let _ := h6b
  let _ := h8b
  let _ := h9b
  set U := y6 + y8
  set V := y9 + y5
  have hUV_lo : (4 : ℝ) ≤ U + V - 4 := by linarith
  have hUV_hi : U + V - 4 ≤ (4.472 : ℝ) := by linarith
  have hsq_uv : (U + V - 4) ^ 2 ≤ (4.472 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith) hUV_hi
  have hprod_uv : 0 ≤ (U - 4) * (V - 4) := mul_nonneg (by linarith) (by linarith)
  have hsq1 : 0 ≤ (y6 - y8) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (y9 - y5) ^ 2 := sq_nonneg _
  have hid : 4 * (y6 * y8 + y9 * y5) =
      (U + V - 4) ^ 2 + 16 - 2 * ((U - 4) * (V - 4)) - (y6 - y8) ^ 2 - (y9 - y5) ^ 2 := by
    simp only [U, V]; ring
  linarith

/-! ## §2 The quad-vertex dictionary at a 4-dart -/

/-- **`perimZ` true supply**: the two diagonal guards (`3 ≤ y4'(d)`,
`3 ≤ y4'(f d)`, the HOL `perimZ_std` hypotheses) imply the model row at the
geometric point.  Proof: Ptolemy on the four quad vertices `d.1, d.2, u, w'`
plus the standard edge bounds and the numeric core (no `LEMMA_5691615370`). -/
theorem mSatRX_perimZ_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata .perimZ)
    (hy4 : (3 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
    (hy4f : (3 : ℝ) ≤ y4pFan ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata .perimZ i) := by
  set d : V3 × V3 := ctx.g (dk ctx.gdata 4 i) with hd
  have hd3 : d ∈ dartsK 4 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := by
    rw [hd]; exact ctx.g_dk_mem_dartsK hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := dartsTl_mem hd3.1
  have h4 : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face d).ncard = 4 := hd3.2
  set u : V3 := inverse1SigmaFan 0 ctx.V ctx.E d.2 d.1 with hu
  set w' : V3 := inverse1SigmaFan 0 ctx.V ctx.E u d.2 with hw'
  obtain ⟨hFace, hwu1, huw'1, hw'v1, hσvw, hσw'v, hf1, hf2, hf3, hf4⟩ :=
    fan4_cycle (v := d.1) (w := d.2) ctx.hfan hd1 h4
  rw [← hu] at hwu1 hf1
  rw [← hw'] at hσvw hw'v1 hf4
  rw [← hw', ← hu] at hFace huw'1 hσw'v hf2 hf3
  -- inv f d = (w', d.1)
  have hinv : Function.invFun (fFanPairExt 0 ctx.V ctx.E) d = (w', d.1) := by
    rw [yk_invFunFFanPairExt_apply ctx.hfan d, ite_eq_left hd1, hσvw]
  -- σ_w u = d.1
  have hσwu : sigmaFan 0 ctx.V ctx.E d.2 u = d.1 := by
    have h := (INVERSE1_SIGMA_FAN ctx.hfan).2.1 d.1 (by
      rw [Set.pair_comm]; exact hd1)
    rwa [← hu] at h
  -- inv f (f d) = d
  have hinvfd : Function.invFun (fFanPairExt 0 ctx.V ctx.E) (d.2, u) = d := by
    rw [yk_invFunFFanPairExt_apply ctx.hfan (d.2, u), ite_eq_left hwu1, hσwu]
  -- y-identities
  have e1 : y5Fan ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d)
      = y8Fan ctx.V ctx.E d := rfl
  have e2 : y6Fan (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d)
      = y5Fan ctx.V ctx.E d := rfl
  have e3 : y5Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E d) = y6Fan d := by
    show dist (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
        (fFanPairExt 0 ctx.V ctx.E d)).1
      (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
        (fFanPairExt 0 ctx.V ctx.E d)).2 = dist d.1 d.2
    rw [hf1, hinvfd]
  have e4 : y6Fan (fFanPairExt 0 ctx.V ctx.E d) = y9Fan ctx.V ctx.E d := rfl
  -- diagonal / edge identities via ys_eq_alt
  have hy4d : y4pFan ctx.V ctx.E d = dist d.2 w' := by
    have h := (ys_eq_alt ctx.hfan hd1).2.2.2.1
    rw [hσvw] at h
    exact h
  have hy4fd : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E d) = dist u d.1 := by
    rw [hf1]
    have h := (ys_eq_alt ctx.hfan hwu1).2.2.2.1
    rw [hσwu] at h
    exact h
  have hy6 : y6Fan d = dist d.1 d.2 := rfl
  have hy5 : y5Fan ctx.V ctx.E d = dist d.1 w' := by
    have h := (ys_eq_alt ctx.hfan hd1).2.2.2.2.1
    rw [hσvw] at h
    exact h
  have hy8 : y8Fan ctx.V ctx.E d = dist w' u := by
    show y5Fan ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d) = dist w' u
    rw [hinv]
    have h := (ys_eq_alt ctx.hfan hw'v1).2.2.2.2.1
    rw [hσw'v] at h
    exact h
  have hy9 : y9Fan ctx.V ctx.E d = dist d.2 u := by
    show dist (fFanPairExt 0 ctx.V ctx.E d).1 (fFanPairExt 0 ctx.V ctx.E d).2 = dist d.2 u
    rw [hf1]
  have hy94 : y9Fan ctx.V ctx.E d = y4Fan ctx.V ctx.E d := rfl
  have hy85 : y8Fan ctx.V ctx.E d = y5Fan ctx.V ctx.E (w', d.1) := by
    show y5Fan ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d)
      = y5Fan ctx.V ctx.E (w', d.1)
    rw [hinv]
  -- perimeter bound at the fan darts
  have hP : (8.472 : ℝ) ≤
      y5Fan ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d)
      + y6Fan (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d)
      + y5Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E d)
      + y6Fan (fFanPairExt 0 ctx.V ctx.E d) := by
    by_contra hlt
    push Not at hlt
    rw [e1, e2, e3, e4] at hlt
    have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
    have hb8 : (2 : ℝ) ≤ y8Fan ctx.V ctx.E d ∧ y8Fan ctx.V ctx.E d ≤ 2.52 := by
      constructor
      · rw [hy85]; exact y5_lo ctx.hfan ctx.hlpfan.2.2.2.2 hw'v1
      · rw [hy85]; have := y5_hi_std2 ctx.hfan hE hw'v1; linarith
    have hb5 : (2 : ℝ) ≤ y5Fan ctx.V ctx.E d ∧ y5Fan ctx.V ctx.E d ≤ 2.52 := by
      constructor
      · exact y5_lo ctx.hfan ctx.hlpfan.2.2.2.2 hd1
      · have := y5_hi_std2 ctx.hfan hE hd1; linarith
    have hb6 : (2 : ℝ) ≤ y6Fan d ∧ y6Fan d ≤ 2.52 := by
      constructor
      · exact y6_lo ctx.hfan ctx.hlpfan.2.2.2.2 hd1
      · have := y6_hi_std2 hE hd1; linarith
    have hb9 : (2 : ℝ) ≤ y9Fan ctx.V ctx.E d ∧ y9Fan ctx.V ctx.E d ≤ 2.52 := by
      constructor
      · rw [hy94]; exact y4_lo ctx.hfan ctx.hlpfan.2.2.2.2 hd1
      · rw [hy94]; have := y4_hi_std2 ctx.hfan hE hd1; linarith
    have hnum : y6Fan d * y8Fan ctx.V ctx.E d + y9Fan ctx.V ctx.E d * y5Fan ctx.V ctx.E d < (9 : ℝ) :=
      perimZ_numeric_core hb5.1 hb5.2 hb6.1 hb6.2 hb8.1 hb8.2 hb9.1 hb9.2
        (show y5Fan ctx.V ctx.E d + y6Fan d + y8Fan ctx.V ctx.E d
          + y9Fan ctx.V ctx.E d ≤ (8.472 : ℝ) from by linarith)
    -- Ptolemy on d.1, d.2, u, w'
    have hpt := @EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist V3 V3 _ _ _ _
      d.1 d.2 u w'
    rw [dist_comm d.1 u, dist_comm u w',
      ← hy4fd, ← hy4d, ← hy6, ← hy8, ← hy9, ← hy5] at hpt
    -- the two diagonals are ≥ 3
    have hguard : (9 : ℝ) ≤ y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E d)
        * y4pFan ctx.V ctx.E d :=
      (by norm_num : (9 : ℝ) = 3 * 3) ▸ mul_le_mul hy4f hy4 (by norm_num) (by linarith)
    linarith
  -- row
  have hdL := ctx.dk_mem_darts hi
  unpack_row
  rw [ctx.g_prevDart hdL, ctx.g_nextDart hdL]
  norm_num
  linarith


end Kepler.Text.LP.GeoCore.ModelX.PerimZ
end
