/-
Kepler.Nli.Engines.RestCompact.NegCtlFlat56 — Pure-Kernel Negative Controls & Real Bridged
End-to-End Pilot for `RestCompact.Flat56Core` (`flat56`).

Contents:
1. **1 Positive Control + 6 Pure-Kernel Negative Controls** (`= false := by decide +kernel`):
   - `posctl_restFlat56_dualChol_valid`: genuine `SH_D1_M0_MSSSSS` `dualChol` leaf -> `true`.
   - `negctl_restFlat56_dualChol_zero_lam`: zeroing `lam` on genuine `dualChol` leaf -> `false`.
   - `negctl_restFlat56_dualChol_tampered_vlo`: direct `verifyDualCholWitness56` rejects negative `v.lo` -> `false`.
   - `negctl_restFlat56_bad_sqrt_bracket`: corrupting `s0` sqrt bracket (`×2`) on `cosDih` leaf -> `false`.
   - `negctl_restFlat56_unsplit_root_and_bad_cut`: unsplit root `k2t` & out-of-range `bisect` cut -> `false`.
   - `negctl_restFlat56_bad_corner_and_ord_guard`: non-pruned `.corner .rad2Gt2`, disallowed guard, & invalid `.ord` -> `false`.
   - `negctl_restFlat56_oob_disj_and_bad_v4`: out-of-range `.disj 1` & non-symmetric `.v4Split` -> `false`.
2. **Real End-to-End Bridged Pilot Theorem** via `checkRestTreeFlat56` + `restSpec_tree_sound_flat56`:
   - `pilot_restFlat56_dihY_lt_23_m1`: proves `dihY y1 y2 y3 y4 y5 y6 < 2.3` on the exact `m1`
     domain of `nliRestBIXPCGW7274157868a` (`7` leaves, 0-`atan`, `V4`, True Standard Three!).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Engines.RestCompact.Flat56Bridge

namespace Kepler.Nli.Engines.RestCompact.NegCtlFlat56

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.LpCompact (FlatJet6 mkFlatBox56 mkConstFlat6 verifyDualCholWitness56
  cholSL56 pS56 vec6Nat)
open Kepler.Nli.Engines.RestCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-! ## 1. Positive Control & Six Pure-Kernel Negative Controls (`by decide +kernel`) -/

private def negD1Cfg : RestFormulaCfg :=
  ⟨⟨(1 : Int), 0⟩, vec6 false true true true true true, ⟨(0 : Int), 0⟩, ⟨(0 : Int), 0⟩, false⟩

private def negD1Dag : Nat → List QR → List (NNode 6) :=
  mkRestDerivNodes ⟨0, by decide⟩ negD1Cfg

private def negDualLeafBox : CBox6 :=
  ⟨vec6 ⟨(12927 : Int), 4999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(6627 : Int), 2499⟩ ⟨(52897 : Int), 24999⟩ ⟨(52897 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(52897 : Int), 24999⟩ ⟨(52897 : Int), 24999⟩⟩

/-- Positive Control: genuine `SH_D1_M0_MSSSSS` `dualChol` leaf passes under `checkRestTreeFlat56`. -/
theorem posctl_restFlat56_dualChol_valid :
    checkRestTreeFlat56 [negD1Dag] [] [] .v4 negDualLeafBox
      (.dualChol 0 [] (vec6Nat 217414 47909 47909 0 47758 47758)) = true := by
  decide +kernel

/-- Negative Control 1: zeroing `dualChol` shift `lam` (`0,0,0,0,0,0`) -> `false`. -/
theorem negctl_restFlat56_dualChol_zero_lam :
    checkRestTreeFlat56 [negD1Dag] [] [] .v4 negDualLeafBox
      (.dualChol 0 [] (vec6Nat 0 0 0 0 0 0)) = false := by
  decide +kernel

/-- Negative Control 2: direct `verifyDualCholWitness56` rejects tampered negative `root.v.lo` -> `false`. -/
private def negTamperedJet : FlatJet6 :=
  { (mkConstFlat6 ⟨-1, 1⟩) with isConst := false }

theorem negctl_restFlat56_dualChol_tampered_vlo :
    verifyDualCholWitness56 (mkFlatBox56 negDualLeafBox) negTamperedJet
      (vec6Nat 1024 1024 1024 1024 1024 1024)
      (fun i j => if i == j then cholSL56 else 0) (fun _ => pS56) (fun _ => 0) = false := by
  decide +kernel

/-- Negative Control 3: corrupting `s0` sqrt bracket (`×2`) on a `cosDih` leaf -> `false`. -/
private def pilotCosThr : QR := ⟨(-3331380106399 : Int), 4999999999999⟩

private def pilotCosDag : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => mkCosDihCmpNodes pilotCosThr false sqrts

private def negCosLeafBox : CBox6 :=
  ⟨vec6 ⟨(4927 : Int), 1999⟩ ⟨(27897 : Int), 12499⟩ ⟨(27897 : Int), 12499⟩ ⟨(22627417 : Int), 7999999⟩ ⟨(27897 : Int), 12499⟩ ⟨(27897 : Int), 12499⟩,
   vec6 ⟨(63 : Int), 24⟩ ⟨(15397 : Int), 6249⟩ ⟨(15397 : Int), 6249⟩ ⟨(22627417 : Int), 7999999⟩ ⟨(15397 : Int), 6249⟩ ⟨(15397 : Int), 6249⟩⟩

private def negBadSqrts : List QR :=
  [⟨(98328034750134 : Int), 499999999999⟩, ⟨(19665606950027 : Int), 199999999999⟩,
   ⟨(78190291221839 : Int), 999999999999⟩, ⟨(57495832880069 : Int), 499999999999⟩]

theorem negctl_restFlat56_bad_sqrt_bracket :
    checkRestTreeFlat56 [pilotCosDag] [] [] .v4 negCosLeafBox (.k2t 0 negBadSqrts) = false := by
  decide +kernel

/-- Negative Control 4: unsplit root `k2t` & out-of-range `bisect` cut -> `false`. -/
private def negUnsplitRootBox : CBox6 :=
  ⟨vec6 ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(6627 : Int), 2499⟩ ⟨(15397 : Int), 6249⟩ ⟨(15397 : Int), 6249⟩ ⟨(15397 : Int), 6249⟩ ⟨(15397 : Int), 6249⟩ ⟨(15397 : Int), 6249⟩⟩

theorem negctl_restFlat56_unsplit_root_and_bad_cut :
    (checkRestTreeFlat56 [negD1Dag] [] [] .v4 negUnsplitRootBox (.k2t 0 []) ||
     checkRestTreeFlat56 [negD1Dag] [] [] .v4 negDualLeafBox
       (.bisect 0 ⟨(3 : Int), 0⟩
         (.dualChol 0 [] (vec6Nat 217414 47909 47909 0 47758 47758))
         (.dualChol 0 [] (vec6Nat 217414 47909 47909 0 47758 47758)))) = false := by
  decide +kernel

/-- Negative Control 5: non-pruned `.corner .rad2Gt2`, disallowed corner guard, & invalid `.ord` -> `false`. -/
theorem negctl_restFlat56_bad_corner_and_ord_guard :
    (checkRestTreeFlat56 [negD1Dag] [.rad2Gt2] [] .id negDualLeafBox (.corner .rad2Gt2) ||
     checkRestTreeFlat56 [negD1Dag] [] [] .id negDualLeafBox (.corner .rad2Gt2) ||
     checkRestTreeFlat56 [negD1Dag] [] [(0, 1)] .id negDualLeafBox (.ord 0 1) ||
     checkRestTreeFlat56 [negD1Dag] [] [] .id negDualLeafBox (.ord 1 0)) = false := by
  decide +kernel

/-- Negative Control 6: out-of-range `.disj 1` index & non-symmetric `.v4Split` -> `false`. -/
private def negAsymBox : CBox6 :=
  ⟨vec6 ⟨(12927 : Int), 4999⟩ ⟨(2 : Int), 0⟩ ⟨(21 : Int), 9⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(6627 : Int), 2499⟩ ⟨(52897 : Int), 24999⟩ ⟨(52897 : Int), 24999⟩ ⟨(2 : Int), 0⟩ ⟨(52897 : Int), 24999⟩ ⟨(52897 : Int), 24999⟩⟩

theorem negctl_restFlat56_oob_disj_and_bad_v4 :
    (checkRestTreeFlat56 [negD1Dag] [] [] .v4 negDualLeafBox
       (.disj 1 (.dualChol 0 [] (vec6Nat 217414 47909 47909 0 47758 47758))) ||
     checkRestTreeFlat56 [negD1Dag] [] [] .v4 negAsymBox
       (.v4Split (.k2t 0 []) (.k2t 0 []) (.k2t 0 []) (.k2t 0 []) (.k2t 0 []) (.k2t 0 []) (.k2t 0 []))) = false := by
  decide +kernel

/-! ## 2. Real End-to-End Bridged Pilot (`nliRestBIXPCGW7274157868a` `m1`: `dihY < 2.3`, `Flat56`) -/

private def pilotM1Box : CBox6 :=
  ⟨vec6 ⟨(4927 : Int), 1999⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(6627 : Int), 2499⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(63 : Int), 24⟩ ⟨(15397 : Int), 6249⟩ ⟨(15397 : Int), 6249⟩ ⟨(22627417 : Int), 7999999⟩ ⟨(15397 : Int), 6249⟩ ⟨(15397 : Int), 6249⟩⟩

private def pilotM1Tree : RestTree :=
  .v4Split
    (.monoPin 1 false 0 [⟨(36318402513569 : Int), 499999999999⟩, ⟨(72636805027139 : Int), 999999999999⟩, ⟨(6808464706389 : Int), 124999999999⟩, ⟨(21773663309977 : Int), 249999999999⟩]
      (.monoPin 2 false 0 [⟨(34746890418483 : Int), 499999999999⟩, ⟨(69493780836967 : Int), 999999999999⟩, ⟨(57459039132233 : Int), 999999999999⟩, ⟨(79732239226257 : Int), 999999999999⟩]
        (.monoPin 3 true 0 [⟨(16621689146473 : Int), 249999999999⟩, ⟨(66486756585893 : Int), 999999999999⟩, ⟨(59150298498393 : Int), 999999999999⟩, ⟨(14618098084463 : Int), 199999999999⟩]
          (.k2t 0 [⟨(16621689146473 : Int), 249999999999⟩, ⟨(66486756585893 : Int), 999999999999⟩, ⟨(59150298498393 : Int), 999999999999⟩, ⟨(14618098084463 : Int), 199999999999⟩]))))
    (.monoPin 3 true 0 [⟨(4893969450173 : Int), 62499999999⟩, ⟨(78303511202769 : Int), 999999999999⟩, ⟨(11942796832529 : Int), 199999999999⟩, ⟨(18651669982913 : Int), 199999999999⟩]
      (.k2t 0 [⟨(4893969450173 : Int), 62499999999⟩, ⟨(78303511202769 : Int), 999999999999⟩, ⟨(11942796832529 : Int), 199999999999⟩, ⟨(18651669982913 : Int), 199999999999⟩]))
    (.monoPin 3 true 0 [⟨(84412301234769 : Int), 999999999999⟩, ⟨(8441230123477 : Int), 99999999999⟩, ⟨(65414896820619 : Int), 999999999999⟩, ⟨(49929361285337 : Int), 499999999999⟩]
      (.k2t 0 [⟨(84412301234769 : Int), 999999999999⟩, ⟨(8441230123477 : Int), 99999999999⟩, ⟨(65414896820619 : Int), 999999999999⟩, ⟨(49929361285337 : Int), 499999999999⟩]))
    (.monoPin 3 true 0 [⟨(84412301234769 : Int), 999999999999⟩, ⟨(8441230123477 : Int), 99999999999⟩, ⟨(32707188025473 : Int), 499999999999⟩, ⟨(24964765927909 : Int), 249999999999⟩]
      (.k2t 0 [⟨(84412301234769 : Int), 999999999999⟩, ⟨(8441230123477 : Int), 99999999999⟩, ⟨(32707188025473 : Int), 499999999999⟩, ⟨(24964765927909 : Int), 249999999999⟩]))
    (.monoPin 3 true 0 [⟨(42255870269251 : Int), 499999999999⟩, ⟨(84511740538503 : Int), 999999999999⟩, ⟨(1633548253027 : Int), 24999999999⟩, ⟨(50037237997681 : Int), 499999999999⟩]
      (.k2t 0 [⟨(42255870269251 : Int), 499999999999⟩, ⟨(84511740538503 : Int), 999999999999⟩, ⟨(1633548253027 : Int), 24999999999⟩, ⟨(50037237997681 : Int), 499999999999⟩]))
    (.monoPin 3 true 0 [⟨(91104860952373 : Int), 999999999999⟩, ⟨(45552430476187 : Int), 499999999999⟩, ⟨(71535726242783 : Int), 999999999999⟩, ⟨(107157973334793 : Int), 999999999999⟩]
      (.k2t 0 [⟨(91104860952373 : Int), 999999999999⟩, ⟨(45552430476187 : Int), 499999999999⟩, ⟨(71535726242783 : Int), 999999999999⟩, ⟨(107157973334793 : Int), 999999999999⟩]))
    (.monoPin 3 true 0 [⟨(49164017375067 : Int), 499999999999⟩, ⟨(19665606950027 : Int), 199999999999⟩, ⟨(78190291221839 : Int), 999999999999⟩, ⟨(57495832880069 : Int), 499999999999⟩]
      (.k2t 0 [⟨(49164017375067 : Int), 499999999999⟩, ⟨(19665606950027 : Int), 199999999999⟩, ⟨(78190291221839 : Int), 999999999999⟩, ⟨(57495832880069 : Int), 499999999999⟩]))

private theorem pilotM1Tree_ok :
    checkRestTreeFlat56 ([RestDagSpec.cosDih pilotCosThr false].map RestDagSpec.mkFn) [] [] .v4 pilotM1Box pilotM1Tree = true := by
  decide +kernel

private theorem cosDih_v4_inv (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (z : Fin 6 → ℝ) :
    cosDihCmpTarget (qrToQ pilotCosThr : ℝ) false (permAct p z) =
    cosDihCmpTarget (qrToQ pilotCosThr : ℝ) false z := by
  unfold cosDihCmpTarget permAct deltaX4 upsX
  rcases hp with rfl | rfl | rfl <;> simp only [cOxIdx1, cOxIdx2, cOxIdx3, vec6] <;> ring_nf

/-- Real End-to-End `Flat56` Bridged Pilot: on the exact `m1` band of `nliRestBIXPCGW7274157868a`,
`dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < 2.3` unconditionally (True Standard Three). -/
theorem pilot_restFlat56_dihY_lt_23_m1 (x : Fin 6 → ℝ) (hx : (tBox pilotM1Box).mem x) :
    dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < 2.3 := by
  have hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (((tBox pilotM1Box).lo i).toQ : ℝ) := fun i => by
    change (2 : ℝ) ≤ (qrToQ (pilotM1Box.lo i) : ℝ)
    fin_cases i <;> norm_num [pilotM1Box, vec6, qrToQ_def]
  have hhi : ∀ i : Fin 6, (((tBox pilotM1Box).hi i).toQ : ℝ) ≤ 22627417 / 8000000 := fun i => by
    change (qrToQ (pilotM1Box.hi i) : ℝ) ≤ 22627417 / 8000000
    fin_cases i <;> norm_num [pilotM1Box, vec6, qrToQ_def]
  have h0l : (2.4635 : ℝ) ≤ (((tBox pilotM1Box).lo 0).toQ : ℝ) := by
    change (2.4635 : ℝ) ≤ (qrToQ (pilotM1Box.lo 0) : ℝ)
    norm_num [pilotM1Box, vec6, qrToQ_def]
  have h0h : (((tBox pilotM1Box).hi 0).toQ : ℝ) ≤ 2.6508 := by
    change (qrToQ (pilotM1Box.hi 0) : ℝ) ≤ 2.6508
    norm_num [pilotM1Box, vec6, qrToQ_def]
  have hsym_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ z, RestTreeGoal ([RestDagSpec.cosDih pilotCosThr false].map RestDagSpec.target) [] [] (permAct p z) →
        RestTreeGoal ([RestDagSpec.cosDih pilotCosThr false].map RestDagSpec.target) [] [] z := by
    intro p hp z hz
    rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF; subst hF
      refine Or.inl ⟨RestDagSpec.target (.cosDih pilotCosThr false), by simp, ?_⟩
      change 0 < cosDihCmpTarget (qrToQ pilotCosThr : ℝ) false z
      rw [← cosDih_v4_inv p hp z]; exact hFp
    · cases hc
    · cases ho
  have hgoal := restSpec_tree_sound_flat56 [.cosDih pilotCosThr false] [] [] .v4 pilotM1Box pilotM1Tree
    pilotM1Tree_ok (fun h => absurd rfl h)
    (fun y hy i => by have := (hy i).1; have := hlo i; linarith)
    (fun y hy => dX_box_pos_wide8001 (le_trans h0l (hy 0).1) (le_trans (hy 0).2 h0h)
      (fun i => ⟨le_trans (hlo i) (hy i).1, le_trans (hy i).2 (hhi i)⟩))
    (fun s hs => by simp at hs; subst hs; trivial)
    ⟨hsym_p cOxIdx1 (Or.inl rfl), hsym_p cOxIdx2 (Or.inr (Or.inl rfl)), hsym_p cOxIdx3 (Or.inr (Or.inr rfl))⟩
    x hx (fun h => absurd rfl h)
  rcases hgoal with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF; subst hF
    have h0pos : 0 < x 0 := by have := (hx 0).1; linarith
    have hdel : 0 < deltaXY x := dX_box_pos_wide8001 (le_trans h0l (hx 0).1) (le_trans (hx 0).2 h0h)
      (fun i => ⟨le_trans (hlo i) (hx i).1, le_trans (hx i).2 (hhi i)⟩)
    have h48 : ∀ i : Fin 6, (4 : ℝ) ≤ x i * x i ∧ x i * x i ≤ 8.001 := fun i => by
      have h1 : (2 : ℝ) ≤ x i := le_trans (hlo i) (hx i).1
      have h2 : x i ≤ 22627417 / 8000000 := le_trans (hx i).2 (hhi i)
      exact ⟨by nlinarith, by nlinarith⟩
    have hu1 : 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
      unfold upsX; nlinarith [(h48 0).1, (h48 0).2, (h48 1).1, (h48 1).2, (h48 5).1, (h48 5).2]
    have hu2 : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by
      unfold upsX; nlinarith [(h48 0).1, (h48 0).2, (h48 2).1, (h48 2).2, (h48 4).1, (h48 4).2]
    exact dihY_lt_23_of_cosDih_pos h0pos hdel hu1 hu2 hFp
  · cases hc
  · cases ho

end Kepler.Nli.Engines.RestCompact.NegCtlFlat56
