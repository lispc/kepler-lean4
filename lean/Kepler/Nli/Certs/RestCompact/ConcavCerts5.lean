/-
Kepler.Nli.RestCompact.ConcavCerts5 — IYOUOBF rHH, rHHL + corner closures.

Zero-Mathlib pure-`Nat` `AA1` explicit `SplitTree` certificate shard (zero wasted internal evals).
Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.ConcavAA1Core

@[expose] public section

namespace Kepler.Nli.RestCompact.ConcavCerts5

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6)
open Kepler.Nli.RestCompact.ConcavAA1

set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 0

def qG1 : QR := ⟨1, 0⟩
def q0 : QR := ⟨0, 0⟩
def ribLm : Fin 6 → Bool := vec6 true true true true true true
def ribCfg : ConcavAA1Cfg := packConcavAA1Cfg qG1 ribLm q0 q0
def iyoLm : Fin 6 → Bool := vec6 false true true true true true
def iyoCfg : ConcavAA1Cfg := packConcavAA1Cfg qG1 iyoLm q0 q0

noncomputable def iyo_rHH_t : SplitTree := (.node 5 ⟨27897, 12499⟩ (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨102897, 49999⟩ (.node 5 ⟨102897, 49999⟩ (.node 2 ⟨411763, 199999⟩ (.node 1 ⟨202897, 99999⟩ (.node 5 ⟨202897, 99999⟩ .leaf .leaf) .leaf) .leaf) .leaf) (.node 5 ⟨102897, 49999⟩ (.node 2 ⟨411763, 199999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨102897, 49999⟩ (.node 5 ⟨102897, 49999⟩ .leaf .leaf) .leaf)) (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨102897, 49999⟩ .leaf .leaf) .leaf)) (.node 5 ⟨52897, 24999⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨102897, 49999⟩ .leaf .leaf) .leaf) .leaf) (.node 5 ⟨52897, 24999⟩ .leaf .leaf))) (.node 2 ⟨211663, 99999⟩ (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨108691, 49999⟩ .leaf .leaf) .leaf) .leaf) (.node 5 ⟨52897, 24999⟩ .leaf .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ .leaf .leaf) .leaf))) (.node 4 ⟨52897, 24999⟩ (.node 2 ⟨234789, 99999⟩ (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩ (.node 5 ⟨52897, 24999⟩ .leaf .leaf) .leaf)) (.node 2 ⟨234789, 99999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩ .leaf .leaf)))) (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ (.node 2 ⟨211663, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)) (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)))) (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ (.node 5 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf) (.node 1 ⟨102897, 49999⟩ .leaf .leaf)) (.node 2 ⟨211663, 99999⟩ .leaf .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf) .leaf)) (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨234789, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨234789, 99999⟩ .leaf .leaf) .leaf))) (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) (.node 1 ⟨58691, 24999⟩ .leaf .leaf)) (.node 4 ⟨58691, 24999⟩ .leaf .leaf)))) (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ (.node 5 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 2 ⟨211663, 99999⟩ .leaf .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨234789, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩ .leaf .leaf))) (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 4 ⟨52897, 24999⟩ .leaf .leaf))) (.node 1 ⟨27897, 12499⟩ (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨211663, 99999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩ .leaf .leaf)) (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) (.node 1 ⟨52897, 24999⟩ .leaf .leaf))) (.node 2 ⟨111613, 49999⟩ (.node 4 ⟨58691, 24999⟩ .leaf .leaf) .leaf))))
theorem iyo_rHH : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 2 i)) (tetPerm 2 0) iyo_rHH_t ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 105 leaves
noncomputable def iyo_rHHL_t : SplitTree := (.node 2 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 2 ⟨102897, 49999⟩ (.node 4 ⟨411763, 199999⟩ (.node 1 ⟨202897, 99999⟩ .leaf .leaf) .leaf) .leaf) .leaf) (.node 1 ⟨102897, 49999⟩ .leaf .leaf)) (.node 2 ⟨52897, 24999⟩ .leaf .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ .leaf .leaf) .leaf) .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨234789, 99999⟩ (.node 2 ⟨52897, 24999⟩ .leaf .leaf) .leaf) .leaf)) (.node 4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩ (.node 1 ⟨58691, 24999⟩ .leaf .leaf) .leaf) .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩ (.node 1 ⟨52897, 24999⟩ (.node 2 ⟨58691, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨52897, 24999⟩ .leaf .leaf)) (.node 4 ⟨234789, 99999⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨111613, 49999⟩ (.node 4 ⟨211663, 99999⟩ .leaf .leaf) .leaf)))
theorem iyo_rHHL : checkD2Slot1Tree iyoCfg (fun i => iyoLm (tetInv 4 i)) (tetPerm 4 0) iyo_rHHL_t ⟨vec6 ⟨22627417, 7999999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2001, 999⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩⟩ = true := by decide +kernel  -- 32 leaves
theorem iyo_rLLL_cl : checkConcavClose iyoCfg 3 [4, 5, 1] ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
theorem iyo_rLLH_cl : checkConcavClose iyoCfg 4 [4, 5, 1] ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
theorem iyo_rLHL_cl : checkConcavClose iyoCfg 4 [4, 5, 1] ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
theorem iyo_rLHH_cl : checkConcavClose iyoCfg 5 [4, 5, 1] ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
theorem iyo_rHLLL_cl : checkConcavClose iyoCfg 3 [5, 1] ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
theorem iyo_rHLLH_cl : checkConcavClose iyoCfg 1 [5, 1] ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
theorem iyo_rHLH_cl : checkConcavClose iyoCfg 4 [4, 5, 1] ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
theorem iyo_rHHLL_cl : checkConcavClose iyoCfg 6 [5, 1] ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
theorem iyo_rHHLH_cl : checkConcavClose iyoCfg 2 [5, 1] ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
theorem iyo_rHHH_cl : checkConcavClose iyoCfg 4 [4, 5, 1] ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
end Kepler.Nli.RestCompact.ConcavCerts5
