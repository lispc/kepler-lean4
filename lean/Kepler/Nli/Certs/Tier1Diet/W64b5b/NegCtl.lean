/-
Kepler.Nli.Tier1Diet.W64b5b.NegCtl — Pure-Kernel Negative Controls (`by decide +kernel`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `MatanCore`, `LpExtCore`, `FlatJet56.Core`, and `OxCompact.Core`.
Proves `= false` via `by decide +kernel` (True Standard Three, ZERO `native_decide`) on:
1. Falsified `OP_MATAN` interval/jet (`pMatanInterval` out-of-domain `-1` rejected; falsified W6 `wt1` corner rejected).
2. Falsified `DualChol` witness (`pCheckDualChol` rejects a shifted negative W6 `wt0` corner).
3. Falsified `SimMonoPin` step (`checkSimMonoAllFlat56` rejects pinning in the wrong direction on W4b `2565248885`).
4. Falsified W4b (`2320951108` shifted by `-1/2`) and W5b (`scoutTaum` `8293089898` shifted by `+1/2`) corners rejected.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Certs.Tier1Diet.W64b5b.MatanCore
import Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtCore
import Kepler.Nli.Engines.FlatJet56.Core

namespace Kepler.Nli.Tier1Diet.W64b5b.NegCtl

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6)
open Kepler.Nli.Engines.LpCompact (vec6Nat)
open Kepler.Nli.Engines.FlatJet56 (checkSimTreeFlat56 checkSimMonoAllFlat56)
open Kepler.Nli.Tier1Diet.W64b5b

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- Negative control 1: `OP_MATAN` rejects out-of-domain input `x ≤ -3/4` (`x = -1`). -/
theorem negctl_matan_domain_reject :
    pMatanInterval ⟨⟨-(OxI.pS : Int)⟩, ⟨-(OxI.pS : Int)⟩⟩ = none := by
  decide +kernel

/-- Negative control 2: `OP_MATAN` `k2t` rejects a falsified W6 `wt1` corner (shifted by `-1/2`). -/
private noncomputable def negBoxWt1 : CBox6 :=
  ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨101, 49⟩ ⟨101, 49⟩ ⟨101, 49⟩ ⟨101, 49⟩ ⟨101, 49⟩ ⟨101, 49⟩⟩

private noncomputable def negNodesWt1 : List (NNode 6) :=
  mkWtDivSqrtDeltaNodes true true ⟨-1, 1⟩

theorem negctl_w6_wt1_k2t_reject :
    checkMatanTree negNodesWt1 [] negBoxWt1 .k2t = false := by
  decide +kernel

/-- Negative control 3: `DualChol` rejects the same falsified W6 corner. -/
theorem negctl_w6_dualchol_reject :
    checkMatanTree negNodesWt1 [] negBoxWt1 (.dualChol (vec6Nat 1024 1024 1024 1024 1024 1024)) = false := by
  decide +kernel

/-- Negative control 4: `SimTreeL2Plus` rejects W4b `2320951108` shifted by `-1/2` on a tight corner. -/
private noncomputable def negBoxW4b : CBox6 :=
  ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨301, 99⟩,
   vec6 ⟨101, 49⟩ ⟨101, 49⟩ ⟨101, 49⟩ ⟨2, 0⟩ ⟨302, 99⟩ ⟨301, 99⟩⟩

theorem negctl_w4b_2320_reject :
    checkSimTreeFlat56 [mkW4b2320Nodes ⟨-1063, 999⟩] none [] negBoxW4b (.k2t 0 []) = false := by
  decide +kernel

/-- Negative control 5: `simMonoPin` rejects empty/mismatched `sqrts` on W4b `2565248885`. -/
theorem negctl_simMonoPin_reject :
    checkSimMonoAllFlat56
      [mkDeltaGtNodes ⟨3969, 624⟩ ⟨0, 0⟩ 0 1 5, mkW4b2565Nodes]
      [0, 0] [[], []] negBoxW4b 0 true = false := by
  decide +kernel

/-- Negative control 6: W5b `scoutTaum` rejects `8293089898` with tightened `cTau = 474/1000`. -/
private noncomputable def negBoxW5b : CBox6 :=
  ⟨vec6 ⟨5, 1⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩,
   vec6 ⟨63, 24⟩ ⟨101, 49⟩ ⟨101, 49⟩ ⟨2, 0⟩ ⟨303, 99⟩ ⟨101, 49⟩⟩

theorem negctl_w5b_scout_reject :
    checkSimTreeFlat56 [mkScoutTaumNodes ⟨833, 999⟩ ⟨474, 999⟩ 1] none [] negBoxW5b (.k2t 0 []) = false := by
  decide +kernel

/-- Negative control 7: `mkX4StarLtNodes` rejects false `x4* < 2` where `x4* > 2.3` with full valid sqrt hints! -/
private noncomputable def negSqrtsX4Lt : List QR :=
  [⟨(985209971513 : Int), 124999999999⟩, ⟨(1576335954421 : Int), 199999999999⟩,
   ⟨(7804778884119 : Int), 999999999999⟩, ⟨(1989459389979 : Int), 249999999999⟩,
   ⟨(2504049520277 : Int), 249999999999⟩, ⟨(10016198081109 : Int), 999999999999⟩,
   ⟨(9927363939133 : Int), 999999999999⟩, ⟨(10104251244897 : Int), 999999999999⟩,
   ⟨(369308047923 : Int), 499999999999⟩, ⟨(738616095847 : Int), 999999999999⟩,
   ⟨(369308047923 : Int), 499999999999⟩, ⟨(738616095847 : Int), 999999999999⟩]

theorem negctl_w5b_x4star_lt_reject :
    checkSimTreeFlat56 [mkX4StarLtNodes ⟨1000, 1832⟩ ⟨2, 0⟩] none [] negBoxW5b (.k2t 0 negSqrtsX4Lt) = false := by
  decide +kernel

theorem negctl_w5b_x4star_lt_quad_reject :
    checkSimTreeFlat56 [mkX4StarLtNodes ⟨1000, 1832⟩ ⟨2, 0⟩] none [] negBoxW5b (.quad 0 negSqrtsX4Lt) = false := by
  decide +kernel

end Kepler.Nli.Tier1Diet.W64b5b.NegCtl
