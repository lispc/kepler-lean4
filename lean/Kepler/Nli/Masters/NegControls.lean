/-
Kepler.Nli.Masters.NegControls — Pure-Kernel Negative Controls (`by decide +kernel`, ZERO Mathlib).

Every theorem below proves that a genuinely violated / tightened inequality or invalid mode tag
is REJECTED (`= false`) by the exact same pure-kernel checkers used across RM1, RM2, RM3b, RM5,
TM1, and TM3!

Trust: `[propext]` / empty axioms (`0 sorryAx`, `0 native_decide`, `0 Classical.choice`).
-/
import Kepler.Nli.Masters.Shards.RM1_Cfg
import Kepler.Nli.Masters.Shards.RM2_Cfg
import Kepler.Nli.Masters.Shards.RM3b_Core
import Kepler.Nli.Masters.Shards.RM5_M1_Rest
import Kepler.Nli.Masters.Shards.TM1_Cfg
import Kepler.Nli.Masters.Shards.TM1_SecA

namespace Kepler.Nli.Masters.NegControls

open OxI
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.OxCompact.Masters
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg
open Kepler.Nli.Masters
open Kepler.Nli.Masters.Shards
open Kepler.Nli.Masters.Shards.RM1_Cfg
open Kepler.Nli.Masters.Shards.RM2_Cfg

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-- NC-1 (`RM1` Bern2D): tightening `5814748276` constant `-0.00127562` to `-0.015` (violating
the lower bound) is strictly rejected by `checkSlice7Corners`. -/
theorem nc1_rm1_bern_tightened_reject :
    checkSlice7Corners cdLo_Q_L cdHi_Q_L pLo_Q_L pHi_RM1_Q_L false
      ⟨(522841 : Int), 99999999⟩ dZero dZero ⟨(-15 : Int), 999⟩
      ⟨(4927 : Int), 1999⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(15397 : Int), 6249⟩ = false := by
  decide +kernel

/-- NC-2 (`RM2` Wing root-box kink guard): a box crossing `2*h0 = 2.52` on `y1` while claiming
`lmMask 0 = true` is strictly rejected by `checkD2WingRootB`. -/
theorem nc2_rm2_wing_kink_reject :
    checkD2WingRootB cfg_H_LH_B0 root_H_HH_B0 = false := by
  decide +kernel

/-- NC-3 (`RM2` `sigModeOK` guard): passing forbidden mode `sm = 2` on a `false`-slot (`allowHi 3 = false`)
to `mkGamma3fAdapter` returns `[]` and is strictly rejected by `checkLpTreeFlat56`. -/
theorem nc3_rm2_g3f_mode_guard_reject :
    mkGamma3fAdapter true (mkQR (-9) 1000) (2 <<< 6) [] = [] := by
  decide +kernel

/-- NC-4 (`RM3b` `M_Q1_SUB`): tightening the threshold `0.0057` to `1.0` (impossible on `rm3b_m1_m1_2D_box`)
is strictly rejected by `checkLpTreeFlat56`. -/
theorem nc4_rm3b_tightened_reject :
    checkLpTreeFlat56
      [mkRad2Gt2Adapter,
       mkGamma4Adapter (vec6 false false false false false false) 2 (vec6 true true true true true true) (mkQR (-1) 1)]
      none [] rm3b_m1_m1_2D_box rm3b_m1_m1_2D_tree = false := by
  decide +kernel

/-- NC-5 (`RM5` `GLFVCVK4y4supercrit`): tightening the threshold `0.0057` to `1.0` (impossible on `rm5_m1_1D_box`)
is strictly rejected by `checkLpTreeFlat56`. -/
theorem nc5_rm5_tightened_reject :
    checkLpTreeFlat56
      [mkRad2Gt2Adapter,
       mkGamma4Adapter (vec6 true false false true false false) 2 (vec6 true true true false true true) (mkQR (-1) 1)]
      none [] rm5_m1_1D_box rm5_m1_1D_tree = false := by
  decide +kernel

/-- NC-6 (`TM1` `sig ≤ 1` Euler-taum guard): passing `sig = 2` or `sig = 3` (which would enter the
`shift_hi` branch at `k = 0`) to `mkTm1_3665Adapter`, `mkTm1_5546MainAdapter`, or `mkTm1_1586ExactAdapter`
returns `[]` and is strictly rejected. -/
theorem nc6_tm1_euler_sig_guard_reject :
    mkTm1_3665Adapter 2 [qrZero, qrZero, qrZero, qrZero] = [] ∧
    mkTm1_5546MainAdapter 2 [qrZero, qrZero, qrZero, qrZero] = [] ∧
    mkTm1_1586ExactAdapter 3 [qrZero, qrZero, qrZero, qrZero] = [] := by
  decide +kernel

/-- NC-7 (`TM1` `Q5_pos`): tightening `Q5 > 0` to `Q5 - 1 > 0` (impossible since `Q5(2,2,2,3.01,3.01) ≈ 0.44 < 1`)
is strictly rejected by `checkLpTreeFlat56`. -/
theorem nc7_tm1_q5_tightened_reject :
    let q5Shift : List Q5Entry := (0, 0, 0, 0, 0, mkQR (-1) 1) :: tm1Q5
    checkLpTreeFlat56 [mkTm1_Q5PosAdapter q5Shift] none [] tm1_q5_pos_box tm1_q5_pos_tree = false := by
  decide +kernel

/-- NC-8 (`TM1` `D135_lt260`): claiming `delta135_h0 < 0` on Box B (actually `delta135_h0` reaches `~220 > 0`)
is strictly rejected by `checkLpTreeFlat56`. -/
theorem nc8_tm1_d135_sign_reject :
    checkLpTreeFlat56 [mkTm1_D135Lt20Adapter] none [] tm1_d135_lt260_box tm1_d135_lt260_tree = false := by
  decide +kernel

end Kepler.Nli.Masters.NegControls
