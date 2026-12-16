/-
Kepler.Nli.Backport3.NegCtl — Zero-Mathlib Pure-Kernel Negative Controls (`by decide +kernel`).

Verifies that BOTH the `BernPoly` checker (`checkBoxTree`) AND the `FlatCore (flat56)`
checker (`checkLpTreeFlat56`) genuinely reject false inequalities, corrupted polynomials,
corrupted sqrt brackets, and unsplit tight boxes.

Trust: zero Mathlib imports; zero `sorry`/`admit`/`axiom`/`native_decide`;
`#print axioms` = `[]` / `[propext]`.
-/
import Kepler.Nli.Certs.Backport3.Backport3PolyCore
import Kepler.Nli.Certs.Backport3.IyouSharpV2Core
import Kepler.Nli.Certs.Backport3.IyouSharpV2Cert
import Kepler.Nli.Certs.Backport3.IxpotpaFlat56Core

namespace Kepler.Nli.Backport3.NegCtl

open Kepler.Nli.T11Direct.BernBoxCore
open Kepler.Nli.Tier1Diet.BernPolyHelpersCore
open Kepler.Nli.Engines.OxCompact (vec6 CBox6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Backport3.Backport3PolyCore
open Kepler.Nli.Backport3.IyouSharpV2Core
open Kepler.Nli.Backport3.IyouSharpV2Cert
open Kepler.Nli.Backport3.IxpotpaFlat56Core

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- NC1: Negated `LP_5735387903` polynomial must be rejected by `checkBoxTree`. -/
theorem negctl_lp5735_neg_poly :
    checkBoxTree [pNeg p_LP5735_0] degs_LP5735 (unitBox 6) tree_LP5735 = false := by
  decide +kernel

/-- NC2: Over-tightened `LP_5735387903` (`10000` vs `30572`, false at `(2,2,2,2.52,2,2)`) rejected. -/
theorem negctl_lp5735_overtight :
    let x1 : Poly 6 := pLin 2500 1469 0
    let x2 : Poly 6 := pLin 2500 1469 1
    let x3 : Poly 6 := pLin 2500 1469 2
    let x4 : Poly 6 := pLin 2500 1469 3
    let x5 : Poly 6 := pLin 2500 1469 4
    let x6 : Poly 6 := pLin 2500 1469 5
    let pBad := pSub (pMul (pConst 10000) (pMul x1 (pDeltaX x1 x2 x3 x4 x5 x6)))
                     (pMul (pConst 10000) (pSq (pDeltaX4 x1 x2 x3 x4 x5 x6)))
    checkBoxTree [pBad] degs_LP5735 (unitBox 6) tree_LP5735 = false := by
  decide +kernel

/-- NC3: Negated W0 `deltaY > 0` polynomial must be rejected by `checkBoxTree`. -/
theorem negctl_w0_delta_neg :
    checkBoxTree [pNeg p_W0_d252] degs_W0_d252 (unitBox 6) tree_W0_d252 = false := by
  decide +kernel

/-- NC4: Negated `TADIAMB` `rad2` polynomial must be rejected by `checkBoxTree`. -/
theorem negctl_tadiamb_rad2_neg :
    checkBoxTree [pNeg p_TADIAMB_rad2] degs_TADIAMB_rad2 (unitBox 6) tree_TADIAMB_rad2 = false := by
  decide +kernel

/-- NC5: `IyouSharpV2` `hS1` on wrong corner `[2, 2.05]^6` (opposite sign) rejected by `FlatCore`. -/
theorem negctl_iyou_hS1_wrong_box :
    let badBox : CBox6 :=
      ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
       vec6 ⟨41, 19⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨41, 19⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩
    checkLpTreeFlat56 [mk_hS1] none [] badBox (.k2t 0 []) = false := by
  decide +kernel

/-- NC6: `IyouSharpV2` `hS4` with corrupted zero sqrt bracket rejected by `FlatCore`. -/
theorem negctl_iyou_hS4_bad_sqrt :
    checkLpTreeFlat56 [mk_hS4] none [] box_hS4 (.k2t 0 [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]) = false := by
  decide +kernel

/-- NC7: `IyouSharpV2` `hL1` with a single unsplit `.k2t` leaf on `box_hL1` rejected by `FlatCore`. -/
theorem negctl_iyou_hL1_unsplit :
    checkLpTreeFlat56 [mk_hSlice] none [] box_hL1
      (.k2t 0 [⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩]) = false := by
  decide +kernel

/-- NC8: `Ixpotpa` `mk_eta` on regular simplex box `[2, 2.01]^3` (`eta^2 ≈ 4/3 < 1.34^2`) rejected. -/
theorem negctl_ixpotpa_eta_false :
    let regBox : CBox6 :=
      ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
       vec6 ⟨201, 99⟩ ⟨201, 99⟩ ⟨201, 99⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩
    checkLpTreeFlat56 [mk_eta] none [] regBox (.k2t 0 []) = false := by
  decide +kernel

end Kepler.Nli.Backport3.NegCtl
