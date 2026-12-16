/-
Kepler.Text.TaylorSecond.NLI6.BernP1.NegControls — lane `bernpoly-p1-poly-w1`.

Kernel-checked negative controls (`= false := by decide`) confirming that our
Bernstein verifier rejects:
1. An unsplit single-leaf tree on a genuine disjunction box (`lp_4092227918` root without split);
2. A corrupted box where the target polynomial changes sign (`5584033259` with `y1 ∈ [3, 5.04]` instead of `[4, 5.04]`);
3. A corrupted weight combination (`7439076204` with wrong weight `(1, 1)` instead of `(1, 577)`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Nli.Engines.BernPoly.Subbox

set_option autoImplicit false

namespace Kepler.Nli.Engines.BernPoly.NegControls

open Kepler.Nli.Engines.BernPoly
open Kepler.Nli.Engines.BernPoly.Subbox

/-- Negative control 1: `lp_4092227918` (`deltaX4` alone, unsplit root) MUST fail (`= false`). -/
private def neg1_d4 : Poly 6 :=
  pDeltaX4 (pLin 4 3 0) (pLin 4 3 1) (pLin 4 3 2) (pLin 4 3 3) (pLin 8 20 4) (pLin 4 3 5)

theorem neg_control_1_unsplit_409 :
    checkTree ([neg1_d4].map (fun p => polyToUB (pTrim p))) (.leaf [(0, 1)]) = false := by
  decide

/-- Negative control 2: `lp_5584033259` with corrupted `x1` lower bound `9` (`y1 = 3` instead of `4`,
where `deltaY > 0` exists!) MUST fail (`= false`). -/
private def neg2_corrupt094 : Poly 6 :=
  let x1 := pLin 140625 256275 0
  let x2 := pLin 62500 32981 1
  let x3 := pLin 62500 32981 2
  let x4 := pLin 140625 256275 3
  let x5 := pLin 62500 32981 4
  let x6 := pLin 62500 32981 5
  pNeg (pDeltaX x1 x2 x3 x4 x5 x6)

theorem neg_control_2_corrupt_box_094 :
    allPos (polyToUB (pTrim neg2_corrupt094)) = false := by
  decide

/-- Negative control 3: `t11_7439076204` with wrong conic weight `(1, 1)` MUST fail (`= false`). -/
private def neg3_d4 : Poly 6 :=
  let y1 := pLin 400 104 0; let y2 := pLin 400 104 1; let y3 := pLin 400 104 2
  let x4 := pLin 362404 250685 3; let x5 := pLin 362404 250685 4; let x6 := pLin 362404 250685 5
  pNeg (pDeltaX4 (pSq y1) (pSq y2) (pSq y3) x4 x5 x6)

private def neg3_eu : Poly 6 :=
  let y1 := pLin 400 104 0; let y2 := pLin 400 104 1; let y3 := pLin 400 104 2
  let x4 := pLin 362404 250685 3; let x5 := pLin 362404 250685 4; let x6 := pLin 362404 250685 5
  let s1 := pSq y1; let s2 := pSq y2; let s3 := pSq y3
  pAdd (pMul (pConst 2) (pMul y1 (pMul y2 y3)))
    (pAdd (pMul y1 (pSub (pAdd s2 s3) x4))
      (pAdd (pMul y2 (pSub (pAdd s1 s3) x5))
        (pMul y3 (pSub (pAdd s1 s2) x6))))

theorem neg_control_3_wrong_weight_743 :
    checkTree ([neg3_d4, neg3_eu].map (fun p => polyToUB (pTrim p))) (.leaf [(0, 1), (1, 1)]) = false := by
  decide

end Kepler.Nli.Engines.BernPoly.NegControls
