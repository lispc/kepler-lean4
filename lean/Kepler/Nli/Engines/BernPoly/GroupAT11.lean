/-
Kepler.Text.TaylorSecond.NLI6.BernP1.GroupAT11 — lane `bernpoly-p1-poly-w1`.

Kernel-reflected Bernstein closure of the 2 fast Group-A T11 `POLY-ONLY` debts:
1. `mainEstimate_7439076204` (`deltaX4 < 0 ∨ eulerAX > 0`, 6-var, 1 leaf conic combo!)
2. `mainEstimate_7175074394` (`deltaY > 20 ∨ 4*x1*deltaY < 0.110186*delta4^2`, 4-var, 11 leaves)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.BernPoly.Subbox
public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl


@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.Engines.BernPoly.GroupAT11

open Kepler.Text
open Kepler.Nli.Engines.BernPoly
open Kepler.Nli.Engines.BernPoly.Subbox

/-! ## 1. `mainEstimate_7439076204` (1 leaf conic combo!) -/

private def p743_d4 : Poly 6 :=
  let y1 := pLin 400 104 0
  let y2 := pLin 400 104 1
  let y3 := pLin 400 104 2
  let x4 := pLin 362404 250685 3
  let x5 := pLin 362404 250685 4
  let x6 := pLin 362404 250685 5
  pNeg (pDeltaX4 (pSq y1) (pSq y2) (pSq y3) x4 x5 x6)

private def p743_eu : Poly 6 :=
  let y1 := pLin 400 104 0
  let y2 := pLin 400 104 1
  let y3 := pLin 400 104 2
  let x4 := pLin 362404 250685 3
  let x5 := pLin 362404 250685 4
  let x6 := pLin 362404 250685 5
  let s1 := pSq y1; let s2 := pSq y2; let s3 := pSq y3
  pAdd (pMul (pConst 2) (pMul y1 (pMul y2 y3)))
    (pAdd (pMul y1 (pSub (pAdd s2 s3) x4))
      (pAdd (pMul y2 (pSub (pAdd s1 s3) x5))
        (pMul y3 (pSub (pAdd s1 s2) x6))))

private def tree743 : BernTree 6 := .leaf [(0, 1), (1, 577)]

private theorem p743_tree_ok :
    checkTree ([p743_d4, p743_eu].map (fun p => polyToUB (pTrim p))) tree743 = true := by
  decide

theorem mainEstimate_7439076204_proved : mainEstimate_7439076204 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hx4 : (9.0601 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 15.327225 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (9.0601 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 15.327225 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : (9.0601 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 15.327225 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 6 → ℝ :=
    ![(200 * y1 - 400) / 104,
      (200 * y2 - 400) / 104,
      (200 * y3 - 400) / 104,
      (40000 * (y4 * y4) - 362404) / 250685,
      (40000 * (y5 * y5) - 362404) / 250685,
      (40000 * (y6 * y6) - 362404) / 250685]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [h1l, h1h, h2l, h2h, h3l, h3h, hx4.1, hx4.2, hx5.1, hx5.2, hx6.1, hx6.2]
  obtain ⟨p, hp, hpos⟩ := checkTree_sound [p743_d4, p743_eu] tree743 p743_tree_ok t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · left
    have heval : evalPoly p743_d4 t = -(200 : ℝ) ^ 4 * yOfX deltaX4 y1 y2 y3 y4 y5 y6 := by
      simp only [p743_d4, evalPoly_neg, evalPoly_pDeltaX4, evalPoly_pSq, evalPoly_pLin, t, yOfX, deltaX4]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    rw [heval] at hpos
    nlinarith [show (0 : ℝ) < (200 : ℝ) ^ 4 by norm_num]
  · right
    have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (by linarith)
    have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (by linarith)
    have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (by linarith)
    have heval : evalPoly p743_eu t = 2 * (200 : ℝ) ^ 3 * yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 := by
      unfold yOfX eulerAX_t11
      simp only [p743_eu, evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const,
        evalPoly_pSq, evalPoly_pLin, t, hsq1, hsq2, hsq3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    rw [heval] at hpos
    nlinarith [show (0 : ℝ) < 2 * (200 : ℝ) ^ 3 by norm_num]

/-! ## 2. `mainEstimate_7175074394` (11 leaves conic disjunction) -/

private def p717_d : Poly 4 :=
  let x1 := pLin 4000000 2350400 0
  let x2 := pLin 4000000 2350400 1
  let x3 := pLin 4000000 2350400 2
  let x4 := pConst 4000000
  let x5 := pLin 9060100 1418069 3
  let x6 := pConst 4000000
  pSub (pDeltaX x1 x2 x3 x4 x5 x6) (pConst (20 * 1000000000000000000))

private def p717_tan : Poly 4 :=
  let x1 := pLin 4000000 2350400 0
  let x2 := pLin 4000000 2350400 1
  let x3 := pLin 4000000 2350400 2
  let x4 := pConst 4000000
  let x5 := pLin 9060100 1418069 3
  let x6 := pConst 4000000
  let d := pDeltaX x1 x2 x3 x4 x5 x6
  let d4 := pDeltaX4 x1 x2 x3 x4 x5 x6
  pSub (pMul (pConst 55093) (pSq d4)) (pMul (pConst 2000000) (pMul x1 d))

private def tree717 : BernTree 4 :=
  .split 0
    (.split 2
      (.split 0
        (.split 2
          (.split 1
            (.split 3
              (.leaf [(0, 1)])
              (.split 1
                (.leaf [(0, 1)])
                (.split 0 (.leaf [(0, 605346401396110), (1, 1)]) (.leaf [(0, 1)]))))
            (.split 3
              (.leaf [(0, 154834756277922), (1, 1)])
              (.split 0 (.leaf [(0, 576122581924886), (1, 1)]) (.leaf [(0, 609108468935230), (1, 1)]))))
          (.leaf [(0, 158018871398766), (1, 1)]))
        (.leaf [(0, 180527227224061), (1, 1)]))
      (.leaf [(0, 43559452346119), (1, 1)]))
    (.leaf [(0, 54919939816834), (1, 1)])

private theorem p717_tree_ok :
    checkTree ([p717_d, p717_tan].map (fun p => polyToUB (pTrim p))) tree717 = true := by
  decide

theorem mainEstimate_7175074394_proved : mainEstimate_7175074394 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4eq : y4 = 2 := le_antisymm h4h h4l
  have hy6eq : y6 = 2 := le_antisymm h6h h6l
  have hx1 : (4 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (9.0601 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 10.478169 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 4 → ℝ :=
    ![(1000000 * (y1 * y1) - 4000000) / 2350400,
      (1000000 * (y2 * y2) - 4000000) / 2350400,
      (1000000 * (y3 * y3) - 4000000) / 2350400,
      (1000000 * (y5 * y5) - 9060100) / 1418069]
  have ht : ∀ i : Fin 4, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2, hx5.1, hx5.2]
  obtain ⟨p, hp, hpos⟩ := checkTree_sound [p717_d, p717_tan] tree717 p717_tree_ok t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · left
    have heval : evalPoly p717_d t = (1000000 : ℝ) ^ 3 * (deltaY y1 y2 y3 y4 y5 y6 - 20) := by
      subst hy4eq; subst hy6eq
      simp only [p717_d, evalPoly_sub, evalPoly_const, evalPoly_pDeltaX, evalPoly_pLin, t, deltaY, deltaX]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    rw [heval] at hpos
    nlinarith [show (0 : ℝ) < (1000000 : ℝ) ^ 3 by norm_num]
  · right
    have heval : evalPoly p717_tan t = (500000 : ℝ) * (1000000 : ℝ) ^ 4 *
        ((0.110186 : ℝ) * delta4SquaredY_t11 y1 y2 y3 y4 y5 y6 -
          4 * x1DeltaY_t11 y1 y2 y3 y4 y5 y6) := by
      subst hy4eq; subst hy6eq
      simp only [p717_tan, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_pSq,
        evalPoly_pDeltaX, evalPoly_pDeltaX4, evalPoly_pLin, t,
        delta4SquaredY_t11, x1DeltaY_t11, deltaX, deltaX4]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    rw [heval] at hpos
    nlinarith [show (0 : ℝ) < (500000 : ℝ) * (1000000 : ℝ) ^ 4 by norm_num]

end Kepler.Nli.Engines.BernPoly.GroupAT11
