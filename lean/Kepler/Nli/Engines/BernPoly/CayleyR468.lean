/-
Kepler.Text.TaylorSecond.NLI6.BernP1.CayleyR468 — lane `bernpoly-p1-poly-w1`.

Kernel-reflected Bernstein closure of the 10-var (5-free-var) T11 debt:
  `mainEstimate_4680581274_delta_issue_cayleyR`
via a **1-LEAF** conic combination (`cayleyR + 3027232 * (deltaX - 10) > 0`)!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.BernPoly.Subbox
public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl


@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.Engines.BernPoly.CayleyR468

open Kepler.Text
open Kepler.Nli.Engines.BernPoly
open Kepler.Nli.Engines.BernPoly.Subbox

/-! ## Compact 6×6 Cayley-Menger determinant builder in `Poly n` -/

/-- Determinant of a 2×2 matrix of polynomials. -/
private def det2 {n : ℕ} (a b c d : Poly n) : Poly n :=
  pSub (pMul a d) (pMul b c)

/-- Determinant of a 3×3 matrix of polynomials. -/
private def det3 {n : ℕ}
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Poly n) : Poly n :=
  pAdd (pSub (pMul a11 (det2 a22 a23 a32 a33)) (pMul a12 (det2 a21 a23 a31 a33)))
    (pMul a13 (det2 a21 a22 a31 a32))

/-- Determinant of a 4×4 matrix of polynomials (expanded along row 1). -/
private def det4 {n : ℕ}
    (r1 r2 r3 r4 : Fin 4 → Poly n) : Poly n :=
  let c0 := det3 (r2 1) (r2 2) (r2 3) (r3 1) (r3 2) (r3 3) (r4 1) (r4 2) (r4 3)
  let c1 := det3 (r2 0) (r2 2) (r2 3) (r3 0) (r3 2) (r3 3) (r4 0) (r4 2) (r4 3)
  let c2 := det3 (r2 0) (r2 1) (r2 3) (r3 0) (r3 1) (r3 3) (r4 0) (r4 1) (r4 3)
  let c3 := det3 (r2 0) (r2 1) (r2 2) (r3 0) (r3 1) (r3 2) (r4 0) (r4 1) (r4 2)
  pSub (pAdd (pSub (pMul (r1 0) c0) (pMul (r1 1) c1)) (pMul (r1 2) c2)) (pMul (r1 3) c3)

/-- `cayleyR` as the 6×6 bordered Cayley-Menger determinant (reduced to 5×5 by
subtracting row 2 from rows 3..6 and col 2 from cols 3..6, which is a 4×4
determinant of differences `M_{ij} - M_{1j} - M_{i1}`!).

Wait: for `M = [[0, 1, 1, 1, 1, 1], [1, 0, x12, x13, x14, x15], ...]`,
row-reducing `r_k ← r_k - r_1` (`k ≥ 2`) and `c_k ← c_k - c_1` (`k ≥ 2`) gives
`det M = - det [[ -2*x12, x23-x12-x13, x24-x12-x14, x25-x12-x15 ],
                [ x23-x12-x13, -2*x13, x34-x13-x14, x35-x13-x15 ],
                [ x24-x12-x14, x34-x13-x14, -2*x14, x45-x14-x15 ],
                [ x25-x12-x15, x35-x13-x15, x45-x14-x15, -2*x15 ]]`! -/
private def pCayleyR {n : ℕ}
    (x12 x13 x14 x15 x23 x24 x25 x34 x35 x45 : Poly n) : Poly n :=
  let m00 := pMul (pConst (-2)) x12
  let m11 := pMul (pConst (-2)) x13
  let m22 := pMul (pConst (-2)) x14
  let m33 := pMul (pConst (-2)) x15
  let m01 := pSub (pSub x23 x12) x13
  let m02 := pSub (pSub x24 x12) x14
  let m03 := pSub (pSub x25 x12) x15
  let m12 := pSub (pSub x34 x13) x14
  let m13 := pSub (pSub x35 x13) x15
  let m23 := pSub (pSub x45 x14) x15
  pNeg (det4 ![m00, m01, m02, m03] ![m01, m11, m12, m13]
             ![m02, m12, m22, m23] ![m03, m13, m23, m33])

private theorem evalPoly_pCayleyR {n : ℕ}
    (x12 x13 x14 x15 x23 x24 x25 x34 x35 x45 : Poly n) (t : Fin n → ℝ) :
    evalPoly (pCayleyR x12 x13 x14 x15 x23 x24 x25 x34 x35 x45) t =
      cayleyR_t11 (evalPoly x12 t) (evalPoly x13 t) (evalPoly x14 t) (evalPoly x15 t)
        (evalPoly x23 t) (evalPoly x24 t) (evalPoly x25 t) (evalPoly x34 t)
        (evalPoly x35 t) (evalPoly x45 t) := by
  simp only [pCayleyR, det4, det3, det2, cayleyR_t11,
    evalPoly_neg, evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

private theorem cayleyR_scale (c x12 x13 x14 x15 x23 x24 x25 x34 x35 x45 : ℝ) :
    cayleyR_t11 (c * x12) (c * x13) (c * x14) (c * x15) (c * x23)
      (c * x24) (c * x25) (c * x34) (c * x35) (c * x45) =
      c ^ 4 * cayleyR_t11 x12 x13 x14 x15 x23 x24 x25 x34 x35 x45 := by
  unfold cayleyR_t11
  ring

/-! ## 1-leaf conic certificate for `4680581274_delta_issue_cayleyR` -/

private def p468_cR : Poly 5 :=
  let x1 := pLin 1000000 587600 0
  let x2 := pLin 1000000 587600 1
  let x3 := pLin 1000000 587600 2
  let x4 := pLin 2265025 240864 3
  let x7 := pLin 1000000 587600 4
  let c4 := pConst 1000000
  let c301 := pConst 2265025
  pCayleyR x3 x2 x1 x7 x4 c4 c4 c4 c301 c301

private def p468_d : Poly 5 :=
  let x1 := pLin 1000000 587600 0
  let x2 := pLin 1000000 587600 1
  let x3 := pLin 1000000 587600 2
  let x4 := pLin 2265025 240864 3
  let c4 := pConst 1000000
  pSub (pDeltaX x1 x2 x3 x4 c4 c4) (pConst (10 * 250000 * 250000 * 250000))

private def tree468 : BernTree 5 := .leaf [(0, 1), (1, 3027232)]

private theorem p468_tree_ok :
    checkTree ([p468_cR, p468_d].map (fun p => polyToUB (pTrim p))) tree468 = true := by
  decide

theorem mainEstimate_4680581274_delta_issue_cayleyR_proved :
    mainEstimate_4680581274_delta_issue_cayleyR := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h h7l h7h h8l h8h h9l h9h h10l h10h
  have hx5 : x5 = 4 := by linarith
  have hx6 : x6 = 4 := by linarith
  have hx8 : x8 = 4 := by linarith
  have hx9 : x9 = 3.01 * 3.01 := by linarith
  have hx10 : x10 = 3.01 * 3.01 := by linarith
  let t : Fin 5 → ℝ :=
    ![(250000 * x1 - 1000000) / 587600,
      (250000 * x2 - 1000000) / 587600,
      (250000 * x3 - 1000000) / 587600,
      (250000 * x4 - 2265025) / 240864,
      (250000 * x7 - 1000000) / 587600]
  have ht : ∀ i : Fin 5, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h7l, h7h]
  obtain ⟨p, hp, hpos⟩ := checkTree_sound [p468_cR, p468_d] tree468 p468_tree_ok t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · left
    have hlin : ∀ (i : Fin 5) (a w v : ℝ), t i = (250000 * v - a) / w → w ≠ 0 →
        a + w * t i = 250000 * v := by
      intro i a w v hv hw; rw [hv]; field_simp [hw]; ring
    have he0 : evalPoly (pLin (n := 5) 1000000 587600 0) t = 250000 * x1 := by
      rw [evalPoly_pLin]; push_cast; exact hlin 0 1000000 587600 x1 rfl (by norm_num)
    have he1 : evalPoly (pLin (n := 5) 1000000 587600 1) t = 250000 * x2 := by
      rw [evalPoly_pLin]; push_cast; exact hlin 1 1000000 587600 x2 rfl (by norm_num)
    have he2 : evalPoly (pLin (n := 5) 1000000 587600 2) t = 250000 * x3 := by
      rw [evalPoly_pLin]; push_cast; exact hlin 2 1000000 587600 x3 rfl (by norm_num)
    have he3 : evalPoly (pLin (n := 5) 2265025 240864 3) t = 250000 * x4 := by
      rw [evalPoly_pLin]; push_cast; exact hlin 3 2265025 240864 x4 rfl (by norm_num)
    have he4 : evalPoly (pLin (n := 5) 1000000 587600 4) t = 250000 * x7 := by
      rw [evalPoly_pLin]; push_cast; exact hlin 4 1000000 587600 x7 rfl (by norm_num)
    have hc4 : evalPoly (pConst (n := 5) 1000000) t = 250000 * (4 : ℝ) := by
      rw [evalPoly_const]; norm_num
    have hc301 : evalPoly (pConst (n := 5) 2265025) t = 250000 * ((3.01 : ℝ) * 3.01) := by
      rw [evalPoly_const]; norm_num
    have heval : evalPoly p468_cR t = (250000 : ℝ) ^ 4 *
        cayleyR_t11 x3 x2 x1 x7 x4 x5 x8 x6 x9 x10 := by
      subst hx5; subst hx6; subst hx8; subst hx9; subst hx10
      simp only [p468_cR, evalPoly_pCayleyR, he0, he1, he2, he3, he4, hc4, hc301, cayleyR_scale]
    rw [heval] at hpos
    nlinarith [show (0 : ℝ) < (250000 : ℝ) ^ 4 by norm_num]
  · right; left
    have heval : evalPoly p468_d t = (250000 : ℝ) ^ 3 * (deltaX x1 x2 x3 x4 x5 x6 - 10) := by
      subst hx5; subst hx6
      simp only [p468_d, evalPoly_sub, evalPoly_const, evalPoly_pDeltaX, evalPoly_pLin, t, deltaX]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    rw [heval] at hpos
    nlinarith [show (0 : ℝ) < (250000 : ℝ) ^ 3 by norm_num]

end Kepler.Nli.Engines.BernPoly.CayleyR468
