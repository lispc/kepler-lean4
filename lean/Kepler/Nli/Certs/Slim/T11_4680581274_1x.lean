/-
Kepler.Nli.Slim.T11_4680581274_1x — lane `slim-t11pilot-2b-w1` (2026-12-10).

Ultra-compact 2-leaf kernel-reflected Bernstein replacement for T11 whale
`4680581274_1x` (replacing 1,246 files / 274,880 lines / 1.380 GB `.olean`):
  ∀ x1..x6 ∈ [4, (2*h0)^2]^3 × [3.01^2, 3.166^2] × {4} × {4},
    taudX_t11 x1 x2 x3 x4 x5 x6 > -0.028 ∨ deltaX x1 x2 x3 x4 x5 x6 < 10.

Key mathematical reductions:
1. Algebraic monotonicity in `x4`: `deltaX(x4) - deltaX(x4_hi) = (x4_hi - x4) * H`
   with `H > 0` on the box (4-line `nlinarith`), pinning `x4 = 3.166^2`.
2. Linear branch split on `s10 * muY(y1, y2, y3) > R(y1)` (`s10 = 3.16227 < √10`,
   `R(y1) = sol0_hi * (2.52 - y1) / 0.52 - 0.028`): positive branch closes in 3 lines.
3. On the complementary branch `s10 * muY ≤ R(y1)` (which forces `R(y1) > 0`),
   squaring + positive linear combination `comboF(c) = (deltaX(x4_hi) * muY^2 - R^2)
   + c * (s10 * muY - R) > 0` closes `[2, 2.52]^3` in just 2 `BernPoly` leaves
   (`y1 ∈ [2, 2.40]` with `c = 0`, `y1 ∈ [2.40, 2.52]` with `c = 1/4`, 343 terms each).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.BernPoly.Core
public import Kepler.Text.Packing.Gamma4.Gamma4Val
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Kepler.Nli.Slim.T11_4680581274_1x

open Kepler.Text
open Kepler.Nli.Engines.BernPoly

/-! ## 1. Rational constants and `sol0` / `√10` bounds -/

private noncomputable abbrev sol0Hi : ℝ := (551286 : ℝ) / 1000000
private noncomputable abbrev s10Lo : ℝ := (316227 : ℝ) / 100000
private noncomputable abbrev x4Hi : ℝ := (2505889 : ℝ) / 250000

private theorem sol0_le_hi : sol0 ≤ sol0Hi := by
  have h := g4v_sol0_bounds.2
  norm_num [sol0Hi] at h ⊢
  linarith

private theorem s10Lo_le_sqrt {d : ℝ} (hd : (10 : ℝ) ≤ d) : s10Lo ≤ Real.sqrt d := by
  rw [Real.le_sqrt (by norm_num [s10Lo]) (by linarith)]
  norm_num [s10Lo]
  linarith

/-! ## 2. Exact algebraic `x4` monotonicity (`deltaX(x4) ≥ deltaX(x4Hi)`) -/

private theorem deltaX_ge_at_x4Hi {x1 x2 x3 x4 : ℝ}
    (h1l : (4 : ℝ) ≤ x1) (h2l : (4 : ℝ) ≤ x2) (h2h : x2 ≤ (3969 : ℝ) / 625)
    (h3l : (4 : ℝ) ≤ x3) (h3h : x3 ≤ (3969 : ℝ) / 625)
    (h4l : (90601 : ℝ) / 10000 ≤ x4) (h4h : x4 ≤ x4Hi) :
    deltaX x1 x2 x3 x4Hi 4 4 ≤ deltaX x1 x2 x3 x4 4 4 := by
  have hdiff : deltaX x1 x2 x3 x4 4 4 - deltaX x1 x2 x3 x4Hi 4 4 =
      (x4Hi - x4) * (x1 * (x4 + x4Hi + x1 - x2 - x3 - 8) + (x2 - 4) * (x3 - 4)) := by
    unfold deltaX
    ring
  have hlin : (0 : ℝ) < x4 + x4Hi + x1 - x2 - x3 - 8 := by
    norm_num [x4Hi] at h4l h4h ⊢
    linarith
  have hprod : (0 : ℝ) ≤ (x2 - 4) * (x3 - 4) := mul_nonneg (by linarith) (by linarith)
  have hH : (0 : ℝ) ≤ x1 * (x4 + x4Hi + x1 - x2 - x3 - 8) + (x2 - 4) * (x3 - 4) := by
    nlinarith
  have hge : (0 : ℝ) ≤ deltaX x1 x2 x3 x4 4 4 - deltaX x1 x2 x3 x4Hi 4 4 := by
    rw [hdiff]
    exact mul_nonneg (by linarith) hH
  linarith

/-! ## 3. Real `combo468` and disjunction bridge -/

private noncomputable def muF (y1 y2 y3 : ℝ) : ℝ :=
  (12 : ℝ) / 1000 + (7 : ℝ) / 100 * ((63 : ℝ) / 25 - y1) +
    (1 : ℝ) / 100 * ((126 : ℝ) / 25 - y2 - y3)

private noncomputable def radR (y1 : ℝ) : ℝ :=
  sol0Hi * ((63 : ℝ) / 25 - y1) / ((13 : ℝ) / 25) - (7 : ℝ) / 250

private noncomputable def combo468 (c y1 y2 y3 : ℝ) : ℝ :=
  (deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4Hi 4 4 * (muF y1 y2 y3) ^ 2 - (radR y1) ^ 2) +
    c * (s10Lo * muF y1 y2 y3 - radR y1)

private theorem taudX_or_deltaX_of_combo {c x1 x2 x3 x4 : ℝ}
    (hc : 0 ≤ c)
    (h1l : (4 : ℝ) ≤ x1) (h1h : x1 ≤ (3969 : ℝ) / 625)
    (h2l : (4 : ℝ) ≤ x2) (h2h : x2 ≤ (3969 : ℝ) / 625)
    (h3l : (4 : ℝ) ≤ x3) (h3h : x3 ≤ (3969 : ℝ) / 625)
    (h4l : (90601 : ℝ) / 10000 ≤ x4) (h4h : x4 ≤ x4Hi)
    (hcombo : 0 < combo468 c (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)) :
    taudX_t11 x1 x2 x3 x4 4 4 > (-0.028 : ℝ) ∨ deltaX x1 x2 x3 x4 4 4 < (10 : ℝ) := by
  by_cases hd : deltaX x1 x2 x3 x4 4 4 < (10 : ℝ)
  · exact Or.inr hd
  · left
    have hd10 : (10 : ℝ) ≤ deltaX x1 x2 x3 x4 4 4 := le_of_not_gt hd
    set y1 := Real.sqrt x1
    set y2 := Real.sqrt x2
    set y3 := Real.sqrt x3
    have hy1_sq : y1 * y1 = x1 := Real.mul_self_sqrt (by linarith)
    have hy2_sq : y2 * y2 = x2 := Real.mul_self_sqrt (by linarith)
    have hy3_sq : y3 * y3 = x3 := Real.mul_self_sqrt (by linarith)
    have hy1_le : y1 ≤ (63 : ℝ) / 25 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    have hy2_le : y2 ≤ (63 : ℝ) / 25 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    have hy3_le : y3 ≤ (63 : ℝ) / 25 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    have hmu_eq : muY_t11 y1 y2 y3 = muF y1 y2 y3 := by
      unfold muY_t11 muF; norm_num
    have hmu_pos : 0 < muF y1 y2 y3 := by
      unfold muF; linarith
    have hft : -radR y1 ≤ flatTermX_t11 x1 + (0.028 : ℝ) := by
      unfold flatTermX_t11 flatTerm_t11 radR
      have hsol := sol0_le_hi
      have hh0 : (2 : ℝ) * h0 = (63 : ℝ) / 25 := by norm_num [h0]
      rw [hh0]
      have hsub : 0 ≤ (63 : ℝ) / 25 - y1 := by linarith
      have hmul : sol0 * ((63 : ℝ) / 25 - y1) ≤ sol0Hi * ((63 : ℝ) / 25 - y1) :=
        mul_le_mul_of_nonneg_right hsol hsub
      have hy1_def : Real.sqrt x1 = y1 := rfl
      rw [hy1_def]
      norm_num at hmul ⊢
      linarith
    have hneed : radR y1 < Real.sqrt (deltaX x1 x2 x3 x4 4 4) * muF y1 y2 y3 →
        taudX_t11 x1 x2 x3 x4 4 4 > (-0.028 : ℝ) := by
      intro hlt
      unfold taudX_t11
      rw [hmu_eq]
      linarith
    apply hneed
    by_cases hlin : radR y1 < s10Lo * muF y1 y2 y3
    · have hs := s10Lo_le_sqrt hd10
      have hmul : s10Lo * muF y1 y2 y3 ≤ Real.sqrt (deltaX x1 x2 x3 x4 4 4) * muF y1 y2 y3 :=
        mul_le_mul_of_nonneg_right hs hmu_pos.le
      linarith
    · have hlin' : s10Lo * muF y1 y2 y3 ≤ radR y1 := le_of_not_gt hlin
      have hR_pos : 0 < radR y1 := by
        have hs10_pos : (0 : ℝ) < s10Lo := by norm_num [s10Lo]
        nlinarith
      unfold combo468 at hcombo
      have hF_pos : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4Hi 4 4 * (muF y1 y2 y3) ^ 2 -
          (radR y1) ^ 2 := by
        have hterm : c * (s10Lo * muF y1 y2 y3 - radR y1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hc (by linarith)
        linarith
      rw [hy1_sq, hy2_sq, hy3_sq] at hF_pos
      have hd_mono := deltaX_ge_at_x4Hi h1l h2l h2h h3l h3h h4l h4h
      have hsq : (radR y1) ^ 2 < (Real.sqrt (deltaX x1 x2 x3 x4 4 4) * muF y1 y2 y3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        have hmu2 : 0 ≤ (muF y1 y2 y3) ^ 2 := sq_nonneg _
        nlinarith
      have hprod_nn : 0 ≤ Real.sqrt (deltaX x1 x2 x3 x4 4 4) * muF y1 y2 y3 :=
        mul_nonneg (Real.sqrt_nonneg _) hmu_pos.le
      nlinarith

/-! ## 4. Exact scaled integer 3D Bernstein polynomial via `BernPoly` -/

/-- Exact integer polynomial on `[0, 1]^3` equal to
`(cDen * 100000 * 250000^3 * 6500000^2) * combo468 (cNum/cDen) ((a1+w1*t0)/25) ((50+13*t1)/25) ((50+13*t2)/25)`. -/
def comboPoly468 (a1 w1 cNum cDen : ℤ) : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst a1) (pMul (pConst w1) (pVar 0))
  let Y2 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 1))
  let Y3 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 2))
  let U1 := pMul (pConst 400) (pMul Y1 Y1)
  let U2 := pMul (pConst 400) (pMul Y2 Y2)
  let U3 := pMul (pConst 400) (pMul Y3 Y3)
  let U4 : Poly 3 := pConst 2505889
  let U56 : Poly 3 := pConst 1000000
  let s1 := pAdd (pSub (pAdd U2 U3) U1) (pConst (-2505889 + 2000000))
  let s2 := pAdd (pSub (pAdd U1 U3) U2) (pConst 2505889)
  let s3 := pAdd (pSub (pAdd U1 U2) U3) (pConst 2505889)
  let DL := pSub
    (pAdd (pMul (pMul U1 U4) s1)
      (pAdd (pMul (pMul U2 U56) s2) (pMul (pMul U3 U56) s3)))
    (pAdd (pMul (pMul U2 U3) U4)
      (pAdd (pMul (pMul U1 U3) U56)
        (pAdd (pMul (pMul U1 U2) U56) (pConst (2505889 * 1000000 * 1000000)))))
  -- M = 30 + 7*(63 - Y1) + (126 - Y2 - Y3) = 597 - 7*Y1 - Y2 - Y3
  let M := pSub (pConst 597) (pAdd (pMul (pConst 7) Y1) (pAdd Y2 Y3))
  -- RP = 275643 * (63 - Y1) - 182000
  let RP := pSub (pMul (pConst 275643) (pSub (pConst 63) Y1)) (pConst 182000)
  let M2600 := pMul (pConst 2600) M
  let F_int := pSub (pMul DL (pMul M2600 M2600))
    (pMul (pConst (250000 ^ 3)) (pMul RP RP))
  let B1_int := pSub (pMul (pConst (316227 * 2600)) M) (pMul (pConst 100000) RP)
  pAdd (pMul (pConst (cDen * 100000)) F_int)
       (pMul (pConst (cNum * 250000 ^ 3 * 6500000)) B1_int)

private theorem eval_comboPoly468 (a1 w1 cNum cDen : ℤ) (hcDen : (cDen : ℝ) ≠ 0)
    (t : Fin 3 → ℝ) :
    evalPoly (comboPoly468 a1 w1 cNum cDen) t =
      ((cDen : ℝ) * 100000 * (250000 : ℝ) ^ 3 * (6500000 : ℝ) ^ 2) *
        combo468 ((cNum : ℝ) / (cDen : ℝ))
          (((a1 : ℝ) + (w1 : ℝ) * t 0) / 25)
          (((50 : ℝ) + 13 * t 1) / 25)
          (((50 : ℝ) + 13 * t 2) / 25) := by
  unfold comboPoly468
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
  unfold combo468 deltaX muF radR x4Hi sol0Hi s10Lo
  push_cast
  field_simp [hcDen]
  ring

def checkLeaf468 (a1 w1 cNum cDen : ℤ) : Bool :=
  allPos (polyToUB (pTrim (comboPoly468 a1 w1 cNum cDen)))

private theorem combo468_pos_of_cert {a1 w1 cNum cDen : ℤ}
    (hw1 : (0 : ℝ) < (w1 : ℝ)) (hcDen : (0 : ℝ) < (cDen : ℝ))
    (hcert : checkLeaf468 a1 w1 cNum cDen = true)
    {y1 y2 y3 : ℝ}
    (hy1l : (a1 : ℝ) / 25 ≤ y1) (hy1h : y1 ≤ ((a1 : ℝ) + (w1 : ℝ)) / 25)
    (hy2l : (2 : ℝ) ≤ y2) (hy2h : y2 ≤ (63 : ℝ) / 25)
    (hy3l : (2 : ℝ) ≤ y3) (hy3h : y3 ≤ (63 : ℝ) / 25) :
    0 < combo468 ((cNum : ℝ) / (cDen : ℝ)) y1 y2 y3 := by
  let t : Fin 3 → ℝ :=
    ![(25 * y1 - (a1 : ℝ)) / (w1 : ℝ), (25 * y2 - 50) / 13, (25 * y3 - 50) / 13]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i
    · dsimp [t]; constructor
      · exact div_nonneg (by linarith) hw1.le
      · rw [div_le_one hw1]; linarith
    · dsimp [t]; constructor <;> linarith
    · dsimp [t]; constructor <;> linarith
  have hpos := evalPoly_pos_of_bern (comboPoly468 a1 w1 cNum cDen) t hcert ht
  rw [eval_comboPoly468 a1 w1 cNum cDen (ne_of_gt hcDen) t] at hpos
  have heq1 : ((a1 : ℝ) + (w1 : ℝ) * t 0) / 25 = y1 := by
    dsimp [t]; field_simp [ne_of_gt hw1]; ring
  have heq2 : ((50 : ℝ) + 13 * t 1) / 25 = y2 := by dsimp [t]; ring
  have heq3 : ((50 : ℝ) + 13 * t 2) / 25 = y3 := by dsimp [t]; ring
  rw [heq1, heq2, heq3] at hpos
  have hscale : (0 : ℝ) < (cDen : ℝ) * 100000 * (250000 : ℝ) ^ 3 * (6500000 : ℝ) ^ 2 := by
    positivity
  exact pos_of_mul_pos_right hpos hscale.le

/-! ## 5. The 2 kernel-checked Bernstein leaves + 2 negative controls -/

private theorem cert_leaf1 : checkLeaf468 50 10 0 1 = true := by decide
private theorem cert_leaf2 : checkLeaf468 60 3 1 4 = true := by decide

/-- Negative control 1: unsplit root box `[2, 2.52]^3` with `c = 0` must be rejected. -/
theorem nc_unsplit_c0 : checkLeaf468 50 13 0 1 = false := by decide

/-- Negative control 2: upper leaf `[2.40, 2.52]` with wrong weight `c = 0` must be rejected. -/
theorem nc_leaf2_wrong_c : checkLeaf468 60 3 0 1 = false := by decide

/-! ## 6. Main theorem (exact drop-in for `Nli.lean`) -/

/-- Pure Standard-Three, 2-leaf Bernstein proof of `mainEstimate_4680581274_1x`. -/
theorem mainEstimate_4680581274_1x_proved : mainEstimate_4680581274_1x := by
  unfold mainEstimate_4680581274_1x
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hx5 : x5 = 4 := le_antisymm h5h h5l
  have hx6 : x6 = 4 := le_antisymm h6h h6l
  subst hx5; subst hx6
  have h1l' : (4 : ℝ) ≤ x1 := by norm_num at h1l ⊢; linarith
  have h1h' : x1 ≤ (3969 : ℝ) / 625 := by norm_num [h0] at h1h ⊢; linarith
  have h2l' : (4 : ℝ) ≤ x2 := by norm_num at h2l ⊢; linarith
  have h2h' : x2 ≤ (3969 : ℝ) / 625 := by norm_num [h0] at h2h ⊢; linarith
  have h3l' : (4 : ℝ) ≤ x3 := by norm_num at h3l ⊢; linarith
  have h3h' : x3 ≤ (3969 : ℝ) / 625 := by norm_num [h0] at h3h ⊢; linarith
  have h4l' : (90601 : ℝ) / 10000 ≤ x4 := by norm_num at h4l ⊢; linarith
  have h4h' : x4 ≤ x4Hi := by norm_num [x4Hi] at h4h ⊢; linarith
  have hy1l : (2 : ℝ) ≤ Real.sqrt x1 := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hy1h : Real.sqrt x1 ≤ (63 : ℝ) / 25 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
  have hy2l : (2 : ℝ) ≤ Real.sqrt x2 := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hy2h : Real.sqrt x2 ≤ (63 : ℝ) / 25 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
  have hy3l : (2 : ℝ) ≤ Real.sqrt x3 := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hy3h : Real.sqrt x3 ≤ (63 : ℝ) / 25 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
  by_cases hsplit : Real.sqrt x1 ≤ (60 : ℝ) / 25
  · exact taudX_or_deltaX_of_combo (c := ((0 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) (by norm_num)
      h1l' h1h' h2l' h2h' h3l' h3h' h4l' h4h'
      (combo468_pos_of_cert (a1 := 50) (w1 := 10) (cNum := 0) (cDen := 1)
        (by norm_num) (by norm_num) cert_leaf1 (y1 := Real.sqrt x1)
        (by norm_num; linarith) (by norm_num; linarith) hy2l hy2h hy3l hy3h)
  · exact taudX_or_deltaX_of_combo (c := ((1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ)) (by norm_num)
      h1l' h1h' h2l' h2h' h3l' h3h' h4l' h4h'
      (combo468_pos_of_cert (a1 := 60) (w1 := 3) (cNum := 1) (cDen := 4)
        (by norm_num) (by norm_num) cert_leaf2 (y1 := Real.sqrt x1)
        (by norm_num; linarith) (by norm_num; linarith) hy2l hy2h hy3l hy3h)

end Kepler.Nli.Slim.T11_4680581274_1x
