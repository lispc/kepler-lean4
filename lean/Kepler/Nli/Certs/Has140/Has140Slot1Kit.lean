/-
Kepler.Nli.Has140.Has140Slot1Kit — lane `t11-has1-has140-close-w1` (2026-12-10).

Lightweight extension kit on top of landed `Has140CloseKit` closing ALL 14 remaining
`T11-has1` open sorrys (`7550003505_{i}_{j}_{k}` with at least one `1`-slot):

1. Ten small kernel-reflected `BernPoly` certificates (25–75 terms each):
   - `U1_208` & `L0_208` for `slot0_m4` (needed only by `0_0_1`);
   - `P3915_Lmin_{3374, 3375}`: `targetP3d(3.915^2, Lmin(y1,y3)^2, 3.01^2) > 0` on ALL of `[2,2.52]^3`,
     where `Lmin(a,b) = 0.68 + 0.59*(a+b)` lies below every active `{0, 3, 4}`-slot!
     Consequence: ALL 12 debts having at least one `{0, 3, 4}`-slot flatten every `1`-slot
     unconditionally down to `3.01` with ZERO `1hi` strips!
   - `P3915_O1_{3374, 3375}` (`y1 ≤ 2.34`) & `P3915_O2_{3374, 3375}` (`y2 ≥ 2.26`):
     outside corner `C4 = [2.34, 2.52] × [2, 2.26]^2`, every `1`-slot flattens down to `3.01`.
   - `eulerAX_C4`: `eulerAX(y1^2, y2^2, y3^2, 3.915^2, 3.01^2, 3.01^2) > 0` on `C4`,
     giving both `deltaX > 0` (via landed `deltaSupply782`) and `eulerAX ≥ 0` on `[3.01, 3.915]`
     for the ONLY two debts that ever enter `1hi` (`1_2_2` and `1_1_2`).
2. Quasiconcavity endpoint push for `1`-slots on `C4` using landed `targetP3d_concave_x4'`.
3. Public `checkTreeRec_sound_box` + `StripHoldsC4` lifters reusing `Has140Core`/`Has140Align`
   with ZERO edits to any landed `Has140` file.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Has140.Has140CloseKit

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

namespace Kepler.Nli.Has140.Slot1Kit

open Kepler.Text
open Kepler.Nli.Engines.BernPoly
open Kepler.Nli.Has140
open Kepler.Nli.Has140.Core
open Kepler.Nli.Has140.CloseKit

/-! ## 1. `BernPoly` prerequisites (25–75 terms each) -/

private theorem evalPoly_deltaXP {n : ℕ} (X1 X2 X3 X4 X5 X6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (deltaXP X1 X2 X3 X4 X5 X6) t =
      deltaX (evalPoly X1 t) (evalPoly X2 t) (evalPoly X3 t)
             (evalPoly X4 t) (evalPoly X5 t) (evalPoly X6 t) := by
  unfold deltaXP deltaX
  simp only [evalPoly_add, evalPoly_sub, evalPoly_neg, evalPoly_mul]
  ring

private theorem evalPoly_deltaX4P {n : ℕ} (X1 X2 X3 X4 X5 X6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (deltaX4P X1 X2 X3 X4 X5 X6) t =
      deltaX4 (evalPoly X1 t) (evalPoly X2 t) (evalPoly X3 t)
              (evalPoly X4 t) (evalPoly X5 t) (evalPoly X6 t) := by
  unfold deltaX4P deltaX4
  simp only [evalPoly_add, evalPoly_sub, evalPoly_neg, evalPoly_mul]
  ring

private theorem evalPoly_upsXP {n : ℕ} (A B C : Poly n) (t : Fin n → ℝ) :
    evalPoly (upsXP A B C) t =
      upsX (evalPoly A t) (evalPoly B t) (evalPoly C t) := by
  unfold upsXP upsX
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const]
  push_cast
  ring

private theorem unit_param_bounds {a w D y : ℝ} (hD : 0 < D) (hw : 0 < w)
    (hlo : a / D ≤ y) (hhi : y ≤ (a + w) / D) :
    (0 ≤ (D * y - a) / w ∧ (D * y - a) / w ≤ 1) ∧
    (a + w * ((D * y - a) / w)) / D = y := by
  have h1 : a ≤ D * y := by linarith [(div_le_iff₀ hD).mp hlo]
  have h2 : D * y ≤ a + w := by linarith [(le_div_iff₀ hD).mp hhi]
  refine ⟨⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith)⟩, ?_⟩
  have hD' := ne_of_gt hD; have hw' := ne_of_gt hw
  field_simp [hD', hw']
  ring

/-! ### 1a. `s = 2.08` (`2.08^2 = 2704/625`) for `slot0_m4` (`0_0_1`) -/

theorem cert_U1_208 : allPos (polyToUB (pTrim (u1Poly 2704 625))) = true := by decide
theorem cert_L0_208 : allPos (polyToUB (pTrim (earAffPoly 1 2704 625 156 46 0))) = true := by decide

theorem neg_deltaX4_ear_pos_208 {a b t : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (ht1 : 3.01 ≤ t) (ht2 : t ≤ 3.915) :
    0 < -deltaX4 ((2.08 : ℝ) ^ 2) (a * a) (b * b) (t * t) 4 4 := by
  have hpa := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := a)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hpb := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := b)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hpt := unit_param_bounds (a := 602) (w := 181) (D := 200) (y := t)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  let u : Fin 3 → ℝ := ![(25 * a - 50) / 13, (25 * b - 50) / 13, (200 * t - 602) / 181]
  have hu : ∀ i : Fin 3, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hpa.1
    · exact hpb.1
    · exact hpt.1
  have hpos := evalPoly_pos_of_bern (u1Poly 2704 625) u cert_U1_208 hu
  have heval : evalPoly (u1Poly 2704 625) u =
      ((40000 : ℝ) * 625) ^ 2 * (-deltaX4 ((2.08 : ℝ) ^ 2) (a * a) (b * b) (t * t) 4 4) := by
    unfold u1Poly
    rw [evalPoly_neg, evalPoly_deltaX4P]
    simp only [evalPoly_add, evalPoly_mul, evalPoly_const, evalPoly_var]
    have hu0 : u 0 = (25 * a - 50) / 13 := rfl
    have hu1 : u 1 = (25 * b - 50) / 13 := rfl
    have hu2 : u 2 = (200 * t - 602) / 181 := rfl
    rw [hu0, hu1, hu2]
    push_cast
    unfold deltaX4
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < ((40000 : ℝ) * 625) ^ 2 := by positivity
  exact (mul_pos_iff_of_pos_left hsc).mp hpos

theorem deltaEar_pos_at_L0_208 {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (156 / 100 : ℝ) + (46 / 100) * (a + b)
    0 < deltaX ((2.08 : ℝ) ^ 2) (a * a) (b * b) (L * L) 4 4 := by
  have hpa := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := a)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hpb := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := b)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  let u : Fin 2 → ℝ := ![(25 * a - 50) / 13, (25 * b - 50) / 13]
  have hu : ∀ i : Fin 2, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hpa.1
    · exact hpb.1
  have hpos := evalPoly_pos_of_bern (earAffPoly 1 2704 625 156 46 0) u cert_L0_208 hu
  have heval : evalPoly (earAffPoly 1 2704 625 156 46 0) u =
      ((6250000 : ℝ) * 625) ^ 3 *
        deltaX ((2.08 : ℝ) ^ 2) (a * a) (b * b)
          (((156 / 100 : ℝ) + (46 / 100) * (a + b)) *
           ((156 / 100 : ℝ) + (46 / 100) * (a + b))) 4 4 := by
    unfold earAffPoly
    simp only [evalPoly_mul, evalPoly_sub, evalPoly_const, evalPoly_deltaXP,
      evalPoly_add, evalPoly_var]
    have hu0 : u 0 = (25 * a - 50) / 13 := rfl
    have hu1 : u 1 = (25 * b - 50) / 13 := rfl
    rw [hu0, hu1]
    push_cast
    unfold deltaX
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < ((6250000 : ℝ) * 625) ^ 3 := by positivity
  exact (mul_pos_iff_of_pos_left hsc).mp hpos

/-! ### 1b. `targetP3d(3.915^2, 3.01^2, 3.01^2) > 0` outside corner `C4` -/

/-- Integer polynomial equal to `500000 * 50 * 40000^2 * p3dParam (cN/10000) (3.915^2) (3.01^2) (3.01^2) y1 y2 y3`
on `y_i = (a_i + w_i * u_i) / 50`. -/
def p3d3915BoxPoly (a1 w1 a2 w2 a3 w3 cN : ℤ) : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst a1) (pMul (pConst w1) (pVar 0))
  let Y2 : Poly 3 := pAdd (pConst a2) (pMul (pConst w2) (pVar 1))
  let Y3 : Poly 3 := pAdd (pConst a3) (pMul (pConst w3) (pVar 2))
  let R1 : Poly 3 := pAdd (pConst 500000) (pMul (pConst cN) (pSub Y1 (pConst 100)))
  let R2 : Poly 3 := pAdd (pConst 500000) (pMul (pConst cN) (pSub Y2 (pConst 100)))
  let R3 : Poly 3 := pAdd (pConst 500000) (pMul (pConst cN) (pSub Y3 (pConst 100)))
  let X1 : Poly 3 := pMul (pConst 16) (pMul Y1 Y1)
  let X2 : Poly 3 := pMul (pConst 16) (pMul Y2 Y2)
  let X3 : Poly 3 := pMul (pConst 16) (pMul Y3 Y3)
  let X4 : Poly 3 := pConst 613089
  let X301 : Poly 3 := pConst 362404
  pSub (pSub (pMul (pMul R1 Y1) (upsXP X2 X3 X4))
             (pMul (pMul R2 Y2) (deltaX4P X3 X1 X2 X301 X4 X301)))
       (pMul (pMul R3 Y3) (deltaX4P X2 X3 X1 X301 X301 X4))

theorem cert_P3915_O1_3374 : allPos (polyToUB (pTrim (p3d3915BoxPoly 100 17 100 26 100 26 3374))) = true := by decide
theorem cert_P3915_O1_3375 : allPos (polyToUB (pTrim (p3d3915BoxPoly 100 17 100 26 100 26 3375))) = true := by decide
theorem cert_P3915_O2_3374 : allPos (polyToUB (pTrim (p3d3915BoxPoly 100 26 113 13 100 26 3374))) = true := by decide
theorem cert_P3915_O2_3375 : allPos (polyToUB (pTrim (p3d3915BoxPoly 100 26 113 13 100 26 3375))) = true := by decide

private theorem p3d3915Box_of_bern {a1 w1 a2 w2 a3 w3 cN : ℤ}
    (hw1 : (0 : ℝ) < (w1 : ℝ)) (hw2 : (0 : ℝ) < (w2 : ℝ)) (hw3 : (0 : ℝ) < (w3 : ℝ))
    (hcert : allPos (polyToUB (pTrim (p3d3915BoxPoly a1 w1 a2 w2 a3 w3 cN))) = true)
    {y1 y2 y3 : ℝ}
    (h1l : (a1 : ℝ) / 50 ≤ y1) (h1h : y1 ≤ ((a1 : ℝ) + (w1 : ℝ)) / 50)
    (h2l : (a2 : ℝ) / 50 ≤ y2) (h2h : y2 ≤ ((a2 : ℝ) + (w2 : ℝ)) / 50)
    (h3l : (a3 : ℝ) / 50 ≤ y3) (h3h : y3 ≤ ((a3 : ℝ) + (w3 : ℝ)) / 50) :
    0 < p3dParam ((cN : ℝ) / 10000) ((3.915 : ℝ) * 3.915) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
  have hp1 := unit_param_bounds (a := (a1 : ℝ)) (w := (w1 : ℝ)) (D := 50) (y := y1) (by norm_num) hw1 h1l h1h
  have hp2 := unit_param_bounds (a := (a2 : ℝ)) (w := (w2 : ℝ)) (D := 50) (y := y2) (by norm_num) hw2 h2l h2h
  have hp3 := unit_param_bounds (a := (a3 : ℝ)) (w := (w3 : ℝ)) (D := 50) (y := y3) (by norm_num) hw3 h3l h3h
  let u : Fin 3 → ℝ := ![(50 * y1 - (a1 : ℝ)) / (w1 : ℝ), (50 * y2 - (a2 : ℝ)) / (w2 : ℝ), (50 * y3 - (a3 : ℝ)) / (w3 : ℝ)]
  have hu : ∀ i : Fin 3, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hp1.1
    · exact hp2.1
    · exact hp3.1
  have hpos := evalPoly_pos_of_bern (p3d3915BoxPoly a1 w1 a2 w2 a3 w3 cN) u hcert hu
  have heval : evalPoly (p3d3915BoxPoly a1 w1 a2 w2 a3 w3 cN) u =
      (500000 : ℝ) * 50 * (40000 : ℝ) ^ 2 *
        p3dParam ((cN : ℝ) / 10000) ((3.915 : ℝ) * 3.915) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
    unfold p3d3915BoxPoly p3dParam
    simp only [evalPoly_sub, evalPoly_mul, evalPoly_upsXP, evalPoly_deltaX4P,
      evalPoly_add, evalPoly_const, evalPoly_var]
    have hu0 : u 0 = (50 * y1 - (a1 : ℝ)) / (w1 : ℝ) := rfl
    have hu1 : u 1 = (50 * y2 - (a2 : ℝ)) / (w2 : ℝ) := rfl
    have hu2 : u 2 = (50 * y3 - (a3 : ℝ)) / (w3 : ℝ) := rfl
    rw [hu0, hu1, hu2]
    have hne1 := ne_of_gt hw1; have hne2 := ne_of_gt hw2; have hne3 := ne_of_gt hw3
    push_cast
    unfold upsX deltaX4
    field_simp [hne1, hne2, hne3]
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < (500000 : ℝ) * 50 * (40000 : ℝ) ^ 2 := by positivity
  exact (mul_pos_iff_of_pos_left hsc).mp hpos

private theorem p3dParam_interp {cLy x4 x5 x6 y1 y2 y3 : ℝ}
    (hc1 : (3374 / 10000 : ℝ) ≤ cLy) (hc2 : cLy ≤ (3375 / 10000 : ℝ))
    (hlo : 0 < p3dParam (3374 / 10000) x4 x5 x6 y1 y2 y3)
    (hhi : 0 < p3dParam (3375 / 10000) x4 x5 x6 y1 y2 y3) :
    0 < p3dParam cLy x4 x5 x6 y1 y2 y3 := by
  have hlin : (1 / 10000 : ℝ) * p3dParam cLy x4 x5 x6 y1 y2 y3 =
      ((3375 / 10000 : ℝ) - cLy) * p3dParam (3374 / 10000) x4 x5 x6 y1 y2 y3 +
      (cLy - (3374 / 10000 : ℝ)) * p3dParam (3375 / 10000) x4 x5 x6 y1 y2 y3 := by
    unfold p3dParam; ring
  have h1' : 0 ≤ ((3375 / 10000 : ℝ) - cLy) * p3dParam (3374 / 10000) x4 x5 x6 y1 y2 y3 :=
    mul_nonneg (by linarith) hlo.le
  rcases eq_or_lt_of_le hc1 with rfl | hgt
  · linarith
  · have : 0 < (cLy - (3374 / 10000 : ℝ)) * p3dParam (3375 / 10000) x4 x5 x6 y1 y2 y3 :=
      mul_pos (by linarith) hhi
    linarith

theorem p3dParam_3915_O1_pos {cLy y1 y2 y3 : ℝ}
    (hc1 : (3374 / 10000 : ℝ) ≤ cLy) (hc2 : cLy ≤ (3375 / 10000 : ℝ))
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.34) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) :
    0 < p3dParam cLy ((3.915 : ℝ) * 3.915) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
  apply p3dParam_interp hc1 hc2
  · have h := p3d3915Box_of_bern (a1 := 100) (w1 := 17) (a2 := 100) (w2 := 26) (a3 := 100) (w3 := 26) (cN := 3374)
      (y1 := y1) (y2 := y2) (y3 := y3)
      (by norm_num) (by norm_num) (by norm_num) cert_P3915_O1_3374
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    push_cast at h; exact h
  · have h := p3d3915Box_of_bern (a1 := 100) (w1 := 17) (a2 := 100) (w2 := 26) (a3 := 100) (w3 := 26) (cN := 3375)
      (y1 := y1) (y2 := y2) (y3 := y3)
      (by norm_num) (by norm_num) (by norm_num) cert_P3915_O1_3375
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    push_cast at h; exact h

theorem p3dParam_3915_O2_pos {cLy y1 y2 y3 : ℝ}
    (hc1 : (3374 / 10000 : ℝ) ≤ cLy) (hc2 : cLy ≤ (3375 / 10000 : ℝ))
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2.26 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) :
    0 < p3dParam cLy ((3.915 : ℝ) * 3.915) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
  apply p3dParam_interp hc1 hc2
  · have h := p3d3915Box_of_bern (a1 := 100) (w1 := 26) (a2 := 113) (w2 := 13) (a3 := 100) (w3 := 26) (cN := 3374)
      (y1 := y1) (y2 := y2) (y3 := y3)
      (by norm_num) (by norm_num) (by norm_num) cert_P3915_O2_3374
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    push_cast at h; exact h
  · have h := p3d3915Box_of_bern (a1 := 100) (w1 := 26) (a2 := 113) (w2 := 13) (a3 := 100) (w3 := 26) (cN := 3375)
      (y1 := y1) (y2 := y2) (y3 := y3)
      (by norm_num) (by norm_num) (by norm_num) cert_P3915_O2_3375
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    push_cast at h; exact h

/-! ### 1c. `targetP3d(3.915^2, Lmin(y1,y3)^2, 3.01^2) > 0` on ALL of `[2,2.52]^3` -/

/-- Universal affine lower bound `Lmin(a,b) = 0.68 + 0.59*(a+b)` lying below EVERY active `{0,3,4}`-slot. -/
noncomputable def affLmin (a b : ℝ) : ℝ := (68 / 100 : ℝ) + (59 / 100) * (a + b)

def p3d3915LminPoly (cN : ℤ) : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 0))
  let Y2 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 1))
  let Y3 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 2))
  let R1 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 0))
  let R2 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 1))
  let R3 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 2))
  let X1 : Poly 3 := pMul (pConst 40000) (pMul Y1 Y1)
  let X2 : Poly 3 := pMul (pConst 40000) (pMul Y2 Y2)
  let X3 : Poly 3 := pMul (pConst 40000) (pMul Y3 Y3)
  let X4 : Poly 3 := pConst 383180625
  let L5 : Poly 3 := pAdd (pConst 1700) (pMul (pConst 59) (pAdd Y1 Y3))
  let X5 : Poly 3 := pMul (pConst 4) (pMul L5 L5)
  let X6 : Poly 3 := pConst 226502500
  pSub (pSub (pMul (pMul R1 Y1) (upsXP X2 X3 X4))
             (pMul (pMul R2 Y2) (deltaX4P X3 X1 X2 X6 X4 X5)))
       (pMul (pMul R3 Y3) (deltaX4P X2 X3 X1 X5 X6 X4))

theorem cert_P3915_Lmin_3374 : allPos (polyToUB (pTrim (p3d3915LminPoly 3374))) = true := by decide
theorem cert_P3915_Lmin_3375 : allPos (polyToUB (pTrim (p3d3915LminPoly 3375))) = true := by decide

private theorem p3d3915Lmin_of_bern {cN : ℤ}
    (hcert : allPos (polyToUB (pTrim (p3d3915LminPoly cN))) = true)
    {y1 y2 y3 : ℝ} (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52)
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52) (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) :
    0 < p3dParam ((cN : ℝ) / 10000) ((3.915 : ℝ) * 3.915)
          (affLmin y1 y3 * affLmin y1 y3) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
  have hp1 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y1)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hp2 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y2)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hp3 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y3)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  let u : Fin 3 → ℝ := ![(25 * y1 - 50) / 13, (25 * y2 - 50) / 13, (25 * y3 - 50) / 13]
  have hu : ∀ i : Fin 3, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hp1.1
    · exact hp2.1
    · exact hp3.1
  have hpos := evalPoly_pos_of_bern (p3d3915LminPoly cN) u hcert hu
  have heval : evalPoly (p3d3915LminPoly cN) u =
      (250000 : ℝ) * 25 * (25000000 : ℝ) ^ 2 *
        p3dParam ((cN : ℝ) / 10000) ((3.915 : ℝ) * 3.915)
          (affLmin y1 y3 * affLmin y1 y3) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
    unfold p3d3915LminPoly p3dParam affLmin
    simp only [evalPoly_sub, evalPoly_mul, evalPoly_upsXP, evalPoly_deltaX4P,
      evalPoly_add, evalPoly_const, evalPoly_var]
    have hu0 : u 0 = (25 * y1 - 50) / 13 := rfl
    have hu1 : u 1 = (25 * y2 - 50) / 13 := rfl
    have hu2 : u 2 = (25 * y3 - 50) / 13 := rfl
    rw [hu0, hu1, hu2]
    push_cast
    unfold upsX deltaX4
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < (250000 : ℝ) * 25 * (25000000 : ℝ) ^ 2 := by positivity
  exact (mul_pos_iff_of_pos_left hsc).mp hpos

theorem p3dParam_3915_Lmin_pos {cLy y1 y2 y3 : ℝ}
    (hc1 : (3374 / 10000 : ℝ) ≤ cLy) (hc2 : cLy ≤ (3375 / 10000 : ℝ))
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) :
    0 < p3dParam cLy ((3.915 : ℝ) * 3.915)
          (affLmin y1 y3 * affLmin y1 y3) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
  apply p3dParam_interp hc1 hc2
  · have h := p3d3915Lmin_of_bern cert_P3915_Lmin_3374 h1 h1h h2 h2h h3 h3h
    push_cast at h; exact h
  · have h := p3d3915Lmin_of_bern cert_P3915_Lmin_3375 h1 h1h h2 h2h h3 h3h
    push_cast at h; exact h

/-! ### 1d. `eulerAX(y1^2, y2^2, y3^2, 3.915^2, 3.01^2, 3.01^2) > 0` on corner `C4` -/

def eulerAXC4Poly : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst 117) (pMul (pConst 9) (pVar 0))
  let Y2 : Poly 3 := pAdd (pConst 100) (pMul (pConst 13) (pVar 1))
  let Y3 : Poly 3 := pAdd (pConst 100) (pMul (pConst 13) (pVar 2))
  let X1 : Poly 3 := pMul (pConst 16) (pMul Y1 Y1)
  let X2 : Poly 3 := pMul (pConst 16) (pMul Y2 Y2)
  let X3 : Poly 3 := pMul (pConst 16) (pMul Y3 Y3)
  pAdd (pAdd (pMul (pConst 32) (pMul (pMul Y1 Y2) Y3))
             (pMul Y1 (pSub (pAdd X2 X3) (pConst 613089))))
       (pAdd (pMul Y2 (pSub (pAdd X1 X3) (pConst 362404)))
             (pMul Y3 (pSub (pAdd X1 X2) (pConst 362404))))

theorem cert_eulerAX_C4 : allPos (polyToUB (pTrim eulerAXC4Poly)) = true := by decide

/-- Negative control: `eulerAX` on `[2, 2.52]^3` at `(3.915, 3.01, 3.01)` is NOT positive. -/
theorem nc_bad_P3915_full :
    allPos (polyToUB (pTrim (p3d3915BoxPoly 100 26 100 26 100 26 3374))) = false := by decide

theorem eulerAX_C4_pos {y1 y2 y3 : ℝ}
    (h1 : 2.34 ≤ y1) (h1h : y1 ≤ 2.52)
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.26)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.26) :
    0 < eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
          ((3.915 : ℝ) * 3.915) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) := by
  have hp1 := unit_param_bounds (a := 117) (w := 9) (D := 50) (y := y1)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hp2 := unit_param_bounds (a := 100) (w := 13) (D := 50) (y := y2)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hp3 := unit_param_bounds (a := 100) (w := 13) (D := 50) (y := y3)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  let u : Fin 3 → ℝ := ![(50 * y1 - 117) / 9, (50 * y2 - 100) / 13, (50 * y3 - 100) / 13]
  have hu : ∀ i : Fin 3, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hp1.1
    · exact hp2.1
    · exact hp3.1
  have hpos := evalPoly_pos_of_bern eulerAXC4Poly u cert_eulerAX_C4 hu
  have heval : evalPoly eulerAXC4Poly u =
      (4000000 : ℝ) *
        eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
          ((3.915 : ℝ) * 3.915) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) := by
    unfold eulerAXC4Poly eulerAX_t11
    rw [Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ y1),
        Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ y2),
        Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ y3)]
    simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
    have hu0 : u 0 = (50 * y1 - 117) / 9 := rfl
    have hu1 : u 1 = (50 * y2 - 100) / 13 := rfl
    have hu2 : u 2 = (50 * y3 - 100) / 13 := rfl
    rw [hu0, hu1, hu2]
    push_cast
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < (4000000 : ℝ) := by positivity
  exact (mul_pos_iff_of_pos_left hsc).mp hpos

/-! ## 2. New `StripSlot` definitions & `slot0_m4` router -/

def slot_1lo : StripSlot := ⟨⟨301, 99⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def slot_1hi : StripSlot := ⟨⟨783, 199⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def slot_0a1 : StripSlot := ⟨⟨39, 24⟩, ⟨23, 49⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def slot_0a2 : StripSlot := ⟨⟨147, 99⟩, ⟨47, 99⟩, ⟨-11, 12⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

theorem slotY_1lo (a b : ℝ) : slotY slot_1lo a b = (3.01 : ℝ) := by
  unfold slotY slot_1lo cqrToR; norm_num

theorem slotD_1lo (a b : ℝ) : slotD slot_1lo a b = (0 : ℝ) := by
  unfold slotD slot_1lo cqrToR; norm_num

theorem slotY_1hi (a b : ℝ) : slotY slot_1hi a b = (3.915 : ℝ) := by
  unfold slotY slot_1hi cqrToR; norm_num

theorem slotD_1hi (a b : ℝ) : slotD slot_1hi a b = (0 : ℝ) := by
  unfold slotD slot_1hi cqrToR; norm_num

theorem r755D234_eq_1 (y1 y2 y3 y4 y5 y6 : ℝ) : r755D234_t11 1 y1 y2 y3 y4 y5 y6 = 0 := rfl
theorem r755D126_eq_1 (y1 y2 y3 y4 y5 y6 : ℝ) : r755D126_t11 1 y1 y2 y3 y4 y5 y6 = 0 := rfl
theorem r755D135_eq_1 (y1 y2 y3 y4 y5 y6 : ℝ) : r755D135_t11 1 y1 y2 y3 y4 y5 y6 = 0 := rfl

private theorem flatTerm_t11_208 : flatTerm_t11 2.08 = (-11 / 13 : ℝ) * sol0 := by
  unfold flatTerm_t11 h0
  have h : ((2.08 : ℝ) - 2 * 1.26) / (2 * 1.26 - 2) = (-11 / 13 : ℝ) := by norm_num
  rw [mul_div_assoc, h, mul_comm]

theorem earLower_slot0_m4 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde4 : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde6 : deltaX ((2.52 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4 ≤ 0) :
    let D0 := flatTermX_t11 (edge2FlatDX1_t11 0 (a * a) (b * b) (y * y) 4 4)
    EarLower slot_0a1 a b y D0 ∨ EarLower slot_0a2 a b y D0 ∨
    EarLower slot_0b a b y D0 ∨ EarLower slot_0c a b y D0 := by
  rcases le_total (deltaX ((2.08 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4) 0 with hd0 | hd0
  · left
    have hY : slotY slot_0a1 a b = (156 / 100 : ℝ) + (46 / 100) * (a + b) := by
      unfold slotY slot_0a1 cqrToR; norm_num
    have hSD : slotD slot_0a1 a b = (-1 : ℝ) * sol0 := by
      unfold slotD slot_0a1 cqrToR; norm_num
    have hL1 : (3.01 : ℝ) ≤ (156 / 100 : ℝ) + (46 / 100) * (a + b) := by linarith
    have hL2 : (156 / 100 : ℝ) + (46 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
    have hLy := ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_208 ha1 ha2 hb1 hb2 ht1 ht2)
      hy1 hy2 hL1 hL2 hd0 (deltaEar_pos_at_L0_208 ha1 ha2 hb1 hb2)
    have hft := flatTermX_edge2_ge (s0 := 2) (x4 := y * y) (by norm_num) (by nlinarith)
      (by norm_num; exact hde4)
    have hval : flatTerm_t11 2 = (-1 : ℝ) * sol0 := by unfold flatTerm_t11 h0; ring
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hLy, by rw [hSD]; linarith⟩
  · rcases earLower_slot0_m3 ha1 ha2 hb1 hb2 hy1 hy2 hde4 hde6 with h3a | h3b | h3c
    · right; left
      have hY : slotY slot_0a2 a b = slotY slot_0a a b := by
        unfold slotY slot_0a2 slot_0a; rfl
      have hSD : slotD slot_0a2 a b = (-11 / 13 : ℝ) * sol0 := by
        unfold slotD slot_0a2 cqrToR; norm_num
      have hft := flatTermX_edge2_ge (s0 := 2.08) (x4 := y * y) (by norm_num) (by nlinarith) hd0
      exact ⟨by rw [hY]; exact h3a.1, by rw [hY]; exact h3a.2.1,
        by rw [hSD]; linarith [flatTerm_t11_208, hft]⟩
    · exact Or.inr (Or.inr (Or.inl h3b))
    · exact Or.inr (Or.inr (Or.inr h3c))

/-! ## 3. Universal `1`-slot flattening via `affLmin` and `C4` quasiconcavity -/

theorem affLmin_le_of_slot4 {a b y : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hlo : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hhi : deltaX 4 (a * a) (b * b) (y * y) 4 4 ≤ 16) :
    affLmin a b ≤ y := by
  have hr := (route_slot4 ha1 ha2 hb1 hb2 hy1 hy2 hlo hhi).2
  unfold affLmin; linarith

theorem affLmin_le_of_slot3 {a b y : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hlo : 16 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hhi : deltaX 4 (a * a) (b * b) (y * y) 4 4 ≤ 100) :
    affLmin a b ≤ y := by
  have hr := (route_slot3_m1 ha1 ha2 hb1 hb2 hy1 hy2 hlo hhi).2.1
  unfold affLmin; linarith

theorem affLmin_le_of_slot0 {a b y : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde4 : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde6 : deltaX ((2.52 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4 ≤ 0) :
    affLmin a b ≤ y := by
  have hr := (route_slot0_m1 ha1 ha2 hb1 hb2 hy1 hy2 hde4 hde6).2.1
  unfold affLmin; linarith

private theorem targetP3d_eq_p3dParam' (x4 x5 x6 y1 y2 y3 : ℝ) :
    targetP3d x4 x5 x6 ![y1, y2, y3] = p3dParam (const1 * (25 / 13 : ℝ)) x4 x5 x6 y1 y2 y3 := by
  unfold targetP3d p3dParam upsX deltaX4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem p3dParam_swap23 (cLy x4 x5 x6 y1 y2 y3 : ℝ) :
    p3dParam cLy x4 x6 x5 y1 y3 y2 = p3dParam cLy x4 x5 x6 y1 y2 y3 := by
  unfold p3dParam upsX deltaX4; ring

private theorem p3dParam_sub_base2 (cLy x4 x5 x6 b5 b6 y1 y2 y3 : ℝ) :
    p3dParam cLy x4 x5 x6 y1 y2 y3 - p3dParam cLy x4 b5 b6 y1 y2 y3 =
      (x5 - b5) * (2 * (1 + cLy * (y3 - 2)) * y3 * (y2 * y2) +
                   (1 + cLy * (y2 - 2)) * y2 * (x4 - y2 * y2 - y3 * y3)) +
      (x6 - b6) * (2 * (1 + cLy * (y2 - 2)) * y2 * (y3 * y3) +
                   (1 + cLy * (y3 - 2)) * y3 * (x4 - y2 * y2 - y3 * y3)) := by
  unfold p3dParam upsX deltaX4; ring

private theorem targetP3d_mono_x56 {y1 y2 y3 t b5 b6 y5 y6 : ℝ}
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52) (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (ht1 : 3.01 ≤ t) (hb5 : 0 ≤ b5) (h5 : b5 ≤ y5) (hb6 : 0 ≤ b6) (h6 : b6 ≤ y6) :
    targetP3d (t * t) (b5 * b5) (b6 * b6) ![y1, y2, y3] ≤
      targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] := by
  obtain ⟨hc1, hc2⟩ := cLy_bounds
  set cLy := const1 * (25 / 13 : ℝ)
  rw [targetP3d_eq_p3dParam', targetP3d_eq_p3dParam']
  have hsub := p3dParam_sub_base2 cLy (t * t) (y5 * y5) (y6 * y6) (b5 * b5) (b6 * b6) y1 y2 y3
  have hd5 := p3dParam_dPdx5_pos hc1 hc2 h2 h2h h3 h3h
  have hd6 := p3dParam_dPdx5_pos hc1 hc2 h3 h3h h2 h2h
  have hr2y2 : 0 ≤ (1 + cLy * (y2 - 2)) * y2 := by nlinarith
  have hr3y3 : 0 ≤ (1 + cLy * (y3 - 2)) * y3 := by nlinarith
  have hxt : (3.01 : ℝ) * 3.01 ≤ t * t := by nlinarith
  have hcoeff5 : 0 < 2 * (1 + cLy * (y3 - 2)) * y3 * (y2 * y2) +
      (1 + cLy * (y2 - 2)) * y2 * (t * t - y2 * y2 - y3 * y3) := by nlinarith
  have hcoeff6 : 0 < 2 * (1 + cLy * (y2 - 2)) * y2 * (y3 * y3) +
      (1 + cLy * (y3 - 2)) * y3 * (t * t - y2 * y2 - y3 * y3) := by nlinarith
  have hx5 : b5 * b5 ≤ y5 * y5 := by nlinarith
  have hx6 : b6 * b6 ≤ y6 * y6 := by nlinarith
  have ht5 : 0 ≤ (y5 * y5 - b5 * b5) *
      (2 * (1 + cLy * (y3 - 2)) * y3 * (y2 * y2) +
       (1 + cLy * (y2 - 2)) * y2 * (t * t - y2 * y2 - y3 * y3)) :=
    mul_nonneg (by linarith) hcoeff5.le
  have ht6 : 0 ≤ (y6 * y6 - b6 * b6) *
      (2 * (1 + cLy * (y2 - 2)) * y2 * (y3 * y3) +
       (1 + cLy * (y3 - 2)) * y3 * (t * t - y2 * y2 - y3 * y3)) :=
    mul_nonneg (by linarith) hcoeff6.le
  linarith

private theorem targetP3d_pos_interval_of_hi {y1 y2 y3 y5 y6 t : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) (h5 : 3.01 ≤ y5) (h6 : 3.01 ≤ y6)
    (ht1 : 3.01 ≤ t) (ht2 : t ≤ 3.915)
    (hhi : 0 < targetP3d ((3.915 : ℝ) * 3.915) (y5 * y5) (y6 * y6) ![y1, y2, y3]) :
    0 < targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] := by
  obtain ⟨hc1, hc2⟩ := cLy_bounds
  have hlo0 : 0 < targetP3d ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] := by
    rw [targetP3d_eq_p3dParam']; exact p3dParam_lo_pos hc1 hc2 h1 h1h h2 h2h h3 h3h
  have hlo : 0 < targetP3d ((3.01 : ℝ) * 3.01) (y5 * y5) (y6 * y6) ![y1, y2, y3] :=
    lt_of_lt_of_le hlo0 (targetP3d_mono_x56 h2 h2h h3 h3h le_rfl (by norm_num) h5 (by norm_num) h6)
  have hc2_nn : 0 ≤ (1 + const1 * (25 / 13 : ℝ) * (y1 - 2)) * y1 := by
    have hr : 0 ≤ 1 + const1 * (25 / 13 : ℝ) * (y1 - 2) := by nlinarith
    nlinarith
  exact concave_quad_pos' (a := (3.01 : ℝ) * 3.01) (b := (3.915 : ℝ) * 3.915)
    (by norm_num) ⟨by nlinarith, by nlinarith⟩ hlo hhi hc2_nn
    (targetP3d_concave_x4' _ _ _ _ _ ![y1, y2, y3])

theorem targetP3d_pos_of_Lmin {y1 y2 y3 y5 y6 t : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) (h5 : 3.01 ≤ y5) (h6 : 3.01 ≤ y6)
    (ht1 : 3.01 ≤ t) (ht2 : t ≤ 3.915)
    (hLmin : affLmin y1 y3 ≤ y5 ∨ affLmin y1 y2 ≤ y6) :
    0 < targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] := by
  obtain ⟨hc1, hc2⟩ := cLy_bounds
  apply targetP3d_pos_interval_of_hi h1 h1h h2 h2h h3 h3h h5 h6 ht1 ht2
  rcases hLmin with h5m | h6m
  · have hb : 0 < targetP3d ((3.915 : ℝ) * 3.915) (affLmin y1 y3 * affLmin y1 y3) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] := by
      rw [targetP3d_eq_p3dParam']; exact p3dParam_3915_Lmin_pos hc1 hc2 h1 h1h h2 h2h h3 h3h
    exact lt_of_lt_of_le hb (targetP3d_mono_x56 h2 h2h h3 h3h (by norm_num)
      (by unfold affLmin; linarith) h5m (by norm_num) h6)
  · have hb : 0 < targetP3d ((3.915 : ℝ) * 3.915) ((3.01 : ℝ) * 3.01) (affLmin y1 y2 * affLmin y1 y2) ![y1, y2, y3] := by
      rw [targetP3d_eq_p3dParam', ← p3dParam_swap23]
      exact p3dParam_3915_Lmin_pos hc1 hc2 h1 h1h h3 h3h h2 h2h
    exact lt_of_lt_of_le hb (targetP3d_mono_x56 h2 h2h h3 h3h (by norm_num)
      (by norm_num) h5 (by unfold affLmin; linarith) h6m)

theorem targetP3d_pos_outside_C4 {y1 y2 y3 y5 y6 t : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) (h5 : 3.01 ≤ y5) (h6 : 3.01 ≤ y6)
    (ht1 : 3.01 ≤ t) (ht2 : t ≤ 3.915)
    (hout : y1 ≤ 2.34 ∨ 2.26 ≤ y2 ∨ 2.26 ≤ y3) :
    0 < targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] := by
  obtain ⟨hc1, hc2⟩ := cLy_bounds
  apply targetP3d_pos_interval_of_hi h1 h1h h2 h2h h3 h3h h5 h6 ht1 ht2
  have hbase : 0 < targetP3d ((3.915 : ℝ) * 3.915) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] := by
    rw [targetP3d_eq_p3dParam']
    rcases hout with h1c | h2c | h3c
    · exact p3dParam_3915_O1_pos hc1 hc2 h1 h1c h2 h2h h3 h3h
    · exact p3dParam_3915_O2_pos hc1 hc2 h1 h1h h2c h2h h3 h3h
    · rw [← p3dParam_swap23]; exact p3dParam_3915_O2_pos hc1 hc2 h1 h1h h3c h3h h2 h2h
  exact lt_of_lt_of_le hbase (targetP3d_mono_x56 h2 h2h h3 h3h (by norm_num) (by norm_num) h5 (by norm_num) h6)

private theorem sq_short {y : ℝ} (h1 : 2 ≤ y) (h2 : y ≤ 2.52) : (4 : ℝ) ≤ y * y ∧ y * y ≤ (6.3504 : ℝ) :=
  ⟨by nlinarith, by nlinarith⟩

private theorem sq_long {y : ℝ} (h1 : 3.01 ≤ y) (h2 : y ≤ 3.915) : (9 : ℝ) ≤ y * y ∧ y * y ≤ (15.328 : ℝ) :=
  ⟨by nlinarith, by nlinarith⟩

/-- One-shot `1`-slot flattening along `y4` given positive `targetP3d` on `[3.01, y4]`. -/
theorem flatten_slot1_y4_of_posP {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915)
    (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hP : ∀ t, 3.01 ≤ t → t ≤ y4 → 0 < targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3]) :
    taum y1 y2 y3 3.01 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) ((3.01 : ℝ) * 3.01) (y5 * y5) (y6 * y6) := by
  have hx1 := sq_short h1 h1h; have hx2 := sq_short h2 h2h; have hx3 := sq_short h3 h3h
  have hx5 := sq_long h5 h5h; have hx6 := sq_long h6 h6h
  have hE : ∀ t, 3.01 ≤ t → t ≤ y4 →
      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6) := by
    intro t ht1 ht2
    have e := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6)
      (by nlinarith) (u := t * t) (v := y4 * y4) (by nlinarith)
    linarith
  refine ⟨?_, hE 3.01 le_rfl h4⟩
  apply flatten_y4 (y4 := y4) (a := 3.01) (b := y4)
    h1 h1h h2 h2h h3 h3h h5 h5h h6 h6h le_rfl h4 h4h
  · intro t ht1 ht2
    have hxt := sq_long ht1 (le_trans ht2 h4h)
    exact deltaSupply782 _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
      hxt.1 hxt.2 hx5.1 hx5.2 hx6.1 hx6.2 (hE t ht1 ht2)
  · exact hP

theorem flatten_slot1_y5_of_posP {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915)
    (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hP : ∀ t, 3.01 ≤ t → t ≤ y5 → 0 < targetP3d (t * t) (y6 * y6) (y4 * y4) ![y2, y3, y1]) :
    taum y1 y2 y3 y4 3.01 y6 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) ((3.01 : ℝ) * 3.01) (y6 * y6) := by
  have hx1 := sq_short h1 h1h; have hx2 := sq_short h2 h2h; have hx3 := sq_short h3 h3h
  have hx4 := sq_long h4 h4h; have hx6 := sq_long h6 h6h
  have hE : ∀ t, 3.01 ≤ t → t ≤ y5 →
      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6) := by
    intro t ht1 ht2
    have e := eulerAX_anti_y5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y6 * y6)
      (by nlinarith) (u := t * t) (v := y5 * y5) (by nlinarith)
    linarith
  refine ⟨?_, hE 3.01 le_rfl h5⟩
  apply flatten_y5 (y5 := y5) (a := 3.01) (b := y5)
    h1 h1h h2 h2h h3 h3h h4 h4h h6 h6h le_rfl h5 h5h
  · intro t ht1 ht2
    have hxt := sq_long ht1 (le_trans ht2 h5h)
    have hD := deltaSupply782 _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
      hx4.1 hx4.2 hxt.1 hxt.2 hx6.1 hx6.2 (hE t ht1 ht2)
    rwa [deltaX_sigma]
  · exact hP

theorem flatten_slot1_y6_of_posP {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915)
    (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hP : ∀ t, 3.01 ≤ t → t ≤ y6 → 0 < targetP3d (t * t) (y4 * y4) (y5 * y5) ![y3, y1, y2]) :
    taum y1 y2 y3 y4 y5 3.01 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) ((3.01 : ℝ) * 3.01) := by
  have hx1 := sq_short h1 h1h; have hx2 := sq_short h2 h2h; have hx3 := sq_short h3 h3h
  have hx4 := sq_long h4 h4h; have hx5 := sq_long h5 h5h
  have hE : ∀ t, 3.01 ≤ t → t ≤ y6 →
      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (t * t) := by
    intro t ht1 ht2
    have e := eulerAX_anti_y6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
      (by nlinarith) (u := t * t) (v := y6 * y6) (by nlinarith)
    linarith
  refine ⟨?_, hE 3.01 le_rfl h6⟩
  apply flatten_y6 (y6 := y6) (a := 3.01) (b := y6)
    h1 h1h h2 h2h h3 h3h h4 h4h h5 h5h le_rfl h6 h6h
  · intro t ht1 ht2
    have hxt := sq_long ht1 (le_trans ht2 h6h)
    have hD := deltaSupply782 _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
      hx4.1 hx4.2 hx5.1 hx5.2 hxt.1 hxt.2 (hE t ht1 ht2)
    rwa [deltaX_sigma2]
  · exact hP

theorem flatten_slot1_y4_of_Lmin {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915) (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hLmin : affLmin y1 y3 ≤ y5 ∨ affLmin y1 y2 ≤ y6) :
    taum y1 y2 y3 3.01 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) ((3.01 : ℝ) * 3.01) (y5 * y5) (y6 * y6) :=
  flatten_slot1_y4_of_posP h1 h1h h2 h2h h3 h3h h4 h4h h5 h5h h6 h6h he
    (fun _ ht1 ht2 => targetP3d_pos_of_Lmin h1 h1h h2 h2h h3 h3h h5 h6 ht1 (le_trans ht2 h4h) hLmin)

theorem flatten_slot1_y5_of_Lmin {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915) (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hLmin : affLmin y1 y2 ≤ y6 ∨ affLmin y2 y3 ≤ y4) :
    taum y1 y2 y3 y4 3.01 y6 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) ((3.01 : ℝ) * 3.01) (y6 * y6) := by
  apply flatten_slot1_y5_of_posP h1 h1h h2 h2h h3 h3h h4 h4h h5 h5h h6 h6h he
  intro t ht1 ht2
  apply targetP3d_pos_of_Lmin h2 h2h h3 h3h h1 h1h h6 h4 ht1 (le_trans ht2 h5h)
  rcases hLmin with h6m | h4m
  · left; unfold affLmin at h6m ⊢; linarith
  · right; exact h4m

theorem flatten_slot1_y6_of_Lmin {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915) (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hLmin : affLmin y2 y3 ≤ y4 ∨ affLmin y1 y3 ≤ y5) :
    taum y1 y2 y3 y4 y5 3.01 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) ((3.01 : ℝ) * 3.01) := by
  apply flatten_slot1_y6_of_posP h1 h1h h2 h2h h3 h3h h4 h4h h5 h5h h6 h6h he
  intro t ht1 ht2
  apply targetP3d_pos_of_Lmin h3 h3h h1 h1h h2 h2h h4 h5 ht1 (le_trans ht2 h6h)
  rcases hLmin with h4m | h5m
  · left; unfold affLmin at h4m ⊢; linarith
  · right; unfold affLmin at h5m ⊢; linarith

theorem flatten_slot1_y4_outside_C4 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915) (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hout : y1 ≤ 2.34 ∨ 2.26 ≤ y2 ∨ 2.26 ≤ y3) :
    taum y1 y2 y3 3.01 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) ((3.01 : ℝ) * 3.01) (y5 * y5) (y6 * y6) :=
  flatten_slot1_y4_of_posP h1 h1h h2 h2h h3 h3h h4 h4h h5 h5h h6 h6h he
    (fun _ ht1 ht2 => targetP3d_pos_outside_C4 h1 h1h h2 h2h h3 h3h h5 h6 ht1 (le_trans ht2 h4h) hout)

theorem flatten_slot1_y6_outside_C6 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915) (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hout : y3 ≤ 2.34 ∨ 2.26 ≤ y1 ∨ 2.26 ≤ y2) :
    taum y1 y2 y3 y4 y5 3.01 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) ((3.01 : ℝ) * 3.01) :=
  flatten_slot1_y6_of_posP h1 h1h h2 h2h h3 h3h h4 h4h h5 h5h h6 h6h he
    (fun _ ht1 ht2 => targetP3d_pos_outside_C4 h3 h3h h1 h1h h2 h2h h4 h5 ht1 (le_trans ht2 h6h) hout)

/-! ### 3b. Quasiconcavity endpoint reduction on `C4` (used ONLY by `1_2_2` and `1_1_2`) -/

private theorem monoSeg_y4_nonneg {y1 y2 y3 y5 y6 a b : ℝ}
    (hy1 : 2 ≤ y1) (hy1h : y1 ≤ 2.52) (hy2 : 2 ≤ y2) (hy2h : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3h : y3 ≤ 2.52)
    (hy5 : 3.01 ≤ y5) (hy5h : y5 ≤ 3.915) (hy6 : 3.01 ≤ y6) (hy6h : y6 ≤ 3.915)
    (ha : 3.01 ≤ a) (hab : a ≤ b) (hbh : b ≤ 3.915)
    (hD : ∀ t, a ≤ t → t ≤ b →
      0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6))
    (hP : ∀ t, a ≤ t → t ≤ b →
      0 ≤ targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3]) :
    taum y1 y2 y3 a y5 y6 ≤ taum y1 y2 y3 b y5 y6 := by
  have hu126 := upsX_pos_t11 hy1 hy1h hy2 hy2h hy6 hy6h
  have hu135 := upsX_pos_t11 hy1 hy1h hy3 hy3h hy5 hy5h
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => taumX4Atn y1 y2 y3 y5 y6 (s * s))
        ((targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] /
          (upsX (y2 * y2) (y3 * y3) (t * t) *
            Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6)))) * (2 * t)) t := by
    intro t ht
    have hb := hasDerivAt_taumX4Atn (by linarith) (by linarith) (by linarith)
      (hD t ht.1 ht.2) hu126 hu135
      (upsX_pos_t11 (c := t) hy2 hy2h hy3 hy3h (le_trans ha ht.1) (le_trans ht.2 hbh))
    exact HasDerivAt.comp t (h := fun s : ℝ => s * s) hb (hasDerivAt_sq' t)
  have hmonoG : MonotoneOn (fun s => taumX4Atn y1 y2 y3 y5 y6 (s * s)) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
      rw [(hderiv t ht').deriv]
      have hu234 := upsX_pos_t11 (c := t) hy2 hy2h hy3 hy3h (le_trans ha ht'.1) (le_trans ht'.2 hbh)
      have hsD := Real.sqrt_pos.mpr (hD t ht'.1 ht'.2)
      exact mul_nonneg (div_nonneg (hP t ht'.1 ht'.2) (mul_pos hu234 hsD).le) (by linarith [ht'.1])
  have hle := hmonoG ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only at hle
  rw [taumX4Atn_eq_taum (by linarith) (by linarith) (by linarith) (hD a le_rfl hab),
      taumX4Atn_eq_taum (by linarith) (by linarith) (by linarith) (hD b hab le_rfl)] at hle
  exact hle

private theorem antiSeg_y4_nonpos {y1 y2 y3 y5 y6 a b : ℝ}
    (hy1 : 2 ≤ y1) (hy1h : y1 ≤ 2.52) (hy2 : 2 ≤ y2) (hy2h : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3h : y3 ≤ 2.52)
    (hy5 : 3.01 ≤ y5) (hy5h : y5 ≤ 3.915) (hy6 : 3.01 ≤ y6) (hy6h : y6 ≤ 3.915)
    (ha : 3.01 ≤ a) (hab : a ≤ b) (hbh : b ≤ 3.915)
    (hD : ∀ t, a ≤ t → t ≤ b →
      0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6))
    (hP : ∀ t, a ≤ t → t ≤ b →
      targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] ≤ 0) :
    taum y1 y2 y3 b y5 y6 ≤ taum y1 y2 y3 a y5 y6 := by
  have hu126 := upsX_pos_t11 hy1 hy1h hy2 hy2h hy6 hy6h
  have hu135 := upsX_pos_t11 hy1 hy1h hy3 hy3h hy5 hy5h
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => taumX4Atn y1 y2 y3 y5 y6 (s * s))
        ((targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] /
          (upsX (y2 * y2) (y3 * y3) (t * t) *
            Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6)))) * (2 * t)) t := by
    intro t ht
    have hb := hasDerivAt_taumX4Atn (by linarith) (by linarith) (by linarith)
      (hD t ht.1 ht.2) hu126 hu135
      (upsX_pos_t11 (c := t) hy2 hy2h hy3 hy3h (le_trans ha ht.1) (le_trans ht.2 hbh))
    exact HasDerivAt.comp t (h := fun s : ℝ => s * s) hb (hasDerivAt_sq' t)
  have hantiG : AntitoneOn (fun s => taumX4Atn y1 y2 y3 y5 y6 (s * s)) (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
      rw [(hderiv t ht').deriv]
      have hu234 := upsX_pos_t11 (c := t) hy2 hy2h hy3 hy3h (le_trans ha ht'.1) (le_trans ht'.2 hbh)
      have hsD := Real.sqrt_pos.mpr (hD t ht'.1 ht'.2)
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (hP t ht'.1 ht'.2) (mul_pos hu234 hsD).le)
        (by linarith [ht'.1])
  have hle := hantiG ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only at hle
  rw [taumX4Atn_eq_taum (by linarith) (by linarith) (by linarith) (hD a le_rfl hab),
      taumX4Atn_eq_taum (by linarith) (by linarith) (by linarith) (hD b hab le_rfl)] at hle
  exact hle

/-- If `0 ≤ targetP3d(y4^2, 3.01^2, 3.01^2)`, concavity gives `0 ≤ targetP3d(t^2, y5^2, y6^2)`
on `[3.01, y4]`, so `y4` flattens down to `3.01` at ANY `y5, y6 ∈ [3.01, 3.915]`. -/
theorem flatten_slot1_y4_of_nonnegP {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915) (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hP4 : 0 ≤ targetP3d (y4 * y4) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3]) :
    taum y1 y2 y3 3.01 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) ((3.01 : ℝ) * 3.01) (y5 * y5) (y6 * y6) := by
  have hx1 := sq_short h1 h1h; have hx2 := sq_short h2 h2h; have hx3 := sq_short h3 h3h
  have hx5 := sq_long h5 h5h; have hx6 := sq_long h6 h6h
  have hE : ∀ t, 3.01 ≤ t → t ≤ y4 →
      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6) := by
    intro t ht1 ht2
    have e := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6)
      (by nlinarith) (u := t * t) (v := y4 * y4) (by nlinarith)
    linarith
  refine ⟨?_, hE 3.01 le_rfl h4⟩
  apply monoSeg_y4_nonneg h1 h1h h2 h2h h3 h3h h5 h5h h6 h6h le_rfl h4 h4h
  · intro t ht1 ht2
    have hxt := sq_long ht1 (le_trans ht2 h4h)
    exact deltaSupply782 _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
      hxt.1 hxt.2 hx5.1 hx5.2 hx6.1 hx6.2 (hE t ht1 ht2)
  · intro t ht1 ht2
    obtain ⟨hc1, hc2⟩ := cLy_bounds
    have hlo : 0 < targetP3d ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] := by
      rw [targetP3d_eq_p3dParam']; exact p3dParam_lo_pos hc1 hc2 h1 h1h h2 h2h h3 h3h
    have hbase : 0 ≤ targetP3d (t * t) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] := by
      rcases eq_or_lt_of_le h4 with rfl | h4gt
      · have hteq : t = 3.01 := le_antisymm ht2 ht1
        rw [hteq]; exact hlo.le
      · have hquad := targetP3d_concave_x4' ((3.01 : ℝ) * 3.01) (y4 * y4) (t * t)
          ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3]
        simp only [Matrix.cons_val_zero] at hquad
        have hba : 0 < y4 * y4 - (3.01 : ℝ) * 3.01 := by nlinarith
        have hc2_nn : 0 ≤ (1 + const1 * (25 / 13 : ℝ) * (y1 - 2)) * y1 := by
          have hr : 0 ≤ 1 + const1 * (25 / 13 : ℝ) * (y1 - 2) := by nlinarith
          nlinarith
        have h1' : 0 ≤ (y4 * y4 - t * t) * targetP3d ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] :=
          mul_nonneg (by nlinarith) hlo.le
        have h2' : 0 ≤ (t * t - (3.01 : ℝ) * 3.01) * targetP3d (y4 * y4) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] :=
          mul_nonneg (by nlinarith) hP4
        have h3' : 0 ≤ (y4 * y4 - (3.01 : ℝ) * 3.01) * ((1 + const1 * (25 / 13 : ℝ) * (y1 - 2)) * y1) *
            (t * t - (3.01 : ℝ) * 3.01) * (y4 * y4 - t * t) := by
          have ha := mul_nonneg hba.le hc2_nn
          have hb := mul_nonneg ha (by nlinarith : 0 ≤ t * t - (3.01 : ℝ) * 3.01)
          exact mul_nonneg hb (by nlinarith : 0 ≤ y4 * y4 - t * t)
        nlinarith
    exact le_trans hbase (targetP3d_mono_x56 h2 h2h h3 h3h ht1 (by norm_num) h5 (by norm_num) h6)

/-- On corner `C4` with `y5 = y6 = 3.01`, if `targetP3d(y4^2, 3.01^2, 3.01^2) < 0`,
concavity gives `targetP3d(t^2) < 0` on `[y4, 3.915]`, pushing `y4` up to `3.915` while
keeping `0 ≤ eulerAX` and `0 < deltaX` throughout `[y4, 3.915]`. -/
theorem push_slot1_y4_C4_negP {y1 y2 y3 y4 : ℝ}
    (h1 : 2.34 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.26)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.26) (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (hP4 : targetP3d (y4 * y4) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] < 0) :
    taum y1 y2 y3 3.915 3.01 3.01 ≤ taum y1 y2 y3 y4 3.01 3.01 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) ((3.915 : ℝ) * 3.915) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ∧
    0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((3.915 : ℝ) * 3.915) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) := by
  have he3915 := eulerAX_C4_pos h1 h1h h2 h2h h3 h3h
  have hx1 := sq_short (by linarith : (2 : ℝ) ≤ y1) h1h
  have hx2 := sq_short h2 (by linarith : y2 ≤ 2.52)
  have hx3 := sq_short h3 (by linarith : y3 ≤ 2.52)
  have hx301 := sq_long (y := 3.01) le_rfl (by norm_num)
  have hD : ∀ t, y4 ≤ t → t ≤ 3.915 →
      0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (t * t) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) := by
    intro t ht1 ht2
    have hxt := sq_long (le_trans h4 ht1) ht2
    have he_t := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01)
      (by nlinarith) (u := t * t) (v := (3.915 : ℝ) * 3.915) (by nlinarith)
    exact deltaSupply782 _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
      hxt.1 hxt.2 hx301.1 hx301.2 hx301.1 hx301.2 (by linarith)
  refine ⟨?_, he3915.le, hD 3.915 h4h le_rfl⟩
  apply antiSeg_y4_nonpos (by linarith) h1h h2 (by linarith) h3 (by linarith)
    le_rfl (by norm_num) le_rfl (by norm_num) h4 h4h le_rfl hD
  intro t ht1 ht2
  obtain ⟨hc1, hc2⟩ := cLy_bounds
  have hlo : 0 < targetP3d ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] := by
    rw [targetP3d_eq_p3dParam']
    exact p3dParam_lo_pos hc1 hc2 (by linarith) h1h h2 (by linarith) h3 (by linarith)
  have h4gt : (3.01 : ℝ) < y4 := by
    rcases eq_or_lt_of_le h4 with h | h
    · rw [← h] at hP4; linarith
    · exact h
  have hquad := targetP3d_concave_x4' ((3.01 : ℝ) * 3.01) (t * t) (y4 * y4)
    ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3]
  simp only [Matrix.cons_val_zero] at hquad
  have hca : 0 < t * t - (3.01 : ℝ) * 3.01 := by nlinarith
  have hba : 0 < y4 * y4 - (3.01 : ℝ) * 3.01 := by nlinarith
  have hc2_nn : 0 ≤ (1 + const1 * (25 / 13 : ℝ) * (y1 - 2)) * y1 := by
    have hr : 0 ≤ 1 + const1 * (25 / 13 : ℝ) * (y1 - 2) := by nlinarith
    nlinarith
  have hlhs : (t * t - (3.01 : ℝ) * 3.01) *
      targetP3d (y4 * y4) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] < 0 :=
    mul_neg_of_pos_of_neg hca hP4
  have h1' : 0 ≤ (t * t - y4 * y4) *
      targetP3d ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] :=
    mul_nonneg (by nlinarith) hlo.le
  have h3' : 0 ≤ (t * t - (3.01 : ℝ) * 3.01) * ((1 + const1 * (25 / 13 : ℝ) * (y1 - 2)) * y1) *
      (y4 * y4 - (3.01 : ℝ) * 3.01) * (t * t - y4 * y4) := by
    have ha := mul_nonneg hca.le hc2_nn
    have hb := mul_nonneg ha hba.le
    exact mul_nonneg hb (by nlinarith : 0 ≤ t * t - y4 * y4)
  nlinarith

/-! ## 4. General-box `checkTreeRec_sound_box` and `StripHoldsC4` for `1hi` on `C4` -/

/-- Exact rational box `C4 = [2.34, 2.52] × [2, 2.26] × [2, 2.26]`. -/
def cornerBox4C : CBox3 :=
  ⟨⟨117, 49⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨63, 24⟩, ⟨113, 49⟩, ⟨113, 49⟩⟩

/-- Public general-box soundness of `Has140Core.checkTreeRec` (delegates directly to `Has140Align.checkTreeRec_sound`). -/
theorem checkTreeRec_sound_box (p : StripParams) (sm : SymMode) (t : CoverTree3D)
    (hcert : checkTreeRec p sm t = true)
    {y1 y2 y3 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hsym : symModeHolds sm y1 y2 y3) (hmem : boxMemR t.box y1 y2 y3)
    (heul : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2))
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2)) :
    taum y1 y2 y3 (slotY p.st234 y2 y3) (slotY p.st135 y1 y3) (slotY p.st126 y1 y2) +
      slotD p.st234 y2 y3 + slotD p.st126 y1 y2 + slotD p.st135 y1 y3 > cqrToR p.thresh :=
  checkTreeRec_sound p sm t hcert hy1 hy2 hy3 hsym hmem heul hD

/-- Corner-box strip goal over `C4 = [2.34, 2.52] × [2, 2.26] × [2, 2.26]` with threshold `0.712`. -/
def StripHoldsC4 (s234 s126 s135 : StripSlot) (y1 y2 y3 : ℝ) : Prop :=
  2.34 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.26 → 2 ≤ y3 → y3 ≤ 2.26 →
  0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
    (slotY s234 y2 y3 * slotY s234 y2 y3)
    (slotY s135 y1 y3 * slotY s135 y1 y3)
    (slotY s126 y1 y2 * slotY s126 y1 y2) →
  0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
    (slotY s234 y2 y3 * slotY s234 y2 y3)
    (slotY s135 y1 y3 * slotY s135 y1 y3)
    (slotY s126 y1 y2 * slotY s126 y1 y2) →
  taum y1 y2 y3 (slotY s234 y2 y3) (slotY s135 y1 y3) (slotY s126 y1 y2) +
    slotD s234 y2 y3 + slotD s126 y1 y2 + slotD s135 y1 y3 > 0.712

theorem StripHoldsC4.swap23 {s234 s126 s135 : StripSlot} {y1 y2 y3 : ℝ}
    (h : StripHoldsC4 s234 s135 s126 y1 y3 y2) :
    StripHoldsC4 s234 s126 s135 y1 y2 y3 := by
  intro h1 h1h h2 h2h h3 h3h heul hD
  have he' : 0 ≤ eulerAX_t11 (y1 * y1) (y3 * y3) (y2 * y2)
      (slotY s234 y3 y2 * slotY s234 y3 y2)
      (slotY s126 y1 y2 * slotY s126 y1 y2)
      (slotY s135 y1 y3 * slotY s135 y1 y3) := by
    rw [slotY_comm s234 y3 y2, eulerAX_swap23]; exact heul
  have hD' : 0 < deltaX (y1 * y1) (y3 * y3) (y2 * y2)
      (slotY s234 y3 y2 * slotY s234 y3 y2)
      (slotY s126 y1 y2 * slotY s126 y1 y2)
      (slotY s135 y1 y3 * slotY s135 y1 y3) := by
    rw [slotY_comm s234 y3 y2, deltaX_swap23]; exact hD
  have hm := h h1 h1h h3 h3h h2 h2h he' hD'
  rw [slotY_comm s234 y3 y2, taum_swap23, slotD_comm s234 y3 y2] at hm
  linarith

private theorem stripHoldsC4_of_cert_sym (p : StripParams) (sm : SymMode) (t : CoverTree3D)
    (hthr : p.thresh = ⟨89, 124⟩) (hbox : t.box = cornerBox4C)
    (hcert : checkTreeRec p sm t = true)
    {y1 y2 y3 : ℝ} (hsym : symModeHolds sm y1 y2 y3) :
    StripHoldsC4 p.st234 p.st126 p.st135 y1 y2 y3 := by
  intro h1 h1h h2 h2h h3 h3h heul hD
  have hmem : boxMemR t.box y1 y2 y3 := by
    rw [hbox]
    intro i; fin_cases i
    · constructor <;> { norm_num [cornerBox4C, CBox3.loFn, CBox3.hiFn, cqrToR]; linarith }
    · constructor <;> { norm_num [cornerBox4C, CBox3.loFn, CBox3.hiFn, cqrToR]; linarith }
    · constructor <;> { norm_num [cornerBox4C, CBox3.loFn, CBox3.hiFn, cqrToR]; linarith }
  have hcov := checkTreeRec_sound_box p sm t hcert (by linarith) (by linarith) (by linarith) hsym hmem heul hD
  rw [hthr, cqrToR_thresh712] at hcov
  exact hcov

theorem stripHoldsC4_of_cert_none (p : StripParams) (t : CoverTree3D)
    (hthr : p.thresh = ⟨89, 124⟩) (hbox : t.box = cornerBox4C)
    (hcert : checkTreeRec p .none t = true) :
    ∀ y1 y2 y3, StripHoldsC4 p.st234 p.st126 p.st135 y1 y2 y3 :=
  fun _ _ _ => stripHoldsC4_of_cert_sym p .none t hthr hbox hcert trivial

theorem stripHoldsC4_of_cert_ord23 (p : StripParams) (t : CoverTree3D)
    (hthr : p.thresh = ⟨89, 124⟩) (hbox : t.box = cornerBox4C)
    (heq : p.st126 = p.st135)
    (hcert : checkTreeRec p .ord23 t = true) :
    ∀ y1 y2 y3, StripHoldsC4 p.st234 p.st126 p.st135 y1 y2 y3 := by
  intro y1 y2 y3
  rcases le_total y2 y3 with h23 | h32
  · exact stripHoldsC4_of_cert_sym p .ord23 t hthr hbox hcert h23
  · have h := stripHoldsC4_of_cert_sym p .ord23 t hthr hbox hcert (y1 := y1) h32
    rw [heq] at h ⊢
    exact h.swap23

/-! ## 5. Universal flat-triple closure helper for Category 1 (`1`-slots flattened to `3.01`) -/

/-- Close from three flattened ear values `(L4, L5, L6)` that already lowered `taum`
and preserved `0 ≤ eulerAX`. -/
theorem close_from_flat3
    {s234 s126 s135 : StripSlot} {y1 y2 y3 y4 y5 y6 D234 D126 D135 : ℝ}
    (h1 : 2 ≤ y1) (h2 : y1 ≤ 2.52) (h3 : 2 ≤ y2) (h4 : y2 ≤ 2.52)
    (h5 : 2 ≤ y3) (h6 : y3 ≤ 2.52)
    (hL4l : 3.01 ≤ slotY s234 y2 y3) (hL4h : slotY s234 y2 y3 ≤ 3.915)
    (hL5l : 3.01 ≤ slotY s135 y1 y3) (hL5h : slotY s135 y1 y3 ≤ 3.915)
    (hL6l : 3.01 ≤ slotY s126 y1 y2) (hL6h : slotY s126 y1 y2 ≤ 3.915)
    (htaum : taum y1 y2 y3 (slotY s234 y2 y3) (slotY s135 y1 y3) (slotY s126 y1 y2) ≤
             taum y1 y2 y3 y4 y5 y6)
    (heulF : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
      (slotY s234 y2 y3 * slotY s234 y2 y3)
      (slotY s135 y1 y3 * slotY s135 y1 y3)
      (slotY s126 y1 y2 * slotY s126 y1 y2))
    (hD234 : slotD s234 y2 y3 ≤ D234)
    (hD126 : slotD s126 y1 y2 ≤ D126)
    (hD135 : slotD s135 y1 y3 ≤ D135)
    (hstrip : ∀ y1 y2 y3, StripHolds s234 s126 s135 y1 y2 y3) :
    taum y1 y2 y3 y4 y5 y6 + D234 + D126 + D135 > 0.712 := by
  have hx1 := sq_short h1 h2; have hx2 := sq_short h3 h4; have hx3 := sq_short h5 h6
  have hx4 := sq_long hL4l hL4h; have hx5 := sq_long hL5l hL5h; have hx6 := sq_long hL6l hL6h
  have hDF := deltaSupply782 _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
    hx4.1 hx4.2 hx5.1 hx5.2 hx6.1 hx6.2 heulF
  have hm := hstrip y1 y2 y3 h1 h2 h3 h4 h5 h6 heulF hDF
  linarith

end Kepler.Nli.Has140.Slot1Kit
