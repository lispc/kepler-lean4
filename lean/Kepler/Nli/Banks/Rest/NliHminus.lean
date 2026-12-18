module

public import Kepler.Text.Packing.PA21.Tsk034Capstone


@[expose] public section

/-!
Kepler.NliHminus — W2 lane `nli-unknown-w2`, task W2-0.

`hminus` is the Marchal root (`pack_defs.hl:153`): the unique `x ∈ [1.2, 1.3)`
with `marchalQuartic x = lmfun x`.  The repository only exposed
`1.2 ≤ hminus` (`mi_hminus_prop.1`); several bank entries in the rad2 family
need the five-digit envelope `1.2313664 ≤ hminus` (equivalently
`6.0650528 ≤ 4·hminus²`, the `x1 = 4·hminus²` box edge).
-/

namespace Kepler.NliHminus
open Kepler.Text

/-- On the left of the Marchal root the quartic stays strictly below the
linear cap: `marchalQuartic h < lmfun h` for `h ∈ [1.2, 1.2313664]`. -/
private theorem marchalQuartic_lt_lmfun {h : ℝ} (h1 : 1.2 ≤ h) (h2 : h ≤ 1.2313664) :
    marchalQuartic h < lmfun h := by
  have hs_lo : (1.41421356 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : Real.sqrt 2 < 1.41421357 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hD : (0:ℝ) < (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    have a : (0:ℝ) < Real.sqrt 2 - 1 := by linarith
    have b : (0:ℝ) < hplus - 1 := by rw [hplus]; norm_num
    positivity
  have hDge : (1.41421356 - 1) * 5 * (hplus - 1) ≤ (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    have b : (0:ℝ) < 5 * (hplus - 1) := by rw [hplus]; norm_num
    nlinarith [hs_lo]
  have hB : (0:ℝ) < hplus - h := by rw [hplus]; linarith
  have hC : (0:ℝ) < 17 * h - 9 * h ^ 2 - 3 := by
    have hprod : (0:ℝ) ≤ (h - 1.2) * (1.2313664 - h) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  have hE : (0:ℝ) < h0 - h := by rw [h0]; linarith
  have hE1 : (0:ℝ) < h0 - 1 := by rw [h0]; norm_num
  have hmq : marchalQuartic h =
      (Real.sqrt 2 - h) * (hplus - h) * (17 * h - 9 * h ^ 2 - 3) /
        ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) := by
    unfold marchalQuartic
    have e : (Real.sqrt 2 - h) * (h - hplus) * (9 * h ^ 2 - 17 * h + 3)
        = (Real.sqrt 2 - h) * (hplus - h) * (17 * h - 9 * h ^ 2 - 3) := by ring
    rw [e]
  have hlm : lmfun h = (h0 - h) / (h0 - 1) := by
    unfold lmfun
    split_ifs with hlt
    · rfl
    · rw [h0] at hlt; linarith
  have hkey : (0:ℝ) < (h0 - h) * ((1.41421356 - 1) * 5 * (hplus - 1)) -
      (1.41421357 - h) * (hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1) := by
    rw [show h0 = (1.26:ℝ) from rfl, show hplus = (1.3254:ℝ) from rfl]
    have ht0 : (0:ℝ) ≤ 1.2313664 - h := by linarith
    have htT : 1.2313664 - h ≤ 0.0313664 := by linarith
    have h2t : (1.2313664 - h) ^ 2 ≤ 0.0313664 * (1.2313664 - h) := by nlinarith
    have h3t : (1.2313664 - h) ^ 3 ≤ 0.0313664 ^ 2 * (1.2313664 - h) := by nlinarith
    have h4t : (0:ℝ) ≤ (1.2313664 - h) ^ 4 := by positivity
    nlinarith [ht0, htT, h2t, h3t, h4t]
  rw [hmq, hlm, div_lt_div_iff₀ hD hE1]
  have hBCE : (0:ℝ) < (hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1) :=
    mul_pos (mul_pos hB hC) hE1
  have hp : (Real.sqrt 2 - h) * ((hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1))
      < (1.41421357 - h) * ((hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1)) :=
    mul_lt_mul_of_pos_right (by linarith) hBCE
  have hDge' : (h0 - h) * ((1.41421356 - 1) * 5 * (hplus - 1))
      ≤ (h0 - h) * ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) :=
    mul_le_mul_of_nonneg_left hDge hE.le
  linarith [hp, hDge', hkey]

/-- W2-0: the five-digit Marchal envelope `1.2313664 ≤ hminus`. -/
theorem hminus_ge_12313664 : (1.2313664 : ℝ) ≤ hminus := by
  obtain ⟨h1, -, hspec⟩ := mi_hminus_prop
  by_contra hcon
  push Not at hcon
  have hlt := marchalQuartic_lt_lmfun (h := hminus) h1 (le_of_lt hcon)
  rw [hspec] at hlt
  exact absurd hlt (lt_irrefl _)

/-- Consumed form of W2-0: `6.0650528 ≤ 4·hminus² = (2·hminus)²`
(the rational `x1 = y1²` lower edge of the critical `y1` slot). -/
theorem four_hminus_sq_ge : (6.0650528 : ℝ) ≤ 4 * hminus ^ 2 := by
  have h := hminus_ge_12313664
  have hpos : (0:ℝ) < hminus := by linarith
  nlinarith [sq_nonneg (hminus - 1.2313664)]

/-! ## `deltaX` positivity: the concavity kit -/

private theorem min_le_of_concave_diff (a b t fa fb ft diff : ℝ)
    (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) (hdiff : 0 ≤ diff)
    (hkey : ft - ((b - t) / (b - a) * fa + (1 - (b - t) / (b - a)) * fb) = diff) :
    min fa fb ≤ ft := by
  have hba : (0 : ℝ) < b - a := by linarith
  have h0 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith) hba.le
  have h1 : (b - t) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
  have hmin : min fa fb ≤ (b - t) / (b - a) * fa + (1 - (b - t) / (b - a)) * fb := by
    nlinarith [min_le_left fa fb, min_le_right fa fb]
  linarith

theorem dX_concave_1 (x2 x3 x4 x5 x6 : ℝ) (hx4 : 0 < x4)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤
      deltaX t x2 x3 x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x4 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx4.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

theorem dX_concave_2 (x1 x3 x4 x5 x6 : ℝ) (hx5 : 0 < x5)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 a x3 x4 x5 x6) (deltaX x1 b x3 x4 x5 x6) ≤
      deltaX x1 t x3 x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x5 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx5.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

theorem dX_concave_3 (x1 x2 x4 x5 x6 : ℝ) (hx6 : 0 < x6)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 a x4 x5 x6) (deltaX x1 x2 b x4 x5 x6) ≤
      deltaX x1 x2 t x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x6 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx6.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

theorem dX_concave_4 (x1 x2 x3 x5 x6 : ℝ) (hx1 : 0 < x1)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 a x5 x6) (deltaX x1 x2 x3 b x5 x6) ≤
      deltaX x1 x2 x3 t x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x1 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx1.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

theorem dX_concave_5 (x1 x2 x3 x4 x6 : ℝ) (hx2 : 0 < x2)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 x4 a x6) (deltaX x1 x2 x3 x4 b x6) ≤
      deltaX x1 x2 x3 x4 t x6 :=
  min_le_of_concave_diff a b t _ _ _ (x2 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx2.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

theorem dX_concave_6 (x1 x2 x3 x4 x5 : ℝ) (hx3 : 0 < x3)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 x4 x5 a) (deltaX x1 x2 x3 x4 x5 b) ≤
      deltaX x1 x2 x3 x4 x5 t :=
  min_le_of_concave_diff a b t _ _ _ (x3 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx3.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

private def deltaXZ (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

private theorem deltaXZ_cast_div (z1 z2 z3 z4 z5 z6 : Int) :
    (deltaXZ z1 z2 z3 z4 z5 z6 : ℝ) / (25000000 : ℝ) ^ 3 =
      deltaX ((z1 : ℝ) / 25000000) ((z2 : ℝ) / 25000000) ((z3 : ℝ) / 25000000)
        ((z4 : ℝ) / 25000000) ((z5 : ℝ) / 25000000) ((z6 : ℝ) / 25000000) := by
  unfold deltaXZ deltaX
  push_cast
  ring

private theorem dX_corners_ge :
    ∀ b1 b2 b3 b4 b5 b6 : Bool,
      (100 : Int) * 25000000 ^ 3 ≤
        deltaXZ (if b1 then 151626320 else 175668516) (if b2 then 100000000 else 200000000)
          (if b3 then 144000000 else 200000000) (if b4 then 100000000 else 200000000)
          (if b5 then 100000000 else 200000000) (if b6 then 100000000 else 200000000) := by
  decide

/-- `deltaX ≥ 100` on `[6.0650528, 7.02674064] × [4, 8] × [5.76, 8] × [4, 8]³`
(64 rational corners via scaled integer `decide`). -/
theorem dX_box_ge (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1l : 6.0650528 ≤ x1) (h1h : x1 ≤ 7.02674064)
    (h2l : 4 ≤ x2) (h2h : x2 ≤ 8)
    (h3l : 5.76 ≤ x3) (h3h : x3 ≤ 8)
    (h4l : 4 ≤ x4) (h4h : x4 ≤ 8)
    (h5l : 4 ≤ x5) (h5h : x5 ≤ 8)
    (h6l : 4 ≤ x6) (h6h : x6 ≤ 8) :
    (100:ℝ) ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  let c1 (b : Bool) : ℝ := if b then 6.0650528 else 7.02674064
  let c3 (b : Bool) : ℝ := if b then 5.76 else 8
  let c24 (b : Bool) : ℝ := if b then 4 else 8
  have hc : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c3 b3) (c24 b4) (c24 b5) (c24 b6) := by
    intro b1 b2 b3 b4 b5 b6
    let z1 : Int := if b1 then 151626320 else 175668516
    let z2 : Int := if b2 then 100000000 else 200000000
    let z3 : Int := if b3 then 144000000 else 200000000
    let z4 : Int := if b4 then 100000000 else 200000000
    let z5 : Int := if b5 then 100000000 else 200000000
    let z6 : Int := if b6 then 100000000 else 200000000
    have hz : ((100 * 25000000 ^ 3 : Int) : ℝ) ≤ (deltaXZ z1 z2 z3 z4 z5 z6 : ℝ) :=
      Int.cast_le.mpr (dX_corners_ge b1 b2 b3 b4 b5 b6)
    have hd : (100 : ℝ) ≤ deltaX ((z1 : ℝ) / 25000000) ((z2 : ℝ) / 25000000) ((z3 : ℝ) / 25000000)
        ((z4 : ℝ) / 25000000) ((z5 : ℝ) / 25000000) ((z6 : ℝ) / 25000000) := by
      rw [← deltaXZ_cast_div, le_div_iff₀ (by positivity)]
      push_cast at hz
      norm_num at hz ⊢
      linarith
    have e1 : (z1 : ℝ) / 25000000 = c1 b1 := by cases b1 <;> norm_num [z1, c1]
    have e2 : (z2 : ℝ) / 25000000 = c24 b2 := by cases b2 <;> norm_num [z2, c24]
    have e3 : (z3 : ℝ) / 25000000 = c3 b3 := by cases b3 <;> norm_num [z3, c3]
    have e4 : (z4 : ℝ) / 25000000 = c24 b4 := by cases b4 <;> norm_num [z4, c24]
    have e5 : (z5 : ℝ) / 25000000 = c24 b5 := by cases b5 <;> norm_num [z5, c24]
    have e6 : (z6 : ℝ) / 25000000 = c24 b6 := by cases b6 <;> norm_num [z6, c24]
    rwa [e1, e2, e3, e4, e5, e6] at hd
  have hpos24 : ∀ (b : Bool), 0 < c24 b := fun b => by cases b <;> norm_num [c24]
  have hpos3 : ∀ (b : Bool), 0 < c3 b := fun b => by cases b <;> norm_num [c3]
  have h6 : ∀ b1 b2 b3 b4 b5 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c3 b3) (c24 b4) (c24 b5) x6 := fun b1 b2 b3 b4 b5 =>
    le_trans (le_min (hc b1 b2 b3 b4 b5 true) (hc b1 b2 b3 b4 b5 false))
      (dX_concave_6 _ _ _ _ _ (hpos3 b3) 4 8 x6 h6l h6h (by norm_num))
  have h5 : ∀ b1 b2 b3 b4 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c3 b3) (c24 b4) x5 x6 := fun b1 b2 b3 b4 =>
    le_trans (le_min (h6 b1 b2 b3 b4 true) (h6 b1 b2 b3 b4 false))
      (dX_concave_5 _ _ _ _ _ (hpos24 b2) 4 8 x5 h5l h5h (by norm_num))
  have h4 : ∀ b1 b2 b3 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c3 b3) x4 x5 x6 := fun b1 b2 b3 =>
    le_trans (le_min (h5 b1 b2 b3 true) (h5 b1 b2 b3 false))
      (dX_concave_4 _ _ _ _ _ (by cases b1 <;> norm_num [c1]) 4 8 x4 h4l h4h (by norm_num))
  have h3 : ∀ b1 b2 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) (c24 b2) x3 x4 x5 x6 := fun b1 b2 =>
    le_trans (le_min (h4 b1 b2 true) (h4 b1 b2 false))
      (dX_concave_3 _ _ _ _ _ (by linarith) 5.76 8 x3 h3l h3h (by norm_num))
  have h2 : ∀ b1 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) x2 x3 x4 x5 x6 := fun b1 =>
    le_trans (le_min (h3 b1 true) (h3 b1 false))
      (dX_concave_2 _ _ _ _ _ (by linarith) 4 8 x2 h2l h2h (by norm_num))
  exact le_trans (le_min (h2 true) (h2 false))
    (dX_concave_1 _ _ _ _ _ (by linarith) 6.0650528 7.02674064 x1 h1l h1h (by norm_num))

end Kepler.NliHminus
