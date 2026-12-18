module

public import Kepler.Text.Packing.PA21.Tsk034Capstone


@[expose] public section

namespace Kepler.NliBanks
open Kepler.Text

/-! ## Helpers: Separate Concavity of `deltaX` in Each Variable (Quadratic Coefficient = Opposite Variable) -/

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

private theorem dX_concave_1 (x2 x3 x4 x5 x6 : ℝ) (hx4 : 0 < x4)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤
      deltaX t x2 x3 x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x4 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx4.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

private theorem dX_concave_2 (x1 x3 x4 x5 x6 : ℝ) (hx5 : 0 < x5)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 a x3 x4 x5 x6) (deltaX x1 b x3 x4 x5 x6) ≤
      deltaX x1 t x3 x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x5 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx5.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

private theorem dX_concave_3 (x1 x2 x4 x5 x6 : ℝ) (hx6 : 0 < x6)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 a x4 x5 x6) (deltaX x1 x2 b x4 x5 x6) ≤
      deltaX x1 x2 t x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x6 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx6.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

private theorem dX_concave_4 (x1 x2 x3 x5 x6 : ℝ) (hx1 : 0 < x1)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 a x5 x6) (deltaX x1 x2 x3 b x5 x6) ≤
      deltaX x1 x2 x3 t x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x1 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx1.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

private theorem dX_concave_5 (x1 x2 x3 x4 x6 : ℝ) (hx2 : 0 < x2)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 x4 a x6) (deltaX x1 x2 x3 x4 b x6) ≤
      deltaX x1 x2 x3 x4 t x6 :=
  min_le_of_concave_diff a b t _ _ _ (x2 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx2.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

private theorem dX_concave_6 (x1 x2 x3 x4 x5 : ℝ) (hx3 : 0 < x3)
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
    (deltaXZ z1 z2 z3 z4 z5 z6 : ℝ) / (10000 : ℝ) ^ 3 =
      deltaX ((z1 : ℝ) / 10000) ((z2 : ℝ) / 10000) ((z3 : ℝ) / 10000)
        ((z4 : ℝ) / 10000) ((z5 : ℝ) / 10000) ((z6 : ℝ) / 10000) := by
  unfold deltaXZ deltaX
  push_cast
  ring

private theorem dX_corners_ge :
    ∀ b1 b2 b3 b4 b5 b6 : Bool,
      (92 : Int) * 10000 ^ 3 ≤
        deltaXZ (if b1 then 57600 else 70756) (if b2 then 40000 else 80089)
          (if b3 then 40000 else 80089) (if b4 then 40000 else 70756)
          (if b5 then 40000 else 80089) (if b6 then 40000 else 80089) := by
  decide

/-- 有理放大盒上的角点判决：`[5.76,7.0756]×[4,8.0089]×[4,8.0089]×[4,7.0756]×[4,8.0089]×[4,8.0089]`
上 `deltaX ≥ 92`（64 角点整数缩放 `decide` 判决）。 -/
private theorem dX_box_ge (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1l : 5.76 ≤ x1) (h1h : x1 ≤ 7.0756)
    (h2l : 4 ≤ x2) (h2h : x2 ≤ 8.0089)
    (h3l : 4 ≤ x3) (h3h : x3 ≤ 8.0089)
    (h4l : 4 ≤ x4) (h4h : x4 ≤ 7.0756)
    (h5l : 4 ≤ x5) (h5h : x5 ≤ 8.0089)
    (h6l : 4 ≤ x6) (h6h : x6 ≤ 8.0089) :
    (92 : ℝ) ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  let c1 (b : Bool) : ℝ := if b then 5.76 else 7.0756
  let c24 (b : Bool) : ℝ := if b then 4 else 8.0089
  let c4 (b : Bool) : ℝ := if b then 4 else 7.0756
  have hc : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      (92 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c24 b3) (c4 b4) (c24 b5) (c24 b6) := by
    intro b1 b2 b3 b4 b5 b6
    let z1 : Int := if b1 then 57600 else 70756
    let z2 : Int := if b2 then 40000 else 80089
    let z3 : Int := if b3 then 40000 else 80089
    let z4 : Int := if b4 then 40000 else 70756
    let z5 : Int := if b5 then 40000 else 80089
    let z6 : Int := if b6 then 40000 else 80089
    have hz : ((92 * 10000 ^ 3 : Int) : ℝ) ≤ (deltaXZ z1 z2 z3 z4 z5 z6 : ℝ) :=
      Int.cast_le.mpr (dX_corners_ge b1 b2 b3 b4 b5 b6)
    have hd : (92 : ℝ) ≤ deltaX ((z1 : ℝ) / 10000) ((z2 : ℝ) / 10000) ((z3 : ℝ) / 10000)
        ((z4 : ℝ) / 10000) ((z5 : ℝ) / 10000) ((z6 : ℝ) / 10000) := by
      rw [← deltaXZ_cast_div, le_div_iff₀ (by positivity)]
      push_cast at hz
      norm_num at hz ⊢
      linarith
    have e1 : (z1 : ℝ) / 10000 = c1 b1 := by cases b1 <;> norm_num [z1, c1]
    have e2 : (z2 : ℝ) / 10000 = c24 b2 := by cases b2 <;> norm_num [z2, c24]
    have e3 : (z3 : ℝ) / 10000 = c24 b3 := by cases b3 <;> norm_num [z3, c24]
    have e4 : (z4 : ℝ) / 10000 = c4 b4 := by cases b4 <;> norm_num [z4, c4]
    have e5 : (z5 : ℝ) / 10000 = c24 b5 := by cases b5 <;> norm_num [z5, c24]
    have e6 : (z6 : ℝ) / 10000 = c24 b6 := by cases b6 <;> norm_num [z6, c24]
    rwa [e1, e2, e3, e4, e5, e6] at hd
  have hpos : ∀ (b : Bool), 0 < c24 b := fun b => by cases b <;> norm_num [c24]
  have h6 : ∀ b1 b2 b3 b4 b5 : Bool,
      (92 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c24 b3) (c4 b4) (c24 b5) x6 := fun b1 b2 b3 b4 b5 =>
    le_trans (le_min (hc b1 b2 b3 b4 b5 true) (hc b1 b2 b3 b4 b5 false))
      (dX_concave_6 _ _ _ _ _ (hpos b3) 4 8.0089 x6 h6l h6h (by norm_num))
  have h5 : ∀ b1 b2 b3 b4 : Bool,
      (92 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c24 b3) (c4 b4) x5 x6 := fun b1 b2 b3 b4 =>
    le_trans (le_min (h6 b1 b2 b3 b4 true) (h6 b1 b2 b3 b4 false))
      (dX_concave_5 _ _ _ _ _ (hpos b2) 4 8.0089 x5 h5l h5h (by norm_num))
  have h4 : ∀ b1 b2 b3 : Bool,
      (92 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c24 b3) x4 x5 x6 := fun b1 b2 b3 =>
    le_trans (le_min (h5 b1 b2 b3 true) (h5 b1 b2 b3 false))
      (dX_concave_4 _ _ _ _ _ (by cases b1 <;> norm_num [c1]) 4 7.0756 x4 h4l h4h (by norm_num))
  have h3 : ∀ b1 b2 : Bool,
      (92 : ℝ) ≤ deltaX (c1 b1) (c24 b2) x3 x4 x5 x6 := fun b1 b2 =>
    le_trans (le_min (h4 b1 b2 true) (h4 b1 b2 false))
      (dX_concave_3 _ _ _ _ _ (by linarith) 4 8.0089 x3 h3l h3h (by norm_num))
  have h2 : ∀ b1 : Bool,
      (92 : ℝ) ≤ deltaX (c1 b1) x2 x3 x4 x5 x6 := fun b1 =>
    le_trans (le_min (h3 b1 true) (h3 b1 false))
      (dX_concave_2 _ _ _ _ _ (by linarith) 4 8.0089 x2 h2l h2h (by norm_num))
  exact le_trans (le_min (h2 true) (h2 false))
    (dX_concave_1 _ _ _ _ _ (by linarith) 5.76 7.0756 x1 h1l h1h (by norm_num))

/-- rest 34：HOL ineq entry `BIXPCGW b`（ineq.hl:758）。**PURE-LEAN 探针**：
第三支 `deltaY > 60` 在盒上恒成立（真最小值 ≈ 96.1，角点判决 92 留 1.5 倍余量）。 -/
theorem nliRestBIXPCGWb : bank_BIXPCGWb := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hp : hplus = 1.3254 := rfl
  have hm12 : (1.2:ℝ) ≤ hminus := mi_hminus_prop.1
  have hs8 : Real.sqrt 8 ≤ 2.83 := by
    rw [show (2.83:ℝ) = Real.sqrt (2.83^2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  -- x = y^2 盒（有理放大）
  have x1l : (5.76:ℝ) ≤ y1 * y1 := by
    have h : (2.4:ℝ) ≤ y1 := by linarith
    nlinarith
  have x1h : y1 * y1 ≤ 7.0756 := by
    have h : y1 ≤ (2.66:ℝ) := by rw [hp] at h1h; linarith
    nlinarith
  have x2l : (4:ℝ) ≤ y2 * y2 := by nlinarith
  have x2h : y2 * y2 ≤ 8.0089 := by nlinarith
  have x3l : (4:ℝ) ≤ y3 * y3 := by nlinarith
  have x3h : y3 * y3 ≤ 8.0089 := by nlinarith
  have x4l : (4:ℝ) ≤ y4 * y4 := by nlinarith
  have x4h : y4 * y4 ≤ 7.0756 := by
    have h : y4 ≤ (2.66:ℝ) := by rw [hp] at h4h; linarith
    nlinarith
  have x5l : (4:ℝ) ≤ y5 * y5 := by nlinarith
  have x5h : y5 * y5 ≤ 8.0089 := by nlinarith
  have x6l : (4:ℝ) ≤ y6 * y6 := by nlinarith
  have x6h : y6 * y6 ≤ 8.0089 := by nlinarith
  right; left
  have h := dX_box_ge (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    x1l x1h x2l x2h x3l x3h x4l x4h x5l x5h x6l x6h
  unfold deltaY
  linarith

end Kepler.NliBanks
