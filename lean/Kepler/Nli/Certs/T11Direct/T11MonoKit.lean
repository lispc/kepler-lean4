/-
Kepler.Nli.T11Direct.T11MonoKit — lane `t11-direct-20-close-w1` (2026-12-10).

Shared monotonicity, concavity-at-vertices, Box B hull, 5429/1586 linear lower bounds,
7796/2314 delta barrier lemmas, 5202826650_a algebraic bridge, and 9563139965_d MVT
interior-point pinning toolkit for closing ALL 18 A2a+A2b `T11-direct` debts.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.BernBoxSound
public import Kepler.Nli.Certs.T11Direct.MonoPolyCerts
public import Kepler.Nli.Certs.T11Direct.K2Align
public import Kepler.Nli.Certs.T11Direct.K2DerivAlign
public import Kepler.Nli.Certs.Kc.Kit.TaumSlotKit
public import Kepler.Nli.Certs.Slim.BoxBMono
public import Kepler.Nli.Certs.Has140.Has140MonoKit
public import Kepler.Nli.Certs.T11Direct.PadeMatan

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.T11MonoKit

open Kepler.Text
open Kepler.Nli.T11Direct.BernBoxCore (Poly unitBox)
open Kepler.Nli.T11Direct.BernBoxSound
open Kepler.Nli.T11Direct.MonoPolyCerts
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.K2Align
open Kepler.Nli.T11Direct.K2DerivDag
open Kepler.Nli.T11Direct.K2DerivAlign
open Kepler.Nli.Kc
open Kepler.Nli.Slim.BoxBMono
open Kepler.Nli.Has140 (taum_swap23 taum_swap12 taum_swap13 deltaX_ear_lt_of_lt)
open Kepler.Text (xrr_bounds_2_p22)

/-! ## 1. Concavity-at-vertices checkers for `deltaX`, `deltaX4`, and `upsX` -/

theorem quad_concave_ge {a b c lo hi x m : ℝ} (ha : a ≤ 0)
    (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h1 : m < a * lo ^ 2 + b * lo + c) (h2 : m < a * hi ^ 2 + b * hi + c) :
    m < a * x ^ 2 + b * x + c := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · exact h1
  · have hdiff : (hi - lo) * (a * x ^ 2 + b * x + c) -
        ((hi - x) * (a * lo ^ 2 + b * lo + c) + (x - lo) * (a * hi ^ 2 + b * hi + c)) =
        (-a) * (hi - lo) * (x - lo) * (hi - x) := by ring
    have hnn : 0 ≤ (-a) * (hi - lo) * (x - lo) * (hi - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [ha]) (by linarith only [hlt, hhi])) (by linarith only [hlt])) (by linarith only [hhi])
    have hm1 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ hi - x by linarith only [hhi])
    have hm2 := mul_lt_mul_of_pos_left h2 (show 0 < x - lo by linarith only [hlt])
    exact lt_of_mul_lt_mul_left
      (by linarith only [hdiff, hnn, hm1, hm2, show (hi - lo) * m = (hi - x) * m + (x - lo) * m by ring])
      (by linarith only [hlt, hhi] : 0 ≤ hi - lo)

private theorem concave_step (f : ℝ → ℝ) {lo hi x m a b c : ℝ}
    (ha : a ≤ 0) (hx : lo ≤ x ∧ x ≤ hi) (hf : ∀ t, f t = a * t ^ 2 + b * t + c)
    (h1 : m < f lo) (h2 : m < f hi) : m < f x := by
  rw [hf]; exact quad_concave_ge ha hx.1 hx.2 (by rwa [← hf]) (by rwa [← hf])

private theorem affine_gt_of_ends (f : ℝ → ℝ) {lo hi x m : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (h1 : m < f lo) (h2 : m < f hi)
    (haff : (hi - lo) * f x = (hi - x) * f lo + (x - lo) * f hi) : m < f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · exact h1
  · have hm1 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ hi - x by linarith only [hx.2])
    have hm2 := mul_lt_mul_of_pos_left h2 (show 0 < x - lo by linarith only [hlt])
    exact lt_of_mul_lt_mul_left
      (by linarith only [haff, hm1, hm2, show (hi - lo) * m = (hi - x) * m + (x - lo) * m by ring])
      (by linarith only [hlt, hx.2] : 0 ≤ hi - lo)

private theorem box6_all_true {P : Bool → Bool → Bool → Bool → Bool → Bool → Prop}
    [∀ i1 i2 i3 i4 i5 i6, Decidable (P i1 i2 i3 i4 i5 i6)]
    (h : ([false, true].all fun i1 => [false, true].all fun i2 => [false, true].all fun i3 =>
      [false, true].all fun i4 => [false, true].all fun i5 => [false, true].all fun i6 =>
        decide (P i1 i2 i3 i4 i5 i6)) = true)
    (i1 i2 i3 i4 i5 i6 : Bool) : P i1 i2 i3 i4 i5 i6 := by
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
  have hm : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
  exact h i1 (hm i1) i2 (hm i2) i3 (hm i3) i4 (hm i4) i5 (hm i5) i6 (hm i6)

private theorem deltaX_concave1 {m lo hi x1 x2 x3 x4 x5 x6 : ℝ} (h4 : 0 ≤ x4) (hx : lo ≤ x1 ∧ x1 ≤ hi)
    (hlo : m < deltaX lo x2 x3 x4 x5 x6) (hhi : m < deltaX hi x2 x3 x4 x5 x6) :
    m < deltaX x1 x2 x3 x4 x5 x6 :=
  concave_step (fun t => deltaX t x2 x3 x4 x5 x6) (a := -x4)
    (b := x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6)
    (c := x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6) - x2 * x3 * x4 - x4 * x5 * x6)
    (by linarith) hx (fun _ => by unfold deltaX; ring) hlo hhi

theorem deltaX_gt_of_corners {m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (hx1 : a1 ≤ x1 ∧ x1 ≤ b1) (hx2 : a2 ≤ x2 ∧ x2 ≤ b2) (hx3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (hx4 : a4 ≤ x4 ∧ x4 ≤ b4) (hx5 : a5 ≤ x5 ∧ x5 ≤ b5) (hx6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hc : ∀ i1 i2 i3 i4 i5 i6 : Bool,
      m < deltaX (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
                 (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6)) :
    m < deltaX x1 x2 x3 x4 x5 x6 := by
  have hi_nn : ∀ {a b x : ℝ}, 0 ≤ a → a ≤ x ∧ x ≤ b → ∀ i : Bool, 0 ≤ if i then b else a :=
    fun ha hx i => by cases i <;> simp <;> linarith
  have h12 : ∀ a b c d e f : ℝ, deltaX a b c d e f = deltaX b a c e d f := fun _ _ _ _ _ _ => by unfold deltaX; ring
  have h13 : ∀ a b c d e f : ℝ, deltaX a b c d e f = deltaX c b a f e d := fun _ _ _ _ _ _ => by unfold deltaX; ring
  have h14 : ∀ a b c d e f : ℝ, deltaX a b c d e f = deltaX d b f a e c := fun _ _ _ _ _ _ => by unfold deltaX; ring
  have s1 : ∀ i2 i3 i4 i5 i6 : Bool, m < deltaX x1 (if i2 then b2 else a2) (if i3 then b3 else a3)
      (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := fun i2 i3 i4 i5 i6 =>
    deltaX_concave1 (hi_nn ha4 hx4 i4) hx1 (hc false i2 i3 i4 i5 i6) (hc true i2 i3 i4 i5 i6)
  have s2 : ∀ i3 i4 i5 i6 : Bool, m < deltaX x1 x2 (if i3 then b3 else a3)
      (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := fun i3 i4 i5 i6 => by
    rw [h12]; exact deltaX_concave1 (hi_nn ha5 hx5 i5) hx2 (by rw [← h12]; exact s1 false i3 i4 i5 i6) (by rw [← h12]; exact s1 true i3 i4 i5 i6)
  have s3 : ∀ i4 i5 i6 : Bool, m < deltaX x1 x2 x3 (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := fun i4 i5 i6 => by
    rw [h13]; exact deltaX_concave1 (hi_nn ha6 hx6 i6) hx3 (by rw [← h13]; exact s2 false i4 i5 i6) (by rw [← h13]; exact s2 true i4 i5 i6)
  have s4 : ∀ i5 i6 : Bool, m < deltaX x1 x2 x3 x4 (if i5 then b5 else a5) (if i6 then b6 else a6) := fun i5 i6 => by
    rw [h14]; exact deltaX_concave1 (by linarith) hx4 (by rw [← h14]; exact s3 false i5 i6) (by rw [← h14]; exact s3 true i5 i6)
  have s5 : ∀ i6 : Bool, m < deltaX x1 x2 x3 x4 x5 (if i6 then b6 else a6) := fun i6 => by
    rw [h12, h14]; exact deltaX_concave1 (by linarith) hx5 (by rw [← h14, ← h12]; exact s4 false i6) (by rw [← h14, ← h12]; exact s4 true i6)
  rw [h13, h14]; exact deltaX_concave1 (by linarith) hx6 (by rw [← h14, ← h13]; exact s5 false) (by rw [← h14, ← h13]; exact s5 true)

def deltaQ (x1 x2 x3 x4 x5 x6 : ℚ) : ℚ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) + x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
  x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) - x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

def deltaBoxGtQ (m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℚ) : Bool :=
  [false, true].all fun i1 => [false, true].all fun i2 => [false, true].all fun i3 =>
  [false, true].all fun i4 => [false, true].all fun i5 => [false, true].all fun i6 =>
    decide (m < deltaQ (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
                       (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6))

theorem deltaX_gt_of_boxQ {m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℚ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (hchk : deltaBoxGtQ m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : (a1 : ℝ) ≤ x1 ∧ x1 ≤ (b1 : ℝ)) (hx2 : (a2 : ℝ) ≤ x2 ∧ x2 ≤ (b2 : ℝ))
    (hx3 : (a3 : ℝ) ≤ x3 ∧ x3 ≤ (b3 : ℝ)) (hx4 : (a4 : ℝ) ≤ x4 ∧ x4 ≤ (b4 : ℝ))
    (hx5 : (a5 : ℝ) ≤ x5 ∧ x5 ≤ (b5 : ℝ)) (hx6 : (a6 : ℝ) ≤ x6 ∧ x6 ≤ (b6 : ℝ)) :
    (m : ℝ) < deltaX x1 x2 x3 x4 x5 x6 := by
  refine deltaX_gt_of_corners (by exact_mod_cast ha1) (by exact_mod_cast ha2) (by exact_mod_cast ha3)
    (by exact_mod_cast ha4) (by exact_mod_cast ha5) (by exact_mod_cast ha6) hx1 hx2 hx3 hx4 hx5 hx6 fun i1 i2 i3 i4 i5 i6 => ?_
  have hq : (m : ℝ) < (deltaQ (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
      (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) : ℚ) := by
    exact_mod_cast box6_all_true hchk i1 i2 i3 i4 i5 i6
  have hite : ∀ (b : Bool) (u v : ℚ), ((if b then u else v : ℚ) : ℝ) = if b then (u : ℝ) else (v : ℝ) := fun b _ _ => by cases b <;> rfl
  unfold deltaQ at hq; push_cast at hq; simpa only [hite, deltaX] using hq

theorem deltaX4_gt_of_corners {m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : a1 ≤ x1 ∧ x1 ≤ b1) (hx2 : a2 ≤ x2 ∧ x2 ≤ b2) (hx3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (hx4 : a4 ≤ x4 ∧ x4 ≤ b4) (hx5 : a5 ≤ x5 ∧ x5 ≤ b5) (hx6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hc : ∀ i1 i2 i3 i4 i5 i6 : Bool,
      m < deltaX4 (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
                  (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6)) :
    m < deltaX4 x1 x2 x3 x4 x5 x6 := by
  have s1 : ∀ i2 i3 i4 i5 i6 : Bool, m < deltaX4 x1 (if i2 then b2 else a2) (if i3 then b3 else a3)
      (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := fun i2 i3 i4 i5 i6 => by
    set u2 := if i2 then b2 else a2; set u3 := if i3 then b3 else a3
    set u4 := if i4 then b4 else a4; set u5 := if i5 then b5 else a5; set u6 := if i6 then b6 else a6
    exact concave_step (fun t => deltaX4 t u2 u3 u4 u5 u6) (a := -1)
      (b := u2 + u3 - 2 * u4 + u5 + u6) (c := u2 * u5 + u3 * u6 - u2 * u3 - u5 * u6)
      (by norm_num) hx1 (fun _ => by unfold deltaX4; ring) (hc false i2 i3 i4 i5 i6) (hc true i2 i3 i4 i5 i6)
  have s2 : ∀ i3 i4 i5 i6 : Bool, m < deltaX4 x1 x2 (if i3 then b3 else a3)
      (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := fun i3 i4 i5 i6 =>
    affine_gt_of_ends (fun t => deltaX4 x1 t _ _ _ _) hx2 (s1 false i3 i4 i5 i6) (s1 true i3 i4 i5 i6) (by unfold deltaX4; ring)
  have s3 : ∀ i4 i5 i6 : Bool, m < deltaX4 x1 x2 x3 (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := fun i4 i5 i6 =>
    affine_gt_of_ends (fun t => deltaX4 x1 x2 t _ _ _) hx3 (s2 false i4 i5 i6) (s2 true i4 i5 i6) (by unfold deltaX4; ring)
  have s4 : ∀ i5 i6 : Bool, m < deltaX4 x1 x2 x3 x4 (if i5 then b5 else a5) (if i6 then b6 else a6) := fun i5 i6 =>
    affine_gt_of_ends (fun t => deltaX4 x1 x2 x3 t _ _) hx4 (s3 false i5 i6) (s3 true i5 i6) (by unfold deltaX4; ring)
  have s5 : ∀ i6 : Bool, m < deltaX4 x1 x2 x3 x4 x5 (if i6 then b6 else a6) := fun i6 =>
    affine_gt_of_ends (fun t => deltaX4 x1 x2 x3 x4 t _) hx5 (s4 false i6) (s4 true i6) (by unfold deltaX4; ring)
  exact affine_gt_of_ends (fun t => deltaX4 x1 x2 x3 x4 x5 t) hx6 (s5 false) (s5 true) (by unfold deltaX4; ring)

def deltaX4Q (x1 x2 x3 x4 x5 x6 : ℚ) : ℚ :=
  x1 * (-x1 + x2 + x3 - 2 * x4 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6

def deltaX4BoxGtQ (m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℚ) : Bool :=
  [false, true].all fun i1 => [false, true].all fun i2 => [false, true].all fun i3 =>
  [false, true].all fun i4 => [false, true].all fun i5 => [false, true].all fun i6 =>
    decide (m < deltaX4Q (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
                         (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6))

theorem deltaX4_gt_of_boxQ {m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℚ}
    (hchk : deltaX4BoxGtQ m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : (a1 : ℝ) ≤ x1 ∧ x1 ≤ (b1 : ℝ)) (hx2 : (a2 : ℝ) ≤ x2 ∧ x2 ≤ (b2 : ℝ))
    (hx3 : (a3 : ℝ) ≤ x3 ∧ x3 ≤ (b3 : ℝ)) (hx4 : (a4 : ℝ) ≤ x4 ∧ x4 ≤ (b4 : ℝ))
    (hx5 : (a5 : ℝ) ≤ x5 ∧ x5 ≤ (b5 : ℝ)) (hx6 : (a6 : ℝ) ≤ x6 ∧ x6 ≤ (b6 : ℝ)) :
    (m : ℝ) < deltaX4 x1 x2 x3 x4 x5 x6 := by
  refine deltaX4_gt_of_corners hx1 hx2 hx3 hx4 hx5 hx6 fun i1 i2 i3 i4 i5 i6 => ?_
  have hq : (m : ℝ) < (deltaX4Q (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
      (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) : ℚ) := by
    exact_mod_cast box6_all_true hchk i1 i2 i3 i4 i5 i6
  have hite : ∀ (b : Bool) (u v : ℚ), ((if b then u else v : ℚ) : ℝ) = if b then (u : ℝ) else (v : ℝ) := fun b _ _ => by cases b <;> rfl
  unfold deltaX4Q at hq; push_cast at hq; simp only [hite] at hq
  convert hq using 1; unfold deltaX4; ring

theorem upsX_pos_of_tri {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : b < a + c) (h3 : a < b + c) : 0 < upsX (a * a) (b * b) (c * c) := by
  rw [upsX_sq_heron]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

theorem deltaX4_44_neg {x1 x2 x3 x4 : ℝ}
    (h1l : 4 ≤ x1) (_h1h : x1 ≤ 6.3504) (h2l : 4 ≤ x2) (h2h : x2 ≤ 6.3504)
    (h3l : 4 ≤ x3) (h3h : x3 ≤ 6.3504) (h4l : 7.99 ≤ x4) :
    deltaX4 x1 x2 x3 x4 4 4 < 0 := by
  have _ := h2l; have _ := h3l; unfold deltaX4
  have halg : x1 * (-x1 + x2 + x3 - 2 * x4 + 4 + 4) + x2 * 4 + x3 * 4 - x2 * x3 - 4 * 4 =
      (x1 - 4) * (-x1 - 4 + x2 + x3 - 7.98) - (8 - x2) * (8 - x3) + 0.08 - 2 * x1 * (x4 - 7.99) := by ring
  have h1 : (x1 - 4) * (-x1 - 4 + x2 + x3 - 7.98) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [h1l]) (by linarith only [h1l, h2h, h3h])
  have h2 : (1.6 : ℝ) * 1.6 ≤ (8 - x2) * (8 - x3) :=
    mul_le_mul (by linarith only [h2h]) (by linarith only [h3h]) (by norm_num) (by linarith only [h2h])
  have h3 : 0 ≤ 2 * x1 * (x4 - 7.99) :=
    mul_nonneg (by linarith only [h1l]) (by linarith only [h4l])
  linarith only [halg, h1, h2, h3]

theorem deltaX4_9_lt_four {x1 x2 x3 x5 x6 : ℝ}
    (h1l : 4 ≤ x1) (h1h : x1 ≤ 6.3504) (h2l : 4 ≤ x2) (h2h : x2 ≤ 6.3504)
    (h3l : 4 ≤ x3) (h3h : x3 ≤ 6.3504)
    (h5l : 4 ≤ x5) (h5h : x5 ≤ 5.02) (h6l : 4 ≤ x6) (h6h : x6 ≤ 5.02) :
    deltaX4 x1 x2 x3 9 x5 x6 < 4 := by
  have _ := h1h; have _ := h5l; have _ := h6l; unfold deltaX4
  have h56 : x1 * (-x1 + x2 + x3 - 2 * 9 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6 ≤
      x1 * (-x1 + x2 + x3 - 2 * 9 + 5.02 + 5.02) + x2 * 5.02 + x3 * 5.02 - x2 * x3 - 5.02 * 5.02 := by
    have hd : (x1 * (-x1 + x2 + x3 - 2 * 9 + 5.02 + 5.02) + x2 * 5.02 + x3 * 5.02 - x2 * x3 - 5.02 * 5.02) -
        (x1 * (-x1 + x2 + x3 - 2 * 9 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6) =
        (5.02 - x5) * (x1 + x2 - x6) + (5.02 - x6) * (x1 + x3 - 5.02) := by ring
    have ha := mul_nonneg (show 0 ≤ 5.02 - x5 by linarith only [h5h]) (show 0 ≤ x1 + x2 - x6 by linarith only [h1l, h2l, h6h])
    have hb := mul_nonneg (show 0 ≤ 5.02 - x6 by linarith only [h6h]) (show 0 ≤ x1 + x3 - 5.02 by linarith only [h1l, h3l])
    linarith only [hd, ha, hb]
  have h23 : x1 * (-x1 + x2 + x3 - 2 * 9 + 5.02 + 5.02) + x2 * 5.02 + x3 * 5.02 - x2 * x3 - 5.02 * 5.02 ≤
      x1 * (-x1 + 6.3504 + 6.3504 - 2 * 9 + 5.02 + 5.02) + 6.3504 * 5.02 + 6.3504 * 5.02 - 6.3504 * 6.3504 - 5.02 * 5.02 := by
    have hd : (x1 * (-x1 + 6.3504 + 6.3504 - 2 * 9 + 5.02 + 5.02) + 6.3504 * 5.02 + 6.3504 * 5.02 - 6.3504 * 6.3504 - 5.02 * 5.02) -
        (x1 * (-x1 + x2 + x3 - 2 * 9 + 5.02 + 5.02) + x2 * 5.02 + x3 * 5.02 - x2 * x3 - 5.02 * 5.02) =
        (6.3504 - x2) * (x1 + 5.02 - x3) + (6.3504 - x3) * (x1 + 5.02 - 6.3504) := by ring
    have ha := mul_nonneg (show 0 ≤ 6.3504 - x2 by linarith only [h2h]) (show 0 ≤ x1 + 5.02 - x3 by linarith only [h1l, h3h])
    have hb := mul_nonneg (show 0 ≤ 6.3504 - x3 by linarith only [h3h]) (show 0 ≤ x1 + 5.02 - 6.3504 by linarith only [h1l])
    linarith only [hd, ha, hb]
  have h1 : x1 * (-x1 + 6.3504 + 6.3504 - 2 * 9 + 5.02 + 5.02) + 6.3504 * 5.02 + 6.3504 * 5.02 - 6.3504 * 6.3504 - 5.02 * 5.02 =
      -(x1 - 4) ^ 2 - 3.2592 * (x1 - 4) + 1.19323584 := by ring
  linarith only [h56, h23, h1, h1l, sq_nonneg (x1 - 4)]

/-! ## 2. Soundness of `MonoPolyCerts.num1Poly4` and Superboxes S1–S7 -/

private theorem bern_single_pos {n : ℕ} {p : Poly n} {d : Fin n → ℕ}
    (hc : BernBoxCore.allDegsOK [p] [d] = true ∧
      BernBoxCore.checkBoxTree [p] [d] (unitBox n) (.leaf [(0, 1)]) = true)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) : 0 < evalPoly p t := by
  obtain ⟨q, hq, hp⟩ := checkBoxTree_sound [p] [d] (.leaf [(0, 1)]) hc.1 hc.2 t ht
  simp only [List.mem_singleton] at hq; exact hq ▸ hp

private abbrev Bern4OK (p : Poly 4) : Prop :=
  BernBoxCore.allDegsOK [p] [degNum1] = true ∧
    BernBoxCore.checkBoxTree [p] [degNum1] (unitBox 4) (.leaf [(0, 1)]) = true

private noncomputable def rhoAt (c1 y : ℝ) : ℝ := 1 + (y - 2) * c1 / ((2 : ℝ) * h0 - 2)

private theorem rhoAt_const1 (y : ℝ) : rhoAt const1 y = rho y := by
  unfold rhoAt rho; have hc1 : const1 = sol0 / Real.pi := by have := pi_mul_const1; field_simp [Real.pi_pos.ne']; linarith
  rw [hc1]

private noncomputable def num1At4 (c1 y1 y2 y3 x4 x5 x6 : ℝ) : ℝ :=
  num1 (rhoAt c1 y1) (rhoAt c1 y2) (rhoAt c1 y3)
    (8 * (1 - (y2 * y2 + y3 * y3 - x4) / (2 * y2 * y3)))
    (8 * (1 - (y1 * y1 + y3 * y3 - x5) / (2 * y1 * y3)))
    (8 * (1 - (y1 * y1 + y2 * y2 - x6) / (2 * y1 * y2)))

private theorem eval_num1Poly4_alg (c1r Y1 Y2 Y3 X4 X5 X6 : ℝ) (hy1 : Y1 ≠ 0) (hy2 : Y2 ≠ 0) (hy3 : Y3 ≠ 0) :
    let E1 := 520000 + c1r * (Y1 - 200); let E2 := 520000 + c1r * (Y2 - 200); let E3 := 520000 + c1r * (Y3 - 200)
    let V := 4 * (2 * (Y2 * Y3) - Y2 * Y2 - Y3 * Y3 + 100 * X4)
    let W := 4 * (2 * (Y1 * Y3) - Y1 * Y1 - Y3 * Y3 + 100 * X5)
    let U := 4 * (2 * (Y1 * Y2) - Y1 * Y1 - Y2 * Y2 + 100 * X6)
    let Y123 := Y1 * Y2 * Y3; let Y23 := Y2 * Y3
    (-4 : ℝ) * (Y1 * (V * V) * E1 + 8 * ((Y23 * Y2 * W - Y23 * Y3 * U) * (E2 - E3)) -
      (16 * (Y123 * V) * E1 + ((Y2 * V * W - 8 * (Y123 * V)) * E2 + (Y3 * V * U - 8 * (Y123 * V)) * E3))) =
      (520000 : ℝ) * Y1 * (Y2 * Y3) ^ 2 * num1At4 (c1r / 10000) (Y1 / 100) (Y2 / 100) (Y3 / 100) (X4 / 100) (X5 / 100) (X6 / 100) := by
  unfold num1At4 num1 rhoAt; rw [show (2 : ℝ) * h0 - 2 = (52 : ℝ) / 100 by norm_num [h0]]; field_simp [hy1, hy2, hy3]; ring

private theorem num1At4_pos_of_cert {c1Num a4 w4 X5 X6 : Int} (hw4 : 0 < w4) (hcert : Bern4OK (num1Poly4 c1Num a4 w4 X5 X6))
    {y1 y2 y3 x4 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : (a4 : ℝ) / 100 ≤ x4 ∧ x4 ≤ ((a4 + w4 : Int) : ℝ) / 100) :
    0 < num1At4 ((c1Num : ℝ) / 10000) y1 y2 y3 x4 ((X5 : ℝ) / 100) ((X6 : ℝ) / 100) := by
  let t : Fin 4 → ℝ := ![(100 * y1 - 200) / 52, (100 * y2 - 200) / 52, (100 * y3 - 200) / 52, (100 * x4 - (a4 : ℝ)) / (w4 : ℝ)]
  have hw4R : (0 : ℝ) < (w4 : ℝ) := Int.cast_pos.mpr hw4
  have hpos := bern_single_pos hcert t (fun i => by
    fin_cases i <;> dsimp [t]
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
    · exact ⟨div_nonneg (by linarith) hw4R.le, (div_le_one hw4R).mpr (by push_cast at h4; linarith)⟩)
  have hmul : (5324800 : ℝ) * evalPoly (num1Poly4 c1Num a4 w4 X5 X6) t =
      (520000 : ℝ) * (100 * y1) * ((100 * y2) * (100 * y3)) ^ 2 *
        num1At4 ((c1Num : ℝ) / 10000) ((100 * y1) / 100) ((100 * y2) / 100) ((100 * y3) / 100) ((100 * x4) / 100) ((X5 : ℝ) / 100) ((X6 : ℝ) / 100) := by
    have ht0 : t 0 = (100 * y1 - 200) / 52 := rfl
    have ht1 : t 1 = (100 * y2 - 200) / 52 := rfl
    have ht2 : t 2 = (100 * y3 - 200) / 52 := rfl
    have ht3 : t 3 = (100 * x4 - (a4 : ℝ)) / (w4 : ℝ) := rfl
    rw [← eval_num1Poly4_alg (c1Num : ℝ) (100 * y1) (100 * y2) (100 * y3) (100 * x4) (X5 : ℝ) (X6 : ℝ)
        (by linarith) (by linarith) (by linarith)]
    unfold num1Poly4
    simp only [evalPoly, Kepler.Nli.Engines.BernPoly.evalListPoly]
    change (5324800 : ℝ) * _ = _
    simp only [show ∀ (f : Fin 4 → ℝ), f (Fin.succ 0) = f 1 from fun _ => rfl]
    push_cast
    have ht0' : (100 : ℝ) * y1 = 200 + 52 * t 0 := by linarith [ht0]
    have ht1' : (100 : ℝ) * y2 = 200 + 52 * t 1 := by linarith [ht1]
    have ht2' : (100 : ℝ) * y3 = 200 + 52 * t 2 := by linarith [ht2]
    have ht3' : (100 : ℝ) * x4 = (a4 : ℝ) + (w4 : ℝ) * t 3 := by field_simp [hw4R.ne'] at ht3; linarith
    rw [ht0', ht1', ht2', ht3']
    ring
  have hpos' : (0 : ℝ) < (5324800 : ℝ) * evalPoly (num1Poly4 c1Num a4 w4 X5 X6) t :=
    mul_pos (by norm_num) hpos
  rw [hmul, show (100 * y1) / 100 = y1 by ring, show (100 * y2) / 100 = y2 by ring,
      show (100 * y3) / 100 = y3 by ring, show (100 * x4) / 100 = x4 by ring] at hpos'
  exact (mul_pos_iff_of_pos_left (by
    have hy1 : 0 < y1 := by linarith
    have hy2 : 0 < y2 := by linarith
    have hy3 : 0 < y3 := by linarith
    positivity)).mp hpos'

private theorem num1_pos_of_certs {a4 w4 X5lo X5hi X6lo X6hi : Int} (hw4 : 0 < w4)
    (c400 : Bern4OK (num1Poly4 1754 a4 w4 X5lo X6lo)) (c401 : Bern4OK (num1Poly4 1754 a4 w4 X5lo X6hi))
    (c410 : Bern4OK (num1Poly4 1754 a4 w4 X5hi X6lo)) (c411 : Bern4OK (num1Poly4 1754 a4 w4 X5hi X6hi))
    (c500 : Bern4OK (num1Poly4 1755 a4 w4 X5lo X6lo)) (c501 : Bern4OK (num1Poly4 1755 a4 w4 X5lo X6hi))
    (c510 : Bern4OK (num1Poly4 1755 a4 w4 X5hi X6lo)) (c511 : Bern4OK (num1Poly4 1755 a4 w4 X5hi X6hi))
    {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : (a4 : ℝ) / 100 ≤ y4 * y4 ∧ y4 * y4 ≤ ((a4 + w4 : Int) : ℝ) / 100)
    (h5 : (X5lo : ℝ) / 100 ≤ y5 * y5 ∧ y5 * y5 ≤ (X5hi : ℝ) / 100)
    (h6 : (X6lo : ℝ) / 100 ≤ y6 * y6 ∧ y6 * y6 ≤ (X6hi : ℝ) / 100) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  rw [show num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) =
      num1At4 const1 y1 y2 y3 (y4 * y4) (y5 * y5) (y6 * y6) by unfold num1At4 xrr; simp only [rhoAt_const1]]
  have i56 : ∀ {c1 : Int}, Bern4OK (num1Poly4 c1 a4 w4 X5lo X6lo) → Bern4OK (num1Poly4 c1 a4 w4 X5lo X6hi) →
      Bern4OK (num1Poly4 c1 a4 w4 X5hi X6lo) → Bern4OK (num1Poly4 c1 a4 w4 X5hi X6hi) →
      0 < num1At4 ((c1 : ℝ) / 10000) y1 y2 y3 (y4 * y4) (y5 * y5) (y6 * y6) := fun p00 p01 p10 p11 =>
    affine_gt_of_ends (fun t => num1At4 _ y1 y2 y3 (y4 * y4) t (y6 * y6)) h5
      (affine_gt_of_ends (fun t => num1At4 _ y1 y2 y3 (y4 * y4) _ t) h6 (num1At4_pos_of_cert hw4 p00 h1 h2 h3 h4) (num1At4_pos_of_cert hw4 p01 h1 h2 h3 h4) (by unfold num1At4 num1; ring))
      (affine_gt_of_ends (fun t => num1At4 _ y1 y2 y3 (y4 * y4) _ t) h6 (num1At4_pos_of_cert hw4 p10 h1 h2 h3 h4) (num1At4_pos_of_cert hw4 p11 h1 h2 h3 h4) (by unfold num1At4 num1; ring))
      (by unfold num1At4 num1; ring)
  exact affine_gt_of_ends (fun t => num1At4 t y1 y2 y3 (y4 * y4) (y5 * y5) (y6 * y6))
    (by simpa using const1_bounds) (i56 c400 c401 c410 c411) (i56 c500 c501 c510 c511) (by unfold num1At4 num1 rhoAt; ring)

private theorem sq_mem_t11 {y a b lo hi : ℝ} (h : a ≤ y ∧ y ≤ b) (ha : 0 ≤ a)
    (hlo : lo ≤ a * a) (hhi : b * b ≤ hi) : lo ≤ y * y ∧ y * y ≤ hi :=
  ⟨le_trans hlo (mul_le_mul h.1 h.1 ha (le_trans ha h.1)),
   le_trans (mul_le_mul h.2 h.2 (le_trans ha h.1) (le_trans ha (le_trans h.1 h.2))) hhi⟩

theorem num1_pos_S1 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 2.52) (h5 : 2 ≤ y5 ∧ y5 ≤ 3.01) (h6 : 2.52 ≤ y6 ∧ y6 ≤ 3.01) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) :=
  num1_pos_of_certs (by decide) cert_S1_1754_400_635 cert_S1_1754_400_907 cert_S1_1754_907_635 cert_S1_1754_907_907
    cert_S1_1755_400_635 cert_S1_1755_400_907 cert_S1_1755_907_635 cert_S1_1755_907_907 h1 h2 h3
    (sq_mem_t11 h4 (by norm_num) (by norm_num) (by norm_num))
    (sq_mem_t11 h5 (by norm_num) (by norm_num) (by norm_num))
    (sq_mem_t11 h6 (by norm_num) (by norm_num) (by norm_num))

theorem num1_pos_S2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.52 ≤ y4 ∧ y4 ≤ 3.01) (h5 : 2.52 ≤ y5 ∧ y5 ≤ 3.01) (h6 : 2.52 ≤ y6 ∧ y6 ≤ 3.01) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) :=
  num1_pos_of_certs (by decide) cert_S2_1754_635_635 cert_S2_1754_635_907 cert_S2_1754_907_635 cert_S2_1754_907_907
    cert_S2_1755_635_635 cert_S2_1755_635_907 cert_S2_1755_907_635 cert_S2_1755_907_907 h1 h2 h3
    (sq_mem_t11 h4 (by norm_num) (by norm_num) (by norm_num))
    (sq_mem_t11 h5 (by norm_num) (by norm_num) (by norm_num))
    (sq_mem_t11 h6 (by norm_num) (by norm_num) (by norm_num))

theorem num1_pos_S3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.52 ≤ y4 ∧ y4 ≤ 3.01) (h5 : 2.8284 ≤ y5 ∧ y5 ≤ 3.01) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) :=
  num1_pos_of_certs (by decide) cert_S3_1754_799_400 cert_S3_1754_799_636 cert_S3_1754_907_400 cert_S3_1754_907_636
    cert_S3_1755_799_400 cert_S3_1755_799_636 cert_S3_1755_907_400 cert_S3_1755_907_636 h1 h2 h3
    (sq_mem_t11 h4 (by norm_num) (by norm_num) (by norm_num))
    (sq_mem_t11 h5 (by norm_num) (by norm_num) (by norm_num))
    (sq_mem_t11 h6 (by norm_num) (by norm_num) (by norm_num))

theorem num1_pos_S4 {y1 y2 y3 y4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h4 : 3.01 ≤ y4 ∧ y4 ≤ 3.166) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 3.01) (xrr y1 y2 2) :=
  num1_pos_of_certs (by decide) cert_S4_1754_906_400 cert_S4_1754_906_400 cert_S4_1754_907_400 cert_S4_1754_907_400
    cert_S4_1755_906_400 cert_S4_1755_906_400 cert_S4_1755_907_400 cert_S4_1755_907_400 h1 h2 h3
    (sq_mem_t11 h4 (by norm_num) (by norm_num) (by norm_num)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

theorem num1_pos_S5 {y1 y2 y3 y4 y5 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.52 ≤ y4 ∧ y4 ≤ 2.90) (h5 : 2.52 ≤ y5 ∧ y5 ≤ 3.01) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 2) :=
  num1_pos_of_certs (by decide) cert_S5_1754_635_400 cert_S5_1754_635_400 cert_S5_1754_907_400 cert_S5_1754_907_400
    cert_S5_1755_635_400 cert_S5_1755_635_400 cert_S5_1755_907_400 cert_S5_1755_907_400 h1 h2 h3
    (sq_mem_t11 h4 (by norm_num) (by norm_num) (by norm_num))
    (sq_mem_t11 h5 (by norm_num) (by norm_num) (by norm_num)) ⟨by norm_num, by norm_num⟩

theorem num1_pos_S6 {y1 y2 y3 y4 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.52 ≤ y4 ∧ y4 ≤ 3.01) (h6 : 2.90 ≤ y6 ∧ y6 ≤ 3.01) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 2) (xrr y1 y2 y6) :=
  num1_pos_of_certs (by decide) cert_S6_1754_400_841 cert_S6_1754_400_907 cert_S6_1754_400_841 cert_S6_1754_400_907
    cert_S6_1755_400_841 cert_S6_1755_400_907 cert_S6_1755_400_841 cert_S6_1755_400_907 h1 h2 h3
    (sq_mem_t11 h4 (by norm_num) (by norm_num) (by norm_num)) ⟨by norm_num, by norm_num⟩
    (sq_mem_t11 h6 (by norm_num) (by norm_num) (by norm_num))

theorem num1_pos_S7 {y1 y2 y3 y4 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4 ∧ y4 ≤ 3.237) (h6 : 3.01 ≤ y6 ∧ y6 ≤ 3.237) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 2) (xrr y1 y2 y6) :=
  num1_pos_of_certs (by decide) cert_S7_1754_400_906 cert_S7_1754_400_1048 cert_S7_1754_400_906 cert_S7_1754_400_1048
    cert_S7_1755_400_906 cert_S7_1755_400_1048 cert_S7_1755_400_906 cert_S7_1755_400_1048 h1 h2 h3
    (sq_mem_t11 h4 (by norm_num) (by norm_num) (by norm_num)) ⟨by norm_num, by norm_num⟩
    (sq_mem_t11 h6 (by norm_num) (by norm_num) (by norm_num))

theorem num1_sym23 (e1 e2 e3 a2 b2 c2 : ℝ) : num1 e1 e2 e3 a2 b2 c2 = num1 e1 e3 e2 a2 c2 b2 := by unfold num1; ring

theorem taum_pin_y4 {y1 y2 y3 lo y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hlo : 0 < lo) (hle : lo ≤ y4)
    (hbox : ∀ c ∈ Set.Icc lo y4, 0 < deltaY y1 y2 y3 c y5 y6 ∧ 0 < upsX (y2 * y2) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Ioo lo y4, 0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 c) (xrr y1 y3 y5) (xrr y1 y2 y6)) :
    taum y1 y2 y3 lo y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
  simpa only [zero_mul, add_zero] using taumCombo_monoOn_y4 0 y1 y2 y3 lo y4 y5 y6 hy1 hy2 hy3 hlo hle hbox
    (by simpa only [add_zero] using hnum) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

theorem taum_pin_y5 {y1 y2 y3 y4 lo y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hlo : 0 < lo) (hle : lo ≤ y5)
    (hbox : ∀ c ∈ Set.Icc lo y5, 0 < deltaY y1 y2 y3 y4 c y6 ∧ 0 < upsX (y1 * y1) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Ioo lo y5, 0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 c) (xrr y1 y2 y6) (xrr y2 y3 y4)) :
    taum y1 y2 y3 y4 lo y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
  simpa only [zero_mul, add_zero] using taumCombo_monoOn_y5 0 y1 y2 y3 y4 lo y5 y6 hy1 hy2 hy3 hlo hle hbox
    (by simpa only [add_zero] using hnum) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

theorem taum_pin_y6 {y1 y2 y3 y4 y5 lo y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hlo : 0 < lo) (hle : lo ≤ y6)
    (hbox : ∀ c ∈ Set.Icc lo y6, 0 < deltaY y1 y2 y3 y4 y5 c ∧ 0 < upsX (y1 * y1) (y2 * y2) (c * c))
    (hnum : ∀ c ∈ Set.Ioo lo y6, 0 < num1 (rho y3) (rho y1) (rho y2) (xrr y1 y2 c) (xrr y2 y3 y4) (xrr y1 y3 y5)) :
    taum y1 y2 y3 y4 y5 lo ≤ taum y1 y2 y3 y4 y5 y6 := by
  simpa only [zero_mul, add_zero] using taumCombo_monoOn_y6 0 y1 y2 y3 y4 y5 lo y6 hy1 hy2 hy3 hlo hle hbox
    (by simpa only [add_zero] using hnum) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-! ## 3. Box B (`5708`, `1586`, `5429`) hull and linear lower bounds -/

theorem boxB_d126_gt20_of_ge229 {y1 y2 y6 : ℝ}
    (h1 : 2.29 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h6 : 3.01 ≤ y6 ∧ y6 ≤ 3.237) :
    20 < deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (y6 * y6) := by
  let t : Fin 3 → ℝ := ![(1000 * y1 - 2290) / 230, (1000 * y2 - 2000) / 520, (1000 * y6 - 3010) / 227]
  have hpos := bern_single_pos cert_BoxBOut t (fun i => by fin_cases i <;> (dsimp [t]; constructor <;> linarith))
  have hev : evalPoly polyBoxBOut t = (1000000000000000000 : ℝ) * (deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (y6 * y6) - 20) := by
    unfold polyBoxBOut; simp only [c_evalPoly_sub, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]; dsimp [t]; push_cast; unfold deltaX; ring
  linarith

theorem boxB_d126_L126_gt20 {y1 y2 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 2.29) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.29) :
    20 < deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 ((1.04 + 0.5 * y1 + 0.5 * y2) * (1.04 + 0.5 * y1 + 0.5 * y2)) := by
  let t : Fin 2 → ℝ := ![(200 * y1 - 400) / 58, (200 * y2 - 400) / 58]
  have hpos := bern_single_pos cert_BoxBL126 t (fun i => by fin_cases i <;> (dsimp [t]; constructor <;> linarith))
  have hev : evalPoly polyBoxBL126 t = (64000000000000 : ℝ) *
      (deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 ((1.04 + 0.5 * y1 + 0.5 * y2) * (1.04 + 0.5 * y1 + 0.5 * y2)) - 20) := by
    unfold polyBoxBL126; simp only [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]; dsimp [t]; push_cast; unfold deltaX; ring
  linarith

theorem boxB_d126_305_gt20 {y1 y2 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 2.29) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.29) :
    20 < deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (3.05 * 3.05) := by
  let t : Fin 2 → ℝ := ![(100 * y1 - 200) / 29, (100 * y2 - 200) / 29]
  have hpos := bern_single_pos cert_BoxB305 t (fun i => by fin_cases i <;> (dsimp [t]; constructor <;> linarith))
  have hev : evalPoly polyBoxB305 t = (1000000000000 : ℝ) * (deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (3.05 * 3.05) - 20) := by
    unfold polyBoxB305; simp only [c_evalPoly_sub, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]; dsimp [t]; push_cast; unfold deltaX; ring
  linarith

theorem boxB_d126_hull {y1 y2 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h6 : 3.01 ≤ y6 ∧ y6 ≤ 3.237)
    (hle : deltaX (y1 * y1) (y2 * y2) (4 * h0 * h0) 4 4 (y6 * y6) ≤ 20) :
    y1 ≤ 2.29 ∧ y2 ≤ 2.29 ∧ 1.04 + 0.5 * y1 + 0.5 * y2 ≤ y6 ∧ 3.05 ≤ y6 := by
  rw [show (4 : ℝ) * h0 * h0 = 2.52 * 2.52 by norm_num [h0]] at hle
  have hy1 : y1 ≤ 2.29 := by by_contra hgt; push Not at hgt; linarith [boxB_d126_gt20_of_ge229 ⟨hgt.le, h1.2⟩ h2 h6]
  have hy2 : y2 ≤ 2.29 := by
    by_contra hgt; push Not at hgt
    have : deltaX (y2 * y2) (y1 * y1) (2.52 * 2.52) 4 4 (y6 * y6) = deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (y6 * y6) := by unfold deltaX; ring
    linarith [boxB_d126_gt20_of_ge229 ⟨hgt.le, h2.2⟩ h1 h6]
  have hy1sq := sq_mem_t11 ⟨h1.1, hy1⟩ (by norm_num) (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (2.29 : ℝ) * 2.29 ≤ 6.3504)
  have hy2sq := sq_mem_t11 ⟨h2.1, hy2⟩ (by norm_num) (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (2.29 : ℝ) * 2.29 ≤ 6.3504)
  have hneg : ∀ u, 3.01 ≤ u → 0 < -deltaX4 (2.52 * 2.52) (y1 * y1) (y2 * y2) (u * u) 4 4 := fun u hu => by
    have husq : (7.99 : ℝ) ≤ u * u := le_trans (by norm_num) (mul_le_mul hu hu (by norm_num) (by linarith only [hu]))
    linarith only [deltaX4_44_neg (x1 := 2.52 * 2.52) (x2 := y1 * y1) (x3 := y2 * y2) (x4 := u * u) (by norm_num) (by norm_num) hy1sq.1 hy1sq.2 hy2sq.1 hy2sq.2 husq]
  have hlower : ∀ b, 3.01 ≤ b → 20 < deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (b * b) → b ≤ y6 := fun b hb hgt => by
    by_contra hlt; push Not at hlt
    have hsym : ∀ u, deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 u = deltaX (2.52 * 2.52) (y1 * y1) (y2 * y2) u 4 4 := fun _ => by unfold deltaX; ring
    rw [hsym] at hle hgt
    linarith [deltaX_ear_lt_of_lt (s1 := 2.52 * 2.52) (a := y1) (b := y2) (by linarith) hlt (hneg y6 h6.1) (hneg b hb)]
  exact ⟨hy1, hy2, hlower _ (by linarith) (boxB_d126_L126_gt20 ⟨h1.1, hy1⟩ ⟨h2.1, hy2⟩), hlower 3.05 (by norm_num) (boxB_d126_305_gt20 ⟨h1.1, hy1⟩ ⟨h2.1, hy2⟩)⟩

theorem box126_taum_lower_y5_229 {y1 y2 y3 y5 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ 2.29) (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ 2.29) (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ 2.52)
    (h5l : (3.01 : ℝ) ≤ y5) (h5h : y5 ≤ 3.237) (h6l : (3.05 : ℝ) ≤ y6) (h6h : y6 ≤ 3.237) :
    taum y1 y2 y3 2 3.01 y6 + (0.15 : ℝ) * (y5 - 3.01) ≤ taum y1 y2 y3 2 y5 y6 := by
  have h := box135_taum_lower_y6 (y1 := y1) (y2 := y3) (y3 := y2) (y5 := y6) (y6 := y5)
    h1l (by norm_num; linarith) h3l (by norm_num; linarith) h2l (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  rw [Slim.BoxBMono.taum_swap23 y1 y2 y3 2 ((301 : ℝ) / 100) y6, Slim.BoxBMono.taum_swap23 y1 y2 y3 2 y5 y6] at h
  norm_num at h ⊢; exact h

theorem boxB_5429_linear_lb {y1 y3 y5 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.29) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h5 : 3.01 ≤ y5 ∧ y5 ≤ 3.237) :
    (-0.052 : ℝ) + 0.30 * (y1 - 2) + 0.24 * (y3 - 2) ≤
      0.15 * (y5 - 3.01) + muY_t11 2 y1 y3 * Real.sqrt (deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4) - sol0 := by
  let t : Fin 3 → ℝ := ![(1000 * y1 - 2000) / 290, (1000 * y3 - 2000) / 520, (1000 * y5 - 3010) / 227]
  have hpos := bern_single_pos cert_5429LB t (fun i => by fin_cases i <;> (dsimp [t]; constructor <;> linarith))
  set A : ℝ := (-0.052 : ℝ) + 0.551286 + 0.30 * (y1 - 2) + 0.24 * (y3 - 2) - 0.15 * (y5 - 3.01)
  have hev : evalPoly poly5429LB t = (10000000000000000000000000000 : ℝ) *
      (muY_t11 2 y1 y3 ^ 2 * deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4 - A ^ 2) := by
    unfold poly5429LB; simp only [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_mul, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp [t, A]; push_cast; unfold muY_t11 deltaX; ring
  have hsq : A ^ 2 < muY_t11 2 y1 y3 ^ 2 * deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4 := by linarith
  have hmu : 0 < muY_t11 2 y1 y3 := by unfold muY_t11; linarith
  have hd_nn : 0 ≤ deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4 := by
    by_contra hneg; push Not at hneg
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (muY_t11 2 y1 y3)) hneg.le
    linarith only [hsq, sq_nonneg A, h1]
  have hrt : A ≤ muY_t11 2 y1 y3 * Real.sqrt (deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4) := by
    have hsq' : A ^ 2 ≤ (muY_t11 2 y1 y3 * Real.sqrt (deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd_nn]; exact hsq.le
    exact (le_abs_self A).trans
      ((sq_le_sq.mp hsq').trans_eq (abs_of_nonneg (mul_nonneg hmu.le (Real.sqrt_nonneg _))))
  dsimp [A] at hrt; linarith [sol0_bounds.2]

theorem boxB_1586_flatTerm2_lb {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.29) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.29) (h5 : 3.01 ≤ y5 ∧ y5 ≤ 3.237) :
    (-0.271 : ℝ) + 0.848 * (y1 - 2) + 0.848 * (y3 - 2) + (5 / 4 : ℝ) * (3.237 - y5) ≤
      yOfX (flatTerm2_135x_t11 20 4 4) y1 y2 y3 y4 y5 y6 := by
  let t : Fin 3 → ℝ := ![(10000 * y1 - 20000) / 2900, (10000 * y3 - 20000) / 2900, (10000 * y5 - 30100) / 2270]
  have hpos := bern_single_pos cert_1586Le t (fun i => by fin_cases i <;> (dsimp [t]; constructor <;> linarith))
  set Le : ℝ := (2.265 : ℝ) + 0.80 * (y1 - 2) + 0.80 * (y3 - 2) + 1.20 * (3.237 - y5)
  have hev : evalPoly poly1586Le t = (15625000000000000000000 : ℝ) * (deltaX (Le * Le) (y1 * y1) (y3 * y3) (y5 * y5) 4 4 - 20) := by
    unfold poly1586Le; simp only [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp [t, Le]; push_cast; unfold deltaX; ring
  have hft : flatTerm_t11 Le ≤ yOfX (flatTerm2_135x_t11 20 4 4) y1 y2 y3 y4 y5 y6 :=
    flatTermX_edge2_ge (by dsimp [Le]; linarith only [h1.1, h3.1, h5.2])
      (mul_pos (by linarith only [h5.1]) (by linarith only [h5.1])) (by linarith only [hpos, hev])
  have hden : (2 : ℝ) * h0 - 2 = (52 : ℝ) / 100 := by norm_num [h0]
  have hsol := sol0_bounds
  have hrat_lo : (1.06016 : ℝ) ≤ sol0 / ((2 : ℝ) * h0 - 2) := by rw [hden]; linarith only [hsol.1]
  have hrat_hi : sol0 / ((2 : ℝ) * h0 - 2) ≤ (1.06017 : ℝ) := by rw [hden]; linarith only [hsol.2]
  have hft_eq : flatTerm_t11 Le = (sol0 / ((2 : ℝ) * h0 - 2)) * (0.80 * (y1 - 2) + 0.80 * (y3 - 2) + 1.20 * (3.237 - y5)) -
      0.255 * (sol0 / ((2 : ℝ) * h0 - 2)) := by
    unfold flatTerm_t11; dsimp [Le]; rw [show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]; ring
  have hm := mul_le_mul_of_nonneg_right hrat_lo (show 0 ≤ 0.80 * (y1 - 2) + 0.80 * (y3 - 2) + 1.20 * (3.237 - y5) by linarith only [h1.1, h3.1, h5.2])
  linarith only [hft, hft_eq, hm, hrat_hi, h1.1, h3.1, h5.2]

/-! ## 4. `2314572187`, `7796879304`, and `5202826650_a` barrier & bridge lemmas -/

private theorem bern_box252_pos {p : Poly 3}
    (hc : BernBoxCore.allDegsOK [p] [deg7796] = true ∧ BernBoxCore.checkBoxTree [p] [deg7796] (unitBox 3) (.leaf [(0, 1)]) = true)
    {y1 y2 y3 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) :
    0 < evalPoly p ![(5000 * y1 - 10000) / 2600, (5000 * y2 - 10000) / 2600, (5000 * y3 - 10000) / 2600] :=
  bern_single_pos hc _ (fun i => by fin_cases i <;> (dsimp; constructor <;> linarith))

theorem delta_u4_2314_lt_80 {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) :
    deltaX (y1 * y1) (y2 * y2) (y3 * y3) (u4_2314 y1 y2 y3 * u4_2314 y1 y2 y3) 4 4 < 80 := by
  have hpos := bern_box252_pos cert_2314U4 h1 h2 h3
  have hev : evalPoly poly2314U4 ![(5000 * y1 - 10000) / 2600, (5000 * y2 - 10000) / 2600, (5000 * y3 - 10000) / 2600] =
      (244140625000000000000 : ℝ) * (80 - deltaX (y1 * y1) (y2 * y2) (y3 * y3) (u4_2314 y1 y2 y3 * u4_2314 y1 y2 y3) 4 4) := by
    unfold poly2314U4; simp only [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp; push_cast; unfold u4_2314 deltaX; ring
  linarith

theorem delta_l4_7796_gt_80 {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) :
    80 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (l4_7796 y1 y2 y3 * l4_7796 y1 y2 y3) 4 4 := by
  have hpos := bern_box252_pos cert_7796L4 h1 h2 h3
  have hev : evalPoly poly7796L4 ![(5000 * y1 - 10000) / 2600, (5000 * y2 - 10000) / 2600, (5000 * y3 - 10000) / 2600] =
      (244140625000000000000 : ℝ) * (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (l4_7796 y1 y2 y3 * l4_7796 y1 y2 y3) 4 4 - 80) := by
    unfold poly7796L4; simp only [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp; push_cast; unfold l4_7796 deltaX; ring
  linarith

theorem delta_h4_7796_lt_0 {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) :
    deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((l4_7796 y1 y2 y3 + 0.34) * (l4_7796 y1 y2 y3 + 0.34)) 4 4 < 0 := by
  have hpos := bern_box252_pos cert_7796H4 h1 h2 h3
  have hev : evalPoly poly7796H4 ![(5000 * y1 - 10000) / 2600, (5000 * y2 - 10000) / 2600, (5000 * y3 - 10000) / 2600] =
      -(244140625000000000000 : ℝ) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((l4_7796 y1 y2 y3 + 0.34) * (l4_7796 y1 y2 y3 + 0.34)) 4 4 := by
    unfold poly7796H4; simp only [c_evalPoly_neg, c_evalPoly_add, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp; push_cast; unfold l4_7796 deltaX; ring
  linarith

theorem deltaX4_l4_7796_neg {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (l4_7796 y1 y2 y3 * l4_7796 y1 y2 y3) 4 4 < 0 := by
  have hl4 : (2.83 : ℝ) ≤ l4_7796 y1 y2 y3 := by unfold l4_7796; linarith only [h1.2, h2.1, h3.1]
  have h1s := sq_mem_t11 h1 (by norm_num) (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (2.52 : ℝ) * 2.52 ≤ 6.3504)
  have h2s := sq_mem_t11 h2 (by norm_num) (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (2.52 : ℝ) * 2.52 ≤ 6.3504)
  have h3s := sq_mem_t11 h3 (by norm_num) (by norm_num : (4 : ℝ) ≤ 2 * 2) (by norm_num : (2.52 : ℝ) * 2.52 ≤ 6.3504)
  have h4s : (7.99 : ℝ) ≤ l4_7796 y1 y2 y3 * l4_7796 y1 y2 y3 :=
    le_trans (by norm_num) (mul_le_mul hl4 hl4 (by norm_num) (by linarith only [hl4]))
  exact deltaX4_44_neg h1s.1 h1s.2 h2s.1 h2s.2 h3s.1 h3s.2 h4s

theorem taum_eq_sqrt_mul_tauResidualX_252 {y2 y3 y4 : ℝ} (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4)
    (hd1 : deltaX4 (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 < 0)
    (hd2 : 0 < deltaX4 (y2 * y2) (y3 * y3) (2.52 * 2.52) 4 4 (y4 * y4))
    (hd3 : 0 < deltaX4 (y3 * y3) (2.52 * 2.52) (y2 * y2) 4 (y4 * y4) 4) :
    taum 2.52 y2 y3 y4 2 2 =
      Real.sqrt (deltaX (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4) *
        tauResidualX_t11 (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
  have h1 : (0 : ℝ) < 2.52 := by norm_num
  have h4eq : (4 : ℝ) = 2 * 2 := by norm_num
  rw [← Kepler.Nli.T11Direct.K2Flat56Sound.taumX4Atn_eq_taum h1 hy2 hy3 (by rwa [← h4eq])]
  unfold Kepler.Nli.T11Direct.K2Flat56Sound.taumX4Atn tauResidualX_t11
    rotate2_t11 rotate3_t11 rhazimXDivSqrtdeltaPosbranch_t11 dihXDivSqrtdeltaPosbranch_t11
  set D := deltaX (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4; set sD := Real.sqrt D
  have hsD : 0 < sD := Real.sqrt_pos.mpr hD
  have hrot2 : deltaX (y2 * y2) (y3 * y3) (2.52 * 2.52) 4 4 (y4 * y4) = D := by dsimp [D]; unfold deltaX; ring
  have hrot3 : deltaX (y3 * y3) (2.52 * 2.52) (y2 * y2) 4 (y4 * y4) 4 = D := by dsimp [D]; unfold deltaX; ring
  have hsq4 : ∀ {y : ℝ}, 0 < y → Real.sqrt (4 * (y * y)) = 2 * y := fun {y} hy => by
    rw [show (4 : ℝ) * (y * y) = (2 * y) * (2 * y) by ring]; exact Real.sqrt_mul_self (by linarith)
  have hsp : ∀ {y : ℝ}, 0 < y → Real.sqrt (4 * (y * y) * D) = 2 * y * sD := fun {y} hy => by rw [Real.sqrt_mul (by positivity), hsq4 hy]
  have hmatan : ∀ {y d : ℝ}, 0 < y → d ≠ 0 → matan_t11 (4 * (y * y) * D / d ^ 2) = Real.arctan (2 * y * sD / |d|) / (2 * y * sD / |d|) := fun {y d} hy hd => by
    have hu : 0 < 4 * (y * y) * D / d ^ 2 := div_pos (by positivity) (sq_pos_of_ne_zero hd)
    unfold matan_t11; rw [ite_eq_right_iff.mpr (fun h => absurd h hu.ne'), ite_eq_left_iff.mpr (fun h => absurd hu h),
      Real.sqrt_div (by positivity), hsp hy, Real.sqrt_sq_eq_abs]
  have hatn_neg : ∀ {y d : ℝ}, 0 < y → d < 0 → Real.pi / 2 + Real.arctan (-d / (2 * y * sD)) =
      Real.pi + sD * (2 * y / d * matan_t11 (4 * (y * y) * D / d ^ 2)) := fun {y d} hy hd => by
    have hinv := Real.arctan_inv_of_pos (div_pos (by linarith : 0 < -d) (by positivity : 0 < 2 * y * sD))
    rw [show (-d / (2 * y * sD))⁻¹ = 2 * y * sD / (-d) by field_simp] at hinv
    rw [hmatan hy hd.ne, abs_of_neg hd, show Real.arctan (-d / (2 * y * sD)) = Real.pi / 2 - Real.arctan (2 * y * sD / (-d)) by linarith]
    field_simp [hd.ne, hy.ne', hsD.ne']; ring
  have hatn_pos : ∀ {y d : ℝ}, 0 < y → 0 < d → Real.pi / 2 + Real.arctan (-d / (2 * y * sD)) =
      sD * (2 * y / d * matan_t11 (4 * (y * y) * D / d ^ 2)) := fun {y d} hy hd => by
    have hinv := Real.arctan_inv_of_pos (div_pos hd (by positivity : 0 < 2 * y * sD))
    rw [show (d / (2 * y * sD))⁻¹ = 2 * y * sD / d by field_simp] at hinv
    rw [show -d / (2 * y * sD) = -(d / (2 * y * sD)) by ring, Real.arctan_neg,
        show Real.pi / 2 + -Real.arctan (d / (2 * y * sD)) = Real.arctan (2 * y * sD / d) by linarith, hmatan hy hd.ne', abs_of_pos hd]
    field_simp [hd.ne', hy.ne', hsD.ne']
  dsimp only; rw [← h4eq]
  change (1 + const1 * (25 / 13) * (2.52 - 2)) * (Real.pi / 2 + Real.arctan (-deltaX4 (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 / Real.sqrt (4 * (2.52 * 2.52) * D))) +
    (1 + const1 * (25 / 13) * (y2 - 2)) * (Real.pi / 2 + Real.arctan (-deltaX4 (y2 * y2) (y3 * y3) (2.52 * 2.52) 4 4 (y4 * y4) / Real.sqrt (4 * (y2 * y2) * D))) +
    (1 + const1 * (25 / 13) * (y3 - 2)) * (Real.pi / 2 + Real.arctan (-deltaX4 (y3 * y3) (2.52 * 2.52) (y2 * y2) 4 (y4 * y4) 4 / Real.sqrt (4 * (y3 * y3) * D))) -
    (1 + const1) * Real.pi = _
  rw [hsp h1, hsp hy2, hsp hy3, Real.sqrt_mul_self h1.le, Real.sqrt_mul_self hy2.le, Real.sqrt_mul_self hy3.le,
      hsq4 h1, hsq4 hy2, hsq4 hy3, hrot2, hrot3, hatn_neg h1 hd1, hatn_pos hy2 hd2, hatn_pos hy3 hd3,
      PadeMatan.rhoICD_eq_cLy 2.52, PadeMatan.rhoICD_eq_cLy y2, PadeMatan.rhoICD_eq_cLy y3]; ring

/-! ## 5. `9563139965_d` 5D K2 derivative bounds & interior-point MVT pinning -/

private theorem deriv_y5_cert_raw {isUpper : Bool} {lo hi : Fin 5 → CQR} {t : CTree 5} {twoM : CQR}
    (hchk : checkTree (fun _ sq => mk9563dDerivDag5D twoM isUpper sq) .none lo hi t = true)
    {y1 y2 y3 y5 y6 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6))
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hx : ∀ i : Fin 5, cqrToR (lo i) ≤ (![y1, y2, y3, y5, y6] : Fin 5 → ℝ) i ∧ (![y1, y2, y3, y5, y6] : Fin 5 → ℝ) i ≤ cqrToR (hi i)) :
    let den := 2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5) * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6))
    let num := num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * y5
    0 < den ∧ 0 < (if isUpper then cqrToR twoM * (den / 2) - num else num - cqrToR twoM * (den / 2)) := by
  obtain ⟨_, sq, hpos⟩ := checkTree_sound (fun _ sq => mk9563dDerivDag5D twoM isUpper sq) .none lo hi t hchk ![y1, y2, y3, y5, y6] hx trivial
  obtain ⟨rs, hev⟩ := eval_mk9563dDerivDag5D twoM isUpper sq y1 y2 y3 y5 y6 hy1.ne' hy2.ne' hy3.ne'
  have hlt := hpos _ rs hev; have hx5 := (xrr_bounds_2_p22 y1 y3 y5 hy1 hy3 hy5).mp hu5
  have h16 : 0 < 16 - xrr y1 y3 y5 := by linarith [hx5.2]
  have hsd : 0 < Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6)) := Real.sqrt_pos.mpr hD
  have hv : 0 < xrr y1 y3 y5 := hx5.1
  refine ⟨by positivity, ?_⟩; cases isUpper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;> linarith

theorem deriv_y5_le_of_cert {lo hi : Fin 5 → CQR} {t : CTree 5} {twoM : CQR}
    (hchk : checkTree (fun _ sq => mk9563dDerivDag5D twoM true sq) .none lo hi t = true)
    {y1 y2 y3 y5 y6 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6)) (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hx : ∀ i : Fin 5, cqrToR (lo i) ≤ (![y1, y2, y3, y5, y6] : Fin 5 → ℝ) i ∧ (![y1, y2, y3, y5, y6] : Fin 5 → ℝ) i ≤ cqrToR (hi i)) :
    num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * y5 /
      (2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5) * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6))) ≤
      cqrToR twoM / 2 := by
  obtain ⟨hden, hlt⟩ := deriv_y5_cert_raw hchk hy1 hy2 hy3 hy5 hD hu5 hx; simp only [↓reduceIte] at hlt; rw [div_le_iff₀ hden]; linarith

theorem deriv_y5_ge_of_cert {lo hi : Fin 5 → CQR} {t : CTree 5} {twoM : CQR}
    (hchk : checkTree (fun _ sq => mk9563dDerivDag5D twoM false sq) .none lo hi t = true)
    {y1 y2 y3 y5 y6 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6)) (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hx : ∀ i : Fin 5, cqrToR (lo i) ≤ (![y1, y2, y3, y5, y6] : Fin 5 → ℝ) i ∧ (![y1, y2, y3, y5, y6] : Fin 5 → ℝ) i ≤ cqrToR (hi i)) :
    cqrToR twoM / 2 ≤
    num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * y5 /
      (2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5) * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6))) := by
  obtain ⟨hden, hlt⟩ := deriv_y5_cert_raw hchk hy1 hy2 hy3 hy5 hD hu5 hx; simp only [Bool.false_eq_true, ↓reduceIte] at hlt; rw [le_div_iff₀ hden]; linarith

theorem taum_sub_half_pin_y5 {y1 y2 y3 a5 b5 p5 y5 y6 mLo mHi pen : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (ha5 : 0 < a5)
    (hp5 : a5 ≤ p5 ∧ p5 ≤ b5) (hy5 : a5 ≤ y5 ∧ y5 ≤ b5)
    (hbox : ∀ q ∈ Set.Icc a5 b5, 0 < deltaY y1 y2 y3 3 q y6 ∧ 0 < upsX (y1 * y1) (y3 * y3) (q * q))
    (hderivLo : p5 < b5 → ∀ q ∈ Set.Icc a5 b5,
      mLo ≤ num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
        (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6)))
    (hderivHi : a5 < p5 → ∀ q ∈ Set.Icc a5 b5,
      num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
        (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6)) ≤ mHi)
    (hpenL : (mHi - 0.5) * (p5 - a5) ≤ pen) (hpenR : (0.5 - mLo) * (b5 - p5) ≤ pen) (hpen0 : 0 ≤ pen) :
    taum y1 y2 y3 3 p5 y6 - 0.5 * p5 - pen ≤ taum y1 y2 y3 3 y5 y6 - 0.5 * y5 := by
  let g : ℝ → ℝ := fun q => num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
    (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6))
  have hd_at : ∀ q ∈ Set.Icc a5 b5, HasDerivAt (fun t => taum y1 y2 y3 3 t y6) (g q) q := fun q hq => by
    have h := taumCombo_hasDerivAt_y5 0 y1 y2 y3 3 q y6 hy1 hy2 hy3 (by linarith [hq.1]) (hbox q hq).1 (hbox q hq).2
    simp only [zero_mul, add_zero] at h
    have hsqrt : Real.sqrt (deltaX 4 4 4 (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3)) = 8 * Real.sqrt (deltaY y1 y2 y3 3 q y6) / (y1 * y2 * y3) := by
      rw [show deltaX 4 4 4 (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) = deltaX 4 4 4 (xrr y2 y3 3) (xrr y1 y3 q) (xrr y1 y2 y6) by unfold deltaX; ring,
          delta_x_xrr_p22 y1 y2 y3 3 q y6 hy1.ne' hy2.ne' hy3.ne', Real.sqrt_div (mul_nonneg (by norm_num) (hbox q hq).1.le), Real.sqrt_mul (by norm_num),
          show Real.sqrt (64 : ℝ) = 8 by rw [show (64 : ℝ) = 8 * 8 by norm_num]; exact Real.sqrt_mul_self (by norm_num), Real.sqrt_sq (by positivity)]
    have heq : num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) /
        (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaX 4 4 4 (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3))) * (8 * q / (y1 * y3)) = g q := by
      rw [hsqrt]; have hx5b := (xrr_bounds_2_p22 y1 y3 q hy1 hy3 (by linarith [hq.1])).mp (hbox q hq).2
      dsimp only [g]; field_simp [hy1.ne', hy2.ne', hy3.ne', (Real.sqrt_pos.mpr (hbox q hq).1).ne', hx5b.1.ne', show 16 - xrr y1 y3 q ≠ 0 by linarith [hx5b.2]]
    rwa [heq] at h
  rcases lt_trichotomy y5 p5 with hlt | rfl | hgt
  · have hhi := hderivHi (by linarith)
    have hsub : ∀ q ∈ Set.Icc a5 b5, HasDerivAt (fun t => taum y1 y2 y3 3 t y6 - mHi * t) (g q - mHi) q :=
      fun q hq => (hd_at q hq).sub (by simpa using (hasDerivAt_id q).const_mul mHi)
    have hstep := antitoneOn_of_deriv_nonpos (convex_Icc a5 b5) (fun q hq => (hsub q hq).continuousAt.continuousWithinAt)
      (fun q hq => (hsub q (interior_subset hq)).differentiableAt.differentiableWithinAt)
      (fun q hq => by rw [(hsub q (interior_subset hq)).deriv]; linarith [hhi q (interior_subset hq)]) hy5 hp5 hlt.le
    have hlin : (mHi - 0.5) * (p5 - y5) = mHi * p5 - mHi * y5 - 0.5 * p5 + 0.5 * y5 := by ring
    by_cases hm : 0 ≤ mHi - 0.5
    · have hle := mul_le_mul_of_nonneg_left (show p5 - y5 ≤ p5 - a5 by linarith only [hy5.1]) hm
      linarith only [hstep, hpenL, hle, hlin]
    · have hle := mul_nonpos_of_nonpos_of_nonneg (show mHi - 0.5 ≤ 0 by linarith only [hm]) (show 0 ≤ p5 - y5 by linarith only [hlt])
      linarith only [hstep, hpen0, hle, hlin]
  · linarith
  · have hlo := hderivLo (by linarith)
    have hsub : ∀ q ∈ Set.Icc a5 b5, HasDerivAt (fun t => taum y1 y2 y3 3 t y6 - mLo * t) (g q - mLo) q :=
      fun q hq => (hd_at q hq).sub (by simpa using (hasDerivAt_id q).const_mul mLo)
    have hstep := monotoneOn_of_deriv_nonneg (convex_Icc a5 b5) (fun q hq => (hsub q hq).continuousAt.continuousWithinAt)
      (fun q hq => (hsub q (interior_subset hq)).differentiableAt.differentiableWithinAt)
      (fun q hq => by rw [(hsub q (interior_subset hq)).deriv]; linarith [hlo q (interior_subset hq)]) hp5 hy5 hgt.le
    have hlin : (0.5 - mLo) * (y5 - p5) = 0.5 * y5 - 0.5 * p5 - mLo * y5 + mLo * p5 := by ring
    by_cases hm : 0 ≤ 0.5 - mLo
    · have hle := mul_le_mul_of_nonneg_left (show y5 - p5 ≤ b5 - p5 by linarith only [hy5.2]) hm
      linarith only [hstep, hpenR, hle, hlin]
    · have hle := mul_nonpos_of_nonpos_of_nonneg (show 0.5 - mLo ≤ 0 by linarith only [hm]) (show 0 ≤ y5 - p5 by linarith only [hgt])
      linarith only [hstep, hpen0, hle, hlin]

theorem taum_sub_half_pin_y6 {y1 y2 y3 y5 a6 b6 p6 y6 mLo mHi pen : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (ha6 : 0 < a6)
    (hp6 : a6 ≤ p6 ∧ p6 ≤ b6) (hy6 : a6 ≤ y6 ∧ y6 ≤ b6)
    (hbox : ∀ q ∈ Set.Icc a6 b6, 0 < deltaY y1 y3 y2 3 q y5 ∧ 0 < upsX (y1 * y1) (y2 * y2) (q * q))
    (hderivLo : p6 < b6 → ∀ q ∈ Set.Icc a6 b6,
      mLo ≤ num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 y5) (xrr y3 y2 3) * y3 * q /
        (2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 3 q y5)))
    (hderivHi : a6 < p6 → ∀ q ∈ Set.Icc a6 b6,
      num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 y5) (xrr y3 y2 3) * y3 * q /
        (2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 3 q y5)) ≤ mHi)
    (hpenL : (mHi - 0.5) * (p6 - a6) ≤ pen) (hpenR : (0.5 - mLo) * (b6 - p6) ≤ pen) (hpen0 : 0 ≤ pen) :
    taum y1 y2 y3 3 y5 p6 - 0.5 * p6 - pen ≤ taum y1 y2 y3 3 y5 y6 - 0.5 * y6 := by
  rw [← Slim.BoxBMono.taum_swap23 y1 y2 y3 3 y5 p6, ← Slim.BoxBMono.taum_swap23 y1 y2 y3 3 y5 y6]
  exact taum_sub_half_pin_y5 hy1 hy3 hy2 ha6 hp6 hy6 hbox hderivLo hderivHi hpenL hpenR hpen0

end Kepler.Nli.T11Direct.T11MonoKit
