/-
Kepler.Text.Local.QuadDirect.CertSoundAnalytic — Corner Checkers & Analytic Bridges for Pilot B4b.

Contents:
1. 64-corner integer concavity/convexity checkers (`deltaX > c`, `deltaX4 < B`, `-deltaX4 < B`),
   plus 3-line `upsX > 0` and `twoEulerAY > 0` on quad boxes.
2. Exact weighted dihedral `y4`-derivative (`num1` polynomial identity), `taum` `S_3` symmetries,
   `taum` monotonicity in `y4/y5/y6`, and the **Exact Parabolic `y4`-Unimodality Collapse**
   (`lagrangeF_ge_of_y4_lo`) reducing singular 6D (`Δ = 0`) to nonsingular 5D (`y4 = 3.00 / 3.05`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Text.Local.QuadDirect.QuadGeom
public import Kepler.Nli.Engines.LpCompact.Bridges

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

/-! ## 1. 64-Corner Concavity / Convexity Checkers & Elementary Box Preconditions -/

def deltaXZ (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

def deltaX4Z (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 +
    x1 * (-x1 + x2 + x3 - x4 + x5 + x6)

/-- Tangent upper bound for `deltaX4` replacing `-x1^2` by `-2*m*x1 + m^2` (affine in all 6 coords). -/
def d4TanZ (m x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  (-2 * m * x1 + m * m) + x1 * (x2 + x3 - 2 * x4 + x5 + x6) + (x5 - x3) * (x2 - x6)

def allCorners6 (p : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool)
    (l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) : Bool :=
  [false, true].all fun b1 =>
  [false, true].all fun b2 =>
  [false, true].all fun b3 =>
  [false, true].all fun b4 =>
  [false, true].all fun b5 =>
  [false, true].all fun b6 =>
    p (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
      (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6)

private theorem all_bool_true_q {p : Bool → Bool} (h : [false, true].all p = true) (b : Bool) : p b = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h; cases b <;> [exact h.1; exact h.2]

private theorem allCorners6_spec {p : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool} {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ}
    (h : allCorners6 p l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true) (b1 b2 b3 b4 b5 b6 : Bool) :
    p (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) = true :=
  all_bool_true_q (all_bool_true_q (all_bool_true_q (all_bool_true_q (all_bool_true_q (all_bool_true_q h b1) b2) b3) b4) b5) b6

/-- Concave quadratic (`a ≤ 0`) exceeds `bound` on `[u, v]` if it does at both endpoints. -/
theorem quad_concave_gt_of_endpoints {a b c bound u v t : ℝ} (ha : a ≤ 0)
    (hut : u ≤ t) (htv : t ≤ v)
    (hu : bound < a * u ^ 2 + b * u + c) (hv : bound < a * v ^ 2 + b * v + c) :
    bound < a * t ^ 2 + b * t + c := by
  rcases eq_or_lt_of_le (le_trans hut htv) with huv | huv
  · rw [show t = u by linarith]; exact hu
  · have hvu : 0 < v - u := sub_pos.mpr huv
    have hid : (v - u) * (a * t ^ 2 + b * t + c - bound) =
        (v - t) * (a * u ^ 2 + b * u + c - bound) + (t - u) * (a * v ^ 2 + b * v + c - bound) +
        (-a) * (v - u) * ((t - u) * (v - t)) := by ring
    have hconc : 0 ≤ (-a) * (v - u) * ((t - u) * (v - t)) :=
      mul_nonneg (mul_nonneg (by linarith) hvu.le) (mul_nonneg (by linarith) (by linarith))
    rcases eq_or_lt_of_le hut with rfl | hlt
    · exact hu
    · have h1 := mul_pos (sub_pos.mpr hlt) (by linarith : 0 < a * v ^ 2 + b * v + c - bound)
      have h2 := mul_nonneg (by linarith : 0 ≤ v - t) (by linarith : 0 ≤ a * u ^ 2 + b * u + c - bound)
      nlinarith only [hid, hconc, h1, h2, hvu]

/-- Convex quadratic (`0 ≤ a`) is strictly below `bound` on `[u, v]` if it is at both endpoints. -/
theorem quad_convex_lt_of_endpoints {a b c bound u v t : ℝ} (ha : 0 ≤ a)
    (hut : u ≤ t) (htv : t ≤ v) (hu : a * u ^ 2 + b * u + c < bound) (hv : a * v ^ 2 + b * v + c < bound) :
    a * t ^ 2 + b * t + c < bound := by
  have := quad_concave_gt_of_endpoints (a := -a) (b := -b) (c := -c) (bound := -bound) (by linarith) hut htv (by linarith) (by linarith); linarith

/-- Affine function (`a = 0`) is strictly below `bound` on `[u, v]` if at both endpoints. -/
theorem affine_lt_of_endpoints {b c bound u v t : ℝ}
    (hut : u ≤ t) (htv : t ≤ v) (hu : b * u + c < bound) (hv : b * v + c < bound) :
    b * t + c < bound := by
  simpa using quad_convex_lt_of_endpoints (a := 0) (b := b) (c := c) (bound := bound) le_rfl hut htv (by simpa using hu) (by simpa using hv)

private theorem quad_concave_gt_fn {φ : ℝ → ℝ} {a bound u v t : ℝ} (ha : a ≤ 0)
    (hφ : ∀ s, φ s = a * s ^ 2 + (φ 1 - φ 0 - a) * s + φ 0) (hut : u ≤ t) (htv : t ≤ v) (hu : bound < φ u) (hv : bound < φ v) : bound < φ t := by
  rw [hφ] at *; exact quad_concave_gt_of_endpoints ha hut htv hu hv

private theorem quad_convex_lt_fn {φ : ℝ → ℝ} {a bound u v t : ℝ} (ha : 0 ≤ a)
    (hφ : ∀ s, φ s = a * s ^ 2 + (φ 1 - φ 0 - a) * s + φ 0) (hut : u ≤ t) (htv : t ≤ v) (hu : φ u < bound) (hv : φ v < bound) : φ t < bound := by
  rw [hφ] at *; exact quad_convex_lt_of_endpoints ha hut htv hu hv

private theorem affine_lt_fn {φ : ℝ → ℝ} {bound u v t : ℝ}
    (hφ : ∀ s, φ s = (φ 1 - φ 0) * s + φ 0) (hut : u ≤ t) (htv : t ≤ v) (hu : φ u < bound) (hv : φ v < bound) : φ t < bound := by
  rw [hφ] at *; exact affine_lt_of_endpoints hut htv hu hv

private theorem peel6 {R : ℝ → Prop} {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 x1 x2 x3 x4 x5 x6 : ℝ}
    (hc : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6)))
    (p6 : ∀ b1 b2 b3 b4 b5 : Bool,
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) l6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) h6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) x6))
    (p5 : ∀ b1 b2 b3 b4 : Bool,
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) l5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) h5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) x5 x6))
    (p4 : ∀ b1 b2 b3 : Bool,
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) l4 x5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) h4 x5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) x4 x5 x6))
    (p3 : ∀ b1 b2 : Bool,
      R (f (cond b1 h1 l1) (cond b2 h2 l2) l3 x4 x5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) h3 x4 x5 x6) →
      R (f (cond b1 h1 l1) (cond b2 h2 l2) x3 x4 x5 x6))
    (p2 : ∀ b1 : Bool, R (f (cond b1 h1 l1) l2 x3 x4 x5 x6) → R (f (cond b1 h1 l1) h2 x3 x4 x5 x6) → R (f (cond b1 h1 l1) x2 x3 x4 x5 x6))
    (p1 : R (f l1 x2 x3 x4 x5 x6) → R (f h1 x2 x3 x4 x5 x6) → R (f x1 x2 x3 x4 x5 x6)) :
    R (f x1 x2 x3 x4 x5 x6) :=
  p1 (p2 false (p3 false false (p4 false false false (p5 false false false false (p6 false false false false false (hc false false false false false false) (hc false false false false false true)) (p6 false false false false true (hc false false false false true false) (hc false false false false true true))) (p5 false false false true (p6 false false false true false (hc false false false true false false) (hc false false false true false true)) (p6 false false false true true (hc false false false true true false) (hc false false false true true true)))) (p4 false false true (p5 false false true false (p6 false false true false false (hc false false true false false false) (hc false false true false false true)) (p6 false false true false true (hc false false true false true false) (hc false false true false true true))) (p5 false false true true (p6 false false true true false (hc false false true true false false) (hc false false true true false true)) (p6 false false true true true (hc false false true true true false) (hc false false true true true true))))) (p3 false true (p4 false true false (p5 false true false false (p6 false true false false false (hc false true false false false false) (hc false true false false false true)) (p6 false true false false true (hc false true false false true false) (hc false true false false true true))) (p5 false true false true (p6 false true false true false (hc false true false true false false) (hc false true false true false true)) (p6 false true false true true (hc false true false true true false) (hc false true false true true true)))) (p4 false true true (p5 false true true false (p6 false true true false false (hc false true true false false false) (hc false true true false false true)) (p6 false true true false true (hc false true true false true false) (hc false true true false true true))) (p5 false true true true (p6 false true true true false (hc false true true true false false) (hc false true true true false true)) (p6 false true true true true (hc false true true true true false) (hc false true true true true true))))))
     (p2 true (p3 true false (p4 true false false (p5 true false false false (p6 true false false false false (hc true false false false false false) (hc true false false false false true)) (p6 true false false false true (hc true false false false true false) (hc true false false false true true))) (p5 true false false true (p6 true false false true false (hc true false false true false false) (hc true false false true false true)) (p6 true false false true true (hc true false false true true false) (hc true false false true true true)))) (p4 true false true (p5 true false true false (p6 true false true false false (hc true false true false false false) (hc true false true false false true)) (p6 true false true false true (hc true false true false true false) (hc true false true false true true))) (p5 true false true true (p6 true false true true false (hc true false true true false false) (hc true false true true false true)) (p6 true false true true true (hc true false true true true false) (hc true false true true true true))))) (p3 true true (p4 true true false (p5 true true false false (p6 true true false false false (hc true true false false false false) (hc true true false false false true)) (p6 true true false false true (hc true true false false true false) (hc true true false false true true))) (p5 true true false true (p6 true true false true false (hc true true false true false false) (hc true true false true false true)) (p6 true true false true true (hc true true false true true false) (hc true true false true true true)))) (p4 true true true (p5 true true true false (p6 true true true false false (hc true true true false false false) (hc true true true false false true)) (p6 true true true false true (hc true true true false true false) (hc true true true false true true))) (p5 true true true true (p6 true true true true false (hc true true true true false false) (hc true true true true false true)) (p6 true true true true true (hc true true true true true false) (hc true true true true true true))))))

/-- 64-corner lower bound `bound < deltaX` on any nonnegative real box. -/
theorem deltaX_gt_of_corners6 {bound l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 x1 x2 x3 x4 x5 x6 : ℝ}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (hx1 : l1 ≤ x1 ∧ x1 ≤ h1) (hx2 : l2 ≤ x2 ∧ x2 ≤ h2) (hx3 : l3 ≤ x3 ∧ x3 ≤ h3)
    (hx4 : l4 ≤ x4 ∧ x4 ≤ h4) (hx5 : l5 ≤ x5 ∧ x5 ≤ h5) (hx6 : l6 ≤ x6 ∧ x6 ≤ h6)
    (hcorners : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      bound < deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6)) :
    bound < deltaX x1 x2 x3 x4 x5 x6 := by
  have hcond_nn : ∀ {l h : ℝ}, 0 ≤ l → l ≤ h → ∀ b : Bool, 0 ≤ cond b h l := fun hl hx b => by cases b <;> simp <;> linarith
  refine peel6 (R := fun y => bound < y) (f := deltaX) hcorners
    (fun b1 b2 b3 b4 b5 hL hR => quad_concave_gt_fn (φ := fun s => deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) s) (a := -(cond b3 h3 l3)) (by linarith [hcond_nn hl3 (le_trans hx3.1 hx3.2) b3]) (fun s => by unfold deltaX; ring) hx6.1 hx6.2 hL hR)
    (fun b1 b2 b3 b4 hL hR => quad_concave_gt_fn (φ := fun s => deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) s x6) (a := -(cond b2 h2 l2)) (by linarith [hcond_nn hl2 (le_trans hx2.1 hx2.2) b2]) (fun s => by unfold deltaX; ring) hx5.1 hx5.2 hL hR)
    (fun b1 b2 b3 hL hR => quad_concave_gt_fn (φ := fun s => deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) s x5 x6) (a := -(cond b1 h1 l1)) (by linarith [hcond_nn hl1 (le_trans hx1.1 hx1.2) b1]) (fun s => by unfold deltaX; ring) hx4.1 hx4.2 hL hR)
    (fun b1 b2 hL hR => quad_concave_gt_fn (φ := fun s => deltaX (cond b1 h1 l1) (cond b2 h2 l2) s x4 x5 x6) (a := -x6) (by linarith) (fun s => by unfold deltaX; ring) hx3.1 hx3.2 hL hR)
    (fun b1 hL hR => quad_concave_gt_fn (φ := fun s => deltaX (cond b1 h1 l1) s x3 x4 x5 x6) (a := -x5) (by linarith) (fun s => by unfold deltaX; ring) hx2.1 hx2.2 hL hR)
    (fun hL hR => quad_concave_gt_fn (φ := fun s => deltaX s x2 x3 x4 x5 x6) (a := -x4) (by linarith) (fun s => by unfold deltaX; ring) hx1.1 hx1.2 hL hR)

private theorem allCorners6_real_lt (D B : ℤ) (k : ℕ) (l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    {gZ : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ} {gR : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hk : 0 < (D : ℝ) ^ k)
    (hchk : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      gZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) < B * D ^ k)
    (hhom : ∀ a1 a2 a3 a4 a5 a6 : ℤ, gR ((a1 : ℝ) / D) ((a2 : ℝ) / D) ((a3 : ℝ) / D) ((a4 : ℝ) / D) ((a5 : ℝ) / D) ((a6 : ℝ) / D) = (gZ a1 a2 a3 a4 a5 a6 : ℝ) / (D : ℝ) ^ k)
    (b1 b2 b3 b4 b5 b6 : Bool) :
    gR (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)) (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D))
       (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)) (cond b5 ((h5 : ℝ) / D) ((l5 : ℝ) / D)) (cond b6 ((h6 : ℝ) / D) ((l6 : ℝ) / D)) < (B : ℝ) := by
  have hR : (gZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℝ) < ((B * D ^ k : ℤ) : ℝ) := by
    exact_mod_cast hchk b1 b2 b3 b4 b5 b6
  have hcond : ∀ (b : Bool) (h l : ℤ), cond b ((h : ℝ) / D) ((l : ℝ) / D) = ((cond b h l : ℤ) : ℝ) / D := fun b h l => by cases b <;> rfl
  simp only [hcond]; rw [hhom, div_lt_iff₀ hk]; push_cast at hR ⊢; linarith

/-- Integer-scaled 64-corner lower bound `(c : ℝ) < deltaX x1..x6`. -/
theorem deltaX_gt_of_allCorners (D c l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    (hD : 0 < D) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (hchk : allCorners6 (fun a1 a2 a3 a4 a5 a6 => decide (c * D * D * D < deltaXZ a1 a2 a3 a4 a5 a6)) l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : (l1 : ℝ) / D ≤ x1 ∧ x1 ≤ (h1 : ℝ) / D) (hx2 : (l2 : ℝ) / D ≤ x2 ∧ x2 ≤ (h2 : ℝ) / D)
    (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D) (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D)
    (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D) (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D) :
    (c : ℝ) < deltaX x1 x2 x3 x4 x5 x6 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  refine deltaX_gt_of_corners6 (div_nonneg (by exact_mod_cast hl1) hDr.le) (div_nonneg (by exact_mod_cast hl2) hDr.le)
    (div_nonneg (by exact_mod_cast hl3) hDr.le) (div_nonneg (by exact_mod_cast hl4) hDr.le)
    (div_nonneg (by exact_mod_cast hl5) hDr.le) (div_nonneg (by exact_mod_cast hl6) hDr.le) hx1 hx2 hx3 hx4 hx5 hx6 fun b1 b2 b3 b4 b5 b6 => ?_
  have h := allCorners6_real_lt D (-c) 3 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6
    (gZ := fun a1 a2 a3 a4 a5 a6 => -deltaXZ a1 a2 a3 a4 a5 a6) (gR := fun a1 a2 a3 a4 a5 a6 => -deltaX a1 a2 a3 a4 a5 a6) (by positivity)
    (fun b1 b2 b3 b4 b5 b6 => by
      have hz := of_decide_eq_true (allCorners6_spec hchk b1 b2 b3 b4 b5 b6)
      linarith [show (-c) * D ^ 3 = -(c * D * D * D) by ring])
    (fun a1 a2 a3 a4 a5 a6 => by unfold deltaX deltaXZ; push_cast; field_simp [hDr.ne']) b1 b2 b3 b4 b5 b6
  push_cast at h; linarith

private theorem allCorners6_affine1_lt {D B l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ}
    {gZ : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ} {G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hD : 0 < D)
    (hchk : allCorners6 (fun a1 a2 a3 a4 a5 a6 => decide (gZ a1 a2 a3 a4 a5 a6 < B * D * D)) l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    (hhom : ∀ a1 a2 a3 a4 a5 a6 : ℤ, G ((a1 : ℝ) / D) ((a2 : ℝ) / D) ((a3 : ℝ) / D) ((a4 : ℝ) / D) ((a5 : ℝ) / D) ((a6 : ℝ) / D) = (gZ a1 a2 a3 a4 a5 a6 : ℝ) / (D : ℝ) ^ 2)
    {x1 x2 x3 x4 x5 x6 : ℝ} (hx2 : (l2 : ℝ) / D ≤ x2 ∧ x2 ≤ (h2 : ℝ) / D) (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D)
    (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D) (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D) (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D)
    (ha6 : ∀ a1 a2 a3 a4 a5 s : ℝ, G a1 a2 a3 a4 a5 s = (G a1 a2 a3 a4 a5 1 - G a1 a2 a3 a4 a5 0) * s + G a1 a2 a3 a4 a5 0)
    (ha5 : ∀ a1 a2 a3 a4 a6 s : ℝ, G a1 a2 a3 a4 s a6 = (G a1 a2 a3 a4 1 a6 - G a1 a2 a3 a4 0 a6) * s + G a1 a2 a3 a4 0 a6)
    (ha4 : ∀ a1 a2 a3 a5 a6 s : ℝ, G a1 a2 a3 s a5 a6 = (G a1 a2 a3 1 a5 a6 - G a1 a2 a3 0 a5 a6) * s + G a1 a2 a3 0 a5 a6)
    (ha3 : ∀ a1 a2 a4 a5 a6 s : ℝ, G a1 a2 s a4 a5 a6 = (G a1 a2 1 a4 a5 a6 - G a1 a2 0 a4 a5 a6) * s + G a1 a2 0 a4 a5 a6)
    (ha2 : ∀ a1 a3 a4 a5 a6 s : ℝ, G a1 s a3 a4 a5 a6 = (G a1 1 a3 a4 a5 a6 - G a1 0 a3 a4 a5 a6) * s + G a1 0 a3 a4 a5 a6)
    (p1 : G ((l1 : ℝ) / D) x2 x3 x4 x5 x6 < (B : ℝ) → G ((h1 : ℝ) / D) x2 x3 x4 x5 x6 < (B : ℝ) → G x1 x2 x3 x4 x5 x6 < (B : ℝ)) :
    G x1 x2 x3 x4 x5 x6 < (B : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hcor := allCorners6_real_lt D B 2 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 (by positivity)
    (fun b1 b2 b3 b4 b5 b6 => by
      have hz := of_decide_eq_true (allCorners6_spec hchk b1 b2 b3 b4 b5 b6)
      linarith [show B * D ^ 2 = B * D * D by ring]) hhom
  exact peel6 (R := fun y => y < (B : ℝ)) (f := G) hcor
    (fun b1 b2 b3 b4 b5 hL hR => affine_lt_fn (φ := fun s => G (cond b1 _ _) (cond b2 _ _) (cond b3 _ _) (cond b4 _ _) (cond b5 _ _) s) (ha6 _ _ _ _ _) hx6.1 hx6.2 hL hR)
    (fun b1 b2 b3 b4 hL hR => affine_lt_fn (φ := fun s => G (cond b1 _ _) (cond b2 _ _) (cond b3 _ _) (cond b4 _ _) s x6) (ha5 _ _ _ _ x6) hx5.1 hx5.2 hL hR)
    (fun b1 b2 b3 hL hR => affine_lt_fn (φ := fun s => G (cond b1 _ _) (cond b2 _ _) (cond b3 _ _) s x5 x6) (ha4 _ _ _ x5 x6) hx4.1 hx4.2 hL hR)
    (fun b1 b2 hL hR => affine_lt_fn (φ := fun s => G (cond b1 _ _) (cond b2 _ _) s x4 x5 x6) (ha3 _ _ x4 x5 x6) hx3.1 hx3.2 hL hR)
    (fun b1 hL hR => affine_lt_fn (φ := fun s => G (cond b1 _ _) s x3 x4 x5 x6) (ha2 _ x3 x4 x5 x6) hx2.1 hx2.2 hL hR) p1

theorem deltaX4_lt_of_allCorners (D m B l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) (hD : 0 < D)
    (hchk : allCorners6 (fun a1 a2 a3 a4 a5 a6 => decide (d4TanZ m a1 a2 a3 a4 a5 a6 < B * D * D)) l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : (l1 : ℝ) / D ≤ x1 ∧ x1 ≤ (h1 : ℝ) / D) (hx2 : (l2 : ℝ) / D ≤ x2 ∧ x2 ≤ (h2 : ℝ) / D)
    (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D) (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D)
    (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D) (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D) :
    deltaX4 x1 x2 x3 x4 x5 x6 < (B : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set mr : ℝ := (m : ℝ) / D
  let F (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ := (-2 * mr * a1 + mr * mr) + a1 * (a2 + a3 - 2 * a4 + a5 + a6) + (a5 - a3) * (a2 - a6)
  have hle : F x1 x2 x3 x4 x5 x6 - deltaX4 x1 x2 x3 x4 x5 x6 = (x1 - mr) ^ 2 := by dsimp only [F]; unfold deltaX4; ring
  have hF : F x1 x2 x3 x4 x5 x6 < (B : ℝ) := allCorners6_affine1_lt (gZ := d4TanZ m) (G := F) hD hchk
    (fun a1 a2 a3 a4 a5 a6 => by dsimp only [F, mr]; unfold d4TanZ; push_cast; field_simp [hDr.ne'])
    hx2 hx3 hx4 hx5 hx6 (fun _ _ _ _ _ s => by dsimp only [F]; ring) (fun _ _ _ _ _ s => by dsimp only [F]; ring)
    (fun _ _ _ _ _ s => by dsimp only [F]; ring) (fun _ _ _ _ _ s => by dsimp only [F]; ring) (fun _ _ _ _ _ s => by dsimp only [F]; ring)
    (fun hL hR => affine_lt_fn (φ := fun s => F s x2 x3 x4 x5 x6) (fun s => by dsimp only [F]; ring) hx1.1 hx1.2 hL hR)
  linarith [sq_nonneg (x1 - mr)]

/-- Integer-scaled 64-corner upper bound `-deltaX4 x1..x6 < (B : ℝ)` (convex in `x1`, affine in `x2..x6`). -/
theorem negDeltaX4_lt_of_allCorners (D B l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) (hD : 0 < D)
    (hchk : allCorners6 (fun a1 a2 a3 a4 a5 a6 => decide (-deltaX4Z a1 a2 a3 a4 a5 a6 < B * D * D)) l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ} (hx1 : (l1 : ℝ) / D ≤ x1 ∧ x1 ≤ (h1 : ℝ) / D) (hx2 : (l2 : ℝ) / D ≤ x2 ∧ x2 ≤ (h2 : ℝ) / D)
    (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D) (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D)
    (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D) (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D) :
    -deltaX4 x1 x2 x3 x4 x5 x6 < (B : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  let G (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ := -deltaX4 a1 a2 a3 a4 a5 a6
  exact allCorners6_affine1_lt (gZ := fun a1 a2 a3 a4 a5 a6 => -deltaX4Z a1 a2 a3 a4 a5 a6) (G := G) hD hchk
    (fun a1 a2 a3 a4 a5 a6 => by dsimp only [G]; unfold deltaX4 deltaX4Z; push_cast; field_simp [hDr.ne'])
    hx2 hx3 hx4 hx5 hx6 (fun _ _ _ _ _ s => by dsimp only [G]; unfold deltaX4; ring) (fun _ _ _ _ _ s => by dsimp only [G]; unfold deltaX4; ring)
    (fun _ _ _ _ _ s => by dsimp only [G]; unfold deltaX4; ring) (fun _ _ _ _ _ s => by dsimp only [G]; unfold deltaX4; ring)
    (fun _ _ _ _ _ s => by dsimp only [G]; unfold deltaX4; ring)
    (fun hL hR => quad_convex_lt_fn (φ := fun s => G s x2 x3 x4 x5 x6) (a := 1) (by norm_num) (fun s => by dsimp only [G]; unfold deltaX4; ring) hx1.1 hx1.2 hL hR)

/-- 3-line strict positivity of `upsX (a*a) (b*b) (c*c)` on any quad face (`a,b ∈ [2, 63/25], c ∈ [2, 61/20]`). -/
theorem upsX_pos_of_quad_face {a b c : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (hc : 2 ≤ c ∧ c ≤ 61 / 20) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [show upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) by unfold upsX; ring]
  have : 0 < a + b + c := by linarith
  have : 0 < a + b - c := by linarith
  have : 0 < a + c - b := by linarith
  have : 0 < b + c - a := by linarith
  positivity

/-- 4-line strict positivity of `twoEulerAY` on any quad box (`y1..y3 ∈ [2, 63/25], y4 ≤ 61/20, y5 ≤ 63/25, y6 ≤ 5657/2000`). -/
theorem twoEulerAY_pos_of_quad {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 0 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 0 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 0 ≤ y6 ∧ y6 ≤ 5657 / 2000) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  rw [show twoEulerAY y1 y2 y3 y4 y5 y6 = y1 * ((y2 + y3) ^ 2 - y4 ^ 2) + y2 * (y1 ^ 2 + y3 ^ 2 - y5 ^ 2) + y3 * (y1 ^ 2 + y2 ^ 2 - y6 ^ 2) by unfold twoEulerAY; ring]
  have h1 : (4 : ℝ) ^ 2 - (61 / 20 : ℝ) ^ 2 ≤ (y2 + y3) ^ 2 - y4 ^ 2 := by
    nlinarith only [hy2.1, hy3.1, hy4.1, hy4.2]
  have h2 : (2 : ℝ) ^ 2 + 2 ^ 2 - (63 / 25 : ℝ) ^ 2 ≤ y1 ^ 2 + y3 ^ 2 - y5 ^ 2 := by
    nlinarith only [hy1.1, hy3.1, hy5.1, hy5.2]
  have h3 : (2 ^ 2 + 2 ^ 2 - (5657 / 2000 : ℝ) ^ 2 : ℝ) ≤ y1 ^ 2 + y2 ^ 2 - y6 ^ 2 := by
    nlinarith only [hy1.1, hy2.1, hy6.1, hy6.2]
  have hm1 : 2 * ((4 : ℝ) ^ 2 - (61 / 20 : ℝ) ^ 2) ≤ y1 * ((y2 + y3) ^ 2 - y4 ^ 2) := by
    nlinarith only [h1, hy1.1]
  have hm2 : 2 * ((2 : ℝ) ^ 2 + 2 ^ 2 - (63 / 25 : ℝ) ^ 2) ≤ y2 * (y1 ^ 2 + y3 ^ 2 - y5 ^ 2) := by
    nlinarith only [h2, hy2.1]
  have hm3 : (63 / 25 : ℝ) * (2 ^ 2 + 2 ^ 2 - (5657 / 2000 : ℝ) ^ 2) ≤ y3 * (y1 ^ 2 + y2 ^ 2 - y6 ^ 2) := by
    nlinarith only [h3, hy3.1, hy3.2]
  linarith only [hm1, hm2, hm3]

theorem sqrt_4_mul_sq_mul_q {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  rw [show 4 * (y * y) * d = (2 * y) ^ 2 * d by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- 4-triangle Lagrange functional `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y1 - y2 - y3)`. -/
noncomputable def lagrangeFGen (cDih r1 : ℝ) (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * taum y1 y2 y3 y4 y5 y6 +
  cDih * (dihY y1 y2 y3 y4 y5 y6 - dihY y2 y3 y1 y5 y6 y4 - dihY y3 y1 y2 y6 y4 y5) +
  r1 * (2 * y1 - y2 - y3)

/-- Concrete Pilot B4b Lagrange functional (`cDih = 31/200`, `r1 = -1/10`). -/
noncomputable def lagrangeF (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  lagrangeFGen (31 / 200) (-1 / 10) y1 y2 y3 y4 y5 y6

/-! ## 4. `taum` Symmetries, Exact Weighted `y4`-Derivative & Parabolic Unimodality Collapse -/

theorem dihY_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y3 y2 y4 y6 y5 = dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf deltaX deltaX4; congr 3 <;> ring

theorem taum_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_eq_rho_dihY, taum_eq_rho_dihY,
      dihY_swap23 y1 y2 y3 y4 y5 y6, dihY_swap23 y3 y1 y2 y6 y4 y5, dihY_swap23 y2 y3 y1 y5 y6 y4]; ring

theorem taum_cyc (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y2 y3 y1 y5 y6 y4 = taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_eq_rho_dihY, taum_eq_rho_dihY]; ring

theorem lagrangeF_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    lagrangeF y1 y3 y2 y4 y6 y5 = lagrangeF y1 y2 y3 y4 y5 y6 := by
  unfold lagrangeF lagrangeFGen
  rw [taum_swap23, dihY_swap23 y1 y2 y3 y4 y5 y6, dihY_swap23 y3 y1 y2 y6 y4 y5, dihY_swap23 y2 y3 y1 y5 y6 y4]; ring

theorem taum_regular_zero : taum 2 2 2 2 2 2 = 0 := by
  rw [taum_eq_rho_dihY]
  have hrho : rho 2 = 1 := by unfold rho; ring
  have hsol : solY 2 2 2 2 2 2 = sol0 := solY_regular_eq_sol0
  unfold solY at hsol; rw [hrho]; linarith

/-- Exact `y4`-derivative of `e1*dih1 + e2*dih2 + e3*dih3` expressed via `num1`. -/
theorem weightedDih_hasDerivAt_y4 (e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hu : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    HasDerivAt
      (fun t => e1 * dihY y1 y2 y3 t y5 y6 + e2 * dihY y2 y3 y1 y5 y6 t + e3 * dihY y3 y1 y2 y6 t y5)
      (2 * y4 * (y1 * y2 ^ 2 * y3 ^ 2 / 64) *
        num1 e1 e2 e3 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) /
        (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * upsX (y2 * y2) (y3 * y3) (y4 * y4)))
      y4 := by
  have hd2 : 0 < deltaY y2 y3 y1 y5 y6 y4 := by unfold deltaY at hd ⊢; rw [g4d_deltaX_p231564]; exact hd
  have hd3 : 0 < deltaY y3 y1 y2 y6 y4 y5 := by unfold deltaY at hd ⊢; rw [g4d_deltaX_p312645]; exact hd
  refine (((dihY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hy1 hd).const_mul e1 |>.add
    ((dihY_hasDerivAt_y6 y2 y3 y1 y5 y6 y4 hy2 hd2).const_mul e2)).add
    ((dihY_hasDerivAt_y5 y3 y1 y2 y6 y4 y5 hy3 hd3).const_mul e3)).congr_deriv ?_
  set D := deltaY y1 y2 y3 y4 y5 y6; set U := upsX (y2 * y2) (y3 * y3) (y4 * y4)
  have hD2 : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) = D := g4d_deltaX_p231564 _ _ _ _ _ _
  have hD3 : deltaX (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) = D := g4d_deltaX_p312645 _ _ _ _ _ _
  have hu3 : upsX (y3 * y3) (y2 * y2) (y4 * y4) = U := by unfold U upsX; ring
  have hmul : Real.sqrt D * U ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hd).ne' hu.ne'
  simp only [g4dDDihY4, g4dDDihY5, g4dDDihY6, g4dDihX4, g4dDihX5, g4dDihX6, hD2, hD3, hu3]
  change e1 * (2 * y4 * (2 * (y1 * y1) / Real.sqrt (4 * (y1 * y1) * D))) +
      e2 * (2 * y4 * (-2 * (y2 * y2) * deltaX5 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) / (Real.sqrt (4 * (y2 * y2) * D) * U))) +
      e3 * (2 * y4 * (-2 * (y3 * y3) * g4dDX6 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) / (Real.sqrt (4 * (y3 * y3) * D) * U))) =
      2 * y4 * (y1 * y2 ^ 2 * y3 ^ 2 / 64) * num1 e1 e2 e3 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) / (Real.sqrt D * U)
  rw [sqrt_4_mul_sq_mul_q hy1, sqrt_4_mul_sq_mul_q hy2, sqrt_4_mul_sq_mul_q hy3]
  apply mul_right_cancel₀ hmul; rw [div_mul_cancel₀ _ hmul]
  field_simp [(Real.sqrt_pos.mpr hd).ne', hu.ne', hy1.ne', hy2.ne', hy3.ne']
  unfold U num1 xrr g4dDX6 deltaX5 upsX; field_simp [hy1.ne', hy2.ne', hy3.ne']; ring

/-- `taum` monotonicity in `y4` from `0 < num1 (rho y1) (rho y2) (rho y3) u v w`. -/
theorem taum_mono_y4 (y1 y2 y3 p q y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 t y5 y6)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y2 * y2) (y3 * y3) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 t) (xrr y1 y3 y5) (xrr y1 y2 y6)) :
    taum y1 y2 y3 p y5 y6 ≤ taum y1 y2 y3 q y5 y6 := by
  let f : ℝ → ℝ := fun t => taum y1 y2 y3 t y5 y6
  have hderiv : ∀ t ∈ Set.Icc p q, HasDerivAt f
      (2 * t * (y1 * y2 ^ 2 * y3 ^ 2 / 64) * num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 t) (xrr y1 y3 y5) (xrr y1 y2 y6) /
        (Real.sqrt (deltaY y1 y2 y3 t y5 y6) * upsX (y2 * y2) (y3 * y3) (t * t))) t := fun t ht => by
    have h := (weightedDih_hasDerivAt_y4 (rho y1) (rho y2) (rho y3) y1 y2 y3 t y5 y6 hy1 hy2 hy3 (hd t ht) (hu t ht)).sub_const (Real.pi + sol0)
    rwa [show (fun x => rho y1 * dihY y1 y2 y3 x y5 y6 + rho y2 * dihY y2 y3 y1 y5 y6 x + rho y3 * dihY y3 y1 y2 y6 x y5 - (Real.pi + sol0)) = f from
      funext fun s => (taum_eq_rho_dihY y1 y2 y3 s y5 y6).symm] at h
  exact monotoneOn_of_deriv_nonneg (convex_Icc p q) (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => by
      have htc := interior_subset ht; rw [(hderiv t htc).deriv]
      have : 0 < t := lt_of_lt_of_le hp htc.1
      have : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr (hd t htc)
      have := hu t htc; have := hnum t htc; positivity) ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq

theorem taum_mono_y5 (y1 y2 y3 y4 p q y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 t y6)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y3 * y3) (y1 * y1) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr y2 y3 y4)) :
    taum y1 y2 y3 y4 p y6 ≤ taum y1 y2 y3 y4 q y6 := by
  rw [← taum_cyc y1 y2 y3 y4 p y6, ← taum_cyc y1 y2 y3 y4 q y6]
  exact taum_mono_y4 y2 y3 y1 p q y6 y4 hy2 hy3 hy1 hp hpq (fun t ht => by unfold deltaY; rw [g4d_deltaX_p231564]; exact hd t ht) hu
    fun t ht => by rw [show xrr y3 y1 t = xrr y1 y3 t by unfold xrr; ring, show xrr y2 y1 y6 = xrr y1 y2 y6 by unfold xrr; ring]; exact hnum t ht

theorem taum_mono_y6 (y1 y2 y3 y4 y5 p q : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 y5 t)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y1 * y1) (y2 * y2) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y3) (rho y1) (rho y2) (xrr y1 y2 t) (xrr y2 y3 y4) (xrr y1 y3 y5)) :
    taum y1 y2 y3 y4 y5 p ≤ taum y1 y2 y3 y4 y5 q := by
  rw [← taum_cyc y1 y2 y3 y4 y5 p, ← taum_cyc y2 y3 y1 y5 p y4, ← taum_cyc y1 y2 y3 y4 y5 q, ← taum_cyc y2 y3 y1 y5 q y4]
  exact taum_mono_y4 y3 y1 y2 p q y4 y5 hy3 hy1 hy2 hp hpq (fun t ht => by unfold deltaY; rw [g4d_deltaX_p312645]; exact hd t ht) hu
    fun t ht => by rw [show xrr y3 y2 y4 = xrr y2 y3 y4 by unfold xrr; ring, show xrr y3 y1 y5 = xrr y1 y3 y5 by unfold xrr; ring]; exact hnum t ht

/-! ### Exact Parabolic `y4`-Unimodality Collapse (`6D → 5D`, zero `Δ = 0` singularity!) -/

private theorem dihY_nonneg (y1 y2 y3 y4 y5 y6 : ℝ) : 0 ≤ dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf atn2
  set x := Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  set y := -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  split_ifs with h1 h2 h3
  · linarith [Real.neg_pi_div_two_lt_arctan (y / x)]
  · linarith [Real.arctan_lt_pi_div_two (x / y), Real.pi_pos]
  · have hle0 : Real.arctan (x / y) ≤ Real.arctan 0 :=
      Real.arctan_mono (div_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h3.le)
    rw [Real.arctan_zero] at hle0; linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

private theorem arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  let g : ℝ → ℝ := fun s => s - Real.arctan s
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (1 - 1 / (1 + s ^ 2)) s := fun s _ =>
    (hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs => by
      rw [(hderiv s (interior_subset hs)).deriv]
      exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith only [sq_nonneg s]) (by positivity))
  have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [g, Real.arctan_zero, sub_zero] at h0; linarith

private theorem dihY_ge_pi_sub_of_neg_d4 {y1 y2 y3 y4 y5 y6 eps : ℝ}
    (hneg : 0 < -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (_heps : 0 ≤ eps) (heps1 : eps < 1)
    (hsmall : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ≤
      eps * (-deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) :
    Real.pi - eps ≤ dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf atn2
  set x := Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  set y := -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  unfold deltaY at hsmall
  have hxy : x < |y| := by rw [abs_of_pos hneg]; nlinarith only [hneg, heps1, hsmall]
  simp only [not_lt.mpr hxy.le, ↓reduceIte, hneg]
  linarith [le_trans (arctan_le_self_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hneg.le)) ((div_le_iff₀ hneg).mpr hsmall)]

private theorem quad_four_delta_add_d4_sq (x1 x2 x3 x4 x5 x6 : ℝ) :
    4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 =
      upsX x1 x2 x6 * upsX x1 x3 x5 := by unfold deltaX deltaX4 upsX; ring

private theorem upsX_pos_of_deltaY_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy2 : 0 < y2) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
  have hid := quad_four_delta_add_d4_sq (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)
  rw [show deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) = deltaY y1 y2 y3 y4 y5 y6 from
      g4d_deltaX_p231564 _ _ _ _ _ _,
    show upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) by unfold upsX; ring] at hid
  have hy2sq : 0 < y2 * y2 := mul_pos hy2 hy2
  have hsq : 0 ≤ (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)) ^ 2 := sq_nonneg _
  exact pos_of_mul_pos_left (by linarith only [hid, mul_pos (mul_pos hy2sq (by linarith only [hd])) (by norm_num : (0 : ℝ) < 4), hsq]) hu126.le

private theorem lagrangeF_ge_flat_floor {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd1 : Real.pi - 1 / 20 ≤ dihY y1 y2 y3 y4 y5 y6) :
    (15 / 100 : ℝ) ≤ lagrangeF y1 y2 y3 y4 y5 y6 := by
  have hpi_lo : (314 / 100 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ (315 / 100 : ℝ) := by linarith [Real.pi_lt_d4]
  have hsol_hi : sol0 ≤ (56 / 100 : ℝ) := by
    have h2 := mem_qSol0.2; simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h2
    norm_num [qSol0, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2; linarith
  have hc1_lo : (17 / 100 : ℝ) ≤ const1 := by
    have h1 := mem_qConst1.1; simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h1
    norm_num [qConst1, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
  have hrho1 : 1 + (25 / 13 : ℝ) * (17 / 100) * (y1 - 2) ≤ rho y1 := by
    rw [rho_eq]; nlinarith only [hy1.1, hc1_lo]
  have hrho2 : 1 ≤ rho y2 := by rw [rho_eq]; nlinarith only [hy2.1, const1_pos]
  have hrho3 : 1 ≤ rho y3 := by rw [rho_eq]; nlinarith only [hy3.1, const1_pos]
  have hF : lagrangeF y1 y2 y3 y4 y5 y6 =
      ((1 / 2 : ℝ) * rho y1 + 31 / 200) * dihY y1 y2 y3 y4 y5 y6 +
      ((1 / 2 : ℝ) * rho y2 - 31 / 200) * dihY y2 y3 y1 y5 y6 y4 +
      ((1 / 2 : ℝ) * rho y3 - 31 / 200) * dihY y3 y1 y2 y6 y4 y5 -
      (1 / 2 : ℝ) * (Real.pi + sol0) + (-1 / 10 : ℝ) * (2 * y1 - y2 - y3) := by
    unfold lagrangeF lagrangeFGen; rw [taum_eq_rho_dihY]; ring
  rw [hF]
  have hm1 : ((1 / 2 : ℝ) * (1 + (25 / 13 : ℝ) * (17 / 100) * (y1 - 2)) + 31 / 200) * (Real.pi - 1 / 20) ≤
      ((1 / 2 : ℝ) * rho y1 + 31 / 200) * dihY y1 y2 y3 y4 y5 y6 := by
    nlinarith only [hrho1, hd1, hpi_lo, hy1.1]
  have hm2 : 0 ≤ ((1 / 2 : ℝ) * rho y2 - 31 / 200) * dihY y2 y3 y1 y5 y6 y4 :=
    mul_nonneg (by linarith only [hrho2]) (dihY_nonneg _ _ _ _ _ _)
  have hm3 : 0 ≤ ((1 / 2 : ℝ) * rho y3 - 31 / 200) * dihY y3 y1 y2 y6 y4 y5 :=
    mul_nonneg (by linarith only [hrho3]) (dihY_nonneg _ _ _ _ _ _)
  nlinarith only [hm1, hm2, hm3, hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2, hpi_lo, hpi_hi, hsol_hi]

/-- **Exact Parabolic `y4`-Unimodality Collapse** (`6D → 5D`):
If `deltaY(y4_0) > 0`, `num1(y4_0) > 0`, and `c ≤ lagrangeF(y4_0)` (with `c ≤ 15/100`),
then `c ≤ lagrangeF(y4)` for EVERY `y4 ≥ y4_0` with `0 ≤ deltaY(y4)`! -/
theorem lagrangeF_ge_of_y4_lo {y1 y2 y3 y4 y5 y6 y4_0 c : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4_0 : 3 ≤ y4_0 ∧ y4_0 ≤ 61 / 20) (hy4 : y4_0 ≤ y4)
    (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 5657 / 2000)
    (hD0 : 0 < deltaY y1 y2 y3 y4_0 y5 y6) (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6)
    (hnum0 : 0 < num1 ((1 / 2 : ℝ) * rho y1 + 31 / 200) ((1 / 2 : ℝ) * rho y2 - 31 / 200)
      ((1 / 2 : ℝ) * rho y3 - 31 / 200) (xrr y2 y3 y4_0) (xrr y1 y3 y5) (xrr y1 y2 y6))
    (hF0 : c ≤ lagrangeF y1 y2 y3 y4_0 y5 y6) (hc : c ≤ 15 / 100) :
    c ≤ lagrangeF y1 y2 y3 y4 y5 y6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  set e1 := (1 / 2 : ℝ) * rho y1 + 31 / 200; set e2 := (1 / 2 : ℝ) * rho y2 - 31 / 200; set e3 := (1 / 2 : ℝ) * rho y3 - 31 / 200
  have hy1p : 0 < y1 := by linarith
  have hy2p : 0 < y2 := by linarith
  have hy3p : 0 < y3 := by linarith
  have he1p : 0 < e1 := by
    have : 1 ≤ rho y1 := by rw [rho_eq]; nlinarith only [hy1.1, const1_pos]
    dsimp only [e1]; linarith only [this]
  have hu126 : 0 < upsX x1 x2 x6 := upsX_pos_of_quad_face hy1 hy2 ⟨by linarith only [hy6.1], by linarith only [hy6.2]⟩
  have hu_prod : (225 : ℝ) ≤ upsX x1 x2 x6 * upsX x1 x3 x5 := by
    have hlow : ∀ a b d : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) →
        (2 ≤ d ∧ d ≤ 5657 / 2000) → (15 : ℝ) ≤ upsX (a * a) (b * b) (d * d) := fun a b d ha hb hd => by
      rw [show upsX (a * a) (b * b) (d * d) = (a + b + d) * (a + b - d) * (a + d - b) * (b + d - a) by unfold upsX; ring]
      have p1 : (6 : ℝ) * (117 / 100) ≤ (a + b + d) * (a + b - d) := by nlinarith only [ha.1, hb.1, hd.1, hd.2]
      have p2 : (148 / 100 : ℝ) * (148 / 100) ≤ (a + d - b) * (b + d - a) := by nlinarith only [ha.1, ha.2, hb.1, hb.2, hd.1]
      nlinarith only [p1, p2]
    nlinarith only [hlow y1 y2 y6 hy1 hy2 hy6, hlow y1 y3 y5 hy1 hy3 ⟨hy5.1, by linarith only [hy5.2]⟩]
  let Dq (s : ℝ) : ℝ := deltaX x1 x2 x3 s x5 x6
  let B := x1 * (-x1 + x2 + x3 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6
  let C := x2 * x5 * (x1 - x2 + x3 - x5 + x6) + x3 * x6 * (x1 + x2 - x3 + x5 - x6) - x1 * x3 * x5 - x1 * x2 * x6
  have hDq_eq : ∀ s, Dq s = (-x1) * s ^ 2 + B * s + C := fun s => by dsimp only [Dq, B, C]; unfold deltaX; ring
  have hDq_diff : ∀ s s0, Dq s - Dq s0 = (s - s0) * (deltaX4 x1 x2 x3 s x5 x6 + x1 * (s - s0)) := fun s s0 => by dsimp only [Dq]; unfold deltaX deltaX4; ring
  set eps : ℝ := min (1 / 10000 : ℝ) (Dq (y4_0 * y4_0) / 2)
  have hDq0 : 0 < Dq (y4_0 * y4_0) := hD0
  have heps_pos : 0 < eps := lt_min (by norm_num) (by linarith only [hDq0])
  have hfloor : ∀ t, y4_0 < t → 0 ≤ Dq (t * t) → Dq (t * t) ≤ eps → c ≤ lagrangeF y1 y2 y3 t y5 y6 := fun t ht _ hDte => by
    have hd4_neg : deltaX4 x1 x2 x3 (t * t) x5 x6 < 0 := by
      by_contra hge; push Not at hge
      have ht2 : 0 < t * t - y4_0 * y4_0 := by nlinarith only [ht, hy4_0.1]
      have hx1p : 0 < x1 := mul_pos hy1p hy1p
      have hpos1 : 0 < (t * t - y4_0 * y4_0) * (deltaX4 x1 x2 x3 (t * t) x5 x6 + x1 * (t * t - y4_0 * y4_0)) :=
        mul_pos ht2 (by linarith only [hge, mul_pos hx1p ht2])
      have hlt_eps : eps < Dq (y4_0 * y4_0) := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hDq0])
      linarith only [hDq_diff (t * t) (y4_0 * y4_0), hpos1, hDte, hlt_eps]
    have h4xD : 4 * x1 * Dq (t * t) ≤ 1 / 100 := by
      have hx1_le : x1 ≤ (63 / 25 : ℝ) ^ 2 := by dsimp only [x1]; nlinarith only [hy1.1, hy1.2]
      have hx1_nn : 0 ≤ x1 := mul_nonneg hy1p.le hy1p.le
      nlinarith only [hx1_le, hx1_nn, hDte, min_le_left (1 / 10000 : ℝ) (Dq (y4_0 * y4_0) / 2)]
    have hd4_ge10 : (10 : ℝ) ≤ -deltaX4 x1 x2 x3 (t * t) x5 x6 := by
      have hid := quad_four_delta_add_d4_sq x1 x2 x3 (t * t) x5 x6
      have hsq100 : (100 : ℝ) ≤ (deltaX4 x1 x2 x3 (t * t) x5 x6) ^ 2 := by
        change 4 * x1 * Dq (t * t) + _ = _ at hid; linarith only [hid, h4xD, hu_prod]
      nlinarith only [hsq100, hd4_neg]
    have hsqrt_le : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 t y5 y6) ≤
        (1 / 20 : ℝ) * (-deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6)) := by
      have : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 t y5 y6) ≤ 1 / 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by change 4 * x1 * Dq (t * t) ≤ (1 / 10 : ℝ) ^ 2; linarith⟩
      linarith
    exact le_trans hc (lagrangeF_ge_flat_floor hy1 hy2 hy3 (dihY_ge_pi_sub_of_neg_d4 (by linarith) (by norm_num) (by norm_num) hsqrt_le))
  let N (u : ℝ) : ℝ := num1 e1 e2 e3 u (xrr y1 y3 y5) (xrr y1 y2 y6)
  have hN_quad : ∀ u, N u = (-4 * e1) * u ^ 2 + (4 * (16 * e1 - (8 - xrr y1 y3 y5) * e2 - (8 - xrr y1 y2 y6) * e3)) * u +
      (-32 * (xrr y1 y3 y5 - xrr y1 y2 y6) * (e2 - e3)) := fun u => by dsimp only [N]; unfold num1; ring
  have hF_deriv : ∀ t, 0 < deltaY y1 y2 y3 t y5 y6 →
      HasDerivAt (fun s => lagrangeF y1 y2 y3 s y5 y6)
        (2 * t * (y1 * y2 ^ 2 * y3 ^ 2 / 64) * N (xrr y2 y3 t) / (Real.sqrt (deltaY y1 y2 y3 t y5 y6) * upsX (y2 * y2) (y3 * y3) (t * t))) t := fun t hDt => by
    have h1 := (weightedDih_hasDerivAt_y4 e1 e2 e3 y1 y2 y3 t y5 y6 hy1p hy2p hy3p hDt (upsX_pos_of_deltaY_pos hy2p hDt hu126)).add_const
      (-(1 / 2 : ℝ) * (Real.pi + sol0) + (-1 / 10 : ℝ) * (2 * y1 - y2 - y3))
    rwa [show (fun s => (e1 * dihY y1 y2 y3 s y5 y6 + e2 * dihY y2 y3 y1 y5 y6 s + e3 * dihY y3 y1 y2 y6 s y5) +
        (-(1 / 2 : ℝ) * (Real.pi + sol0) + (-1 / 10 : ℝ) * (2 * y1 - y2 - y3))) = fun s => lagrangeF y1 y2 y3 s y5 y6 from
      funext fun s => by unfold lagrangeF lagrangeFGen; rw [taum_eq_rho_dihY]; dsimp only [e1, e2, e3]; ring] at h1
  rcases eq_or_lt_of_le hy4 with rfl | hy4_gt; · exact hF0
  by_cases hsmall : Dq (y4 * y4) ≤ eps; · exact hfloor y4 hy4_gt hD hsmall
  push Not at hsmall
  have hDy4_pos : 0 < Dq (y4 * y4) := lt_trans heps_pos hsmall
  have hu_strict : ∀ a b : ℝ, 0 < a → a < b → xrr y2 y3 a < xrr y2 y3 b := fun a b ha hab => by
    unfold xrr
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_left (div_lt_div_of_pos_right (by nlinarith only [ha, hab]) (by positivity)) 1) (by norm_num)
  have hu_mono : ∀ a b : ℝ, 0 < a → a ≤ b → xrr y2 y3 a ≤ xrr y2 y3 b := fun a b ha hab =>
    (eq_or_lt_of_le hab).elim (fun h => h ▸ le_rfl) (fun h => (hu_strict a b ha h).le)
  have hD_pos_Icc : ∀ {p q : ℝ}, 0 < p → p ≤ q → 0 < Dq (p * p) → 0 < Dq (q * q) → ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 t y5 y6 :=
    fun {p q} hp _ hDp hDq t ht => by
      change 0 < Dq (t * t); rw [hDq_eq (t * t)]
      exact quad_concave_gt_of_endpoints (by dsimp only [x1]; nlinarith only [hy1p]) (mul_self_le_mul_self hp.le ht.1)
        (mul_self_le_mul_self (le_trans hp.le ht.1) ht.2) (by rw [← hDq_eq]; exact hDp) (by rw [← hDq_eq]; exact hDq)
  by_cases hNy4 : 0 ≤ N (xrr y2 y3 y4)
  · have hD_on := hD_pos_Icc (by linarith only [hy4_0.1]) hy4_gt.le hD0 hDy4_pos
    have hN_on : ∀ t ∈ Set.Icc y4_0 y4, 0 ≤ N (xrr y2 y3 t) := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | _; exact hNy4
      by_contra hneg; push Not at hneg
      have hbad : N (xrr y2 y3 t) / 2 < N (xrr y2 y3 t) := by
        have h0' : N (xrr y2 y3 t) / 2 < N (xrr y2 y3 y4_0) := by linarith only [hnum0, hneg]
        have h1' : N (xrr y2 y3 t) / 2 < N (xrr y2 y3 y4) := by linarith only [hNy4, hneg]
        simp_rw [hN_quad] at h0' h1' ⊢
        exact quad_concave_gt_of_endpoints (by linarith only [he1p]) (hu_mono y4_0 t (by linarith only [hy4_0.1]) ht.1)
          (hu_mono t y4 (by linarith only [hy4_0.1, ht.1]) ht.2) h0' h1'
      linarith only [hbad, hneg]
    exact le_trans hF0 (monotoneOn_of_deriv_nonneg (convex_Icc y4_0 y4) (fun t ht => (hF_deriv t (hD_on t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hF_deriv t (hD_on t (interior_subset ht))).differentiableAt.differentiableWithinAt) (fun t ht => by
        have htc := interior_subset ht; rw [(hF_deriv t (hD_on t htc)).deriv]
        have := upsX_pos_of_deltaY_pos hy2p (hD_on t htc) hu126; have := hN_on t htc
        have ht_pos : 0 < t := by linarith only [hy4_0.1, htc.1]
        have hsq_pos : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr (hD_on t htc); positivity)
      ⟨le_rfl, hy4_gt.le⟩ ⟨hy4_gt.le, le_rfl⟩ hy4_gt.le)
  · push Not at hNy4
    have hu_y4 := upsX_pos_of_deltaY_pos hy2p hDy4_pos hu126
    have hy4_lt_sum : y4 < y2 + y3 := by
      rw [show upsX (y2 * y2) (y3 * y3) (y4 * y4) = (y2 + y3 + y4) * (y2 + y3 - y4) * (y2 + y4 - y3) * (y3 + y4 - y2) by unfold upsX; ring] at hu_y4
      have hpos3 : 0 < (y2 + y3 + y4) * (y2 + y4 - y3) * (y3 + y4 - y2) :=
        mul_pos (mul_pos (by linarith only [hy2p, hy3p, hy4_0.1, hy4]) (by linarith only [hy2.1, hy3.2, hy4_0.1, hy4]))
          (by linarith only [hy2.2, hy3.1, hy4_0.1, hy4])
      by_contra hge; push Not at hge
      nlinarith only [hu_y4, hpos3, hge]
    have hD_end : Dq ((y2 + y3) * (y2 + y3)) ≤ 0 := by
      have hid := quad_four_delta_add_d4_sq (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) ((y2 + y3) * (y2 + y3))
      rw [show deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) ((y2 + y3) * (y2 + y3)) = Dq ((y2 + y3) * (y2 + y3)) from g4d_deltaX_p231564 _ _ _ _ _ _,
        show upsX (y2 * y2) (y3 * y3) ((y2 + y3) * (y2 + y3)) = 0 by unfold upsX; ring, zero_mul] at hid
      have hsq_nn : 0 ≤ (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) ((y2 + y3) * (y2 + y3))) ^ 2 := sq_nonneg _
      nlinarith only [hid, hsq_nn, mul_pos hy2p hy2p]
    have hcont : ContinuousOn (fun t : ℝ => Dq (t * t)) (Set.Icc y4 (y2 + y3)) := by
      rw [show (fun t : ℝ => Dq (t * t)) = fun t => (-x1) * (t * t) ^ 2 + B * (t * t) + C from funext fun t => hDq_eq (t * t)]; fun_prop
    obtain ⟨t_near, ht_mem, ht_eq⟩ := intermediate_value_Icc' hy4_lt_sum.le hcont ⟨by linarith, hsmall.le⟩
    dsimp only at ht_eq
    have ht_gt_y4 : y4 < t_near := (eq_or_lt_of_le ht_mem.1).elim (fun h => by rw [← h] at ht_eq; linarith) id
    have hD_on := hD_pos_Icc (by linarith) ht_gt_y4.le hDy4_pos (by rw [ht_eq]; exact heps_pos)
    have hN_on : ∀ t ∈ Set.Icc y4 t_near, N (xrr y2 y3 t) ≤ 0 := fun t ht => by
      by_contra hpos; push Not at hpos
      have hbad : 0 < N (xrr y2 y3 y4) := by
        rw [hN_quad]; exact quad_concave_gt_of_endpoints (by linarith) (hu_strict y4_0 y4 (by linarith) hy4_gt).le
          (hu_mono y4 t (by linarith) ht.1) (by linarith [hnum0, (hN_quad (xrr y2 y3 y4_0)).symm]) (by linarith [hpos, (hN_quad (xrr y2 y3 t)).symm])
      linarith
    exact le_trans (hfloor t_near (lt_trans hy4_gt ht_gt_y4) (by rw [ht_eq]; exact heps_pos.le) ht_eq.le)
      (antitoneOn_of_deriv_nonpos (convex_Icc y4 t_near) (fun t ht => (hF_deriv t (hD_on t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hF_deriv t (hD_on t (interior_subset ht))).differentiableAt.differentiableWithinAt) (fun t ht => by
          have htc := interior_subset ht; rw [(hF_deriv t (hD_on t htc)).deriv]
          have := upsX_pos_of_deltaY_pos hy2p (hD_on t htc) hu126; have ht_pos : 0 < t := by linarith [htc.1]
          have hsq_pos : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr (hD_on t htc)
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hN_on t htc)) (by positivity))
        ⟨le_rfl, ht_gt_y4.le⟩ ⟨ht_gt_y4.le, le_rfl⟩ ht_gt_y4.le)

end Kepler.Text.Local.QuadDirect
