/-
Kepler.Nli.Masters.BoxConcaveBounds — Exact 64-Corner Concave/Multi-Affine Bounds for `deltaX` & `deltaX4`.

Since `deltaX(x1..x6)` has negative quadratic coefficient `-x_opp < 0` in every variable `x_i`,
its minimum on any positive 6D box `[a1,b1] × ... × [a6,b6]` is attained at one of the 64 corners!
Similarly `deltaX4(xa, xb, xc, xd, xe, xf)` is concave in `xa` (`-xa^2`) and affine in `xb..xf`.
This gives 100% elementary, shard-free proofs of `deltaXY > c` and `dihRatio` bounds on
`RM3b`, `RM5`, `gamma3f`, and `TM1 Box B`.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion

public import Kepler.Nli.Masters.RestDagDeriv

@[expose] public section

namespace Kepler.Nli.Masters

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (deltaXY vec6)

set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. 1D Concave-Quadratic & Affine Endpoint Lower Bounds -/

theorem concave_quad_ge {a b c lo hi x M : ℝ}
    (ha : a ≤ 0) (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hlo : M ≤ a * lo * lo + b * lo + c)
    (hhi : M ≤ a * hi * hi + b * hi + c) :
    M ≤ a * x * x + b * x + c := by
  by_cases heq : lo = hi
  · have : x = lo := by linarith
    subst this; exact hlo
  · have hpos : 0 < hi - lo := lt_of_le_of_ne (by linarith) (fun h => heq (by linarith))
    have hid : (hi - lo) * (a * x * x + b * x + c) =
        (hi - x) * (a * lo * lo + b * lo + c) +
        (x - lo) * (a * hi * hi + b * hi + c) +
        (-a) * (hi - lo) * (x - lo) * (hi - x) := by ring
    have ht1 : (hi - x) * M ≤ (hi - x) * (a * lo * lo + b * lo + c) :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have ht2 : (x - lo) * M ≤ (x - lo) * (a * hi * hi + b * hi + c) :=
      mul_le_mul_of_nonneg_left hhi (by linarith)
    have ht3 : 0 ≤ (-a) * (hi - lo) * (x - lo) * (hi - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hpos)) (by linarith)) (by linarith)
    have hsum : (hi - lo) * M ≤ (hi - lo) * (a * x * x + b * x + c) := by linarith
    exact le_of_mul_le_mul_left hsum hpos

theorem affine_ge {b c lo hi x M : ℝ}
    (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hlo : M ≤ b * lo + c) (hhi : M ≤ b * hi + c) :
    M ≤ b * x + c := by
  have h := concave_quad_ge (a := 0) (b := b) (c := c) (M := M) (le_refl 0) hx1 hx2 (by linarith) (by linarith)
  linarith

theorem affine_le {b c lo hi x M : ℝ}
    (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hlo : b * lo + c ≤ M) (hhi : b * hi + c ≤ M) :
    b * x + c ≤ M := by
  have h := affine_ge (b := -b) (c := -c) (M := -M) hx1 hx2 (by linarith) (by linarith)
  linarith

/-! ## 2. 6-Variable Concave Minimization for `deltaX` -/

theorem deltaX_ge_var1 {a1 b1 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx4 : 0 ≤ x4) (h1l : a1 ≤ x1) (h1h : x1 ≤ b1)
    (hlo : M ≤ deltaX a1 x2 x3 x4 x5 x6) (hhi : M ≤ deltaX b1 x2 x3 x4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hrew : ∀ t, deltaX t x2 x3 x4 x5 x6 =
      (-x4) * t * t + (x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * t +
      (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6) - x2 * x3 * x4 - x4 * x5 * x6) := by
    intro t; unfold deltaX; ring
  rw [hrew] at hlo hhi ⊢
  exact concave_quad_ge (by linarith) h1l h1h hlo hhi

theorem deltaX_ge_var2 {a2 b2 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx5 : 0 ≤ x5) (h2l : a2 ≤ x2) (h2h : x2 ≤ b2)
    (hlo : M ≤ deltaX x1 a2 x3 x4 x5 x6) (hhi : M ≤ deltaX x1 b2 x3 x4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 t x3 x4 x5 x6 = deltaX t x3 x1 x5 x6 x4 := fun t => by unfold deltaX; ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx5 h2l h2h hlo hhi

theorem deltaX_ge_var3 {a3 b3 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx6 : 0 ≤ x6) (h3l : a3 ≤ x3) (h3h : x3 ≤ b3)
    (hlo : M ≤ deltaX x1 x2 a3 x4 x5 x6) (hhi : M ≤ deltaX x1 x2 b3 x4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 t x4 x5 x6 = deltaX t x1 x2 x6 x4 x5 := fun t => by unfold deltaX; ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx6 h3l h3h hlo hhi

theorem deltaX_ge_var4 {a4 b4 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx1 : 0 ≤ x1) (h4l : a4 ≤ x4) (h4h : x4 ≤ b4)
    (hlo : M ≤ deltaX x1 x2 x3 a4 x5 x6) (hhi : M ≤ deltaX x1 x2 x3 b4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 x3 t x5 x6 = deltaX t x3 x5 x1 x6 x2 := fun t => by unfold deltaX; ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx1 h4l h4h hlo hhi

theorem deltaX_ge_var5 {a5 b5 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx2 : 0 ≤ x2) (h5l : a5 ≤ x5) (h5h : x5 ≤ b5)
    (hlo : M ≤ deltaX x1 x2 x3 x4 a5 x6) (hhi : M ≤ deltaX x1 x2 x3 x4 b5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 x3 x4 t x6 = deltaX t x1 x6 x2 x4 x3 := fun t => by unfold deltaX; ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx2 h5l h5h hlo hhi

theorem deltaX_ge_var6 {a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx3 : 0 ≤ x3) (h6l : a6 ≤ x6) (h6h : x6 ≤ b6)
    (hlo : M ≤ deltaX x1 x2 x3 x4 x5 a6) (hhi : M ≤ deltaX x1 x2 x3 x4 x5 b6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 x3 x4 x5 t = deltaX t x1 x5 x3 x4 x2 := fun t => by unfold deltaX; ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx3 h6l h6h hlo hhi

/-- 64-corner lower bound for `deltaX` on any non-negative 6D box. -/
theorem deltaX_ge_of_64corners {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (h4 : a4 ≤ x4 ∧ x4 ≤ b4) (h5 : a5 ≤ x5 ∧ x5 ≤ b5) (h6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hcor : ∀ c1 ∈ ({a1, b1} : Set ℝ), ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ),
      ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      M ≤ deltaX c1 c2 c3 c4 c5 c6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have step6 : ∀ c1 c2 c3 c4 c5, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) →
      c3 ∈ ({a3, b3} : Set ℝ) → c4 ∈ ({a4, b4} : Set ℝ) → c5 ∈ ({a5, b5} : Set ℝ) →
      0 ≤ c3 → M ≤ deltaX c1 c2 c3 c4 c5 x6 := fun c1 c2 c3 c4 c5 hc1 hc2 hc3 hc4 hc5 h3p =>
    deltaX_ge_var6 h3p h6.1 h6.2 (hcor c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 a6 (by simp))
      (hcor c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 b6 (by simp))
  have step5 : ∀ c1 c2 c3 c4, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) →
      c3 ∈ ({a3, b3} : Set ℝ) → c4 ∈ ({a4, b4} : Set ℝ) →
      0 ≤ c2 → 0 ≤ c3 → M ≤ deltaX c1 c2 c3 c4 x5 x6 := fun c1 c2 c3 c4 hc1 hc2 hc3 hc4 h2p h3p =>
    deltaX_ge_var5 h2p h5.1 h5.2 (step6 c1 c2 c3 c4 a5 hc1 hc2 hc3 hc4 (by simp) h3p)
      (step6 c1 c2 c3 c4 b5 hc1 hc2 hc3 hc4 (by simp) h3p)
  have step4 : ∀ c1 c2 c3, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) → c3 ∈ ({a3, b3} : Set ℝ) →
      0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 → M ≤ deltaX c1 c2 c3 x4 x5 x6 := fun c1 c2 c3 hc1 hc2 hc3 h1p h2p h3p =>
    deltaX_ge_var4 h1p h4.1 h4.2 (step5 c1 c2 c3 a4 hc1 hc2 hc3 (by simp) h2p h3p)
      (step5 c1 c2 c3 b4 hc1 hc2 hc3 (by simp) h2p h3p)
  have h1b : 0 ≤ b1 := le_trans ha1 (le_trans h1.1 h1.2)
  have h2b : 0 ≤ b2 := le_trans ha2 (le_trans h2.1 h2.2)
  have h3b : 0 ≤ b3 := le_trans ha3 (le_trans h3.1 h3.2)
  have step3 : ∀ c1 c2, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) →
      0 ≤ c1 → 0 ≤ c2 → M ≤ deltaX c1 c2 x3 x4 x5 x6 := fun c1 c2 hc1 hc2 h1p h2p =>
    deltaX_ge_var3 (le_trans ha6 h6.1) h3.1 h3.2
      (step4 c1 c2 a3 hc1 hc2 (by simp) h1p h2p ha3)
      (step4 c1 c2 b3 hc1 hc2 (by simp) h1p h2p h3b)
  have step2 : ∀ c1, c1 ∈ ({a1, b1} : Set ℝ) → 0 ≤ c1 → M ≤ deltaX c1 x2 x3 x4 x5 x6 := fun c1 hc1 h1p =>
    deltaX_ge_var2 (le_trans ha5 h5.1) h2.1 h2.2
      (step3 c1 a2 hc1 (by simp) h1p ha2)
      (step3 c1 b2 hc1 (by simp) h1p h2b)
  exact deltaX_ge_var1 (le_trans ha4 h4.1) h1.1 h1.2
    (step2 a1 (by simp) ha1) (step2 b1 (by simp) h1b)

/-! ## 3. 64-Corner Lower Bound & 32-Corner Upper Bound for `deltaX4` -/

theorem deltaX4_ge_of_64corners {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (h4 : a4 ≤ x4 ∧ x4 ≤ b4) (h5 : a5 ≤ x5 ∧ x5 ≤ b5) (h6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hcor : ∀ c1 ∈ ({a1, b1} : Set ℝ), ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ),
      ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      M ≤ deltaX4 c1 c2 c3 c4 c5 c6) :
    M ≤ deltaX4 x1 x2 x3 x4 x5 x6 := by
  -- Concave in x1 (`-x1^2`), affine in x2, x3, x4, x5, x6!
  have g1 : ∀ y2 y3 y4 y5 y6, M ≤ deltaX4 a1 y2 y3 y4 y5 y6 → M ≤ deltaX4 b1 y2 y3 y4 y5 y6 →
      M ≤ deltaX4 x1 y2 y3 y4 y5 y6 := fun y2 y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 t y2 y3 y4 y5 y6 = (-1) * t * t + (y2 + y3 - 2 * y4 + y5 + y6) * t + (-y2 * y3 + y2 * y5 + y3 * y6 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact concave_quad_ge (by norm_num) h1.1 h1.2 hlo hhi
  have g2 : ∀ y3 y4 y5 y6, M ≤ deltaX4 x1 a2 y3 y4 y5 y6 → M ≤ deltaX4 x1 b2 y3 y4 y5 y6 →
      M ≤ deltaX4 x1 x2 y3 y4 y5 y6 := fun y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 t y3 y4 y5 y6 = (x1 - y3 + y5) * t + (x1 * (-x1 + y3 - y4 + y5 + y6) - x1 * y4 + y3 * y6 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h2.1 h2.2 hlo hhi
  have g3 : ∀ y4 y5 y6, M ≤ deltaX4 x1 x2 a3 y4 y5 y6 → M ≤ deltaX4 x1 x2 b3 y4 y5 y6 →
      M ≤ deltaX4 x1 x2 x3 y4 y5 y6 := fun y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 t y4 y5 y6 = (x1 - x2 + y6) * t + (x1 * (-x1 + x2 - y4 + y5 + y6) - x1 * y4 + x2 * y5 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h3.1 h3.2 hlo hhi
  have g4 : ∀ y5 y6, M ≤ deltaX4 x1 x2 x3 a4 y5 y6 → M ≤ deltaX4 x1 x2 x3 b4 y5 y6 →
      M ≤ deltaX4 x1 x2 x3 x4 y5 y6 := fun y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 t y5 y6 = (-2 * x1) * t + (x1 * (-x1 + x2 + x3 + y5 + y6) - x2 * x3 + x2 * y5 + x3 * y6 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h4.1 h4.2 hlo hhi
  have g5 : ∀ y6, M ≤ deltaX4 x1 x2 x3 x4 a5 y6 → M ≤ deltaX4 x1 x2 x3 x4 b5 y6 →
      M ≤ deltaX4 x1 x2 x3 x4 x5 y6 := fun y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 t y6 = (x1 + x2 - y6) * t + (x1 * (-x1 + x2 + x3 - x4 + y6) - x2 * x3 - x1 * x4 + x3 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h5.1 h5.2 hlo hhi
  have g6 : M ≤ deltaX4 x1 x2 x3 x4 x5 a6 → M ≤ deltaX4 x1 x2 x3 x4 x5 b6 →
      M ≤ deltaX4 x1 x2 x3 x4 x5 x6 := fun hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 x5 t = (x1 + x3 - x5) * t + (x1 * (-x1 + x2 + x3 - x4 + x5) - x2 * x3 - x1 * x4 + x2 * x5) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h6.1 h6.2 hlo hhi
  have hL : ∀ {a b : ℝ}, a ∈ ({a, b} : Set ℝ) := fun {a b} => Set.mem_insert a {b}
  have hR : ∀ {a b : ℝ}, b ∈ ({a, b} : Set ℝ) := fun {a b} => Set.mem_insert_of_mem a (Set.mem_singleton b)
  have s1 : ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ), ∀ c4 ∈ ({a4, b4} : Set ℝ),
      ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ), M ≤ deltaX4 x1 c2 c3 c4 c5 c6 :=
    fun c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6 =>
      g1 c2 c3 c4 c5 c6 (hcor a1 hL c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6)
        (hcor b1 hR c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6)
  have s2 : ∀ c3 ∈ ({a3, b3} : Set ℝ), ∀ c4 ∈ ({a4, b4} : Set ℝ),
      ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ), M ≤ deltaX4 x1 x2 c3 c4 c5 c6 :=
    fun c3 hc3 c4 hc4 c5 hc5 c6 hc6 =>
      g2 c3 c4 c5 c6 (s1 a2 hL c3 hc3 c4 hc4 c5 hc5 c6 hc6) (s1 b2 hR c3 hc3 c4 hc4 c5 hc5 c6 hc6)
  have s3 : ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      M ≤ deltaX4 x1 x2 x3 c4 c5 c6 :=
    fun c4 hc4 c5 hc5 c6 hc6 =>
      g3 c4 c5 c6 (s2 a3 hL c4 hc4 c5 hc5 c6 hc6) (s2 b3 hR c4 hc4 c5 hc5 c6 hc6)
  have s4 : ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ), M ≤ deltaX4 x1 x2 x3 x4 c5 c6 :=
    fun c5 hc5 c6 hc6 => g4 c5 c6 (s3 a4 hL c5 hc5 c6 hc6) (s3 b4 hR c5 hc5 c6 hc6)
  have s5 : ∀ c6 ∈ ({a6, b6} : Set ℝ), M ≤ deltaX4 x1 x2 x3 x4 x5 c6 :=
    fun c6 hc6 => g5 c6 (s4 a5 hL c6 hc6) (s4 b5 hR c6 hc6)
  exact g6 (s5 a6 hL) (s5 b6 hR)

/-- Upper bound for `deltaX4`: affine in `x2..x6`, quadratic `-x1^2 + B*x1 + C ≤ C + B^2/4` or
monotone in `x1`! Since `-x1^2 + (x2+x3-2*x4+x5+x6)*x1` is bounded above by replacing `-x1^2`
with `-a1^2 - 2*a1*(x1 - a1)` (tangent line at `a1`!), which IS affine in ALL 6 variables! -/
theorem deltaX4_le_of_64corners {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (h4 : a4 ≤ x4 ∧ x4 ≤ b4) (h5 : a5 ≤ x5 ∧ x5 ≤ b5) (h6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hcor : ∀ c1 ∈ ({a1, b1} : Set ℝ), ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ),
      ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 c1 c2 c3 c4 c5 c6 + (c1 - a1) * (c1 - a1) ≤ M) :
    deltaX4 x1 x2 x3 x4 x5 x6 ≤ M := by
  have htan : deltaX4 x1 x2 x3 x4 x5 x6 ≤ deltaX4 x1 x2 x3 x4 x5 x6 + (x1 - a1) * (x1 - a1) :=
    le_add_of_nonneg_right (mul_self_nonneg _)
  refine le_trans htan ?_
  -- `L(x1..x6) := deltaX4(x1..x6) + (x1 - a1)^2` is AFFINE in ALL 6 variables!
  have f1 : ∀ y2 y3 y4 y5 y6, deltaX4 a1 y2 y3 y4 y5 y6 + (a1 - a1)*(a1 - a1) ≤ M →
      deltaX4 b1 y2 y3 y4 y5 y6 + (b1 - a1)*(b1 - a1) ≤ M →
      deltaX4 x1 y2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y2 y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 t y2 y3 y4 y5 y6 + (t - a1)*(t - a1) =
        (y2 + y3 - 2*y4 + y5 + y6 - 2*a1) * t + (a1*a1 - y2*y3 + y2*y5 + y3*y6 - y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h1.1 h1.2 hlo hhi
  have f2 : ∀ y3 y4 y5 y6, deltaX4 x1 a2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 b2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 t y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) =
        (x1 - y3 + y5) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + y3 - y4 + y5 + y6) - x1*y4 + y3*y6 - y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h2.1 h2.2 hlo hhi
  have f3 : ∀ y4 y5 y6, deltaX4 x1 x2 a3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 b3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 t y4 y5 y6 + (x1 - a1)*(x1 - a1) =
        (x1 - x2 + y6) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 - y4 + y5 + y6) - x1*y4 + x2*y5 - y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h3.1 h3.2 hlo hhi
  have f4 : ∀ y5 y6, deltaX4 x1 x2 x3 a4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 b4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 t y5 y6 + (x1 - a1)*(x1 - a1) =
        (-2*x1) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 + x3 + y5 + y6) - x2*x3 + x2*y5 + x3*y6 - y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h4.1 h4.2 hlo hhi
  have f5 : ∀ y6, deltaX4 x1 x2 x3 x4 a5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 b5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 x5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 t y6 + (x1 - a1)*(x1 - a1) =
        (x1 + x2 - y6) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 + x3 - x4 + y6) - x2*x3 - x1*x4 + x3*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h5.1 h5.2 hlo hhi
  have f6 : deltaX4 x1 x2 x3 x4 x5 a6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 x5 b6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 x5 x6 + (x1 - a1)*(x1 - a1) ≤ M := fun hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 x5 t + (x1 - a1)*(x1 - a1) =
        (x1 + x3 - x5) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 + x3 - x4 + x5) - x2*x3 - x1*x4 + x2*x5) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h6.1 h6.2 hlo hhi
  have hL : ∀ {a b : ℝ}, a ∈ ({a, b} : Set ℝ) := fun {a b} => Set.mem_insert a {b}
  have hR : ∀ {a b : ℝ}, b ∈ ({a, b} : Set ℝ) := fun {a b} => Set.mem_insert_of_mem a (Set.mem_singleton b)
  have s1 : ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ), ∀ c4 ∈ ({a4, b4} : Set ℝ),
      ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 x1 c2 c3 c4 c5 c6 + (x1 - a1) * (x1 - a1) ≤ M :=
    fun c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6 =>
      f1 c2 c3 c4 c5 c6 (hcor a1 hL c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6)
        (hcor b1 hR c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6)
  have s2 : ∀ c3 ∈ ({a3, b3} : Set ℝ), ∀ c4 ∈ ({a4, b4} : Set ℝ),
      ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 x1 x2 c3 c4 c5 c6 + (x1 - a1) * (x1 - a1) ≤ M :=
    fun c3 hc3 c4 hc4 c5 hc5 c6 hc6 =>
      f2 c3 c4 c5 c6 (s1 a2 hL c3 hc3 c4 hc4 c5 hc5 c6 hc6) (s1 b2 hR c3 hc3 c4 hc4 c5 hc5 c6 hc6)
  have s3 : ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 x1 x2 x3 c4 c5 c6 + (x1 - a1) * (x1 - a1) ≤ M :=
    fun c4 hc4 c5 hc5 c6 hc6 =>
      f3 c4 c5 c6 (s2 a3 hL c4 hc4 c5 hc5 c6 hc6) (s2 b3 hR c4 hc4 c5 hc5 c6 hc6)
  have s4 : ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 x1 x2 x3 x4 c5 c6 + (x1 - a1) * (x1 - a1) ≤ M :=
    fun c5 hc5 c6 hc6 => f4 c5 c6 (s3 a4 hL c5 hc5 c6 hc6) (s3 b4 hR c5 hc5 c6 hc6)
  have s5 : ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 x1 x2 x3 x4 x5 c6 + (x1 - a1) * (x1 - a1) ≤ M :=
    fun c6 hc6 => f5 c6 (s4 a5 hL c6 hc6) (s4 b5 hR c6 hc6)
  exact f6 (s5 a6 hL) (s5 b6 hR)

/-! ## 4. Concrete Bounds on `RM3b`, `RM5`, `gamma3f`, and `Box B` -/

/-- Convenience: `a ≤ y ≤ b` (`0 ≤ a`) implies `a^2 ≤ y*y ≤ b^2`. -/
theorem sq_mem_of_bounds {a b y : ℝ} (ha : 0 ≤ a) (h1 : a ≤ y) (h2 : y ≤ b) :
    a * a ≤ y * y ∧ y * y ≤ b * b :=
  have hy : 0 ≤ y := le_trans ha h1
  ⟨mul_le_mul h1 h1 ha hy, mul_le_mul h2 h2 hy (le_trans hy h2)⟩

private theorem sq_mem_q {a b c d y : ℝ} (ha : 0 ≤ a) (h1 : a ≤ y) (h2 : y ≤ b)
    (hc : c ≤ a * a) (hd : b * b ≤ d) : c ≤ y * y ∧ y * y ≤ d :=
  let hs := sq_mem_of_bounds ha h1 h2
  ⟨le_trans hc hs.1, le_trans hs.2 hd⟩

private def deltaXI (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

private def deltaX4I (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 +
    x1 * (-x1 + x2 + x3 - x4 + x5 + x6)

private def check64I (f : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ) (bound : ℤ)
    (l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 : ℤ) : Bool :=
  [l1, u1].all fun c1 => [l2, u2].all fun c2 => [l3, u3].all fun c3 =>
  [l4, u4].all fun c4 => [l5, u5].all fun c5 => [l6, u6].all fun c6 =>
    decide (bound ≤ f c1 c2 c3 c4 c5 c6)

private def check64UpperI (l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 M : ℤ) : Bool :=
  [l1, u1].all fun c1 => [l2, u2].all fun c2 => [l3, u3].all fun c3 =>
  [l4, u4].all fun c4 => [l5, u5].all fun c5 => [l6, u6].all fun c6 =>
    decide (deltaX4I c1 c2 c3 c4 c5 c6 + (c1 - l1) * (c1 - l1) ≤ M)

private theorem pair_mem_int {d : ℝ} {l u : ℤ} {c : ℝ}
    (hc : c ∈ ({(l : ℝ) / d, (u : ℝ) / d} : Set ℝ)) :
    ∃ k ∈ ([l, u] : List ℤ), c = (k : ℝ) / d := by
  rcases hc with rfl | rfl
  · exact ⟨l, by simp, rfl⟩
  · exact ⟨u, by simp, rfl⟩

private theorem deltaXI_cast (d : ℝ) (hd : d ≠ 0) (c1 c2 c3 c4 c5 c6 : ℤ) :
    deltaX (c1 / d) (c2 / d) (c3 / d) (c4 / d) (c5 / d) (c6 / d) =
      (deltaXI c1 c2 c3 c4 c5 c6 : ℝ) / d ^ 3 := by
  unfold deltaX deltaXI; push_cast; field_simp [hd]

private theorem deltaX4I_cast (d : ℝ) (hd : d ≠ 0) (c1 c2 c3 c4 c5 c6 : ℤ) :
    deltaX4 (c1 / d) (c2 / d) (c3 / d) (c4 / d) (c5 / d) (c6 / d) =
      (deltaX4I c1 c2 c3 c4 c5 c6 : ℝ) / d ^ 2 := by
  unfold deltaX4 deltaX4I; push_cast; field_simp [hd]

private theorem deltaX_ge_of_check64I {d : ℕ} (hd_pos : 0 < d)
    {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 M : ℤ}
    (hn1 : 0 ≤ l1) (hn2 : 0 ≤ l2) (hn3 : 0 ≤ l3)
    (hn4 : 0 ≤ l4) (hn5 : 0 ≤ l5) (hn6 : 0 ≤ l6)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : (l1 : ℝ) / d ≤ x1 ∧ x1 ≤ (u1 : ℝ) / d)
    (h2 : (l2 : ℝ) / d ≤ x2 ∧ x2 ≤ (u2 : ℝ) / d)
    (h3 : (l3 : ℝ) / d ≤ x3 ∧ x3 ≤ (u3 : ℝ) / d)
    (h4 : (l4 : ℝ) / d ≤ x4 ∧ x4 ≤ (u4 : ℝ) / d)
    (h5 : (l5 : ℝ) / d ≤ x5 ∧ x5 ≤ (u5 : ℝ) / d)
    (h6 : (l6 : ℝ) / d ≤ x6 ∧ x6 ≤ (u6 : ℝ) / d)
    (hchk : check64I deltaXI M l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 = true) :
    (M : ℝ) / (d : ℝ) ^ 3 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  refine deltaX_ge_of_64corners
    (div_nonneg (Int.cast_nonneg hn1) hd.le)
    (div_nonneg (Int.cast_nonneg hn2) hd.le)
    (div_nonneg (Int.cast_nonneg hn3) hd.le)
    (div_nonneg (Int.cast_nonneg hn4) hd.le)
    (div_nonneg (Int.cast_nonneg hn5) hd.le)
    (div_nonneg (Int.cast_nonneg hn6) hd.le)
    h1 h2 h3 h4 h5 h6 ?_
  intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
  obtain ⟨k1, hk1, rfl⟩ := pair_mem_int hc1
  obtain ⟨k2, hk2, rfl⟩ := pair_mem_int hc2
  obtain ⟨k3, hk3, rfl⟩ := pair_mem_int hc3
  obtain ⟨k4, hk4, rfl⟩ := pair_mem_int hc4
  obtain ⟨k5, hk5, rfl⟩ := pair_mem_int hc5
  obtain ⟨k6, hk6, rfl⟩ := pair_mem_int hc6
  simp only [check64I, List.all_eq_true, decide_eq_true_eq] at hchk
  rw [deltaXI_cast d hd.ne']
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (hchk k1 hk1 k2 hk2 k3 hk3 k4 hk4 k5 hk5 k6 hk6))
    (pow_nonneg hd.le 3)

private theorem deltaX4_ge_of_check64I {d : ℕ} (hd_pos : 0 < d)
    {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 M : ℤ}
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : (l1 : ℝ) / d ≤ x1 ∧ x1 ≤ (u1 : ℝ) / d)
    (h2 : (l2 : ℝ) / d ≤ x2 ∧ x2 ≤ (u2 : ℝ) / d)
    (h3 : (l3 : ℝ) / d ≤ x3 ∧ x3 ≤ (u3 : ℝ) / d)
    (h4 : (l4 : ℝ) / d ≤ x4 ∧ x4 ≤ (u4 : ℝ) / d)
    (h5 : (l5 : ℝ) / d ≤ x5 ∧ x5 ≤ (u5 : ℝ) / d)
    (h6 : (l6 : ℝ) / d ≤ x6 ∧ x6 ≤ (u6 : ℝ) / d)
    (hchk : check64I deltaX4I M l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 = true) :
    (M : ℝ) / (d : ℝ) ^ 2 ≤ deltaX4 x1 x2 x3 x4 x5 x6 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  refine deltaX4_ge_of_64corners h1 h2 h3 h4 h5 h6 ?_
  intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
  obtain ⟨k1, hk1, rfl⟩ := pair_mem_int hc1
  obtain ⟨k2, hk2, rfl⟩ := pair_mem_int hc2
  obtain ⟨k3, hk3, rfl⟩ := pair_mem_int hc3
  obtain ⟨k4, hk4, rfl⟩ := pair_mem_int hc4
  obtain ⟨k5, hk5, rfl⟩ := pair_mem_int hc5
  obtain ⟨k6, hk6, rfl⟩ := pair_mem_int hc6
  simp only [check64I, List.all_eq_true, decide_eq_true_eq] at hchk
  rw [deltaX4I_cast d hd.ne']
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (hchk k1 hk1 k2 hk2 k3 hk3 k4 hk4 k5 hk5 k6 hk6))
    (pow_nonneg hd.le 2)

private theorem deltaX4_le_of_check64I {d : ℕ} (hd_pos : 0 < d)
    {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 M : ℤ}
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : (l1 : ℝ) / d ≤ x1 ∧ x1 ≤ (u1 : ℝ) / d)
    (h2 : (l2 : ℝ) / d ≤ x2 ∧ x2 ≤ (u2 : ℝ) / d)
    (h3 : (l3 : ℝ) / d ≤ x3 ∧ x3 ≤ (u3 : ℝ) / d)
    (h4 : (l4 : ℝ) / d ≤ x4 ∧ x4 ≤ (u4 : ℝ) / d)
    (h5 : (l5 : ℝ) / d ≤ x5 ∧ x5 ≤ (u5 : ℝ) / d)
    (h6 : (l6 : ℝ) / d ≤ x6 ∧ x6 ≤ (u6 : ℝ) / d)
    (hchk : check64UpperI l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 M = true) :
    deltaX4 x1 x2 x3 x4 x5 x6 ≤ (M : ℝ) / (d : ℝ) ^ 2 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  refine deltaX4_le_of_64corners h1 h2 h3 h4 h5 h6 ?_
  intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
  obtain ⟨k1, hk1, rfl⟩ := pair_mem_int hc1
  obtain ⟨k2, hk2, rfl⟩ := pair_mem_int hc2
  obtain ⟨k3, hk3, rfl⟩ := pair_mem_int hc3
  obtain ⟨k4, hk4, rfl⟩ := pair_mem_int hc4
  obtain ⟨k5, hk5, rfl⟩ := pair_mem_int hc5
  obtain ⟨k6, hk6, rfl⟩ := pair_mem_int hc6
  simp only [check64UpperI, List.all_eq_true, decide_eq_true_eq] at hchk
  rw [deltaX4I_cast d hd.ne']
  have hsq : ((k1 : ℝ) / d - (l1 : ℝ) / d) * ((k1 : ℝ) / d - (l1 : ℝ) / d) =
      (((k1 - l1) * (k1 - l1) : ℤ) : ℝ) / (d : ℝ) ^ 2 := by
    push_cast; field_simp [hd.ne']
  rw [hsq, ← add_div]
  have hle : (deltaX4I k1 k2 k3 k4 k5 k6 : ℝ) + (((k1 - l1) * (k1 - l1) : ℤ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hchk k1 hk1 k2 hk2 k3 hk3 k4 hk4 k5 hk5 k6 hk6
  exact div_le_div_of_nonneg_right hle (pow_nonneg hd.le 2)

/-- On `RM3b` (`[2.4635, 2.6508] × [2, 2.46352] × [2.4635, 2.828427125] × [2, 2.46352]³`):
`169 < deltaXY x` and `dihRatio k x < 1` for ALL `k : Fin 6`! -/
theorem rm3b_delta_and_dih (x : Fin 6 → ℝ)
    (h0 : (24635 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500)
    (h1 : (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 246352 / 100000)
    (h2 : (24635 / 10000 : ℝ) ≤ x 2 ∧ x 2 ≤ 2828427125 / 1000000000)
    (h3 : (2 : ℝ) ≤ x 3 ∧ x 3 ≤ 246352 / 100000)
    (h4 : (2 : ℝ) ≤ x 4 ∧ x 4 ≤ 246352 / 100000)
    (h5 : (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 246352 / 100000) :
    169 < deltaXY x ∧ ∀ k : Fin 6, dihRatio k x < 1 := by
  have hx0 : ((606 : ℤ) : ℝ) / (100 : ℕ) ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ ((703 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h0.1 h0.2 (by norm_num) (by norm_num)
  have hx1 : ((400 : ℤ) : ℝ) / (100 : ℕ) ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ ((607 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h1.1 h1.2 (by norm_num) (by norm_num)
  have hx2 : ((606 : ℤ) : ℝ) / (100 : ℕ) ≤ x 2 * x 2 ∧ x 2 * x 2 ≤ ((801 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h2.1 h2.2 (by norm_num) (by norm_num)
  have hx3 : ((400 : ℤ) : ℝ) / (100 : ℕ) ≤ x 3 * x 3 ∧ x 3 * x 3 ≤ ((607 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h3.1 h3.2 (by norm_num) (by norm_num)
  have hx4 : ((400 : ℤ) : ℝ) / (100 : ℕ) ≤ x 4 * x 4 ∧ x 4 * x 4 ≤ ((607 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h4.1 h4.2 (by norm_num) (by norm_num)
  have hx5 : ((400 : ℤ) : ℝ) / (100 : ℕ) ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ ((607 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h5.1 h5.2 (by norm_num) (by norm_num)
  have hD : (170 : ℝ) ≤ deltaXY x := by
    have hD' := deltaX_ge_of_check64I (d := 100) (M := 170000000) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hx0 hx1 hx2 hx3 hx4 hx5 (by decide +kernel)
    unfold deltaXY
    linarith [show ((170000000 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ^ 3 = 170 by norm_num]
  refine ⟨by linarith, fun k => ?_⟩
  have hsd : (13 : ℝ) < Real.sqrt (deltaXY x) := by
    rw [show (13 : ℝ) = Real.sqrt 169 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hpos : ∀ i : Fin 6, (2 : ℝ) ≤ x i := fun i => by
    match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith
  have hden : (52 : ℝ) < x (restDihPerm k.val 0) * (2 * Real.sqrt (deltaXY x)) := by
    have := hpos (restDihPerm k.val 0)
    have hmul : (2 : ℝ) * (2 * 13) < x (restDihPerm k.val 0) * (2 * Real.sqrt (deltaXY x)) :=
      mul_lt_mul' this (by linarith) (by norm_num) (by linarith)
    linarith
  have hdx : (-40 : ℝ) ≤ deltaX4 (x (restDihPerm k.val 0) * x (restDihPerm k.val 0))
      (x (restDihPerm k.val 1) * x (restDihPerm k.val 1)) (x (restDihPerm k.val 2) * x (restDihPerm k.val 2))
      (x (restDihPerm k.val 3) * x (restDihPerm k.val 3)) (x (restDihPerm k.val 4) * x (restDihPerm k.val 4))
      (x (restDihPerm k.val 5) * x (restDihPerm k.val 5)) := by
    have hM : (-40 : ℝ) ≤ ((-400000 : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ^ 2 := by norm_num
    match k with
    | 0 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx0 hx1 hx2 hx3 hx4 hx5 (by decide +kernel))
    | 1 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx1 hx2 hx0 hx4 hx5 hx3 (by decide +kernel))
    | 2 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx2 hx0 hx1 hx5 hx3 hx4 (by decide +kernel))
    | 3 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx3 hx2 hx4 hx0 hx5 hx1 (by decide +kernel))
    | 4 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx4 hx0 hx5 hx1 hx3 hx2 (by decide +kernel))
    | 5 => exact le_trans hM (deltaX4_ge_of_check64I (d := 100) (M := -400000) (by decide) hx5 hx0 hx4 hx2 hx3 hx1 (by decide +kernel))
  unfold dihRatio
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

/-- On `RM5` (`[2.4635, 2.6508] × [2, 2.52] × [2, 2.46352] × [2.6508, 2.828427125] × [2, 2.46352]²`):
`50 < deltaXY x`, `-1 < dihRatio k x` for `k ∈ {0, 3}`, and `dihRatio k x < 1` for `k ∈ {1, 2, 4, 5}`! -/
theorem rm5_delta_and_dih (x : Fin 6 → ℝ)
    (h0 : (24635 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500)
    (h1 : (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 63 / 25)
    (h2 : (2 : ℝ) ≤ x 2 ∧ x 2 ≤ 246352 / 100000)
    (h3 : (6627 / 2500 : ℝ) ≤ x 3 ∧ x 3 ≤ 2828427125 / 1000000000)
    (h4 : (2 : ℝ) ≤ x 4 ∧ x 4 ≤ 246352 / 100000)
    (h5 : (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 246352 / 100000) :
    50 < deltaXY x ∧
    ∀ k : Fin 6, if vec6 true false false true false false k then -1 < dihRatio k x else dihRatio k x < 1 := by
  have hx0 : ((6068 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ ((7027 : ℤ) : ℝ) / (1000 : ℕ) :=
    sq_mem_q (by norm_num) h0.1 h0.2 (by norm_num) (by norm_num)
  have hx1 : ((4000 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ ((6351 : ℤ) : ℝ) / (1000 : ℕ) :=
    sq_mem_q (by norm_num) h1.1 h1.2 (by norm_num) (by norm_num)
  have hx2 : ((4000 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 2 * x 2 ∧ x 2 * x 2 ≤ ((6069 : ℤ) : ℝ) / (1000 : ℕ) :=
    sq_mem_q (by norm_num) h2.1 h2.2 (by norm_num) (by norm_num)
  have hx3 : ((7026 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 3 * x 3 ∧ x 3 * x 3 ≤ ((8001 : ℤ) : ℝ) / (1000 : ℕ) :=
    sq_mem_q (by norm_num) h3.1 h3.2 (by norm_num) (by norm_num)
  have hx4 : ((4000 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 4 * x 4 ∧ x 4 * x 4 ≤ ((6069 : ℤ) : ℝ) / (1000 : ℕ) :=
    sq_mem_q (by norm_num) h4.1 h4.2 (by norm_num) (by norm_num)
  have hx5 : ((4000 : ℤ) : ℝ) / (1000 : ℕ) ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ ((6069 : ℤ) : ℝ) / (1000 : ℕ) :=
    sq_mem_q (by norm_num) h5.1 h5.2 (by norm_num) (by norm_num)
  have hD54 : (54 : ℝ) ≤ deltaXY x := by
    have hD' := deltaX_ge_of_check64I (d := 1000) (M := 54000000000) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hx0 hx1 hx2 hx3 hx4 hx5 (by decide +kernel)
    unfold deltaXY
    linarith [show ((54000000000 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ^ 3 = 54 by norm_num]
  have hsd54 : (734 / 100 : ℝ) < Real.sqrt (deltaXY x) := by
    rw [show (734 / 100 : ℝ) = Real.sqrt (538756 / 10000) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hD54])
  refine ⟨by linarith only [hD54], fun k => ?_⟩
  fin_cases k
  · -- k = 0: need -1 < dihRatio 0 x, i.e., dx4_0 < 2 * x0 * sqrt(D); here 2 * 2.4635 * 7.34 > 35 > 30
    simp only [vec6, ↓reduceIte]
    have hden : (35 : ℝ) < x 0 * (2 * Real.sqrt (deltaXY x)) := by
      have hmul : (24635 / 10000 : ℝ) * (2 * (734 / 100)) < x 0 * (2 * Real.sqrt (deltaXY x)) :=
        mul_lt_mul' h0.1 (by linarith only [hsd54]) (by norm_num) (by linarith only [h0.1])
      linarith only [hmul]
    have hdx : deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) ≤ 30 := by
      have h := deltaX4_le_of_check64I (d := 1000) (M := 30000000) (by decide) hx0 hx1 hx2 hx3 hx4 hx5 (by decide +kernel)
      linarith [show ((30000000 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ^ 2 = 30 by norm_num]
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, lt_div_iff₀ (by linarith only [hden])]; linarith only [hden, hdx]
  · -- k = 1: dx4_1 > 0 => dihRatio 1 x < 0 < 1
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 1 * (2 * Real.sqrt (deltaXY x)) :=
      mul_pos (by linarith only [h1.1]) (by linarith only [hsd54])
    have hdx : (0 : ℝ) ≤ deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) := by
      have h := deltaX4_ge_of_check64I (d := 1000) (M := 0) (by decide) hx1 hx2 hx0 hx4 hx5 hx3 (by decide +kernel)
      simpa using h
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith only [hden, hdx]
  · -- k = 2: dx4_2 > 0
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 2 * (2 * Real.sqrt (deltaXY x)) :=
      mul_pos (by linarith only [h2.1]) (by linarith only [hsd54])
    have hdx : (0 : ℝ) ≤ deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) := by
      have h := deltaX4_ge_of_check64I (d := 1000) (M := 0) (by decide) hx2 hx0 hx1 hx5 hx3 hx4 (by decide +kernel)
      simpa using h
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith only [hden, hdx]
  · -- k = 3: 2 * 2.6508 * 7.34 = 38.91 > 38.8
    simp only [vec6, ↓reduceIte]
    have hden : (389 / 10 : ℝ) < x 3 * (2 * Real.sqrt (deltaXY x)) := by
      have hmul : (6627 / 2500 : ℝ) * (2 * (734 / 100)) < x 3 * (2 * Real.sqrt (deltaXY x)) :=
        mul_lt_mul' h3.1 (by linarith only [hsd54]) (by norm_num) (by linarith only [h3.1])
      linarith only [hmul]
    have hdx : deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) ≤ 388 / 10 := by
      have h := deltaX4_le_of_check64I (d := 1000) (M := 38800000) (by decide) hx3 hx2 hx4 hx0 hx5 hx1 (by decide +kernel)
      linarith [show ((38800000 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ^ 2 = 388 / 10 by norm_num]
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, lt_div_iff₀ (by linarith only [hden])]; linarith only [hden, hdx]
  · -- k = 4: dx4_4 > 0
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 4 * (2 * Real.sqrt (deltaXY x)) :=
      mul_pos (by linarith only [h4.1]) (by linarith only [hsd54])
    have hdx : (0 : ℝ) ≤ deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) := by
      have h := deltaX4_ge_of_check64I (d := 1000) (M := 0) (by decide) hx4 hx0 hx5 hx1 hx3 hx2 (by decide +kernel)
      simpa using h
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith only [hden, hdx]
  · -- k = 5: dx4_5 > 0
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 5 * (2 * Real.sqrt (deltaXY x)) :=
      mul_pos (by linarith only [h5.1]) (by linarith only [hsd54])
    have hdx : (0 : ℝ) ≤ deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) := by
      have h := deltaX4_ge_of_check64I (d := 1000) (M := 0) (by decide) hx5 hx0 hx4 hx2 hx3 hx1 (by decide +kernel)
      simpa using h
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith only [hden, hdx]

/-- On `gamma3f` box (`y1 ∈ [2.4635, 2.6508], y2, y6 ∈ [2, 2.46352]`):
all 3 radial `dx4 ≤ 0` and all 3 base `dx4 ≥ 0`! -/
theorem g3f_dx4_signs (x : Fin 6 → ℝ)
    (h0 : (24635 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500)
    (h1 : (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 246352 / 100000)
    (h5 : (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 246352 / 100000) :
    (deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ≤ 0 ∧
     deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) ≤ 0 ∧
     deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) ≤ 0) ∧
    (0 ≤ deltaX4 (x 0 * x 0) 2 (x 1 * x 1) 2 (x 5 * x 5) 2 ∧
     0 ≤ deltaX4 (x 1 * x 1) 2 (x 5 * x 5) 2 (x 0 * x 0) 2 ∧
     0 ≤ deltaX4 (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2) := by
  have hx0 : ((606 : ℤ) : ℝ) / (100 : ℕ) ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ ((703 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h0.1 h0.2 (by norm_num) (by norm_num)
  have hx1 : ((400 : ℤ) : ℝ) / (100 : ℕ) ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ ((607 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h1.1 h1.2 (by norm_num) (by norm_num)
  have hx5 : ((400 : ℤ) : ℝ) / (100 : ℕ) ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ ((607 : ℤ) : ℝ) / (100 : ℕ) :=
    sq_mem_q (by norm_num) h5.1 h5.2 (by norm_num) (by norm_num)
  have h2 : ((200 : ℤ) : ℝ) / (100 : ℕ) ≤ 2 ∧ (2 : ℝ) ≤ ((200 : ℤ) : ℝ) / (100 : ℕ) := by norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simpa using deltaX4_le_of_check64I (d := 100) (M := 0) (by decide) h2 h2 h2 hx0 hx1 hx5 (by decide +kernel)
  · simpa using deltaX4_le_of_check64I (d := 100) (M := 0) (by decide) h2 h2 h2 hx1 hx5 hx0 (by decide +kernel)
  · simpa using deltaX4_le_of_check64I (d := 100) (M := 0) (by decide) h2 h2 h2 hx5 hx0 hx1 (by decide +kernel)
  · simpa using deltaX4_ge_of_check64I (d := 100) (M := 0) (by decide) hx0 h2 hx1 h2 hx5 h2 (by decide +kernel)
  · simpa using deltaX4_ge_of_check64I (d := 100) (M := 0) (by decide) hx1 h2 hx5 h2 hx0 h2 (by decide +kernel)
  · simpa using deltaX4_ge_of_check64I (d := 100) (M := 0) (by decide) hx5 h2 hx1 h2 hx0 h2 (by decide +kernel)

end Kepler.Nli.Masters
