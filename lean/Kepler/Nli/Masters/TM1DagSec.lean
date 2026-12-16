/-
Kepler.Nli.Masters.TM1DagSec — Secondary Term Targets, Concave Secant Lemmas & Builder Specs.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.TM1DagBase

@[expose] public section

namespace Kepler.Nli.Masters

open OxI Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY vec6 mk2 mkc)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Secondary Term Targets -/

noncomputable def delta126H0Target (x : Fin 6 → ℝ) : ℝ :=
  deltaX (x 0 * x 0) (x 1 * x 1) (63504 / 10000 : ℝ) 4 4 (x 5 * x 5)

noncomputable def delta135H0Target (x : Fin 6 → ℝ) : ℝ :=
  deltaX (x 0 * x 0) (63504 / 10000 : ℝ) (x 2 * x 2) 4 (x 4 * x 4) 4

noncomputable def mud126_2Target (x : Fin 6 → ℝ) : ℝ :=
  ((247 / 2500 : ℝ) - (1 / 100 : ℝ) * (x 0 + x 1)) * Real.sqrt (deltaX (x 0 * x 0) (x 1 * x 1) 4 4 4 (x 5 * x 5))

noncomputable def mud135_2Target (x : Fin 6 → ℝ) : ℝ :=
  ((247 / 2500 : ℝ) - (1 / 100 : ℝ) * (x 0 + x 2)) * Real.sqrt (deltaX (x 0 * x 0) 4 (x 2 * x 2) 4 (x 4 * x 4) 4)

noncomputable def mud126_2h0SecTarget (x : Fin 6 → ℝ) : ℝ :=
  ((39 / 625 : ℝ) - (1 / 100 : ℝ) * (x 0 + x 1)) * ((447 / 100 : ℝ) + (97 / 2000 : ℝ) * (delta126H0Target x - 20))

noncomputable def mud135_2h0SecTarget (x : Fin 6 → ℝ) : ℝ :=
  ((39 / 625 : ℝ) - (1 / 100 : ℝ) * (x 0 + x 2)) * ((447 / 100 : ℝ) + (97 / 2000 : ℝ) * (delta135H0Target x - 20))

noncomputable def edge2FlatClosed (dVal xa xb xl : ℝ) : ℝ :=
  let negB := xl * (xa + xb - xl + 8)
  let delta0 := 4 * xa * (xb + xl - xa) + 4 * xb * (xa + xl - xb) - (xa * xb * xl + 16 * xl)
  let c := dVal - delta0
  (negB + Real.sqrt (negB * negB - 4 * (xl * c))) * (2 * xl)⁻¹

noncomputable def flatTerm2Target (dVal : ℝ) (ia ib il : Fin 6) (secantY1 : Bool) (x : Fin 6 → ℝ) : ℝ :=
  let x1 := edge2FlatClosed dVal (x ia * x ia) (x ib * x ib) (x il * x il)
  let dy := if secantY1 then (21 / 100 : ℝ) * (x1 - 63504 / 10000) else Real.sqrt x1 - 63 / 25
  (sol0 * (25 / 13 : ℝ)) * dy

noncomputable def lin135Target (x : Fin 6 → ℝ) : ℝ :=
  (17433 / 62500 : ℝ) - (447 / 10000 : ℝ) * (x 0 + x 2)

noncomputable def q5SlopeTarget (q5 : List Q5Entry) (x : Fin 6 → ℝ) : ℝ :=
  let v4 := xrr (x 1) (x 2) (x 3)
  let v5 := xrr (x 0) (x 2) (x 4)
  let v6 := xrr (x 0) (x 1) (x 5)
  num1 (rho (x 1)) (rho (x 2)) (rho (x 0)) v5 v6 v4 * x 1 * x 4 -
    evalQ5 q5 (x 0) (x 1) (x 2) (x 4) (x 5) * (2 * (v5 * ((16 - v5) * Real.sqrt (deltaXY x))))

/-! ## 2. Algebraic Identities & Concave Secant Lower Bounds -/

theorem edge2FlatDX1_eq_closed (dVal xa xb xl : ℝ) (_hxl : xl ≠ 0) :
    edge2FlatDX1_t11 dVal xa xb xl 4 4 = edge2FlatClosed dVal xa xb xl := by
  unfold edge2FlatDX1_t11 abcOfQuadratic_t11 quadraticRootPlus edge2FlatClosed deltaX
  rw [div_eq_mul_inv]
  congr 1
  · congr 1
    · ring
    · congr 1; ring
  · congr 1; ring

theorem flatTerm2_126_eq_target (dVal : ℝ) (x : Fin 6 → ℝ) (hx5 : x 5 ≠ 0) :
    yOfX (flatTerm2_126x_t11 dVal 4 4) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      flatTerm2Target dVal 0 1 5 false x := by
  unfold yOfX flatTerm2_126x_t11 flatTermX_t11 flatTerm_t11 flatTerm2Target
  rw [edge2FlatDX1_eq_closed dVal (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (mul_ne_zero hx5 hx5)]
  simp only [Bool.false_eq_true, ↓reduceIte, h0]; ring

theorem flatTerm2_135_eq_target (dVal : ℝ) (x : Fin 6 → ℝ) (hx4 : x 4 ≠ 0) :
    yOfX (flatTerm2_135x_t11 dVal 4 4) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      flatTerm2Target dVal 0 2 4 false x := by
  unfold yOfX flatTerm2_135x_t11 flatTermX_t11 flatTerm_t11 flatTerm2Target
  rw [edge2FlatDX1_eq_closed dVal (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) (mul_ne_zero hx4 hx4)]
  simp only [Bool.false_eq_true, ↓reduceIte, h0]; ring

theorem mud126_2_eq_target (x : Fin 6 → ℝ) (h0' : 0 ≤ x 0) (h1' : 0 ≤ x 1) :
    yOfX (mud126xV1_t11 2 2 2) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = mud126_2Target x := by
  unfold yOfX mud126xV1_t11 delta126x_t11 muY_t11 mud126_2Target
  rw [Real.sqrt_mul_self h0', Real.sqrt_mul_self h1']
  have h1 : (0.012 : ℝ) + 0.07 * (2.52 - 2) + 0.01 * (2.52 * 2 - x 0 - x 1) = (247 / 2500 : ℝ) - (1 / 100 : ℝ) * (x 0 + x 1) := by ring
  have h2 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h1, h2]

theorem mud135_2_eq_target (x : Fin 6 → ℝ) (h0' : 0 ≤ x 0) (h2' : 0 ≤ x 2) :
    yOfX (mud135xV1_t11 2 2 2) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = mud135_2Target x := by
  unfold yOfX mud135xV1_t11 delta135x_t11 muY_t11 mud135_2Target
  rw [Real.sqrt_mul_self h0', Real.sqrt_mul_self h2']
  have h1 : (0.012 : ℝ) + 0.07 * (2.52 - 2) + 0.01 * (2.52 * 2 - x 0 - x 2) = (247 / 2500 : ℝ) - (1 / 100 : ℝ) * (x 0 + x 2) := by ring
  have h2 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h1, h2]

/-- Concave secant lower bound for `√d` on `[20, 260]` (`B_1948`, `B_8875`). -/
theorem sqrt_ge_secant_20_260 {d : ℝ} (hd1 : 20 ≤ d) (hd2 : d ≤ 260) :
    (447 / 100 : ℝ) + (97 / 2000 : ℝ) * (d - 20) ≤ Real.sqrt d := by
  have hsq : ((447 / 100 : ℝ) + (97 / 2000 : ℝ) * (d - 20)) ^ 2 ≤ d := by
    have hp : 0 ≤ (d - 20) * (260 - d) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by linarith)] at h1

theorem mud126_2h0_ge_sec (x : Fin 6 → ℝ)
    (h0l : 2 ≤ x 0) (h0h : x 0 ≤ 63 / 25) (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 63 / 25)
    (hd1 : 20 ≤ delta126H0Target x) (hd2 : delta126H0Target x ≤ 260) :
    mud126_2h0SecTarget x ≤ yOfX (mud126xV1_t11 (2 * h0) 2 2) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  unfold delta126H0Target at hd1 hd2
  unfold yOfX mud126xV1_t11 delta126x_t11 muY_t11 mud126_2h0SecTarget delta126H0Target
  rw [Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith)]
  have h4h : (2 * h0) * (2 * h0) = (63504 / 10000 : ℝ) := by norm_num [h0]
  have h22 : (2 : ℝ) * 2 = 4 := by norm_num
  have hmu : (0.012 : ℝ) + 0.07 * (2.52 - 2 * h0) + 0.01 * (2.52 * 2 - x 0 - x 1) =
      (39 / 625 : ℝ) - (1 / 100 : ℝ) * (x 0 + x 1) := by norm_num [h0]; ring
  rw [h4h, h22, hmu]
  exact mul_le_mul_of_nonneg_left (sqrt_ge_secant_20_260 hd1 hd2) (by linarith)

theorem mud135_2h0_ge_sec (x : Fin 6 → ℝ)
    (h0l : 2 ≤ x 0) (h0h : x 0 ≤ 63 / 25) (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 63 / 25)
    (hd1 : 20 ≤ delta135H0Target x) (hd2 : delta135H0Target x ≤ 260) :
    mud135_2h0SecTarget x ≤ yOfX (mud135xV1_t11 (2 * h0) 2 2) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  unfold delta135H0Target at hd1 hd2
  unfold yOfX mud135xV1_t11 delta135x_t11 muY_t11 mud135_2h0SecTarget delta135H0Target
  rw [Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith)]
  have h4h : (2 * h0) * (2 * h0) = (63504 / 10000 : ℝ) := by norm_num [h0]
  have h22 : (2 : ℝ) * 2 = 4 := by norm_num
  have hmu : (0.012 : ℝ) + 0.07 * (2.52 - 2 * h0) + 0.01 * (2.52 * 2 - x 0 - x 2) =
      (39 / 625 : ℝ) - (1 / 100 : ℝ) * (x 0 + x 2) := by norm_num [h0]; ring
  rw [h4h, h22, hmu]
  exact mul_le_mul_of_nonneg_left (sqrt_ge_secant_20_260 hd1 hd2) (by linarith)

/-- Concave secant lower bound for `√x - 2.52` on `[5.1, 6.3504]` (`B_1008`). -/
theorem sqrt_ge_secant_51_63504 {x : ℝ} (hx1 : 51 / 10 ≤ x) (hx2 : x ≤ 63504 / 10000) :
    (63 / 25 : ℝ) + (21 / 100 : ℝ) * (x - 63504 / 10000) ≤ Real.sqrt x := by
  have hsq : ((63 / 25 : ℝ) + (21 / 100 : ℝ) * (x - 63504 / 10000)) ^ 2 ≤ x := by
    have hp : 0 ≤ (x - 51 / 10) * (63504 / 10000 - x) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by linarith)] at h1

private theorem concave_quad_min1 {f : ℝ → ℝ} {a0 a1 a : ℝ} (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (_h01 : a0 < a1)
    (hconc : 0 ≤ (a1 - a0) * f a - (a1 - a) * f a0 - (a - a0) * f a1) :
    min (f a0) (f a1) ≤ f a := by
  by_contra h; rw [min_le_iff] at h; push Not at h
  have : 0 < (a1 - a) * (f a0 - f a) + (a - a0) * (f a1 - f a) := by
    rcases eq_or_lt_of_le ha0 with rfl | hlt0
    · nlinarith
    · nlinarith
  linarith

private theorem concave_quad_min3 {f : ℝ → ℝ → ℝ → ℝ}
    {a0 a1 b0 b1 c0 c1 m : ℝ}
    (ha : ∀ y z a, a0 ≤ a → a ≤ a1 → b0 ≤ y → y ≤ b1 → c0 ≤ z → z ≤ c1 →
      min (f a0 y z) (f a1 y z) ≤ f a y z)
    (hb : ∀ a z b, a0 ≤ a → a ≤ a1 → b0 ≤ b → b ≤ b1 → c0 ≤ z → z ≤ c1 →
      min (f a b0 z) (f a b1 z) ≤ f a b z)
    (hc : ∀ a b c, a0 ≤ a → a ≤ a1 → b0 ≤ b → b ≤ b1 → c0 ≤ c → c ≤ c1 →
      min (f a b c0) (f a b c1) ≤ f a b c)
    (hcor :
      m ≤ f a0 b0 c0 ∧ m ≤ f a0 b0 c1 ∧ m ≤ f a0 b1 c0 ∧ m ≤ f a0 b1 c1 ∧
      m ≤ f a1 b0 c0 ∧ m ≤ f a1 b0 c1 ∧ m ≤ f a1 b1 c0 ∧ m ≤ f a1 b1 c1)
    {a b c : ℝ} (h1 : a0 ≤ a ∧ a ≤ a1) (h2 : b0 ≤ b ∧ b ≤ b1) (h3 : c0 ≤ c ∧ c ≤ c1) :
    m ≤ f a b c := by
  have hc' : ∀ a' b', (a' = a0 ∨ a' = a1) → (b' = b0 ∨ b' = b1) → m ≤ f a' b' c := by
    intro a' b' ha' hb'
    have := hc a' b' c (by rcases ha' with rfl | rfl <;> linarith) (by rcases ha' with rfl | rfl <;> linarith)
      (by rcases hb' with rfl | rfl <;> linarith) (by rcases hb' with rfl | rfl <;> linarith) h3.1 h3.2
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      exact le_trans (le_min (by tauto) (by tauto)) this
  have hb' : ∀ a', (a' = a0 ∨ a' = a1) → m ≤ f a' b c := by
    intro a' ha'
    have := hb a' c b (by rcases ha' with rfl | rfl <;> linarith) (by rcases ha' with rfl | rfl <;> linarith) h2.1 h2.2 h3.1 h3.2
    exact le_trans (le_min (hc' a' b0 ha' (Or.inl rfl)) (hc' a' b1 ha' (Or.inr rfl))) this
  exact le_trans (le_min (hb' a0 (Or.inl rfl)) (hb' a1 (Or.inr rfl))) (ha b c a h1.1 h1.2 h2.1 h2.2 h3.1 h3.2)

theorem edge2FlatClosed_0_bounds_boxB {y1 y2 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000)
    (hdle : deltaX (y1 * y1) (y2 * y2) (63504 / 10000) 4 4 (y6 * y6) ≤ 0) :
    (51 / 10 : ℝ) ≤ edge2FlatClosed 0 (y1 * y1) (y2 * y2) (y6 * y6) ∧
    edge2FlatClosed 0 (y1 * y1) (y2 * y2) (y6 * y6) ≤ 63504 / 10000 := by
  set xa := y1 * y1; set xb := y2 * y2; set xl := y6 * y6
  have hxa : 4 ≤ xa ∧ xa ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hxb : 4 ≤ xb ∧ xb ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hxl : (301 / 100 : ℝ) ^ 2 ≤ xl ∧ xl ≤ (3237 / 1000 : ℝ) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have hd51 : 20 ≤ deltaX (51 / 10) xa xb xl 4 4 := by
    refine concave_quad_min3 (f := fun a b c => deltaX (51 / 10) a b c 4 4)
      (a0 := 4) (a1 := 63504 / 10000) (b0 := 4) (b1 := 63504 / 10000)
      (c0 := (301 / 100 : ℝ) ^ 2) (c1 := (3237 / 1000 : ℝ) ^ 2)
      (fun y z a ha0 ha1 _ _ _ _ =>
        concave_quad_min1 (f := fun t => deltaX (51 / 10) t y z 4 4) ha0 ha1 (by norm_num) (by
          have hp : 0 ≤ (a - 4) * (63504 / 10000 - a) := mul_nonneg (by linarith) (by linarith)
          have hid : (63504 / 10000 - 4) * deltaX (51 / 10) a y z 4 4 -
              (63504 / 10000 - a) * deltaX (51 / 10) 4 y z 4 4 -
              (a - 4) * deltaX (51 / 10) (63504 / 10000) y z 4 4 =
              4 * (63504 / 10000 - 4) * ((a - 4) * (63504 / 10000 - a)) := by unfold deltaX; ring
          linarith))
      (fun a z b _ _ hb0 hb1 _ _ =>
        concave_quad_min1 (f := fun t => deltaX (51 / 10) a t z 4 4) hb0 hb1 (by norm_num) (by
          have hp : 0 ≤ (b - 4) * (63504 / 10000 - b) := mul_nonneg (by linarith) (by linarith)
          have hid : (63504 / 10000 - 4) * deltaX (51 / 10) a b z 4 4 -
              (63504 / 10000 - b) * deltaX (51 / 10) a 4 z 4 4 -
              (b - 4) * deltaX (51 / 10) a (63504 / 10000) z 4 4 =
              4 * (63504 / 10000 - 4) * ((b - 4) * (63504 / 10000 - b)) := by unfold deltaX; ring
          linarith))
      (fun a b c _ _ _ _ hc0 hc1 =>
        concave_quad_min1 (f := fun t => deltaX (51 / 10) a b t 4 4) hc0 hc1 (by norm_num) (by
          have hp : 0 ≤ (c - (301/100)^2) * ((3237/1000)^2 - c) := mul_nonneg (by linarith) (by linarith)
          have hid : ((3237/1000 : ℝ)^2 - (301/100)^2) * deltaX (51 / 10) a b c 4 4 -
              ((3237/1000 : ℝ)^2 - c) * deltaX (51 / 10) a b ((301/100)^2) 4 4 -
              (c - (301/100 : ℝ)^2) * deltaX (51 / 10) a b ((3237/1000)^2) 4 4 =
              (51 / 10) * ((3237/1000 : ℝ)^2 - (301/100)^2) * ((c - (301/100)^2) * ((3237/1000)^2 - c)) := by unfold deltaX; ring
          linarith))
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold deltaX; norm_num))
      hxa hxb hxl
  set negB := xl * (xa + xb - xl + 8)
  set delta0 := 4 * xa * (xb + xl - xa) + 4 * xb * (xa + xl - xb) - (xa * xb * xl + 16 * xl)
  have hq : ∀ t : ℝ, xl * t ^ 2 - negB * t - delta0 = -deltaX t xa xb xl 4 4 := fun t => by
    dsimp only [negB, delta0]; unfold deltaX; ring
  have hq51 : xl * (51 / 10 : ℝ) ^ 2 - negB * (51 / 10) - delta0 < 0 := by rw [hq]; linarith
  have hq63 : 0 ≤ xl * (63504 / 10000 : ℝ) ^ 2 - negB * (63504 / 10000) - delta0 := by
    rw [hq]; have hsym : deltaX (63504 / 10000) xa xb xl 4 4 = deltaX xa xb (63504 / 10000) 4 4 xl := by unfold deltaX; ring
    rw [hsym]; linarith
  have hxl_pos : 0 < xl := by linarith [hxl.1]
  have hdisc : (2 * xl * (51 / 10 : ℝ) - negB) ^ 2 < negB * negB - 4 * (xl * (0 - delta0)) := by nlinarith
  have hdisc_hi : negB * negB - 4 * (xl * (0 - delta0)) ≤ (2 * xl * (63504 / 10000 : ℝ) - negB) ^ 2 := by nlinarith
  have h2x_hi_pos : 0 ≤ 2 * xl * (63504 / 10000 : ℝ) - negB := by
    have : (2 * xl * (63504 / 10000 : ℝ) - negB) * (63504 / 10000 - 51 / 10) > 0 := by nlinarith
    nlinarith
  unfold edge2FlatClosed
  dsimp only [negB, delta0] at hdisc hdisc_hi h2x_hi_pos ⊢
  constructor
  · have h1' : 2 * xl * (51 / 10 : ℝ) - negB ≤ Real.sqrt (negB * negB - 4 * (xl * (0 - delta0))) := by
      by_cases hs : 0 ≤ 2 * xl * (51 / 10 : ℝ) - negB
      · have hsq := Real.sqrt_le_sqrt (le_of_lt hdisc)
        rwa [Real.sqrt_sq hs] at hsq
      · linarith [Real.sqrt_nonneg (negB * negB - 4 * (xl * (0 - delta0)))]
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]; linarith
  · have h2' : Real.sqrt (negB * negB - 4 * (xl * (0 - delta0))) ≤ 2 * xl * (63504 / 10000 : ℝ) - negB := by
      have hsq := Real.sqrt_le_sqrt hdisc_hi
      rwa [Real.sqrt_sq h2x_hi_pos] at hsq
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith

theorem flatTerm2_126_0_ge_sec (x : Fin 6 → ℝ)
    (h0' : 2 ≤ x 0 ∧ x 0 ≤ 63 / 25) (h1' : 2 ≤ x 1 ∧ x 1 ≤ 63 / 25) (h5' : 301 / 100 ≤ x 5 ∧ x 5 ≤ 3237 / 1000)
    (hdle : delta126H0Target x ≤ 0) :
    flatTerm2Target 0 0 1 5 true x ≤ yOfX (flatTerm2_126x_t11 0 4 4) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [flatTerm2_126_eq_target 0 x (by linarith)]
  unfold flatTerm2Target
  simp only [↓reduceIte, Bool.false_eq_true]
  obtain ⟨hb1, hb2⟩ := edge2FlatClosed_0_bounds_boxB h0' h1' h5' hdle
  have hsec := sqrt_ge_secant_51_63504 hb1 hb2
  have hsol_pos : 0 ≤ sol0 * (25 / 13 : ℝ) := by
    have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have harc : Real.pi / 3 < Real.arccos (1 / 3) := by
      have h1 : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
        rw [← hcos, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      rw [← h1]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    unfold sol0; linarith
  exact mul_le_mul_of_nonneg_left (by linarith) hsol_pos

/-! ## 3. Secondary Builder Specs (Linear-Term Monadic Chains) -/

theorem buildDelta126H0M_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d) :
    let r := buildDelta126H0M d; DagStep d r.1 r.2 delta126H0Target := by
  unfold buildDelta126H0M
  refine dag_step_bind (step_dRat hd (mkQR 63504 10000)) fun d1 c4 hd1 he1 hc4 => ?_
  have sD := buildDeltaOnly_spec hd1 (xs := vec6 6 7 c4 idxC4 idxC4 11)
    (fs := fun i x => vec6 (x 0 * x 0) (x 1 * x 1) (63504 / 10000 : ℝ) 4 4 (x 5 * x 5) i)
    (fun i => by
      fin_cases i
      · exact (hp.hx 0).ext he1
      · exact (hp.hx 1).ext he1
      · exact hc4.congr fun _ => qrToQ_mkQR 63504 10000 (by omega)
      · exact hp.hc4.ext he1
      · exact hp.hc4.ext he1
      · exact (hp.hx 5).ext he1)
  exact ⟨sD.1, sD.2.1, sD.2.2.1, sD.2.2.2.congr fun _ => rfl⟩

theorem buildDelta135H0M_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d) :
    let r := buildDelta135H0M d; DagStep d r.1 r.2 delta135H0Target := by
  unfold buildDelta135H0M
  refine dag_step_bind (step_dRat hd (mkQR 63504 10000)) fun d1 c4 hd1 he1 hc4 => ?_
  have sD := buildDeltaOnly_spec hd1 (xs := vec6 6 c4 8 idxC4 10 idxC4)
    (fs := fun i x => vec6 (x 0 * x 0) (63504 / 10000 : ℝ) (x 2 * x 2) 4 (x 4 * x 4) 4 i)
    (fun i => by
      fin_cases i
      · exact (hp.hx 0).ext he1
      · exact hc4.congr fun _ => qrToQ_mkQR 63504 10000 (by omega)
      · exact (hp.hx 2).ext he1
      · exact hp.hc4.ext he1
      · exact (hp.hx 4).ext he1
      · exact hp.hc4.ext he1)
  exact ⟨sD.1, sD.2.1, sD.2.2.1, sD.2.2.2.congr fun _ => rfl⟩

theorem buildMuYM_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d) (cConst : OxI.QR) (ib ic : Fin 6) :
    let r := buildMuYM cConst ib.val ic.val d
    DagStep d r.1 r.2 (fun x => (qrToQ cConst : ℝ) - (1 / 100 : ℝ) * (x ib + x ic)) := by
  unfold buildMuYM
  refine dag_step_bind (step_dRat hd cConst) fun d1 c0 hd1 he1 hc0 => ?_
  refine dag_step_bind (step_dRat hd1 (mkQR 1 100)) fun d2 c1 hd2 he2 hc1 => ?_
  have e12 := he1.trans he2
  refine dag_step_bind (step_dAdd hd2 ((hp.hy ib).ext e12) ((hp.hy ic).ext e12)) fun d3 s hd3 he3 hs => ?_
  refine dag_step_bind (step_dMul hd3 (hc1.ext he3) hs) fun d4 p hd4 he4 hp' => ?_
  have s4 := step_dSub hd4 (hc0.ext (he2.trans (he3.trans he4))) hp'
  exact ⟨s4.1, s4.2.1, s4.2.2.1, s4.2.2.2.congr fun _ => by rw [qrToQ_mkQR 1 100 (by omega)]; push_cast; ring⟩

theorem buildMud126_2M_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d) :
    let r := buildMud126_2M d; DagStep d r.1 r.2 mud126_2Target := by
  unfold buildMud126_2M
  have sD := buildDeltaOnly_spec hd (xs := vec6 6 7 idxC4 idxC4 idxC4 11)
    (fs := fun i x => vec6 (x 0 * x 0) (x 1 * x 1) 4 4 4 (x 5 * x 5) i)
    (fun i => by fin_cases i; exact hp.hx 0; exact hp.hx 1; exact hp.hc4; exact hp.hc4; exact hp.hc4; exact hp.hx 5)
  refine dag_step_bind sD fun d1 dN hd1 he1 hD => ?_
  refine dag_step_bind (step_dSqrt hd1 hD) fun d2 sd hd2 he2 hsd => ?_
  refine dag_step_bind (buildMuYM_spec hd2 (hp.ext (he1.trans he2)) (mkQR 247 2500) 0 1) fun d3 mu hd3 he3 hmu => ?_
  have sP := step_dMul hd3 hmu (hsd.ext he3)
  exact ⟨sP.1, sP.2.1, sP.2.2.1, sP.2.2.2.congr fun _ => by rw [qrToQ_mkQR 247 2500 (by omega)]; unfold mud126_2Target; dsimp only [vec6]; push_cast; ring⟩

theorem buildMud135_2M_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d) :
    let r := buildMud135_2M d; DagStep d r.1 r.2 mud135_2Target := by
  unfold buildMud135_2M
  have sD := buildDeltaOnly_spec hd (xs := vec6 6 idxC4 8 idxC4 10 idxC4)
    (fs := fun i x => vec6 (x 0 * x 0) 4 (x 2 * x 2) 4 (x 4 * x 4) 4 i)
    (fun i => by fin_cases i; exact hp.hx 0; exact hp.hc4; exact hp.hx 2; exact hp.hc4; exact hp.hx 4; exact hp.hc4)
  refine dag_step_bind sD fun d1 dN hd1 he1 hD => ?_
  refine dag_step_bind (step_dSqrt hd1 hD) fun d2 sd hd2 he2 hsd => ?_
  refine dag_step_bind (buildMuYM_spec hd2 (hp.ext (he1.trans he2)) (mkQR 247 2500) 0 2) fun d3 mu hd3 he3 hmu => ?_
  have sP := step_dMul hd3 hmu (hsd.ext he3)
  exact ⟨sP.1, sP.2.1, sP.2.2.1, sP.2.2.2.congr fun _ => by rw [qrToQ_mkQR 247 2500 (by omega)]; unfold mud135_2Target; dsimp only [vec6]; push_cast; ring⟩

theorem buildMud126_2h0SecM_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d) :
    let r := buildMud126_2h0SecM d; DagStep d r.1 r.2 mud126_2h0SecTarget := by
  unfold buildMud126_2h0SecM
  refine dag_step_bind (buildDelta126H0M_spec hd hp) fun d1 nD hd1 he1 hD => ?_
  refine dag_step_bind (step_dRat hd1 (mkQR 20 1)) fun d2 c20 hd2 he2 hc20 => ?_
  refine dag_step_bind (step_dSub hd2 (hD.ext he2) hc20) fun d3 dm hd3 he3 hdm => ?_
  refine dag_step_bind (step_dRat hd3 (mkQR 97 2000)) fun d4 cSl hd4 he4 hcSl => ?_
  refine dag_step_bind (step_dMul hd4 hcSl (hdm.ext he4)) fun d5 pr hd5 he5 hpr => ?_
  refine dag_step_bind (step_dRat hd5 (mkQR 447 100)) fun d6 c447 hd6 he6 hc447 => ?_
  refine dag_step_bind (step_dAdd hd6 hc447 (hpr.ext he6)) fun d7 sLb hd7 he7 hsLb => ?_
  have e7 := he1.trans (he2.trans (he3.trans (he4.trans (he5.trans (he6.trans he7)))))
  refine dag_step_bind (buildMuYM_spec hd7 (hp.ext e7) (mkQR 39 625) 0 1) fun d8 mu hd8 he8 hmu => ?_
  have sOut := step_dMul hd8 hmu (hsLb.ext he8)
  exact ⟨sOut.1, sOut.2.1, sOut.2.2.1, sOut.2.2.2.congr fun _ => by
    rw [qrToQ_mkQR 20 1 (by omega), qrToQ_mkQR 97 2000 (by omega), qrToQ_mkQR 447 100 (by omega), qrToQ_mkQR 39 625 (by omega)]
    unfold mud126_2h0SecTarget; norm_num⟩

theorem buildMud135_2h0SecM_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d) :
    let r := buildMud135_2h0SecM d; DagStep d r.1 r.2 mud135_2h0SecTarget := by
  unfold buildMud135_2h0SecM
  refine dag_step_bind (buildDelta135H0M_spec hd hp) fun d1 nD hd1 he1 hD => ?_
  refine dag_step_bind (step_dRat hd1 (mkQR 20 1)) fun d2 c20 hd2 he2 hc20 => ?_
  refine dag_step_bind (step_dSub hd2 (hD.ext he2) hc20) fun d3 dm hd3 he3 hdm => ?_
  refine dag_step_bind (step_dRat hd3 (mkQR 97 2000)) fun d4 cSl hd4 he4 hcSl => ?_
  refine dag_step_bind (step_dMul hd4 hcSl (hdm.ext he4)) fun d5 pr hd5 he5 hpr => ?_
  refine dag_step_bind (step_dRat hd5 (mkQR 447 100)) fun d6 c447 hd6 he6 hc447 => ?_
  refine dag_step_bind (step_dAdd hd6 hc447 (hpr.ext he6)) fun d7 sLb hd7 he7 hsLb => ?_
  have e7 := he1.trans (he2.trans (he3.trans (he4.trans (he5.trans (he6.trans he7)))))
  refine dag_step_bind (buildMuYM_spec hd7 (hp.ext e7) (mkQR 39 625) 0 2) fun d8 mu hd8 he8 hmu => ?_
  have sOut := step_dMul hd8 hmu (hsLb.ext he8)
  exact ⟨sOut.1, sOut.2.1, sOut.2.2.1, sOut.2.2.2.congr fun _ => by
    rw [qrToQ_mkQR 20 1 (by omega), qrToQ_mkQR 97 2000 (by omega), qrToQ_mkQR 447 100 (by omega), qrToQ_mkQR 39 625 (by omega)]
    unfold mud135_2h0SecTarget; norm_num⟩

theorem buildFlatTerm2M_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d)
    (dVal : OxI.QR) (ia ib il : Fin 6) (secantY1 : Bool) :
    let r := buildFlatTerm2M dVal (6 + ia.val) (6 + ib.val) (6 + il.val) secantY1 d
    DagStep d r.1 r.2 (flatTerm2Target (qrToQ dVal : ℝ) ia ib il secantY1) := by
  unfold buildFlatTerm2M
  refine dag_step_bind (step_dRat hd (mkQR 8 1)) fun d1 c8 hd1 he1 hc8 => ?_
  refine dag_step_bind (step_dRat hd1 (mkQR 16 1)) fun d2 c16 hd2 he2 hc16 => ?_
  have hp2 := hp.ext (he1.trans he2)
  refine dag_step_bind (step_dAdd hd2 (hp2.hx ia) (hp2.hx ib)) fun d3 sab hd3 he3 hsab => ?_
  refine dag_step_bind (step_dSub hd3 hsab ((hp2.hx il).ext he3)) fun d4 sabl hd4 he4 hsabl => ?_
  have e4 := he3.trans he4
  refine dag_step_bind (step_dAdd hd4 hsabl (hc8.ext (he2.trans e4))) fun d5 sabl8 hd5 he5 hsabl8 => ?_
  have e5 := e4.trans he5
  refine dag_step_bind (step_dMul hd5 ((hp2.hx il).ext e5) hsabl8) fun d6 negB hd6 he6 hnegB => ?_
  have e6 := e5.trans he6; have hp6 := hp2.ext e6
  refine dag_step_bind (step_dAdd hd6 (hp6.hx ib) (hp6.hx il)) fun d7 sbl hd7 he7 hsbl => ?_
  refine dag_step_bind (step_dSub hd7 hsbl ((hp6.hx ia).ext he7)) fun d8 dd1 hd8 he8 hdd1 => ?_
  have e8 := he7.trans he8
  refine dag_step_bind (step_dMul hd8 ((hp6.hx ia).ext e8) hdd1) fun d9 p1 hd9 he9 hp1 => ?_
  have e9 := e8.trans he9
  refine dag_step_bind (step_dMul hd9 (hp6.hc4.ext e9) hp1) fun d10 ta hd10 he10 hta => ?_
  have e10 := e9.trans he10; have hp10 := hp6.ext e10
  refine dag_step_bind (step_dAdd hd10 (hp10.hx ia) (hp10.hx il)) fun d11 sal hd11 he11 hsal => ?_
  refine dag_step_bind (step_dSub hd11 hsal ((hp10.hx ib).ext he11)) fun d12 dd2 hd12 he12 hdd2 => ?_
  have e12 := he11.trans he12
  refine dag_step_bind (step_dMul hd12 ((hp10.hx ib).ext e12) hdd2) fun d13 p2 hd13 he13 hp2' => ?_
  have e13 := e12.trans he13
  refine dag_step_bind (step_dMul hd13 (hp10.hc4.ext e13) hp2') fun d14 tb hd14 he14 htb => ?_
  have e14 := e13.trans he14; have hp14 := hp10.ext e14
  refine dag_step_bind (step_dMul hd14 (hp14.hx ia) (hp14.hx ib)) fun d15 pab hd15 he15 hpab => ?_
  refine dag_step_bind (step_dMul hd15 hpab ((hp14.hx il).ext he15)) fun d16 tab hd16 he16 htab => ?_
  have e16 := he15.trans he16
  refine dag_step_bind (step_dMul hd16 (hc16.ext (e6.trans (e10.trans (e14.trans e16)))) ((hp14.hx il).ext e16)) fun d17 t16 hd17 he17 ht16 => ?_
  have e17 := e16.trans he17
  refine dag_step_bind (step_dAdd hd17 (hta.ext (e14.trans e17)) (htb.ext e17)) fun d18 tabSum hd18 he18 htabSum => ?_
  refine dag_step_bind (step_dAdd hd18 (htab.ext (he17.trans he18)) (ht16.ext he18)) fun d19 tneg hd19 he19 htneg => ?_
  refine dag_step_bind (step_dSub hd19 (htabSum.ext he19) htneg) fun d20 delta0 hd20 he20 hdelta0 => ?_
  refine dag_step_bind (step_dRat hd20 dVal) fun d21 cd hd21 he21 hcd => ?_
  refine dag_step_bind (step_dSub hd21 hcd (hdelta0.ext he21)) fun d22 cNode hd22 he22 hcNode => ?_
  have eCn := e10.trans (e14.trans (e17.trans (he18.trans (he19.trans (he20.trans (he21.trans he22))))))
  have hnegB22 := hnegB.ext eCn
  have hp22 := hp6.ext eCn
  refine dag_step_bind (step_dMul hd22 hnegB22 hnegB22) fun d23 nb2 hd23 he23 hnb2 => ?_
  refine dag_step_bind (step_dMul hd23 ((hp22.hx il).ext he23) (hcNode.ext he23)) fun d24 lc hd24 he24 hlc => ?_
  have e24 := he23.trans he24
  refine dag_step_bind (step_dMul hd24 (hp22.hc4.ext e24) hlc) fun d25 c4lc hd25 he25 hc4lc => ?_
  refine dag_step_bind (step_dSub hd25 (hnb2.ext (he24.trans he25)) hc4lc) fun d26 disc hd26 he26 hdisc => ?_
  refine dag_step_bind (step_dSqrt hd26 hdisc) fun d27 sDisc hd27 he27 hsDisc => ?_
  have e27 := e24.trans (he25.trans (he26.trans he27))
  refine dag_step_bind (step_dAdd hd27 (hnegB22.ext e27) hsDisc) fun d28 num hd28 he28 hnum => ?_
  have e28 := e27.trans he28
  refine dag_step_bind (step_dMul hd28 (hp22.hc2.ext e28) ((hp22.hx il).ext e28)) fun d29 den hd29 he29 hden => ?_
  refine dag_step_bind (step_dInv hd29 hden) fun d30 invDen hd30 he30 hinvDen => ?_
  refine dag_step_bind (step_dMul hd30 (hnum.ext (he29.trans he30)) hinvDen) fun d31 x1 hd31 he31 hx1 => ?_
  have e31 := e28.trans (he29.trans (he30.trans he31))
  have hp31 := hp22.ext e31
  have hx1_eq : NodeEq d31 x1 (fun x => edge2FlatClosed (qrToQ dVal : ℝ) (x ia * x ia) (x ib * x ib) (x il * x il)) :=
    hx1.congr fun x => by
      rw [qrToQ_mkQR 8 1 (by omega), qrToQ_mkQR 16 1 (by omega)]; unfold edge2FlatClosed
      push_cast; norm_num
      left; congr 1; ring
  have hFinish : ∀ (d32 : DagB) (dy : Nat) (fDy : (Fin 6 → ℝ) → ℝ),
      DagOK d32 → DagExt d31 d32 → NodeEq d32 dy fDy →
      let r := (do let c25_13 ← dRat (mkQR 25 13); let scale ← dMul idxSol0 c25_13; dMul scale dy) d32
      DagStep d32 r.1 r.2 (fun x => (sol0 * (25 / 13 : ℝ)) * fDy x) := by
    intro d32 dy fDy hd32 he32 hdy
    refine dag_step_bind (step_dRat hd32 (mkQR 25 13)) fun d33 c25 hd33 he33 hc25 => ?_
    refine dag_step_bind (step_dMul hd33 (hp31.hsol0.ext (he32.trans he33)) hc25) fun d34 sc hd34 he34 hsc => ?_
    have sOut := step_dMul hd34 hsc (hdy.ext (he33.trans he34))
    exact ⟨sOut.1, sOut.2.1, sOut.2.2.1, sOut.2.2.2.congr fun _ => by
      rw [qrToQ_mkQR 25 13 (by omega)]; push_cast; ring⟩
  cases secantY1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine dag_step_bind (step_dSqrt hd31 hx1_eq) fun dA y1 hdA heA hy1 => ?_
    refine dag_step_bind (step_dRat hdA (mkQR 63 25)) fun dB c63 hdB heB hc63 => ?_
    refine dag_step_bind (step_dSub hdB (hy1.ext heB) hc63) fun dC dy hdC heC hdy => ?_
    have hdy' : NodeEq dC dy (fun x => Real.sqrt (edge2FlatClosed (qrToQ dVal : ℝ) (x ia * x ia) (x ib * x ib) (x il * x il)) - 63 / 25) :=
      hdy.congr fun _ => by rw [qrToQ_mkQR 63 25 (by omega)]; push_cast; ring
    have hf := hFinish dC dy _ hdC (heA.trans (heB.trans heC)) hdy'
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.congr fun _ => by unfold flatTerm2Target; simp only [Bool.false_eq_true, ↓reduceIte]⟩
  · simp only [↓reduceIte]
    refine dag_step_bind (step_dRat hd31 (mkQR 21 100)) fun dA cQ hdA heA hcQ => ?_
    refine dag_step_bind (step_dRat hdA (mkQR 63504 10000)) fun dB c6 hdB heB hc6 => ?_
    refine dag_step_bind (step_dSub hdB (hx1_eq.ext (heA.trans heB)) hc6) fun dC dx hdC heC hdx => ?_
    refine dag_step_bind (step_dMul hdC (hcQ.ext (heB.trans heC)) hdx) fun dD dy hdD heD hdy => ?_
    have hdy' : NodeEq dD dy (fun x => (21 / 100 : ℝ) * (edge2FlatClosed (qrToQ dVal : ℝ) (x ia * x ia) (x ib * x ib) (x il * x il) - 63504 / 10000)) :=
      hdy.congr fun _ => by rw [qrToQ_mkQR 21 100 (by omega), qrToQ_mkQR 63504 10000 (by omega)]; push_cast; ring
    have hf := hFinish dD dy _ hdD (heA.trans (heB.trans (heC.trans heD))) hdy'
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.congr fun _ => by unfold flatTerm2Target; simp only [↓reduceIte]⟩

theorem buildLin135M_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d) :
    let r := buildLin135M d; DagStep d r.1 r.2 lin135Target := by
  unfold buildLin135M
  refine dag_step_bind (step_dRat hd (mkQR 17433 62500)) fun d1 c0 hd1 he1 hc0 => ?_
  refine dag_step_bind (step_dRat hd1 (mkQR 447 10000)) fun d2 c1 hd2 he2 hc1 => ?_
  have e12 := he1.trans he2
  refine dag_step_bind (step_dAdd hd2 ((hp.hy 0).ext e12) ((hp.hy 2).ext e12)) fun d3 s hd3 he3 hs => ?_
  refine dag_step_bind (step_dMul hd3 (hc1.ext he3) hs) fun d4 p hd4 he4 hp' => ?_
  have s4 := step_dSub hd4 (hc0.ext (he2.trans (he3.trans he4))) hp'
  exact ⟨s4.1, s4.2.1, s4.2.2.1, s4.2.2.2.congr fun _ => by
    rw [qrToQ_mkQR 17433 62500 (by omega), qrToQ_mkQR 447 10000 (by omega)]; unfold lin135Target; push_cast; ring⟩

end Kepler.Nli.Masters
