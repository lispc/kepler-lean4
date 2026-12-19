/-
Kepler.Text.Tame.Tight.Pent2BClose — Replaces `ineq93` (`7931207804`) + `ineq75`
(`181212899 1`) inside `pent_base_of_2B` using 4 coarse-margin joint
`taum + a_k * dih1` certificates from `Pent2BCert` (via existing `Flat56Bridge`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Graphs.StaticPeel.Tight.Pent2BCert
public import Kepler.Nli.Certs.LpCompact.CloseW1Tagged

@[expose] public section

set_option autoImplicit false

namespace Kepler.Text.Tame.Tight.Pent2BClose

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.CloseW1
open Kepler.Text.Tame.Tight.Pent2BCert

private theorem s8_le_hi : sqrt8 ≤ (2828427124747 / 1000000000000 : ℝ) := by
  unfold sqrt8; rw [Real.sqrt_le_left (by norm_num)]; norm_num

private theorem s8_ge_252 : (63 / 25 : ℝ) ≤ sqrt8 := by
  unfold sqrt8; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

private theorem quad_concave_pos {a b c l u x : ℝ} (ha : a ≤ 0) (hl : l ≤ x) (hu : x ≤ u)
    (h1 : 0 < a * l ^ 2 + b * l + c) (h2 : 0 < a * u ^ 2 + b * u + c) :
    0 < a * x ^ 2 + b * x + c := by
  by_cases hlu : l = u
  · subst hlu; have hx : x = l := le_antisymm hu hl; subst hx; exact h1
  · have hpos : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (le_trans hl hu) hlu)
    have h1' : 0 ≤ u - x := sub_nonneg.mpr hu
    have h2' : 0 ≤ x - l := sub_nonneg.mpr hl
    have hid : (u - l) * (a * x ^ 2 + b * x + c) =
        (u - x) * (a * l ^ 2 + b * l + c) + (x - l) * (a * u ^ 2 + b * u + c) +
        (-a) * (u - l) * (u - x) * (x - l) := by ring
    have hterm1 : 0 < (u - x) * (a * l ^ 2 + b * l + c) + (x - l) * (a * u ^ 2 + b * u + c) := by
      rcases eq_or_lt_of_le h1' with hux | hux
      · have hxl : 0 < x - l := by linarith
        nlinarith
      · nlinarith [mul_nonneg h2' (le_of_lt h2)]
    have hterm2 : 0 ≤ (-a) * (u - l) * (u - x) * (x - l) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hpos)) h1') h2'
    nlinarith

private def deltaXInt2B (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

private def chk64Corners2B : Bool :=
  let s := ([40000, 63504] : List Int)
  let d := ([63504, 80001] : List Int)
  s.all fun x1 => s.all fun x2 => s.all fun x3 =>
    d.all fun x4 => d.all fun x5 => s.all fun x6 =>
      decide (0 < deltaXInt2B x1 x2 x3 x4 x5 x6)

private theorem chk64Corners2B_true : chk64Corners2B = true := by decide

private theorem deltaX_pos_2B_box {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (h4 : 6.3504 ≤ x4 ∧ x4 ≤ 8.0001) (h5 : 6.3504 ≤ x5 ∧ x5 ≤ 8.0001) (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hall : ∀ a ∈ ([40000, 63504] : List Int), ∀ b ∈ ([40000, 63504] : List Int),
      ∀ c ∈ ([40000, 63504] : List Int), ∀ d ∈ ([63504, 80001] : List Int),
      ∀ e ∈ ([63504, 80001] : List Int), ∀ f ∈ ([40000, 63504] : List Int),
      0 < deltaXInt2B a b c d e f := by
    simpa [chk64Corners2B, List.all_eq_true, decide_eq_true_eq] using chk64Corners2B_true
  have hcor : ∀ a ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ b ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ d ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ),
      ∀ e ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ), ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      0 < deltaX a b c d e f := by
    have hs4 : (4 : ℝ) = ((40000 : Int) : ℝ) / 10000 := by norm_num
    have hs6 : (6.3504 : ℝ) = ((63504 : Int) : ℝ) / 10000 := by norm_num
    have hs8 : (8.0001 : ℝ) = ((80001 : Int) : ℝ) / 10000 := by norm_num
    have hcast : ∀ a b c d e f : Int, 0 < deltaXInt2B a b c d e f →
        0 < deltaX ((a : ℝ) / 10000) ((b : ℝ) / 10000) ((c : ℝ) / 10000)
          ((d : ℝ) / 10000) ((e : ℝ) / 10000) ((f : ℝ) / 10000) := by
      intro a b c d e f hpos
      have hid : deltaX ((a : ℝ) / 10000) ((b : ℝ) / 10000) ((c : ℝ) / 10000)
          ((d : ℝ) / 10000) ((e : ℝ) / 10000) ((f : ℝ) / 10000) =
          ((deltaXInt2B a b c d e f : Int) : ℝ) / 10000 ^ 3 := by
        unfold deltaX deltaXInt2B; push_cast; ring
      rw [hid]; exact div_pos (Int.cast_pos.mpr hpos) (by positivity)
    rintro a (rfl | rfl) b (rfl | rfl) c (rfl | rfl) d (rfl | rfl) e (rfl | rfl) f (rfl | rfl) <;>
      simp only [hs4, hs6, hs8] <;>
      exact hcast _ _ _ _ _ _ (hall _ (by simp) _ (by simp) _ (by simp) _ (by simp) _ (by simp) _ (by simp))
  have s1 : ∀ b ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      ∀ d ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ), ∀ e ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ),
      ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX x1 b c d e f := by
    intro b hb c hc d hd e he f hf
    have hd_pos : 0 ≤ d := by rcases hd with rfl | rfl <;> norm_num
    have hq : ∀ z, deltaX z b c d e f = (-d) * z ^ 2 +
        (d * (b + c - d + e + f) + b * e + c * f - c * e - b * f) * z +
        (b * e * (-b + c + d - e + f) + c * f * (b - c + d + e - f) - b * c * d - d * e * f) :=
      fun z => by unfold deltaX; ring
    rw [hq x1]; exact quad_concave_pos (by linarith) h1.1 h1.2
      (by rw [← hq]; exact hcor 4 (Or.inl rfl) b hb c hc d hd e he f hf)
      (by rw [← hq]; exact hcor 6.3504 (Or.inr rfl) b hb c hc d hd e he f hf)
  have s2 : ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ d ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ),
      ∀ e ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ), ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      0 < deltaX x1 x2 c d e f := by
    intro c hc d hd e he f hf
    have he_pos : 0 ≤ e := by rcases he with rfl | rfl <;> norm_num
    have hq : ∀ z, deltaX x1 z c d e f = (-e) * z ^ 2 +
        (x1 * d + e * (x1 + c + d - e + f) + c * f - c * d - x1 * f) * z +
        (x1 * d * (-x1 + c - d + e + f) + c * f * (x1 - c + d + e - f) - x1 * c * e - d * e * f) :=
      fun z => by unfold deltaX; ring
    rw [hq x2]; exact quad_concave_pos (by linarith) h2.1 h2.2
      (by rw [← hq]; exact s1 4 (Or.inl rfl) c hc d hd e he f hf)
      (by rw [← hq]; exact s1 6.3504 (Or.inr rfl) c hc d hd e he f hf)
  have s3 : ∀ d ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ), ∀ e ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ),
      ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX x1 x2 x3 d e f := by
    intro d hd e he f hf
    have hf_pos : 0 ≤ f := by rcases hf with rfl | rfl <;> norm_num
    have hq : ∀ z, deltaX x1 x2 z d e f = (-f) * z ^ 2 +
        (x1 * d + x2 * e + f * (x1 + x2 + d + e - f) - x2 * d - x1 * e) * z +
        (x1 * d * (-x1 + x2 - d + e + f) + x2 * e * (x1 - x2 + d - e + f) - x1 * x2 * f - d * e * f) :=
      fun z => by unfold deltaX; ring
    rw [hq x3]; exact quad_concave_pos (by linarith) h3.1 h3.2
      (by rw [← hq]; exact s2 4 (Or.inl rfl) d hd e he f hf)
      (by rw [← hq]; exact s2 6.3504 (Or.inr rfl) d hd e he f hf)
  have s4 : ∀ e ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ), ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      0 < deltaX x1 x2 x3 x4 e f := by
    intro e he f hf
    have hq : ∀ z, deltaX x1 x2 x3 z e f = (-x1) * z ^ 2 +
        (x1 * (-x1 + x2 + x3 + e + f) + x2 * e + x3 * f - x2 * x3 - e * f) * z +
        (x2 * e * (x1 - x2 + x3 - e + f) + x3 * f * (x1 + x2 - x3 + e - f) - x1 * x3 * e - x1 * x2 * f) :=
      fun z => by unfold deltaX; ring
    rw [hq x4]; exact quad_concave_pos (by linarith) h4.1 h4.2
      (by rw [← hq]; exact s3 6.3504 (Or.inl rfl) e he f hf)
      (by rw [← hq]; exact s3 8.0001 (Or.inr rfl) e he f hf)
  have s5 : ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX x1 x2 x3 x4 x5 f := by
    intro f hf
    have hq : ∀ z, deltaX x1 x2 x3 x4 z f = (-x2) * z ^ 2 +
        (x1 * x4 + x2 * (x1 - x2 + x3 + x4 + f) + x3 * f - x1 * x3 - x4 * f) * z +
        (x1 * x4 * (-x1 + x2 + x3 - x4 + f) + x3 * f * (x1 + x2 - x3 + x4 - f) - x2 * x3 * x4 - x1 * x2 * f) :=
      fun z => by unfold deltaX; ring
    rw [hq x5]; exact quad_concave_pos (by linarith) h5.1 h5.2
      (by rw [← hq]; exact s4 6.3504 (Or.inl rfl) f hf)
      (by rw [← hq]; exact s4 8.0001 (Or.inr rfl) f hf)
  have hq : ∀ z, deltaX x1 x2 x3 x4 x5 z = (-x3) * z ^ 2 +
      (x1 * x4 + x2 * x5 + x3 * (x1 + x2 - x3 + x4 + x5) - x1 * x2 - x4 * x5) * z +
      (x1 * x4 * (-x1 + x2 + x3 - x4 + x5) + x2 * x5 * (x1 - x2 + x3 + x4 - x5) - x2 * x3 * x4 - x1 * x3 * x5) :=
    fun z => by unfold deltaX; ring
  rw [hq x6]; exact quad_concave_pos (by linarith) h6.1 h6.2
    (by rw [← hq]; exact s5 4 (Or.inl rfl))
    (by rw [← hq]; exact s5 6.3504 (Or.inr rfl))

private theorem upsX_pos_tri_2B {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < a + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by unfold upsX; ring
  rw [hfac]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private theorem geom_of_2B {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) :
    0 < deltaY y0 y1 y2 y3 y4 y5 ∧
    0 < upsX (y0 * y0) (y1 * y1) (y5 * y5) ∧
    0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) ∧
    0 < upsX (y0 * y0) (y2 * y2) (y4 * y4) ∧
    0 < twoEulerAY y0 y1 y2 y3 y4 y5 := by
  have hd : 0 < deltaY y0 y1 y2 y3 y4 y5 := by
    unfold deltaY
    exact deltaX_pos_2B_box ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
  have hu1 : 0 < upsX (y0 * y0) (y1 * y1) (y5 * y5) :=
    upsX_pos_tri_2B (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hu2 : 0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) :=
    upsX_pos_tri_2B (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hu3 : 0 < upsX (y0 * y0) (y2 * y2) (y4 * y4) :=
    upsX_pos_tri_2B (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hea : 0 < twoEulerAY y0 y1 y2 y3 y4 y5 := by
    unfold twoEulerAY
    have h3s : y3 * y3 ≤ 8.0001 := by nlinarith
    have h4s : y4 * y4 ≤ 8.0001 := by nlinarith
    have h5s : y5 * y5 ≤ 6.3504 := by nlinarith
    have h0s : 4 ≤ y0 * y0 := by nlinarith
    have h1s : 4 ≤ y1 * y1 := by nlinarith
    have h2s : 4 ≤ y2 * y2 := by nlinarith
    have hp0 : -(y0 * (1 / 1000)) ≤ y0 * (y1 * y1 + y2 * y2 - y3 * y3) := by nlinarith
    have hp1 : -(y1 * (1 / 1000)) ≤ y1 * (y0 * y0 + y2 * y2 - y4 * y4) := by nlinarith
    have hp2 : 0 ≤ y2 * (y0 * y0 + y1 * y1 - y5 * y5) := mul_nonneg (by linarith) (by linarith)
    have h01p : 4 ≤ y0 * y1 := by nlinarith
    have hprod : 16 ≤ 2 * y0 * y1 * y2 := by nlinarith
    linarith
  exact ⟨hd, hu1, hu2, hu3, hea⟩

private theorem box_mem_2B {b : CBox6} (x : Fin 6 → ℝ) (hx : (tBox b).mem x)
    (hb : (b = boxFull ∨ b = boxPin3 ∨ b = boxPin35 ∨ b = boxPin345)) :
    (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
    (63 / 25 ≤ x 3 ∧ x 3 ≤ 2828427124747 / 1000000000000) ∧
    (63 / 25 ≤ x 4 ∧ x 4 ≤ 2828427124747 / 1000000000000) ∧
    (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := by
  have hi := fun i : Fin 6 => hx i
  rcases hb with rfl | rfl | rfl | rfl <;>
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hi 0; dsimp [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; exact this
    · have := hi 1; dsimp [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; exact this
    · have := hi 2; dsimp [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; exact this
    · have := hi 3; dsimp [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; constructor <;> linarith
    · have := hi 4; dsimp [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; constructor <;> linarith
    · have := hi 5; dsimp [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; constructor <;> linarith

private theorem pin_y3 {aDih : QR} {aR : ℝ} (haR : (qrToQ aDih : ℝ) = aR)
    {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25)
    {t : LpTreeL2Plus} (hchk : checkLpTreeFlat56 [mkCleanDerivAdapter 0 false aDih] none [] boxFull t = true) :
    taum y0 y1 y2 (63 / 25) y4 y5 + aR * dihY y0 y1 y2 (63 / 25) y4 y5 ≤
      taum y0 y1 y2 y3 y4 y5 + aR * dihY y0 y1 y2 y3 y4 y5 := by
  have hpos := cleanDeriv_pos_of_treeOK 0 false aDih none boxFull [] t
    (fun x hx i => by
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := box_mem_2B x hx (Or.inl rfl)
      match i with
      | ⟨0, _⟩ => change 0 < x 0; linarith [b0.1] | ⟨1, _⟩ => change 0 < x 1; linarith [b1.1]
      | ⟨2, _⟩ => change 0 < x 2; linarith [b2.1] | ⟨3, _⟩ => change 0 < x 3; linarith [b3.1]
      | ⟨4, _⟩ => change 0 < x 4; linarith [b4.1] | ⟨5, _⟩ => change 0 < x 5; linarith [b5.1]) hchk
  have hmono : MonotoneOn (fun c => taum y0 y1 y2 c y4 y5 + aR * dihY y0 y1 y2 c y4 y5)
      (Set.Icc (63 / 25) (2828427124747 / 1000000000000)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => (taumCombo_hasDerivAt_y4_M aR y0 y1 y2 c y4 y5 (by linarith) (by linarith) (by linarith) (by linarith [hc.1])
        (geom_of_2B h0 h1 h2 hc h4 h5).1 (geom_of_2B h0 h1 h2 hc h4 h5).2.2.1).continuousAt.continuousWithinAt)
      (fun c hc => (taumCombo_hasDerivAt_y4_M aR y0 y1 y2 c y4 y5 (by linarith) (by linarith) (by linarith) (by linarith [(interior_subset hc).1])
        (geom_of_2B h0 h1 h2 (interior_subset hc) h4 h5).1 (geom_of_2B h0 h1 h2 (interior_subset hc) h4 h5).2.2.1).differentiableAt.differentiableWithinAt)
      (fun c hc => ?_)
    have hcI := interior_subset hc
    obtain ⟨hd, _, hu2, _, _⟩ := geom_of_2B h0 h1 h2 hcI h4 h5
    rw [(taumCombo_hasDerivAt_y4_M aR y0 y1 y2 c y4 y5 (by linarith) (by linarith) (by linarith) (by linarith [hcI.1]) hd hu2).deriv]
    have hmem : (tBox boxFull).mem (vec6 y0 y1 y2 c y4 y5) := fun i => by
      fin_cases i <;> (dsimp [boxFull, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
        first | exact h0 | exact h1 | exact h2 | exact hcI | exact h4 | exact h5
    have hnp := hpos (vec6 y0 y1 y2 c y4 y5) hmem (by simp) trivial
    simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, haR, vec6] at hnp
    dsimp only [Fin.val_zero] at hnp
    have hy0p : 0 < y0 := by linarith
    have hy1p : 0 < y1 := by linarith
    have hy2p : 0 < y2 := by linarith
    rw [num1_eq_32_mPolyCore (rho y0 + aR) (rho y1) (rho y2) y0 y1 y2 c y4 y5 (ne_of_gt hy0p) (ne_of_gt hy1p) (ne_of_gt hy2p)] at hnp
    have hden_n : 0 < y0 * (y1 * y1 * y1) * (y2 * y2 * y2) := by positivity
    have hM : 0 < mPolyCore (rho y0 + aR) (rho y1) (rho y2) y0 y1 y2 c y4 y5 := by
      have h1' : 0 < 32 * mPolyCore (rho y0 + aR) (rho y1) (rho y2) y0 y1 y2 c y4 y5 :=
        (div_pos_iff_of_pos_right hden_n).mp hnp
      linarith
    have hsd : 0 < Real.sqrt (deltaY y0 y1 y2 c y4 y5) := Real.sqrt_pos.mpr hd
    have hcpos : 0 < c := by linarith [hcI.1]
    exact le_of_lt (by positivity)
  exact hmono ⟨le_rfl, by norm_num⟩ h3 h3.1

private theorem taumCombo_hasDerivAt_y5_M (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    HasDerivAt (fun q => taum y1 y2 y3 y4 q y6 + a * dihY y1 y2 y3 y4 q y6)
      (y5 * mPolyCore (rho y2) (rho y3) (rho y1 + a) y2 y3 y1 y5 y6 y4 /
        (y3 * y1 * upsX (y3 * y3) (y1 * y1) (y5 * y5) * Real.sqrt (deltaY y2 y3 y1 y5 y6 y4))) y5 := by
  have hbase := taumCombo_hasDerivAt_y5 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy5 hd hu5
  refine hbase.congr_deriv ?_
  have hnum := num1_eq_32_mPolyCore (rho y2) (rho y3) (rho y1 + a) y2 y3 y1 y5 y6 y4
    (ne_of_gt hy2) (ne_of_gt hy3) (ne_of_gt hy1)
  have hu5' : upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) := by unfold upsX; ring
  have hd' : deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have hx1 : xrr y1 y3 y5 = xrr y3 y1 y5 := by unfold xrr; ring
  have hx2 : xrr y1 y2 y6 = xrr y2 y1 y6 := by unfold xrr; ring
  have hxrr_u : xrr y3 y1 y5 * (16 - xrr y3 y1 y5) =
      16 * upsX (y3 * y3) (y1 * y1) (y5 * y5) / ((y3 * y3) * (y1 * y1)) := by
    unfold xrr upsX; field_simp [ne_of_gt hy1, ne_of_gt hy3]; ring
  have hdx : deltaX 4 4 4 (xrr y3 y1 y5) (xrr y2 y1 y6) (xrr y2 y3 y4) =
      (8 / (y2 * y3 * y1)) ^ 2 * deltaY y2 y3 y1 y5 y6 y4 := by
    rw [delta_x_xrr_p22 y2 y3 y1 y5 y6 y4 (ne_of_gt hy2) (ne_of_gt hy3) (ne_of_gt hy1)]
    field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hy3]; ring
  have hsd : Real.sqrt (deltaX 4 4 4 (xrr y3 y1 y5) (xrr y2 y1 y6) (xrr y2 y3 y4)) =
      (8 / (y2 * y3 * y1)) * Real.sqrt (deltaY y2 y3 y1 y5 y6 y4) := by
    rw [hdx, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsD : Real.sqrt (deltaY y2 y3 y1 y5 y6 y4) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by rwa [hd']))
  have hu5ne : upsX (y3 * y3) (y1 * y1) (y5 * y5) ≠ 0 := ne_of_gt (by rwa [hu5'])
  rw [hx1, hx2, hnum, mul_assoc (2 : ℝ) (xrr y3 y1 y5) (16 - xrr y3 y1 y5), hxrr_u, hsd]
  field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hy3, hu5ne, hsD]
  ring

private theorem taumCombo_hasDerivAt_y6_M (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    HasDerivAt (fun q => taum y1 y2 y3 y4 y5 q + a * dihY y1 y2 y3 y4 y5 q)
      (y6 * mPolyCore (rho y3) (rho y1 + a) (rho y2) y3 y1 y2 y6 y4 y5 /
        (y1 * y2 * upsX (y1 * y1) (y2 * y2) (y6 * y6) * Real.sqrt (deltaY y3 y1 y2 y6 y4 y5))) y6 := by
  have hbase := taumCombo_hasDerivAt_y6 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy6 hd hu6
  refine hbase.congr_deriv ?_
  have hnum := num1_eq_32_mPolyCore (rho y3) (rho y1 + a) (rho y2) y3 y1 y2 y6 y4 y5
    (ne_of_gt hy3) (ne_of_gt hy1) (ne_of_gt hy2)
  have hd' : deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have hx1 : xrr y2 y3 y4 = xrr y3 y2 y4 := by unfold xrr; ring
  have hx2 : xrr y1 y3 y5 = xrr y3 y1 y5 := by unfold xrr; ring
  have hxrr_u : xrr y1 y2 y6 * (16 - xrr y1 y2 y6) =
      16 * upsX (y1 * y1) (y2 * y2) (y6 * y6) / ((y1 * y1) * (y2 * y2)) := by
    unfold xrr upsX; field_simp [ne_of_gt hy1, ne_of_gt hy2]; ring
  have hdx : deltaX 4 4 4 (xrr y1 y2 y6) (xrr y3 y2 y4) (xrr y3 y1 y5) =
      (8 / (y3 * y1 * y2)) ^ 2 * deltaY y3 y1 y2 y6 y4 y5 := by
    rw [delta_x_xrr_p22 y3 y1 y2 y6 y4 y5 (ne_of_gt hy3) (ne_of_gt hy1) (ne_of_gt hy2)]
    field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hy3]; ring
  have hsd : Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y3 y2 y4) (xrr y3 y1 y5)) =
      (8 / (y3 * y1 * y2)) * Real.sqrt (deltaY y3 y1 y2 y6 y4 y5) := by
    rw [hdx, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsD : Real.sqrt (deltaY y3 y1 y2 y6 y4 y5) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by rwa [hd']))
  have hu6ne : upsX (y1 * y1) (y2 * y2) (y6 * y6) ≠ 0 := ne_of_gt hu6
  rw [hx1, hx2, hnum, mul_assoc (2 : ℝ) (xrr y1 y2 y6) (16 - xrr y1 y2 y6), hxrr_u, hsd]
  field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hy3, hu6ne, hsD]
  ring

private theorem pin_y5_lin {aDih cLin : QR} {aR cR : ℝ}
    (haR : (qrToQ aDih : ℝ) = aR) (hcR : (qrToQ cLin : ℝ) = cR) (hcne : cLin.n ≠ 0)
    {y0 y1 y2 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25)
    {t : LpTreeL2Plus} (hchk : checkLpTreeFlat56 [mkCleanDerivLinAdapter 2 false cLin aDih] none [] boxPin3 t = true) :
    taum y0 y1 y2 (63 / 25) y4 2 + aR * dihY y0 y1 y2 (63 / 25) y4 2 + cR * 2 ≤
      taum y0 y1 y2 (63 / 25) y4 y5 + aR * dihY y0 y1 y2 (63 / 25) y4 y5 + cR * y5 := by
  have hpos := cleanDerivLin_pos_of_treeOK 2 false cLin aDih hcne none boxPin3 [] t hchk
  have h3p : (63 / 25 : ℝ) ≤ 63 / 25 ∧ (63 / 25 : ℝ) ≤ 2828427124747 / 1000000000000 := ⟨le_rfl, by norm_num⟩
  have hderiv : ∀ c ∈ Set.Icc (2 : ℝ) (63 / 25),
      HasDerivAt (fun q => taum y0 y1 y2 (63 / 25) y4 q + aR * dihY y0 y1 y2 (63 / 25) y4 q + cR * q)
        (c * mPolyCore (rho y2) (rho y0 + aR) (rho y1) y2 y0 y1 c (63 / 25) y4 /
          (y0 * y1 * upsX (y0 * y0) (y1 * y1) (c * c) * Real.sqrt (deltaY y2 y0 y1 c (63 / 25) y4)) + cR) c := by
    intro c hc
    obtain ⟨hd, hu1, _, _, _⟩ := geom_of_2B h0 h1 h2 h3p h4 hc
    exact (taumCombo_hasDerivAt_y6_M aR y0 y1 y2 (63 / 25) y4 c (by linarith) (by linarith) (by linarith) (by linarith [hc.1]) hd hu1).add
      (by simpa using (hasDerivAt_id c).const_mul cR)
  have hmono : MonotoneOn (fun q => taum y0 y1 y2 (63 / 25) y4 q + aR * dihY y0 y1 y2 (63 / 25) y4 q + cR * q)
      (Set.Icc 2 (63 / 25)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => (hderiv c hc).continuousAt.continuousWithinAt)
      (fun c hc => (hderiv c (interior_subset hc)).differentiableAt.differentiableWithinAt)
      (fun c hc => ?_)
    have hcI := interior_subset hc
    rw [(hderiv c hcI).deriv]
    obtain ⟨hd, hu1, _, _, _⟩ := geom_of_2B h0 h1 h2 h3p h4 hcI
    have hD' : deltaY y2 y0 y1 c (63 / 25) y4 = deltaY y0 y1 y2 (63 / 25) y4 c := by unfold deltaY deltaX; ring
    have hsd : 0 < Real.sqrt (deltaY y2 y0 y1 c (63 / 25) y4) := by rw [hD']; exact Real.sqrt_pos.mpr hd
    have hy0p : 0 < y0 := by linarith
    have hy1p : 0 < y1 := by linarith
    have hden : 0 < y0 * y1 * upsX (y0 * y0) (y1 * y1) (c * c) * Real.sqrt (deltaY y2 y0 y1 c (63 / 25) y4) := by
      positivity
    have hmem : (tBox boxPin3).mem (vec6 y0 y1 y2 (63 / 25) y4 c) := fun i => by
      fin_cases i <;> (dsimp [boxPin3, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
        first | exact h0 | exact h1 | exact h2 | exact h4 | exact hcI
    have hp := hpos (vec6 y0 y1 y2 (63 / 25) y4 c) hmem (by simp) trivial
    have hcRne : cR ≠ 0 := by rw [← hcR, qrToQ_eq_real]; exact div_ne_zero (by exact_mod_cast hcne) (by positivity)
    simp only [cleanDerivLinTarget, cleanDerivLinCore, Bool.false_eq_true, ↓reduceIte, haR, hcR, hcRne, vec6] at hp
    rw [div_add' _ _ _ (ne_of_gt hden)]
    exact div_nonneg (by linarith) (le_of_lt hden)
  exact hmono ⟨le_rfl, by norm_num⟩ h5 h5.1

private theorem pin_y5_pure {aDih : QR} {aR : ℝ} (haR : (qrToQ aDih : ℝ) = aR)
    {y0 y1 y2 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25)
    {t : LpTreeL2Plus} (hchk : checkLpTreeFlat56 [mkCleanDerivAdapter 2 false aDih] none [] boxPin3 t = true) :
    taum y0 y1 y2 (63 / 25) y4 2 + aR * dihY y0 y1 y2 (63 / 25) y4 2 ≤
      taum y0 y1 y2 (63 / 25) y4 y5 + aR * dihY y0 y1 y2 (63 / 25) y4 y5 := by
  have hpos := cleanDeriv_pos_of_treeOK 2 false aDih none boxPin3 [] t
    (fun x hx i => by
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := box_mem_2B x hx (Or.inr (Or.inl rfl))
      match i with
      | ⟨0, _⟩ => change 0 < x 0; linarith [b0.1] | ⟨1, _⟩ => change 0 < x 1; linarith [b1.1]
      | ⟨2, _⟩ => change 0 < x 2; linarith [b2.1] | ⟨3, _⟩ => change 0 < x 3; linarith [b3.1]
      | ⟨4, _⟩ => change 0 < x 4; linarith [b4.1] | ⟨5, _⟩ => change 0 < x 5; linarith [b5.1]) hchk
  have h3p : (63 / 25 : ℝ) ≤ 63 / 25 ∧ (63 / 25 : ℝ) ≤ 2828427124747 / 1000000000000 := ⟨le_rfl, by norm_num⟩
  have hmono : MonotoneOn (fun q => taum y0 y1 y2 (63 / 25) y4 q + aR * dihY y0 y1 y2 (63 / 25) y4 q)
      (Set.Icc 2 (63 / 25)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => (taumCombo_hasDerivAt_y6_M aR y0 y1 y2 (63 / 25) y4 c (by linarith) (by linarith) (by linarith) (by linarith [hc.1])
        (geom_of_2B h0 h1 h2 h3p h4 hc).1 (geom_of_2B h0 h1 h2 h3p h4 hc).2.1).continuousAt.continuousWithinAt)
      (fun c hc => (taumCombo_hasDerivAt_y6_M aR y0 y1 y2 (63 / 25) y4 c (by linarith) (by linarith) (by linarith) (by linarith [(interior_subset hc).1])
        (geom_of_2B h0 h1 h2 h3p h4 (interior_subset hc)).1 (geom_of_2B h0 h1 h2 h3p h4 (interior_subset hc)).2.1).differentiableAt.differentiableWithinAt)
      (fun c hc => ?_)
    have hcI := interior_subset hc
    obtain ⟨hd, hu1, _, _, _⟩ := geom_of_2B h0 h1 h2 h3p h4 hcI
    rw [(taumCombo_hasDerivAt_y6_M aR y0 y1 y2 (63 / 25) y4 c (by linarith) (by linarith) (by linarith) (by linarith [hcI.1]) hd hu1).deriv]
    have hmem : (tBox boxPin3).mem (vec6 y0 y1 y2 (63 / 25) y4 c) := fun i => by
      fin_cases i <;> (dsimp [boxPin3, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
        first | exact h0 | exact h1 | exact h2 | exact h4 | exact hcI
    have hp := hpos (vec6 y0 y1 y2 (63 / 25) y4 c) hmem (by simp) trivial
    simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, haR, vec6] at hp
    have hy0p : 0 < y0 := by linarith
    have hy1p : 0 < y1 := by linarith
    have hy2p : 0 < y2 := by linarith
    have hx1 : xrr y0 y2 y4 = xrr y2 y0 y4 := by unfold xrr; ring
    rw [show xrr y1 y2 (63 / 25) = xrr y2 y1 (63 / 25) by unfold xrr; ring, hx1] at hp
    rw [num1_eq_32_mPolyCore (rho y2) (rho y0 + aR) (rho y1) y2 y0 y1 c (63 / 25) y4 (ne_of_gt hy2p) (ne_of_gt hy0p) (ne_of_gt hy1p)] at hp
    have hden_n : 0 < y2 * (y0 * y0 * y0) * (y1 * y1 * y1) := by positivity
    have hM : 0 < mPolyCore (rho y2) (rho y0 + aR) (rho y1) y2 y0 y1 c (63 / 25) y4 := by
      have h1' := (div_pos_iff_of_pos_right hden_n).mp hp
      linarith
    have hD' : deltaY y2 y0 y1 c (63 / 25) y4 = deltaY y0 y1 y2 (63 / 25) y4 c := by unfold deltaY deltaX; ring
    have hsd : 0 < Real.sqrt (deltaY y2 y0 y1 c (63 / 25) y4) := Real.sqrt_pos.mpr (by rwa [hD'])
    have hcpos : 0 < c := by linarith [hcI.1]
    exact le_of_lt (by positivity)
  exact hmono ⟨le_rfl, by norm_num⟩ h5 h5.1

private theorem pin_y4_pure {aDih : QR} {aR : ℝ} (haR : (qrToQ aDih : ℝ) = aR)
    {y0 y1 y2 y4 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    {t : LpTreeL2Plus} (hchk : checkLpTreeFlat56 [mkCleanDerivAdapter 1 false aDih] none [] boxPin35 t = true) :
    taum y0 y1 y2 (63 / 25) (63 / 25) 2 + aR * dihY y0 y1 y2 (63 / 25) (63 / 25) 2 ≤
      taum y0 y1 y2 (63 / 25) y4 2 + aR * dihY y0 y1 y2 (63 / 25) y4 2 := by
  have hpos := cleanDeriv_pos_of_treeOK 1 false aDih none boxPin35 [] t
    (fun x hx i => by
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := box_mem_2B x hx (Or.inr (Or.inr (Or.inl rfl)))
      match i with
      | ⟨0, _⟩ => change 0 < x 0; linarith [b0.1] | ⟨1, _⟩ => change 0 < x 1; linarith [b1.1]
      | ⟨2, _⟩ => change 0 < x 2; linarith [b2.1] | ⟨3, _⟩ => change 0 < x 3; linarith [b3.1]
      | ⟨4, _⟩ => change 0 < x 4; linarith [b4.1] | ⟨5, _⟩ => change 0 < x 5; linarith [b5.1]) hchk
  have h3p : (63 / 25 : ℝ) ≤ 63 / 25 ∧ (63 / 25 : ℝ) ≤ 2828427124747 / 1000000000000 := ⟨le_rfl, by norm_num⟩
  have h5p : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 63 / 25 := ⟨le_rfl, by norm_num⟩
  have hmono : MonotoneOn (fun q => taum y0 y1 y2 (63 / 25) q 2 + aR * dihY y0 y1 y2 (63 / 25) q 2)
      (Set.Icc (63 / 25) (2828427124747 / 1000000000000)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => (taumCombo_hasDerivAt_y5_M aR y0 y1 y2 (63 / 25) c 2 (by linarith) (by linarith) (by linarith) (by linarith [hc.1])
        (geom_of_2B h0 h1 h2 h3p hc h5p).1 (geom_of_2B h0 h1 h2 h3p hc h5p).2.2.2.1).continuousAt.continuousWithinAt)
      (fun c hc => (taumCombo_hasDerivAt_y5_M aR y0 y1 y2 (63 / 25) c 2 (by linarith) (by linarith) (by linarith) (by linarith [(interior_subset hc).1])
        (geom_of_2B h0 h1 h2 h3p (interior_subset hc) h5p).1 (geom_of_2B h0 h1 h2 h3p (interior_subset hc) h5p).2.2.2.1).differentiableAt.differentiableWithinAt)
      (fun c hc => ?_)
    have hcI := interior_subset hc
    obtain ⟨hd, _, _, hu3, _⟩ := geom_of_2B h0 h1 h2 h3p hcI h5p
    rw [(taumCombo_hasDerivAt_y5_M aR y0 y1 y2 (63 / 25) c 2 (by linarith) (by linarith) (by linarith) (by linarith [hcI.1]) hd hu3).deriv]
    have hmem : (tBox boxPin35).mem (vec6 y0 y1 y2 (63 / 25) c 2) := fun i => by
      fin_cases i <;> (dsimp [boxPin35, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
        first | exact h0 | exact h1 | exact h2 | exact hcI
    have hp := hpos (vec6 y0 y1 y2 (63 / 25) c 2) hmem (by simp) trivial
    simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, haR, vec6] at hp
    dsimp only [Fin.val_one] at hp
    have hy0p : 0 < y0 := by linarith
    have hy1p : 0 < y1 := by linarith
    have hy2p : 0 < y2 := by linarith
    rw [show xrr y0 y2 c = xrr y2 y0 c by unfold xrr; ring, show xrr y0 y1 2 = xrr y1 y0 2 by unfold xrr; ring] at hp
    rw [num1_eq_32_mPolyCore (rho y1) (rho y2) (rho y0 + aR) y1 y2 y0 c 2 (63 / 25) (ne_of_gt hy1p) (ne_of_gt hy2p) (ne_of_gt hy0p)] at hp
    have hden_n : 0 < y1 * (y2 * y2 * y2) * (y0 * y0 * y0) := by positivity
    have hM : 0 < mPolyCore (rho y1) (rho y2) (rho y0 + aR) y1 y2 y0 c 2 (63 / 25) := by
      have h1' := (div_pos_iff_of_pos_right hden_n).mp hp
      linarith
    have hD' : deltaY y1 y2 y0 c 2 (63 / 25) = deltaY y0 y1 y2 (63 / 25) c 2 := by unfold deltaY deltaX; ring
    have hU' : upsX (y2 * y2) (y0 * y0) (c * c) = upsX (y0 * y0) (y2 * y2) (c * c) := by unfold upsX; ring
    have hsd : 0 < Real.sqrt (deltaY y1 y2 y0 c 2 (63 / 25)) := Real.sqrt_pos.mpr (by rwa [hD'])
    have hcpos : 0 < c := by linarith [hcI.1]
    have hUpos : 0 < upsX (y2 * y2) (y0 * y0) (c * c) := by rwa [hU']
    exact le_of_lt (by positivity)
  exact hmono ⟨le_rfl, by norm_num⟩ h4 h4.1

private theorem pin_y0_dirty {aDih : QR} {aR : ℝ} (haR : (qrToQ aDih : ℝ) = aR)
    {b : CBox6} (hb : b = boxPin35 ∨ b = boxPin345)
    {y0 y1 y2 y4 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h4b : b = boxPin345 → y4 = 63 / 25)
    {t : LpTreeL2Plus} (htags : treeTagsOk (fun s => s == 0) t = true)
    (hchk : checkLpTreeFlat56 [mkDirtyDerivAdapter 0 false aDih] none [] b t = true) :
    taum 2 y1 y2 (63 / 25) y4 2 + aR * dihY 2 y1 y2 (63 / 25) y4 2 ≤
      taum y0 y1 y2 (63 / 25) y4 2 + aR * dihY y0 y1 y2 (63 / 25) y4 2 := by
  have hg : ∀ x, (tBox b).mem x →
      0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
      0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧
      0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
      0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ∧
      0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    intro x hx
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := box_mem_2B x hx (Or.inr (Or.inr hb))
    exact geom_of_2B b0 b1 b2 b3 b4 b5
  have hcond : LpDeltaTagCond b (fun _ => False) (fun _ => False) :=
    ⟨fun x hx i => by
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := box_mem_2B x hx (Or.inr (Or.inr hb))
      match i with
      | ⟨0, _⟩ => change 0 < x 0; linarith [b0.1] | ⟨1, _⟩ => change 0 < x 1; linarith [b1.1]
      | ⟨2, _⟩ => change 0 < x 2; linarith [b2.1] | ⟨3, _⟩ => change 0 < x 3; linarith [b3.1]
      | ⟨4, _⟩ => change 0 < x 4; linarith [b4.1] | ⟨5, _⟩ => change 0 < x 5; linarith [b5.1],
     fun x hx => (hg x hx).1, fun _ hf => False.elim hf, fun _ hf => False.elim hf⟩
  have hpos := dirtyDeriv_pos_of_treeL2Plus_tagged 0 false aDih (fun s => s == 0)
    (fun _ => False) (fun _ => False) none b [] t hcond
    (fun tag ht => by simp at ht; subst ht; simp) htags hchk
  have h3p : (63 / 25 : ℝ) ≤ 63 / 25 ∧ (63 / 25 : ℝ) ≤ 2828427124747 / 1000000000000 := ⟨le_rfl, by norm_num⟩
  have h5p : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 63 / 25 := ⟨le_rfl, by norm_num⟩
  have hmono : MonotoneOn (fun c => taum c y1 y2 (63 / 25) y4 2 + aR * dihY c y1 y2 (63 / 25) y4 2)
      (Set.Icc 2 (63 / 25)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => by
        obtain ⟨hd, hu1, _, hu3, _⟩ := geom_of_2B hc h1 h2 h3p h4 h5p
        exact (taumCombo_hasDerivAt_y1_alg aR c y1 y2 (63 / 25) y4 2 (by linarith [hc.1]) (by linarith) (by linarith) hd hu1 hu3).continuousAt.continuousWithinAt)
      (fun c hc => by
        have hcI := interior_subset hc
        obtain ⟨hd, hu1, _, hu3, _⟩ := geom_of_2B hcI h1 h2 h3p h4 h5p
        exact (taumCombo_hasDerivAt_y1_alg aR c y1 y2 (63 / 25) y4 2 (by linarith [hcI.1]) (by linarith) (by linarith) hd hu1 hu3).differentiableAt.differentiableWithinAt)
      (fun c hc => ?_)
    have hcI := interior_subset hc
    obtain ⟨hd, hu1, _, hu3, _⟩ := geom_of_2B hcI h1 h2 h3p h4 h5p
    rw [(taumCombo_hasDerivAt_y1_alg aR c y1 y2 (63 / 25) y4 2 (by linarith [hcI.1]) (by linarith) (by linarith) hd hu1 hu3).deriv]
    have hmem : (tBox b).mem (vec6 c y1 y2 (63 / 25) y4 2) := by
      rcases hb with rfl | rfl
      · intro i; fin_cases i <;> (dsimp [boxPin35, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
          first | exact hcI | exact h1 | exact h2 | exact h4
      · have hy4eq := h4b rfl
        subst hy4eq
        intro i; fin_cases i <;> (dsimp [boxPin345, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
          first | exact hcI | exact h1 | exact h2
    have hp := hpos (vec6 c y1 y2 (63 / 25) y4 2) hmem (by simp) trivial
    simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, haR, vec6] at hp
    exact le_of_lt hp
  exact hmono ⟨le_rfl, by norm_num⟩ h0 h0.1

private theorem euler_pos_2B (aDih c0 : QR) (cy : Fin 6 → QR) (b : CBox6) (t : LpTreeL2Plus)
    (hb : b = boxPin035 ∨ b = boxPin35 ∨ b = boxPin0345)
    (htags : treeTagsOk (fun s => s == 0) t = true)
    (hchk : checkLpTreeFlat56 [mkEulerTaumAdapter aDih c0 cy] none [] b t = true) :
    ∀ x, (tBox b).mem x →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  have hb_mem : ∀ x, (tBox b).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (63 / 25 ≤ x 3 ∧ x 3 ≤ 2828427124747 / 1000000000000) ∧
      (63 / 25 ≤ x 4 ∧ x 4 ≤ 2828427124747 / 1000000000000) ∧
      (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := by
    intro x hx
    have hi := fun i : Fin 6 => hx i
    rcases hb with rfl | rfl | rfl <;>
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := hi 0; dsimp [boxPin035, boxPin35, boxPin0345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; constructor <;> linarith
      · have := hi 1; dsimp [boxPin035, boxPin35, boxPin0345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; exact this
      · have := hi 2; dsimp [boxPin035, boxPin35, boxPin0345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; exact this
      · have := hi 3; dsimp [boxPin035, boxPin35, boxPin0345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; constructor <;> linarith
      · have := hi 4; dsimp [boxPin035, boxPin35, boxPin0345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; constructor <;> linarith
      · have := hi 5; dsimp [boxPin035, boxPin35, boxPin0345, tBox, vec6] at this; simp only [qrToQ_def] at this; norm_num at this; constructor <;> linarith
  have hg : ∀ x, (tBox b).mem x →
      0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
      0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧
      0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
      0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ∧
      0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    intro x hx
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb_mem x hx
    exact geom_of_2B h0 h1 h2 h3 h4 h5
  have hcond : LpDeltaTagCond b (fun _ => False) (fun _ => False) :=
    ⟨fun x hx i => by
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb_mem x hx
      match i with
      | ⟨0, _⟩ => change 0 < x 0; linarith [h0.1] | ⟨1, _⟩ => change 0 < x 1; linarith [h1.1]
      | ⟨2, _⟩ => change 0 < x 2; linarith [h2.1] | ⟨3, _⟩ => change 0 < x 3; linarith [h3.1]
      | ⟨4, _⟩ => change 0 < x 4; linarith [h4.1] | ⟨5, _⟩ => change 0 < x 5; linarith [h5.1],
     fun x hx => (hg x hx).1, fun _ hf => False.elim hf, fun _ hf => False.elim hf⟩
  intro x hx
  exact eulerTaum_pos_of_treeL2Plus_tagged aDih c0 cy (fun s => s == 0)
    (fun _ => False) (fun _ => False) none b [] t hcond
    (fun sig ht => by simp at ht; subst ht; simp)
    (fun x hx => (hg x hx).2.1) (fun x hx => (hg x hx).2.2.1)
    (fun x hx => (hg x hx).2.2.2.1) (fun x hx => (hg x hx).2.2.2.2) htags hchk x hx (by simp) trivial

private theorem tags_b1_d0 : treeTagsOk (fun s => s == 0) tree_b1_d0 = true := by decide +kernel
private theorem tags_b1_main : treeTagsOk (fun s => s == 0) tree_b1_main = true := by decide +kernel
private theorem tags_b2_main : treeTagsOk (fun s => s == 0) tree_b2_main = true := by decide +kernel
private theorem tags_b3_main : treeTagsOk (fun s => s == 0) tree_b3_main = true := by decide +kernel
private theorem tags_b4_d0 : treeTagsOk (fun s => s == 0) tree_b4_d0 = true := by decide +kernel
private theorem tags_b4_main : treeTagsOk (fun s => s == 0) tree_b4_main = true := by decide +kernel

theorem pent2B_b1 {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 2.52) (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2.52 ≤ y3 ∧ y3 ≤ sqrt8) (h4 : 2.52 ≤ y4 ∧ y4 ≤ sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) :
    0 < taum y0 y1 y2 y3 y4 y5 + (107 / 250 : ℝ) * dihY y0 y1 y2 y3 y4 y5 +
      (-525753 / 6250000) + (-11907 / 125000) * y0 + (57 / 1000) * y1 +
      (-4457 / 125000) * y2 + (-3689 / 31250) * y4 + (-93 / 1000) * y5 := by
  have hb0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25 := by norm_num at h0 ⊢; exact h0
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := by norm_num at h1 ⊢; exact h1
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := by norm_num at h2 ⊢; exact h2
  have hb3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h3 ⊢; linarith, le_trans h3.2 s8_le_hi⟩
  have hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h4 ⊢; linarith, le_trans h4.2 s8_le_hi⟩
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := by norm_num at h5 ⊢; exact h5
  have hp3 := pin_y3 (aDih := aB1) (aR := 107 / 250) (by simp only [aB1, qrToQ_def]; norm_num) hb0 hb1 hb2 hb3 hb4 hb5 cert_b1_d3
  have hp5 := pin_y5_pure (aDih := aB1) (aR := 107 / 250) (by simp only [aB1, qrToQ_def]; norm_num) hb0 hb1 hb2 hb4 hb5 cert_b1_d5
  have hp0 := pin_y0_dirty (aDih := aB1) (aR := 107 / 250) (by simp only [aB1, qrToQ_def]; norm_num) (Or.inl rfl) hb0 hb1 hb2 hb4
    (fun h => absurd (congrArg (fun bb => (bb.hi 4).n) h) (by decide)) tags_b1_d0 cert_b1_d0
  have hmain := euler_pos_2B aB1 cB1d cyB1d boxPin035 tree_b1_main (Or.inl rfl) tags_b1_main cert_b1_main
    (vec6 2 y1 y2 (63 / 25) y4 2) fun i => by
      fin_cases i <;> (dsimp [boxPin035, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
        first | exact hb1 | exact hb2 | exact hb4
  simp only [eulerTaumTarget, Fin.sum_univ_six, aB1, cB1d, cyB1d, vec6, qrToQ_def] at hmain
  norm_num at hmain; linarith [hmain, hp3, hp5, hp0, hb0.2, hb5.2]

theorem pent2B_b2 {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 2.52) (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2.52 ≤ y3 ∧ y3 ≤ sqrt8) (h4 : 2.52 ≤ y4 ∧ y4 ≤ sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) :
    0 < taum y0 y1 y2 y3 y4 y5 + (143 / 500 : ℝ) * dihY y0 y1 y2 y3 y4 y5 +
      (381631 / 25000000) + (-19593 / 250000) * y0 + (1791 / 125000) * y2 +
      (-1843 / 31250) * y4 + (-3 / 20) * y5 := by
  have hb0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25 := by norm_num at h0 ⊢; exact h0
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := by norm_num at h1 ⊢; exact h1
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := by norm_num at h2 ⊢; exact h2
  have hb3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h3 ⊢; linarith, le_trans h3.2 s8_le_hi⟩
  have hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h4 ⊢; linarith, le_trans h4.2 s8_le_hi⟩
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := by norm_num at h5 ⊢; exact h5
  have hp3 := pin_y3 (aDih := aB2) (aR := 143 / 500) (by simp only [aB2, qrToQ_def]; norm_num) hb0 hb1 hb2 hb3 hb4 hb5 cert_b2_d3
  have hp5 := pin_y5_lin (aDih := aB2) (cLin := ⟨-3, 39⟩) (aR := 143 / 500) (cR := -3 / 40)
    (by simp only [aB2, qrToQ_def]; norm_num) (by simp only [qrToQ_def]; norm_num) (by decide) hb0 hb1 hb2 hb4 hb5 cert_b2_d5
  have hmain := euler_pos_2B aB2 cB2d cyB2d boxPin35 tree_b2_main (Or.inr (Or.inl rfl)) tags_b2_main cert_b2_main
    (vec6 y0 y1 y2 (63 / 25) y4 2) fun i => by
      fin_cases i <;> (dsimp [boxPin35, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
        first | exact hb0 | exact hb1 | exact hb2 | exact hb4
  simp only [eulerTaumTarget, Fin.sum_univ_six, aB2, cB2d, cyB2d, vec6, qrToQ_def] at hmain
  norm_num at hmain; linarith [hmain, hp3, hp5, hb5.2]

theorem pent2B_b3 {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 2.52) (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2.52 ≤ y3 ∧ y3 ≤ sqrt8) (h4 : 2.52 ≤ y4 ∧ y4 ≤ sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) :
    0 < taum y0 y1 y2 y3 y4 y5 + (313 / 500 : ℝ) * dihY y0 y1 y2 y3 y4 y5 +
      (-14361729 / 25000000) + (59737 / 250000) * y0 + (-13169 / 125000) * y2 +
      (-6263 / 31250) * y4 := by
  have hb0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25 := by norm_num at h0 ⊢; exact h0
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := by norm_num at h1 ⊢; exact h1
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := by norm_num at h2 ⊢; exact h2
  have hb3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h3 ⊢; linarith, le_trans h3.2 s8_le_hi⟩
  have hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h4 ⊢; linarith, le_trans h4.2 s8_le_hi⟩
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := by norm_num at h5 ⊢; exact h5
  have hp3 := pin_y3 (aDih := aB3) (aR := 313 / 500) (by simp only [aB3, qrToQ_def]; norm_num) hb0 hb1 hb2 hb3 hb4 hb5 cert_b3_d3
  have hp5 := pin_y5_pure (aDih := aB3) (aR := 313 / 500) (by simp only [aB3, qrToQ_def]; norm_num) hb0 hb1 hb2 hb4 hb5 cert_b3_d5
  have hmain := euler_pos_2B aB3 cB3 cyB3 boxPin35 tree_b3_main (Or.inr (Or.inl rfl)) tags_b3_main cert_b3_main
    (vec6 y0 y1 y2 (63 / 25) y4 2) fun i => by
      fin_cases i <;> (dsimp [boxPin35, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
        first | exact hb0 | exact hb1 | exact hb2 | exact hb4
  simp only [eulerTaumTarget, Fin.sum_univ_six, aB3, cB3, cyB3, vec6, qrToQ_def] at hmain
  norm_num at hmain; linarith [hmain, hp3, hp5]

theorem pent2B_b4 {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 2.52) (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2.52 ≤ y3 ∧ y3 ≤ sqrt8) (h4 : 2.52 ≤ y4 ∧ y4 ≤ sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) :
    0 < taum y0 y1 y2 y3 y4 y5 + (39 / 250 : ℝ) * dihY y0 y1 y2 y3 y4 y5 +
      (-2755269 / 3125000) + (4559 / 31250) * y0 + (7511 / 125000) * y2 +
      (-153 / 31250) * y4 := by
  have hb0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25 := by norm_num at h0 ⊢; exact h0
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := by norm_num at h1 ⊢; exact h1
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := by norm_num at h2 ⊢; exact h2
  have hb3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h3 ⊢; linarith, le_trans h3.2 s8_le_hi⟩
  have hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h4 ⊢; linarith, le_trans h4.2 s8_le_hi⟩
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := by norm_num at h5 ⊢; exact h5
  have hp3 := pin_y3 (aDih := aB4) (aR := 39 / 250) (by simp only [aB4, qrToQ_def]; norm_num) hb0 hb1 hb2 hb3 hb4 hb5 cert_b4_d3
  have hp5 := pin_y5_pure (aDih := aB4) (aR := 39 / 250) (by simp only [aB4, qrToQ_def]; norm_num) hb0 hb1 hb2 hb4 hb5 cert_b4_d5
  have hp4 := pin_y4_pure (aDih := aB4) (aR := 39 / 250) (by simp only [aB4, qrToQ_def]; norm_num) hb0 hb1 hb2 hb4 cert_b4_d4
  have hp0 := pin_y0_dirty (aDih := aB4) (aR := 39 / 250) (by simp only [aB4, qrToQ_def]; norm_num) (Or.inr rfl) hb0 hb1 hb2 ⟨le_rfl, by norm_num⟩ (fun _ => rfl) tags_b4_d0 cert_b4_d0
  have hmain := euler_pos_2B aB4 cB4d cyZero boxPin0345 tree_b4_main (Or.inr (Or.inr rfl)) tags_b4_main cert_b4_main
    (vec6 2 y1 y2 (63 / 25) (63 / 25) 2) fun i => by
      fin_cases i <;> (dsimp [boxPin0345, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
        first | exact hb1 | exact hb2
  simp only [eulerTaumTarget, Fin.sum_univ_six, aB4, cB4d, cyZero, vec6, qrToQ_def] at hmain
  norm_num at hmain; linarith [hmain, hp3, hp5, hp4, hp0, hb0.1, hb2.1, hb4.2]

end Kepler.Text.Tame.Tight.Pent2BClose
