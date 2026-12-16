/-
Kepler.Nli.Has140.Close444 — lane `t11-has140-w0-w1` (2026-12-10).

Closure of T11 debt `nliT11_7550003505_4_4_4` (`Kepler.Text.mainEstimate_7550003505_4_4_4`),
Wave W0 pilot of the 19-debt `Has140MonoKit + BernPoly` campaign.

Route:
1. Active ear guards `0 ≤ de(4) ≤ 16` on all 3 ears ⇒ `route_slot4` gives affine
   lower bounds `L4(y2,y3) ≤ y4`, `L5(y1,y3) ≤ y5`, `L6(y1,y2) ≤ y6`.
2. `flatten_all3_ears` lowers `(y4, y5, y6) → (L4, L5, L6)` in one shot.
3. `S_3` symmetry sorts `(y1, y2, y3)` into `a ≤ b ≤ c`.
4. `stripCover_sound` applies the zero-Mathlib 64-leaf certificate `Cert444.cert444`
   (`41` main + `7` euler + `16` sym).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Has140.Has140Align
public import Kepler.Nli.Certs.Has140.Cert444

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace Kepler.Nli.Has140.Close444

open Kepler.Text
open Kepler.Nli.Has140
open Kepler.Nli.Has140.Core
open Kepler.Nli.Has140.Cert444

private noncomputable def L4 (a b : ℝ) : ℝ := (161 / 100 : ℝ) + (45 / 100) * (a + b)

private theorem slotY_444_eq (a b : ℝ) :
    slotY params444.st234 a b = L4 a b := by
  unfold slotY params444 L4 cqrToR
  norm_num

private theorem slotD_444_eq (a b : ℝ) :
    slotD params444.st234 a b = -sol0 := by
  unfold slotD params444 cqrToR
  norm_num

private theorem flat_444_ordered {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52)
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (h12 : y1 ≤ y2) (h23 : y2 ≤ y3)
    (heul : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
        (L4 y2 y3 * L4 y2 y3) (L4 y1 y3 * L4 y1 y3) (L4 y1 y2 * L4 y1 y2))
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (L4 y2 y3 * L4 y2 y3) (L4 y1 y3 * L4 y1 y3) (L4 y1 y2 * L4 y1 y2)) :
    taum y1 y2 y3 (L4 y2 y3) (L4 y1 y3) (L4 y1 y2) +
      (0 - sol0) + (0 - sol0) + (0 - sol0) > 0.712 := by
  have hs1 : slotY params444.st234 y2 y3 = L4 y2 y3 := slotY_444_eq y2 y3
  have hs2 : slotY params444.st126 y1 y2 = L4 y1 y2 := slotY_444_eq y1 y2
  have hs3 : slotY params444.st135 y1 y3 = L4 y1 y3 := slotY_444_eq y1 y3
  have hd1 : slotD params444.st234 y2 y3 = -sol0 := slotD_444_eq y2 y3
  have hd2 : slotD params444.st126 y1 y2 = -sol0 := slotD_444_eq y1 y2
  have hd3 : slotD params444.st135 y1 y3 = -sol0 := slotD_444_eq y1 y3
  have hth : cqrToR params444.thresh = (0.712 : ℝ) := by
    unfold params444 cqrToR
    norm_num
  have hcov := stripCover_sound params444 .ord123 tree444 cert444
    h1 h1h h2 h2h h3 h3h ⟨h12, h23⟩
    (by rwa [hs1, hs2, hs3])
    (by rwa [hs1, hs2, hs3])
  rw [hs1, hs2, hs3, hd1, hd2, hd3, hth] at hcov
  linarith

private theorem L4_comm (a b : ℝ) : L4 a b = L4 b a := by unfold L4; ring

private theorem flat_444_swap12 {y1 y2 y3 : ℝ}
    (h : taum y2 y1 y3 (L4 y1 y3) (L4 y2 y3) (L4 y2 y1) +
         (0 - sol0) + (0 - sol0) + (0 - sol0) > 0.712) :
    taum y1 y2 y3 (L4 y2 y3) (L4 y1 y3) (L4 y1 y2) +
      (0 - sol0) + (0 - sol0) + (0 - sol0) > 0.712 := by
  rw [L4_comm y2 y1, taum_swap12] at h; exact h

private theorem flat_444_swap23 {y1 y2 y3 : ℝ}
    (h : taum y1 y3 y2 (L4 y3 y2) (L4 y1 y2) (L4 y1 y3) +
         (0 - sol0) + (0 - sol0) + (0 - sol0) > 0.712) :
    taum y1 y2 y3 (L4 y2 y3) (L4 y1 y3) (L4 y1 y2) +
      (0 - sol0) + (0 - sol0) + (0 - sol0) > 0.712 := by
  rw [L4_comm y3 y2, taum_swap23] at h; exact h

private theorem flat_444_all {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52)
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (heul : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
        (L4 y2 y3 * L4 y2 y3) (L4 y1 y3 * L4 y1 y3) (L4 y1 y2 * L4 y1 y2))
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (L4 y2 y3 * L4 y2 y3) (L4 y1 y3 * L4 y1 y3) (L4 y1 y2 * L4 y1 y2)) :
    taum y1 y2 y3 (L4 y2 y3) (L4 y1 y3) (L4 y1 y2) +
      (0 - sol0) + (0 - sol0) + (0 - sol0) > 0.712 := by
  have he12 : 0 ≤ eulerAX_t11 (y2 * y2) (y1 * y1) (y3 * y3)
      (L4 y1 y3 * L4 y1 y3) (L4 y2 y3 * L4 y2 y3) (L4 y2 y1 * L4 y2 y1) := by
    rw [L4_comm y2 y1, eulerAX_swap12]; exact heul
  have hd12 : 0 < deltaX (y2 * y2) (y1 * y1) (y3 * y3)
      (L4 y1 y3 * L4 y1 y3) (L4 y2 y3 * L4 y2 y3) (L4 y2 y1 * L4 y2 y1) := by
    rw [L4_comm y2 y1, deltaX_swap12]; exact hD
  have he23 : 0 ≤ eulerAX_t11 (y1 * y1) (y3 * y3) (y2 * y2)
      (L4 y3 y2 * L4 y3 y2) (L4 y1 y2 * L4 y1 y2) (L4 y1 y3 * L4 y1 y3) := by
    rw [L4_comm y3 y2, eulerAX_swap23]; exact heul
  have hd23 : 0 < deltaX (y1 * y1) (y3 * y3) (y2 * y2)
      (L4 y3 y2 * L4 y3 y2) (L4 y1 y2 * L4 y1 y2) (L4 y1 y3 * L4 y1 y3) := by
    rw [L4_comm y3 y2, deltaX_swap23]; exact hD
  rcases le_total y1 y2 with h12 | h21
  · rcases le_total y2 y3 with h23 | h32
    · exact flat_444_ordered h1 h1h h2 h2h h3 h3h h12 h23 heul hD
    · rcases le_total y1 y3 with h13 | h31
      · exact flat_444_swap23 (flat_444_ordered h1 h1h h3 h3h h2 h2h h13 h32 he23 hd23)
      · exact flat_444_swap23 (flat_444_swap12 (flat_444_ordered h3 h3h h1 h1h h2 h2h h31 h12
          (by rw [L4_comm y3 y1, eulerAX_swap12]; exact he23)
          (by rw [L4_comm y3 y1, deltaX_swap12]; exact hd23)))
  · rcases le_total y1 y3 with h13 | h31
    · exact flat_444_swap12 (flat_444_ordered h2 h2h h1 h1h h3 h3h h21 h13 he12 hd12)
    · rcases le_total y2 y3 with h23 | h32
      · exact flat_444_swap12 (flat_444_swap23 (flat_444_ordered h2 h2h h3 h3h h1 h1h h23 h31
          (by rw [L4_comm y3 y1, eulerAX_swap23]; exact he12)
          (by rw [L4_comm y3 y1, deltaX_swap23]; exact hd12)))
      · exact flat_444_swap23 (flat_444_swap12 (flat_444_swap23 (flat_444_ordered h3 h3h h2 h2h h1 h1h h32 h21
          (by rw [L4_comm y2 y1, eulerAX_swap23, L4_comm y3 y1, eulerAX_swap12]; exact he23)
          (by rw [L4_comm y2 y1, deltaX_swap23, L4_comm y3 y1, deltaX_swap12]; exact hd23))))

private theorem mainEstimate_7550003505_4_4_4_of_flat_inline
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
      3.01 ≤ y4 → y4 ≤ 3.915 → 3.01 ≤ y5 → y5 ≤ 3.915 →
      3.01 ≤ y6 → y6 ≤ 3.915 →
      (taum y1 y2 y3 y4 y5 y6 + (0 - sol0) + (0 - sol0) + (0 - sol0) > 0.712 ∨
        yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        y6 < y4 ∨ y5 < y6)) :
    mainEstimate_7550003505_4_4_4 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hiff : r755Body_t11 4 4 4 y1 y2 y3 y4 y5 y6 ↔
      (taum y1 y2 y3 y4 y5 y6 + (0 - sol0) + (0 - sol0) + (0 - sol0) > 0.712 ∨
        yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0 ∨
        yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16 ∨
        y6 < y4 ∨ y5 < y6) := by
    simp only [r755Body_t11, r755D234_t11, r755D126_t11, r755D135_t11,
      r755C234_t11, r755C126_t11, r755C135_t11, Nat.reduceEqDiff, reduceIte,
      add_zero, or_assoc, or_false, false_or]
  exact hiff.mpr (h y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)

/-- **Closure theorem for T11 debt `nliT11_7550003505_4_4_4`**. -/
theorem mainEstimate_7550003505_4_4_4_proved : mainEstimate_7550003505_4_4_4 := by
  apply mainEstimate_7550003505_4_4_4_of_flat_inline
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  by_cases he : yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0
  · exact Or.inr (Or.inl he)
  by_cases hc4l : yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0
  · exact Or.inr (Or.inr (Or.inl hc4l))
  by_cases hc4h : yOfX (delta234x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16
  · exact Or.inr (Or.inr (Or.inr (Or.inl hc4h)))
  by_cases hc6l : yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc6l))))
  by_cases hc6h : yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc6h)))))
  by_cases hc5l : yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 < 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5l))))))
  by_cases hc5h : yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 > 16
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5h)))))))
  left
  have he0 : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    le_of_not_gt he
  have hde4_lo : 0 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := le_of_not_gt hc4l
  have hde4_hi : deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4 ≤ 16 := le_of_not_gt hc4h
  have hde6_eq : yOfX (delta126x_t11 4 4 4) y1 y2 y3 y4 y5 y6 =
      deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := by
    unfold yOfX delta126x_t11 deltaX; ring
  have hde5_eq : yOfX (delta135x_t11 4 4 4) y1 y2 y3 y4 y5 y6 =
      deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by
    unfold yOfX delta135x_t11 deltaX; ring
  have hde6_lo : 0 ≤ deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := by
    rw [← hde6_eq]; exact le_of_not_gt hc6l
  have hde6_hi : deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 ≤ 16 := by
    rw [← hde6_eq]; exact le_of_not_gt hc6h
  have hde5_lo : 0 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by
    rw [← hde5_eq]; exact le_of_not_gt hc5l
  have hde5_hi : deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 ≤ 16 := by
    rw [← hde5_eq]; exact le_of_not_gt hc5h
  obtain ⟨hL4_lo, hL4_le⟩ := route_slot4 h3 h4 h5 h6 h7 h8 hde4_lo hde4_hi
  obtain ⟨hL6_lo, hL6_le⟩ := route_slot4 h1 h2 h3 h4 h11 h12 hde6_lo hde6_hi
  obtain ⟨hL5_lo, hL5_le⟩ := route_slot4 h1 h2 h5 h6 h9 h10 hde5_lo hde5_hi
  obtain ⟨htaum, heulF, hDF⟩ := flatten_all3_ears
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    hL4_lo hL4_le hL5_lo hL5_le hL6_lo hL6_le he0 hde4_lo hde5_lo hde6_lo
  have hmain := flat_444_all h1 h2 h3 h4 h5 h6 heulF hDF
  unfold L4 at hmain
  linarith

end Kepler.Nli.Has140.Close444
