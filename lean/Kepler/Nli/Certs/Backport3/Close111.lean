/-
Kepler.Nli.Backport3.Close111 — 48-Main-Leaf `Has140` Closure of `T11_7550003505_1_1_1`.

Completes ALL `35/35` `7550003505` triples on `Kepler.Nli.Has140`, retiring the entire
legacy `Kepler.Text.TaylorSecond.NLI6.Has1Family.*` cone (`21.52 MiB`, `22` files, `8,395` LOC).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Has140.Has140Slot1Kit
public import Kepler.Nli.Certs.Backport3.Cert111

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace Kepler.Nli.Backport3.Close111

open Kepler.Text
open Kepler.Nli.Has140
open Kepler.Nli.Has140.Core
open Kepler.Nli.Has140.CloseKit
open Kepler.Nli.Has140.Slot1Kit
open Kepler.Nli.Backport3.Cert111

private theorem strip_111_0 : ∀ y1 y2 y3, StripHolds slot_1lo slot_1lo slot_1lo y1 y2 y3 :=
  stripHolds_of_cert_ord123 params111_0 tree111_0 rfl rfl rfl cert111_0

private theorem strip_111_hi : ∀ y1 y2 y3, StripHoldsC4 slot_1hi slot_1lo slot_1lo y1 y2 y3 :=
  stripHoldsC4_of_cert_ord23 params111_hi tree111_hi rfl rfl rfl cert111_hi

/-- Core `(1,1,1)` closure assuming neither `C5` nor `C6` holds (`y2, y3` are outside their
respective corner zones, so `y5, y6` both flatten cleanly to `3.01`). -/
private theorem close_111_noC56 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1) (h2 : y1 ≤ 2.52) (h3 : 2 ≤ y2) (h4 : y2 ≤ 2.52)
    (h5 : 2 ≤ y3) (h6 : y3 ≤ 2.52)
    (h7 : 3.01 ≤ y4) (h8 : y4 ≤ 3.915) (h9 : 3.01 ≤ y5) (h10 : y5 ≤ 3.915)
    (h11 : 3.01 ≤ y6) (h12 : y6 ≤ 3.915)
    (he0 : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hout5 : y2 ≤ 2.34 ∨ 2.26 ≤ y1 ∨ 2.26 ≤ y3)
    (hout6 : y3 ≤ 2.34 ∨ 2.26 ≤ y1 ∨ 2.26 ≤ y2) :
    taum y1 y2 y3 y4 y5 y6 > 0.712 := by
  -- Step 1: flatten y6 → 3.01 (outside C6)
  obtain ⟨ht6, he6⟩ := flatten_slot1_y6_outside_C6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 hout6
  -- Step 2: flatten y5 → 3.01 (outside C5) via swap23
  have he6s : 0 ≤ eulerAX_t11 (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) ((3.01 : ℝ) * 3.01) (y5 * y5) := by
    rw [eulerAX_swap23]; exact he6
  have hout5s : y2 ≤ 2.34 ∨ 2.26 ≤ y1 ∨ 2.26 ≤ y3 := hout5
  obtain ⟨ht5s, he5s⟩ := flatten_slot1_y6_outside_C6 h1 h2 h5 h6 h3 h4 h7 h8
    (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) h9 h10 he6s hout5s
  have ht5 : taum y1 y2 y3 y4 3.01 3.01 ≤ taum y1 y2 y3 y4 y5 3.01 := by
    rw [← taum_swap23 y1 y2 y3 y4 3.01 3.01, ← taum_swap23 y1 y2 y3 y4 y5 3.01]; exact ht5s
  have he5 : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) := by
    rw [eulerAX_swap23] at he5s; exact he5s
  have close_all_lo : taum y1 y2 y3 3.01 3.01 3.01 ≤ taum y1 y2 y3 y4 3.01 3.01 →
      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) →
      taum y1 y2 y3 y4 y5 y6 > 0.712 := by
    intro ht4 he4
    have hflat := close_from_flat3 (D234 := 0) (D126 := 0) (D135 := 0) h1 h2 h3 h4 h5 h6
      (by rw [slotY_1lo]) (by rw [slotY_1lo]; norm_num)
      (by rw [slotY_1lo]) (by rw [slotY_1lo]; norm_num)
      (by rw [slotY_1lo]) (by rw [slotY_1lo]; norm_num)
      (by simp only [slotY_1lo]; exact le_trans ht4 (le_trans ht5 ht6))
      (by simp only [slotY_1lo]; exact he4)
      (by rw [slotD_1lo])
      (by rw [slotD_1lo])
      (by rw [slotD_1lo])
      strip_111_0
    linarith
  -- Step 3: split on C4 for y4
  by_cases hC4 : 2.34 ≤ y1 ∧ y2 ≤ 2.26 ∧ y3 ≤ 2.26
  · rcases le_or_gt (0 : ℝ) (Kepler.Nli.Has140.targetP3d (y4 * y4) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3]) with hP4 | hP4
    · obtain ⟨ht4, he4⟩ := flatten_slot1_y4_of_nonnegP h1 h2 h3 h4 h5 h6 h7 h8
        (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) he5 hP4
      exact close_all_lo ht4 he4
    · obtain ⟨hpush, he3915, hD3915⟩ := push_slot1_y4_C4_negP hC4.1 h2 h3 hC4.2.1 h5 hC4.2.2 h7 h8 hP4
      have hm := strip_111_hi y1 y2 y3 hC4.1 h2 h3 hC4.2.1 h5 hC4.2.2
        (by simp only [slotY_1hi, slotY_1lo]; exact he3915)
        (by simp only [slotY_1hi, slotY_1lo]; exact hD3915)
      simp only [slotY_1hi, slotY_1lo, slotD_1hi, slotD_1lo] at hm
      linarith
  · have hout4 : y1 ≤ 2.34 ∨ 2.26 ≤ y2 ∨ 2.26 ≤ y3 := by
      by_contra h; push Not at h; exact hC4 ⟨h.1.le, h.2.1.le, h.2.2.le⟩
    obtain ⟨ht4, he4⟩ := flatten_slot1_y4_outside_C4 h1 h2 h3 h4 h5 h6 h7 h8
      (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) he5 hout4
    exact close_all_lo ht4 he4

/-- **48-main-leaf Has140 replacement proof for `nliT11_7550003505_1_1_1`**. -/
theorem mainEstimate_7550003505_1_1_1_proved : mainEstimate_7550003505_1_1_1 := by
  apply r755Ineq_of_active 1 1 1
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 _hc4 _hc6 _hc5
  rw [r755D234_eq_1, r755D126_eq_1, r755D135_eq_1]
  suffices h : taum y1 y2 y3 y4 y5 y6 > 0.712 by linarith
  by_cases hC5 : 2.34 ≤ y2 ∧ y1 ≤ 2.26 ∧ y3 ≤ 2.26
  · -- Swap 1 ↔ 2 (maps C5 to C4)
    have he' : 0 ≤ eulerAX_t11 (y2 * y2) (y1 * y1) (y3 * y3) (y5 * y5) (y4 * y4) (y6 * y6) := by
      rw [eulerAX_swap12]; exact he0
    have hres := close_111_noC56 h3 h4 h1 h2 h5 h6 h9 h10 h7 h8 h11 h12 he'
      (Or.inl (by linarith [hC5.2.1])) (Or.inl (by linarith [hC5.2.2]))
    rwa [taum_swap12] at hres
  · by_cases hC6 : 2.34 ≤ y3 ∧ y1 ≤ 2.26 ∧ y2 ≤ 2.26
    · -- Swap 1 ↔ 3 (maps C6 to C4)
      have he' : 0 ≤ eulerAX_t11 (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) := by
        rw [eulerAX_swap13]; exact he0
      have hres := close_111_noC56 h5 h6 h3 h4 h1 h2 h11 h12 h9 h10 h7 h8 he'
        (Or.inl (by linarith [hC6.2.2])) (Or.inl (by linarith [hC6.2.1]))
      rwa [taum_swap13] at hres
    · have hout5 : y2 ≤ 2.34 ∨ 2.26 ≤ y1 ∨ 2.26 ≤ y3 := by
        by_contra h; push Not at h; exact hC5 ⟨h.1.le, h.2.1.le, h.2.2.le⟩
      have hout6 : y3 ≤ 2.34 ∨ 2.26 ≤ y1 ∨ 2.26 ≤ y2 := by
        by_contra h; push Not at h; exact hC6 ⟨h.1.le, h.2.1.le, h.2.2.le⟩
      exact close_111_noC56 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 hout5 hout6

end Kepler.Nli.Backport3.Close111
