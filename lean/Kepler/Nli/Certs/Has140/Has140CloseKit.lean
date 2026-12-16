/-
Kepler.Nli.Has140.Has140CloseKit — lane `t11-has140-w123-w1` (2026-12-10).

Shared closure kit used by `CloseW1`, `CloseW2`, and `CloseW3` to close all 18 remaining
`T11-nonhas1` debts (`7550003505_{i}_{j}_{k}` with `i,j,k ∈ {0,2,3,4}`):

1. `StripHolds s234 s126 s135 y1 y2 y3` + `S_3` permutation transports (`swap12`, `swap23`, `swap13`)
   and 5 universal `stripHolds_of_cert_*` lifters (handling `.none`, `.ord12`, `.ord23`, `.ord13`,
   `.ord123` directly from `checkStripTree = true`).
2. Exact 16 canonical `StripSlot` definitions matching `emit_has140.py` definitionally (`rfl`).
3. `EarLower s a b y D` + universal `close_from_earLowers` + `r755Ineq_of_active`.
4. All 4 slot routers (`4`, `3` m1/m2, `2` m1/m2/m3, `0` m1/m2/m3) lifted directly to
   `r755C*`/`r755D*` at all 3 ear positions (`234`, `126`, `135`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Has140.Has140Align

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace Kepler.Nli.Has140.CloseKit

open Kepler.Text
open Kepler.Nli.Has140
open Kepler.Nli.Has140.Core

/-! ## 1. `StripHolds`, `S_3` transports, and `SymMode` certificate lifters -/

theorem slotY_comm (s : StripSlot) (a b : ℝ) : slotY s a b = slotY s b a := by
  unfold slotY; ring

theorem slotD_comm (s : StripSlot) (a b : ℝ) : slotD s a b = slotD s b a := by
  unfold slotD muY_t11; ring

theorem cqrToR_thresh712 : cqrToR ⟨89, 124⟩ = (0.712 : ℝ) := by
  unfold cqrToR
  norm_num

/-- Universal flattened-strip goal over `[2, 2.52]^3` with threshold `0.712`. -/
def StripHolds (s234 s126 s135 : StripSlot) (y1 y2 y3 : ℝ) : Prop :=
  2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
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

theorem StripHolds.swap12 {s234 s126 s135 : StripSlot} {y1 y2 y3 : ℝ}
    (h : StripHolds s135 s126 s234 y2 y1 y3) :
    StripHolds s234 s126 s135 y1 y2 y3 := by
  intro h1 h1h h2 h2h h3 h3h heul hD
  have he' : 0 ≤ eulerAX_t11 (y2 * y2) (y1 * y1) (y3 * y3)
      (slotY s135 y1 y3 * slotY s135 y1 y3)
      (slotY s234 y2 y3 * slotY s234 y2 y3)
      (slotY s126 y2 y1 * slotY s126 y2 y1) := by
    rw [slotY_comm s126 y2 y1, eulerAX_swap12]; exact heul
  have hD' : 0 < deltaX (y2 * y2) (y1 * y1) (y3 * y3)
      (slotY s135 y1 y3 * slotY s135 y1 y3)
      (slotY s234 y2 y3 * slotY s234 y2 y3)
      (slotY s126 y2 y1 * slotY s126 y2 y1) := by
    rw [slotY_comm s126 y2 y1, deltaX_swap12]; exact hD
  have hm := h h2 h2h h1 h1h h3 h3h he' hD'
  rw [slotY_comm s126 y2 y1, taum_swap12, slotD_comm s126 y2 y1] at hm
  linarith

theorem StripHolds.swap23 {s234 s126 s135 : StripSlot} {y1 y2 y3 : ℝ}
    (h : StripHolds s234 s135 s126 y1 y3 y2) :
    StripHolds s234 s126 s135 y1 y2 y3 := by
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

theorem StripHolds.swap13 {s234 s126 s135 : StripSlot} {y1 y2 y3 : ℝ}
    (h : StripHolds s126 s234 s135 y3 y2 y1) :
    StripHolds s234 s126 s135 y1 y2 y3 := by
  intro h1 h1h h2 h2h h3 h3h heul hD
  have he' : 0 ≤ eulerAX_t11 (y3 * y3) (y2 * y2) (y1 * y1)
      (slotY s126 y2 y1 * slotY s126 y2 y1)
      (slotY s135 y3 y1 * slotY s135 y3 y1)
      (slotY s234 y3 y2 * slotY s234 y3 y2) := by
    rw [slotY_comm s126 y2 y1, slotY_comm s135 y3 y1, slotY_comm s234 y3 y2, eulerAX_swap13]
    exact heul
  have hD' : 0 < deltaX (y3 * y3) (y2 * y2) (y1 * y1)
      (slotY s126 y2 y1 * slotY s126 y2 y1)
      (slotY s135 y3 y1 * slotY s135 y3 y1)
      (slotY s234 y3 y2 * slotY s234 y3 y2) := by
    rw [slotY_comm s126 y2 y1, slotY_comm s135 y3 y1, slotY_comm s234 y3 y2, deltaX_swap13]
    exact hD
  have hm := h h3 h3h h2 h2h h1 h1h he' hD'
  rw [slotY_comm s126 y2 y1, slotY_comm s135 y3 y1, slotY_comm s234 y3 y2,
      taum_swap13, slotD_comm s126 y2 y1, slotD_comm s135 y3 y1, slotD_comm s234 y3 y2] at hm
  linarith

theorem StripHolds.all_swap12 {s234 s126 s135 : StripSlot}
    (h : ∀ y1 y2 y3, StripHolds s135 s126 s234 y1 y2 y3) :
    ∀ y1 y2 y3, StripHolds s234 s126 s135 y1 y2 y3 :=
  fun y1 y2 y3 => (h y2 y1 y3).swap12

theorem StripHolds.all_swap23 {s234 s126 s135 : StripSlot}
    (h : ∀ y1 y2 y3, StripHolds s234 s135 s126 y1 y2 y3) :
    ∀ y1 y2 y3, StripHolds s234 s126 s135 y1 y2 y3 :=
  fun y1 y2 y3 => (h y1 y3 y2).swap23

theorem StripHolds.all_swap13 {s234 s126 s135 : StripSlot}
    (h : ∀ y1 y2 y3, StripHolds s126 s234 s135 y1 y2 y3) :
    ∀ y1 y2 y3, StripHolds s234 s126 s135 y1 y2 y3 :=
  fun y1 y2 y3 => (h y3 y2 y1).swap13

private theorem stripHolds_of_cert_sym (p : StripParams) (sm : SymMode) (t : CoverTree3D)
    (hthr : p.thresh = ⟨89, 124⟩)
    (hcert : checkStripTree p sm t = true)
    {y1 y2 y3 : ℝ} (hsym : symModeHolds sm y1 y2 y3) :
    StripHolds p.st234 p.st126 p.st135 y1 y2 y3 := by
  intro h1 h1h h2 h2h h3 h3h heul hD
  have hcov := stripCover_sound p sm t hcert h1 h1h h2 h2h h3 h3h hsym heul hD
  rw [hthr, cqrToR_thresh712] at hcov
  exact hcov

theorem stripHolds_of_cert_none (p : StripParams) (t : CoverTree3D)
    (hthr : p.thresh = ⟨89, 124⟩)
    (hcert : checkStripTree p .none t = true) :
    ∀ y1 y2 y3, StripHolds p.st234 p.st126 p.st135 y1 y2 y3 :=
  fun _ _ _ => stripHolds_of_cert_sym p .none t hthr hcert trivial

theorem stripHolds_of_cert_ord13 (p : StripParams) (t : CoverTree3D)
    (hthr : p.thresh = ⟨89, 124⟩)
    (heq : p.st234 = p.st126)
    (hcert : checkStripTree p .ord13 t = true) :
    ∀ y1 y2 y3, StripHolds p.st234 p.st126 p.st135 y1 y2 y3 := by
  intro y1 y2 y3
  rcases le_total y1 y3 with h13 | h31
  · exact stripHolds_of_cert_sym p .ord13 t hthr hcert h13
  · have h := stripHolds_of_cert_sym p .ord13 t hthr hcert (y2 := y2) h31
    rw [heq] at h ⊢
    exact h.swap13

theorem stripHolds_of_cert_ord23 (p : StripParams) (t : CoverTree3D)
    (hthr : p.thresh = ⟨89, 124⟩)
    (heq : p.st126 = p.st135)
    (hcert : checkStripTree p .ord23 t = true) :
    ∀ y1 y2 y3, StripHolds p.st234 p.st126 p.st135 y1 y2 y3 := by
  intro y1 y2 y3
  rcases le_total y2 y3 with h23 | h32
  · exact stripHolds_of_cert_sym p .ord23 t hthr hcert h23
  · have h := stripHolds_of_cert_sym p .ord23 t hthr hcert (y1 := y1) h32
    rw [heq] at h ⊢
    exact h.swap23

theorem stripHolds_of_cert_ord12 (p : StripParams) (t : CoverTree3D)
    (hthr : p.thresh = ⟨89, 124⟩)
    (heq : p.st234 = p.st135)
    (hcert : checkStripTree p .ord12 t = true) :
    ∀ y1 y2 y3, StripHolds p.st234 p.st126 p.st135 y1 y2 y3 := by
  intro y1 y2 y3
  rcases le_total y1 y2 with h12 | h21
  · exact stripHolds_of_cert_sym p .ord12 t hthr hcert h12
  · have h := stripHolds_of_cert_sym p .ord12 t hthr hcert (y3 := y3) h21
    rw [heq] at h ⊢
    exact h.swap12

theorem stripHolds_of_cert_ord123 (p : StripParams) (t : CoverTree3D)
    (hthr : p.thresh = ⟨89, 124⟩)
    (h12 : p.st234 = p.st126) (h23 : p.st126 = p.st135)
    (hcert : checkStripTree p .ord123 t = true) :
    ∀ y1 y2 y3, StripHolds p.st234 p.st126 p.st135 y1 y2 y3 := by
  have hord : ∀ a b c : ℝ, a ≤ b → b ≤ c → StripHolds p.st135 p.st135 p.st135 a b c := by
    intro a b c hab hbc
    have h := stripHolds_of_cert_sym p .ord123 t hthr hcert ⟨hab, hbc⟩
    rw [h12, h23] at h
    exact h
  intro y1 y2 y3
  rw [h12, h23]
  rcases le_total y1 y2 with h12' | h21'
  · rcases le_total y2 y3 with h23' | h32'
    · exact hord y1 y2 y3 h12' h23'
    · rcases le_total y1 y3 with h13' | h31'
      · exact (hord y1 y3 y2 h13' h32').swap23
      · exact (hord y3 y1 y2 h31' h12').swap12.swap23
  · rcases le_total y1 y3 with h13' | h31'
    · exact (hord y2 y1 y3 h21' h13').swap12
    · rcases le_total y2 y3 with h23' | h32'
      · exact (hord y2 y3 y1 h23' h31').swap23.swap12
      · exact (hord y3 y2 y1 h32' h21').swap13

/-! ## 2. Exact 16 canonical `StripSlot` definitions (definitional match to `emit_has140.py`) -/

def slot_4    : StripSlot := ⟨⟨161, 99⟩, ⟨9, 19⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def slot_3    : StripSlot := ⟨⟨69, 99⟩, ⟨59, 99⟩, ⟨-1, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩
def slot_3a   : StripSlot := ⟨⟨63, 49⟩, ⟨1, 1⟩, ⟨-1, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩
def slot_3b   : StripSlot := ⟨⟨69, 99⟩, ⟨59, 99⟩, ⟨-1, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩⟩
def slot_2    : StripSlot := ⟨⟨301, 99⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩
def slot_2hi  : StripSlot := ⟨⟨33, 19⟩, ⟨17, 49⟩, ⟨-1, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩
def slot_2lo  : StripSlot := ⟨⟨301, 99⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-9, 4⟩, ⟨3, 0⟩⟩
def slot_2hi3 : StripSlot := ⟨⟨5, 3⟩, ⟨11, 24⟩, ⟨-1, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩⟩
def slot_2mid : StripSlot := ⟨⟨41, 19⟩, ⟨6, 24⟩, ⟨-1, 0⟩, ⟨31, 19⟩, ⟨109, 49⟩⟩
def slot_2lo3 : StripSlot := ⟨⟨301, 99⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-22, 4⟩, ⟨183, 49⟩⟩
def slot_0    : StripSlot := ⟨⟨47, 49⟩, ⟨27, 49⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def slot_0lo  : StripSlot := ⟨⟨133, 99⟩, ⟨49, 99⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def slot_0hi  : StripSlot := ⟨⟨47, 49⟩, ⟨27, 49⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def slot_0a   : StripSlot := ⟨⟨147, 99⟩, ⟨47, 99⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def slot_0b   : StripSlot := ⟨⟨119, 99⟩, ⟨51, 99⟩, ⟨-35, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def slot_0c   : StripSlot := ⟨⟨47, 49⟩, ⟨27, 49⟩, ⟨-17, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-! ## 3. `EarLower`, universal `r755Ineq_of_active`, and `close_from_earLowers` -/

/-- Lower-bound certificate on one ear `(a, b, y)` with term `D`. -/
def EarLower (s : StripSlot) (a b y D : ℝ) : Prop :=
  3.01 ≤ slotY s a b ∧ slotY s a b ≤ y ∧ slotD s a b ≤ D

theorem r755Ineq_of_active (i j k : ℕ)
    (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
      3.01 ≤ y4 → y4 ≤ 3.915 → 3.01 ≤ y5 → y5 ≤ 3.915 → 3.01 ≤ y6 → y6 ≤ 3.915 →
      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) →
      ¬ r755C234_t11 i y1 y2 y3 y4 y5 y6 →
      ¬ r755C126_t11 j y1 y2 y3 y4 y5 y6 →
      ¬ r755C135_t11 k y1 y2 y3 y4 y5 y6 →
      taum y1 y2 y3 y4 y5 y6 + r755D234_t11 i y1 y2 y3 y4 y5 y6 +
        r755D126_t11 j y1 y2 y3 y4 y5 y6 + r755D135_t11 k y1 y2 y3 y4 y5 y6 > 0.712) :
    r755Ineq_t11 i j k := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  by_cases he : yOfX eulerAX_t11 y1 y2 y3 y4 y5 y6 < 0
  · exact Or.inr (Or.inl he)
  by_cases hc4 : r755C234_t11 i y1 y2 y3 y4 y5 y6
  · exact Or.inr (Or.inr (Or.inl hc4))
  by_cases hc6 : r755C126_t11 j y1 y2 y3 y4 y5 y6
  · exact Or.inr (Or.inr (Or.inr (Or.inl hc6)))
  by_cases hc5 : r755C135_t11 k y1 y2 y3 y4 y5 y6
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5))))
  exact Or.inl (h y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    (le_of_not_gt he) hc4 hc6 hc5)

theorem close_from_earLowers
    {s234 s126 s135 : StripSlot} {y1 y2 y3 y4 y5 y6 D234 D126 D135 : ℝ}
    (h1 : 2 ≤ y1) (h2 : y1 ≤ 2.52) (h3 : 2 ≤ y2) (h4 : y2 ≤ 2.52)
    (h5 : 2 ≤ y3) (h6 : y3 ≤ 2.52) (h7 : 3.01 ≤ y4) (h8 : y4 ≤ 3.915)
    (h9 : 3.01 ≤ y5) (h10 : y5 ≤ 3.915) (h11 : 3.01 ≤ y6) (h12 : y6 ≤ 3.915)
    (he0 : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hde4 : 0 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4)
    (hde5 : 0 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4)
    (hde6 : 0 ≤ deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4)
    (h234 : EarLower s234 y2 y3 y4 D234)
    (h126 : EarLower s126 y1 y2 y6 D126)
    (h135 : EarLower s135 y1 y3 y5 D135)
    (hstrip : ∀ y1 y2 y3, StripHolds s234 s126 s135 y1 y2 y3) :
    taum y1 y2 y3 y4 y5 y6 + D234 + D126 + D135 > 0.712 := by
  obtain ⟨htaum, heulF, hDF⟩ := flatten_all3_ears
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h234.1 h234.2.1 h135.1 h135.2.1 h126.1 h126.2.1 he0 hde4 hde5 hde6
  have hm := hstrip y1 y2 y3 h1 h2 h3 h4 h5 h6 heulF hDF
  linarith [h234.2.2, h126.2.2, h135.2.2]

/-! ## 4. Position-independent slot routers producing `EarLower` -/

private theorem slotY_eval (s : StripSlot) (c0 c1 a b : ℝ)
    (h0 : cqrToR s.c0 = c0) (h1 : cqrToR s.c1 = c1) :
    slotY s a b = c0 + c1 * (a + b) := by
  unfold slotY; rw [h0, h1]

private theorem slotD_eval (s : StripSlot) (dSol s0 s1 a b : ℝ)
    (hd : cqrToR s.dSol = dSol) (h0 : cqrToR s.s0 = s0) (h1 : cqrToR s.s1 = s1) :
    slotD s a b = dSol * sol0 + muY_t11 2 a b * (s0 + s1 * (a + b)) := by
  unfold slotD; rw [hd, h0, h1]

private theorem cqr_eq {q : CQR} {r : ℝ} (h : (q.n : ℝ) / ((q.d : ℝ) + 1) = r) : cqrToR q = r := h

theorem earLower_slot4 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hlo : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hhi : deltaX 4 (a * a) (b * b) (y * y) 4 4 ≤ 16) :
    EarLower slot_4 a b y (0 - sol0) := by
  obtain ⟨hL1, hL2⟩ := route_slot4 ha1 ha2 hb1 hb2 hy1 hy2 hlo hhi
  have hY : slotY slot_4 a b = (161 / 100 : ℝ) + (45 / 100) * (a + b) := by
    unfold slotY slot_4 cqrToR; norm_num
  have hD : slotD slot_4 a b = 0 - sol0 := by
    unfold slotD slot_4 cqrToR; norm_num
  exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hD]⟩

theorem earLower_slot3_m1 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hlo : 16 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hhi : deltaX 4 (a * a) (b * b) (y * y) 4 4 ≤ 100) :
    EarLower slot_3 a b y
      (muY_t11 2 a b * ((1 / (4 + 10 : ℝ)) * (deltaX 4 (a * a) (b * b) (y * y) 4 4 - 4 * 4) + 4) - sol0) := by
  obtain ⟨hL1, hL2, hD⟩ := route_slot3_m1 ha1 ha2 hb1 hb2 hy1 hy2 hlo hhi
  have hY : slotY slot_3 a b = (69 / 100 : ℝ) + (59 / 100) * (a + b) := by
    unfold slotY slot_3 cqrToR; norm_num
  have hSD : slotD slot_3 a b = (-1 : ℝ) * sol0 + muY_t11 2 a b * 4 := by
    unfold slotD slot_3 cqrToR; norm_num
  exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩

theorem earLower_slot3_m2 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hlo : 16 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hhi : deltaX 4 (a * a) (b * b) (y * y) 4 4 ≤ 100) :
    let D3 := muY_t11 2 a b * ((1 / (4 + 10 : ℝ)) * (deltaX 4 (a * a) (b * b) (y * y) 4 4 - 4 * 4) + 4) - sol0
    EarLower slot_3a a b y D3 ∨ EarLower slot_3b a b y D3 := by
  rcases route_slot3_m2 ha1 ha2 hb1 hb2 hy1 hy2 hlo hhi with ⟨hL1, hL2, hD⟩ | ⟨hL1, hL2, hD⟩
  · left
    have hY : slotY slot_3a a b = (126 / 100 : ℝ) + (50 / 100) * (a + b) := by
      unfold slotY slot_3a cqrToR; norm_num
    have hSD : slotD slot_3a a b = (-1 : ℝ) * sol0 + muY_t11 2 a b * 4 := by
      unfold slotD slot_3a cqrToR; norm_num
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩
  · right
    have hY : slotY slot_3b a b = (69 / 100 : ℝ) + (59 / 100) * (a + b) := by
      unfold slotY slot_3b cqrToR; norm_num
    have hSD : slotD slot_3b a b = (-1 : ℝ) * sol0 + muY_t11 2 a b * 7 := by
      unfold slotD slot_3b cqrToR; norm_num
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩

theorem earLower_slot2_m1 {a b y : ℝ}
    (ha2 : a ≤ 2.52) (hb2 : b ≤ 2.52) (hy1 : 3.01 ≤ y)
    (hlo : 100 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4) :
    EarLower slot_2 a b y
      (muY_t11 2 a b * Real.sqrt (deltaX 4 (a * a) (b * b) (y * y) 4 4) - sol0) := by
  have hD := route_slot2_m1 ha2 hb2 hy1 hlo
  have hY : slotY slot_2 a b = (3.01 : ℝ) := by
    unfold slotY slot_2 cqrToR; norm_num
  have hSD : slotD slot_2 a b = (-1 : ℝ) * sol0 + muY_t11 2 a b * 10 := by
    unfold slotD slot_2 cqrToR; norm_num
  exact ⟨by rw [hY], by rw [hY]; exact hy1, by rw [hSD]; exact hD⟩

theorem earLower_slot2_m2 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hlo : 100 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4) :
    let D2 := muY_t11 2 a b * Real.sqrt (deltaX 4 (a * a) (b * b) (y * y) 4 4) - sol0
    EarLower slot_2hi a b y D2 ∨ EarLower slot_2lo a b y D2 := by
  rcases route_slot2_m2 ha1 ha2 hb1 hb2 hy1 hy2 hlo with ⟨hL1, hL2, hD⟩ | ⟨hL2, hD⟩
  · left
    have hY : slotY slot_2hi a b = (165 / 100 : ℝ) + (34 / 100) * (a + b) := by
      unfold slotY slot_2hi cqrToR; norm_num
    have hSD : slotD slot_2hi a b = (-1 : ℝ) * sol0 + muY_t11 2 a b * 10 := by
      unfold slotD slot_2hi cqrToR; norm_num
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩
  · right
    have hY : slotY slot_2lo a b = (3.01 : ℝ) := by
      unfold slotY slot_2lo cqrToR; norm_num
    have hSD : slotD slot_2lo a b = (-1 : ℝ) * sol0 + muY_t11 2 a b * ((-180 / 100 : ℝ) + (300 / 100) * (a + b)) := by
      unfold slotD slot_2lo cqrToR; norm_num
    exact ⟨by rw [hY], by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩

theorem earLower_slot2_m3 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hlo : 100 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4) :
    let D2 := muY_t11 2 a b * Real.sqrt (deltaX 4 (a * a) (b * b) (y * y) 4 4) - sol0
    EarLower slot_2hi3 a b y D2 ∨ EarLower slot_2mid a b y D2 ∨ EarLower slot_2lo3 a b y D2 := by
  rcases route_slot2_m3 ha1 ha2 hb1 hb2 hy1 hy2 hlo with ⟨hL1, hL2, hD⟩ | ⟨hL1, hL2, hD⟩ | ⟨hL2, hD⟩
  · left
    have hY : slotY slot_2hi3 a b = (125 / 100 : ℝ) + (44 / 100) * (a + b) := by
      unfold slotY slot_2hi3 cqrToR; norm_num
    have hSD : slotD slot_2hi3 a b = (-1 : ℝ) * sol0 + muY_t11 2 a b * 10 := by
      unfold slotD slot_2hi3 cqrToR; norm_num
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩
  · right; left
    have hY : slotY slot_2mid a b = (205 / 100 : ℝ) + (24 / 100) * (a + b) := by
      unfold slotY slot_2mid cqrToR; norm_num
    have hSD : slotD slot_2mid a b = (-1 : ℝ) * sol0 + muY_t11 2 a b * ((155 / 100 : ℝ) + (218 / 100) * (a + b)) := by
      unfold slotD slot_2mid cqrToR; norm_num
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩
  · right; right
    have hY : slotY slot_2lo3 a b = (3.01 : ℝ) := by
      unfold slotY slot_2lo3 cqrToR; norm_num
    have hSD : slotD slot_2lo3 a b = (-1 : ℝ) * sol0 + muY_t11 2 a b * ((-440 / 100 : ℝ) + (366 / 100) * (a + b)) := by
      unfold slotD slot_2lo3 cqrToR; norm_num
    exact ⟨by rw [hY], by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩

theorem earLower_slot0_m1 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde4 : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde6 : deltaX ((2.52 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4 ≤ 0) :
    EarLower slot_0 a b y (flatTermX_t11 (edge2FlatDX1_t11 0 (a * a) (b * b) (y * y) 4 4)) := by
  obtain ⟨hL1, hL2, hD⟩ := route_slot0_m1 ha1 ha2 hb1 hb2 hy1 hy2 hde4 hde6
  have hY : slotY slot_0 a b = (94 / 100 : ℝ) + (54 / 100) * (a + b) := by
    unfold slotY slot_0 cqrToR; norm_num
  have hSD : slotD slot_0 a b = (-1 : ℝ) * sol0 := by
    unfold slotD slot_0 cqrToR; norm_num
  exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩

theorem earLower_slot0_m2 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde4 : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde6 : deltaX ((2.52 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4 ≤ 0) :
    let D0 := flatTermX_t11 (edge2FlatDX1_t11 0 (a * a) (b * b) (y * y) 4 4)
    EarLower slot_0lo a b y D0 ∨ EarLower slot_0hi a b y D0 := by
  rcases route_slot0_m2 ha1 ha2 hb1 hb2 hy1 hy2 hde4 hde6 with ⟨hL1, hL2, hD⟩ | ⟨hL1, hL2, hD⟩
  · left
    have hY : slotY slot_0lo a b = (133 / 100 : ℝ) + (49 / 100) * (a + b) := by
      unfold slotY slot_0lo cqrToR; norm_num
    have hSD : slotD slot_0lo a b = (-1 : ℝ) * sol0 := by
      unfold slotD slot_0lo cqrToR; norm_num
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩
  · right
    have hY : slotY slot_0hi a b = (94 / 100 : ℝ) + (54 / 100) * (a + b) := by
      unfold slotY slot_0hi cqrToR; norm_num
    have hSD : slotD slot_0hi a b = (-1 / 2 : ℝ) * sol0 := by
      unfold slotD slot_0hi cqrToR; norm_num
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩

theorem earLower_slot0_m3 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde4 : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde6 : deltaX ((2.52 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4 ≤ 0) :
    let D0 := flatTermX_t11 (edge2FlatDX1_t11 0 (a * a) (b * b) (y * y) 4 4)
    EarLower slot_0a a b y D0 ∨ EarLower slot_0b a b y D0 ∨ EarLower slot_0c a b y D0 := by
  rcases route_slot0_m3 ha1 ha2 hb1 hb2 hy1 hy2 hde4 hde6 with ⟨hL1, hL2, hD⟩ | ⟨hL1, hL2, hD⟩ | ⟨hL1, hL2, hD⟩
  · left
    have hY : slotY slot_0a a b = (147 / 100 : ℝ) + (47 / 100) * (a + b) := by
      unfold slotY slot_0a cqrToR; norm_num
    have hSD : slotD slot_0a a b = (-1 : ℝ) * sol0 := by
      unfold slotD slot_0a cqrToR; norm_num
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩
  · right; left
    have hY : slotY slot_0b a b = (119 / 100 : ℝ) + (51 / 100) * (a + b) := by
      unfold slotY slot_0b cqrToR; norm_num
    have hSD : slotD slot_0b a b = (-35 / 52 : ℝ) * sol0 := by
      unfold slotD slot_0b cqrToR; norm_num
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩
  · right; right
    have hY : slotY slot_0c a b = (94 / 100 : ℝ) + (54 / 100) * (a + b) := by
      unfold slotY slot_0c cqrToR; norm_num
    have hSD : slotD slot_0c a b = (-17 / 52 : ℝ) * sol0 := by
      unfold slotD slot_0c cqrToR; norm_num
    exact ⟨by rw [hY]; exact hL1, by rw [hY]; exact hL2, by rw [hSD]; exact hD⟩

/-! ## 5. Direct `r755C*`/`r755D*` algebraic normalizers for positions `234`, `126`, `135` -/

theorem delta126x_eq (s y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (delta126x_t11 s 4 4) y1 y2 y3 y4 y5 y6 =
      deltaX s (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := by
  unfold yOfX delta126x_t11 deltaX; ring

theorem delta135x_eq (s y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (delta135x_t11 s 4 4) y1 y2 y3 y4 y5 y6 =
      deltaX s (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by
  unfold yOfX delta135x_t11 deltaX; ring

theorem delta234x_eq (s y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (delta234x_t11 s 4 4) y1 y2 y3 y4 y5 y6 =
      deltaX s (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := rfl

private theorem sqrt_two_mul_two : Real.sqrt ((2 : ℝ) * 2) = 2 :=
  Real.sqrt_mul_self (by norm_num)

theorem r755D234_eq_0 (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D234_t11 0 y1 y2 y3 y4 y5 y6 =
      flatTermX_t11 (edge2FlatDX1_t11 0 (y2 * y2) (y3 * y3) (y4 * y4) 4 4) := rfl

theorem r755D126_eq_0 (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D126_t11 0 y1 y2 y3 y4 y5 y6 =
      flatTermX_t11 (edge2FlatDX1_t11 0 (y1 * y1) (y2 * y2) (y6 * y6) 4 4) := rfl

theorem r755D135_eq_0 (y1 y2 y3 y4 y5 y6 : ℝ) :
    r755D135_t11 0 y1 y2 y3 y4 y5 y6 =
      flatTermX_t11 (edge2FlatDX1_t11 0 (y1 * y1) (y3 * y3) (y5 * y5) 4 4) := rfl

theorem r755D234_eq_2 {y1 y2 y3 y4 y5 y6 : ℝ} (h2 : 0 ≤ y2) (h3 : 0 ≤ y3) :
    r755D234_t11 2 y1 y2 y3 y4 y5 y6 =
      muY_t11 2 y2 y3 * Real.sqrt (deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4) - sol0 := by
  unfold r755D234_t11 yOfX mud234xV1_t11
  rw [Real.sqrt_mul_self h2, Real.sqrt_mul_self h3]
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4]; rfl

theorem r755D126_eq_2 {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) :
    r755D126_t11 2 y1 y2 y3 y4 y5 y6 =
      muY_t11 2 y1 y2 * Real.sqrt (deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4) - sol0 := by
  dsimp only [r755D126_t11, yOfX, mud126xV1_t11]
  rw [Real.sqrt_mul_self h1, Real.sqrt_mul_self h2]
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4]
  have hd : delta126x_t11 4 4 4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := delta126x_eq 4 y1 y2 y3 y4 y5 y6
  rw [hd]; rfl

theorem r755D135_eq_2 {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 ≤ y1) (h3 : 0 ≤ y3) :
    r755D135_t11 2 y1 y2 y3 y4 y5 y6 =
      muY_t11 2 y1 y3 * Real.sqrt (deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4) - sol0 := by
  dsimp only [r755D135_t11, yOfX, mud135xV1_t11]
  rw [Real.sqrt_mul_self h1, Real.sqrt_mul_self h3]
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4]
  have hd : delta135x_t11 4 4 4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := delta135x_eq 4 y1 y2 y3 y4 y5 y6
  rw [hd]; rfl

theorem r755D234_eq_3 {y1 y2 y3 y4 y5 y6 : ℝ} (h2 : 0 ≤ y2) (h3 : 0 ≤ y3) :
    r755D234_t11 3 y1 y2 y3 y4 y5 y6 =
      muY_t11 2 y2 y3 * ((1 / (4 + 10 : ℝ)) * (deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4 - 4 * 4) + 4) - sol0 := by
  dsimp only [r755D234_t11, yOfX, mudLs234x_t11, mu6X_t11]
  rw [sqrt_two_mul_two, Real.sqrt_mul_self h2, Real.sqrt_mul_self h3]
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4]; rfl

theorem r755D126_eq_3 {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) :
    r755D126_t11 3 y1 y2 y3 y4 y5 y6 =
      muY_t11 2 y1 y2 * ((1 / (4 + 10 : ℝ)) * (deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 - 4 * 4) + 4) - sol0 := by
  dsimp only [r755D126_t11, yOfX, mudLs126x_t11, mu6X_t11]
  rw [sqrt_two_mul_two, Real.sqrt_mul_self h1, Real.sqrt_mul_self h2]
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4]
  have hd : delta126x_t11 4 4 4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := delta126x_eq 4 y1 y2 y3 y4 y5 y6
  rw [hd]; rfl

theorem r755D135_eq_3 {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 ≤ y1) (h3 : 0 ≤ y3) :
    r755D135_t11 3 y1 y2 y3 y4 y5 y6 =
      muY_t11 2 y1 y3 * ((1 / (4 + 10 : ℝ)) * (deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 - 4 * 4) + 4) - sol0 := by
  dsimp only [r755D135_t11, yOfX, mudLs135x_t11, mu6X_t11]
  rw [sqrt_two_mul_two, Real.sqrt_mul_self h1, Real.sqrt_mul_self h3]
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4]
  have hd : delta135x_t11 4 4 4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := delta135x_eq 4 y1 y2 y3 y4 y5 y6
  rw [hd]; rfl

/-! ## 6. Guard extractors (`¬ r755C*` → active `deltaX` bounds) -/

theorem active234_0 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C234_t11 0 y1 y2 y3 y4 y5 y6) :
    0 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4 ∧
    deltaX ((2.52 : ℝ) ^ 2) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 ≤ 0 := by
  dsimp only [r755C234_t11] at hc
  exact ⟨le_of_not_gt (fun h => hc (Or.inl h)), le_of_not_gt (fun h => hc (Or.inr h))⟩

theorem active126_0 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C126_t11 0 y1 y2 y3 y4 y5 y6) :
    0 ≤ deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 ∧
    deltaX ((2.52 : ℝ) ^ 2) (y1 * y1) (y2 * y2) (y6 * y6) 4 4 ≤ 0 := by
  dsimp only [r755C126_t11] at hc
  rw [delta126x_eq, delta126x_eq] at hc
  exact ⟨le_of_not_gt (fun h => hc (Or.inl h)), le_of_not_gt (fun h => hc (Or.inr h))⟩

theorem active135_0 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C135_t11 0 y1 y2 y3 y4 y5 y6) :
    0 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 ∧
    deltaX ((2.52 : ℝ) ^ 2) (y1 * y1) (y3 * y3) (y5 * y5) 4 4 ≤ 0 := by
  dsimp only [r755C135_t11] at hc
  rw [delta135x_eq, delta135x_eq] at hc
  exact ⟨le_of_not_gt (fun h => hc (Or.inl h)), le_of_not_gt (fun h => hc (Or.inr h))⟩

theorem active234_2 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C234_t11 2 y1 y2 y3 y4 y5 y6) :
    100 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
  dsimp only [r755C234_t11] at hc
  exact le_of_not_gt hc

theorem active126_2 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C126_t11 2 y1 y2 y3 y4 y5 y6) :
    100 ≤ deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := by
  dsimp only [r755C126_t11] at hc
  rw [delta126x_eq] at hc
  exact le_of_not_gt hc

theorem active135_2 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C135_t11 2 y1 y2 y3 y4 y5 y6) :
    100 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by
  dsimp only [r755C135_t11] at hc
  rw [delta135x_eq] at hc
  exact le_of_not_gt hc

theorem active234_3 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C234_t11 3 y1 y2 y3 y4 y5 y6) :
    16 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4 ∧
    deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4 ≤ 100 := by
  dsimp only [r755C234_t11] at hc
  exact ⟨le_of_not_gt (fun h => hc (Or.inl h)), le_of_not_gt (fun h => hc (Or.inr h))⟩

theorem active126_3 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C126_t11 3 y1 y2 y3 y4 y5 y6) :
    16 ≤ deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 ∧
    deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 ≤ 100 := by
  dsimp only [r755C126_t11] at hc
  rw [delta126x_eq] at hc
  exact ⟨le_of_not_gt (fun h => hc (Or.inl h)), le_of_not_gt (fun h => hc (Or.inr h))⟩

theorem active135_3 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C135_t11 3 y1 y2 y3 y4 y5 y6) :
    16 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 ∧
    deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 ≤ 100 := by
  dsimp only [r755C135_t11] at hc
  rw [delta135x_eq] at hc
  exact ⟨le_of_not_gt (fun h => hc (Or.inl h)), le_of_not_gt (fun h => hc (Or.inr h))⟩

theorem active234_4 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C234_t11 4 y1 y2 y3 y4 y5 y6) :
    0 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4 ∧
    deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4 ≤ 16 := by
  dsimp only [r755C234_t11] at hc
  exact ⟨le_of_not_gt (fun h => hc (Or.inl h)), le_of_not_gt (fun h => hc (Or.inr h))⟩

theorem active126_4 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C126_t11 4 y1 y2 y3 y4 y5 y6) :
    0 ≤ deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 ∧
    deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 ≤ 16 := by
  dsimp only [r755C126_t11] at hc
  rw [delta126x_eq] at hc
  exact ⟨le_of_not_gt (fun h => hc (Or.inl h)), le_of_not_gt (fun h => hc (Or.inr h))⟩

theorem active135_4 {y1 y2 y3 y4 y5 y6 : ℝ} (hc : ¬ r755C135_t11 4 y1 y2 y3 y4 y5 y6) :
    0 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 ∧
    deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 ≤ 16 := by
  dsimp only [r755C135_t11] at hc
  rw [delta135x_eq] at hc
  exact ⟨le_of_not_gt (fun h => hc (Or.inl h)), le_of_not_gt (fun h => hc (Or.inr h))⟩

end Kepler.Nli.Has140.CloseKit
