/-
Kepler.Nli.RestCompact.CloseW1A — Unconditional True-Standard-Three Closure
of W1 Group A (`nliTskRIBCYXUsym`, `nliTskIYOUOBFsym`, plus `dX_box_pos_tsk`,
`tBox_del_of_tsk`, `v4_fermat_cascade_5_gen`).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.CombinatorsW0
public import Kepler.Nli.Certs.RestCompact.Shards.nliTskRIBCYXUsym
public import Kepler.Nli.Certs.RestCompact.Shards.nliTskIYOUOBFsym
public import Kepler.Nli.Engines.RestCompact.Analytic56Bridge

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW1A

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0

set_option autoImplicit false
set_option Elab.async false

private def deltaXInt (a1 a2 a3 a4 a5 a6 : Int) : Int :=
  a1 * a4 * (-a1 + a2 + a3 - a4 + a5 + a6) +
    a2 * a5 * (a1 - a2 + a3 + a4 - a5 + a6) +
    a3 * a6 * (a1 + a2 - a3 + a4 + a5 - a6) -
    a2 * a3 * a4 - a1 * a3 * a5 - a1 * a2 * a6 - a4 * a5 * a6

private theorem deltaX_div_scale {D : Nat} (hD : 0 < D) (a1 a2 a3 a4 a5 a6 : Int) :
    deltaX ((a1 : ℝ) / D) ((a2 : ℝ) / D) ((a3 : ℝ) / D) ((a4 : ℝ) / D) ((a5 : ℝ) / D) ((a6 : ℝ) / D) =
      ((deltaXInt a1 a2 a3 a4 a5 a6 : Int) : ℝ) / (D : ℝ) ^ 3 := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  unfold deltaX deltaXInt; push_cast; field_simp [hD0]

private def checkDeltaXCorners (l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 : Int) : Bool :=
  [l1, u1].all fun a1 => [l2, u2].all fun a2 => [l3, u3].all fun a3 =>
  [l4, u4].all fun a4 => [l5, u5].all fun a5 => [l6, u6].all fun a6 =>
    decide (0 < deltaXInt a1 a2 a3 a4 a5 a6)

private theorem checkDeltaXCorners_sound {D : Nat} (hD : 0 < D) {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 : Int}
    (hc : checkDeltaXCorners l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 = true) :
    ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (a1 = (l1 : ℝ) / D ∨ a1 = (u1 : ℝ) / D) → (a2 = (l2 : ℝ) / D ∨ a2 = (u2 : ℝ) / D) →
      (a3 = (l3 : ℝ) / D ∨ a3 = (u3 : ℝ) / D) → (a4 = (l4 : ℝ) / D ∨ a4 = (u4 : ℝ) / D) →
      (a5 = (l5 : ℝ) / D ∨ a5 = (u5 : ℝ) / D) → (a6 = (l6 : ℝ) / D ∨ a6 = (u6 : ℝ) / D) →
      0 < deltaX a1 a2 a3 a4 a5 a6 := by
  simp only [checkDeltaXCorners, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
  intro a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
  have pick : ∀ {x : ℝ} {l u : Int}, (x = (l : ℝ) / D ∨ x = (u : ℝ) / D) → ∃ k : Int, (k = l ∨ k = u) ∧ x = (k : ℝ) / D :=
    fun {x} {l} {u} h => h.elim (fun e => ⟨l, Or.inl rfl, e⟩) (fun e => ⟨u, Or.inr rfl, e⟩)
  obtain ⟨k1, hk1, rfl⟩ := pick h1; obtain ⟨k2, hk2, rfl⟩ := pick h2; obtain ⟨k3, hk3, rfl⟩ := pick h3
  obtain ⟨k4, hk4, rfl⟩ := pick h4; obtain ⟨k5, hk5, rfl⟩ := pick h5; obtain ⟨k6, hk6, rfl⟩ := pick h6
  rw [deltaX_div_scale hD]
  have hpos : 0 < deltaXInt k1 k2 k3 k4 k5 k6 := of_decide_eq_true (hc k1 hk1 k2 hk2 k3 hk3 k4 hk4 k5 hk5 k6 hk6)
  exact div_pos (by exact_mod_cast hpos) (by positivity)

/-! ## 0. Decidable Box Checkers & Concave-Corner `deltaXY > 0` for `Tsk` Boxes -/

private def qrLeRat (q : OxI.QR) (num : Int) (den : Nat) : Bool := decide (q.n * den ≤ num * (q.d + 1))
private def ratLeQr (num : Int) (den : Nat) (q : OxI.QR) : Bool := decide (num * (q.d + 1) ≤ q.n * den)

private theorem qrLeRat_sound {q : OxI.QR} {num : Int} {den : Nat} (hd : 0 < den)
    (h : qrLeRat q num den = true) : (qrToQ q : ℝ) ≤ (num : ℝ) / den := by
  have h1 : q.n * den ≤ num * (q.d + 1) := of_decide_eq_true h
  rw [qrToQ_toR, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

private theorem ratLeQr_sound {q : OxI.QR} {num : Int} {den : Nat} (hd : 0 < den)
    (h : ratLeQr num den q = true) : (num : ℝ) / den ≤ (qrToQ q : ℝ) := by
  have h1 : num * (q.d + 1) ≤ q.n * den := of_decide_eq_true h
  rw [qrToQ_toR, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

private def checkBoxTsk (b : CBox6) (lo0N : Int) (lo0D : Nat) (hi0N : Int) (hi0D : Nat) : Bool :=
  ratLeQr lo0N lo0D (b.lo 0) && qrLeRat (b.hi 0) hi0N hi0D &&
  (List.finRange 6).all fun i => ratLeQr 2 1 (b.lo i) && (if i == 0 then true else qrLeRat (b.hi i) 15397 6250)

private theorem checkBoxTsk_sound {b : CBox6} {lo0N hi0N : Int} {lo0D hi0D : Nat}
    (hloD : 0 < lo0D) (hhiD : 0 < hi0D) (h : checkBoxTsk b lo0N lo0D hi0N hi0D = true) :
    (lo0N : ℝ) / lo0D ≤ (qrToQ (b.lo 0) : ℝ) ∧ (qrToQ (b.hi 0) : ℝ) ≤ (hi0N : ℝ) / hi0D ∧
    (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ)) ∧
    (∀ i : Fin 6, i ≠ 0 → (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) := by
  simp only [checkBoxTsk, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨ratLeQr_sound hloD h.1.1, qrLeRat_sound hhiD h.1.2,
    fun i => by have := ratLeQr_sound (by norm_num) (h.2 i (List.mem_finRange i)).1; norm_num at this; linarith,
    fun i hi => by have hc := (h.2 i (List.mem_finRange i)).2; have hne : (i == 0) = false := beq_false_of_ne hi
                   simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc; exact qrLeRat_sound (by norm_num) hc⟩

private def checkBoxLm (lm : Fin 6 → Bool) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => if lm i then qrLeRat (b.hi i) 63 25 else ratLeQr 63 25 (b.lo i)

private theorem checkBoxLm_sound {cfg : RestFormulaCfg} {b : CBox6} (h : checkBoxLm cfg.lmMask b = true) :
    ∀ x : Fin 6 → ℝ, (tBox b).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i := fun x hx i => by
  simp only [checkBoxLm, List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  have hxi := hx i; simp only [tBox] at hxi
  cases hm : cfg.lmMask i <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · have h1 := ratLeQr_sound (by norm_num) hi; norm_num at h1; linarith [two_h0_rat]
  · have h1 := qrLeRat_sound (by norm_num) hi; norm_num at h1; linarith [two_h0_rat]

private def checkSubBox (b : CBox6) (loN : Fin 6 → Int) (loD : Fin 6 → Nat)
    (hiN : Fin 6 → Int) (hiD : Fin 6 → Nat) : Bool :=
  (List.finRange 6).all fun i =>
    decide (0 < loD i ∧ 0 < hiD i) && qrLeRat (b.lo i) (loN i) (loD i) && ratLeQr (hiN i) (hiD i) (b.hi i)

private theorem tBox_mem_of_check {b : CBox6} {loN hiN : Fin 6 → Int} {loD hiD : Fin 6 → Nat}
    (h : checkSubBox b loN loD hiN hiD = true)
    {x : Fin 6 → ℝ} (hx : ∀ i, (loN i : ℝ) / loD i ≤ x i ∧ x i ≤ (hiN i : ℝ) / hiD i) : (tBox b).mem x := by
  simp only [checkSubBox, List.all_eq_true, Bool.and_eq_true] at h
  intro i
  have hi := h i (List.mem_finRange i)
  obtain ⟨hD1, hD2⟩ := of_decide_eq_true hi.1.1
  exact ⟨le_trans (qrLeRat_sound hD1 hi.1.2) (hx i).1,
         le_trans (hx i).2 (ratLeQr_sound hD2 hi.2)⟩

private def checkPinWings (S : Finset (Fin 6)) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => if (i == 1 || i == 2 || i == 4 || i == 5) && !(i ∈ S) then qrLeRat (b.hi i) 2 1 else true

private theorem checkPinWings_sound {S : Finset (Fin 6)} {b : CBox6} (h : checkPinWings S b = true) :
    ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (b.hi i) : ℝ) ≤ 2 := fun i hi hni => by
  simp only [checkPinWings, List.all_eq_true] at h
  have hc := h i (List.mem_finRange i)
  have hb : ((i == 1 || i == 2 || i == 4 || i == 5) && !decide (i ∈ S)) = true := by
    rcases hi with rfl | rfl | rfl | rfl <;> simp [hni]
  simp only [hb, ↓reduceIte] at hc; have := qrLeRat_sound (by norm_num) hc; norm_num at this; linarith

private theorem deltaX_concave_1 (x2 x3 x4 x5 x6 a b x : ℝ)
    (hx4 : 0 ≤ x4) (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) :
    min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤ deltaX x x2 x3 x4 x5 x6 := by
  have hid : (b - a) * deltaX x x2 x3 x4 x5 x6 - (b - x) * deltaX a x2 x3 x4 x5 x6 -
      (x - a) * deltaX b x2 x3 x4 x5 x6 = x4 * (b - a) * (x - a) * (b - x) := by unfold deltaX; ring
  have hnn : 0 ≤ x4 * (b - a) * (x - a) * (b - x) := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab.le; have : 0 ≤ x - a := sub_nonneg.mpr hax
    have : 0 ≤ b - x := sub_nonneg.mpr hxb; positivity
  nlinarith [min_le_left (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6),
             min_le_right (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6)]

private theorem deltaX_pos_box_4_8001_607 (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1l : 4 ≤ x1) (h1h : x1 ≤ 8.001)
    (h2l : 4 ≤ x2) (h2h : x2 ≤ 6.07) (h3l : 4 ≤ x3) (h3h : x3 ≤ 6.07)
    (h4l : 4 ≤ x4) (h4h : x4 ≤ 6.07) (h5l : 4 ≤ x5) (h5h : x5 ≤ 6.07)
    (h6l : 4 ≤ x6) (h6h : x6 ≤ 6.07) : 0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hs2 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a2 a3 a1 a5 a6 a4 := by intros; unfold deltaX; ring
  have hs3 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a3 a1 a2 a6 a4 a5 := by intros; unfold deltaX; ring
  have hs4 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a4 a3 a5 a1 a6 a2 := by intros; unfold deltaX; ring
  have hs5 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a5 a1 a6 a2 a4 a3 := by intros; unfold deltaX; ring
  have hs6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a6 a2 a4 a3 a5 a1 := by intros; unfold deltaX; ring
  have step : ∀ a1 a2 a3 a4 a5 a6 : ℝ, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) → (a3 = 4 ∨ a3 = 6.07) →
      (a4 = 4 ∨ a4 = 6.07) → (a5 = 4 ∨ a5 = 6.07) → (a6 = 4 ∨ a6 = 6.07) → deltaX a1 a2 a3 a4 a5 a6 > 0 := by
    have hc := checkDeltaXCorners_sound (D := 1000) (by norm_num)
      (by decide : checkDeltaXCorners 4000 8001 4000 6070 4000 6070 4000 6070 4000 6070 4000 6070 = true)
    intro a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
    have hn4 : (4 : ℝ) = (4000 : Int) / (1000 : Nat) := by norm_num
    have hn8 : (8.001 : ℝ) = (8001 : Int) / (1000 : Nat) := by norm_num
    have hn6 : (6.07 : ℝ) = (6070 : Int) / (1000 : Nat) := by norm_num
    simp only [hn4, hn8, hn6] at h1 h2 h3 h4 h5 h6
    exact hc a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
  have c6 : ∀ a1 a2 a3 a4 a5, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) → (a3 = 4 ∨ a3 = 6.07) →
      (a4 = 4 ∨ a4 = 6.07) → (a5 = 4 ∨ a5 = 6.07) → deltaX a1 a2 a3 a4 a5 x6 > 0 := fun a1 a2 a3 a4 a5 h1 h2 h3 h4 h5 => by
    rw [hs6]; exact lt_of_lt_of_le (lt_min (by rw [← hs6]; exact step a1 a2 a3 a4 a5 4 h1 h2 h3 h4 h5 (Or.inl rfl))
      (by rw [← hs6]; exact step a1 a2 a3 a4 a5 6.07 h1 h2 h3 h4 h5 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ 4 6.07 x6 (by rcases h3 with rfl | rfl <;> norm_num) h6l h6h (by norm_num))
  have c5 : ∀ a1 a2 a3 a4, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) → (a3 = 4 ∨ a3 = 6.07) →
      (a4 = 4 ∨ a4 = 6.07) → deltaX a1 a2 a3 a4 x5 x6 > 0 := fun a1 a2 a3 a4 h1 h2 h3 h4 => by
    rw [hs5]; exact lt_of_lt_of_le (lt_min (by rw [← hs5]; exact c6 a1 a2 a3 a4 4 h1 h2 h3 h4 (Or.inl rfl))
      (by rw [← hs5]; exact c6 a1 a2 a3 a4 6.07 h1 h2 h3 h4 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ 4 6.07 x5 (by rcases h2 with rfl | rfl <;> norm_num) h5l h5h (by norm_num))
  have c4 : ∀ a1 a2 a3, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) → (a3 = 4 ∨ a3 = 6.07) →
      deltaX a1 a2 a3 x4 x5 x6 > 0 := fun a1 a2 a3 h1 h2 h3 => by
    rw [hs4]; exact lt_of_lt_of_le (lt_min (by rw [← hs4]; exact c5 a1 a2 a3 4 h1 h2 h3 (Or.inl rfl))
      (by rw [← hs4]; exact c5 a1 a2 a3 6.07 h1 h2 h3 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ 4 6.07 x4 (by rcases h1 with rfl | rfl <;> norm_num) h4l h4h (by norm_num))
  have c3 : ∀ a1 a2, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) → deltaX a1 a2 x3 x4 x5 x6 > 0 := fun a1 a2 h1 h2 => by
    rw [hs3]; exact lt_of_lt_of_le (lt_min (by rw [← hs3]; exact c4 a1 a2 4 h1 h2 (Or.inl rfl))
      (by rw [← hs3]; exact c4 a1 a2 6.07 h1 h2 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ 4 6.07 x3 (by linarith) h3l h3h (by norm_num))
  have c2 : ∀ a1, (a1 = 4 ∨ a1 = 8.001) → deltaX a1 x2 x3 x4 x5 x6 > 0 := fun a1 h1 => by
    rw [hs2]; exact lt_of_lt_of_le (lt_min (by rw [← hs2]; exact c3 a1 4 h1 (Or.inl rfl))
      (by rw [← hs2]; exact c3 a1 6.07 h1 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ 4 6.07 x2 (by linarith) h2l h2h (by norm_num))
  exact lt_of_lt_of_le (lt_min (c2 4 (Or.inl rfl)) (c2 8.001 (Or.inr rfl)))
    (deltaX_concave_1 x2 x3 x4 x5 x6 4 8.001 x1 (by linarith) h1l h1h (by norm_num))

theorem dX_box_pos_tsk {x : Fin 6 → ℝ}
    (h0l : (2 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (hw : ∀ i : Fin 6, i ≠ 0 → (2 : ℝ) ≤ x i ∧ x i ≤ 15397 / 6250) :
    0 < deltaXY x := by
  unfold deltaXY
  have hwsq : ∀ i : Fin 6, i ≠ 0 → 4 ≤ x i * x i ∧ x i * x i ≤ 6.07 := fun i hi => by
    have h := hw i hi; exact ⟨by nlinarith only [h.1], by nlinarith only [h.1, h.2]⟩
  exact deltaX_pos_box_4_8001_607 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
    (by nlinarith only [h0l]) (by nlinarith only [h0l, h0h]) (hwsq 1 (by decide)).1 (hwsq 1 (by decide)).2 (hwsq 2 (by decide)).1 (hwsq 2 (by decide)).2
    (hwsq 3 (by decide)).1 (hwsq 3 (by decide)).2 (hwsq 4 (by decide)).1 (hwsq 4 (by decide)).2
    (hwsq 5 (by decide)).1 (hwsq 5 (by decide)).2

theorem tBox_del_of_tsk {b : CBox6}
    (h0l : (2 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ)) (h0h : (qrToQ (b.hi 0) : ℝ) ≤ 22627417 / 8000000)
    (hlo : ∀ i : Fin 6, i ≠ 0 → (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, i ≠ 0 → (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) :
    ∀ x : Fin 6 → ℝ, (tBox b).mem x → 0 < deltaXY x := fun _ hx =>
  dX_box_pos_tsk (le_trans h0l (hx 0).1) (le_trans (hx 0).2 h0h)
    (fun i hi => ⟨le_trans (hlo i hi) (hx i).1, le_trans (hx i).2 (hhi i hi)⟩)

/-- General 5-wing `{1,2,3,4,5}` `V4` downward-Fermat cascade with arbitrary lower bound `lo4 ≥ 2`
on `y4` and arbitrary upper bound `hiw ≤ 2*hminus` on all 5 wings. -/
theorem v4_fermat_cascade_5_gen (cfg : RestFormulaCfg) (y1 lo4 hiw : ℝ)
    (hlo4 : 2 ≤ lo4) (hhiw2 : 2 ≤ hiw) (hlo4_hiw : lo4 ≤ hiw) (hhiw_hm : hiw ≤ 2 * hminus)
    (h1l : 2 ≤ y1) (h1h : y1 ≤ 22627417 / 8000000)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm_w : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 3 = true ∧
      cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hfbase : 0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 2))
    (hf6 : ∀ y6, 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 y6) ∨ 0 < restDerivTarget 5 cfg (vec6 y1 2 2 lo4 2 y6))
    (hf56 : ∀ y5 y6, 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 lo4 y5 y6) ∨ (∃ k ∈ ({4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 lo4 y5 y6)))
    (hf36 : ∀ y3 y6, 2 < y3 → y3 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 2 y6) ∨ (∃ k ∈ ({2, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 lo4 2 y6)))
    (hf35 : ∀ y3 y5, 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 2) ∨ (∃ k ∈ ({2, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 lo4 y5 2)))
    (hf356 : ∀ y3 y5 y6, 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 y6) ∨ (∃ k ∈ ({2, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 lo4 y5 y6)))
    (hf2356 : ∀ y2 y3 y5 y6, 2 < y2 → y2 ≤ hiw → 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 lo4 y5 y6) ∨ (∃ k ∈ ({1, 2, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 lo4 y5 y6)))
    (hf4 : ∀ y4, lo4 < y4 → y4 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) ∨ 0 < restDerivTarget 3 cfg (vec6 y1 2 2 y4 2 2))
    (hf46 : ∀ y4 y6, lo4 < y4 → y4 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) ∨ (∃ k ∈ ({3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 2 y6)))
    (hf456 : ∀ y4 y5 y6, lo4 < y4 → y4 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) ∨ (∃ k ∈ ({3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 y5 y6)))
    (hf346 : ∀ y3 y4 y6, 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) ∨ (∃ k ∈ ({2, 3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 2 y6)))
    (hf345 : ∀ y3 y4 y5, 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw → 2 < y5 → y5 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) ∨ (∃ k ∈ ({2, 3, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 2)))
    (hf3456 : ∀ y3 y4 y5 y6, 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) ∨ (∃ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 y6)))
    (hf23456 : ∀ y2 y3 y4 y5 y6, 2 < y2 → y2 ≤ hiw → 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw →
      2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨ (∃ k ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 y4 y5 y6))) :
    ∀ y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ hiw → 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw →
      2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) := by
  let loA : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i = 3 then lo4 else 2
  have hP_v4 : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → ∀ x, 0 < restGamma4F cfg (permAct p x) → 0 < restGamma4F cfg x :=
    fun p hp x h => by rwa [restGamma4F_perm_V4 cfg p hp x] at h
  have hvec : ∀ z : Fin 6 → ℝ, z = vec6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z => by funext i; fin_cases i <;> rfl
  have hrun : ∀ (S : Finset (Fin 6)), 0 ∉ S →
      (∀ k ∈ S, ∀ a2 a3 a4 a5 a6,
        (if (1 : Fin 6) ∈ S then 2 ≤ a2 ∧ a2 ≤ hiw else a2 = 2) →
        (if (2 : Fin 6) ∈ S then 2 ≤ a3 ∧ a3 ≤ hiw else a3 = 2) →
        (if (3 : Fin 6) ∈ S then lo4 ≤ a4 ∧ a4 ≤ hiw else a4 = lo4) →
        (if (4 : Fin 6) ∈ S then 2 ≤ a5 ∧ a5 ≤ hiw else a5 = 2) →
        (if (5 : Fin 6) ∈ S then 2 ≤ a6 ∧ a6 ≤ hiw else a6 = 2) →
        vec6 y1 a2 a3 a4 a5 a6 k = loA k → 0 < restGamma4F cfg (vec6 y1 a2 a3 a4 a5 a6)) →
      (∀ a2 a3 a4 a5 a6,
        (if (1 : Fin 6) ∈ S then 2 < a2 ∧ a2 ≤ hiw else a2 = 2) →
        (if (2 : Fin 6) ∈ S then 2 < a3 ∧ a3 ≤ hiw else a3 = 2) →
        (if (3 : Fin 6) ∈ S then lo4 < a4 ∧ a4 ≤ hiw else a4 = lo4) →
        (if (4 : Fin 6) ∈ S then 2 < a5 ∧ a5 ≤ hiw else a5 = 2) →
        (if (5 : Fin 6) ∈ S then 2 < a6 ∧ a6 ≤ hiw else a6 = 2) →
        0 < restGamma4F cfg (vec6 y1 a2 a3 a4 a5 a6) ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg (vec6 y1 a2 a3 a4 a5 a6))) →
      ∀ a2 a3 a4 a5 a6,
        (if (1 : Fin 6) ∈ S then 2 ≤ a2 ∧ a2 ≤ hiw else a2 = 2) →
        (if (2 : Fin 6) ∈ S then 2 ≤ a3 ∧ a3 ≤ hiw else a3 = 2) →
        (if (3 : Fin 6) ∈ S then lo4 ≤ a4 ∧ a4 ≤ hiw else a4 = lo4) →
        (if (4 : Fin 6) ∈ S then 2 ≤ a5 ∧ a5 ≤ hiw else a5 = 2) →
        (if (5 : Fin 6) ∈ S then 2 ≤ a6 ∧ a6 ≤ hiw else a6 = 2) →
        0 < restGamma4F cfg (vec6 y1 a2 a3 a4 a5 a6) := by
    intro S h0S hfaces hbulk a2 a3 a4 a5 a6 ha2 ha3 ha4 ha5 ha6
    let hi : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i ∈ S then hiw else loA i
    have hdel_z : ∀ z : Fin 6 → ℝ, (∀ i, loA i ≤ z i ∧ z i ≤ hi i) → 0 < deltaXY z := fun z hz => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz 0).1)
      exact dX_box_pos_tsk (by linarith) (by linarith) fun i hi0 => by
        have hzi := hz i; by_cases hi0' : i = 0
        · exact absurd hi0' hi0
        · simp only [loA, hi, ite_eq_right hi0'] at hzi
          exact ⟨by split_ifs at hzi <;> linarith, by split_ifs at hzi <;> linarith [two_hminus_hi_rat]⟩
    have hpos_z : ∀ z : Fin 6 → ℝ, (∀ i, loA i ≤ z i ∧ z i ≤ hi i) → ∀ i, 0 < z i := fun z hz i => by
      have hzi := (hz i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [loA, Fin.reduceEq, ↓reduceIte] at hzi <;> linarith
    have hlm_z : ∀ z : Fin 6 → ℝ, (∀ i, loA i ≤ z i ∧ z i ≤ hi i) → ∀ i, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun z hz i => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz 0).1)
      have hzi := (hz i).2
      by_cases hi0 : i = 0
      · subst hi0; rwa [hz0]
      · have hi_w : cfg.lmMask i = true := by
          fin_cases i <;> first | exact absurd rfl hi0 | exact hlm_w.1 | exact hlm_w.2.1 | exact hlm_w.2.2.1 | exact hlm_w.2.2.2.1 | exact hlm_w.2.2.2.2
        simp only [loA, hi, ite_eq_right hi0] at hzi
        simp only [hi_w, ↓reduceIte]
        split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
    have hcoord : ∀ {z : Fin 6 → ℝ} (hz : ∀ i, loA i ≤ z i ∧ z i ≤ hi i) (i : Fin 6), i ≠ 0 →
        if i ∈ S then loA i ≤ z i ∧ z i ≤ hiw else z i = loA i := fun hz i hi0 => by
      have hzi := hz i; by_cases hS : i ∈ S <;> simp only [hi, hi0, hS, ↓reduceIte] at hzi ⊢
      · exact hzi
      · exact le_antisymm hzi.2 hzi.1
    have hcoord_gt : ∀ {z : Fin 6 → ℝ} (hz : ∀ i, loA i ≤ z i ∧ z i ≤ hi i) (hgt : ∀ k ∈ S, loA k < z k) (i : Fin 6), i ≠ 0 →
        if i ∈ S then loA i < z i ∧ z i ≤ hiw else z i = loA i := fun hz hgt i hi0 => by
      have hzi := hz i; by_cases hS : i ∈ S <;> simp only [hi, hi0, hS, ↓reduceIte] at hzi ⊢
      · exact ⟨hgt i hS, hzi.2⟩
      · exact le_antisymm hzi.2 hzi.1
    have hres := pos_of_downward_fermat_left (S := S) (a := loA) (b := hi) (G := fun _ => False)
      (restGamma4F_continuousOn cfg (fun z hz i => hpos_z z (fun j => hz j (Set.mem_univ j)) i)
        (fun z hz => hdel_z z (fun j => hz j (Set.mem_univ j))))
      (fun _ _ _ _ _ h => False.elim h)
      (fun k hkS z hz hzk => by
        have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz 0).1)
        have hzeq : z = vec6 y1 (z 1) (z 2) (z 3) (z 4) (z 5) := by rw [← hz0]; exact hvec z
        rw [hzeq] at hzk ⊢
        exact Or.inl (hfaces k hkS (z 1) (z 2) (z 3) (z 4) (z 5)
          (by simpa [loA] using hcoord hz 1 (by decide)) (by simpa [loA] using hcoord hz 2 (by decide))
          (by simpa [loA] using hcoord hz 3 (by decide)) (by simpa [loA] using hcoord hz 4 (by decide))
          (by simpa [loA] using hcoord hz 5 (by decide)) hzk))
      (fun z hz hgt => by
        have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz 0).1)
        have hzeq : z = vec6 y1 (z 1) (z 2) (z 3) (z 4) (z 5) := by rw [← hz0]; exact hvec z
        rcases hbulk (z 1) (z 2) (z 3) (z 4) (z 5)
          (by simpa [loA] using hcoord_gt hz hgt 1 (by decide)) (by simpa [loA] using hcoord_gt hz hgt 2 (by decide))
          (by simpa [loA] using hcoord_gt hz hgt 3 (by decide)) (by simpa [loA] using hcoord_gt hz hgt 4 (by decide))
          (by simpa [loA] using hcoord_gt hz hgt 5 (by decide)) with hF | ⟨k, hkS, hD⟩
        · exact Or.inl (by rwa [hzeq])
        · have hlmk : cfg.lmMask k = true := by
            rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hkS h0S
            · exact hlm_w.1
            · exact hlm_w.2.1
            · exact hlm_w.2.2.1
            · exact hlm_w.2.2.2.1
            · exact hlm_w.2.2.2.2
          exact Or.inr (Or.inr ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z),
            restGamma4F_hasDerivWithinAt_axis k cfg z (hpos_z z hz) (hdel_z z hz) (hlm_z z hz) (fun h => by rw [hlmk] at h; cases h),
            div_pos (by rwa [hzeq]) (Real.sqrt_pos.mpr (hdel_z z hz))⟩))
      (vec6 y1 a2 a3 a4 a5 a6) (fun i => by
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [loA, hi, vec6]
        · by_cases hS : (1 : Fin 6) ∈ S <;> simp [loA, hi, vec6, hS] at ha2 ⊢ <;> simp [ha2]
        · by_cases hS : (2 : Fin 6) ∈ S <;> simp [loA, hi, vec6, hS] at ha3 ⊢ <;> simp [ha3]
        · by_cases hS : (3 : Fin 6) ∈ S <;> simp [loA, hi, vec6, hS] at ha4 ⊢ <;> simp [ha4]
        · by_cases hS : (4 : Fin 6) ∈ S <;> simp [loA, hi, vec6, hS] at ha5 ⊢ <;> simp [ha5]
        · by_cases hS : (5 : Fin 6) ∈ S <;> simp [loA, hi, vec6, hS] at ha6 ⊢ <;> simp [ha6])
    exact hres.resolve_right False.elim
  -- y4 = lo4 layer (4-wing cascade)
  have c5 : ∀ y6, 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 y6) := fun y6 h6l h6h =>
    hrun {5} (by decide)
      (fun k hk _ _ _ _ _ h1 h2 h3 h4 _ hzk => by
        simp at hk; subst hk; simp [loA, vec6] at h1 h2 h3 h4 hzk; rw [h1, h2, h3, h4, hzk]; exact hfbase)
      (fun _ _ _ _ a6 h1 h2 h3 h4 h5 => by
        simp at h1 h2 h3 h4 h5; rw [h1, h2, h3, h4]; exact (hf6 a6 h5.1 h5.2).imp id fun hD => ⟨5, by simp, hD⟩)
      2 2 lo4 2 y6 (by simp) (by simp) (by simp) (by simp) (by simpa using ⟨h6l, h6h⟩)
  have c4 : ∀ y5, 2 ≤ y5 → y5 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 lo4 y5 2) := fun y5 h5l h5h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact c5 y5 h5l h5h)
  have c2 : ∀ y3, 2 ≤ y3 → y3 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 lo4 2 2) := fun y3 h3l h3h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact c5 y3 h3l h3h)
  have c45 : ∀ y5 y6, 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 lo4 y5 y6) := fun y5 y6 h5l h5h h6l h6h =>
    hrun {4, 5} (by decide)
      (fun k hk _ _ _ a5 a6 h1 h2 h3 h4 h5 hzk => by
        simp at hk h1 h2 h3 h4 h5; rw [h1, h2, h3]
        rcases hk with rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
        · exact c5 a6 h5.1 h5.2
        · exact c4 a5 h4.1 h4.2)
      (fun _ _ _ a5 a6 h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; rw [h1, h2, h3]; exact hf56 a5 a6 h4.1 h4.2 h5.1 h5.2)
      2 2 lo4 y5 y6 (by simp) (by simp) (by simp) (by simpa using ⟨h5l, h5h⟩) (by simpa using ⟨h6l, h6h⟩)
  have c25 : ∀ y3 y6, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 lo4 2 y6) := fun y3 y6 h3l h3h h6l h6h =>
    hrun {2, 5} (by decide)
      (fun k hk _ a3 _ _ a6 h1 h2 h3 h4 h5 hzk => by
        simp at hk h1 h2 h3 h4 h5; rw [h1, h3, h4]
        rcases hk with rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
        · exact c5 a6 h5.1 h5.2
        · exact c2 a3 h2.1 h2.2)
      (fun _ a3 _ _ a6 h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; rw [h1, h3, h4]; exact hf36 a3 a6 h2.1 h2.2 h5.1 h5.2)
      2 y3 lo4 2 y6 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simp) (by simp) (by simpa using ⟨h6l, h6h⟩)
  have c24 : ∀ y3 y5, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 2) := fun y3 y5 h3l h3h h5l h5h =>
    hrun {2, 4} (by decide)
      (fun k hk _ a3 _ a5 _ h1 h2 h3 h4 h5 hzk => by
        simp at hk h1 h2 h3 h4 h5; rw [h1, h3, h5]
        rcases hk with rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
        · exact c4 a5 h4.1 h4.2
        · exact c2 a3 h2.1 h2.2)
      (fun _ a3 _ a5 _ h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; rw [h1, h3, h5]; exact hf35 a3 a5 h2.1 h2.2 h4.1 h4.2)
      2 y3 lo4 y5 2 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simp) (by simpa using ⟨h5l, h5h⟩) (by simp)
  have c245 : ∀ y3 y5 y6, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 y6) :=
    fun y3 y5 y6 h3l h3h h5l h5h h6l h6h =>
    hrun {2, 4, 5} (by decide)
      (fun k hk _ a3 _ a5 a6 h1 h2 h3 h4 h5 hzk => by
        simp at hk h1 h2 h3 h4 h5; rw [h1, h3]
        rcases hk with rfl | rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
        · exact c45 a5 a6 h4.1 h4.2 h5.1 h5.2
        · exact c25 a3 a6 h2.1 h2.2 h5.1 h5.2
        · exact c24 a3 a5 h2.1 h2.2 h4.1 h4.2)
      (fun _ a3 _ a5 a6 h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; rw [h1, h3]; exact hf356 a3 a5 a6 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2)
      2 y3 lo4 y5 y6 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simp) (by simpa using ⟨h5l, h5h⟩) (by simpa using ⟨h6l, h6h⟩)
  have hy4eq : ∀ y2 y3 y5 y6, 2 ≤ y2 → y2 ≤ hiw → 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 lo4 y5 y6) := fun y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h =>
    hrun {1, 2, 4, 5} (by decide)
      (fun k hk a2 a3 _ a5 a6 h1 h2 h3 h4 h5 hzk => by
        simp at hk h1 h2 h3 h4 h5; rw [h3]
        rcases hk with rfl | rfl | rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
        · exact c245 a3 a5 a6 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
        · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact c245 a2 a6 a5 h1.1 h1.2 h5.1 h5.2 h4.1 h4.2)
        · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact c245 a6 a2 a3 h5.1 h5.2 h1.1 h1.2 h2.1 h2.2)
        · exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact c245 a5 a3 a2 h4.1 h4.2 h2.1 h2.2 h1.1 h1.2))
      (fun a2 a3 _ a5 a6 h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; rw [h3]; exact hf2356 a2 a3 a5 a6 h1.1 h1.2 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2)
      y2 y3 lo4 y5 y6 (by simpa using ⟨h2l, h2h⟩) (by simpa using ⟨h3l, h3h⟩) (by simp) (by simpa using ⟨h5l, h5h⟩) (by simpa using ⟨h6l, h6h⟩)
  -- y4-free layer (7 canonical faces)
  have c3 : ∀ y4, lo4 ≤ y4 → y4 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) := fun y4 h4l h4h =>
    hrun {3} (by decide)
      (fun k hk _ _ _ _ _ h1 h2 _ h4 h5 hzk => by
        simp at hk; subst hk; simp [loA, vec6] at h1 h2 h4 h5 hzk; rw [h1, h2, hzk, h4, h5]; exact hfbase)
      (fun _ _ a4 _ _ h1 h2 h3 h4 h5 => by
        simp at h1 h2 h3 h4 h5; rw [h1, h2, h4, h5]; exact (hf4 a4 h3.1 h3.2).imp id fun hD => ⟨3, by simp, hD⟩)
      2 2 y4 2 2 (by simp) (by simp) (by simpa using ⟨h4l, h4h⟩) (by simp) (by simp)
  have c35 : ∀ y4 y6, lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) := fun y4 y6 h4l h4h h6l h6h =>
    hrun {3, 5} (by decide)
      (fun k hk _ _ a4 _ a6 h1 h2 h3 h4 h5 hzk => by
        simp at hk h1 h2 h3 h4 h5; rw [h1, h2, h4]
        rcases hk with rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
        · exact c5 a6 h5.1 h5.2
        · exact c3 a4 h3.1 h3.2)
      (fun _ _ a4 _ a6 h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; rw [h1, h2, h4]; exact hf46 a4 a6 h3.1 h3.2 h5.1 h5.2)
      2 2 y4 2 y6 (by simp) (by simp) (by simpa using ⟨h4l, h4h⟩) (by simp) (by simpa using ⟨h6l, h6h⟩)
  have c34 : ∀ y4 y5, lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 2) := fun y4 y5 h4l h4h h5l h5h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact c35 y4 y5 h4l h4h h5l h5h)
  have c23 : ∀ y3 y4, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 2) := fun y3 y4 h3l h3h h4l h4h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact c35 y4 y3 h4l h4h h3l h3h)
  have c345 : ∀ y4 y5 y6, lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) :=
    fun y4 y5 y6 h4l h4h h5l h5h h6l h6h =>
    hrun {3, 4, 5} (by decide)
      (fun k hk _ _ a4 a5 a6 h1 h2 h3 h4 h5 hzk => by
        simp at hk h1 h2 h3 h4 h5; rw [h1, h2]
        rcases hk with rfl | rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
        · exact c45 a5 a6 h4.1 h4.2 h5.1 h5.2
        · exact c35 a4 a6 h3.1 h3.2 h5.1 h5.2
        · exact c34 a4 a5 h3.1 h3.2 h4.1 h4.2)
      (fun _ _ a4 a5 a6 h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; rw [h1, h2]; exact hf456 a4 a5 a6 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2)
      2 2 y4 y5 y6 (by simp) (by simp) (by simpa using ⟨h4l, h4h⟩) (by simpa using ⟨h5l, h5h⟩) (by simpa using ⟨h6l, h6h⟩)
  have c235 : ∀ y3 y4 y6, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) :=
    fun y3 y4 y6 h3l h3h h4l h4h h6l h6h =>
    hrun {2, 3, 5} (by decide)
      (fun k hk _ a3 a4 _ a6 h1 h2 h3 h4 h5 hzk => by
        simp at hk h1 h2 h3 h4 h5; rw [h1, h4]
        rcases hk with rfl | rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
        · exact c35 a4 a6 h3.1 h3.2 h5.1 h5.2
        · exact c25 a3 a6 h2.1 h2.2 h5.1 h5.2
        · exact c23 a3 a4 h2.1 h2.2 h3.1 h3.2)
      (fun _ a3 a4 _ a6 h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; rw [h1, h4]; exact hf346 a3 a4 a6 h2.1 h2.2 h3.1 h3.2 h5.1 h5.2)
      2 y3 y4 2 y6 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simpa using ⟨h4l, h4h⟩) (by simp) (by simpa using ⟨h6l, h6h⟩)
  have c234 : ∀ y3 y4 y5, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) :=
    fun y3 y4 y5 h3l h3h h4l h4h h5l h5h =>
    hrun {2, 3, 4} (by decide)
      (fun k hk _ a3 a4 a5 _ h1 h2 h3 h4 h5 hzk => by
        simp at hk h1 h2 h3 h4 h5; rw [h1, h5]
        rcases hk with rfl | rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
        · exact c34 a4 a5 h3.1 h3.2 h4.1 h4.2
        · exact c24 a3 a5 h2.1 h2.2 h4.1 h4.2
        · exact c23 a3 a4 h2.1 h2.2 h3.1 h3.2)
      (fun _ a3 a4 a5 _ h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; rw [h1, h5]; exact hf345 a3 a4 a5 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2)
      2 y3 y4 y5 2 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simpa using ⟨h4l, h4h⟩) (by simpa using ⟨h5l, h5h⟩) (by simp)
  have c2345 : ∀ y3 y4 y5 y6, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) := fun y3 y4 y5 y6 h3l h3h h4l h4h h5l h5h h6l h6h =>
    hrun {2, 3, 4, 5} (by decide)
      (fun k hk _ a3 a4 a5 a6 h1 h2 h3 h4 h5 hzk => by
        simp at hk h1 h2 h3 h4 h5; rw [h1]
        rcases hk with rfl | rfl | rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
        · exact c345 a4 a5 a6 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
        · exact c245 a3 a5 a6 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
        · exact c235 a3 a4 a6 h2.1 h2.2 h3.1 h3.2 h5.1 h5.2
        · exact c234 a3 a4 a5 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2)
      (fun _ a3 a4 a5 a6 h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; rw [h1]; exact hf3456 a3 a4 a5 a6 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2)
      2 y3 y4 y5 y6 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simpa using ⟨h4l, h4h⟩) (by simpa using ⟨h5l, h5h⟩) (by simpa using ⟨h6l, h6h⟩)
  intro y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact hrun {1, 2, 3, 4, 5} (by decide)
    (fun k hk a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 hzk => by
      simp at hk h1 h2 h3 h4 h5
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [loA, vec6] at hzk <;> rw [hzk]
      · exact c2345 a3 a4 a5 a6 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
      · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact c2345 a2 a4 a6 a5 h1.1 h1.2 h3.1 h3.2 h5.1 h5.2 h4.1 h4.2)
      · exact hy4eq a2 a3 a5 a6 h1.1 h1.2 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
      · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact c2345 a6 a4 a2 a3 h5.1 h5.2 h3.1 h3.2 h1.1 h1.2 h2.1 h2.2)
      · exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact c2345 a5 a4 a3 a2 h4.1 h4.2 h3.1 h3.2 h2.1 h2.2 h1.1 h1.2))
    (fun a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 => by simp at h1 h2 h3 h4 h5; exact hf23456 a2 a3 a4 a5 a6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2)
    y2 y3 y4 y5 y6 (by simpa using ⟨h2l, h2h⟩) (by simpa using ⟨h3l, h3h⟩) (by simpa using ⟨h4l, h4h⟩) (by simpa using ⟨h5l, h5h⟩) (by simpa using ⟨h6l, h6h⟩)

private theorem fermat_v4_norad2_face_eval_noMC_analytic (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (ords : List (Fin 6 × Fin 6))
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [] ords .v4 root tree = true)
    (hnoMC : restTreeNoMonoConcave tree = true)
    (hS_sub : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hord_inv : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (∃ q ∈ ords, permAct p x q.1 < permAct p x q.2) → (∃ q ∈ ords, x q.1 < x q.2))
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hdel : ∀ x : Fin 6 → ℝ, (tBox root).mem x → 0 < deltaXY x)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → (∀ k ∈ S, 2 < x k) →
      ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
       (∃ q ∈ ords, x q.1 < x q.2)) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ 2) ∨
    ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨ (∃ q ∈ ords, x q.1 < x q.2))
  have hsym_step : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal x := by
    intro p hp x _ hpx hGp
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | ⟨hmem, hF⟩ | ⟨k, hkS, hD⟩ | hord
      · exact Or.inl ⟨p k, hpres k hkS, hle⟩
      · exact Or.inr (Or.inl ⟨hmem, by rwa [restGamma4F_perm_V4 cfg p hp x] at hF⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p k, hpres k hkS, by
          rwa [restDerivTarget_perm_V4_all k cfg p hp (fun i => by rcases hp with rfl | rfl | rfl <;> fin_cases i <;> simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]) x] at hD⟩))
      · exact Or.inr (Or.inr (Or.inr (hord_inv p hp x hord)))
    · push Not at hpres; obtain ⟨k, hkS, hpk_not⟩ := hpres
      have hp_invol : ∀ i : Fin 6, p (p i) = i := fun i => by rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
      have hpk_wing : p k = 1 ∨ p k = 2 ∨ p k = 4 ∨ p k = 5 := by
        rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6] at hpk_not ⊢
        all_goals exact absurd hkS hpk_not
      have hpx_pk := (hpx (p k)).2
      rw [show permAct p x (p k) = x k by unfold permAct; rw [hp_invol k]] at hpx_pk
      exact Or.inl ⟨k, hkS, le_trans hpx_pk (hpin (p k) hpk_wing hpk_not)⟩
  have hmain := restSpec_tree_sound_goal_noMC_analytic specs [] ords .v4 root tree Goal hchk hnoMC
    (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo) hdel
    (fun s hs => by
      have := hlm_root s hs
      cases s with
      | gamma4 _ => exact this
      | deriv _ _ => trivial
      | _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨_, hcg, _⟩ | hord
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hkS, hFpos⟩))
        · exact Or.inr (Or.inl ⟨hs, hFpos⟩)
      · cases hcg
      · exact Or.inr (Or.inr (Or.inr hord)))
    ⟨hsym_step cOxIdx1 (Or.inl rfl), hsym_step cOxIdx2 (Or.inr (Or.inl rfl)), hsym_step cOxIdx3 (Or.inr (Or.inr rfl))⟩
  intro x hx hgt
  rcases hmain x hx (fun h => absurd rfl h) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

private theorem eval_v4_noMC_tsk (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (specs : List RestDagSpec) (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [] [] .v4 box tree = true)
    (hnoMC : restTreeNoMonoConcave tree = true)
    (hS : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (box.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hs : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (h0l : (2 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ)) (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 22627417 / 8000000)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, i ≠ 0 → (qrToQ (box.hi i) : ℝ) ≤ 15397 / 6250)
    (hlm_box : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox box).mem x → ∀ i : Fin 6, if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) (hgt : ∀ k ∈ S, 2 < x k) :
    0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) := by
  rcases fermat_v4_norad2_face_eval_noMC_analytic cfg S [] specs box tree hok hnoMC hS hpin hlm_v4 hs
    (fun _ _ _ ⟨_, h, _⟩ => by cases h) hlo (tBox_del_of_tsk h0l h0h (fun i _ => hlo i) hhi) hlm_box x hx hgt with ⟨_, hF⟩ | hD | ⟨_, ho, _⟩
  · exact Or.inl hF
  · exact Or.inr hD
  · cases ho

private theorem eval_g4_v4_tsk (cfg : RestFormulaCfg) (sym : SymGroupKind) (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAnalytic56 [.gamma4 cfg] [] [] sym box tree = true)
    (hbt : checkBoxTsk box 2 1 22627417 8000000 = true) (hlm : checkBoxLm cfg.lmMask box = true)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) : 0 < restGamma4F cfg x := by
  obtain ⟨h0l, h0h, hlo, hhi⟩ := checkBoxTsk_sound (by norm_num) (by norm_num) hbt
  have hp : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ z, RestTreeGoal [restGamma4F cfg] [] [] (permAct p z) → RestTreeGoal [restGamma4F cfg] [] [] z := fun p hp z hz => by
    rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hF; subst hF
      exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by rwa [restGamma4F_perm_V4 cfg p hp z] at hFp⟩
    · cases hcg
    · cases ho
  have hsym : SymInvariant sym (RestTreeGoal [restGamma4F cfg] [] []) := by
    cases sym with
    | id => trivial
    | v4 => exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr rfl))⟩
    | z2_12_45 => exact hp cOxIdx1 (Or.inl rfl)
    | z2_14_25 => exact hp cOxIdx2 (Or.inr (Or.inl rfl))
    | z2_15_24 => exact hp cOxIdx3 (Or.inr (Or.inr rfl))
  rcases restGamma4_tree_sound_analytic cfg [] [] sym box tree hok (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo)
    (tBox_del_of_tsk (by norm_num at h0l; linarith) h0h (fun i _ => hlo i) hhi)
    (checkBoxLm_sound hlm) hsym x hx (fun h => absurd rfl h) with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hFp
  · cases hcg
  · cases ho

/-! ## 3. `nliTskRIBCYXUsym` -/

private noncomputable def cfgTsk (b0 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 true true true true true, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private theorem cfgTsk_eq (b0 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfgTsk b0) (vec6 y1 y2 y3 y4 y5 y6) = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  unfold restGamma4F cfgTsk; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num

private def ribOrds : List (Fin 6 × Fin 6) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
   (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨5, by decide⟩)]

private theorem ribOrds_v4_inv (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (x : Fin 6 → ℝ) (h : ∃ q ∈ ribOrds, permAct p x q.1 < permAct p x q.2) :
    ∃ q ∈ ribOrds, x q.1 < x q.2 := by
  obtain ⟨q, hq, hlt⟩ := h
  simp only [ribOrds, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
    simp only [permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6] at hlt <;>
    first | exact ⟨(0, 1), by simp [ribOrds], hlt⟩ | exact ⟨(0, 2), by simp [ribOrds], hlt⟩
          | exact ⟨(0, 3), by simp [ribOrds], hlt⟩ | exact ⟨(0, 4), by simp [ribOrds], hlt⟩
          | exact ⟨(0, 5), by simp [ribOrds], hlt⟩

theorem nliTskRIBCYXUsym : bank_TSKAJXYRIBCYXUsym := by
  open Kepler.Nli.RestCompact.Shards.nliTskRIBCYXUsym in
  unfold bank_TSKAJXYRIBCYXUsym
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases ho1 : y1 < y2; · exact Or.inr (Or.inl ho1)
  by_cases ho2 : y1 < y3; · exact Or.inr (Or.inr (Or.inl ho2))
  by_cases ho3 : y1 < y4; · exact Or.inr (Or.inr (Or.inr (Or.inl ho3)))
  by_cases ho4 : y1 < y5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ho4))))
  by_cases ho5 : y1 < y6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ho5)))))
  have hle1 := le_of_not_gt ho1; have hle2 := le_of_not_gt ho2; have hle3 := le_of_not_gt ho3
  have hle4 := le_of_not_gt ho4; have hle5 := le_of_not_gt ho5
  let cfg := cfgTsk true
  have h1_rng : ((2001 : Int) : ℝ) / (1000 : Nat) ≤ y1 ∧ y1 ≤ ((15397 : Int) : ℝ) / (6250 : Nat) :=
    ⟨by push_cast; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
  have h2_rng : ((2 : Int) : ℝ) / (1 : Nat) ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ ((2 : Int) : ℝ) / (1 : Nat) := by norm_num
  have hev_rib : ∀ (S : Finset (Fin 6)) (b1 b2 b3 b4 b5 : Bool) (specs : List RestDagSpec) (b : CBox6) (t : RestTree),
      checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [] ribOrds .v4 b t = true → restTreeNoMonoConcave t = true →
      (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) → checkPinWings S b = true →
      (b1 = decide ((1 : Fin 6) ∈ S) ∧ b2 = decide ((2 : Fin 6) ∈ S) ∧ b3 = decide ((3 : Fin 6) ∈ S) ∧
       b4 = decide ((4 : Fin 6) ∈ S) ∧ b5 = decide ((5 : Fin 6) ∈ S)) →
      (∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg) →
      checkBoxTsk b 2 1 15397 6250 = true →
      checkSubBox b (vec6 2001 2 2 2 2 2) (vec6 1000 1 1 1 1 1)
        (vec6 15397 (if b1 then 15397 else 2) (if b2 then 15397 else 2)
          (if b3 then 15397 else 2) (if b4 then 15397 else 2) (if b5 then 15397 else 2))
        (vec6 6250 (if b1 then 6250 else 1) (if b2 then 6250 else 1)
          (if b3 then 6250 else 1) (if b4 then 6250 else 1) (if b5 then 6250 else 1)) = true →
      ∀ b2v b3v b4v b5v b6v,
        (if b1 then 2 < b2v ∧ b2v ≤ y1 else b2v = 2) → (if b2 then 2 < b3v ∧ b3v ≤ y1 else b3v = 2) →
        (if b3 then 2 < b4v ∧ b4v ≤ y1 else b4v = 2) → (if b4 then 2 < b5v ∧ b5v ≤ y1 else b5v = 2) →
        (if b5 then 2 < b6v ∧ b6v ≤ y1 else b6v = 2) →
        0 < restGamma4F cfg (vec6 y1 b2v b3v b4v b5v b6v) ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg (vec6 y1 b2v b3v b4v b5v b6v)) := by
    intro S b1 b2 b3 b4 b5 specs b t hok hnoMC hS hpinC hbeq hs hbt hsub b2v b3v b4v b5v b6v hb2 hb3 hb4 hb5 hb6
    obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxTsk_sound (by norm_num) (by norm_num) hbt
    have hhi_all : ∀ i : Fin 6, (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250 := fun i => by
      by_cases hi : i = 0; subst hi; exact h0h'; exact hhi' i hi
    have hbd : ∀ {v : ℝ} {bf : Bool}, (if bf then 2 < v ∧ v ≤ y1 else v = 2) →
        v ≤ y1 ∧ ((2 : Int) : ℝ) / (1 : Nat) ≤ v ∧
        v ≤ ((if bf then (15397 : Int) else 2 : Int) : ℝ) / ((if bf then (6250 : Nat) else 1 : Nat) : ℝ) := by
      intro v bf hv; cases bf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
      · subst hv; exact ⟨by linarith, by norm_num, by norm_num⟩
      · exact ⟨hv.2, by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
    have h2 := hbd hb2; have h3 := hbd hb3; have h4 := hbd hb4; have h5 := hbd hb5; have h6 := hbd hb6
    have r := fermat_v4_norad2_face_eval_noMC_analytic cfg S ribOrds specs b t hok hnoMC hS (checkPinWings_sound hpinC)
      ⟨rfl, rfl, rfl, rfl⟩ hs ribOrds_v4_inv hlo'
      (tBox_del_of_tsk (hlo' 0) (le_trans h0h' (by norm_num)) (fun i _ => hlo' i) hhi')
      (fun s hsm => by
        rcases hs s hsm with ⟨_, _, rfl⟩ | rfl
        · trivial
        · intro z hz i; have hi : cfg.lmMask i = true := by fin_cases i <;> rfl
          simp only [hi, ↓reduceIte]; exact le_trans (hz i).2 (le_trans (hhi_all i) (by linarith [two_h0_eq])))
      (vec6 y1 b2v b3v b4v b5v b6v)
      (tBox_mem_of_check hsub fun i => by
        fin_cases i <;> simp only [vec6]
        · exact h1_rng
        · exact ⟨h2.2.1, h2.2.2⟩
        · exact ⟨h3.2.1, h3.2.2⟩
        · exact ⟨h4.2.1, h4.2.2⟩
        · exact ⟨h5.2.1, h5.2.2⟩
        · exact ⟨h6.2.1, h6.2.2⟩)
      (fun k hk => by
        rcases hS k hk with rfl | rfl | rfl | rfl | rfl
        · have ht : b1 = true := hbeq.1.trans (decide_eq_true hk); subst ht; exact hb2.1
        · have ht : b2 = true := hbeq.2.1.trans (decide_eq_true hk); subst ht; exact hb3.1
        · have ht : b3 = true := hbeq.2.2.1.trans (decide_eq_true hk); subst ht; exact hb4.1
        · have ht : b4 = true := hbeq.2.2.2.1.trans (decide_eq_true hk); subst ht; exact hb5.1
        · have ht : b5 = true := hbeq.2.2.2.2.trans (decide_eq_true hk); subst ht; exact hb6.1)
    rcases r with ⟨_, hF⟩ | hD | ⟨q, hq, hlt⟩
    · exact Or.inl hF
    · exact Or.inr hD
    · simp only [ribOrds, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at hlt <;> linarith [h2.1, h3.1, h4.1, h5.1, h6.1]
  have hbase : 0 < restGamma4F cfg (vec6 y1 2 2 2 2 2) :=
    eval_g4_v4_tsk cfg .v4 rib_p23456_fbase_box rib_p23456_fbase_tree rib_p23456_fbase_ok (by decide) (by decide) _
      (tBox_mem_of_check (show checkSubBox rib_p23456_fbase_box (vec6 2001 2 2 2 2 2) (vec6 1000 1 1 1 1 1) (vec6 15397 2 2 2 2 2) (vec6 6250 1 1 1 1 1) = true by decide)
        fun i => by fin_cases i <;> simp only [vec6] <;> first | exact h1_rng | exact h2_rng)
  have hcas := v4_fermat_cascade_5_gen cfg y1 2 y1 le_rfl (by linarith) (by linarith) h1h
    (by linarith) (le_trans h1h (by linarith [two_hminus_hi_rat]))
    (by simp [cfg, cfgTsk, vec6]; linarith [two_hminus_lt_two_h0]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hbase
    (fun b6 h6l h6h => (hev_rib {5} false false false false true [.deriv 5 cfg, .gamma4 cfg] rib_p2345_f6_box rib_p2345_f6_tree rib_p2345_f6_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inr rfl)
      (by decide) (by decide) 2 2 2 2 b6 rfl rfl rfl rfl ⟨h6l, h6h⟩).imp id fun ⟨_, hk, hD⟩ => by simp at hk; subst hk; exact hD)
    (fun b5 b6 h5l h5h h6l h6h => hev_rib {4, 5} false false false true true [.deriv 4 cfg, .gamma4 cfg] rib_p234_f56_box rib_p234_f56_tree rib_p234_f56_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
      (by decide) (by decide) 2 2 2 b5 b6 rfl rfl rfl ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
    (fun b3 b6 h3l h3h h6l h6h => hev_rib {2, 5} false true false false true [.deriv 2 cfg, .deriv 5 cfg, .gamma4 cfg] rib_p245_f36_box rib_p245_f36_tree rib_p245_f36_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inr rfl)
      (by decide) (by decide) 2 b3 2 2 b6 rfl ⟨h3l, h3h⟩ rfl rfl ⟨h6l, h6h⟩)
    (fun b3 b5 h3l h3h h5l h5h => hev_rib {2, 4} false true false true false [.deriv 2 cfg, .deriv 4 cfg, .gamma4 cfg] rib_p246_f35_box rib_p246_f35_tree rib_p246_f35_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
      (by decide) (by decide) 2 b3 2 b5 2 rfl ⟨h3l, h3h⟩ rfl ⟨h5l, h5h⟩ rfl)
    (fun b3 b5 b6 h3l h3h h5l h5h h6l h6h => hev_rib {2, 4, 5} false true false true true [.deriv 2 cfg, .deriv 5 cfg, .deriv 4 cfg] rib_p24_f356_box rib_p24_f356_tree rib_p24_f356_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
      (by decide) (by decide) 2 b3 2 b5 b6 rfl ⟨h3l, h3h⟩ rfl ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
    (fun b2 b3 b5 b6 h2l h2h h3l h3h h5l h5h h6l h6h => hev_rib {1, 2, 4, 5} true true false true true [.deriv 1 cfg, .deriv 2 cfg, .deriv 4 cfg] rib_p4_f2356_box rib_p4_f2356_tree rib_p4_f2356_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨1, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
      (by decide) (by decide) b2 b3 2 b5 b6 ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ rfl ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
    (fun b4 h4l h4h => (hev_rib {3} false false true false false [.deriv 3 cfg, .gamma4 cfg] rib_p2356_f4_box rib_p2356_f4_tree rib_p2356_f4_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inr rfl)
      (by decide) (by decide) 2 2 b4 2 2 rfl rfl ⟨h4l, h4h⟩ rfl rfl).imp id fun ⟨_, hk, hD⟩ => by simp at hk; subst hk; exact hD)
    (fun b4 b6 h4l h4h h6l h6h => hev_rib {3, 5} false false true false true [.deriv 3 cfg, .deriv 5 cfg, .gamma4 cfg] rib_p235_f46_box rib_p235_f46_tree rib_p235_f46_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inr rfl)
      (by decide) (by decide) 2 2 b4 2 b6 rfl rfl ⟨h4l, h4h⟩ rfl ⟨h6l, h6h⟩)
    (fun b4 b5 b6 h4l h4h h5l h5h h6l h6h => hev_rib {3, 4, 5} false false true true true [.deriv 3 cfg, .deriv 4 cfg, .gamma4 cfg] rib_p23_f456_box rib_p23_f456_tree rib_p23_f456_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
      (by decide) (by decide) 2 2 b4 b5 b6 rfl rfl ⟨h4l, h4h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
    (fun b3 b4 b6 h3l h3h h4l h4h h6l h6h => hev_rib {2, 3, 5} false true true false true [.deriv 2 cfg, .deriv 3 cfg] rib_p25_f346_box rib_p25_f346_tree rib_p25_f346_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩)
      (by decide) (by decide) 2 b3 b4 2 b6 rfl ⟨h3l, h3h⟩ ⟨h4l, h4h⟩ rfl ⟨h6l, h6h⟩)
    (fun b3 b4 b5 h3l h3h h4l h4h h5l h5h => hev_rib {2, 3, 4} false true true true false [.deriv 2 cfg, .deriv 3 cfg] rib_p26_f345_box rib_p26_f345_tree rib_p26_f345_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩)
      (by decide) (by decide) 2 b3 b4 b5 2 rfl ⟨h3l, h3h⟩ ⟨h4l, h4h⟩ ⟨h5l, h5h⟩ rfl)
    (fun b3 b4 b5 b6 h3l h3h h4l h4h h5l h5h h6l h6h => hev_rib {2, 3, 4, 5} false true true true true [.deriv 2 cfg, .deriv 5 cfg, .deriv 3 cfg, .deriv 4 cfg] rib_p2_f3456_box rib_p2_f3456_tree rib_p2_f3456_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
      (by decide) (by decide) 2 b3 b4 b5 b6 rfl ⟨h3l, h3h⟩ ⟨h4l, h4h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
    (fun b2 b3 b4 b5 b6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h => hev_rib {1, 2, 3, 4, 5} true true true true true [.deriv 1 cfg, .deriv 3 cfg, .deriv 2 cfg, .deriv 4 cfg, .deriv 5 cfg] rib_pnone_f23456_box rib_pnone_f23456_tree rib_pnone_f23456_ok (by decide) (by decide)
      (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl; exact Or.inl ⟨1, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩)
      (by decide) (by decide) b2 b3 b4 b5 b6 ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h4l, h4h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
    y2 y3 y4 y5 y6 h2l hle1 h3l hle2 h4l hle3 h5l hle4 h6l hle5
  rw [cfgTsk_eq] at hcas; exact Or.inl hcas

/-! ## 4. `nliTskIYOUOBFsym` -/

theorem nliTskIYOUOBFsym : bank_TSKAJXYIYOUOBFsym := by
  open Kepler.Nli.RestCompact.Shards.nliTskIYOUOBFsym in
  unfold bank_TSKAJXYIYOUOBFsym
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  let cfg := cfgTsk false
  have h1hi_rat : y1 ≤ 22627417 / 8000000 := le_trans h1h sqrt8_le_rat
  have h1_rng : ((6627 : Int) : ℝ) / (2500 : Nat) ≤ y1 ∧ y1 ≤ ((22627417 : Int) : ℝ) / (8000000 : Nat) :=
    ⟨by push_cast; linarith [two_hplus_rat], by push_cast; exact h1hi_rat⟩
  have h2_rng : ((2 : Int) : ℝ) / (1 : Nat) ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ ((2 : Int) : ℝ) / (1 : Nat) := by norm_num
  have h23_rng : ((23 : Int) : ℝ) / (10 : Nat) ≤ (2.3 : ℝ) ∧ (2.3 : ℝ) ≤ ((23 : Int) : ℝ) / (10 : Nat) := by norm_num
  have hev_hi : ∀ (S : Finset (Fin 6)) (b1 b2 b3 b4 b5 : Bool) (specs : List RestDagSpec) (b : CBox6) (t : RestTree),
      checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [] [] .v4 b t = true → restTreeNoMonoConcave t = true →
      (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) → checkPinWings S b = true →
      (b1 = decide ((1 : Fin 6) ∈ S) ∧ b2 = decide ((2 : Fin 6) ∈ S) ∧ b3 = decide ((3 : Fin 6) ∈ S) ∧
       b4 = decide ((4 : Fin 6) ∈ S) ∧ b5 = decide ((5 : Fin 6) ∈ S)) →
      (∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg) →
      checkBoxTsk b 6627 2500 22627417 8000000 = true →
      checkSubBox b (vec6 6627 2 2 23 2 2) (vec6 2500 1 1 10 1 1)
        (vec6 22627417 (if b1 then 15397 else 2) (if b2 then 15397 else 2)
          (if b3 then 15397 else 23) (if b4 then 15397 else 2) (if b5 then 15397 else 2))
        (vec6 8000000 (if b1 then 6250 else 1) (if b2 then 6250 else 1)
          (if b3 then 6250 else 10) (if b4 then 6250 else 1) (if b5 then 6250 else 1)) = true →
      ∀ b2v b3v b4v b5v b6v,
        (if b1 then 2 < b2v ∧ b2v ≤ 2 * hminus else b2v = 2) →
        (if b2 then 2 < b3v ∧ b3v ≤ 2 * hminus else b3v = 2) →
        (if b3 then 2.3 < b4v ∧ b4v ≤ 2 * hminus else b4v = 2.3) →
        (if b4 then 2 < b5v ∧ b5v ≤ 2 * hminus else b5v = 2) →
        (if b5 then 2 < b6v ∧ b6v ≤ 2 * hminus else b6v = 2) →
        0 < restGamma4F cfg (vec6 y1 b2v b3v b4v b5v b6v) ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg (vec6 y1 b2v b3v b4v b5v b6v)) := by
    intro S b1 b2 b3 b4 b5 specs b t hok hnoMC hS hpinC hbeq hs hbt hsub b2v b3v b4v b5v b6v hb2 hb3 hb4 hb5 hb6
    obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxTsk_sound (by norm_num) (by norm_num) hbt
    have hbd2 : ∀ {v : ℝ} {bf : Bool}, (if bf then 2 < v ∧ v ≤ 2 * hminus else v = 2) →
        ((2 : Int) : ℝ) / (1 : Nat) ≤ v ∧
        v ≤ ((if bf then (15397 : Int) else 2 : Int) : ℝ) / ((if bf then (6250 : Nat) else 1 : Nat) : ℝ) := by
      intro v bf hv; cases bf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
      · subst hv; norm_num
      · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
    have hbd4 : ((23 : Int) : ℝ) / (10 : Nat) ≤ b4v ∧
        b4v ≤ ((if b3 then (15397 : Int) else 23 : Int) : ℝ) / ((if b3 then (6250 : Nat) else 10 : Nat) : ℝ) := by
      cases b3 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb4 ⊢
      · subst hb4; norm_num
      · exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
    exact eval_v4_noMC_tsk cfg S specs b t hok hnoMC hS (checkPinWings_sound hpinC) ⟨rfl, rfl, rfl, rfl⟩ hs
      (le_trans (by norm_num) h0l') h0h' hlo' hhi'
      (fun s hsm => by
        rcases hs s hsm with ⟨_, _, rfl⟩ | rfl
        · trivial
        · intro z hz i; by_cases hi0 : i = 0
          · subst hi0; simp only [cfg, cfgTsk, vec6, Bool.false_eq_true, ↓reduceIte]
            have h0l'' : (2 * h0 : ℝ) ≤ (6627 : ℝ) / 2500 := by rw [two_h0_eq]; norm_num
            have hz0 := (hz 0).1; simp only [tBox] at hz0; norm_num at h0l'; linarith
          · have hi_m : cfg.lmMask i = true := by
              fin_cases i <;> first | exact absurd rfl hi0 | rfl
            simp only [hi_m, ↓reduceIte]; exact le_trans (hz i).2 (le_trans (hhi' i hi0) (by linarith [two_h0_eq])))
      (vec6 y1 b2v b3v b4v b5v b6v)
      (tBox_mem_of_check hsub fun i => by
        fin_cases i <;> simp only [vec6]
        · exact h1_rng
        · exact hbd2 hb2
        · exact hbd2 hb3
        · exact hbd4
        · exact hbd2 hb5
        · exact hbd2 hb6)
      (fun k hk => by
        rcases hS k hk with rfl | rfl | rfl | rfl | rfl
        · have ht : b1 = true := hbeq.1.trans (decide_eq_true hk); subst ht; exact hb2.1
        · have ht : b2 = true := hbeq.2.1.trans (decide_eq_true hk); subst ht; exact hb3.1
        · have ht : b3 = true := hbeq.2.2.1.trans (decide_eq_true hk); subst ht; simp only [↓reduceIte] at hb4; exact lt_trans (by norm_num) hb4.1
        · have ht : b4 = true := hbeq.2.2.2.1.trans (decide_eq_true hk); subst ht; exact hb5.1
        · have ht : b5 = true := hbeq.2.2.2.2.trans (decide_eq_true hk); subst ht; exact hb6.1)
  by_cases h4hi : 2.3 ≤ y4
  · -- Branch A: y4 ∈ [2.30, 2*hminus] via 5-wing V4 cascade with lo4 = 2.30!
    have hcas := v4_fermat_cascade_5_gen cfg y1 2.3 (2 * hminus) (by norm_num) (by linarith [nb17_two_hminus_bounds.1])
      (by linarith [nb17_two_hminus_bounds.1]) le_rfl (by linarith [two_hplus_eq]) h1hi_rat
      (by simp [cfg, cfgTsk, vec6]; linarith [two_h0_lt_two_hplus]) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (eval_g4_v4_tsk cfg .v4 iyo_y4hi_p23456_fbase_box iyo_y4hi_p23456_fbase_tree iyo_y4hi_p23456_fbase_ok (by decide) (by decide) _
        (tBox_mem_of_check (show checkSubBox iyo_y4hi_p23456_fbase_box (vec6 6627 2 2 23 2 2) (vec6 2500 1 1 10 1 1) (vec6 22627417 2 2 23 2 2) (vec6 8000000 1 1 10 1 1) = true by decide)
          fun i => by fin_cases i <;> simp only [vec6] <;> first | exact h1_rng | exact h23_rng | exact h2_rng))
      (fun b6 h6l h6h => (hev_hi {5} false false false false true [.deriv 5 cfg] iyo_y4hi_p2345_f6_box iyo_y4hi_p2345_f6_tree iyo_y4hi_p2345_f6_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; subst hs; exact Or.inl ⟨5, by decide, rfl⟩)
        (by decide) (by decide) 2 2 2.3 2 b6 rfl rfl rfl rfl ⟨h6l, h6h⟩).imp id fun ⟨_, hk, hD⟩ => by simp at hk; subst hk; exact hD)
      (fun b5 b6 h5l h5h h6l h6h => hev_hi {4, 5} false false false true true [.deriv 4 cfg] iyo_y4hi_p234_f56_box iyo_y4hi_p234_f56_tree iyo_y4hi_p234_f56_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
        (by decide) (by decide) 2 2 2.3 b5 b6 rfl rfl rfl ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
      (fun b3 b6 h3l h3h h6l h6h => hev_hi {2, 5} false true false false true [.deriv 2 cfg] iyo_y4hi_p245_f36_box iyo_y4hi_p245_f36_tree iyo_y4hi_p245_f36_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; subst hs; exact Or.inl ⟨2, by decide, rfl⟩)
        (by decide) (by decide) 2 b3 2.3 2 b6 rfl ⟨h3l, h3h⟩ rfl rfl ⟨h6l, h6h⟩)
      (fun b3 b5 h3l h3h h5l h5h => hev_hi {2, 4} false true false true false [.deriv 2 cfg] iyo_y4hi_p246_f35_box iyo_y4hi_p246_f35_tree iyo_y4hi_p246_f35_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; subst hs; exact Or.inl ⟨2, by decide, rfl⟩)
        (by decide) (by decide) 2 b3 2.3 b5 2 rfl ⟨h3l, h3h⟩ rfl ⟨h5l, h5h⟩ rfl)
      (fun b3 b5 b6 h3l h3h h5l h5h h6l h6h => hev_hi {2, 4, 5} false true false true true [.deriv 2 cfg, .deriv 5 cfg, .deriv 4 cfg] iyo_y4hi_p24_f356_box iyo_y4hi_p24_f356_tree iyo_y4hi_p24_f356_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
        (by decide) (by decide) 2 b3 2.3 b5 b6 rfl ⟨h3l, h3h⟩ rfl ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
      (fun b2 b3 b5 b6 h2l h2h h3l h3h h5l h5h h6l h6h => hev_hi {1, 2, 4, 5} true true false true true [.deriv 1 cfg, .deriv 2 cfg] iyo_y4hi_p4_f2356_box iyo_y4hi_p4_f2356_tree iyo_y4hi_p4_f2356_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨1, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩)
        (by decide) (by decide) b2 b3 2.3 b5 b6 ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ rfl ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
      (fun b4 h4l h4h => Or.inl (eval_g4_v4_tsk cfg .v4 iyo_y4hi_p2356_f4_box iyo_y4hi_p2356_f4_tree iyo_y4hi_p2356_f4_ok (by decide) (by decide) _
        (tBox_mem_of_check (show checkSubBox iyo_y4hi_p2356_f4_box (vec6 6627 2 2 23 2 2) (vec6 2500 1 1 10 1 1) (vec6 22627417 2 2 15397 2 2) (vec6 8000000 1 1 6250 1 1) = true by decide)
          fun i => by fin_cases i <;> simp only [vec6] <;>
            first | exact h1_rng | exact h2_rng | exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩)))
      (fun b4 b6 h4l h4h h6l h6h => hev_hi {3, 5} false false true false true [.deriv 5 cfg, .deriv 3 cfg] iyo_y4hi_p235_f46_box iyo_y4hi_p235_f46_tree iyo_y4hi_p235_f46_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩)
        (by decide) (by decide) 2 2 b4 2 b6 rfl rfl ⟨h4l, h4h⟩ rfl ⟨h6l, h6h⟩)
      (fun b4 b5 b6 h4l h4h h5l h5h h6l h6h => hev_hi {3, 4, 5} false false true true true [.deriv 4 cfg] iyo_y4hi_p23_f456_box iyo_y4hi_p23_f456_tree iyo_y4hi_p23_f456_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
        (by decide) (by decide) 2 2 b4 b5 b6 rfl rfl ⟨h4l, h4h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
      (fun b3 b4 b6 h3l h3h h4l h4h h6l h6h => hev_hi {2, 3, 5} false true true false true [.deriv 2 cfg] iyo_y4hi_p25_f346_box iyo_y4hi_p25_f346_tree iyo_y4hi_p25_f346_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; subst hs; exact Or.inl ⟨2, by decide, rfl⟩)
        (by decide) (by decide) 2 b3 b4 2 b6 rfl ⟨h3l, h3h⟩ ⟨h4l, h4h⟩ rfl ⟨h6l, h6h⟩)
      (fun b3 b4 b5 h3l h3h h4l h4h h5l h5h => hev_hi {2, 3, 4} false true true true false [.deriv 2 cfg] iyo_y4hi_p26_f345_box iyo_y4hi_p26_f345_tree iyo_y4hi_p26_f345_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; subst hs; exact Or.inl ⟨2, by decide, rfl⟩)
        (by decide) (by decide) 2 b3 b4 b5 2 rfl ⟨h3l, h3h⟩ ⟨h4l, h4h⟩ ⟨h5l, h5h⟩ rfl)
      (fun b3 b4 b5 b6 h3l h3h h4l h4h h5l h5h h6l h6h => hev_hi {2, 3, 4, 5} false true true true true [.deriv 2 cfg, .deriv 4 cfg, .deriv 5 cfg, .deriv 3 cfg] iyo_y4hi_p2_f3456_box iyo_y4hi_p2_f3456_tree iyo_y4hi_p2_f3456_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩)
        (by decide) (by decide) 2 b3 b4 b5 b6 rfl ⟨h3l, h3h⟩ ⟨h4l, h4h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
      (fun b2 b3 b4 b5 b6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h => hev_hi {1, 2, 3, 4, 5} true true true true true [.deriv 1 cfg, .deriv 2 cfg, .deriv 5 cfg, .deriv 4 cfg, .deriv 3 cfg] iyo_y4hi_pnone_f23456_box iyo_y4hi_pnone_f23456_tree iyo_y4hi_pnone_f23456_ok (by decide) (by decide)
        (by decide) (by decide) (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl; exact Or.inl ⟨1, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩)
        (by decide) (by decide) b2 b3 b4 b5 b6 ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h4l, h4h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
      y2 y3 y4 y5 y6 (by linarith) h2h h3l h3h h4hi h4h h5l h5h h6l h6h
    rw [cfgTsk_eq] at hcas; exact Or.inl (le_of_lt hcas)
  · -- Branch B: y4 ∈ [2, 2.30]: pin y4 down to 2 via iyo_y4slab_d4, then close y4 = 2 via d2 + WING7!
    have h4le : y4 ≤ 2.3 := le_of_not_ge h4hi
    have hd2_y4eq2 : ∀ b2 b3 b5 b6 : ℝ, 2 ≤ b2 → b2 ≤ 2.24 →
        2 ≤ b3 → b3 ≤ 2 * hminus → 2 ≤ b5 → b5 ≤ 2 * hminus → 2 ≤ b6 → b6 ≤ 2 * hminus →
        0 < restDerivTarget 1 cfg (vec6 y1 b2 b3 2 b5 b6) := by
      obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxTsk_sound (by norm_num) (by norm_num) (show checkBoxTsk iyo_y4eq2_d2_box 2 1 22627417 8000000 = true by decide)
      intro b2 b3 b5 b6 hb2l hb2h hb3l hb3h hb5l hb5h hb6l hb6h
      rcases restDeriv_tree_sound_analytic 1 cfg [] [] .id iyo_y4eq2_d2_box iyo_y4eq2_d2_tree iyo_y4eq2_d2_ok
        (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo') (tBox_del_of_tsk (by norm_num at h0l'; linarith) h0h' (fun i _ => hlo' i) hhi')
        trivial (vec6 y1 b2 b3 2 b5 b6)
        (tBox_mem_of_check
          (show checkSubBox iyo_y4eq2_d2_box (vec6 6627 2 2 2 2 2) (vec6 2500 1 1 1 1 1)
            (vec6 22627417 56 15397 2 15397 15397) (vec6 8000000 25 6250 1 6250 6250) = true by decide)
          fun i => by fin_cases i <;> simp only [vec6] <;>
            first | exact h1_rng
                  | exact h2_rng
                  | exact ⟨by norm_num; linarith, by push_cast; linarith⟩
                  | exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩)
        (fun h => absurd rfl h) with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF; exact hFp
      · cases hcg
      · cases ho
    have hpin_wing : ∀ (k : Fin 6), (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) → ∀ (x : Fin 6 → ℝ) (lo : ℝ),
        x 0 = y1 → x 3 = 2 → (∀ i, i ≠ 0 → i ≠ 3 → 2 ≤ x i ∧ x i ≤ 2 * hminus) →
        2 ≤ lo → lo ≤ x k → x k ≤ 2.24 → 0 < restGamma4F cfg (Function.update x k lo) → 0 < restGamma4F cfg x := by
      intro k hk x lo hx0 hx3 hw hlo2 hlox hxk hface
      have hd_k : ∀ z, z 0 = y1 → z 3 = 2 → (∀ i, i ≠ 0 → i ≠ 3 → 2 ≤ z i ∧ z i ≤ 2 * hminus) → z k ≤ 2.24 →
          0 < restDerivTarget k cfg z := fun z hz0 hz3 hzw hzk => by
        have hvec_z : z = vec6 y1 (z 1) (z 2) 2 (z 4) (z 5) := by funext i; fin_cases i <;> simp [vec6, hz0, hz3]
        have h1' := hzw 1 (by decide) (by decide); have h2' := hzw 2 (by decide) (by decide)
        have h4' := hzw 4 (by decide) (by decide); have h5' := hzw 5 (by decide) (by decide)
        rcases hk with rfl | rfl | rfl | rfl
        · rw [hvec_z]; exact hd2_y4eq2 (z 1) (z 2) (z 4) (z 5) h1'.1 hzk h2'.1 h2'.2 h4'.1 h4'.2 h5'.1 h5'.2
        · have h := hd2_y4eq2 (z 2) (z 1) (z 5) (z 4) h2'.1 hzk h1'.1 h1'.2 h5'.1 h5'.2 h4'.1 h4'.2
          rw [← show permAct cOxIdx1 z = vec6 y1 (z 2) (z 1) 2 (z 5) (z 4) by conv_lhs => rw [hvec_z]; rw [permAct_cOxIdx1_vec6],
              restDerivTarget_perm_V4_all 1 cfg cOxIdx1 (Or.inl rfl) (fun i => by fin_cases i <;> rfl)] at h; simpa [cOxIdx1, vec6] using h
        · have h := hd2_y4eq2 (z 4) (z 5) (z 1) (z 2) h4'.1 hzk h5'.1 h5'.2 h1'.1 h1'.2 h2'.1 h2'.2
          rw [← show permAct cOxIdx2 z = vec6 y1 (z 4) (z 5) 2 (z 1) (z 2) by conv_lhs => rw [hvec_z]; rw [permAct_cOxIdx2_vec6],
              restDerivTarget_perm_V4_all 1 cfg cOxIdx2 (Or.inr (Or.inl rfl)) (fun i => by fin_cases i <;> rfl)] at h; simpa [cOxIdx2, vec6] using h
        · have h := hd2_y4eq2 (z 5) (z 4) (z 2) (z 1) h5'.1 hzk h4'.1 h4'.2 h2'.1 h2'.2 h1'.1 h1'.2
          rw [← show permAct cOxIdx3 z = vec6 y1 (z 5) (z 4) 2 (z 2) (z 1) by conv_lhs => rw [hvec_z]; rw [permAct_cOxIdx3_vec6],
              restDerivTarget_perm_V4_all 1 cfg cOxIdx3 (Or.inr (Or.inr rfl)) (fun i => by fin_cases i <;> rfl)] at h; simpa [cOxIdx3, vec6] using h
      let a := Function.update x k lo
      have hk0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
      have hk3 : k ≠ 3 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
      have hupd : ∀ z, (∀ i, a i ≤ z i ∧ z i ≤ x i) → z = Function.update x k (z k) := fun z hz => by
        funext i; by_cases hik : i = k; subst hik; simp
        simp only [Function.update_of_ne hik]; have hzi := hz i; simp [a, Function.update_of_ne hik] at hzi; exact le_antisymm hzi.2 hzi.1
      have hres := pin_axis_down_left k cfg (c_const := 0) (a := a) (b := x) (G := fun _ => False)
        (fun z hz i => by
          by_cases hik : i = k; subst i; have := (hz k).1; simp [a] at this; linarith
          have hzi := (hz i).1; simp [a, Function.update_of_ne hik] at hzi
          by_cases hi0 : i = 0; subst hi0; linarith [two_hplus_eq]
          by_cases hi3 : i = 3; subst hi3; linarith
          linarith [(hw i hi0 hi3).1])
        (fun z hz => by
          have hz0 : z 0 = y1 := by rw [hupd z hz, Function.update_of_ne hk0.symm, hx0]
          exact dX_box_pos_tsk (by linarith [two_hplus_eq]) (by linarith) fun i hi0 => by
            by_cases hik : i = k
            · subst i; have := hz k; simp [a] at this; exact ⟨by linarith, by linarith [(hw k hk0 hk3).2, two_hminus_hi_rat]⟩
            · rw [hupd z hz, Function.update_of_ne hik]
              by_cases hi3 : i = 3; subst hi3; rw [hx3]; exact ⟨le_rfl, by norm_num⟩
              exact ⟨(hw i hi0 hi3).1, le_trans (hw i hi0 hi3).2 two_hminus_hi_rat⟩)
        (fun z hz i => by
          by_cases hi0 : i = 0
          · subst hi0; have hz0 : z 0 = y1 := by rw [hupd z hz, Function.update_of_ne hk0.symm, hx0]
            simp [cfg, cfgTsk, vec6, hz0]; linarith [two_h0_lt_two_hplus]
          have hzi := (hz i).2
          have hlm_i : cfg.lmMask i = true := by fin_cases i <;> first | exact absurd rfl hi0 | rfl
          simp only [hlm_i, ↓reduceIte]
          by_cases hi3 : i = 3
          · subst hi3; have hz3 : z 3 = 2 := by rw [hupd z hz, Function.update_of_ne hk3.symm, hx3]
            rw [hz3]; linarith [two_h0_eq]
          linarith [(hw i hi0 hi3).2, two_hminus_lt_two_h0])
        (fun _ _ _ h => by rcases hk with rfl | rfl | rfl | rfl <;> cases h) (fun _ _ _ _ _ h => False.elim h)
        (fun z hz hzk => Or.inl (by rw [hupd z hz, hzk, add_zero]; simpa [a] using hface))
        (fun z hz _ => Or.inr (Or.inr (hd_k z (by rw [hupd z hz, Function.update_of_ne hk0.symm, hx0])
          (by rw [hupd z hz, Function.update_of_ne hk3.symm, hx3])
          (fun i hi0 hi3 => by
            by_cases hik : i = k
            · subst i; have := hz k; simp [a] at this; exact ⟨by linarith, le_trans this.2 (hw k hk0 hk3).2⟩
            · rw [hupd z hz, Function.update_of_ne hik]; exact hw i hi0 hi3) (le_trans (hz k).2 hxk))))
        x (fun i => by by_cases hik : i = k; subst i; simp [a, hlox]; simp [a, Function.update_of_ne hik])
      simpa only [add_zero] using hres.resolve_right False.elim
    have hy4eq2 : 0 < restGamma4F cfg (vec6 y1 y2 y3 2 y5 y6) := by
      have hP_v4 : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → ∀ z, 0 < restGamma4F cfg (permAct p z) → 0 < restGamma4F cfg z :=
        fun p hp z h => by rwa [restGamma4F_perm_V4 cfg p hp z] at h
      have hevalW : ∀ (sym : SymGroupKind) (b2 b3 b5 b6 : Bool) (box : CBox6) (tree : RestTree),
          checkRestTreeAnalytic56 [.gamma4 cfg] [] [] sym box tree = true →
          checkBoxTsk box 2 1 22627417 8000000 = true → checkBoxLm cfg.lmMask box = true →
          checkSubBox box
            (vec6 6627 (if b2 then 56 else 2) (if b3 then 56 else 2) 2 (if b5 then 56 else 2) (if b6 then 56 else 2))
            (vec6 2500 (if b2 then 25 else 1) (if b3 then 25 else 1) 1 (if b5 then 25 else 1) (if b6 then 25 else 1))
            (vec6 22627417 (if b2 then 15397 else 2) (if b3 then 15397 else 2) 2 (if b5 then 15397 else 2) (if b6 then 15397 else 2))
            (vec6 8000000 (if b2 then 6250 else 1) (if b3 then 6250 else 1) 1 (if b5 then 6250 else 1) (if b6 then 6250 else 1)) = true →
          ∀ c2 c3 c5 c6, (if b2 then 2.24 ≤ c2 ∧ c2 ≤ 2 * hminus else c2 = 2) → (if b3 then 2.24 ≤ c3 ∧ c3 ≤ 2 * hminus else c3 = 2) →
            (if b5 then 2.24 ≤ c5 ∧ c5 ≤ 2 * hminus else c5 = 2) → (if b6 then 2.24 ≤ c6 ∧ c6 ≤ 2 * hminus else c6 = 2) →
            0 < restGamma4F cfg (vec6 y1 c2 c3 2 c5 c6) := by
        intro sym b2 b3 b5 b6 box tree hok hbt hlm hsub c2 c3 c5 c6 hc2 hc3 hc5 hc6
        have hwg : ∀ {b : Bool} {c : ℝ}, (if b then 2.24 ≤ c ∧ c ≤ 2 * hminus else c = 2) →
            ((if b then (56 : Int) else 2 : Int) : ℝ) / ((if b then (25 : Nat) else 1 : Nat) : ℝ) ≤ c ∧
            c ≤ ((if b then (15397 : Int) else 2 : Int) : ℝ) / ((if b then (6250 : Nat) else 1 : Nat) : ℝ) := by
          intro b c hc; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
          · subst hc; norm_num
          · exact ⟨by push_cast; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
        exact eval_g4_v4_tsk cfg sym box tree hok hbt hlm _
          (tBox_mem_of_check hsub fun i => by
            fin_cases i <;> simp only [vec6]
            · exact h1_rng
            · exact hwg hc2
            · exact hwg hc3
            · exact h2_rng
            · exact hwg hc5
            · exact hwg hc6)
      have hwing_nz : ∀ a2 a3 a5 a6 : ℝ,
          (a2 = 2 ∨ (2.24 ≤ a2 ∧ a2 ≤ 2 * hminus)) → (a3 = 2 ∨ (2.24 ≤ a3 ∧ a3 ≤ 2 * hminus)) →
          (a5 = 2 ∨ (2.24 ≤ a5 ∧ a5 ≤ 2 * hminus)) → (a6 = 2 ∨ (2.24 ≤ a6 ∧ a6 ≤ 2 * hminus)) →
          ¬(a2 = 2 ∧ a3 = 2 ∧ a5 = 2 ∧ a6 = 2) → 0 < restGamma4F cfg (vec6 y1 a2 a3 2 a5 a6) := by
        have hf0001 := fun c6 h6 => hevalW .id false false false true iyo_y4eq2_f0001_box iyo_y4eq2_f0001_tree iyo_y4eq2_f0001_ok (by decide) (by decide) (by decide) 2 2 2 c6 rfl rfl rfl h6
        have hf0011 := fun c5 c6 h5 h6 => hevalW .z2_12_45 false false true true iyo_y4eq2_f0011_box iyo_y4eq2_f0011_tree iyo_y4eq2_f0011_ok (by decide) (by decide) (by decide) 2 2 c5 c6 rfl rfl h5 h6
        have hf0101 := fun c3 c6 h3 h6 => hevalW .z2_14_25 false true false true iyo_y4eq2_f0101_box iyo_y4eq2_f0101_tree iyo_y4eq2_f0101_ok (by decide) (by decide) (by decide) 2 c3 2 c6 rfl h3 rfl h6
        have hf0110 := fun c3 c5 h3 h5 => hevalW .z2_15_24 false true true false iyo_y4eq2_f0110_box iyo_y4eq2_f0110_tree iyo_y4eq2_f0110_ok (by decide) (by decide) (by decide) 2 c3 c5 2 rfl h3 h5 rfl
        have hf0111 := fun c3 c5 c6 h3 h5 h6 => hevalW .id false true true true iyo_y4eq2_f0111_box iyo_y4eq2_f0111_tree iyo_y4eq2_f0111_ok (by decide) (by decide) (by decide) 2 c3 c5 c6 rfl h3 h5 h6
        have hf1111 := fun c2 c3 c5 c6 h2 h3 h5 h6 => hevalW .v4 true true true true iyo_y4eq2_f1111_box iyo_y4eq2_f1111_tree iyo_y4eq2_f1111_ok (by decide) (by decide) (by decide) c2 c3 c5 c6 h2 h3 h5 h6
        intro a2 a3 a5 a6 h2 h3 h5 h6 hne
        rcases h2 with rfl | h2 <;> rcases h3 with rfl | h3 <;> rcases h5 with rfl | h5 <;> rcases h6 with rfl | h6
        · exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne
        · exact hf0001 a6 h6
        · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf0001 a5 h5)
        · exact hf0011 a5 a6 h5 h6
        · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact hf0001 a3 h3)
        · exact hf0101 a3 a6 h3 h6
        · exact hf0110 a3 a5 h3 h5
        · exact hf0111 a3 a5 a6 h3 h5 h6
        · exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact hf0001 a2 h2)
        · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf0110 a2 a6 h2 h6)
        · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf0101 a2 a5 h2 h5)
        · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf0111 a2 a6 a5 h2 h6 h5)
        · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact hf0011 a2 a3 h2 h3)
        · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact hf0111 a6 a2 a3 h6 h2 h3)
        · exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact hf0111 a5 a3 a2 h5 h3 h2)
        · exact hf1111 a2 a3 a5 a6 h2 h3 h5 h6
      have hpin_if : ∀ (k : Fin 6), (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) → ∀ (x : Fin 6 → ℝ),
          x 0 = y1 → x 3 = 2 → (∀ i, i ≠ 0 → i ≠ 3 → 2 ≤ x i ∧ x i ≤ 2 * hminus) →
          0 < restGamma4F cfg (Function.update x k (if x k ≤ 2.24 then 2 else x k)) → 0 < restGamma4F cfg x := fun k hk x hx0 hx3 hw hf => by
        by_cases h : x k ≤ 2.24
        · simp only [h, ↓reduceIte] at hf
          exact hpin_wing k hk x 2 hx0 hx3 hw le_rfl (hw k (by rcases hk with rfl | rfl | rfl | rfl <;> decide) (by rcases hk with rfl | rfl | rfl | rfl <;> decide)).1 h hf
        · simp only [h, ↓reduceIte, Function.update_eq_self] at hf; exact hf
      have hupd1 : ∀ a b c d e f x : ℝ, Function.update (vec6 a b c d e f) 1 x = vec6 a x c d e f := fun a b c d e f x => by funext i; fin_cases i <;> rfl
      have hupd2 : ∀ a b c d e f x : ℝ, Function.update (vec6 a b c d e f) 2 x = vec6 a b x d e f := fun a b c d e f x => by funext i; fin_cases i <;> rfl
      have hupd4 : ∀ a b c d e f x : ℝ, Function.update (vec6 a b c d e f) 4 x = vec6 a b c d x f := fun a b c d e f x => by funext i; fin_cases i <;> rfl
      have hupd5 : ∀ a b c d e f x : ℝ, Function.update (vec6 a b c d e f) 5 x = vec6 a b c d e x := fun a b c d e f x => by funext i; fin_cases i <;> rfl
      have h2m : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
      by_cases hall : y2 ≤ 2.24 ∧ y3 ≤ 2.24 ∧ y5 ≤ 2.24 ∧ y6 ≤ 2.24
      · have h2001 : ((2001 : Int) : ℝ) / (1000 : Nat) ≤ (2.001 : ℝ) ∧ (2.001 : ℝ) ≤ ((2001 : Int) : ℝ) / (1000 : Nat) := by norm_num
        have h0000 : 0 < restGamma4F cfg (vec6 y1 2.001 2 2 2 2) :=
          eval_g4_v4_tsk cfg .id iyo_y4eq2_f0000_box iyo_y4eq2_f0000_tree iyo_y4eq2_f0000_ok (by decide) (by decide) _
            (tBox_mem_of_check (show checkSubBox iyo_y4eq2_f0000_box (vec6 6627 2001 2 2 2 2) (vec6 2500 1000 1 1 1 1) (vec6 22627417 2001 2 2 2 2) (vec6 8000000 1000 1 1 1 1) = true by decide)
              fun i => by fin_cases i <;> simp only [vec6] <;> first | exact h1_rng | exact h2001 | exact h2_rng)
        have hmk : ∀ a2 a3 a5 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
            ∀ i, i ≠ 0 → i ≠ 3 → 2 ≤ vec6 y1 a2 a3 2 a5 a6 i ∧ vec6 y1 a2 a3 2 a5 a6 i ≤ 2 * hminus :=
          fun a2 a3 a5 a6 h2l h2h h3l h3h h5l h5h h6l h6h i hi0 hi3 => by
            fin_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi3 | exact ⟨by assumption, by assumption⟩
        have hp1 := hpin_wing 1 (Or.inl rfl) (vec6 y1 y2 2 2 2 2) 2.001 rfl rfl (hmk _ _ _ _ (by linarith) h2h le_rfl h2m le_rfl h2m le_rfl h2m) (by norm_num) h2l hall.1 (by rw [hupd1]; exact h0000)
        have hp2 := hpin_wing 2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 2 2 2) 2 rfl rfl (hmk _ _ _ _ (by linarith) h2h h3l h3h le_rfl h2m le_rfl h2m) le_rfl h3l hall.2.1 (by rw [hupd2]; exact hp1)
        have hp4 := hpin_wing 4 (Or.inr (Or.inr (Or.inl rfl))) (vec6 y1 y2 y3 2 y5 2) 2 rfl rfl (hmk _ _ _ _ (by linarith) h2h h3l h3h h5l h5h le_rfl h2m) le_rfl h5l hall.2.2.1 (by rw [hupd4]; exact hp2)
        exact hpin_wing 5 (Or.inr (Or.inr (Or.inr rfl))) (vec6 y1 y2 y3 2 y5 y6) 2 rfl rfl (hmk _ _ _ _ (by linarith) h2h h3l h3h h5l h5h h6l h6h) le_rfl h6l hall.2.2.2 (by rw [hupd5]; exact hp4)
      · let a2 := if y2 ≤ 2.24 then (2 : ℝ) else y2; let a3 := if y3 ≤ 2.24 then (2 : ℝ) else y3
        let a5 := if y5 ≤ 2.24 then (2 : ℝ) else y5; let a6 := if y6 ≤ 2.24 then (2 : ℝ) else y6
        have hnz : ¬(a2 = 2 ∧ a3 = 2 ∧ a5 = 2 ∧ a6 = 2) := fun ⟨e2, e3, e5, e6⟩ => hall
          ⟨by by_contra h; simp [a2, h] at e2; linarith, by by_contra h; simp [a3, h] at e3; linarith,
           by by_contra h; simp [a5, h] at e5; linarith, by by_contra h; simp [a6, h] at e6; linarith⟩
        have ha_ok : ∀ {v : ℝ}, 2 ≤ v → v ≤ 2 * hminus → (if v ≤ 2.24 then (2 : ℝ) else v) = 2 ∨ (2.24 ≤ (if v ≤ 2.24 then (2 : ℝ) else v) ∧ (if v ≤ 2.24 then (2 : ℝ) else v) ≤ 2 * hminus) :=
          fun {v} _ hvh => by by_cases h : v ≤ 2.24; exact Or.inl (by simp [h]); exact Or.inr ⟨by simp [h]; linarith, by simp [h]; exact hvh⟩
        have ha_rng : ∀ {v : ℝ}, 2 ≤ v → v ≤ 2 * hminus → 2 ≤ (if v ≤ 2.24 then (2 : ℝ) else v) ∧ (if v ≤ 2.24 then (2 : ℝ) else v) ≤ 2 * hminus :=
          fun hvl hvh => by split_ifs; exact ⟨le_rfl, h2m⟩; exact ⟨hvl, hvh⟩
        have hmk : ∀ c2 c3 c5 c6, (2 ≤ c2 ∧ c2 ≤ 2 * hminus) → (2 ≤ c3 ∧ c3 ≤ 2 * hminus) → (2 ≤ c5 ∧ c5 ≤ 2 * hminus) → (2 ≤ c6 ∧ c6 ≤ 2 * hminus) →
            ∀ i, i ≠ 0 → i ≠ 3 → 2 ≤ vec6 y1 c2 c3 2 c5 c6 i ∧ vec6 y1 c2 c3 2 c5 c6 i ≤ 2 * hminus :=
          fun _ _ _ _ h2 h3 h5 h6 i hi0 hi3 => by fin_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi3 | exact h2 | exact h3 | exact h5 | exact h6
        have h0 := hwing_nz a2 a3 a5 a6 (ha_ok (by linarith) h2h) (ha_ok h3l h3h) (ha_ok h5l h5h) (ha_ok h6l h6h) hnz
        have hs1 := hpin_if 1 (Or.inl rfl) (vec6 y1 y2 a3 2 a5 a6) rfl rfl (hmk _ _ _ _ ⟨by linarith, h2h⟩ (ha_rng h3l h3h) (ha_rng h5l h5h) (ha_rng h6l h6h)) (by rw [hupd1]; exact h0)
        have hs2 := hpin_if 2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 2 a5 a6) rfl rfl (hmk _ _ _ _ ⟨by linarith, h2h⟩ ⟨h3l, h3h⟩ (ha_rng h5l h5h) (ha_rng h6l h6h)) (by rw [hupd2]; exact hs1)
        have hs4 := hpin_if 4 (Or.inr (Or.inr (Or.inl rfl))) (vec6 y1 y2 y3 2 y5 a6) rfl rfl (hmk _ _ _ _ ⟨by linarith, h2h⟩ ⟨h3l, h3h⟩ ⟨h5l, h5h⟩ (ha_rng h6l h6h)) (by rw [hupd4]; exact hs2)
        exact hpin_if 5 (Or.inr (Or.inr (Or.inr rfl))) (vec6 y1 y2 y3 2 y5 y6) rfl rfl (hmk _ _ _ _ ⟨by linarith, h2h⟩ ⟨h3l, h3h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩) (by rw [hupd5]; exact hs4)
    -- Pin y4 ∈ [2, 2.30] down to 2 via iyo_y4slab_d4!
    have hd3 : ∀ z : Fin 6 → ℝ, (tBox iyo_y4slab_d4_box).mem z → 0 < restDerivTarget 3 cfg z := by
      obtain ⟨h0l', h0h', hlo', hhi'⟩ := checkBoxTsk_sound (by norm_num) (by norm_num) (show checkBoxTsk iyo_y4slab_d4_box 2 1 22627417 8000000 = true by decide)
      have hsym_d3 : SymInvariant .v4 (RestTreeGoal [restDerivTarget 3 cfg] [] []) := by
        have hp : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
            ∀ z, RestTreeGoal [restDerivTarget 3 cfg] [] [] (permAct p z) → RestTreeGoal [restDerivTarget 3 cfg] [] [] z := fun p hp z hz => by
          rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
          · simp only [List.mem_singleton] at hF; subst hF
            exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by
              rwa [restDerivTarget_perm_V4_all 3 cfg p hp (fun i => by rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl) z,
                show p 3 = 3 from by rcases hp with rfl | rfl | rfl <;> rfl] at hFp⟩
          · cases hcg
          · cases ho
        exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr rfl))⟩
      intro z hz
      rcases restDeriv_tree_sound_analytic 3 cfg [] [] .v4 iyo_y4slab_d4_box iyo_y4slab_d4_tree iyo_y4slab_d4_ok
        (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo') (tBox_del_of_tsk (by norm_num at h0l'; linarith) h0h' (fun i _ => hlo' i) hhi')
        hsym_d3 z hz (fun h => absurd rfl h) with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF; exact hFp
      · cases hcg
      · cases ho
    have hpin4 := pin_axis_down_left 3 cfg (c_const := 0) (G := fun _ => False)
      (a := vec6 y1 y2 y3 2 y5 y6) (b := vec6 y1 y2 y3 2.3 y5 y6)
      (fun z hz i => by have hzi := (hz i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at hzi <;> linarith [two_hplus_eq])
      (fun z hz => dX_box_pos_tsk (by have := (hz 0).1; simp [vec6] at this; linarith [two_hplus_eq])
        (by have := (hz 0).2; simp [vec6] at this; linarith) fun i hi => by
          have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | (simp only [vec6] at hzi; exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩))
      (fun z hz i => by
        have hzi := hz i; fin_cases i <;> first | (simp only [cfg, cfgTsk, vec6, Bool.false_eq_true, ↓reduceIte] at hzi ⊢; linarith [two_h0_lt_two_hplus]) | (simp only [cfg, cfgTsk, vec6, ↓reduceIte] at hzi ⊢; linarith [two_hminus_lt_two_h0, two_h0_eq]))
      (fun _ _ _ h => by cases h) (fun _ _ _ _ _ h => False.elim h)
      (fun z hz hz3 => Or.inl (by
        have hzeq : z = vec6 y1 y2 y3 2 y5 y6 := by
          funext i; fin_cases i
          · exact le_antisymm (hz 0).2 (hz 0).1
          · exact le_antisymm (hz 1).2 (hz 1).1
          · exact le_antisymm (hz 2).2 (hz 2).1
          · exact hz3
          · exact le_antisymm (hz 4).2 (hz 4).1
          · exact le_antisymm (hz 5).2 (hz 5).1
        rw [hzeq, add_zero]; exact hy4eq2))
      (fun z hz _ => Or.inr (Or.inr (hd3 z (tBox_mem_of_check
        (show checkSubBox iyo_y4slab_d4_box (vec6 6627 2 2 2 2 2) (vec6 2500 1 1 1 1 1)
          (vec6 22627417 15397 15397 23 15397 15397) (vec6 8000000 6250 6250 10 6250 6250) = true by decide)
        fun i => by
          rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6]
          · have hz0 : z 0 = y1 := le_antisymm (hz 0).2 (hz 0).1; rw [hz0]; exact h1_rng
          · have hzi := hz 1; simp only [vec6] at hzi; exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
          · have hzi := hz 2; simp only [vec6] at hzi; exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
          · have hzi := hz 3; simp only [vec6] at hzi; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
          · have hzi := hz 4; simp only [vec6] at hzi; exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩
          · have hzi := hz 5; simp only [vec6] at hzi; exact ⟨by norm_num; linarith, by push_cast; linarith [two_hminus_hi_rat]⟩))))
      (vec6 y1 y2 y3 y4 y5 y6) (fun i => by fin_cases i <;> simp [vec6, h4l, h4le])
    have hpos := hpin4.resolve_right False.elim
    rw [add_zero, cfgTsk_eq] at hpos; exact Or.inl (le_of_lt hpos)

end Kepler.Nli.RestCompact.CloseW1A
