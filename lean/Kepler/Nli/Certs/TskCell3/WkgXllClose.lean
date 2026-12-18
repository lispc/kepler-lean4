/-
Kepler.Nli.TskCell3.WkgXllClose — Unconditional True-Standard-Three Closure of
BOTH `nliTskXLLIPLS` AND `nliTskWKGUESBsym` via a single 0-`sqrt` 0-`atan` Padé `[3,2]`
derivative certificate (`QPadeAll`, 327 pure-rational `Flat56` leaves) + 2D face certs
(`Xll2DAll` 143L, `Wkg2DAll` 208L).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.TskCell3.WkgXllCore
public import Kepler.Nli.Certs.TskCell3.Shards.QPadeAll
public import Kepler.Nli.Certs.TskCell3.Shards.Xll2DAll
public import Kepler.Nli.Certs.TskCell3.Shards.Wkg2DAll
public import Kepler.Nli.Certs.RestCompact.SharedW0
public import Kepler.Text.Packing.PA21.Tsk034Capstone

@[expose] public section

namespace Kepler.Nli.TskCell3

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrToQ_def FoldI evalOxFun evalOxFunI
  gchi0R gchi1R idxGetG_append idxGetG_cons_top fold_append_chain deltaXY mk2 mkc mk7 dXPartY dihYPerm
  dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5
  cOxIdx1 cOxIdx2 cOxIdx3)
open Kepler.Nli.Engines.RestCompact
open Kepler.Nli.RestCompact.SharedW0 (two_hminus_hi_rat two_h0_rat two_hplus_rat sqrt8_le_rat
  pin_axis_down_left tBox_pos_of_ge2)
open Kepler.Nli.TskCell3.Shards

set_option autoImplicit false
set_option maxRecDepth 300000

private def qrLeRat (q : OxI.QR) (num : Int) (den : Nat) : Bool := decide (q.n * den ≤ num * (q.d + 1))
private def ratLeQr (num : Int) (den : Nat) (q : OxI.QR) : Bool := decide (num * (q.d + 1) ≤ q.n * den)

private theorem qrLeRat_sound {q : OxI.QR} {num : Int} {den : Nat} (hd : 0 < den)
    (h : qrLeRat q num den = true) : (qrToQ q : ℝ) ≤ (num : ℝ) / den := by
  have h1 : q.n * den ≤ num * (q.d + 1) := of_decide_eq_true h
  rw [Kepler.Nli.RestCompact.SharedW0.qrToQ_toR, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

private theorem ratLeQr_sound {q : OxI.QR} {num : Int} {den : Nat} (hd : 0 < den)
    (h : ratLeQr num den q = true) : (num : ℝ) / den ≤ (qrToQ q : ℝ) := by
  have h1 : num * (q.d + 1) ≤ q.n * den := of_decide_eq_true h
  rw [Kepler.Nli.RestCompact.SharedW0.qrToQ_toR, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

private def checkBoxLoGe2 (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => ratLeQr 2 1 (b.lo i)

private theorem checkBoxLoGe2_sound {b : CBox6} (h : checkBoxLoGe2 b = true) :
    ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ) := fun i => by
  simp only [checkBoxLoGe2, List.all_eq_true] at h
  have := ratLeQr_sound (by norm_num) (h i (List.mem_finRange i)); norm_num at this; exact this

private def checkBoxLm (lm : Fin 6 → Bool) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => if lm i then qrLeRat (b.hi i) 63 25 else ratLeQr 63 25 (b.lo i)

private theorem checkBoxLm_sound {b : CBox6} (h : checkBoxLm cfgXll.lmMask b = true) :
    ∀ x : Fin 6 → ℝ, (tBox b).mem x → ∀ i : Fin 6, if cfgXll.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i := fun x hx i => by
  simp only [checkBoxLm, List.all_eq_true] at h
  simp only [tBox] at hx
  have hi := h i (List.mem_finRange i)
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [cfgXll, vec6, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · have hb := ratLeQr_sound (by norm_num) hi; norm_num at hb; linarith [(hx 0).1, two_h0_rat]
  · have hb := qrLeRat_sound (by norm_num) hi; norm_num at hb; linarith [(hx 1).2, two_h0_rat]
  · have hb := qrLeRat_sound (by norm_num) hi; norm_num at hb; linarith [(hx 2).2, two_h0_rat]
  · have hb := ratLeQr_sound (by norm_num) hi; norm_num at hb; linarith [(hx 3).1, two_h0_rat]
  · have hb := qrLeRat_sound (by norm_num) hi; norm_num at hb; linarith [(hx 4).2, two_h0_rat]
  · have hb := qrLeRat_sound (by norm_num) hi; norm_num at hb; linarith [(hx 5).2, two_h0_rat]

private def checkInBox (b : CBox6) (loN : Fin 6 → Int) (loD : Fin 6 → Nat)
    (hiN : Fin 6 → Int) (hiD : Fin 6 → Nat) : Bool :=
  (List.finRange 6).all fun i =>
    (loD i != 0) && (hiD i != 0) && ratLeQr (loN i) (loD i) (b.lo i) && qrLeRat (b.hi i) (hiN i) (hiD i)

private theorem checkInBox_sound {b : CBox6} {loN hiN : Fin 6 → Int} {loD hiD : Fin 6 → Nat}
    (h : checkInBox b loN loD hiN hiD = true) :
    ∀ z : Fin 6 → ℝ, (tBox b).mem z → ∀ i : Fin 6, (loN i : ℝ) / loD i ≤ z i ∧ z i ≤ (hiN i : ℝ) / hiD i := by
  simp only [checkInBox, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  intro z hz i
  have hb := h i (List.mem_finRange i)
  exact ⟨le_trans (ratLeQr_sound (Nat.pos_of_ne_zero hb.1.1.1) hb.1.2) (hz i).1,
         le_trans (hz i).2 (qrLeRat_sound (Nat.pos_of_ne_zero hb.1.1.2) hb.2)⟩

private def checkSubBox (b : CBox6) (loN : Fin 6 → Int) (loD : Fin 6 → Nat)
    (hiN : Fin 6 → Int) (hiD : Fin 6 → Nat) : Bool :=
  (List.finRange 6).all fun i =>
    (loD i != 0) && (hiD i != 0) && qrLeRat (b.lo i) (loN i) (loD i) && ratLeQr (hiN i) (hiD i) (b.hi i)

private theorem mem_box_6 {b : CBox6} {loN hiN : Fin 6 → Int} {loD hiD : Fin 6 → Nat}
    (h : checkSubBox b loN loD hiN hiD = true)
    {x0 x1 x2 x3 x4 x5 : ℝ}
    (h0 : (loN 0 : ℝ) / loD 0 ≤ x0 ∧ x0 ≤ (hiN 0 : ℝ) / hiD 0)
    (h1 : (loN 1 : ℝ) / loD 1 ≤ x1 ∧ x1 ≤ (hiN 1 : ℝ) / hiD 1)
    (h2 : (loN 2 : ℝ) / loD 2 ≤ x2 ∧ x2 ≤ (hiN 2 : ℝ) / hiD 2)
    (h3 : (loN 3 : ℝ) / loD 3 ≤ x3 ∧ x3 ≤ (hiN 3 : ℝ) / hiD 3)
    (h4 : (loN 4 : ℝ) / loD 4 ≤ x4 ∧ x4 ≤ (hiN 4 : ℝ) / hiD 4)
    (h5 : (loN 5 : ℝ) / loD 5 ≤ x5 ∧ x5 ≤ (hiN 5 : ℝ) / hiD 5) :
    (tBox b).mem (vec6 x0 x1 x2 x3 x4 x5) := by
  simp only [checkSubBox, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  intro i
  have hb := h i (List.mem_finRange i)
  have hL := qrLeRat_sound (Nat.pos_of_ne_zero hb.1.1.1) hb.1.2
  have hR := ratLeQr_sound (Nat.pos_of_ne_zero hb.1.1.2) hb.2
  fin_cases i <;> simp only [vec6] at hL hR ⊢
  · exact ⟨le_trans hL h0.1, le_trans h0.2 hR⟩
  · exact ⟨le_trans hL h1.1, le_trans h1.2 hR⟩
  · exact ⟨le_trans hL h2.1, le_trans h2.2 hR⟩
  · exact ⟨le_trans hL h3.1, le_trans h3.2 hR⟩
  · exact ⟨le_trans hL h4.1, le_trans h4.2 hR⟩
  · exact ⟨le_trans hL h5.1, le_trans h5.2 hR⟩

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

/-! ## 0. O(1) `FoldI` Prefix Stepping Helpers -/

private theorem nthOptG_zero {α : Type} (x : α) (xs : List α) : nthOptG (x :: xs) 0 = some x := rfl
private theorem nthOptG_ofNat {α : Type} (x : α) (xs : List α) (n : Nat) (h : n ≠ 0) :
    nthOptG (x :: xs) n = nthOptG xs (n - 1) := by cases n <;> simp_all [nthOptG]

private theorem nthOptG_app_lt {α : Type} : ∀ (m acc : List α) {k : Nat}, k < m.length →
    nthOptG (m ++ acc) k = nthOptG m k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: ms, acc, _ + 1, hk => nthOptG_app_lt ms acc (Nat.lt_of_succ_lt_succ hk)

private theorem idxG_app_lt' {α : Type} {m acc : List α} {base k : Nat} (hb : acc.length = base)
    (hk : k < base) : idxGetG (m ++ acc) k = idxGetG acc k :=
  idxGetG_append m acc k (hb.symm ▸ hk)

private theorem idxG_app_ge {α : Type} {m acc : List α} {base k : Nat} (hb : acc.length = base)
    (h1 : base ≤ k) (h2 : k < base + m.length) :
    idxGetG (m ++ acc) k = nthOptG m (m.length - 1 - (k - base)) := by
  unfold idxGetG
  have hlen : (m ++ acc).length = m.length + base := by rw [List.length_append, hb]
  rw [hlen, show m.length + base - 1 - k = m.length - 1 - (k - base) by omega]
  exact nthOptG_app_lt m acc (by omega)

private theorem idxG_head_app {α : Type} (f : α) (m acc : List α) {k : Nat}
    (hk : k = acc.length + m.length) : idxGetG ((f :: m) ++ acc) k = some f := by
  rw [List.cons_append, show k = (m ++ acc).length by simp [hk]; omega]
  exact idxGetG_cons_top f (m ++ acc)

private theorem foldI_cons_app {α : Type} {n : Nat} {step : List α → OxI.NNode n → Option α}
    {nd : OxI.NNode n} {ns : List (OxI.NNode n)} {m acc : List α} :
    FoldI step (nd :: ns) (m ++ acc) =
      match step (m ++ acc) nd with | some v => FoldI step ns ((v :: m) ++ acc) | none => none := rfl

private theorem foldI_nil_app {α : Type} {n : Nat} {step : List α → OxI.NNode n → Option α}
    {m acc : List α} : FoldI step [] (m ++ acc) = some (m ++ acc) := rfl

/-! ## 1. Analytic Padé `[3,2]` Upper Bound on `arctan t` (`t ≥ 0`) -/

private theorem arctan_le_pade32 {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ (4 / 9 : ℝ) * t + (25 / 9 : ℝ) * t / (5 + 3 * t ^ 2) := by
  let g : ℝ → ℝ := fun u => (4 / 9 : ℝ) * u + (25 / 9 : ℝ) * u / (5 + 3 * u ^ 2) - Real.arctan u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (4 * u ^ 6 / ((1 + u ^ 2) * (5 + 3 * u ^ 2) ^ 2)) u := fun u => by
    have hden : (5 + 3 * u ^ 2 : ℝ) ≠ 0 := by positivity
    have h1u : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    have hq := (((hasDerivAt_id u).const_mul (25 / 9 : ℝ)).div
      ((((hasDerivAt_pow 2 u).const_mul 3).const_add 5)) hden)
    exact ((((hasDerivAt_id u).const_mul (4 / 9 : ℝ)).add hq).sub (Real.hasDerivAt_arctan u)).congr_deriv
      (by dsimp only [id_eq]; field_simp [hden, h1u]; ring)
  have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
    (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
    (fun u _ => by rw [(hg_deriv u).deriv]; positivity)
  have h0 : g 0 ≤ g t := hmono Set.self_mem_Ici ht ht
  simp only [g, mul_zero, zero_div, add_zero, Real.arctan_zero, sub_zero] at h0; linarith

private theorem gchi1R_pos : 0 < gchi1R := by
  have hm2 := Kepler.Nli.Engines.OxCompact.mm2_bounds_real.1
  unfold gchi1R; exact div_pos (mul_pos (by norm_num) (div_pos (by linarith) Real.pi_pos)) (by norm_num)

private theorem sqrt_mul_dihYPerm1_le_pade {x : Fin 6 → ℝ}
    (hy1 : 0 < x 1) (hD : 0 < deltaXY x) (hd5 : 0 < dXPartY 4 x) :
    Real.sqrt (deltaXY x) * dihYPerm 1 x ≤
      (8 / 9 : ℝ) * (x 1 * deltaXY x * (dXPartY 4 x)⁻¹) +
      (50 / 9 : ℝ) * (x 1 * deltaXY x * dXPartY 4 x *
        (5 * (dXPartY 4 x * dXPartY 4 x) + 12 * (x 1 * x 1 * deltaXY x))⁻¹) := by
  set D := deltaXY x; set d5 := dXPartY 4 x
  have hD_perm : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = D := by
    unfold D deltaXY deltaX; ring
  have hdih : dihYPerm 1 x = Real.arctan (2 * x 1 * Real.sqrt D / d5) := by
    change dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) = _
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 (by rwa [hD_perm]), hD_perm, dXPartY_eq_dX4_4 x,
        show Real.sqrt (4 * (x 1 * x 1) * D) = 2 * x 1 * Real.sqrt D by
          rw [show 4 * (x 1 * x 1) * D = (2 * x 1) ^ 2 * D by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)],
        ← div_eq_mul_inv, neg_div, Real.arctan_neg]
    have hinv := Real.arctan_inv_of_pos (show 0 < 2 * x 1 * Real.sqrt D / d5 by positivity)
    rw [inv_div] at hinv; linarith
  rw [hdih]
  set t := 2 * x 1 * Real.sqrt D / d5
  refine le_trans (mul_le_mul_of_nonneg_left (arctan_le_pade32 (by positivity)) (Real.sqrt_nonneg D)) (le_of_eq ?_)
  have hsD2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hd5ne : d5 ≠ 0 := ne_of_gt hd5
  have hden2 : (5 * (d5 * d5) + 12 * (x 1 * x 1 * D) : ℝ) ≠ 0 := by positivity
  have ht2 : t ^ 2 = 4 * (x 1 * x 1) * D / (d5 * d5) := by
    dsimp only [t]; rw [div_pow, mul_pow, mul_pow, hsD2]; ring
  have h1 : Real.sqrt D * ((4 / 9 : ℝ) * t) = (8 / 9 : ℝ) * (x 1 * D * d5⁻¹) := by
    dsimp only [t]; rw [show Real.sqrt D * ((4 / 9 : ℝ) * (2 * x 1 * Real.sqrt D / d5)) =
      (8 / 9 : ℝ) * (x 1 * Real.sqrt D ^ 2 * d5⁻¹) by ring, hsD2]
  have h2 : Real.sqrt D * ((25 / 9 : ℝ) * t / (5 + 3 * t ^ 2)) =
      (50 / 9 : ℝ) * (x 1 * D * d5 * (5 * (d5 * d5) + 12 * (x 1 * x 1 * D))⁻¹) := by
    rw [ht2, show 5 + 3 * (4 * (x 1 * x 1) * D / (d5 * d5)) =
        (5 * (d5 * d5) + 12 * (x 1 * x 1 * D)) / (d5 * d5) by field_simp [hd5ne]; ring]
    dsimp only [t]
    rw [show Real.sqrt D * ((25 / 9 : ℝ) * (2 * x 1 * Real.sqrt D / d5) /
          ((5 * (d5 * d5) + 12 * (x 1 * x 1 * D)) / (d5 * d5))) =
        (50 / 9 : ℝ) * (x 1 * Real.sqrt D ^ 2 * d5 * (5 * (d5 * d5) + 12 * (x 1 * x 1 * D))⁻¹) by
          field_simp [hd5ne, hden2]; ring, hsD2]
  rw [mul_add, h1, h2]

/-! ## 2. Exact Target & Fold Soundness of `mkQPadeCFNodes` -/

noncomputable def qPadeCFTarget (x : Fin 6 → ℝ) : ℝ :=
  let diffC (k : Fin 6) : ℝ := restDerivCoef cfgXll k x * x 1 - restDerivCoef cfgXll 1 x * x k
  let upsA := upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let upsB := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  let alg :=
    x 1 * dXPartY 1 x * (1 / 12 : ℝ)
    + diffC 4 * x 4 * 2
    - (diffC 0 * x 0 * dXPartY 2 x + diffC 5 * x 5 * dXPartY 3 x) * upsA⁻¹ * 2
    - (diffC 2 * x 2 * dXPartY 0 x + diffC 3 * x 3 * dXPartY 5 x) * upsB⁻¹ * 2
  let D := deltaXY x
  let d5 := dXPartY 4 x
  let pDen := 5 * (d5 * d5) + 12 * (x 1 * x 1 * D)
  alg - gchi1R * ((8 / 9 : ℝ) * (x 1 * D * d5⁻¹) + (50 / 9 : ℝ) * (x 1 * D * d5 * pDen⁻¹))

theorem qPadeCFTarget_le_restDerivTarget {x : Fin 6 → ℝ}
    (hy1 : 0 < x 1) (hD : 0 < deltaXY x) (hd5 : 0 < dXPartY 4 x) :
    qPadeCFTarget x ≤ restDerivTarget 1 cfgXll x := by
  have hmul := mul_le_mul_of_nonneg_left (sqrt_mul_dihYPerm1_le_pade hy1 hD hd5) gchi1R_pos.le
  have hgQ : (qrToQ cfgXll.gQ : ℝ) = 1 := by unfold cfgXll; simp only [qrToQ_def]; norm_num
  unfold qPadeCFTarget restDerivTarget
  rw [show schlafliAxisTable 1 = (4, 0, 5, 2, 3, 2, 3, 0, 5) from rfl]; dsimp only
  rw [show fin6Of 0 = 0 from rfl, show fin6Of 2 = 2 from rfl, show fin6Of 3 = 3 from rfl,
      show fin6Of 4 = 4 from rfl, show fin6Of 5 = 5 from rfl, hgQ,
      show cfgXll.lmMask 1 = true from rfl, show cfgXll.hasBump = false from rfl]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero, Fin.val_one]; linarith

private theorem fold_qPadePrelude :
    ∃ (acc0 : List ((Fin 6 → ℝ) → ℝ)) (fS fD : (Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI qPadePreludeNodes [] = some acc0 ∧
      acc0.length = 50 ∧
      (∀ i : Fin 6, idxGetG acc0 i.val = some (fun x => x i)) ∧
      (∀ i : Fin 6, idxGetG acc0 (6 + i.val) = some (fun x => x i * x i)) ∧
      idxGetG acc0 14 = some (fun _ => (2 : ℝ)) ∧
      idxGetG acc0 15 = some (fun _ => (3 : ℝ)) ∧
      idxGetG acc0 16 = some (fun _ => (4 : ℝ)) ∧
      idxGetG acc0 21 = some (fun _ => gchi0R) ∧
      idxGetG acc0 22 = some (fun _ => gchi1R) ∧
      idxGetG acc0 27 = some fS ∧
      idxGetG acc0 47 = some fD ∧
      (∀ x, fS x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5) ∧
      (∀ x, fD x = deltaXY x) := by
  have c0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  have c1 : (qrToQ ⟨1, 0⟩ : ℝ) = 1 := by simp only [qrToQ_def]; norm_num
  have c2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by simp only [qrToQ_def]; norm_num
  have c3 : (qrToQ ⟨3, 0⟩ : ℝ) = 3 := by simp only [qrToQ_def]; norm_num
  have c4 : (qrToQ ⟨4, 0⟩ : ℝ) = 4 := by simp only [qrToQ_def]; norm_num
  have h1 : ∃ accH : List ((Fin 6 → ℝ) → ℝ), FoldI evalOxFunI (qPadePreludeNodes.take 28) [] = some accH ∧
      accH.length = 28 ∧
      (∀ i : Fin 6, idxGetG accH i.val = some (fun x => x i)) ∧
      (∀ i : Fin 6, idxGetG accH (6 + i.val) = some (fun x => x i * x i)) ∧
      idxGetG accH 14 = some (fun _ => (2 : ℝ)) ∧ idxGetG accH 15 = some (fun _ => (3 : ℝ)) ∧
      idxGetG accH 16 = some (fun _ => (4 : ℝ)) ∧ idxGetG accH 21 = some (fun _ => gchi0R) ∧
      idxGetG accH 22 = some (fun _ => gchi1R) ∧
      idxGetG accH 23 = some (fun x => x 0 * x 0 + x 1 * x 1) ∧
      ∃ fS, idxGetG accH 27 = some fS ∧ (∀ x, fS x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5) := by
    simp only [qPadePreludeNodes, List.take, FoldI, evalOxFunI, evalOxFun, mk2, mkc, mk7,
      idxGetG, nthOptG, List.length_cons, List.length_nil, c0, c1, c2, c3, c4]
    exact ⟨_, rfl, rfl, fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, fun x => show ((x 0 * x 0 + x 1 * x 1) + x 2 * x 2) + ((x 3 * x 3 + x 4 * x 4) + x 5 * x 5) = _ by ring⟩
  obtain ⟨accH, hhead, hlH, hyH, hxH, h14H, h15H, h16H, h21H, h22H, h23, fS, h27H, hfS⟩ := h1
  have hx0 : idxGetG accH 6 = some (fun x => x 0 * x 0) := hxH 0
  have hx1 : idxGetG accH 7 = some (fun x => x 1 * x 1) := hxH 1
  have hx2 : idxGetG accH 8 = some (fun x => x 2 * x 2) := hxH 2
  have hx3 : idxGetG accH 9 = some (fun x => x 3 * x 3) := hxH 3
  have hx4 : idxGetG accH 10 = some (fun x => x 4 * x 4) := hxH 4
  have hx5 : idxGetG accH 11 = some (fun x => x 5 * x 5) := hxH 5
  have hdel_raw : ∃ fD mDel, FoldI evalOxFunI ((qPadePreludeNodes.drop 28).take 20) ([] ++ accH) = some ((fD :: mDel) ++ accH) ∧
      mDel.length = 19 ∧ (∀ x, fD x = deltaXY x) := by
    dsimp only [qPadePreludeNodes, List.drop, List.take]
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalOxFunI, evalOxFun, mk2,
       idxG_app_lt' hlH, idxG_app_ge hlH, nthOptG_zero, nthOptG_ofNat,
       List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
       hx0, hx1, hx2, hx3, hx4, hx5, h16H, h23]
    exact ⟨_, _, rfl, rfl, fun _ => by unfold deltaXY deltaX; ring⟩
  obtain ⟨fD, mDel, hdel, hmDel, hfD⟩ := hdel_raw
  simp only [List.nil_append] at hdel
  set acc0 := [fun _ : Fin 6 → ℝ => (0 : ℝ), fun _ => (0 : ℝ)] ++ ((fD :: mDel) ++ accH)
  have htail : FoldI evalOxFunI (qPadePreludeNodes.drop 48) ((fD :: mDel) ++ accH) = some acc0 := by
    dsimp only [qPadePreludeNodes, List.drop]; simp only [FoldI, evalOxFunI, evalOxFun, mkc, c0, acc0]; rfl
  have hfull : FoldI evalOxFunI qPadePreludeNodes [] = some acc0 := by
    rw [show qPadePreludeNodes = qPadePreludeNodes.take 28 ++ ((qPadePreludeNodes.drop 28).take 20 ++ qPadePreludeNodes.drop 48) from rfl]
    exact fold_append_chain hhead (fold_append_chain hdel htail)
  have hltH : ∀ k < 28, idxGetG acc0 k = idxGetG accH k := fun k hk => by
    rw [show acc0 = ([fun _ => (0 : ℝ), fun _ => (0 : ℝ)] ++ (fD :: mDel)) ++ accH by simp [acc0],
        idxGetG_append _ accH k (by omega)]
  refine ⟨acc0, fS, fD, hfull, by simp [acc0, hmDel, hlH],
    fun i => by rw [hltH i.val (by omega)]; exact hyH i,
    fun i => by rw [hltH (6 + i.val) (by omega)]; exact hxH i,
    by rw [hltH 14 (by omega)]; exact h14H, by rw [hltH 15 (by omega)]; exact h15H,
    by rw [hltH 16 (by omega)]; exact h16H, by rw [hltH 21 (by omega)]; exact h21H,
    by rw [hltH 22 (by omega)]; exact h22H, by rw [hltH 27 (by omega)]; exact h27H,
    by rw [show acc0 = [fun _ => (0 : ℝ), fun _ => (0 : ℝ)] ++ ((fD :: mDel) ++ accH) from rfl,
           idxGetG_append _ _ 47 (by simp [hmDel, hlH])]; exact idxG_head_app fD mDel accH (by omega),
    hfS, hfD⟩

theorem mkQPadeCFNodes_vocab (tags : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkQPadeCFNodes tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  have h : ∀ nd ∈ mkQPadeCFNodes 0 [], nd.op ≤ 7 ∨ nd.op = 11 := by decide
  exact fun nd hnd => h nd hnd

private theorem fold_qpade_mid (a : List ((Fin 6 → ℝ) → ℝ)) (hla : a.length = 104)
    (hya : ∀ i : Fin 6, idxGetG a i.val = some (fun x => x i))
    (h21a : idxGetG a 21 = some (fun _ => gchi0R))
    (h22a : idxGetG a 22 = some (fun _ => gchi1R)) :
    let midNodes : List (OxI.NNode 6) :=
      [mkc ⟨1, 0⟩, mkc ⟨63, 24⟩, mkc ⟨0, 0⟩, mkc ⟨1, 11⟩] ++
      (diffCBlock cfgXll 1 4 104 105 106 108).1 ++ (diffCBlock cfgXll 1 0 104 105 106 111).1 ++
      (diffCBlock cfgXll 1 5 104 105 106 118).1 ++ (diffCBlock cfgXll 1 2 104 105 106 121).1 ++
      (diffCBlock cfgXll 1 3 104 105 106 124).1
    ∃ (mMid : List ((Fin 6 → ℝ) → ℝ)) (fd4 fd0 fd5 fd2 fd3 : (Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI midNodes a = some (mMid ++ a) ∧ mMid.length = 27 ∧
      idxGetG (mMid ++ a) 107 = some (fun _ => (1 / 12 : ℝ)) ∧
      idxGetG (mMid ++ a) 110 = some fd4 ∧ idxGetG (mMid ++ a) 117 = some fd0 ∧
      idxGetG (mMid ++ a) 120 = some fd5 ∧ idxGetG (mMid ++ a) 123 = some fd2 ∧
      idxGetG (mMid ++ a) 130 = some fd3 ∧
      (∀ x, fd4 x = gchi0R * 1 * (x 4 - x 1)) ∧
      (∀ x, fd0 x = 1 * (gchi0R * (x 0 - x 1) + gchi1R * x 1 * (x 0 - 63 / 25))) ∧
      (∀ x, fd5 x = gchi0R * 1 * (x 5 - x 1)) ∧ (∀ x, fd2 x = gchi0R * 1 * (x 2 - x 1)) ∧
      (∀ x, fd3 x = 1 * (gchi0R * (x 3 - x 1) + gchi1R * x 1 * (x 3 - 63 / 25))) := by
  have hy0 : idxGetG a 0 = some (fun x => x 0) := hya 0
  have hy1 : idxGetG a 1 = some (fun x => x 1) := hya 1
  have hy2 : idxGetG a 2 = some (fun x => x 2) := hya 2
  have hy3 : idxGetG a 3 = some (fun x => x 3) := hya 3
  have hy4 : idxGetG a 4 = some (fun x => x 4) := hya 4
  have hy5 : idxGetG a 5 = some (fun x => x 5) := hya 5
  have hq1 : (qrToQ ⟨1, 0⟩ : ℝ) = 1 := by simp only [qrToQ_def]; norm_num
  have hq63 : (qrToQ ⟨63, 24⟩ : ℝ) = 63 / 25 := by simp only [qrToQ_def]; norm_num
  have hq0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  have hq12 : (qrToQ ⟨1, 11⟩ : ℝ) = 1 / 12 := by simp only [qrToQ_def]; norm_num
  dsimp only; dsimp only [diffCBlock, cfgXll, vec6]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
    show ((0 : Int) != 0) = false from rfl, show (4 == 0) = false from rfl, show (0 == 0) = true from rfl,
    show (5 == 0) = false from rfl, show (2 == 0) = false from rfl, show (3 == 0) = false from rfl,
    List.cons_append, List.nil_append, Bool.and_true, Bool.and_false,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show a = [] ++ a from rfl]
  simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
    [foldI_cons_app, foldI_nil_app, evalOxFunI, evalOxFun, mk2, mkc,
     idxG_app_lt' hla, idxG_app_ge hla, nthOptG_zero, nthOptG_ofNat,
     List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
     hy0, hy1, hy2, hy3, hy4, hy5, h21a, h22a, hq1, hq63, hq0, hq12]
  simp only [List.nil_append]
  refine ⟨_, _, _, _, _, _, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  all_goals rw [idxG_app_ge hla (by omega) (by simp)]; rfl

private theorem fold_qpade_tail (a9 : List ((Fin 6 → ℝ) → ℝ)) (hla9 : a9.length = 143)
    {fD fdx0 fdx1 fdx2 fdx3 fdx4 fdx5 fd4 fd0 fd5 fd2 fd3 fuA fuB : (Fin 6 → ℝ) → ℝ}
    (gy : ∀ i : Fin 6, idxGetG a9 i.val = some (fun x => x i))
    (gx1 : idxGetG a9 7 = some (fun x => x 1 * x 1))
    (g14 : idxGetG a9 14 = some (fun _ => (2 : ℝ))) (g22 : idxGetG a9 22 = some (fun _ => gchi1R))
    (g47 : idxGetG a9 47 = some fD)
    (gd0 : idxGetG a9 58 = some fdx0) (gd1 : idxGetG a9 67 = some fdx1) (gd2 : idxGetG a9 76 = some fdx2)
    (gd3 : idxGetG a9 85 = some fdx3) (gd4 : idxGetG a9 94 = some fdx4) (gd5 : idxGetG a9 103 = some fdx5)
    (g107 : idxGetG a9 107 = some (fun _ => (1 / 12 : ℝ)))
    (g110 : idxGetG a9 110 = some fd4) (g117 : idxGetG a9 117 = some fd0) (g120 : idxGetG a9 120 = some fd5)
    (g123 : idxGetG a9 123 = some fd2) (g130 : idxGetG a9 130 = some fd3)
    (guA : idxGetG a9 136 = some fuA) (guB : idxGetG a9 142 = some fuB) :
    let tailNodes : List (OxI.NNode 6) :=
      [ mk2 4 1 67, mk2 4 143 107, mk2 4 110 4, mk2 4 145 14, mk2 2 144 146,
        mk2 4 117 0, mk2 4 148 76, mk2 4 120 5, mk2 4 150 85, mk2 2 149 151,
        mk2 5 136 0, mk2 4 152 153, mk2 4 154 14, mk2 3 147 155,
        mk2 4 123 2, mk2 4 157 58, mk2 4 130 3, mk2 4 159 103, mk2 2 158 160,
        mk2 5 142 0, mk2 4 161 162, mk2 4 163 14, mk2 3 156 164,
        mk2 5 94 0, mk2 4 94 94, mkc ⟨5, 0⟩, mk2 4 168 167, mk2 4 7 47,
        mkc ⟨12, 0⟩, mk2 4 171 170, mk2 2 169 172, mk2 5 173 0,
        mk2 4 1 47, mk2 4 175 166, mkc ⟨8, 8⟩, mk2 4 177 176,
        mk2 4 175 94, mk2 4 179 174, mkc ⟨50, 8⟩, mk2 4 181 180,
        mk2 2 178 182, mk2 4 22 183, mk2 3 165 184 ]
    ∃ ff mTail, FoldI evalOxFunI tailNodes a9 = some (ff :: mTail ++ a9) ∧
      ∀ x, ff x =
        (x 1 * fdx1 x * (1 / 12 : ℝ) + fd4 x * x 4 * 2
          - (fd0 x * x 0 * fdx2 x + fd5 x * x 5 * fdx3 x) * (fuA x)⁻¹ * 2
          - (fd2 x * x 2 * fdx0 x + fd3 x * x 3 * fdx5 x) * (fuB x)⁻¹ * 2) -
        gchi1R * ((8 / 9 : ℝ) * (x 1 * fD x * (fdx4 x)⁻¹) +
          (50 / 9 : ℝ) * (x 1 * fD x * fdx4 x * (5 * (fdx4 x * fdx4 x) + 12 * (x 1 * x 1 * fD x))⁻¹)) := by
  have gy0 : idxGetG a9 0 = some (fun x => x 0) := gy 0
  have gy1 : idxGetG a9 1 = some (fun x => x 1) := gy 1
  have gy2 : idxGetG a9 2 = some (fun x => x 2) := gy 2
  have gy3 : idxGetG a9 3 = some (fun x => x 3) := gy 3
  have gy4 : idxGetG a9 4 = some (fun x => x 4) := gy 4
  have gy5 : idxGetG a9 5 = some (fun x => x 5) := gy 5
  have hq5 : (qrToQ ⟨5, 0⟩ : ℝ) = 5 := by simp only [qrToQ_def]; norm_num
  have hq12i : (qrToQ ⟨12, 0⟩ : ℝ) = 12 := by simp only [qrToQ_def]; norm_num
  have hq89 : (qrToQ ⟨8, 8⟩ : ℝ) = 8 / 9 := by simp only [qrToQ_def]; norm_num
  have hq509 : (qrToQ ⟨50, 8⟩ : ℝ) = 50 / 9 := by simp only [qrToQ_def]; norm_num
  dsimp only; rw [show a9 = [] ++ a9 from rfl]
  simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
    [foldI_cons_app, foldI_nil_app, evalOxFunI, evalOxFun, mk2, mkc,
     idxG_app_lt' hla9, idxG_app_ge hla9, nthOptG_zero, nthOptG_ofNat,
     List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
     gy0, gy1, gy2, gy3, gy4, gy5, gx1, g14, g22, g47, gd0, gd1, gd2, gd3, gd4, gd5,
     g107, g110, g117, g120, g123, g130, guA, guB, hq5, hq12i, hq89, hq509]
  exact ⟨_, _, rfl, fun _ => rfl⟩

theorem fold_mkQPadeCFNodes (tags : Nat) (sqrts : List OxI.QR) :
    ∃ ff fs, FoldI evalOxFunI (mkQPadeCFNodes tags sqrts) [] = some (ff :: fs) ∧
      ∀ x, ff x = qPadeCFTarget x := by
  obtain ⟨acc0, fS, fD, hpre, hlen0, hy, hx, h14, h15, h16, h21, h22, h27, h47, hfS, hfD⟩ := fold_qPadePrelude
  have hx0 : idxGetG acc0 6 = some (fun x => x 0 * x 0) := hx 0
  have hx1 : idxGetG acc0 7 = some (fun x => x 1 * x 1) := hx 1
  have hx2 : idxGetG acc0 8 = some (fun x => x 2 * x 2) := hx 2
  have hx3 : idxGetG acc0 9 = some (fun x => x 3 * x 3) := hx 3
  have hx4 : idxGetG acc0 10 = some (fun x => x 4 * x 4) := hx 4
  have hx5 : idxGetG acc0 11 = some (fun x => x 5 * x 5) := hx 5
  obtain ⟨fdx0, m0, hdx0, hl0, hf0⟩ := fold_restDx4Block acc0 hx3 hx2 hx4 hx0 hx5 hx1
    h27 h14 h15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a1 := fdx0 :: m0 ++ acc0; have hla1 : a1.length = 59 := by simp [a1, hlen0]; simp at hl0; omega
  have g1 : ∀ k < 50, idxGetG a1 k = idxGetG acc0 k := fun k hk => idxGetG_append (fdx0 :: m0) acc0 k (by omega)
  obtain ⟨fdx1, m1, hdx1, hl1, hf1⟩ := fold_restDx4Block a1
    (by rw [g1 10 (by omega)]; exact hx 4) (by rw [g1 6 (by omega)]; exact hx 0) (by rw [g1 11 (by omega)]; exact hx 5)
    (by rw [g1 7 (by omega)]; exact hx 1) (by rw [g1 9 (by omega)]; exact hx 3) (by rw [g1 8 (by omega)]; exact hx 2)
    (by rw [g1 27 (by omega)]; exact h27) (by rw [g1 14 (by omega)]; exact h14) (by rw [g1 15 (by omega)]; exact h15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a2 := fdx1 :: m1 ++ a1; have hla2 : a2.length = 68 := by simp [a2, hla1]; simp at hl1; omega
  have g2 : ∀ k < 50, idxGetG a2 k = idxGetG acc0 k := fun k hk => by rw [idxGetG_append _ a1 k (by omega), g1 k hk]
  obtain ⟨fdx2, m2, hdx2, hl2, hf2⟩ := fold_restDx4Block a2
    (by rw [g2 11 (by omega)]; exact hx 5) (by rw [g2 6 (by omega)]; exact hx 0) (by rw [g2 10 (by omega)]; exact hx 4)
    (by rw [g2 8 (by omega)]; exact hx 2) (by rw [g2 9 (by omega)]; exact hx 3) (by rw [g2 7 (by omega)]; exact hx 1)
    (by rw [g2 27 (by omega)]; exact h27) (by rw [g2 14 (by omega)]; exact h14) (by rw [g2 15 (by omega)]; exact h15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a3 := fdx2 :: m2 ++ a2; have hla3 : a3.length = 77 := by simp [a3, hla2]; simp at hl2; omega
  have g3 : ∀ k < 50, idxGetG a3 k = idxGetG acc0 k := fun k hk => by rw [idxGetG_append _ a2 k (by omega), g2 k hk]
  obtain ⟨fdx3, m3, hdx3, hl3, hf3⟩ := fold_restDx4Block a3
    (by rw [g3 6 (by omega)]; exact hx 0) (by rw [g3 7 (by omega)]; exact hx 1) (by rw [g3 8 (by omega)]; exact hx 2)
    (by rw [g3 9 (by omega)]; exact hx 3) (by rw [g3 10 (by omega)]; exact hx 4) (by rw [g3 11 (by omega)]; exact hx 5)
    (by rw [g3 27 (by omega)]; exact h27) (by rw [g3 14 (by omega)]; exact h14) (by rw [g3 15 (by omega)]; exact h15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a4 := fdx3 :: m3 ++ a3; have hla4 : a4.length = 86 := by simp [a4, hla3]; simp at hl3; omega
  have g4 : ∀ k < 50, idxGetG a4 k = idxGetG acc0 k := fun k hk => by rw [idxGetG_append _ a3 k (by omega), g3 k hk]
  obtain ⟨fdx4, m4, hdx4, hl4, hf4⟩ := fold_restDx4Block a4
    (by rw [g4 7 (by omega)]; exact hx 1) (by rw [g4 8 (by omega)]; exact hx 2) (by rw [g4 6 (by omega)]; exact hx 0)
    (by rw [g4 10 (by omega)]; exact hx 4) (by rw [g4 11 (by omega)]; exact hx 5) (by rw [g4 9 (by omega)]; exact hx 3)
    (by rw [g4 27 (by omega)]; exact h27) (by rw [g4 14 (by omega)]; exact h14) (by rw [g4 15 (by omega)]; exact h15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a5 := fdx4 :: m4 ++ a4; have hla5 : a5.length = 95 := by simp [a5, hla4]; simp at hl4; omega
  have g5 : ∀ k < 50, idxGetG a5 k = idxGetG acc0 k := fun k hk => by rw [idxGetG_append _ a4 k (by omega), g4 k hk]
  obtain ⟨fdx5, m5, hdx5, hl5, hf5⟩ := fold_restDx4Block a5
    (by rw [g5 8 (by omega)]; exact hx 2) (by rw [g5 6 (by omega)]; exact hx 0) (by rw [g5 7 (by omega)]; exact hx 1)
    (by rw [g5 11 (by omega)]; exact hx 5) (by rw [g5 9 (by omega)]; exact hx 3) (by rw [g5 10 (by omega)]; exact hx 4)
    (by rw [g5 27 (by omega)]; exact h27) (by rw [g5 14 (by omega)]; exact h14) (by rw [g5 15 (by omega)]; exact h15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a6 := fdx5 :: m5 ++ a5; have hla6 : a6.length = 104 := by simp [a6, hla5]; simp at hl5; omega
  have g6 : ∀ k < 50, idxGetG a6 k = idxGetG acc0 k := fun k hk => by rw [idxGetG_append _ a5 k (by omega), g5 k hk]
  obtain ⟨mMid, fd4, fd0, fd5, fd2, fd3, hmid, hlMid, g107, g110, g117, g120, g123, g130, hfd4, hfd0, hfd5, hfd2, hfd3⟩ :=
    fold_qpade_mid a6 hla6 (fun i => by rw [g6 i.val (by omega)]; exact hy i) (by rw [g6 21 (by omega)]; exact h21) (by rw [g6 22 (by omega)]; exact h22)
  set a7 := mMid ++ a6; have hla7 : a7.length = 131 := by simp [a7, hlMid, hla6]
  have g7 : ∀ k < 50, idxGetG a7 k = idxGetG acc0 k := fun k hk => by rw [idxGetG_append _ a6 k (by omega), g6 k hk]
  obtain ⟨fuA, muA, huA, hluA, hfuA⟩ := fold_restUpsBlock a7
    (by rw [g7 7 (by omega)]; exact hx 1) (by rw [g7 6 (by omega)]; exact hx 0) (by rw [g7 11 (by omega)]; exact hx 5)
    (by rw [g7 16 (by omega)]; exact h16) (by omega) (by omega) (by omega) (by omega)
  set a8 := fuA :: muA ++ a7; have hla8 : a8.length = 137 := by simp [a8, hla7]; simp at hluA; omega
  have g8 : ∀ k < 50, idxGetG a8 k = idxGetG acc0 k := fun k hk => by rw [idxGetG_append _ a7 k (by omega), g7 k hk]
  obtain ⟨fuB, muB, huB, hluB, hfuB⟩ := fold_restUpsBlock a8
    (by rw [g8 7 (by omega)]; exact hx 1) (by rw [g8 8 (by omega)]; exact hx 2) (by rw [g8 9 (by omega)]; exact hx 3)
    (by rw [g8 16 (by omega)]; exact h16) (by omega) (by omega) (by omega) (by omega)
  set a9 := fuB :: muB ++ a8; have hla9 : a9.length = 143 := by simp [a9, hla8]; simp at hluB; omega
  have g9_0 : ∀ k < 50, idxGetG a9 k = idxGetG acc0 k := fun k hk => by rw [idxGetG_append _ a8 k (by omega), g8 k hk]
  have g9_7 : ∀ k < 131, idxGetG a9 k = idxGetG a7 k := fun k hk => by
    rw [show a9 = ((fuB :: muB) ++ (fuA :: muA)) ++ a7 by simp [a9, a8, List.append_assoc], idxGetG_append _ a7 k (by omega)]
  have g9_dx : ∀ {k}, k < 59 → idxGetG a9 k = idxGetG a1 k := fun hk => by
    rw [show a9 = ((fuB :: muB) ++ (fuA :: muA) ++ mMid ++ (fdx5 :: m5) ++ (fdx4 :: m4) ++ (fdx3 :: m3) ++ (fdx2 :: m2) ++ (fdx1 :: m1)) ++ a1 by
      simp [a9, a8, a7, a6, a5, a4, a3, a2, List.append_assoc], idxGetG_append _ a1 _ (by omega)]
  have gd0 : idxGetG a9 58 = some fdx0 := by rw [g9_dx (by omega)]; exact idxG_head_app fdx0 m0 acc0 (by simp at hl0; omega)
  have gd1 : idxGetG a9 67 = some fdx1 := by
    rw [show a9 = ((fuB :: muB) ++ (fuA :: muA) ++ mMid ++ (fdx5 :: m5) ++ (fdx4 :: m4) ++ (fdx3 :: m3) ++ (fdx2 :: m2)) ++ a2 by
      simp [a9, a8, a7, a6, a5, a4, a3, List.append_assoc], idxGetG_append _ a2 67 (by omega)]
    exact idxG_head_app fdx1 m1 a1 (by simp at hl1; omega)
  have gd2 : idxGetG a9 76 = some fdx2 := by
    rw [show a9 = ((fuB :: muB) ++ (fuA :: muA) ++ mMid ++ (fdx5 :: m5) ++ (fdx4 :: m4) ++ (fdx3 :: m3)) ++ a3 by
      simp [a9, a8, a7, a6, a5, a4, List.append_assoc], idxGetG_append _ a3 76 (by omega)]
    exact idxG_head_app fdx2 m2 a2 (by simp at hl2; omega)
  have gd3 : idxGetG a9 85 = some fdx3 := by
    rw [show a9 = ((fuB :: muB) ++ (fuA :: muA) ++ mMid ++ (fdx5 :: m5) ++ (fdx4 :: m4)) ++ a4 by
      simp [a9, a8, a7, a6, a5, List.append_assoc], idxGetG_append _ a4 85 (by omega)]
    exact idxG_head_app fdx3 m3 a3 (by simp at hl3; omega)
  have gd4 : idxGetG a9 94 = some fdx4 := by
    rw [show a9 = ((fuB :: muB) ++ (fuA :: muA) ++ mMid ++ (fdx5 :: m5)) ++ a5 by
      simp [a9, a8, a7, a6, List.append_assoc], idxGetG_append _ a5 94 (by omega)]
    exact idxG_head_app fdx4 m4 a4 (by simp at hl4; omega)
  have gd5 : idxGetG a9 103 = some fdx5 := by
    rw [show a9 = ((fuB :: muB) ++ (fuA :: muA) ++ mMid) ++ a6 by simp [a9, a8, a7, List.append_assoc],
        idxGetG_append _ a6 103 (by omega)]
    exact idxG_head_app fdx5 m5 a5 (by simp at hl5; omega)
  obtain ⟨ff, mTail, htail, hff_eq⟩ := fold_qpade_tail a9 hla9
    (fun i => by rw [g9_0 i.val (by omega)]; exact hy i)
    (by rw [g9_0 7 (by omega)]; exact hx 1) (by rw [g9_0 14 (by omega)]; exact h14)
    (by rw [g9_0 22 (by omega)]; exact h22) (by rw [g9_0 47 (by omega)]; exact h47)
    gd0 gd1 gd2 gd3 gd4 gd5
    (by rw [g9_7 107 (by omega)]; exact g107) (by rw [g9_7 110 (by omega)]; exact g110)
    (by rw [g9_7 117 (by omega)]; exact g117) (by rw [g9_7 120 (by omega)]; exact g120)
    (by rw [g9_7 123 (by omega)]; exact g123) (by rw [g9_7 130 (by omega)]; exact g130)
    (by rw [idxGetG_append _ a8 136 (by omega)]; exact idxG_head_app fuA muA a7 (by simp at hluA; omega))
    (idxG_head_app fuB muB a8 (by simp at hluB; omega))
  have hfull : FoldI evalOxFunI (mkQPadeCFNodes tags sqrts) [] = some (ff :: (mTail ++ a9)) := by
    have hch := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hpre hdx0) hdx1) hdx2) hdx3) hdx4) hdx5) hmid) huA) huB) htail
    rw [hlen0, hla1, hla2, hla3, hla4, hla5, hla7, hla8] at hch
    have h111 : 108 + (diffCBlock cfgXll 1 4 104 105 106 108).1.length = 111 := by decide
    have h118 : 111 + (diffCBlock cfgXll 1 0 104 105 106 111).1.length = 118 := by decide
    have h121 : 118 + (diffCBlock cfgXll 1 5 104 105 106 118).1.length = 121 := by decide
    have h124 : 121 + (diffCBlock cfgXll 1 2 104 105 106 121).1.length = 124 := by decide
    have h131 : 124 + (diffCBlock cfgXll 1 3 104 105 106 124).1.length = 131 := by decide
    have hd4 : (diffCBlock cfgXll 1 4 104 105 106 108).2 = 110 := by decide
    have hd0 : (diffCBlock cfgXll 1 0 104 105 106 111).2 = 117 := by decide
    have hd5 : (diffCBlock cfgXll 1 5 104 105 106 118).2 = 120 := by decide
    have hd2 : (diffCBlock cfgXll 1 2 104 105 106 121).2 = 123 := by decide
    have hd3 : (diffCBlock cfgXll 1 3 104 105 106 124).2 = 130 := by decide
    simpa only [mkQPadeCFNodes, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceMul,
      h111, h118, h121, h124, h131, hd4, hd0, hd5, hd2, hd3] using hch
  refine ⟨ff, mTail ++ a9, hfull, fun x => ?_⟩
  rw [hff_eq x, hfD x, hfuA x, hfuB x, hfd4 x, hfd0 x, hfd5 x, hfd2 x, hfd3 x,
      hf0 x (by rw [hfS]; ring), dXPartY_eq_dX4_0, hf1 x (by rw [hfS]; ring), dXPartY_eq_dX4_1,
      hf2 x (by rw [hfS]; ring), dXPartY_eq_dX4_2, hf3 x (hfS x), dXPartY_eq_dX4_3,
      hf4 x (by rw [hfS]; ring), dXPartY_eq_dX4_4, hf5 x (by rw [hfS]; ring), dXPartY_eq_dX4_5]
  have h1q : (qrToQ cfgXll.gQ : ℝ) = 1 := by unfold cfgXll; simp only [qrToQ_def]; norm_num
  have h0B : (qrToQ cfgXll.cB : ℝ) = 0 := by unfold cfgXll; simp only [qrToQ_def]; norm_num
  unfold qPadeCFTarget restDerivCoef; rw [h1q, h0B]; dsimp only
  simp only [cfgXll, vec6, Bool.false_eq_true, ↓reduceIte,
    show ((1 : Fin 6) = 0) = False by decide, show ((2 : Fin 6) = 0) = False by decide,
    show ((3 : Fin 6) = 0) = False by decide, show ((4 : Fin 6) = 0) = False by decide,
    show ((5 : Fin 6) = 0) = False by decide,
    show 4 * mm1 / Real.pi = gchi0R + (63 / 25 : ℝ) * gchi1R by unfold gchi0R gchi1R; ring]
  ring

/-! ## 3. Positivity of `d5` (`dXPartY 4`), `deltaXY`, and `restDerivTarget k` for all 4 wings -/

private theorem d5_pos_xll_wkg {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 15397 / 6250)
    (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250) (h3l : (6627 / 2500 : ℝ) ≤ x 3)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250) :
    0 < dXPartY 4 x := by
  rw [← dXPartY_eq_dX4_4]; unfold deltaX4
  set x0 := x 0 * x 0; set x1 := x 1 * x 1; set x2 := x 2 * x 2
  set x3 := x 3 * x 3; set x4 := x 4 * x 4; set x5 := x 5 * x 5
  have hx0 : (7 : ℝ) ≤ x0 := by nlinarith only [h0l]
  have hx1 : (4 : ℝ) ≤ x1 ∧ x1 ≤ 6.07 := ⟨by nlinarith only [h1l], by nlinarith only [h1l, h1h]⟩
  have hx2 : (4 : ℝ) ≤ x2 ∧ x2 ≤ 6.07 := ⟨by nlinarith only [h2l], by nlinarith only [h2l, h2h]⟩
  have hx3 : (7 : ℝ) ≤ x3 := by nlinarith only [h3l]
  have hx4 : (4 : ℝ) ≤ x4 ∧ x4 ≤ 6.07 := ⟨by nlinarith only [h4l], by nlinarith only [h4l, h4h]⟩
  have hx5 : (4 : ℝ) ≤ x5 ∧ x5 ≤ 6.07 := ⟨by nlinarith only [h5l], by nlinarith only [h5l, h5h]⟩
  rw [show -x2 * x0 - x1 * x4 + x2 * x5 + x0 * x3 - x5 * x3 + x1 * (-x1 + x2 + x0 - x4 + x5 + x3) =
      (x0 - x5) * (x3 - x2) + x1 * (x0 + x2 + x3 + x5 - x1 - 2 * x4) by ring]
  have ht1 : 0 ≤ (x0 - x5) * (x3 - x2) := mul_nonneg (by linarith only [hx0, hx5.2]) (by linarith only [hx3, hx2.2])
  have ht2 : 0 < x1 * (x0 + x2 + x3 + x5 - x1 - 2 * x4) :=
    mul_pos (by linarith only [hx1.1]) (by linarith only [hx0, hx1.2, hx2.1, hx3, hx4.2, hx5.1])
  linarith only [ht1, ht2]

private theorem deltaX_concave_1 (x2 x3 x4 x5 x6 a b x : ℝ)
    (hx4 : 0 ≤ x4) (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) :
    min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤ deltaX x x2 x3 x4 x5 x6 := by
  have hid : (b - a) * deltaX x x2 x3 x4 x5 x6 - (b - x) * deltaX a x2 x3 x4 x5 x6 -
      (x - a) * deltaX b x2 x3 x4 x5 x6 = x4 * (b - a) * (x - a) * (b - x) := by unfold deltaX; ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have : 0 ≤ x4 * (b - a) * (x - a) * (b - x) :=
    mul_nonneg (mul_nonneg (mul_nonneg hx4 hba.le) (sub_nonneg.mpr hax)) (sub_nonneg.mpr hxb)
  nlinarith [min_le_left (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6),
             min_le_right (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6)]

private theorem deltaX_pos_of_corners {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 x1 x2 x3 x4 x5 x6 : ℝ}
    (h10 : 0 ≤ l1) (h20 : 0 ≤ l2) (h30 : 0 ≤ l3) (h40 : 0 ≤ l4) (h50 : 0 ≤ l5) (h60 : 0 ≤ l6)
    (h1lt : l1 < u1) (h2lt : l2 < u2) (h3lt : l3 < u3) (h4lt : l4 < u4) (h5lt : l5 < u5) (h6lt : l6 < u6)
    (h1l : l1 ≤ x1) (h1h : x1 ≤ u1) (h2l : l2 ≤ x2) (h2h : x2 ≤ u2) (h3l : l3 ≤ x3) (h3h : x3 ≤ u3)
    (h4l : l4 ≤ x4) (h4h : x4 ≤ u4) (h5l : l5 ≤ x5) (h5h : x5 ≤ u5) (h6l : l6 ≤ x6) (h6h : x6 ≤ u6)
    (hcor : ∀ a1 a2 a3 a4 a5 a6 : ℝ, (a1 = l1 ∨ a1 = u1) → (a2 = l2 ∨ a2 = u2) →
      (a3 = l3 ∨ a3 = u3) → (a4 = l4 ∨ a4 = u4) → (a5 = l5 ∨ a5 = u5) → (a6 = l6 ∨ a6 = u6) →
      0 < deltaX a1 a2 a3 a4 a5 a6) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hs2 : ∀ a b c d e f, deltaX a b c d e f = deltaX b c a e f d := fun _ _ _ _ _ _ => by unfold deltaX; ring
  have hs3 : ∀ a b c d e f, deltaX a b c d e f = deltaX c a b f d e := fun _ _ _ _ _ _ => by unfold deltaX; ring
  have hs4 : ∀ a b c d e f, deltaX a b c d e f = deltaX d c e a f b := fun _ _ _ _ _ _ => by unfold deltaX; ring
  have hs5 : ∀ a b c d e f, deltaX a b c d e f = deltaX e a f b d c := fun _ _ _ _ _ _ => by unfold deltaX; ring
  have hs6 : ∀ a b c d e f, deltaX a b c d e f = deltaX f b d c e a := fun _ _ _ _ _ _ => by unfold deltaX; ring
  have c6 : ∀ a1 a2 a3 a4 a5, (a1=l1∨a1=u1) → (a2=l2∨a2=u2) → (a3=l3∨a3=u3) → (a4=l4∨a4=u4) → (a5=l5∨a5=u5) →
      0 < deltaX a1 a2 a3 a4 a5 x6 := fun _ _ _ _ _ h1 h2 h3 h4 h5 => by
    rw [hs6]; exact lt_of_lt_of_le (lt_min (by rw [← hs6]; exact hcor _ _ _ _ _ _ h1 h2 h3 h4 h5 (Or.inl rfl))
      (by rw [← hs6]; exact hcor _ _ _ _ _ _ h1 h2 h3 h4 h5 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l6 u6 x6 (by rcases h3 with rfl|rfl <;> linarith) h6l h6h h6lt)
  have c5 : ∀ a1 a2 a3 a4, (a1=l1∨a1=u1) → (a2=l2∨a2=u2) → (a3=l3∨a3=u3) → (a4=l4∨a4=u4) →
      0 < deltaX a1 a2 a3 a4 x5 x6 := fun _ _ _ _ h1 h2 h3 h4 => by
    rw [hs5]; exact lt_of_lt_of_le (lt_min (by rw [← hs5]; exact c6 _ _ _ _ _ h1 h2 h3 h4 (Or.inl rfl))
      (by rw [← hs5]; exact c6 _ _ _ _ _ h1 h2 h3 h4 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l5 u5 x5 (by rcases h2 with rfl|rfl <;> linarith) h5l h5h h5lt)
  have c4 : ∀ a1 a2 a3, (a1=l1∨a1=u1) → (a2=l2∨a2=u2) → (a3=l3∨a3=u3) → 0 < deltaX a1 a2 a3 x4 x5 x6 := fun _ _ _ h1 h2 h3 => by
    rw [hs4]; exact lt_of_lt_of_le (lt_min (by rw [← hs4]; exact c5 _ _ _ _ h1 h2 h3 (Or.inl rfl))
      (by rw [← hs4]; exact c5 _ _ _ _ h1 h2 h3 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l4 u4 x4 (by rcases h1 with rfl|rfl <;> linarith) h4l h4h h4lt)
  have c3 : ∀ a1 a2, (a1=l1∨a1=u1) → (a2=l2∨a2=u2) → 0 < deltaX a1 a2 x3 x4 x5 x6 := fun _ _ h1 h2 => by
    rw [hs3]; exact lt_of_lt_of_le (lt_min (by rw [← hs3]; exact c4 _ _ _ h1 h2 (Or.inl rfl))
      (by rw [← hs3]; exact c4 _ _ _ h1 h2 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l3 u3 x3 (by linarith) h3l h3h h3lt)
  have c2 : ∀ a1, (a1=l1∨a1=u1) → 0 < deltaX a1 x2 x3 x4 x5 x6 := fun _ h1 => by
    rw [hs2]; exact lt_of_lt_of_le (lt_min (by rw [← hs2]; exact c3 _ _ h1 (Or.inl rfl))
      (by rw [← hs2]; exact c3 _ _ h1 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l2 u2 x2 (by linarith) h2l h2h h2lt)
  exact lt_of_lt_of_le (lt_min (c2 l1 (Or.inl rfl)) (c2 u1 (Or.inr rfl)))
    (deltaX_concave_1 _ _ _ _ _ l1 u1 x1 (by linarith) h1l h1h h1lt)

private theorem dX_pos_xll {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 2.01) (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 2.01)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 2.8)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 2.01) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 2.01) : 0 < deltaXY x := by
  unfold deltaXY
  refine deltaX_pos_of_corners (l1 := 70000 / 10000) (u1 := 80010 / 10000) (l2 := 40000 / 10000) (u2 := 40401 / 10000)
    (l3 := 40000 / 10000) (u3 := 40401 / 10000) (l4 := 70000 / 10000) (u4 := 78400 / 10000)
    (l5 := 40000 / 10000) (u5 := 40401 / 10000) (l6 := 40000 / 10000) (u6 := 40401 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith only [h0l]) (by nlinarith only [h0l, h0h]) (by nlinarith only [h1l]) (by nlinarith only [h1l, h1h])
    (by nlinarith only [h2l]) (by nlinarith only [h2l, h2h]) (by nlinarith only [h3l]) (by nlinarith only [h3l, h3h])
    (by nlinarith only [h4l]) (by nlinarith only [h4l, h4h]) (by nlinarith only [h5l]) (by nlinarith only [h5l, h5h])
    (checkDeltaXCorners_sound (D := 10000) (by norm_num)
      (by decide : checkDeltaXCorners 70000 80010 40000 40401 40000 40401 70000 78400 40000 40401 40000 40401 = true))

private theorem dX_pos_wkg {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : (2.01 : ℝ) ≤ x 1) (h1h : x 1 ≤ 15397 / 6250) (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 22627417 / 8000000)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250) : 0 < deltaXY x := by
  unfold deltaXY
  refine deltaX_pos_of_corners (l1 := 70000 / 10000) (u1 := 80010 / 10000) (l2 := 40401 / 10000) (u2 := 60700 / 10000)
    (l3 := 40000 / 10000) (u3 := 60700 / 10000) (l4 := 70000 / 10000) (u4 := 80010 / 10000)
    (l5 := 40000 / 10000) (u5 := 60700 / 10000) (l6 := 40000 / 10000) (u6 := 60700 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith only [h0l]) (by nlinarith only [h0l, h0h]) (by nlinarith only [h1l]) (by nlinarith only [h1l, h1h])
    (by nlinarith only [h2l]) (by nlinarith only [h2l, h2h]) (by nlinarith only [h3l]) (by nlinarith only [h3l, h3h])
    (by nlinarith only [h4l]) (by nlinarith only [h4l, h4h]) (by nlinarith only [h5l]) (by nlinarith only [h5l, h5h])
    (checkDeltaXCorners_sound (D := 10000) (by norm_num)
      (by decide : checkDeltaXCorners 70000 80010 40401 60700 40000 60700 70000 80010 40000 60700 40000 60700 = true))

theorem qpade_pos_6d {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 15397 / 6250) (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 22627417 / 8000000)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250) :
    0 < qPadeCFTarget x := by
  have hgoal := checkRestTreeFlat56_sound [mkQPadeCFNodes] [qPadeCFTarget] [] [] .id
    box_QPadeAll rfl (by trivial) (restCornerDom_symInv_all .id)
    (fun idx mk F hmk hF => by
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hmk hF; subst hmk hF
        exact ⟨mkQPadeCFNodes_vocab, fun tags sqrts _ =>
          let ⟨ff, fs, hf, heq⟩ := fold_mkQPadeCFNodes tags sqrts; ⟨ff, fs, hf, fun z _ _ _ => heq z⟩⟩
      | succ _ => simp at hmk)
    tree_QPadeAll box_QPadeAll (fun _ h => h) (fun h => absurd rfl h) ok_QPadeAll x
    (by
      have hxvec : vec6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := funext fun i => by fin_cases i <;> rfl
      rw [← hxvec]
      exact mem_box_6 (show checkSubBox box_QPadeAll (vec6 6627 2 2 6627 2 2) (vec6 2500 1 1 2500 1 1)
        (vec6 22627417 15397 15397 22627417 15397 15397) (vec6 8000000 6250 6250 8000000 6250 6250) = true by decide)
        (by simp only [vec6]; exact ⟨by push_cast; exact h0l, by push_cast; exact h0h⟩)
        (by simp only [vec6]; exact ⟨by norm_num; exact h1l, by push_cast; exact h1h⟩)
        (by simp only [vec6]; exact ⟨by norm_num; exact h2l, by push_cast; exact h2h⟩)
        (by simp only [vec6]; exact ⟨by push_cast; exact h3l, by push_cast; exact h3h⟩)
        (by simp only [vec6]; exact ⟨by norm_num; exact h4l, by push_cast; exact h4h⟩)
        (by simp only [vec6]; exact ⟨by norm_num; exact h5l, by push_cast; exact h5h⟩))
    (fun h => absurd rfl h)
  rcases hgoal with ⟨F, hF, hpos⟩ | ⟨_, hcg, _⟩ | ⟨_, hp, _⟩
  · simp only [List.mem_singleton] at hF; exact hF ▸ hpos
  · cases hcg
  · cases hp

theorem wing_deriv_pos_6d (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 15397 / 6250) (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 22627417 / 8000000)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250)
    (hdel : 0 < deltaXY x) :
    0 < restDerivTarget k cfgXll x := by
  have h1_of : ∀ z : Fin 6 → ℝ,
      (6627 / 2500 : ℝ) ≤ z 0 → z 0 ≤ 22627417 / 8000000 → 2 ≤ z 1 → z 1 ≤ 15397 / 6250 →
      2 ≤ z 2 → z 2 ≤ 15397 / 6250 → (6627 / 2500 : ℝ) ≤ z 3 → z 3 ≤ 22627417 / 8000000 →
      2 ≤ z 4 → z 4 ≤ 15397 / 6250 → 2 ≤ z 5 → z 5 ≤ 15397 / 6250 →
      0 < deltaXY z → 0 < restDerivTarget 1 cfgXll z := fun z b0l b0h b1l b1h b2l b2h b3l b3h b4l b4h b5l b5h hdz =>
    lt_of_lt_of_le (qpade_pos_6d b0l b0h b1l b1h b2l b2h b3l b3h b4l b4h b5l b5h)
      (qPadeCFTarget_le_restDerivTarget (by linarith) hdz (d5_pos_xll_wkg b0l b1l b1h b2l b2h b3l b4l b4h b5l b5h))
  have hlm_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ i : Fin 6, cfgXll.lmMask (p i) = cfgXll.lmMask i := fun p hp i => by
    rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
  rcases hk with rfl | rfl | rfl | rfl
  · exact h1_of x h0l h0h h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h hdel
  · have h := h1_of (permAct cOxIdx1 x) h0l h0h h2l h2h h1l h1h h3l h3h h5l h5h h4l h4h
      (by change 0 < yOfX deltaX _ _ _ _ _ _; rw [(v4_perm_invariants cOxIdx1 (Or.inl rfl) x).1]; exact hdel)
    rwa [restDerivTarget_perm_V4_all 1 cfgXll cOxIdx1 (Or.inl rfl) (hlm_p cOxIdx1 (Or.inl rfl)) x] at h
  · have h := h1_of (permAct cOxIdx2 x) h0l h0h h4l h4h h5l h5h h3l h3h h1l h1h h2l h2h
      (by change 0 < yOfX deltaX _ _ _ _ _ _; rw [(v4_perm_invariants cOxIdx2 (Or.inr (Or.inl rfl)) x).1]; exact hdel)
    rwa [restDerivTarget_perm_V4_all 1 cfgXll cOxIdx2 (Or.inr (Or.inl rfl)) (hlm_p cOxIdx2 (Or.inr (Or.inl rfl))) x] at h
  · have h := h1_of (permAct cOxIdx3 x) h0l h0h h5l h5h h4l h4h h3l h3h h2l h2h h1l h1h
      (by change 0 < yOfX deltaX _ _ _ _ _ _; rw [(v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl)) x).1]; exact hdel)
    rwa [restDerivTarget_perm_V4_all 1 cfgXll cOxIdx3 (Or.inr (Or.inr rfl)) (hlm_p cOxIdx3 (Or.inr (Or.inr rfl))) x] at h

private theorem restGamma4F_cfgXll_eq (x : Fin 6 → ℝ) :
    restGamma4F cfgXll x = gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun := by
  unfold restGamma4F cfgXll; simp only [Bool.false_eq_true, ↓reduceIte, qrToQ_def]; norm_num

/-! ## 4. Closure of `nliTskXLLIPLS` (143 2D leaves) & `nliTskWKGUESBsym` (208 2D leaves) -/

private theorem pin_4wings_xll_wkg {y1 y2 y3 y4 y5 y6 w1lo wHi : ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ y1) (h0h : y1 ≤ 22627417 / 8000000)
    (h3l : (6627 / 2500 : ℝ) ≤ y4) (h3h : y4 ≤ 22627417 / 8000000)
    (hw1 : 2 ≤ w1lo) (hwhi : w1lo ≤ wHi) (hwhi_le : wHi ≤ 15397 / 6250)
    (hy2 : w1lo ≤ y2 ∧ y2 ≤ wHi) (hy3 : 2 ≤ y3 ∧ y3 ≤ wHi) (hy5 : 2 ≤ y5 ∧ y5 ≤ wHi) (hy6 : 2 ≤ y6 ∧ y6 ≤ wHi)
    (hdX : ∀ u : Fin 6 → ℝ, u 0 = y1 → w1lo ≤ u 1 ∧ u 1 ≤ wHi → 2 ≤ u 2 ∧ u 2 ≤ wHi →
      u 3 = y4 → 2 ≤ u 4 ∧ u 4 ≤ wHi → 2 ≤ u 5 ∧ u 5 ≤ wHi → 0 < deltaXY u)
    (hbase : 0 < restGamma4F cfgXll (vec6 y1 w1lo 2 y4 2 2)) :
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  have hh0 := two_h0_rat
  have pin1 : ∀ (k : Fin 6) (_ : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) (a b : Fin 6 → ℝ),
      a 0 = y1 → b 0 = y1 → a 3 = y4 → b 3 = y4 → w1lo ≤ a 1 → b 1 ≤ wHi →
      (∀ i : Fin 6, i = 2 ∨ i = 4 ∨ i = 5 → 2 ≤ a i ∧ b i ≤ wHi) →
      (∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → z k = a k → 0 < restGamma4F cfgXll z) →
      ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → 0 < restGamma4F cfgXll z := by
    intro k hk a b ha0 hb0 ha3 hb3 ha1 hb1 hwb hface z hz
    have hdel : ∀ u : Fin 6 → ℝ, (∀ i, a i ≤ u i ∧ u i ≤ b i) → 0 < deltaXY u := fun u hu =>
      hdX u (by linarith [(hu 0).1, (hu 0).2]) ⟨by linarith [(hu 1).1], by linarith [(hu 1).2]⟩
        ⟨by linarith [(hu 2).1, (hwb 2 (Or.inl rfl)).1], by linarith [(hu 2).2, (hwb 2 (Or.inl rfl)).2]⟩
        (by linarith [(hu 3).1, (hu 3).2])
        ⟨by linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inl rfl))).1], by linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inl rfl))).2]⟩
        ⟨by linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr rfl))).1], by linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr rfl))).2]⟩
    have hres := pin_axis_down_left k cfgXll (G := fun _ => False) (c_const := 0) (a := a) (b := b)
      (fun u hu i => by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
        · linarith [(hu 0).1, ha0]
        · linarith [(hu 1).1, ha1]
        · linarith [(hu 2).1, (hwb 2 (Or.inl rfl)).1]
        · linarith [(hu 3).1, ha3]
        · linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inl rfl))).1]
        · linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr rfl))).1])
      hdel
      (fun u hu i => by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [cfgXll, vec6, Bool.false_eq_true, ↓reduceIte]
        · linarith [(hu 0).1, ha0]
        · linarith [(hu 1).2, hb1]
        · linarith [(hu 2).2, (hwb 2 (Or.inl rfl)).2]
        · linarith [(hu 3).1, ha3]
        · linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inl rfl))).2]
        · linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr rfl))).2])
      (fun _ _ _ hlm => by rcases hk with rfl|rfl|rfl|rfl <;> simp [cfgXll, vec6] at hlm)
      (fun _ _ _ _ _ h => h) (fun u hu huk => Or.inl (by rw [add_zero]; exact hface u hu huk))
      (fun u hu _ => Or.inr (Or.inr (wing_deriv_pos_6d k hk
        (by linarith [(hu 0).1, ha0]) (by linarith [(hu 0).2, hb0]) (by linarith [(hu 1).1, ha1]) (by linarith [(hu 1).2, hb1])
        (by linarith [(hu 2).1, (hwb 2 (Or.inl rfl)).1]) (by linarith [(hu 2).2, (hwb 2 (Or.inl rfl)).2])
        (by linarith [(hu 3).1, ha3]) (by linarith [(hu 3).2, hb3])
        (by linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inl rfl))).1]) (by linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inl rfl))).2])
        (by linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr rfl))).1]) (by linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr rfl))).2])
        (hdel u hu)))) z hz
    rcases hres with hpos | hF
    · simpa using hpos
    · exact hF.elim
  have s5 : ∀ z, (∀ i, vec6 y1 w1lo 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 w1lo 2 y4 2 wHi i) → 0 < restGamma4F cfgXll z :=
    pin1 5 (Or.inr (Or.inr (Or.inr rfl))) _ _ rfl rfl rfl rfl le_rfl hwhi
      (fun i hi => by rcases hi with rfl|rfl|rfl <;> simp only [vec6] <;> exact ⟨le_rfl, by linarith⟩)
      (fun z hz hz5 => by
        rw [show z = vec6 y1 w1lo 2 y4 2 2 by funext i; have hzi := hz i; fin_cases i <;> first | exact hz5 | (simp only [vec6] at hzi ⊢; linarith)]
        exact hbase)
  have s4 : ∀ z, (∀ i, vec6 y1 w1lo 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 w1lo 2 y4 wHi wHi i) → 0 < restGamma4F cfgXll z :=
    pin1 4 (Or.inr (Or.inr (Or.inl rfl))) _ _ rfl rfl rfl rfl le_rfl hwhi
      (fun i hi => by rcases hi with rfl|rfl|rfl <;> simp only [vec6] <;> exact ⟨le_rfl, by linarith⟩)
      (fun z hz hz4 => s5 z fun i => by have hzi := hz i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [vec6] at hz4 hzi ⊢; exact ⟨by linarith, by linarith⟩))
  have s2 : ∀ z, (∀ i, vec6 y1 w1lo 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 w1lo wHi y4 wHi wHi i) → 0 < restGamma4F cfgXll z :=
    pin1 2 (Or.inr (Or.inl rfl)) _ _ rfl rfl rfl rfl le_rfl hwhi
      (fun i hi => by rcases hi with rfl|rfl|rfl <;> simp only [vec6] <;> exact ⟨le_rfl, by linarith⟩)
      (fun z hz hz2 => s4 z fun i => by have hzi := hz i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [vec6] at hz2 hzi ⊢; exact ⟨by linarith, by linarith⟩))
  have s1 : ∀ z, (∀ i, vec6 y1 w1lo 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 wHi wHi y4 wHi wHi i) → 0 < restGamma4F cfgXll z :=
    pin1 1 (Or.inl rfl) _ _ rfl rfl rfl rfl le_rfl le_rfl
      (fun i hi => by rcases hi with rfl|rfl|rfl <;> simp only [vec6] <;> exact ⟨le_rfl, by linarith⟩)
      (fun z hz hz1 => s2 z fun i => by have hzi := hz i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [vec6] at hz1 hzi ⊢; exact ⟨by linarith, by linarith⟩))
  have hfin := s1 (vec6 y1 y2 y3 y4 y5 y6) fun i => by fin_cases i <;> simp only [vec6] <;> exact ⟨by linarith, by linarith⟩
  rwa [restGamma4F_cfgXll_eq] at hfin

theorem nliTskXLLIPLS : bank_TSKAJXYXLLIPLS := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hhp := two_hplus_rat; have hh0 := two_h0_rat; have hs8 := sqrt8_le_rat
  have hz_xll := checkInBox_sound (show checkInBox box_Xll2DAll (vec6 6627 2 2 6627 2 2) (vec6 2500 1 1 2500 1 1)
    (vec6 22627417 201 201 28 201 201) (vec6 8000000 100 100 10 100 100) = true by decide)
  have hbase : 0 < restGamma4F cfgXll (vec6 y1 2 2 y4 2 2) := by
    have hgoal := restGamma4_tree_sound_flat56 cfgXll [] [] .id box_Xll2DAll tree_Xll2DAll ok_Xll2DAll
      (fun h => absurd rfl h)
      (tBox_pos_of_ge2 (checkBoxLoGe2_sound (by decide)))
      (fun z hz => by
        have h := hz_xll z hz
        have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
        simp only [vec6] at h0 h1 h2 h3 h4 h5; norm_num at h0 h1 h2 h3 h4 h5
        exact dX_pos_xll h0.1 h0.2 h1.1 (by linarith only [h1.2]) h2.1 (by linarith only [h2.2])
          h3.1 (by linarith only [h3.2]) h4.1 (by linarith only [h4.2]) h5.1 (by linarith only [h5.2]))
      (checkBoxLm_sound (by decide))
      (by trivial) (vec6 y1 2 2 y4 2 2)
      (mem_box_6 (show checkSubBox box_Xll2DAll (vec6 6627 2 2 6627 2 2) (vec6 2500 1 1 2500 1 1)
        (vec6 22627417 2 2 28 2 2) (vec6 8000000 1 1 10 1 1) = true by decide)
        (by simp only [vec6]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by simp only [vec6]; norm_num) (by simp only [vec6]; norm_num)
        (by simp only [vec6]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by simp only [vec6]; norm_num) (by simp only [vec6]; norm_num))
      (fun h => absurd rfl h)
    rcases hgoal with ⟨F, hF, hpos⟩ | ⟨_, hcg, _⟩ | ⟨_, hp, _⟩
    · simp only [List.mem_singleton] at hF; exact hF ▸ hpos
    · cases hcg
    · cases hp
  exact pin_4wings_xll_wkg (w1lo := 2) (wHi := 2.01) (by linarith) (by linarith) (by linarith) (by linarith)
    le_rfl (by norm_num) (by norm_num) ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩
    (fun u hu0 hu1 hu2 hu3 hu4 hu5 => dX_pos_xll (by linarith) (by linarith) hu1.1 hu1.2 hu2.1 hu2.2 (by linarith) (by linarith) hu4.1 hu4.2 hu5.1 hu5.2) hbase

theorem nliTskWKGUESBsym : bank_TSKAJXYWKGUESBsym := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases h14 : y1 < y4
  · exact Or.inr (Or.inr (Or.inr (Or.inr h14)))
  left; have h41 : y4 ≤ y1 := not_lt.mp h14
  have hhp := two_hplus_rat; have hhm := two_hminus_hi_rat; have hh0 := two_h0_rat; have hs8 := sqrt8_le_rat
  have hz_wkg := checkInBox_sound (show checkInBox box_Wkg2DAll (vec6 6627 201 2 6627 2 2) (vec6 2500 100 1 2500 1 1)
    (vec6 22627417 15397 15397 22627417 15397 15397) (vec6 8000000 6250 6250 8000000 6250 6250) = true by decide)
  have hbase : 0 < restGamma4F cfgXll (vec6 y1 2.01 2 y4 2 2) := by
    have hgoal := restGamma4_tree_sound_flat56 cfgXll [] [(⟨0, by decide⟩, ⟨3, by decide⟩)] .id
      box_Wkg2DAll tree_Wkg2DAll ok_Wkg2DAll (fun h => absurd rfl h)
      (tBox_pos_of_ge2 (checkBoxLoGe2_sound (by decide)))
      (fun z hz => by
        have h := hz_wkg z hz
        have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
        simp only [vec6] at h0 h1 h2 h3 h4 h5; norm_num at h0 h1 h2 h3 h4 h5
        exact dX_pos_wkg h0.1 h0.2 (by linarith only [h1.1]) h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2)
      (checkBoxLm_sound (by decide))
      (by trivial) (vec6 y1 2.01 2 y4 2 2)
      (mem_box_6 (show checkSubBox box_Wkg2DAll (vec6 6627 201 2 6627 2 2) (vec6 2500 100 1 2500 1 1)
        (vec6 22627417 201 2 22627417 2 2) (vec6 8000000 100 1 8000000 1 1) = true by decide)
        (by simp only [vec6]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by simp only [vec6]; norm_num) (by simp only [vec6]; norm_num)
        (by simp only [vec6]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by simp only [vec6]; norm_num) (by simp only [vec6]; norm_num))
      (fun h => absurd rfl h)
    rcases hgoal with ⟨F, hF, hpos⟩ | ⟨_, hcg, _⟩ | ⟨p, hp, hlt⟩
    · simp only [List.mem_singleton] at hF; exact hF ▸ hpos
    · cases hcg
    · simp only [List.mem_singleton] at hp; subst hp; simp only [vec6] at hlt; linarith
  exact pin_4wings_xll_wkg (w1lo := 2.01) (wHi := 15397 / 6250) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) le_rfl ⟨h2l, by linarith⟩ ⟨h3l, by linarith⟩ ⟨h5l, by linarith⟩ ⟨h6l, by linarith⟩
    (fun u hu0 hu1 hu2 hu3 hu4 hu5 => dX_pos_wkg (by linarith) (by linarith) hu1.1 hu1.2 hu2.1 hu2.2 (by linarith) (by linarith) hu4.1 hu4.2 hu5.1 hu5.2) hbase

end Kepler.Nli.TskCell3
