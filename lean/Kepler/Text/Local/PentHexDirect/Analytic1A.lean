/-
  Kepler.Text.Local.PentHexDirect.Analytic1A

  Analytic Bridge for Shared Derivatives (`dy5`, `dy4`, `dy4_pro`) and ALL FIVE `1A` Bounds
  across `std5`, `pent_diag`, `pent_pro`, and `std6`:
  - `ph_1AEar_ge`     (`≥ 103/1000  = 0.1030`)
  - `ph_1AEarDiag_ge` (`≥ 1135/10000 = 0.1135`)
  - `ph_1AMid_ge`     (`≥ 2759/10000 = 0.2759`)
  - `ph_1AMidDiag_ge` (`≥ 43/100    = 0.4300`)
  - `ph_1AMidPro_ge`  (`≥ 44/100    = 0.4400`)

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.CertSoundFolds56A
public import Kepler.Text.Local.PentHexDirect.CertSoundDirect56
public import Kepler.Text.Local.PentHexDirect.Shards.CertSmall
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1AEar
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1AEarDiag
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1AMid
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1AMidDiag
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1AMidPro

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

/-! ## 1. Shared Box-Membership & 64-Corner `LpDeltaCond` Builders -/

theorem mem_tBox_of_6_ph {b : CBox6} {x : Fin 6 → ℝ}
    (h0 : (qrToQ (b.lo 0) : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ (b.hi 0) : ℝ))
    (h1 : (qrToQ (b.lo 1) : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ (b.hi 1) : ℝ))
    (h2 : (qrToQ (b.lo 2) : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ (b.hi 2) : ℝ))
    (h3 : (qrToQ (b.lo 3) : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ (b.hi 3) : ℝ))
    (h4 : (qrToQ (b.lo 4) : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ (b.hi 4) : ℝ))
    (h5 : (qrToQ (b.lo 5) : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ (b.hi 5) : ℝ)) :
    (tBox b).mem x := by
  intro i; fin_cases i <;> assumption

lemma mem_tBox_coord_ph {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) :
    (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i

lemma vec6_0_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 0 = a := rfl
lemma vec6_1_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 1 = b := rfl
lemma vec6_2_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 2 = c := rfl
lemma vec6_3_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 3 = d := rfl
lemma vec6_4_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 4 = e := rfl
lemma vec6_5_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 5 = f := rfl

lemma qr_val_2_ph : (qrToQ ⟨(2 : Int), 0⟩ : ℝ) = 2 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
lemma qr_val_252_ph : (qrToQ ⟨(63 : Int), 24⟩ : ℝ) = 63 / 25 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
lemma qr_val_28284_ph : (qrToQ ⟨(7071 : Int), 2499⟩ : ℝ) = 7071 / 2500 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
lemma qr_val_301_ph : (qrToQ ⟨(301 : Int), 99⟩ : ℝ) = 301 / 100 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
lemma qr_val_3237_ph : (qrToQ ⟨(3237 : Int), 999⟩ : ℝ) = 3237 / 1000 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

lemma mem_std_y_ph {x : ℝ} (h : 2 ≤ x ∧ x ≤ 63 / 25) : ((40000 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((63504 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; exact ⟨by nlinarith, by nlinarith⟩
lemma mem_eq2_4_ph {x : ℝ} (h : 2 ≤ x ∧ x ≤ 2) : ((40000 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((40000 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; exact ⟨by nlinarith, by nlinarith⟩
lemma mem_eq252_4_ph {x : ℝ} (h : 63 / 25 ≤ x ∧ x ≤ 63 / 25) : ((63504 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((63504 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; exact ⟨by nlinarith, by nlinarith⟩
lemma mem_d252_301_4_ph {x : ℝ} (h : 63 / 25 ≤ x ∧ x ≤ 301 / 100) : ((63504 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((90601 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; exact ⟨by nlinarith, by nlinarith⟩
lemma mem_d28284_301_4_ph {x : ℝ} (h : 7071 / 2500 ≤ x ∧ x ≤ 301 / 100) : ((79998 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((90601 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; exact ⟨by nlinarith, by nlinarith⟩
lemma mem_eq301_4_ph {x : ℝ} (h : 301 / 100 ≤ x ∧ x ≤ 301 / 100) : ((90601 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((90601 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; exact ⟨by nlinarith, by nlinarith⟩
lemma shift_hi_of_d4_lt_ph {y d4 D B : ℝ} (hy : 0 < y) (hD : 0 < D) (hd4 : d4 < B) (hB : B ≤ y * (Real.sqrt D * 2)) : -1 < -d4 * (y * (Real.sqrt D * 2))⁻¹ := by
  have hden : 0 < y * (Real.sqrt D * 2) := by positivity
  rw [← div_eq_mul_inv, lt_div_iff₀ hden]; linarith
lemma shift_lo_of_neg_d4_lt_ph {y d4 D B : ℝ} (hy : 0 < y) (hD : 0 < D) (hnd4 : -d4 < B) (hB : B ≤ y * (Real.sqrt D * 2)) : -d4 * (y * (Real.sqrt D * 2))⁻¹ < 1 := by
  have hden : 0 < y * (Real.sqrt D * 2) := by positivity
  rw [← div_eq_mul_inv, div_lt_iff₀ hden]; linarith
private lemma mk_coord_pos_ph {root : CBox6} (hy : ∀ x, (tBox root).mem x → 2 ≤ x 0 ∧ 2 ≤ x 1 ∧ 2 ≤ x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5)
    (x : Fin 6 → ℝ) (hx : (tBox root).mem x) (i : Fin 6) : 0 < x i := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hy x hx; match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith
private lemma mk_shift_lo_ph {cD : ℝ} (hcD : 0 < cD) {y d4 D B : ℝ} (hy : 2 ≤ y) (hDgt : cD < D) (hnd4 : -d4 < B) (hB : B ≤ 4 * Real.sqrt cD) :
    -d4 * (y * (Real.sqrt D * 2))⁻¹ < 1 :=
  shift_lo_of_neg_d4_lt_ph (by linarith) (lt_trans hcD hDgt) hnd4 (by have := Real.sqrt_le_sqrt hDgt.le; nlinarith [Real.sqrt_nonneg cD])

theorem mk_lpCond_quad5_ph {root : CBox6} (D cD m0 B0 B1 B2 : ℤ) (l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℤ)
    (hD : 0 < D) (hcD : 0 < cD) (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5)
    (hy_ge2 : ∀ x, (tBox root).mem x → 2 ≤ x 0 ∧ 2 ≤ x 1 ∧ 2 ≤ x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5)
    (hsq : ∀ x, (tBox root).mem x → ((l0 : ℝ) / D ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ (h0 : ℝ) / D) ∧ ((l1 : ℝ) / D ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ (h1 : ℝ) / D) ∧
      ((l2 : ℝ) / D ≤ x 2 * x 2 ∧ x 2 * x 2 ≤ (h2 : ℝ) / D) ∧ ((l3 : ℝ) / D ≤ x 3 * x 3 ∧ x 3 * x 3 ≤ (h3 : ℝ) / D) ∧
      ((l4 : ℝ) / D ≤ x 4 * x 4 ∧ x 4 * x 4 ≤ (h4 : ℝ) / D) ∧ ((l5 : ℝ) / D ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ (h5 : ℝ) / D))
    (hchkD : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (cD * D * D * D < deltaXZ5 a1 a2 a3 a4 a5 a6)) l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 = true)
    (hchk0 : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (d4TanZ5 m0 a1 a2 a3 a4 a5 a6 < B0 * D * D)) l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 = true)
    (hchk1 : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (-deltaX4Z5 a1 a2 a3 a4 a5 a6 < B1 * D * D)) l1 h1 l2 h2 l0 h0 l4 h4 l5 h5 l3 h3 = true)
    (hchk2 : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (-deltaX4Z5 a1 a2 a3 a4 a5 a6 < B2 * D * D)) l2 h2 l0 h0 l1 h1 l5 h5 l3 h3 l4 h4 = true)
    (hB0 : (B0 : ℝ) ≤ 4 * Real.sqrt (cD : ℝ)) (hB1 : (B1 : ℝ) ≤ 4 * Real.sqrt (cD : ℝ)) (hB2 : (B2 : ℝ) ≤ 4 * Real.sqrt (cD : ℝ)) :
    LpDeltaCondQuad5 root where
  coord_pos := mk_coord_pos_ph hy_ge2
  delta_pos := fun x hx => let ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    lt_trans (by exact_mod_cast hcD) (deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5)
  shift_hi_0 := fun x hx => by
    obtain ⟨hy0, _⟩ := hy_ge2 x hx; obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    have hDgt : (cD : ℝ) < deltaXY x := deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5
    have hsq_le : Real.sqrt (cD : ℝ) ≤ Real.sqrt (deltaXY x) := Real.sqrt_le_sqrt hDgt.le
    exact shift_hi_of_d4_lt_ph (by linarith) (lt_trans (by exact_mod_cast hcD) hDgt) (deltaX4_lt_of_allCorners5 D m0 B0 l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hchk0 s0 s1 s2 s3 s4 s5) (by nlinarith [Real.sqrt_nonneg (cD : ℝ)])
  shift_lo_1 := fun x hx => let ⟨_, hy1, _⟩ := hy_ge2 x hx; let ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    mk_shift_lo_ph (by exact_mod_cast hcD) hy1 (deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5)
      (negDeltaX4_lt_of_allCorners5 D B1 l1 h1 l2 h2 l0 h0 l4 h4 l5 h5 l3 h3 hD hchk1 s1 s2 s0 s4 s5 s3) hB1
  shift_lo_2 := fun x hx => let ⟨_, _, hy2, _⟩ := hy_ge2 x hx; let ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    mk_shift_lo_ph (by exact_mod_cast hcD) hy2 (deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5)
      (negDeltaX4_lt_of_allCorners5 D B2 l2 h2 l0 h0 l1 h1 l5 h5 l3 h3 l4 h4 hD hchk2 s2 s0 s1 s5 s3 s4) hB2

theorem mk_lpCond_sigLe1_ph {root : CBox6} (D cD B0 : ℤ) (l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℤ)
    (hD : 0 < D) (hcD : 0 < cD) (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5)
    (hy_ge2 : ∀ x, (tBox root).mem x → 2 ≤ x 0 ∧ 2 ≤ x 1 ∧ 2 ≤ x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5)
    (hsq : ∀ x, (tBox root).mem x → ((l0 : ℝ) / D ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ (h0 : ℝ) / D) ∧ ((l1 : ℝ) / D ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ (h1 : ℝ) / D) ∧
      ((l2 : ℝ) / D ≤ x 2 * x 2 ∧ x 2 * x 2 ≤ (h2 : ℝ) / D) ∧ ((l3 : ℝ) / D ≤ x 3 * x 3 ∧ x 3 * x 3 ≤ (h3 : ℝ) / D) ∧
      ((l4 : ℝ) / D ≤ x 4 * x 4 ∧ x 4 * x 4 ≤ (h4 : ℝ) / D) ∧ ((l5 : ℝ) / D ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ (h5 : ℝ) / D))
    (hchkD : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (cD * D * D * D < deltaXZ5 a1 a2 a3 a4 a5 a6)) l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 = true)
    (hchk0 : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (-deltaX4Z5 a1 a2 a3 a4 a5 a6 < B0 * D * D)) l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 = true)
    (hB0 : (B0 : ℝ) ≤ 4 * Real.sqrt (cD : ℝ)) : LpDeltaCondSigLe1 root where
  coord_pos := mk_coord_pos_ph hy_ge2
  delta_pos := fun x hx => let ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    lt_trans (by exact_mod_cast hcD) (deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5)
  shift_lo_0 := fun x hx => let ⟨hy0, _⟩ := hy_ge2 x hx; let ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    mk_shift_lo_ph (by exact_mod_cast hcD) hy0 (deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5)
      (negDeltaX4_lt_of_allCorners5 D B0 l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hchk0 s0 s1 s2 s3 s4 s5) hB0

/-! ## 2. Full 6D `deltaY > 0` & Certified `dy5` / `dy4` / `dy4_pro` Bounds -/

private lemma deltaY_pos_corners_ph (cD l3 h3 l4 h4 l5 h5 : ℤ) (hcD : 0 < cD) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5)
    (hchk : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (cD * 10000 * 10000 * 10000 < deltaXZ5 a1 a2 a3 a4 a5 a6))
      40000 63504 40000 63504 40000 63504 l3 h3 l4 h4 l5 h5 = true)
    {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hs4 : (l3 : ℝ) / 10000 ≤ y4 * y4 ∧ y4 * y4 ≤ (h3 : ℝ) / 10000) (hs5 : (l4 : ℝ) / 10000 ≤ y5 * y5 ∧ y5 * y5 ≤ (h4 : ℝ) / 10000)
    (hs6 : (l5 : ℝ) / 10000 ≤ y6 * y6 ∧ y6 * y6 ≤ (h5 : ℝ) / 10000) : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
  lt_trans (by exact_mod_cast hcD) (deltaX_gt_of_allCorners5 10000 cD 40000 63504 40000 63504 40000 63504 l3 h3 l4 h4 l5 h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl3 hl4 hl5 hchk (mem_std_y_ph hy1) (mem_std_y_ph hy2) (mem_std_y_ph hy3) hs4 hs5 hs6)

theorem deltaY_pos_1AEar_full_ph {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaY_pos_corners_ph 25 63504 90601 40000 63504 40000 63504 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) h1 h2 h3 (mem_d252_301_4_ph h4) (mem_std_y_ph h5) (mem_std_y_ph h6)

theorem deltaY_pos_1AMid_full_ph {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaY_pos_corners_ph 100 40000 63504 63504 90601 63504 90601 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) h1 h2 h3 (mem_std_y_ph h4) (mem_d252_301_4_ph h5) (mem_d252_301_4_ph h6)

theorem deltaY_pos_1AMidPro_full_ph {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaY_pos_corners_ph 144 63504 90601 63504 90601 63504 90601 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) h1 h2 h3 (mem_d252_301_4_ph h4) (mem_d252_301_4_ph h5) (mem_d252_301_4_ph h6)

private lemma box_pos_of_mem {b : CBox6} (hb : ∀ i : Fin 6, 0 < (qrToQ (b.lo i) : ℝ)) : ∀ z, (tBox b).mem z → ∀ i : Fin 6, 0 < z i :=
  fun _ hz i => lt_of_lt_of_le (hb i) (mem_tBox_coord_ph hz i).1

theorem ph_dy5_pos {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) := by
  have hx : (tBox boxPhDy5).mem ![y1, y2, y3, y4, y5, y6] := mem_tBox_of_6_ph
    (by simpa [boxPhDy5, vec6_0_ph, qr_val_2_ph, qr_val_252_ph] using h1) (by simpa [boxPhDy5, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using h2)
    (by simpa [boxPhDy5, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using h3) (by simpa [boxPhDy5, vec6_3_ph, qr_val_252_ph, qr_val_301_ph] using h4)
    (by simpa [boxPhDy5, vec6_4_ph, qr_val_2_ph, qr_val_252_ph] using h5) (by simpa [boxPhDy5, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] using h6)
  have hpos := box_pos_of_mem (b := boxPhDy5) fun i => by fin_cases i <;> simp [boxPhDy5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph]
  have hres := cleanDeriv_pos_flat56_5 1 false (mkQ 0 1) mkPhDy5 (fun _ _ => rfl) boxPhDy5 [] treePhDy5 hpos certPhDy5 _ hx (by simp)
  have h0q : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simpa only [cleanDerivTarget, h0q, Bool.false_eq_true, ↓reduceIte, Fin.val_one, Fin.val_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres

private lemma box_eq_bounds_ph (b : CBox6) (l3 u3 l4 u4 l5 u5 : ℝ)
    (hb : b.lo 0 = ⟨2, 0⟩ ∧ b.hi 0 = ⟨63, 24⟩ ∧ b.lo 1 = ⟨2, 0⟩ ∧ b.hi 1 = ⟨63, 24⟩ ∧ b.lo 2 = ⟨2, 0⟩ ∧ b.hi 2 = ⟨63, 24⟩)
    (h3 : (qrToQ (b.lo 3) : ℝ) = l3 ∧ (qrToQ (b.hi 3) : ℝ) = u3) (h4 : (qrToQ (b.lo 4) : ℝ) = l4 ∧ (qrToQ (b.hi 4) : ℝ) = u4)
    (h5 : (qrToQ (b.lo 5) : ℝ) = l5 ∧ (qrToQ (b.hi 5) : ℝ) = u5) :
    ∀ x, (tBox b).mem x ↔ (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (l3 ≤ x 3 ∧ x 3 ≤ u3) ∧ (l4 ≤ x 4 ∧ x 4 ≤ u4) ∧ (l5 ≤ x 5 ∧ x 5 ≤ u5) := fun x => by
  rcases hb with ⟨hl0, hh0, hl1, hh1, hl2, hh2⟩
  refine ⟨fun hx => ⟨by simpa [hl0, hh0, qr_val_2_ph, qr_val_252_ph] using mem_tBox_coord_ph hx 0,
      by simpa [hl1, hh1, qr_val_2_ph, qr_val_252_ph] using mem_tBox_coord_ph hx 1,
      by simpa [hl2, hh2, qr_val_2_ph, qr_val_252_ph] using mem_tBox_coord_ph hx 2,
      h3.1 ▸ h3.2 ▸ mem_tBox_coord_ph hx 3, h4.1 ▸ h4.2 ▸ mem_tBox_coord_ph hx 4, h5.1 ▸ h5.2 ▸ mem_tBox_coord_ph hx 5⟩, fun h =>
    mem_tBox_of_6_ph (by simpa [hl0, hh0, qr_val_2_ph, qr_val_252_ph] using h.1)
      (by simpa [hl1, hh1, qr_val_2_ph, qr_val_252_ph] using h.2.1) (by simpa [hl2, hh2, qr_val_2_ph, qr_val_252_ph] using h.2.2.1)
      (h3.1 ▸ h3.2 ▸ h.2.2.2.1) (h4.1 ▸ h4.2 ▸ h.2.2.2.2.1) (h5.1 ▸ h5.2 ▸ h.2.2.2.2.2)⟩

private lemma ph_dy4_cert_pos {box : CBox6} {l3 h3 : OxI.QR} {tree : LpTreeL2Plus}
    {y4lo y4hi y1 y2 y3 y4 y5 y6 : ℝ}
    (hb : box.lo 0 = ⟨2, 0⟩ ∧ box.hi 0 = ⟨63, 24⟩ ∧ box.lo 1 = ⟨2, 0⟩ ∧ box.hi 1 = ⟨63, 24⟩ ∧
      box.lo 2 = ⟨2, 0⟩ ∧ box.hi 2 = ⟨63, 24⟩ ∧ box.lo 3 = l3 ∧ box.hi 3 = h3 ∧
      box.lo 4 = ⟨63, 24⟩ ∧ box.hi 4 = ⟨301, 99⟩ ∧ box.lo 5 = ⟨63, 24⟩ ∧ box.hi 5 = ⟨301, 99⟩)
    (hl3 : (qrToQ l3 : ℝ) = y4lo) (hh3 : (qrToQ h3 : ℝ) = y4hi) (hl3_pos : 0 < y4lo)
    (hchk : checkLpTreeFlat56 [mkPhDy4] none [(1, 2)] box tree = true)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : y4lo ≤ y4 ∧ y4 ≤ y4hi) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  rcases hb with ⟨l0, h0', l1, h1', l2, h2', rl3, rh3, l4, h4', l5, h5'⟩
  have hbox := box_eq_bounds_ph box y4lo y4hi (63 / 25) (301 / 100) (63 / 25) (301 / 100)
    ⟨l0, h0', l1, h1', l2, h2'⟩ ⟨rl3 ▸ hl3, rh3 ▸ hh3⟩ ⟨l4 ▸ qr_val_252_ph, h4' ▸ qr_val_301_ph⟩ ⟨l5 ▸ qr_val_252_ph, h5' ▸ qr_val_301_ph⟩
  have hpos : ∀ z, (tBox box).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := (hbox z).mp hz; fin_cases i <;> dsimp <;> linarith
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (y4lo ≤ a4 ∧ a4 ≤ y4hi) → (63 / 25 ≤ a5 ∧ a5 ≤ 301 / 100) → (63 / 25 ≤ a6 ∧ a6 ≤ 301 / 100) → a2 ≤ a3 →
      0 < num1 (rho a1) (rho a2) (rho a3) (xrr a2 a3 a4) (xrr a1 a3 a5) (xrr a1 a2 a6) := fun a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 h23 => by
    have hres := cleanDeriv_pos_flat56_5 0 false (mkQ 0 1) mkPhDy4 (fun _ _ => rfl) box [(1, 2)] tree hpos hchk
      ![a1, a2, a3, a4, a5, a6] ((hbox _).mpr ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩) (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
    have h0q : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simpa only [cleanDerivTarget, h0q, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h23
  · have hsw := hmain y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 h32
    rw [show xrr y3 y2 y4 = xrr y2 y3 y4 by unfold xrr; ring] at hsw
    linarith [show num1 (rho y1) (rho y3) (rho y2) (xrr y2 y3 y4) (xrr y1 y2 y6) (xrr y1 y3 y5) = num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) by unfold num1; ring]

theorem ph_dy4_pos {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) :=
  ph_dy4_cert_pos (by simp [boxPhDy4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph]) qr_val_2_ph qr_val_252_ph (by norm_num) certPhDy4 h1 h2 h3 h4 h5 h6

theorem ph_dy4_pro_pos {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) :=
  ph_dy4_cert_pos (by simp [boxPhDy4Pro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph]) qr_val_252_ph qr_val_301_ph (by norm_num) certPhDy4Pro h1 h2 h3 h4 h5 h6

/-! ## 3. All Five Certified `1A` Lower Bounds -/

private lemma ph_1A_cert_setup {box : CBox6} (h34 : ∀ z, (tBox box).mem z →
      (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) ∧
      (2 ≤ z 3 ∧ z 3 ≤ 301 / 100) ∧ (2 ≤ z 4 ∧ z 4 ≤ 301 / 100) ∧ (2 ≤ z 5 ∧ z 5 ≤ 301 / 100))
    (hea : ∀ z, (tBox box).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5))
    {c0_qr : OxI.QR} {c0Eff : SI} (hc0Eff : V2Sound.siMem c0Eff ((qrToQ c0_qr : ℝ) - sol0)) {tree : LpTreeL2Plus}
    (hchk : checkPhTreeDirect [evalPhEulerDirect56 c0Eff .zero .zero .zero .zero .zero .zero] [(1, 2)] box tree = true)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) (h23 : x 1 ≤ x 2) : 0 < taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0_qr : ℝ) :=
  euler1ADirect_pos_ph c0_qr c0Eff hc0Eff box [(1, 2)] tree
    (fun z hz i => by obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h34 z hz; fin_cases i <;> dsimp <;> linarith)
    (fun z hz => by obtain ⟨a0, a1, _, _, _, a5⟩ := h34 z hz; exact upsX_pos_of_pent_face a0 a1 ⟨a5.1, by linarith⟩)
    (fun z hz => by obtain ⟨_, a1, a2, a3, _, _⟩ := h34 z hz; exact upsX_pos_of_pent_face a1 a2 ⟨a3.1, by linarith⟩)
    (fun z hz => by obtain ⟨a0, _, a2, _, a4, _⟩ := h34 z hz; exact upsX_pos_of_pent_face a0 a2 ⟨a4.1, by linarith⟩)
    hea hchk x hx (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)

private lemma ph_ear_cert_ge {box : CBox6} {l3 c0_qr : OxI.QR} {c0Eff : SI} {tree : LpTreeL2Plus} {qval d4lo : ℝ}
    (hb : box.lo 0 = ⟨2, 0⟩ ∧ box.hi 0 = ⟨63, 24⟩ ∧ box.lo 1 = ⟨2, 0⟩ ∧ box.hi 1 = ⟨63, 24⟩ ∧ box.lo 2 = ⟨2, 0⟩ ∧ box.hi 2 = ⟨63, 24⟩ ∧
      box.lo 3 = l3 ∧ box.hi 3 = ⟨301, 99⟩ ∧ box.lo 4 = ⟨2, 0⟩ ∧ box.hi 4 = ⟨2, 0⟩ ∧ box.lo 5 = ⟨2, 0⟩ ∧ box.hi 5 = ⟨2, 0⟩)
    (hl3 : (qrToQ l3 : ℝ) = d4lo) (hd4_ge : 63 / 25 ≤ d4lo) (hchk : checkPhTreeDirect [evalPhEulerDirect56 c0Eff .zero .zero .zero .zero .zero .zero] [(1, 2)] box tree = true)
    {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : d4lo ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hc0 : (qrToQ c0_qr : ℝ) = -qval := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
    (hc0Eff : V2Sound.siMem c0Eff ((qrToQ c0_qr : ℝ) - sol0) := by exact V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_sol0) : qval ≤ taum y1 y2 y3 y4 y5 y6 := by
  rcases hb with ⟨l0, h0', l1, h1', l2, h2', rl3, rh3, l4, h4', l5, h5'⟩
  have hbox_eq := box_eq_bounds_ph box d4lo (301 / 100) 2 2 2 2 ⟨l0, h0', l1, h1', l2, h2'⟩
    ⟨rl3 ▸ hl3, rh3 ▸ qr_val_301_ph⟩ ⟨l4 ▸ qr_val_2_ph, h4' ▸ qr_val_2_ph⟩ ⟨l5 ▸ qr_val_2_ph, h5' ▸ qr_val_2_ph⟩
  have hbox : ∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) ∧
      (2 ≤ z 3 ∧ z 3 ≤ 301 / 100) ∧ (2 ≤ z 4 ∧ z 4 ≤ 301 / 100) ∧ (2 ≤ z 5 ∧ z 5 ≤ 301 / 100) := fun z hz =>
    let ⟨a0, a1, a2, a3, a4, a5⟩ := (hbox_eq z).mp hz; ⟨a0, a1, a2, ⟨by linarith, a3.2⟩, ⟨a4.1, by linarith⟩, ⟨a5.1, by linarith⟩⟩
  have hea : ∀ z, (tBox box).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz =>
    let ⟨a0, a1, a2, _⟩ := (hbox_eq z).mp hz; twoEulerAY_pos_of_pent_ear a0 a1 a2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hbase : qval ≤ taum y1 y2 y3 y4 2 2 := by
    have go : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 → qval ≤ taum y1 a2 a3 y4 2 2 := fun a2 a3 ha2 ha3 h23 => by
      have hres := ph_1A_cert_setup hbox hea hc0Eff hchk ![y1, a2, a3, y4, 2, 2] ((hbox_eq _).mpr ⟨h1, ha2, ha3, h4, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩) h23
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hc0] at hres; linarith
    rcases le_total y2 y3 with h23 | h32; exact go y2 y3 h2 h3 h23; rw [taum_swap23_5]; exact go y3 y2 h3 h2 h32
  have h4' : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100 := ⟨le_trans hd4_ge h4.1, h4.2⟩
  have hstep1 := taum_mono_y5_5 y1 y2 y3 y4 2 y5 2 (by linarith) (by linarith) (by linarith) (by norm_num) h5.1
    (fun t ht => deltaY_pos_1AEar_full_ph h1 h2 h3 h4' ⟨ht.1, le_trans ht.2 h5.2⟩ ⟨le_rfl, by norm_num⟩)
    (fun t ht => upsX_pos_of_pent_face h3 h1 ⟨ht.1, by linarith [ht.2]⟩) (fun t ht => ph_dy5_pos h1 h2 h3 h4' ⟨ht.1, le_trans ht.2 h5.2⟩ ⟨le_rfl, by norm_num⟩)
  have hstep2 : taum y1 y2 y3 y4 y5 2 ≤ taum y1 y2 y3 y4 y5 y6 := by
    rw [← taum_swap23_5 y1 y2 y3 y4 y5 2, ← taum_swap23_5 y1 y2 y3 y4 y5 y6]
    exact taum_mono_y5_5 y1 y3 y2 y4 2 y6 y5 (by linarith) (by linarith) (by linarith) (by norm_num) h6.1
      (fun t ht => deltaY_pos_1AEar_full_ph h1 h3 h2 h4' ⟨ht.1, le_trans ht.2 h6.2⟩ h5)
      (fun t ht => upsX_pos_of_pent_face h2 h1 ⟨ht.1, by linarith [ht.2]⟩) (fun t ht => ph_dy5_pos h1 h3 h2 h4' ⟨ht.1, le_trans ht.2 h6.2⟩ h5)
  linarith

private lemma ph_mid_cert_ge {box : CBox6} {c4_qr d5_qr c0_qr : OxI.QR} {c0Eff : SI} {tree : LpTreeL2Plus} {qval c4 d5lo : ℝ}
    (hb : box.lo 0 = ⟨2, 0⟩ ∧ box.hi 0 = ⟨63, 24⟩ ∧ box.lo 1 = ⟨2, 0⟩ ∧ box.hi 1 = ⟨63, 24⟩ ∧ box.lo 2 = ⟨2, 0⟩ ∧ box.hi 2 = ⟨63, 24⟩ ∧
      box.lo 3 = c4_qr ∧ box.hi 3 = c4_qr ∧ box.lo 4 = d5_qr ∧ box.hi 4 = ⟨301, 99⟩ ∧ box.lo 5 = d5_qr ∧ box.hi 5 = ⟨301, 99⟩)
    (hc4_eq : (qrToQ c4_qr : ℝ) = c4) (hd5_eq : (qrToQ d5_qr : ℝ) = d5lo) (hc4 : 2 ≤ c4 ∧ c4 ≤ 63 / 25) (hd5_ge : 63 / 25 ≤ d5lo)
    (hchk : checkPhTreeDirect [evalPhEulerDirect56 c0Eff .zero .zero .zero .zero .zero .zero] [(1, 2)] box tree = true)
    {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : c4 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : d5lo ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : d5lo ≤ y6 ∧ y6 ≤ 301 / 100)
    (hd : ∀ t ∈ Set.Icc c4 y4, 0 < deltaY y1 y2 y3 t y5 y6) (hdy : ∀ t ∈ Set.Icc c4 y4, 0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 t) (xrr y1 y3 y5) (xrr y1 y2 y6))
    (hc0 : (qrToQ c0_qr : ℝ) = -qval := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])
    (hc0Eff : V2Sound.siMem c0Eff ((qrToQ c0_qr : ℝ) - sol0) := by exact V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_sol0) : qval ≤ taum y1 y2 y3 y4 y5 y6 := by
  rcases hb with ⟨l0, h0', l1, h1', l2, h2', lc4, hc4', ld5, hd5', ld5'', hd5''⟩
  have hbox_eq := box_eq_bounds_ph box c4 c4 d5lo (301 / 100) d5lo (301 / 100) ⟨l0, h0', l1, h1', l2, h2'⟩
    ⟨lc4 ▸ hc4_eq, hc4' ▸ hc4_eq⟩ ⟨ld5 ▸ hd5_eq, hd5' ▸ qr_val_301_ph⟩ ⟨ld5'' ▸ hd5_eq, hd5'' ▸ qr_val_301_ph⟩
  have hbox : ∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧ (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) ∧
      (2 ≤ z 3 ∧ z 3 ≤ 301 / 100) ∧ (2 ≤ z 4 ∧ z 4 ≤ 301 / 100) ∧ (2 ≤ z 5 ∧ z 5 ≤ 301 / 100) := fun z hz =>
    let ⟨a0, a1, a2, _⟩ := (hbox_eq z).mp hz; ⟨a0, a1, a2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hea : ∀ z, (tBox box).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz =>
    let ⟨a0, a1, a2, _⟩ := (hbox_eq z).mp hz; twoEulerAY_pos_of_pent_mid a0 a1 a2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hbase : qval ≤ taum y1 y2 y3 c4 y5 y6 := by
    have go : ∀ a2 a3 a5 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (d5lo ≤ a5 ∧ a5 ≤ 301 / 100) → (d5lo ≤ a6 ∧ a6 ≤ 301 / 100) → a2 ≤ a3 → qval ≤ taum y1 a2 a3 c4 a5 a6 :=
      fun a2 a3 a5 a6 ha2 ha3 ha5 ha6 h23 => by
        have hres := ph_1A_cert_setup hbox hea hc0Eff hchk ![y1, a2, a3, c4, a5, a6] ((hbox_eq _).mpr ⟨h1, ha2, ha3, ⟨le_rfl, le_rfl⟩, ha5, ha6⟩) h23
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hc0] at hres; linarith
    rcases le_total y2 y3 with h23 | h32; exact go y2 y3 y5 y6 h2 h3 h5 h6 h23; rw [taum_swap23_5]; exact go y3 y2 y6 y5 h3 h2 h6 h5 h32
  have hmono := taum_mono_y4_5 y1 y2 y3 c4 y4 y5 y6 (by linarith) (by linarith) (by linarith) (by linarith) h4.1 hd (fun t ht => upsX_pos_of_pent_face h2 h3 ⟨by linarith [ht.1], by linarith [ht.2, h4.2]⟩) hdy
  linarith

theorem ph_1AEar_ge {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) : (103 / 1000 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 :=
  ph_ear_cert_ge (box := boxPh1AEar) (l3 := ⟨63, 24⟩) (c0_qr := mkQ (-103) 1000) (c0Eff := c0EffPh1AEar) (tree := treePh1AEar)
    (by simp [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph]) qr_val_252_ph (le_refl _) certPh1AEar h1 h2 h3 h4 h5 h6

theorem ph_1AEarDiag_ge {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) : (1135 / 10000 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 :=
  ph_ear_cert_ge (box := boxPh1AEarDiag) (l3 := ⟨7071, 2499⟩) (c0_qr := mkQ (-1135) 10000) (c0Eff := c0EffPh1AEarDiag) (tree := treePh1AEarDiag)
    (by simp [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph]) qr_val_28284_ph (by norm_num) certPh1AEarDiag h1 h2 h3 h4 h5 h6

theorem ph_1AMid_ge {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) : (2759 / 10000 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 :=
  ph_mid_cert_ge (box := boxPh1AMid) (c4_qr := ⟨2, 0⟩) (d5_qr := ⟨63, 24⟩) (c0_qr := mkQ (-2759) 10000) (c0Eff := c0EffPh1AMid) (tree := treePh1AMid)
    (by simp [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph]) qr_val_2_ph qr_val_252_ph ⟨le_rfl, by norm_num⟩ (le_refl _) certPh1AMid
    h1 h2 h3 ⟨h4.1, by linarith [h4.2]⟩ h5 h6 (fun t ht => deltaY_pos_1AMid_full_ph h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6) (fun t ht => ph_dy4_pos h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6)

theorem ph_1AMidDiag_ge {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 7071 / 2500 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 7071 / 2500 ≤ y6 ∧ y6 ≤ 301 / 100) : (43 / 100 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 :=
  ph_mid_cert_ge (box := boxPh1AMidDiag) (c4_qr := ⟨2, 0⟩) (d5_qr := ⟨7071, 2499⟩) (c0_qr := mkQ (-43) 100) (c0Eff := c0EffPh1AMidDiag) (tree := treePh1AMidDiag)
    (by simp [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph]) qr_val_2_ph qr_val_28284_ph ⟨le_rfl, by norm_num⟩ (by norm_num) certPh1AMidDiag
    h1 h2 h3 ⟨h4.1, by linarith [h4.2]⟩ h5 h6 (fun t ht => deltaY_pos_1AMid_full_ph h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ ⟨by linarith, h5.2⟩ ⟨by linarith, h6.2⟩)
    (fun t ht => ph_dy4_pos h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ ⟨by linarith, h5.2⟩ ⟨by linarith, h6.2⟩)

theorem ph_1AMidPro_ge {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) : (44 / 100 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 :=
  ph_mid_cert_ge (box := boxPh1AMidPro) (c4_qr := ⟨63, 24⟩) (d5_qr := ⟨63, 24⟩) (c0_qr := mkQ (-44) 100) (c0Eff := c0EffPh1AMidPro) (tree := treePh1AMidPro)
    (by simp [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph]) qr_val_252_ph qr_val_252_ph ⟨by norm_num, le_rfl⟩ (le_refl _) certPh1AMidPro
    h1 h2 h3 h4 h5 h6 (fun t ht => deltaY_pos_1AMidPro_full_ph h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6) (fun t ht => ph_dy4_pro_pos h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6)

end Kepler.Text.Local.PentHexDirect
