/-
Kepler.Text.Local.QuadDirect.CertSound — Concrete 11-Certificate Real Inequalities for Pilot B4b.

Instantiates all 11 pure-kernel `Flat56` certificates (`CertSmall`, `CertIneq2`, `CertIneq4a`,
`CertIneq4b`, `CertIneq5`, `CertIneq3`) into 6 clean real-variable inequalities:
  1. `taum_nonneg_std3`     (`0 ≤ taum` on `[2, 63/25]^6`)
  2. `taum_ge_std4_lo`      (`103/1000 ≤ taum` for `y4 ∈ [63/25, 3]`)
  3. `taum_ge_qpro_std_lo`  (`0 ≤ taum + S` for `y4 ∈ [7071/2500, 61/20]`, std edges)
  4. `taum_ge_qpro_pro_lo`  (`0 ≤ taum - S` for `y4 ∈ [7071/2500, 61/20]`, 1 pro edge)
  5. `lagrangeF_ge_qdiag`   (`467/4000 ≤ lagrangeF` for ALL `y4 ≥ 3` with `0 ≤ deltaY`)
  6. `lagrangeF_ge_qpro_hi` (`487/4000 ≤ lagrangeF` for ALL `y4 ≥ 61/20` with `0 ≤ deltaY`, 1 pro edge)
plus 2 pure-kernel negative controls (`neg_ctl_bad_box`, `neg_ctl_unsplit_root`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Text.Local.QuadDirect.CertCore
public import Kepler.Text.Local.QuadDirect.CertCoreQuad
public import Kepler.Text.Local.QuadDirect.CertSoundAnalytic
public import Kepler.Text.Local.QuadDirect.CertSoundFolds
public import Kepler.Text.Local.QuadDirect.CertSoundDirect
public import Kepler.Text.Local.QuadDirect.CertSmall
public import Kepler.Text.Local.QuadDirect.Shards.CertIneq2
public import Kepler.Text.Local.QuadDirect.Shards.CertIneq4a
public import Kepler.Text.Local.QuadDirect.Shards.CertIneq4b
public import Kepler.Text.Local.QuadDirect.Shards.CertIneq5
public import Kepler.Text.Local.QuadDirect.Shards.CertIneq3

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

/-! ## 1. Helper: Box Membership & Squared Bounds -/

private theorem tBox_mem_mk6 {b : CBox6} {x : Fin 6 → ℝ}
    (h0 : (qrToQ (b.lo 0) : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ (b.hi 0) : ℝ))
    (h1 : (qrToQ (b.lo 1) : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ (b.hi 1) : ℝ))
    (h2 : (qrToQ (b.lo 2) : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ (b.hi 2) : ℝ))
    (h3 : (qrToQ (b.lo 3) : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ (b.hi 3) : ℝ))
    (h4 : (qrToQ (b.lo 4) : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ (b.hi 4) : ℝ))
    (h5 : (qrToQ (b.lo 5) : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ (b.hi 5) : ℝ)) :
    (tBox b).mem x := fun i => by fin_cases i <;> assumption

private theorem tBox_eq_bounds (b : CBox6) (l0 u0 l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 : ℝ)
    (hb : ((qrToQ (b.lo 0) : ℝ) = l0 ∧ (qrToQ (b.hi 0) : ℝ) = u0) ∧
          ((qrToQ (b.lo 1) : ℝ) = l1 ∧ (qrToQ (b.hi 1) : ℝ) = u1) ∧
          ((qrToQ (b.lo 2) : ℝ) = l2 ∧ (qrToQ (b.hi 2) : ℝ) = u2) ∧
          ((qrToQ (b.lo 3) : ℝ) = l3 ∧ (qrToQ (b.hi 3) : ℝ) = u3) ∧
          ((qrToQ (b.lo 4) : ℝ) = l4 ∧ (qrToQ (b.hi 4) : ℝ) = u4) ∧
          ((qrToQ (b.lo 5) : ℝ) = l5 ∧ (qrToQ (b.hi 5) : ℝ) = u5)) :
    ∀ x, (tBox b).mem x ↔
      (l0 ≤ x 0 ∧ x 0 ≤ u0) ∧ (l1 ≤ x 1 ∧ x 1 ≤ u1) ∧ (l2 ≤ x 2 ∧ x 2 ≤ u2) ∧
      (l3 ≤ x 3 ∧ x 3 ≤ u3) ∧ (l4 ≤ x 4 ∧ x 4 ≤ u4) ∧ (l5 ≤ x 5 ∧ x 5 ≤ u5) := fun x =>
  ⟨fun hx => ⟨hb.1.1 ▸ hb.1.2 ▸ hx 0, hb.2.1.1 ▸ hb.2.1.2 ▸ hx 1, hb.2.2.1.1 ▸ hb.2.2.1.2 ▸ hx 2,
     hb.2.2.2.1.1 ▸ hb.2.2.2.1.2 ▸ hx 3, hb.2.2.2.2.1.1 ▸ hb.2.2.2.2.1.2 ▸ hx 4, hb.2.2.2.2.2.1 ▸ hb.2.2.2.2.2.2 ▸ hx 5⟩,
   fun h i => by fin_cases i <;> [exact hb.1.1 ▸ hb.1.2 ▸ h.1; exact hb.2.1.1 ▸ hb.2.1.2 ▸ h.2.1;
     exact hb.2.2.1.1 ▸ hb.2.2.1.2 ▸ h.2.2.1; exact hb.2.2.2.1.1 ▸ hb.2.2.2.1.2 ▸ h.2.2.2.1;
     exact hb.2.2.2.2.1.1 ▸ hb.2.2.2.2.1.2 ▸ h.2.2.2.2.1; exact hb.2.2.2.2.2.1 ▸ hb.2.2.2.2.2.2 ▸ h.2.2.2.2.2]⟩

private theorem tBox_mem_quad (b : CBox6) (l4 u4 l5 u5 l6 u6 : ℝ)
    (hb : ((qrToQ (b.lo 0) : ℝ) = 2 ∧ (qrToQ (b.hi 0) : ℝ) = 63 / 25) ∧
          ((qrToQ (b.lo 1) : ℝ) = 2 ∧ (qrToQ (b.hi 1) : ℝ) = 63 / 25) ∧
          ((qrToQ (b.lo 2) : ℝ) = 2 ∧ (qrToQ (b.hi 2) : ℝ) = 63 / 25) ∧
          ((qrToQ (b.lo 3) : ℝ) = l4 ∧ (qrToQ (b.hi 3) : ℝ) = u4) ∧
          ((qrToQ (b.lo 4) : ℝ) = l5 ∧ (qrToQ (b.hi 4) : ℝ) = u5) ∧
          ((qrToQ (b.lo 5) : ℝ) = l6 ∧ (qrToQ (b.hi 5) : ℝ) = u6))
    {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : l4 ≤ y4 ∧ y4 ≤ u4) (h5 : l5 ≤ y5 ∧ y5 ≤ u5) (h6 : l6 ≤ y6 ∧ y6 ≤ u6) :
    (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6) :=
  (tBox_eq_bounds b 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) l4 u4 l5 u5 l6 u6 hb _).mpr ⟨h1, h2, h3, h4, h5, h6⟩

private theorem qr_val_zero : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_3 : (qrToQ ⟨3, 0⟩ : ℝ) = 3 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_63_24 : (qrToQ ⟨63, 24⟩ : ℝ) = 63 / 25 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_61_19 : (qrToQ ⟨61, 19⟩ : ℝ) = 61 / 20 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_7071 : (qrToQ ⟨7071, 2499⟩ : ℝ) = 7071 / 2500 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_5657 : (qrToQ ⟨5657, 1999⟩ : ℝ) = 5657 / 2000 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem tqr_lag31_eq : (qrToQ ⟨31, 199⟩ : ℝ) = 31 / 200 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem tqr_val_2 : (qrToQ (Kepler.OxIslandBridge.tQR ⟨2, 0⟩) : ℝ) = 2 := qr_val_2
private theorem tqr_val_3 : (qrToQ (Kepler.OxIslandBridge.tQR ⟨3, 0⟩) : ℝ) = 3 := qr_val_3
private theorem tqr_val_63_24 : (qrToQ (Kepler.OxIslandBridge.tQR ⟨63, 24⟩) : ℝ) = 63 / 25 := qr_val_63_24
private theorem tqr_val_61_19 : (qrToQ (Kepler.OxIslandBridge.tQR ⟨61, 19⟩) : ℝ) = 61 / 20 := qr_val_61_19
private theorem tqr_val_7071 : (qrToQ (Kepler.OxIslandBridge.tQR ⟨7071, 2499⟩) : ℝ) = 7071 / 2500 := qr_val_7071
private theorem tqr_val_5657 : (qrToQ (Kepler.OxIslandBridge.tQR ⟨5657, 1999⟩) : ℝ) = 5657 / 2000 := qr_val_5657

/-! ## 2. 64-Corner Preconditions for All 7 Certificate Boxes -/

private theorem deltaY_gt_box (c l4 h4 l6 h6 : ℤ)
    (hl4 : 0 ≤ l4 := by norm_num) (hl6 : 0 ≤ l6 := by norm_num)
    (hchk : allCorners6 (fun a1 a2 a3 a4 a5 a6 => decide (c * 10000 * 10000 * 10000 < deltaXZ a1 a2 a3 a4 a5 a6))
      40000 63504 40000 63504 40000 63504 l4 h4 40000 63504 l6 h6 = true := by decide +kernel)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : (l4 : ℝ) / 10000 ≤ y4 * y4 ∧ y4 * y4 ≤ (h4 : ℝ) / 10000)
    (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25)
    (hy6 : (l6 : ℝ) / 10000 ≤ y6 * y6 ∧ y6 * y6 ≤ (h6 : ℝ) / 10000) :
    (c : ℝ) < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaX_gt_of_allCorners 10000 c 40000 63504 40000 63504 40000 63504 l4 h4 40000 63504 l6 h6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl4 (by norm_num) hl6 hchk
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := y4 * y4) (x5 := y5 * y5) (x6 := y6 * y6)
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    hy4 ⟨by nlinarith, by nlinarith⟩ hy6

private theorem deltaY_gt_std3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (127 : ℝ) < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaY_gt_box 127 40000 63504 40000 63504 (hy1 := hy1) (hy2 := hy2) (hy3 := hy3)
    (hy4 := ⟨by nlinarith, by nlinarith⟩) (hy5 := hy5) (hy6 := ⟨by nlinarith, by nlinarith⟩)

private theorem deltaY_gt_lo_box {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 5657 / 2000) :
    (20 : ℝ) < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaY_gt_box 20 63504 93025 40000 80005 (hy1 := hy1) (hy2 := hy2) (hy3 := hy3)
    (hy4 := ⟨by nlinarith, by nlinarith⟩) (hy5 := hy5) (hy6 := ⟨by nlinarith, by nlinarith⟩)

private theorem deltaY_gt_qdiag_box {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 3) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (37 : ℝ) < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaY_gt_box 37 63504 90000 40000 63504 (hy1 := hy1) (hy2 := hy2) (hy3 := hy3)
    (hy4 := ⟨by nlinarith, by nlinarith⟩) (hy5 := hy5) (hy6 := ⟨by nlinarith, by nlinarith⟩)

private theorem deltaY_gt_qpro_box {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 63 / 25 ≤ y6 ∧ y6 ≤ 5657 / 2000) :
    (137 : ℝ) < deltaY y1 y2 y3 y4 y5 y6 :=
  deltaY_gt_box 137 79998 93025 63504 80005 (hy1 := hy1) (hy2 := hy2) (hy3 := hy3)
    (hy4 := ⟨by nlinarith, by nlinarith⟩) (hy5 := hy5) (hy6 := ⟨by nlinarith, by nlinarith⟩)

private theorem quad_box_pre {box : CBox6} {l4 u4 l6 u6 cD : ℝ}
    (hl4 : 63 / 25 ≤ l4) (hu4 : u4 ≤ 61 / 20) (hl6 : 2 ≤ l6) (hu6 : u6 ≤ 5657 / 2000) (hcD : 0 ≤ cD)
    (hmem : ∀ x, (tBox box).mem x → (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧
      (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧ (l4 ≤ x 3 ∧ x 3 ≤ u4) ∧ (2 ≤ x 4 ∧ x 4 ≤ 63 / 25) ∧ (l6 ≤ x 5 ∧ x 5 ≤ u6))
    (hΔ : ∀ x, (tBox box).mem x → cD < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    (∀ x, (tBox box).mem x → ∀ i : Fin 6, 0 < x i) ∧
    (∀ x, (tBox box).mem x → 0 < deltaXY x) ∧
    (∀ x, (tBox box).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) ∧
    (∀ x, (tBox box).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) ∧
    (∀ x, (tBox box).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) ∧
    (∀ x, (tBox box).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  refine ⟨fun x hx i => ?_, fun x hx => lt_of_le_of_lt hcD (hΔ x hx), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hmem x hx
    fin_cases i <;> simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5] <;> linarith
  · obtain ⟨h0, h1, _, _, _, h5⟩ := hmem x hx; exact upsX_pos_of_quad_face h0 h1 ⟨by linarith, by linarith⟩
  · obtain ⟨_, h1, h2, h3, _, _⟩ := hmem x hx; exact upsX_pos_of_quad_face h1 h2 ⟨by linarith, by linarith⟩
  · obtain ⟨h0, _, h2, _, h4, _⟩ := hmem x hx; exact upsX_pos_of_quad_face h0 h2 ⟨h4.1, by linarith⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hmem x hx
    exact twoEulerAY_pos_of_quad h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, h4.2⟩ ⟨by linarith, by linarith⟩

private theorem two_y_sqrt_ge {y d c B : ℝ} (hy : 2 ≤ y) (hd : c < d) (hB : 0 ≤ B) (hBc : B * B ≤ 16 * c) :
    B ≤ y * (Real.sqrt d * 2) := by
  have h1 : 4 * Real.sqrt c ≤ y * (Real.sqrt d * 2) := by nlinarith [Real.sqrt_le_sqrt hd.le, Real.sqrt_nonneg c]
  have h2 : B ≤ 4 * Real.sqrt c := by
    have : B / 4 ≤ Real.sqrt c := by rw [Real.le_sqrt (by linarith) (by nlinarith)]; nlinarith
    linarith
  linarith

private theorem cond_dirty_y1_std3 : LpDeltaCond box_dirty_y1_std3 := by
  have hbox := tBox_eq_bounds box_dirty_y1_std3 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) 2 2 2 2 2 2 (by simp [box_dirty_y1_std3, vec6, qr_val_2, qr_val_63_24])
  have hcoords : ∀ x, (tBox box_dirty_y1_std3).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      x 3 = 2 ∧ x 4 = 2 ∧ x 5 = 2 := fun x hx => by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx
    exact ⟨h0, h1, h2, by linarith, by linarith, by linarith⟩
  have hD : ∀ x, (tBox box_dirty_y1_std3).mem x → (127 : ℝ) < deltaXY x := fun x hx => by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcoords x hx
    exact deltaY_gt_std3 h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hd4_lt : ∀ {a b c : ℝ}, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) → (2 ≤ c ∧ c ≤ 63 / 25) →
      deltaX4 (a * a) (b * b) (c * c) (2 * 2) (2 * 2) (2 * 2) < (40 : ℝ) ∧
      -deltaX4 (a * a) (b * b) (c * c) (2 * 2) (2 * 2) (2 * 2) < (40 : ℝ) := fun ha hb hc =>
    ⟨deltaX4_lt_of_allCorners 10000 51752 40 40000 63504 40000 63504 40000 63504 40000 40000 40000 40000 40000 40000
        (by norm_num) (by decide +kernel) ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
     negDeltaX4_lt_of_allCorners 10000 40 40000 63504 40000 63504 40000 63504 40000 40000 40000 40000 40000 40000
        (by norm_num) (by decide +kernel) ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩
  have hstep : ∀ {x : Fin 6 → ℝ}, (tBox box_dirty_y1_std3).mem x →
      ∀ {a b c : ℝ}, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) → (2 ≤ c ∧ c ≤ 63 / 25) →
      -(deltaX4 (a * a) (b * b) (c * c) (2 * 2) (2 * 2) (2 * 2)) * (a * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1 ∧
      -1 < -(deltaX4 (a * a) (b * b) (c * c) (2 * 2) (2 * 2) (2 * 2)) * (a * (Real.sqrt (deltaXY x) * 2))⁻¹ :=
    fun {x} hx {a b c} ha hb hc => by
      have hDx := hD x hx
      have hpos : 0 < a * (Real.sqrt (deltaXY x) * 2) :=
        mul_pos (by linarith [ha.1]) (mul_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num))
      have h40 := two_y_sqrt_ge (B := 40) (c := 127) ha.1 hDx (by norm_num) (by norm_num)
      have ⟨hd1, hd2⟩ := hd4_lt ha hb hc
      exact ⟨by rw [← div_eq_mul_inv, div_lt_one hpos]; linarith,
             by rw [neg_mul, neg_lt_neg_iff, ← div_eq_mul_inv, div_lt_one hpos]; linarith⟩
  have hmatch : ∀ x, (tBox box_dirty_y1_std3).mem x → ∀ k : Nat, k < 3 →
      (let (i1, i2, i3, i4, i5, i6) := cycPerm k;
       let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
       -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
         (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1 ∧
       -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
         (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹) := by
    intro x hx k hk; obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcoords x hx
    match k with
    | 0 => dsimp [cycPerm]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5, h3, h4, h5]; exact hstep hx h0 h1 h2
    | 1 => dsimp [cycPerm]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5, h3, h4, h5]; exact hstep hx h1 h2 h0
    | 2 => dsimp [cycPerm]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5, h3, h4, h5]; exact hstep hx h2 h0 h1
    | _ + 3 => omega
  refine ⟨fun x hx i => ?_, fun x hx => lt_trans (by norm_num) (hD x hx),
    fun x hx k hk => (hmatch x hx k hk).1, fun x hx k hk => (hmatch x hx k hk).2⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcoords x hx
  fin_cases i <;> simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5] <;> linarith

private theorem siMem_halfSubQuadLag :
    V2Sound.siMem cHalfSubQuadLag ((1 / 2 : ℝ) - (qrToQ ⟨(31 : Int), 199⟩ : ℝ)) := by
  have heq : (1 / 2 : ℝ) - (qrToQ ⟨(31 : Int), 199⟩ : ℝ) = (qrToQ ⟨(69 : Int), 199⟩ : ℝ) := by
    norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  rw [heq]; exact V2Sound.siMem_packQR56 ⟨69, 199⟩

private theorem siMem_twoDihQuadLag :
    V2Sound.siMem cTwoDihQuadLag (2 * (qrToQ ⟨(31 : Int), 199⟩ : ℝ)) := by
  have heq : 2 * (qrToQ ⟨(31 : Int), 199⟩ : ℝ) = (qrToQ ⟨(31 : Int), 99⟩ : ℝ) := by
    norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  rw [heq]; exact V2Sound.siMem_packQR56 ⟨31, 99⟩

private theorem siMem_c0EffLag (c0 : OxI.QR) :
    V2Sound.siMem
      (siAdd (siSub (siSub .zero (siMul56 qSiSol0 (siPackQR56 ⟨1, 1⟩)))
                    (siMul56 qSiPi (siPackQR56 ⟨31, 199⟩)))
             (siPackQR56 c0))
      (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ ⟨(31 : Int), 199⟩ : ℝ) + (qrToQ c0 : ℝ)) := by
  have h := V2Sound.siMem_add (V2Sound.siMem_sub (V2Sound.siMem_sub V2Sound.siMem_zero
      (V2Sound.siMem_mul56 q_siMem_sol0 (V2Sound.siMem_packQR56 ⟨1, 1⟩)))
      (V2Sound.siMem_mul56 q_siMem_pi (V2Sound.siMem_packQR56 ⟨31, 199⟩))) (V2Sound.siMem_packQR56 c0)
  have hhalf : (V2Sound.qrToQ ⟨(1 : Int), 1⟩ : ℝ) = 1 / 2 := by norm_num [V2Sound.qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  rw [hhalf, zero_sub] at h; exact h

/-! ## 3. The Six Certified Real-Variable Inequalities -/

private theorem quad_box_mem_pos {box : CBox6} (hpos : ∀ i : Fin 6, 0 < (qrToQ (box.lo i) : ℝ)) :
    ∀ x, (tBox box).mem x → ∀ i : Fin 6, 0 < x i := fun _ hx i => lt_of_lt_of_le (hpos i) (hx i).1

private theorem quad_clean_pos (slot : Fin 3) (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ t s, mk t s = mkCleanDerivNodes slot false ⟨0, 0⟩) (box : CBox6) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mk] none [] box tree = true) (hpos : ∀ i : Fin 6, 0 < (qrToQ (box.lo i) : ℝ))
    {v : Fin 6 → ℝ} (hv : (tBox box).mem v) :
    0 < cleanDerivTarget slot false 0 v := by
  have hres := cleanDeriv_pos_flat56 slot false ⟨0, 0⟩ mk hmk box [] tree (quad_box_mem_pos hpos) hchk v hv (by simp)
  simpa only [cleanDerivTarget, qr_val_zero] using hres

private theorem quad_num1_pos (box : CBox6) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mkLagNum1] none [] box tree = true)
    (hpos : ∀ i : Fin 6, 0 < (qrToQ (box.lo i) : ℝ))
    {y1 y2 y3 y4 y5 y6 : ℝ} (hv : (tBox box).mem (vec6 y1 y2 y3 y4 y5 y6)) :
    0 < num1 ((1 / 2 : ℝ) * rho y1 + 31 / 200) ((1 / 2 : ℝ) * rho y2 - 31 / 200)
      ((1 / 2 : ℝ) * rho y3 - 31 / 200) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  have hres := lagrangeNum1_pos_flat56 ⟨31, 199⟩ mkLagNum1 (fun _ _ => rfl) box [] tree (quad_box_mem_pos hpos) hchk
    (vec6 y1 y2 y3 y4 y5 y6) hv (by simp)
  simpa only [lagrangeNum1Target, vec6, tqr_lag31_eq] using hres

private theorem quad_euler_ge (c0 c1 c2 c3 : OxI.QR) (c0Eff s1 s2 s3 : SI)
    (h0 : V2Sound.siMem c0Eff ((qrToQ c0 : ℝ) - sol0))
    (hs1 : V2Sound.siMem s1 (qrToQ c1 : ℝ)) (hs2 : V2Sound.siMem s2 (qrToQ c2 : ℝ)) (hs3 : V2Sound.siMem s3 (qrToQ c3 : ℝ))
    (box : CBox6) (sym : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (l4 u4 l6 u6 cD : ℝ) (hl4 : 63 / 25 ≤ l4) (hu4 : u4 ≤ 61 / 20) (hl6 : 2 ≤ l6) (hu6 : u6 ≤ 5657 / 2000) (hcD : 0 ≤ cD)
    (hmem : ∀ x, (tBox box).mem x → (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧
      (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧ (l4 ≤ x 3 ∧ x 3 ≤ u4) ∧ (2 ≤ x 4 ∧ x 4 ≤ 63 / 25) ∧ (l6 ≤ x 5 ∧ x 5 ≤ u6))
    (hΔ : ∀ x, (tBox box).mem x → cD < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkQuadTreeDirect (evalEulerDirect56 c0Eff s1 s2 s3) sym box tree = true)
    (v : Fin 6 → ℝ) (hv : (tBox box).mem v) (hsym : ∀ p ∈ sym, v p.1 ≤ v p.2) :
    0 < taum (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) +
        (qrToQ c0 : ℝ) + (qrToQ c1 : ℝ) * v 1 + (qrToQ c2 : ℝ) * v 2 + (qrToQ c3 : ℝ) * v 3 := by
  have hpre := quad_box_pre hl4 hu4 hl6 hu6 hcD hmem hΔ
  exact eulerTaum_pos_direct_quad c0 c1 c2 c3 c0Eff s1 s2 s3 h0 hs1 hs2 hs3
    box sym tree hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2 hchk v hv hsym

private theorem quad_lagrange_ge (c0 : OxI.QR) (c0Eff : SI)
    (hc0 : V2Sound.siMem c0Eff (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ ⟨31, 199⟩ : ℝ) + (qrToQ c0 : ℝ)))
    (box : CBox6) (sym : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (l4 u4 l6 u6 cD : ℝ) (hl4 : 63 / 25 ≤ l4) (hu4 : u4 ≤ 61 / 20) (hl6 : 2 ≤ l6) (hu6 : u6 ≤ 5657 / 2000) (hcD : 0 ≤ cD)
    (hmem : ∀ x, (tBox box).mem x → (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧
      (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧ (l4 ≤ x 3 ∧ x 3 ≤ u4) ∧ (2 ≤ x 4 ∧ x 4 ≤ 63 / 25) ∧ (l6 ≤ x 5 ∧ x 5 ≤ u6))
    (hΔ : ∀ x, (tBox box).mem x → cD < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkQuadTreeDirect (evalLagrangeDirect56 cHalfSubQuadLag cTwoDihQuadLag cR1QuadLag c0Eff) sym box tree = true)
    (v : Fin 6 → ℝ) (hv : (tBox box).mem v) (hsym : ∀ p ∈ sym, v p.1 ≤ v p.2) :
    0 < lagrangeF (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) + (qrToQ c0 : ℝ) := by
  have hpre := quad_box_pre hl4 hu4 hl6 hu6 hcD hmem hΔ
  have hres := lagrangeTaum_pos_direct_quad ⟨31, 199⟩ ⟨-1, 9⟩ c0 cHalfSubQuadLag cTwoDihQuadLag cR1QuadLag c0Eff
    siMem_halfSubQuadLag siMem_twoDihQuadLag (V2Sound.siMem_packQR56 _) hc0
    box sym tree hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2 hchk v hv hsym
  have hq2 : (qrToQ ⟨-1, 9⟩ : ℝ) = -1 / 10 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simpa [tqr_lag31_eq, hq2, lagrangeF] using hres

/-- **Ineq 1 (`std3`)**: `0 ≤ taum y1 y2 y3 y4 y5 y6` on `[2, 63/25]^6`. -/

theorem taum_nonneg_std3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hbox := tBox_eq_bounds box_clean_y4_std3 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) (by simp [box_clean_y4_std3, vec6, qr_val_2, qr_val_63_24])
  have hpin4 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a4 ∧ a4 ≤ 63 / 25) → (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      taum a1 a2 a3 2 a5 a6 ≤ taum a1 a2 a3 a4 a5 a6 := fun a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 =>
    taum_mono_y4 a1 a2 a3 2 a4 a5 a6 (by linarith) (by linarith) (by linarith) (by norm_num) h4.1
      (fun t ht => lt_trans (by norm_num) (deltaY_gt_std3 h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6))
      (fun t ht => upsX_pos_of_quad_face h2 h3 ⟨ht.1, by linarith [ht.2, h4.2]⟩)
      fun t ht => by
        have h := quad_clean_pos 0 mkCleanY4 (fun _ _ => rfl) box_clean_y4_std3 tree_clean_y4_std3 cert_clean_y4_std3
          (fun i => by fin_cases i <;> simp [box_clean_y4_std3, vec6, tqr_val_2])
          ((hbox (vec6 a1 a2 a3 t a5 a6)).mpr ⟨h1, h2, h3, ⟨ht.1, le_trans ht.2 h4.2⟩, h5, h6⟩)
        simpa [cleanDerivTarget, vec6] using h
  have h4 := hpin4 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h5 : taum y1 y2 y3 2 2 y6 ≤ taum y1 y2 y3 2 y5 y6 := by
    rw [← taum_cyc y1 y2 y3 2 2 y6, ← taum_cyc y1 y2 y3 2 y5 y6]
    exact hpin4 y2 y3 y1 y5 y6 2 hy2 hy3 hy1 hy5 hy6 ⟨le_rfl, by norm_num⟩
  have h6 : taum y1 y2 y3 2 2 2 ≤ taum y1 y2 y3 2 2 y6 := by
    rw [← taum_cyc y1 y2 y3 2 2 2, ← taum_cyc y2 y3 y1 2 2 2, ← taum_cyc y1 y2 y3 2 2 y6, ← taum_cyc y2 y3 y1 2 y6 2]
    exact hpin4 y3 y1 y2 y6 2 2 hy3 hy1 hy2 hy6 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩
  have hpin1_ord : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      a2 ≤ a3 → taum 2 a2 a3 2 2 2 ≤ taum a1 a2 a3 2 2 2 := fun a1 a2 a3 h1 h2 h3 h23 => by
    have hmono := taumCombo_monoOn_y1_alg 0 2 a1 a2 a3 2 2 2 (by linarith) (by linarith) (by norm_num)
      (fun t ht => ⟨lt_trans (by norm_num) (deltaY_gt_std3 ⟨ht.1, le_trans ht.2 h1.2⟩ h2 h3 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩),
        upsX_pos_of_quad_face ⟨ht.1, le_trans ht.2 h1.2⟩ h2 ⟨le_rfl, by norm_num⟩,
        upsX_pos_of_quad_face ⟨ht.1, le_trans ht.2 h1.2⟩ h3 ⟨le_rfl, by norm_num⟩⟩)
      fun t ht => by
        have hres := dirtyDeriv_pos_flat56 0 false ⟨0, 0⟩ mkDirtyY1 (fun _ _ => rfl)
          box_dirty_y1_std3 [(1, 2)] tree_dirty_y1_std3 cond_dirty_y1_std3 cert_dirty_y1_std3 (vec6 t a2 a3 2 2 2)
          (tBox_mem_quad box_dirty_y1_std3 2 2 2 2 2 2 (by simp [box_dirty_y1_std3, vec6, tqr_val_2, tqr_val_63_24])
            ⟨ht.1, le_trans ht.2 h1.2⟩ h2 h3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩)
          (by intro p hp; simp at hp; subst hp; exact h23)
        simpa only [dirtyDerivTarget, vec6, qr_val_zero, Bool.false_eq_true, ↓reduceIte] using hres
    simpa using hmono ⟨le_rfl, h1.1⟩ ⟨h1.1, le_rfl⟩ h1.1
  have hpin1 : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      taum 2 a2 a3 2 2 2 ≤ taum a1 a2 a3 2 2 2 := fun a1 a2 a3 h1 h2 h3 => by
    rcases le_total a2 a3 with h23 | h32
    · exact hpin1_ord a1 a2 a3 h1 h2 h3 h23
    · rw [← taum_swap23 2 a2 a3 2 2 2, ← taum_swap23 a1 a2 a3 2 2 2]; exact hpin1_ord a1 a3 a2 h1 h3 h2 h32
  have s1 := hpin1 y1 y2 y3 hy1 hy2 hy3
  have s2 : taum 2 2 y3 2 2 2 ≤ taum 2 y2 y3 2 2 2 := by
    rw [← taum_cyc 2 2 y3 2 2 2, ← taum_cyc 2 y2 y3 2 2 2]; exact hpin1 y2 y3 2 hy2 hy3 ⟨le_rfl, by norm_num⟩
  have s3 : taum 2 2 2 2 2 2 ≤ taum 2 2 y3 2 2 2 := by
    rw [← taum_cyc 2 2 2 2 2 2, ← taum_cyc 2 2 2 2 2 2, ← taum_cyc 2 2 y3 2 2 2, ← taum_cyc 2 y3 2 2 2 2]
    exact hpin1 y3 2 2 hy3 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩
  linarith [taum_regular_zero]

private theorem taum_pin_y5_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 5657 / 2000) :
    taum y1 y2 y3 y4 2 y6 ≤ taum y1 y2 y3 y4 y5 y6 :=
  taum_mono_y5 y1 y2 y3 y4 2 y5 y6 (by linarith) (by linarith) (by linarith) (by norm_num) hy5.1
    (fun t ht => lt_trans (by norm_num) (deltaY_gt_lo_box hy1 hy2 hy3 hy4 ⟨ht.1, le_trans ht.2 hy5.2⟩ hy6))
    (fun t ht => upsX_pos_of_quad_face hy3 hy1 ⟨ht.1, by linarith [ht.2, hy5.2]⟩)
    fun t ht => by
      have h := quad_clean_pos 1 mkCleanY5 (fun _ _ => rfl) box_clean_y5_lo tree_clean_y5_lo cert_clean_y5_lo
        (fun i => by fin_cases i <;> simp [box_clean_y5_lo, vec6, tqr_val_2, tqr_val_63_24])
        (tBox_mem_quad box_clean_y5_lo (63 / 25) (61 / 20) 2 (63 / 25) 2 (5657 / 2000)
          (by simp [box_clean_y5_lo, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_5657])
          hy1 hy2 hy3 hy4 ⟨ht.1, le_trans ht.2 hy5.2⟩ hy6)
      simpa [cleanDerivTarget, vec6] using h

private theorem taum_pin_y6_lo {y1 y2 y3 y4 p y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 61 / 20) (hp : 2 ≤ p) (hpy6 : p ≤ y6) (hy6 : y6 ≤ 5657 / 2000) :
    taum y1 y2 y3 y4 2 p ≤ taum y1 y2 y3 y4 2 y6 :=
  taum_mono_y6 y1 y2 y3 y4 2 p y6 (by linarith) (by linarith) (by linarith) (by linarith) hpy6
    (fun t ht => lt_trans (by norm_num) (deltaY_gt_lo_box hy1 hy2 hy3 hy4 ⟨le_rfl, by norm_num⟩ ⟨le_trans hp ht.1, le_trans ht.2 hy6⟩))
    (fun t ht => upsX_pos_of_quad_face hy1 hy2 ⟨le_trans hp ht.1, by linarith [ht.2, hy6]⟩)
    fun t ht => by
      have h := quad_clean_pos 2 mkCleanY6 (fun _ _ => rfl) box_clean_y6_lo tree_clean_y6_lo cert_clean_y6_lo
        (fun i => by fin_cases i <;> simp [box_clean_y6_lo, vec6, tqr_val_2, tqr_val_63_24])
        (tBox_mem_quad box_clean_y6_lo (63 / 25) (61 / 20) 2 2 2 (5657 / 2000)
          (by simp [box_clean_y6_lo, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_5657])
          hy1 hy2 hy3 hy4 ⟨le_rfl, le_rfl⟩ ⟨le_trans hp ht.1, le_trans ht.2 hy6⟩)
      simpa [cleanDerivTarget, vec6] using h

theorem taum_ge_std4_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 3) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (103 / 1000 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 := by
  have h5 := taum_pin_y5_lo hy1 hy2 hy3 ⟨hy4.1, by linarith⟩ hy5 ⟨hy6.1, by linarith⟩
  have h6 := taum_pin_y6_lo hy1 hy2 hy3 ⟨hy4.1, by linarith⟩ le_rfl hy6.1 (by linarith)
  suffices hbase : ∀ a2 a3 : ℝ, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 → (103 / 1000 : ℝ) ≤ taum y1 a2 a3 y4 2 2 by
    rcases le_total y2 y3 with h23 | h32
    · exact le_trans (hbase y2 y3 hy2 hy3 h23) (le_trans h6 h5)
    · rw [← taum_swap23 y1 y2 y3 y4 2 2] at h6; exact le_trans (hbase y3 y2 hy3 hy2 h32) (le_trans h6 h5)
  intro a2 a3 ha2 ha3 h23
  have hbox := tBox_eq_bounds box_ineq2_std4_lo 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) (63 / 25) 3 2 2 2 2
    (by simp [box_ineq2_std4_lo, ineq2_std4_lo_sb0, vec6, qr_val_2, qr_val_3, qr_val_63_24])
  have hres := quad_euler_ge ⟨-103, 999⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ c0EffIneq2 .zero .zero .zero
    (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) q_siMem_sol0)
    (by rw [qr_val_zero]; exact V2Sound.siMem_zero) (by rw [qr_val_zero]; exact V2Sound.siMem_zero) (by rw [qr_val_zero]; exact V2Sound.siMem_zero)
    box_ineq2_std4_lo [(1, 2)] tree_ineq2_std4_lo (63 / 25) 3 2 2 0 le_rfl (by norm_num) le_rfl (by norm_num) le_rfl
    (fun x hx => by obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx; exact ⟨h0, h1, h2, h3, ⟨h4.1, by linarith [h4.2]⟩, h5⟩)
    (fun x hx => by obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx; linarith [deltaY_gt_qdiag_box h0 h1 h2 h3 ⟨h4.1, by linarith [h4.2]⟩ ⟨h5.1, by linarith [h5.2]⟩])
    cert_ineq2_std4_lo (vec6 y1 a2 a3 y4 2 2)
    ((hbox _).mpr ⟨hy1, ha2, ha3, hy4, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩)
    (by intro p hp; simp at hp; subst hp; exact h23)
  simp only [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres; norm_num at hres; linarith

theorem taum_ge_qpro_std_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (0 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 - 159408 / 1000000 - (3 / 40) * (y2 + y3) + (3 / 25) * y4 := by
  have h5 := taum_pin_y5_lo hy1 hy2 hy3 ⟨by linarith, hy4.2⟩ hy5 ⟨hy6.1, by linarith⟩
  have h6 := taum_pin_y6_lo hy1 hy2 hy3 ⟨by linarith, hy4.2⟩ le_rfl hy6.1 (by linarith)
  suffices hbase : ∀ a2 a3 : ℝ, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 →
      (0 : ℝ) ≤ taum y1 a2 a3 y4 2 2 - 159408 / 1000000 - (3 / 40) * (a2 + a3) + (3 / 25) * y4 by
    rcases le_total y2 y3 with h23 | h32
    · linarith [hbase y2 y3 hy2 hy3 h23]
    · rw [← taum_swap23 y1 y2 y3 y4 2 2] at h6; linarith [hbase y3 y2 hy3 hy2 h32]
  intro a2 a3 ha2 ha3 h23
  have hbox := tBox_eq_bounds box_ineq4a_qpro_std 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) (7071 / 2500) (61 / 20) 2 2 2 2
    (by simp [box_ineq4a_qpro_std, ineq4a_qpro_std_sb0, vec6, qr_val_2, qr_val_63_24, qr_val_61_19, qr_val_7071])
  have hres := quad_euler_ge ⟨-159408, 999999⟩ ⟨-3, 39⟩ ⟨-3, 39⟩ ⟨3, 24⟩ c0EffIneq4a (siPackQR56 ⟨-3, 39⟩) (siPackQR56 ⟨-3, 39⟩) (siPackQR56 ⟨3, 24⟩)
    (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) q_siMem_sol0) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _)
    box_ineq4a_qpro_std [(1, 2)] tree_ineq4a_qpro_std (7071 / 2500) (61 / 20) 2 2 0 (by norm_num) le_rfl le_rfl (by norm_num) le_rfl
    (fun x hx => by obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx; exact ⟨h0, h1, h2, h3, ⟨h4.1, by linarith [h4.2]⟩, h5⟩)
    (fun x hx => by obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx; linarith [deltaY_gt_lo_box h0 h1 h2 ⟨by linarith [h3.1], h3.2⟩ ⟨h4.1, by linarith [h4.2]⟩ ⟨h5.1, by linarith [h5.2]⟩])
    cert_ineq4a_qpro_std (vec6 y1 a2 a3 y4 2 2)
    ((hbox _).mpr ⟨hy1, ha2, ha3, hy4, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩)
    (by intro p hp; simp at hp; subst hp; exact h23)
  simp only [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres; norm_num at hres; linarith

theorem taum_ge_qpro_pro_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 63 / 25 ≤ y6 ∧ y6 ≤ 5657 / 2000) :
    (0 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 - 317592 / 1000000 + (3 / 40) * (y2 + y3) - (3 / 25) * y4 := by
  have h5 := taum_pin_y5_lo hy1 hy2 hy3 ⟨by linarith, hy4.2⟩ hy5 ⟨by linarith, hy6.2⟩
  have h6 := taum_pin_y6_lo hy1 hy2 hy3 ⟨by linarith, hy4.2⟩ (by norm_num) hy6.1 hy6.2
  have hbox := tBox_eq_bounds box_ineq4b_qpro_pro 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) (7071 / 2500) (61 / 20) 2 2 (63 / 25) (63 / 25)
    (by simp [box_ineq4b_qpro_pro, ineq4b_qpro_pro_sb0, vec6, qr_val_2, qr_val_63_24, qr_val_61_19, qr_val_7071])
  have hres := quad_euler_ge ⟨-317592, 999999⟩ ⟨3, 39⟩ ⟨3, 39⟩ ⟨-3, 24⟩ c0EffIneq4b (siPackQR56 ⟨3, 39⟩) (siPackQR56 ⟨3, 39⟩) (siPackQR56 ⟨-3, 24⟩)
    (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) q_siMem_sol0) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _)
    box_ineq4b_qpro_pro [] tree_ineq4b_qpro_pro (7071 / 2500) (61 / 20) (63 / 25) (63 / 25) 0 (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
    (fun x hx => by obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx; exact ⟨h0, h1, h2, h3, ⟨h4.1, by linarith [h4.2]⟩, h5⟩)
    (fun x hx => by obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx; linarith [deltaY_gt_qpro_box h0 h1 h2 h3 ⟨h4.1, by linarith [h4.2]⟩ ⟨h5.1, by linarith [h5.2]⟩])
    cert_ineq4b_qpro_pro (vec6 y1 y2 y3 y4 2 (63 / 25))
    ((hbox _).mpr ⟨hy1, hy2, hy3, hy4, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩)
    (by simp)
  simp only [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres; norm_num at hres; linarith

theorem lagrangeF_ge_qdiag {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 3 ≤ y4) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (467 / 4000 : ℝ) ≤ lagrangeF y1 y2 y3 y4 y5 y6 := by
  have hD0 : 0 < deltaY y1 y2 y3 3 y5 y6 := lt_trans (by norm_num) (deltaY_gt_qdiag_box hy1 hy2 hy3 ⟨by norm_num, le_rfl⟩ hy5 hy6)
  have hnum0 := quad_num1_pos box_num1_lag_300 tree_num1_lag_300 cert_num1_lag_300
    (fun i => by fin_cases i <;> simp [box_num1_lag_300, vec6, tqr_val_2, tqr_val_3])
    (tBox_mem_quad box_num1_lag_300 3 3 2 (63 / 25) 2 (63 / 25) (by simp [box_num1_lag_300, vec6, tqr_val_2, tqr_val_3, tqr_val_63_24])
      hy1 hy2 hy3 ⟨le_rfl, le_rfl⟩ hy5 hy6)
  have hF0_ord : ∀ a2 a3 a5 a6 : ℝ, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) → (467 / 4000 : ℝ) ≤ lagrangeF y1 a2 a3 3 a5 a6 := fun a2 a3 a5 a6 ha2 ha3 h23 ha5 ha6 => by
    have hbox := tBox_eq_bounds box_ineq3_qdiag 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) 3 3 2 (63 / 25) 2 (63 / 25)
      (by simp [box_ineq3_qdiag, vec6, qr_val_2, qr_val_3, qr_val_63_24])
    have hres := quad_lagrange_ge ⟨-467, 3999⟩ c0EffIneq3 (siMem_c0EffLag _) box_ineq3_qdiag [(1, 2)] tree_ineq3_qdiag
      3 3 2 (63 / 25) 0 (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
      (fun x hx => (hbox x).mp hx)
      (fun x hx => by obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx; linarith [deltaY_gt_qdiag_box h0 h1 h2 ⟨by linarith [h3.1], h3.2⟩ h4 h5])
      cert_ineq3_qdiag (vec6 y1 a2 a3 3 a5 a6)
      ((hbox _).mpr ⟨hy1, ha2, ha3, ⟨le_rfl, le_rfl⟩, ha5, ha6⟩)
      (by intro p hp; simp at hp; subst hp; exact h23)
    have hq3 : (qrToQ ⟨-467, 3999⟩ : ℝ) = -467 / 4000 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [vec6, hq3] at hres; linarith
  have hF0 : (467 / 4000 : ℝ) ≤ lagrangeF y1 y2 y3 3 y5 y6 := by
    rcases le_total y2 y3 with h23 | h32
    · exact hF0_ord y2 y3 y5 y6 hy2 hy3 h23 hy5 hy6
    · rw [← lagrangeF_swap23 y1 y2 y3 3 y5 y6]; exact hF0_ord y3 y2 y6 y5 hy3 hy2 h32 hy6 hy5
  exact lagrangeF_ge_of_y4_lo hy1 hy2 hy3 ⟨le_rfl, by norm_num⟩ hy4 hy5 ⟨hy6.1, by linarith⟩ hD0 hD hnum0 hF0 (by norm_num)

theorem lagrangeF_ge_qpro_hi {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 61 / 20 ≤ y4) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 63 / 25 ≤ y6 ∧ y6 ≤ 5657 / 2000) (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (487 / 4000 : ℝ) ≤ lagrangeF y1 y2 y3 y4 y5 y6 := by
  have hD0 : 0 < deltaY y1 y2 y3 (61 / 20) y5 y6 := lt_trans (by norm_num) (deltaY_gt_qpro_box hy1 hy2 hy3 ⟨by norm_num, le_rfl⟩ hy5 hy6)
  have hnum0 := quad_num1_pos box_num1_lag_305 tree_num1_lag_305 cert_num1_lag_305
    (fun i => by fin_cases i <;> simp [box_num1_lag_305, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19])
    (tBox_mem_quad box_num1_lag_305 (61 / 20) (61 / 20) 2 (63 / 25) (63 / 25) (5657 / 2000)
      (by simp [box_num1_lag_305, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_5657])
      hy1 hy2 hy3 ⟨le_rfl, le_rfl⟩ hy5 hy6)
  have hF0 : (487 / 4000 : ℝ) ≤ lagrangeF y1 y2 y3 (61 / 20) y5 y6 := by
    have hbox := tBox_eq_bounds box_ineq5_qpro_hi 2 (63 / 25) 2 (63 / 25) 2 (63 / 25) (61 / 20) (61 / 20) 2 (63 / 25) (63 / 25) (5657 / 2000)
      (by simp [box_ineq5_qpro_hi, vec6, qr_val_2, qr_val_63_24, qr_val_61_19, qr_val_5657])
    have hres := quad_lagrange_ge ⟨-487, 3999⟩ c0EffIneq5 (siMem_c0EffLag _) box_ineq5_qpro_hi [] tree_ineq5_qpro_hi
      (61 / 20) (61 / 20) (63 / 25) (5657 / 2000) 0 (by norm_num) le_rfl (by norm_num) le_rfl le_rfl
      (fun x hx => (hbox x).mp hx)
      (fun x hx => by obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (hbox x).mp hx; linarith [deltaY_gt_qpro_box h0 h1 h2 ⟨by linarith [h3.1], h3.2⟩ h4 h5])
      cert_ineq5_qpro_hi (vec6 y1 y2 y3 (61 / 20) y5 y6)
      ((hbox _).mpr ⟨hy1, hy2, hy3, ⟨le_rfl, le_rfl⟩, hy5, hy6⟩)
      (by simp)
    have hq3 : (qrToQ ⟨-487, 3999⟩ : ℝ) = -487 / 4000 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [vec6, hq3] at hres; linarith
  exact lagrangeF_ge_of_y4_lo hy1 hy2 hy3 ⟨by norm_num, le_rfl⟩ hy4 hy5 ⟨by linarith, hy6.2⟩ hD0 hD hnum0 hF0 (by norm_num)

/-! ## 4. Pure-Kernel Negative Controls (`= false := by decide +kernel`) -/

/-- Negative control 1: unsplit root `k2t` on `box_ineq2_std4_lo` MUST be rejected (`false`). -/
theorem neg_ctl_unsplit_root :
    checkLpTreeFlat56 [mkIneq2G] none [(1, 2)] box_ineq2_std4_lo (.k2t 0 []) = false := by
  decide +kernel

/-- Negative control 2: invalid `tagsOkQuad` tag (`t0 = 1`) MUST be rejected (`false`). -/
theorem neg_ctl_bad_tag :
    checkLpTreeFlat56 [mkIneq2G] none [(1, 2)] box_ineq2_std4_lo (.k2t 1 []) = false := by
  decide +kernel

end Kepler.Text.Local.QuadDirect
