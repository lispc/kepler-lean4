/-
Kepler.Nli.LpCompact.CloseW1Free — Direct Cross-Family & Pilot Closures for Wave W1:
  1. `lpW1_2390583444` (`lpIneqStatement_021`) ← `NegCtlFlat56.pilot_flat56_nliLp_2390583444`
  2. `lpW1_6988401556` (`lpIneqStatement_076`) ← direct `Cert5541D4` + `T11MonoKit` (S3 cyclic perm)

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
module

public import Kepler.LP.StaticBridge.LpIneqProps
public import Kepler.Nli.Engines.LpCompact.NegCtlFlat56
public import Kepler.Nli.Certs.T11Direct.T11MonoKit
public import Kepler.Nli.Certs.T11Direct.Cert5541D4
public import Kepler.Nli.Certs.LpCompact.CloseW1Helpers

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open Kepler.Text
open Kepler.Assembly (lpIneqStatement_021 lpIneqStatement_076)
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.K2Align
open Kepler.Nli.T11Direct.T11MonoKit

set_option autoImplicit false
set_option maxHeartbeats 400000

private theorem sqrt8_bounds : (2.8284 : ℝ) ≤ Real.sqrt 8 ∧ Real.sqrt 8 ≤ (2.8285 : ℝ) := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_iff]; constructor <;> norm_num

private theorem xrr_sym (a b c : ℝ) : xrr a b c = xrr b a c := by unfold xrr; ring

private theorem num1_y5_sym_from {y1 y2 y3 c y4 y6 : ℝ}
    (h : 0 < num1 (rho y2) (rho y1) (rho y3) (xrr y1 y3 c) (xrr y2 y3 y4) (xrr y2 y1 y6)) :
    0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 c) (xrr y1 y2 y6) (xrr y2 y3 y4) := by
  rw [num1_sym23, xrr_sym y1 y2 y6]; exact h

private theorem taum4d_of_cert {y5c y6c c4 th : CQR} {m1 m2 m3 : DihMode} {sm : SymMode}
    {lo hi : Fin 4 → CQR} {t : CTree 4}
    (hchk : checkTree (fun _ sq => mk5405Dag4D y5c y6c c4 th m1 m2 m3 sq) sm lo hi t = true)
    {y1 y2 y3 y4 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hx : ∀ i : Fin 4, cqrToR (lo i) ≤ (![y1, y2, y3, y4] : Fin 4 → ℝ) i ∧
                        (![y1, y2, y3, y4] : Fin 4 → ℝ) i ≤ cqrToR (hi i))
    (hsym : symHolds sm ![y1, y2, y3, y4])
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))
    (hm1 : dihModeOK m1
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))))
    (hm2 : dihModeOK m2
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c) (y4*y4))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))))
    (hm3 : dihModeOK m3
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) (cqrToR y6c * cqrToR y6c) (y4*y4) (cqrToR y5c * cqrToR y5c))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c)))) :
    0 < taum y1 y2 y3 y4 (cqrToR y5c) (cqrToR y6c) + cqrToR c4 * y4 - cqrToR th := by
  obtain ⟨_, sq, hpos⟩ := checkTree_sound (fun _ sq => mk5405Dag4D y5c y6c c4 th m1 m2 m3 sq) sm lo hi t hchk ![y1, y2, y3, y4] hx hsym
  obtain ⟨rs, hev⟩ := eval_mk5405Dag4D y5c y6c c4 th m1 m2 m3 sq y1 y2 y3 y4 hy1 hy2 hy3 hD hm1 hm2 hm3
  exact hpos _ rs hev

private theorem deltaY_pos_301 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 3.01) (h5 : 2 ≤ y5 ∧ y5 ≤ 3.01) (h6 : 2 ≤ y6 ∧ y6 ≤ 3.01) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  have hchk : deltaBoxGtQ 0 4 (63504/10000) 4 (63504/10000) 4 (63504/10000)
    4 (90601/10000) 4 (90601/10000) 4 (90601/10000) = true := by decide +kernel
  have h := deltaX_gt_of_boxQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk
    (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := y4*y4) (x5 := y5*y5) (x6 := y6*y6)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  simpa using h

private theorem mainEstimate_5541487347_direct : mainEstimate_5541487347 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h6hi : y6 ≤ 2.8285 := le_trans h6h sqrt8_bounds.2
  have hp4 : taum y1 y2 y3 2 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 :=
    taum_pin_y4 (by linarith) (by linarith) (by linarith) (by norm_num) h4l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1, by linarith [hc.2]⟩ ⟨h5l, by linarith⟩ ⟨by linarith, by linarith⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_pos_S1 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨h5l, by linarith⟩ ⟨h6l, by linarith⟩)
  have hp5 : taum y1 y2 y3 2 2 y6 ≤ taum y1 y2 y3 2 y5 y6 :=
    taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨hc.1, by linarith [hc.2]⟩ ⟨by linarith, by linarith⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y5_sym_from (num1_pos_S1 ⟨h2l, h2h⟩ ⟨h1l, h1h⟩ ⟨h3l, h3h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨h6l, by linarith⟩))
  have hord : ∀ a b c d : ℝ, 2 ≤ a → a ≤ 2.52 → 2 ≤ b → b ≤ 2.52 → 2 ≤ c → c ≤ 2.52 →
      2.52 ≤ d → d ≤ 2.8285 → b ≤ c → 0.103 < taum a b c d 2 2 := by
    intro a b c d hal hah hbl hbh hcl hch hdl hdh hbc
    have hcert := taum4d_of_cert Kepler.Nli.T11Direct.Cert5541D4.cert_ok (y1 := a) (y2 := b) (y3 := c) (y4 := d)
      (by linarith) (by linarith) (by linarith)
      (fun i => by fin_cases i <;> simp [Kepler.Nli.T11Direct.Cert5541D4.rootLo, Kepler.Nli.T11Direct.Cert5541D4.rootHi, cqrToR] <;> constructor <;> linarith)
      (fun _ _ => hbc)
      (by
        have hD := deltaY_pos_301 (y4 := d) (y5 := 2) (y6 := 2) ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hcl, hch⟩ ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        unfold deltaY at hD; simpa [cqrToR] using hD)
      trivial trivial trivial
    simp only [cqrToR] at hcert; norm_num at hcert; linarith
  have hbase : 0.103 < taum y1 y2 y3 2 2 y6 := by
    rw [← Kepler.Nli.Has140.taum_swap13]
    rcases le_total y2 y1 with h21 | h12
    · exact hord y3 y2 y1 y6 h3l h3h h2l h2h h1l h1h h6l h6hi h21
    · rw [← Kepler.Nli.Has140.taum_swap23]; exact hord y3 y1 y2 y6 h3l h3h h1l h1h h2l h2h h6l h6hi h12
  linarith

/-- 1. `nliLp_2390583444` (`lpIneqStatement_021`): verbatim from landed `Flat56` pilot. -/
theorem lpW1_2390583444 : lpIneqStatement_021 :=
  Kepler.Nli.Engines.LpCompact.NegCtlFlat56.pilot_flat56_nliLp_2390583444

/-- 2. `nliLp_6988401556` (`lpIneqStatement_076`): S3 cyclic twin of closed `mainEstimate_5541487347`. -/
theorem lpW1_6988401556 : lpIneqStatement_076 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h20 : (2.0 : ℝ) = 2 := by norm_num
  rw [h20] at hy1 hy2 hy3 hy5 hy6
  rw [taum_cyc y1 y2 y3 y4 y5 y6]
  exact mainEstimate_5541487347_direct
    y2 y3 y1 y5 y6 y4 hy2.1 hy2.2 hy3.1 hy3.2 hy1.1 hy1.2 hy5.1 hy5.2 hy6.1 hy6.2 hy4.1 hy4.2

end Kepler.Nli.LpCompact.CloseW1
