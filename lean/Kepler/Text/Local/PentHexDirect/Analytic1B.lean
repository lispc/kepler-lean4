/-
  Kepler.Text.Local.PentHexDirect.Analytic1B

  Analytic Bridge for `lagNum1` / `lagNum1Y5` (`cDih = 33/200`) and the Unified `1B` Lagrange Bounds
  across `quad_diag`, `std4`, `quad_pro`, `std5`, `pent_diag`, `pent_pro`, and `std6`
  (`cDih = 33/200, r1 = -11/100`):
  - `ph_1BQStd_ge`     (`≥ 471/4000 = 0.11775`, `y4 ≥ 3`, `y5, y6 ∈ [2, 63/25]`)
  - `ph_1BQCut_ge`     (`≥ 267/2000 = 0.13350`, `y4 ≥ 301/100`, `y5 ∈ [2, 301/100]`, `y6 ∈ [63/25, 301/100]`)
  - `ph_1BQCut_sym_ge` (`≥ 267/2000 = 0.13350`, `y4 ≥ 301/100`, `y5 ∈ [63/25, 301/100]`, `y6 ∈ [2, 301/100]`)

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.Analytic1A
public import Kepler.Text.Local.PentHexDirect.FastJet3Sound
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1BQStd
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1BQCut

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

private lemma qr_val_3_ph : (qrToQ ⟨(3 : Int), 0⟩ : ℝ) = 3 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_243_ph : (qrToQ ⟨(243 : Int), 99⟩ : ℝ) = 243 / 100 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private lemma qr_val_264_ph : (qrToQ ⟨(66 : Int), 24⟩ : ℝ) = 66 / 25 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

/-- Certified `num1 > 0` for `cDih = 33/200`, `y4 ∈ [3, 3.01]`, `y5, y6 ∈ [2, 3.01]`. -/
theorem ph_lagNum1_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 3 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 2 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < num1 ((1 / 2 : ℝ) * rho y1 + 33 / 200) ((1 / 2 : ℝ) * rho y2 - 33 / 200)
      ((1 / 2 : ℝ) * rho y3 - 33 / 200) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (3 ≤ a4 ∧ a4 ≤ 301 / 100) → (2 ≤ a5 ∧ a5 ≤ 301 / 100) → (2 ≤ a6 ∧ a6 ≤ 301 / 100) → a2 ≤ a3 →
      0 < num1 ((1 / 2 : ℝ) * rho a1 + 33 / 200) ((1 / 2 : ℝ) * rho a2 - 33 / 200)
        ((1 / 2 : ℝ) * rho a3 - 33 / 200) (xrr a2 a3 a4) (xrr a1 a3 a5) (xrr a1 a2 a6) := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 h23
    let x : Fin 6 → ℝ := ![a1, a2, a3, a4, a5, a6]
    have hx : (tBox boxPhLagNum1).mem x := mem_tBox_of_6_ph
      (by simpa [boxPhLagNum1, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPhLagNum1, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPhLagNum1, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simpa [boxPhLagNum1, vec6_3_ph, qr_val_3_ph, qr_val_301_ph, x] using ha4)
      (by simpa [boxPhLagNum1, vec6_4_ph, qr_val_2_ph, qr_val_301_ph, x] using ha5)
      (by simpa [boxPhLagNum1, vec6_5_ph, qr_val_2_ph, qr_val_301_ph, x] using ha6)
    have hres := lagNum1Direct_pos_ph (qrToQ (mkQ 33 200) : ℝ) (siPackQR56 (mkQ 33 200))
      (V2Sound.siMem_packQR56 (mkQ 33 200)) boxPhLagNum1 [(1, 2)] treePhLagNum1 certPhLagNum1 x hx
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
    have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simpa only [lagrangeNum1Target5, hcd, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h23
  · have hsw := hmain y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 h32
    rw [show xrr y3 y2 y4 = xrr y2 y3 y4 by unfold xrr; ring] at hsw
    have hnum_sym : num1 ((1 / 2 : ℝ) * rho y1 + 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 / 200)
        ((1 / 2 : ℝ) * rho y2 - 33 / 200) (xrr y2 y3 y4) (xrr y1 y2 y6) (xrr y1 y3 y5) =
        num1 ((1 / 2 : ℝ) * rho y1 + 33 / 200) ((1 / 2 : ℝ) * rho y2 - 33 / 200)
        ((1 / 2 : ℝ) * rho y3 - 33 / 200) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by unfold num1; ring
    linarith

/-- Monotonicity of `lagrangeF56` in `y5` from positivity of `lagrangeNum1Y5Target5 (33/200)`. -/
private lemma lagrangeF56_mono_y5 {y1 y2 y3 y4 p q y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 t y6)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y3 * y3) (y1 * y1) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 ((1 / 2 : ℝ) * rho y2 - 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 / 200)
      ((1 / 2 : ℝ) * rho y1 + 33 / 200) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr y2 y3 y4)) :
    lagrangeF56 y1 y2 y3 y4 p y6 ≤ lagrangeF56 y1 y2 y3 y4 q y6 := by
  set e1 := (1 / 2 : ℝ) * rho y1 + 33 / 200
  set e2 := (1 / 2 : ℝ) * rho y2 - 33 / 200
  set e3 := (1 / 2 : ℝ) * rho y3 - 33 / 200
  set cst := -(1 / 2 : ℝ) * (Real.pi + sol0) - (11 / 100 : ℝ) * (2 * y1 - y2 - y3)
  have hFeq : ∀ t : ℝ, lagrangeF56 y1 y2 y3 y4 t y6 =
      e2 * dihY y2 y3 y1 t y6 y4 + e3 * dihY y3 y1 y2 y6 y4 t + e1 * dihY y1 y2 y3 y4 t y6 + cst := fun t => by
    unfold lagrangeF56 lagrangeFGen5; rw [taum_eq_rho_dihY]; dsimp only [e1, e2, e3, cst]; ring
  have hderiv : ∀ t ∈ Set.Icc p q, HasDerivAt (fun s => lagrangeF56 y1 y2 y3 y4 s y6)
      (2 * t * (y2 * y3 ^ 2 * y1 ^ 2 / 64) *
        num1 e2 e3 e1 (xrr y3 y1 t) (xrr y2 y1 y6) (xrr y2 y3 y4) /
        (Real.sqrt (deltaY y2 y3 y1 t y6 y4) * upsX (y3 * y3) (y1 * y1) (t * t))) t := fun t ht => by
    have hd' : 0 < deltaY y2 y3 y1 t y6 y4 := by unfold deltaY at hd ⊢; rw [g4d_deltaX_p231564]; exact hd t ht
    have h := (weightedDih_hasDerivAt_y4_5 e2 e3 e1 y2 y3 y1 t y6 y4 hy2 hy3 hy1 hd' (hu t ht)).add_const cst
    rwa [show (fun s => e2 * dihY y2 y3 y1 s y6 y4 + e3 * dihY y3 y1 y2 y6 y4 s + e1 * dihY y1 y2 y3 y4 s y6 + cst) =
      fun s => lagrangeF56 y1 y2 y3 y4 s y6 from funext fun s => (hFeq s).symm] at h
  exact monotoneOn_of_deriv_nonneg (convex_Icc p q) (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => by
      have htc := interior_subset ht; rw [(hderiv t htc).deriv]
      have hd' : 0 < deltaY y2 y3 y1 t y6 y4 := by unfold deltaY at hd ⊢; rw [g4d_deltaX_p231564]; exact hd t htc
      have : 0 < t := lt_of_lt_of_le hp htc.1
      have : 0 < Real.sqrt (deltaY y2 y3 y1 t y6 y4) := Real.sqrt_pos.mpr hd'
      have := hu t htc
      have hnp := hnum t htc
      rw [show xrr y3 y1 t = xrr y1 y3 t by unfold xrr; ring, show xrr y2 y1 y6 = xrr y1 y2 y6 by unfold xrr; ring]
      positivity) ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq

private lemma ph_lagNum1_y5_eval {box : CBox6} {tree : LpTreeL2Plus} {y1 y2 y3 y5 y6 : ℝ}
    (hmem : (tBox box).mem ![y1, y2, y3, 301 / 100, y5, y6])
    (hchk : checkPhTreeDirect [evPhLagNum1Y5] [] box tree = true) :
    0 < num1 ((1 / 2 : ℝ) * rho y2 - 33 / 200) ((1 / 2 : ℝ) * rho y3 - 33 / 200)
      ((1 / 2 : ℝ) * rho y1 + 33 / 200) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 (301 / 100)) := by
  have hres := lagNum1Y5Direct_pos_ph (qrToQ (mkQ 33 200) : ℝ) (siPackQR56 (mkQ 33 200))
    (V2Sound.siMem_packQR56 (mkQ 33 200)) box [] tree hchk ![y1, y2, y3, 301 / 100, y5, y6] hmem (by simp)
  have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simpa only [lagrangeNum1Y5Target5, hcd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres

private lemma ph_1B_box_ok {box : CBox6} {d4_qr l4 h4' l5 h5' : OxI.QR} {d4val d5lo d5hi d6lo d6hi y1 y2 y3 y5 y6 : ℝ}
    (hb : box.lo 0 = ⟨2, 0⟩ ∧ box.hi 0 = ⟨63, 24⟩ ∧ box.lo 1 = ⟨2, 0⟩ ∧ box.hi 1 = ⟨63, 24⟩ ∧
      box.lo 2 = ⟨2, 0⟩ ∧ box.hi 2 = ⟨63, 24⟩ ∧ box.lo 3 = d4_qr ∧ box.hi 3 = d4_qr ∧
      box.lo 4 = l4 ∧ box.hi 4 = h4' ∧ box.lo 5 = l5 ∧ box.hi 5 = h5')
    (hd4 : (qrToQ d4_qr : ℝ) = d4val) (hd4_bd : 3 ≤ d4val ∧ d4val ≤ 301 / 100)
    (hl4 : (qrToQ l4 : ℝ) = d5lo) (hh4 : (qrToQ h4' : ℝ) = d5hi)
    (hl5 : (qrToQ l5 : ℝ) = d6lo) (hh5 : (qrToQ h5' : ℝ) = d6hi)
    (hd5_bd : 2 ≤ d5lo ∧ d5hi ≤ 301 / 100) (hd6_bd : 2 ≤ d6lo ∧ d6hi ≤ 301 / 100)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : d5lo ≤ y5 ∧ y5 ≤ d5hi) (h6 : d6lo ≤ y6 ∧ y6 ≤ d6hi) :
    (tBox box).mem ![y1, y2, y3, d4val, y5, y6] ∧
    (∀ z, (tBox box).mem z → ∀ i : Fin 6, 0 < z i) ∧
    (∀ z, (tBox box).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5)) ∧
    (∀ z, (tBox box).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3)) ∧
    (∀ z, (tBox box).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4)) ∧
    (∀ z, (tBox box).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
  rcases hb with ⟨l0, h0', l1, h1', l2, h2', l3, h3', rl4, rh4, rl5, rh5⟩
  have hmem : ∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧
      (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) ∧ (z 3 = d4val) ∧ (d5lo ≤ z 4 ∧ z 4 ≤ d5hi) ∧ (d6lo ≤ z 5 ∧ z 5 ≤ d6hi) := fun z hz => by
    have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 := mem_tBox_coord_ph hz 2
    have c3 := mem_tBox_coord_ph hz 3; have c4 := mem_tBox_coord_ph hz 4; have c5 := mem_tBox_coord_ph hz 5
    rw [l0, h0', qr_val_2_ph, qr_val_252_ph] at c0; rw [l1, h1', qr_val_2_ph, qr_val_252_ph] at c1
    rw [l2, h2', qr_val_2_ph, qr_val_252_ph] at c2; rw [l3, h3', hd4] at c3
    rw [rl4, rh4, hl4, hh4] at c4; rw [rl5, rh5, hl5, hh5] at c5
    exact ⟨c0, c1, c2, le_antisymm c3.2 c3.1, c4, c5⟩
  refine ⟨mem_tBox_of_6_ph (by simpa [l0, h0', qr_val_2_ph, qr_val_252_ph] using h1)
      (by simpa [l1, h1', qr_val_2_ph, qr_val_252_ph] using h2) (by simpa [l2, h2', qr_val_2_ph, qr_val_252_ph] using h3)
      (by simp [l3, h3', hd4]) (by simpa [rl4, rh4, hl4, hh4] using h5) (by simpa [rl5, rh5, hl5, hh5] using h6),
    fun z hz i => by obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hmem z hz; fin_cases i <;> dsimp <;> linarith,
    fun z hz => by obtain ⟨a0, a1, _, _, _, a5⟩ := hmem z hz; exact upsX_pos_of_pent_face a0 a1 ⟨by linarith, by linarith⟩,
    fun z hz => by obtain ⟨_, a1, a2, a3, _, _⟩ := hmem z hz; exact upsX_pos_of_pent_face a1 a2 ⟨by linarith, by linarith⟩,
    fun z hz => by obtain ⟨a0, _, a2, _, a4, _⟩ := hmem z hz; exact upsX_pos_of_pent_face a0 a2 ⟨by linarith, by linarith⟩,
    fun z hz => by obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hmem z hz; exact twoEulerAY_pos_of_pent_ear a0 a1 a2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩

private lemma ph_1B_cut_D0 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < deltaY y1 y2 y3 (301 / 100) y5 y6 := by
  rw [show deltaY y1 y2 y3 (301 / 100) y5 y6 = deltaY y2 y3 y1 y5 y6 (301 / 100) by unfold deltaY deltaX; ring]
  exact deltaY_pos_1AMid_full_ph h2 h3 h1 h5 h6 ⟨by norm_num, le_rfl⟩

theorem ph_1BQStd_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 3 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (471 / 4000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (3 ≤ a4) → (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      0 ≤ deltaY a1 a2 a3 a4 a5 a6 → a2 ≤ a3 →
      (471 / 4000 : ℝ) ≤ lagrangeF56 a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 haD h23
    obtain ⟨hx, hpos, hu1, hu2, hu3, hea⟩ := ph_1B_box_ok (box := boxPh1BQStd) (d4_qr := ⟨3, 0⟩) (d4val := 3)
      (by simp [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph])
      qr_val_3_ph ⟨le_rfl, by norm_num⟩
      qr_val_2_ph qr_val_252_ph qr_val_2_ph qr_val_252_ph ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ ha1 ha2 ha3 ha5 ha6
    have ha3f : (mkSBox56 boxPh1BQStd).a.a3 = false := by simp [mkSBox56, mkSBox56K, boxPh1BQStd, vec6_3_ph, Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; rfl
    have hres := lagrange5_pos_j5 (mkQ 33 200) (mkQ (-11) 100) (mkQ (-471) 4000)
      cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQStd
      ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
      boxPh1BQStd ha3f [(1, 2)] treePh1BQStd hpos hu1 hu2 hu3 hea certPh1BQStd ![a1, a2, a3, 3, a5, a6] hx
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
    have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hr1 : (qrToQ (mkQ (-11) 100) : ℝ) = -(11 / 100 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hc0 : (qrToQ (mkQ (-471) 4000) : ℝ) = -(471 / 4000 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    have hF0 : (471 / 4000 : ℝ) ≤ lagrangeF56 a1 a2 a3 3 a5 a6 := by unfold lagrangeF56; linarith
    have hD0 : 0 < deltaY a1 a2 a3 3 a5 a6 :=
      deltaY_pos_1AEar_full_ph ha1 ha2 ha3 ⟨by norm_num, by norm_num⟩ ha5 ha6
    exact lagrangeF56_ge_of_y4_lo ha1 ha2 ha3 ⟨le_rfl, by norm_num⟩ ha4 ⟨ha5.1, by linarith⟩ ⟨ha6.1, by linarith⟩ hD0 haD
      (ph_lagNum1_pos ha1 ha2 ha3 ⟨le_rfl, by norm_num⟩ ⟨ha5.1, by linarith⟩ ⟨ha6.1, by linarith⟩) hF0 (by norm_num)
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 hD h23
  · rw [lagrangeF56_swap23]
    have hD' : 0 ≤ deltaY y1 y3 y2 y4 y6 y5 := by
      have : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
      linarith
    exact hmain y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 hD' h32

private theorem ph_1BQCut_sp_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hr1 : (qrToQ (mkQ (-11) 100) : ℝ) = -(11 / 100 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hc0 : (qrToQ (mkQ (-267) 2000) : ℝ) = -(267 / 2000 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hD0 := ph_1B_cut_D0 h1 h2 h3 h5 h6
  have hF0 : (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 (301 / 100) y5 y6 := by
    by_cases hy1_lo : y1 ≤ 243 / 100
    · have hbox : (tBox boxPh1BQCutSPLo).mem ![y1, y2, y3, 301 / 100, 2, y6] := mem_tBox_of_6_ph
        (by simpa [boxPh1BQCutSPLo, vec6_0_ph, qr_val_2_ph, qr_val_243_ph] using ⟨h1.1, hy1_lo⟩)
        (by simpa [boxPh1BQCutSPLo, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using h2)
        (by simpa [boxPh1BQCutSPLo, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using h3)
        (by simp [boxPh1BQCutSPLo, vec6_3_ph, qr_val_301_ph])
        (by simp [boxPh1BQCutSPLo, vec6_4_ph, qr_val_2_ph])
        (by simpa [boxPh1BQCutSPLo, vec6_5_ph, qr_val_252_ph, qr_val_301_ph] using h6)
      have hbd : ∀ z, (tBox boxPh1BQCutSPLo).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧
          (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) ∧ (z 3 = 301 / 100) ∧ (z 4 = 2) ∧ (63 / 25 ≤ z 5 ∧ z 5 ≤ 301 / 100) := fun z hz => by
        have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 := mem_tBox_coord_ph hz 2
        have c3 := mem_tBox_coord_ph hz 3; have c4 := mem_tBox_coord_ph hz 4; have c5 := mem_tBox_coord_ph hz 5
        simp only [boxPh1BQCutSPLo, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph,
          qr_val_2_ph, qr_val_243_ph, qr_val_252_ph, qr_val_301_ph] at c0 c1 c2 c3 c4 c5
        exact ⟨⟨c0.1, by linarith⟩, c1, c2, le_antisymm c3.2 c3.1, le_antisymm c4.2 c4.1, c5⟩
      have ha3 : (mkSBox56 boxPh1BQCutSPLo).a.a3 = false := by simp [mkSBox56, mkSBox56K, boxPh1BQCutSPLo, vec6_3_ph, Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; rfl
      have ha4 : (mkSBox56 boxPh1BQCutSPLo).a.a4 = false := by simp [mkSBox56, mkSBox56K, boxPh1BQCutSPLo, vec6_4_ph, Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; rfl
      have hres := lagrange4_1BQCutSP_pos_j4 (mkQ 33 200) (mkQ (-11) 100) (mkQ (-267) 2000)
        cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut
        ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
        boxPh1BQCutSPLo ha3 ha4 [] treePh1BQCutSPLo
        (fun z hz i => by obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hbd z hz; fin_cases i <;> dsimp <;> linarith)
        (fun z hz => by obtain ⟨a0, a1, _, _, _, a5⟩ := hbd z hz; exact upsX_pos_of_pent_face a0 a1 ⟨by linarith, by linarith⟩)
        (fun z hz => by obtain ⟨_, a1, a2, a3, _, _⟩ := hbd z hz; exact upsX_pos_of_pent_face a1 a2 ⟨by linarith, by linarith⟩)
        (fun z hz => by obtain ⟨a0, _, a2, _, a4, _⟩ := hbd z hz; exact upsX_pos_of_pent_face a0 a2 ⟨by linarith, by linarith⟩)
        (fun z hz => by obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hbd z hz; exact twoEulerAY_pos_of_pent_ear a0 a1 a2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        certPh1BQCutSPLo ![y1, y2, y3, 301 / 100, 2, y6] hbox (by simp)
      simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
      have hbase : (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 (301 / 100) 2 y6 := by unfold lagrangeF56; linarith
      have hmono := lagrangeF56_mono_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5.1
        (fun t ht => ph_1B_cut_D0 h1 h2 h3 ⟨ht.1, le_trans ht.2 h5.2⟩ h6)
        (fun t ht => upsX_pos_of_pent_face h3 h1 ⟨ht.1, by linarith [ht.2, h5.2]⟩)
        (fun t ht => ph_lagNum1_y5_eval (box := boxPhLagNum1Y5SPLo) (tree := treePhLagNum1Y5SPLo)
          (mem_tBox_of_6_ph
            (by simpa [boxPhLagNum1Y5SPLo, vec6_0_ph, qr_val_2_ph, qr_val_243_ph] using ⟨h1.1, hy1_lo⟩)
            (by simpa [boxPhLagNum1Y5SPLo, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using h2)
            (by simpa [boxPhLagNum1Y5SPLo, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using h3)
            (by simp [boxPhLagNum1Y5SPLo, vec6_3_ph, qr_val_301_ph])
            (by simpa [boxPhLagNum1Y5SPLo, vec6_4_ph, qr_val_2_ph, qr_val_252_ph] using ⟨ht.1, le_trans ht.2 h5.2⟩)
            (by simpa [boxPhLagNum1Y5SPLo, vec6_5_ph, qr_val_252_ph, qr_val_301_ph] using h6)) certPhLagNum1Y5SPLo)
      linarith
    · push Not at hy1_lo
      by_cases hy6_hi : 66 / 25 ≤ y6
      · have hbox : (tBox boxPh1BQCutSPHiHi).mem ![y1, y2, y3, 301 / 100, 2, y6] := mem_tBox_of_6_ph
          (by simpa [boxPh1BQCutSPHiHi, vec6_0_ph, qr_val_243_ph, qr_val_252_ph] using ⟨hy1_lo.le, h1.2⟩)
          (by simpa [boxPh1BQCutSPHiHi, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using h2)
          (by simpa [boxPh1BQCutSPHiHi, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using h3)
          (by simp [boxPh1BQCutSPHiHi, vec6_3_ph, qr_val_301_ph])
          (by simp [boxPh1BQCutSPHiHi, vec6_4_ph, qr_val_2_ph])
          (by simpa [boxPh1BQCutSPHiHi, vec6_5_ph, qr_val_264_ph, qr_val_301_ph] using ⟨hy6_hi, h6.2⟩)
        have hbd : ∀ z, (tBox boxPh1BQCutSPHiHi).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧
            (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) ∧ (z 3 = 301 / 100) ∧ (z 4 = 2) ∧ (63 / 25 ≤ z 5 ∧ z 5 ≤ 301 / 100) := fun z hz => by
          have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 := mem_tBox_coord_ph hz 2
          have c3 := mem_tBox_coord_ph hz 3; have c4 := mem_tBox_coord_ph hz 4; have c5 := mem_tBox_coord_ph hz 5
          simp only [boxPh1BQCutSPHiHi, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph,
            qr_val_2_ph, qr_val_243_ph, qr_val_252_ph, qr_val_264_ph, qr_val_301_ph] at c0 c1 c2 c3 c4 c5
          exact ⟨⟨by linarith, c0.2⟩, c1, c2, le_antisymm c3.2 c3.1, le_antisymm c4.2 c4.1, ⟨by linarith, c5.2⟩⟩
        have ha3 : (mkSBox56 boxPh1BQCutSPHiHi).a.a3 = false := by simp [mkSBox56, mkSBox56K, boxPh1BQCutSPHiHi, vec6_3_ph, Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; rfl
        have ha4 : (mkSBox56 boxPh1BQCutSPHiHi).a.a4 = false := by simp [mkSBox56, mkSBox56K, boxPh1BQCutSPHiHi, vec6_4_ph, Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; rfl
        have hres := lagrange4_1BQCutSP_pos_j4 (mkQ 33 200) (mkQ (-11) 100) (mkQ (-267) 2000)
          cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut
          ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
          boxPh1BQCutSPHiHi ha3 ha4 [] treePh1BQCutSPHiHi
          (fun z hz i => by obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hbd z hz; fin_cases i <;> dsimp <;> linarith)
          (fun z hz => by obtain ⟨a0, a1, _, _, _, a5⟩ := hbd z hz; exact upsX_pos_of_pent_face a0 a1 ⟨by linarith, by linarith⟩)
          (fun z hz => by obtain ⟨_, a1, a2, a3, _, _⟩ := hbd z hz; exact upsX_pos_of_pent_face a1 a2 ⟨by linarith, by linarith⟩)
          (fun z hz => by obtain ⟨a0, _, a2, _, a4, _⟩ := hbd z hz; exact upsX_pos_of_pent_face a0 a2 ⟨by linarith, by linarith⟩)
          (fun z hz => by obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hbd z hz; exact twoEulerAY_pos_of_pent_ear a0 a1 a2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
          certPh1BQCutSPHiHi ![y1, y2, y3, 301 / 100, 2, y6] hbox (by simp)
        simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
        have hbase : (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 (301 / 100) 2 y6 := by unfold lagrangeF56; linarith
        have hmono := lagrangeF56_mono_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5.1
          (fun t ht => ph_1B_cut_D0 h1 h2 h3 ⟨ht.1, le_trans ht.2 h5.2⟩ h6)
          (fun t ht => upsX_pos_of_pent_face h3 h1 ⟨ht.1, by linarith [ht.2, h5.2]⟩)
          (fun t ht => ph_lagNum1_y5_eval (box := boxPhLagNum1Y5SPHi) (tree := treePhLagNum1Y5SPHi)
            (mem_tBox_of_6_ph
              (by simpa [boxPhLagNum1Y5SPHi, vec6_0_ph, qr_val_243_ph, qr_val_252_ph] using ⟨hy1_lo.le, h1.2⟩)
              (by simpa [boxPhLagNum1Y5SPHi, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using h2)
              (by simpa [boxPhLagNum1Y5SPHi, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using h3)
              (by simp [boxPhLagNum1Y5SPHi, vec6_3_ph, qr_val_301_ph])
              (by simpa [boxPhLagNum1Y5SPHi, vec6_4_ph, qr_val_2_ph, qr_val_252_ph] using ⟨ht.1, le_trans ht.2 h5.2⟩)
              (by simpa [boxPhLagNum1Y5SPHi, vec6_5_ph, qr_val_264_ph, qr_val_301_ph] using ⟨hy6_hi, h6.2⟩)) certPhLagNum1Y5SPHi)
        linarith
      · push Not at hy6_hi
        have hbox : (tBox boxPh1BQCutSPHiLo).mem ![y1, y2, y3, 301 / 100, y5, y6] := mem_tBox_of_6_ph
          (by simpa [boxPh1BQCutSPHiLo, vec6_0_ph, qr_val_243_ph, qr_val_252_ph] using ⟨hy1_lo.le, h1.2⟩)
          (by simpa [boxPh1BQCutSPHiLo, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using h2)
          (by simpa [boxPh1BQCutSPHiLo, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using h3)
          (by simp [boxPh1BQCutSPHiLo, vec6_3_ph, qr_val_301_ph])
          (by simpa [boxPh1BQCutSPHiLo, vec6_4_ph, qr_val_2_ph, qr_val_252_ph] using h5)
          (by simpa [boxPh1BQCutSPHiLo, vec6_5_ph, qr_val_252_ph, qr_val_264_ph] using ⟨h6.1, hy6_hi.le⟩)
        have hbd : ∀ z, (tBox boxPh1BQCutSPHiLo).mem z → (2 ≤ z 0 ∧ z 0 ≤ 63 / 25) ∧ (2 ≤ z 1 ∧ z 1 ≤ 63 / 25) ∧
            (2 ≤ z 2 ∧ z 2 ≤ 63 / 25) ∧ (z 3 = 301 / 100) ∧ (2 ≤ z 4 ∧ z 4 ≤ 63 / 25) ∧ (63 / 25 ≤ z 5 ∧ z 5 ≤ 301 / 100) := fun z hz => by
          have c0 := mem_tBox_coord_ph hz 0; have c1 := mem_tBox_coord_ph hz 1; have c2 := mem_tBox_coord_ph hz 2
          have c3 := mem_tBox_coord_ph hz 3; have c4 := mem_tBox_coord_ph hz 4; have c5 := mem_tBox_coord_ph hz 5
          simp only [boxPh1BQCutSPHiLo, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph,
            qr_val_2_ph, qr_val_243_ph, qr_val_252_ph, qr_val_264_ph, qr_val_301_ph] at c0 c1 c2 c3 c4 c5
          exact ⟨⟨by linarith, c0.2⟩, c1, c2, le_antisymm c3.2 c3.1, c4, ⟨c5.1, by linarith⟩⟩
        have ha3 : (mkSBox56 boxPh1BQCutSPHiLo).a.a3 = false := by simp [mkSBox56, mkSBox56K, boxPh1BQCutSPHiLo, vec6_3_ph, Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; rfl
        have hres := lagrange5_pos_j5 (mkQ 33 200) (mkQ (-11) 100) (mkQ (-267) 2000)
          cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut
          ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
          boxPh1BQCutSPHiLo ha3 [] treePh1BQCutSPHiLo
          (fun z hz i => by obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hbd z hz; fin_cases i <;> dsimp <;> linarith)
          (fun z hz => by obtain ⟨a0, a1, _, _, _, a5⟩ := hbd z hz; exact upsX_pos_of_pent_face a0 a1 ⟨by linarith, by linarith⟩)
          (fun z hz => by obtain ⟨_, a1, a2, a3, _, _⟩ := hbd z hz; exact upsX_pos_of_pent_face a1 a2 ⟨by linarith, by linarith⟩)
          (fun z hz => by obtain ⟨a0, _, a2, _, a4, _⟩ := hbd z hz; exact upsX_pos_of_pent_face a0 a2 ⟨by linarith, by linarith⟩)
          (fun z hz => by obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hbd z hz; exact twoEulerAY_pos_of_pent_ear a0 a1 a2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
          certPh1BQCutSPHiLo ![y1, y2, y3, 301 / 100, y5, y6] hbox (by simp)
        simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
        unfold lagrangeF56; linarith
  exact lagrangeF56_ge_of_y4_lo h1 h2 h3 (by norm_num) h4 ⟨h5.1, by linarith⟩ ⟨by linarith, h6.2⟩ hD0 hD
    (ph_lagNum1_pos h1 h2 h3 ⟨by norm_num, le_rfl⟩ ⟨h5.1, by linarith⟩ ⟨by linarith, h6.2⟩) hF0 (by norm_num)

private theorem ph_1BQCut_pp_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (301 / 100 ≤ a4) → (63 / 25 ≤ a5 ∧ a5 ≤ 301 / 100) → (63 / 25 ≤ a6 ∧ a6 ≤ 301 / 100) →
      0 ≤ deltaY a1 a2 a3 a4 a5 a6 → a2 ≤ a3 →
      (267 / 2000 : ℝ) ≤ lagrangeF56 a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 haD h23
    obtain ⟨hx, hpos, hu1, hu2, hu3, hea⟩ := ph_1B_box_ok (box := boxPh1BQCutPPPin) (d4_qr := ⟨301, 99⟩) (d4val := 301 / 100)
      (by simp [boxPh1BQCutPPPin, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph])
      qr_val_301_ph ⟨by norm_num, le_rfl⟩
      qr_val_252_ph qr_val_252_ph qr_val_252_ph qr_val_252_ph ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ha1 ha2 ha3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have ha : (mkSBox56 boxPh1BQCutPPPin).a.a3 = false ∧ (mkSBox56 boxPh1BQCutPPPin).a.a4 = false ∧ (mkSBox56 boxPh1BQCutPPPin).a.a5 = false := by
      simp [mkSBox56, mkSBox56K, boxPh1BQCutPPPin, vec6_3_ph, vec6_4_ph, vec6_5_ph, Kepler.Nli.Engines.OxCompact.qrRad, packQRUpNat56K]; exact ⟨rfl, rfl⟩
    have hd3 : (mkSBox56 boxPh1BQCutPPPin).c.c3 = siPackQR56 (mkQ 301 100) := by rfl
    have hd4 : (mkSBox56 boxPh1BQCutPPPin).c.c4 = siPackQR56 (mkQ 63 25) := by rfl
    have hd5 : (mkSBox56 boxPh1BQCutPPPin).c.c5 = siPackQR56 (mkQ 63 25) := by rfl
    have hres := evPh3Lagrange_pos_j3 (siPackQR56 (mkQ 301 100)) (siPackQR56 (mkQ 63 25)) (siPackQR56 (mkQ 63 25))
      (mkQ 33 200) (mkQ (-11) 100) (mkQ (-267) 2000)
      cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut
      ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
      boxPh1BQCutPPPin ha hd3 hd4 hd5 [(1, 2)] treePh1BQCutPPPin hpos hu1 hu2 hu3 hea certPh1BQCutPPPin
      ![a1, a2, a3, 301 / 100, 63 / 25, 63 / 25] hx (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h23)
    have hcd : (qrToQ (mkQ 33 200) : ℝ) = 33 / 200 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hr1 : (qrToQ (mkQ (-11) 100) : ℝ) = -(11 / 100 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hc0 : (qrToQ (mkQ (-267) 2000) : ℝ) = -(267 / 2000 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [hcd, hr1, hc0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    have hpin : (267 / 2000 : ℝ) ≤ lagrangeF56 a1 a2 a3 (301 / 100) (63 / 25) (63 / 25) := by unfold lagrangeF56; linarith
    have hpp_num : ∀ u1 u2 u3 u5 u6 : ℝ, (2 ≤ u1 ∧ u1 ≤ 63 / 25) → (2 ≤ u2 ∧ u2 ≤ 63 / 25) → (2 ≤ u3 ∧ u3 ≤ 63 / 25) →
        (63 / 25 ≤ u5 ∧ u5 ≤ 301 / 100) → (63 / 25 ≤ u6 ∧ u6 ≤ 301 / 100) →
        0 < num1 ((1 / 2 : ℝ) * rho u2 - 33 / 200) ((1 / 2 : ℝ) * rho u3 - 33 / 200)
          ((1 / 2 : ℝ) * rho u1 + 33 / 200) (xrr u1 u3 u5) (xrr u1 u2 u6) (xrr u2 u3 (301 / 100)) :=
      fun u1 u2 u3 u5 u6 hu1' hu2' hu3' hu5' hu6' =>
        ph_lagNum1_y5_eval (box := boxPhLagNum1Y5PP) (tree := treePhLagNum1Y5PP)
          (mem_tBox_of_6_ph
            (by simpa [boxPhLagNum1Y5PP, vec6_0_ph, qr_val_2_ph, qr_val_252_ph] using hu1')
            (by simpa [boxPhLagNum1Y5PP, vec6_1_ph, qr_val_2_ph, qr_val_252_ph] using hu2')
            (by simpa [boxPhLagNum1Y5PP, vec6_2_ph, qr_val_2_ph, qr_val_252_ph] using hu3')
            (by simp [boxPhLagNum1Y5PP, vec6_3_ph, qr_val_301_ph])
            (by simpa [boxPhLagNum1Y5PP, vec6_4_ph, qr_val_252_ph, qr_val_301_ph] using hu5')
            (by simpa [boxPhLagNum1Y5PP, vec6_5_ph, qr_val_252_ph, qr_val_301_ph] using hu6')) certPhLagNum1Y5PP
    have hstep1 := lagrangeF56_mono_y5 (by linarith) (by linarith) (by linarith) (by norm_num) ha5.1
      (fun t ht => deltaY_pos_1AMidPro_full_ph ha1 ha2 ha3 ⟨by norm_num, le_rfl⟩ ⟨ht.1, le_trans ht.2 ha5.2⟩ ⟨le_rfl, by norm_num⟩)
      (fun t ht => upsX_pos_of_pent_face ha3 ha1 ⟨by linarith [ht.1], by linarith [ht.2, ha5.2]⟩)
      (fun t ht => hpp_num a1 a2 a3 t (63 / 25) ha1 ha2 ha3 ⟨ht.1, le_trans ht.2 ha5.2⟩ ⟨le_rfl, by norm_num⟩)
    have hstep2 : lagrangeF56 a1 a2 a3 (301 / 100) a5 (63 / 25) ≤ lagrangeF56 a1 a2 a3 (301 / 100) a5 a6 := by
      rw [← lagrangeF56_swap23 a1 a2 a3 (301 / 100) a5 (63 / 25), ← lagrangeF56_swap23 a1 a2 a3 (301 / 100) a5 a6]
      exact lagrangeF56_mono_y5 (by linarith) (by linarith) (by linarith) (by norm_num) ha6.1
        (fun t ht => deltaY_pos_1AMidPro_full_ph ha1 ha3 ha2 ⟨by norm_num, le_rfl⟩ ⟨ht.1, le_trans ht.2 ha6.2⟩ ha5)
        (fun t ht => upsX_pos_of_pent_face ha2 ha1 ⟨by linarith [ht.1], by linarith [ht.2, ha6.2]⟩)
        (fun t ht => hpp_num a1 a3 a2 t a5 ha1 ha3 ha2 ⟨ht.1, le_trans ht.2 ha6.2⟩ ha5)
    have hF0 : (267 / 2000 : ℝ) ≤ lagrangeF56 a1 a2 a3 (301 / 100) a5 a6 := by linarith
    have hD0 : 0 < deltaY a1 a2 a3 (301 / 100) a5 a6 :=
      deltaY_pos_1AMidPro_full_ph ha1 ha2 ha3 ⟨by norm_num, le_rfl⟩ ha5 ha6
    exact lagrangeF56_ge_of_y4_lo ha1 ha2 ha3 (by norm_num) ha4 ⟨by linarith, ha5.2⟩ ⟨by linarith, ha6.2⟩ hD0 haD
      (ph_lagNum1_pos ha1 ha2 ha3 ⟨by norm_num, le_rfl⟩ ⟨by linarith, ha5.2⟩ ⟨by linarith, ha6.2⟩) hF0 (by norm_num)
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 hD h23
  · rw [lagrangeF56_swap23]
    have hD' : 0 ≤ deltaY y1 y3 y2 y4 y6 y5 := by
      have : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
      linarith
    exact hmain y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 hD' h32

theorem ph_1BQCut_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  rcases le_or_gt y5 (63 / 25) with hy5_lo | hy5_hi
  · exact ph_1BQCut_sp_ge h1 h2 h3 h4 ⟨h5.1, hy5_lo⟩ h6 hD
  · exact ph_1BQCut_pp_ge h1 h2 h3 h4 ⟨hy5_hi.le, h5.2⟩ h6 hD

theorem ph_1BQCut_sym_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 2 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (267 / 2000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  rw [← lagrangeF56_swap23]
  have hD' : 0 ≤ deltaY y1 y3 y2 y4 y6 y5 := by
    have : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    linarith
  exact ph_1BQCut_ge h1 h3 h2 h4 h6 h5 hD'

end Kepler.Text.Local.PentHexDirect
