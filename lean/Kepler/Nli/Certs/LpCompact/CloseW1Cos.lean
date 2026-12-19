/-
Kepler.Nli.LpCompact.CloseW1Cos — Wave W1 CosElim LP NLI Closures (all 23 theorems).

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
module

public import Kepler.LP.StaticBridge.LpIneqProps
public import Kepler.Nli.Certs.LpCompact.CloseW1Helpers
public import Kepler.Nli.Certs.LpCompact.W1.CosElimFastSound
public import Kepler.Nli.Engines.LpCompact.AnalyticLpSound
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_1085358243_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_1085358243_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_1085358243_cos_elim_S2
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_1085358243_cos_elim_S3
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_1085358243_cos_elim_S4
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_2763799127_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_2763799127_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_2763799127_cos_elim_S2
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_3318775219_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_3318775219_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_3318775219_cos_elim_S2
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_3318775219_cos_elim_S3
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_9995621667_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_9995621667_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_4750199435_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_4750199435_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_4750199435_cos_elim_S2
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_3020140039_cos_elim
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_7291663656_cos_elim
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_5943578801_cos_elim
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_5756588587_cos_elim
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_9229542852_cos_elim
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_9922699028_cos_elim
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_5835568093_cos_elim

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_055 lpIneqStatement_012 lpIneqStatement_074 lpIneqStatement_043 lpIneqStatement_077 lpIneqStatement_026 lpIneqStatement_024 lpIneqStatement_038 lpIneqStatement_064 lpIneqStatement_079 lpIneqStatement_022 lpIneqStatement_011 lpIneqStatement_018 lpIneqStatement_054 lpIneqStatement_073 lpIneqStatement_028 lpIneqStatement_032)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W1
open scoped BigOperators

set_option autoImplicit false

theorem lpW1_1085358243 : lpIneqStatement_055 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → (1124806437627 / 500000000000 : ℝ) + (y1 * (2 / 5 : ℝ) + y2 * -(6211 / 12500 : ℝ) + y3 * -(6211 / 12500 : ℝ) + y4 * (1 : ℝ) + y5 * -(6211 / 12500 : ℝ) + y6 * -(6211 / 12500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.4 : ℝ) = (2 / 5 : ℝ) := (by norm_num); have hfl1 : (0.49688 : ℝ) = (6211 / 12500 : ℝ) := (by norm_num); have hfl2 : (1.903 : ℝ) = (1903 / 1000 : ℝ) := (by norm_num); have hfl3 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl4 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl5 : (3.0 : ℝ) = (3 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ) := ⟨le_trans lo5_le_sqrt8 hy4.1, hy4.2⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (1124806437627 / 500000000000 : ℝ) + (y1 * (2 / 5 : ℝ) + y2 * -(6211 / 12500 : ℝ) + y3 * -(6211 / 12500 : ℝ) + y4 * (1 : ℝ) + y5 * -(6211 / 12500 : ℝ) + y6 * -(6211 / 12500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((1414213562373 / 500000000000 : ℝ) ≤ a4 ∧ a4 ≤ (3 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (1124806437627 / 500000000000 : ℝ) + (a1 * (2 / 5 : ℝ) + a2 * -(6211 / 12500 : ℝ) + a3 * -(6211 / 12500 : ℝ) + a4 * (1 : ℝ) + a5 * -(6211 / 12500 : ℝ) + a6 * -(6211 / 12500 : ℝ)) < dihY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h6 h5 h4 h3 h2; rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    have hs8l := lo5_le_sqrt8; have hs8h := sqrt8_le_hi; linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(1124806437627 : Int), 499999999999⟩ : ℝ) = (1124806437627 / 500000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hc1_c : (qrToQ ⟨(2 : Int), 4⟩ : ℝ) = (2 / 5 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hcW_c : (qrToQ ⟨(-6211 : Int), 12499⟩ : ℝ) = -(6211 / 12500 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(3 : Int), 19999999⟩ : ℝ) = (3 / 20000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimSymFastAdapter false ⟨(1124806437627 : Int), 499999999999⟩ ⟨(2 : Int), 4⟩ ⟨(-6211 : Int), 12499⟩ ⟨(3 : Int), 19999999⟩] none [(1, 2), (1, 4), (1, 5)] b t → (tBox b).mem x → 0 < cosElimSymFastTarget false (1124806437627 / 500000000000 : ℝ) (2 / 5 : ℝ) (-(6211 / 12500 : ℝ)) (3 / 20000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElimSymFast_pos_of_treeOK false ⟨(1124806437627 : Int), 499999999999⟩ ⟨(2 : Int), 4⟩ ⟨(-6211 : Int), 12499⟩ ⟨(3 : Int), 19999999⟩ b [(1, 2), (1, 4), (1, 5)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hsp0; exact hsp1; exact hsp2); rwa [hLc_c, hc1_c, hcW_c, hRm_c] at hp
  have hpos : 0 < cosElimSymFastTarget false (1124806437627 / 500000000000 : ℝ) (2 / 5 : ℝ) (-(6211 / 12500 : ℝ)) (3 / 20000000 : ℝ) x := by
    by_cases hc_0_992 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_452 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_4_720 : y5 ≤ (113 / 50 : ℝ)
        · by_cases hc_2_761 : y3 ≤ (113 / 50 : ℝ)
          · exact hrun box_nliLp_1085358243_cos_elim_s0 tree_nliLp_1085358243_cos_elim_s0 (lpCert cert_nliLp_1085358243_cos_elim_s0) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_1085358243_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_992⟩; exact ⟨hb2.1, hc_1_452⟩; exact ⟨hb3.1, hc_2_761⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hc_4_720⟩; exact ⟨hb6.1, hb6.2⟩
          · exact hrun box_nliLp_1085358243_cos_elim_s1 tree_nliLp_1085358243_cos_elim_s1 (lpCert cert_nliLp_1085358243_cos_elim_s1) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_1085358243_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_992⟩; exact ⟨hb2.1, hc_1_452⟩; exact ⟨le_of_not_ge hc_2_761, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hc_4_720⟩; exact ⟨hb6.1, hb6.2⟩
        · exact hrun box_nliLp_1085358243_cos_elim_s2 tree_nliLp_1085358243_cos_elim_s2 (lpCert cert_nliLp_1085358243_cos_elim_s2) fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_1085358243_cos_elim_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_992⟩; exact ⟨hb2.1, hc_1_452⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨le_of_not_ge hc_4_720, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_1085358243_cos_elim_s3 tree_nliLp_1085358243_cos_elim_s3 (lpCert cert_nliLp_1085358243_cos_elim_s3) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_1085358243_cos_elim_s3, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_992⟩; exact ⟨le_of_not_ge hc_1_452, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_1085358243_cos_elim_s4 tree_nliLp_1085358243_cos_elim_s4 (lpCert cert_nliLp_1085358243_cos_elim_s4) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_1085358243_cos_elim_s4, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_992, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hrem_ok : |(1124806437627 / 500000000000 : ℝ) + (2 / 5 : ℝ) * y1 + -(6211 / 12500 : ℝ) * (y2 + y3 + y5 + y6) + y4 - Real.pi / 2| ^ 9 / 362880 ≤ (3 / 20000000 : ℝ) := by
    have habs : |(1124806437627 / 500000000000 : ℝ) + (2 / 5 : ℝ) * y1 + -(6211 / 12500 : ℝ) * (y2 + y3 + y5 + y6) + y4 - Real.pi / 2| ≤ (18 / 25 : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hp := pow_le_pow_left₀ (abs_nonneg _) habs 9
    norm_num at hp ⊢; linarith
  have hres := dihY_gt_of_cosElimSymFast (deg5 := false)
    (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
    (L := (1124806437627 / 500000000000 : ℝ) + (2 / 5 : ℝ) * y1 + -(6211 / 12500 : ℝ) * (y2 + y3 + y5 + y6) + y4)
    (rem := (3 / 20000000 : ℝ))
    (by linarith)
    (deltaY_pos_252_30_4 hb1 hb2 hb3 ⟨by linarith, hb4.2⟩ hb5 hb6)
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (by linarith) (by linarith) hrem_ok (by simpa [cosElimSymFastTarget, x, vec6] using hpos)
  linarith

theorem lpW1_2763799127 : lpIneqStatement_012 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0076 : ℝ) = (19 / 2500 : ℝ) := (by norm_num); have hfl1 : (0.0753922 : ℝ) = (376961 / 5000000 : ℝ) := (by norm_num); have hfl2 : (0.246082 : ℝ) = (123041 / 500000 : ℝ) := (by norm_num); have hfl3 : (0.252307 : ℝ) = (252307 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.419124 : ℝ) = (104781 / 250000 : ℝ) := (by norm_num); have hfl5 : (0.5 : ℝ) = (1 / 2 : ℝ) := (by norm_num); have hfl6 : (0.788717 : ℝ) = (788717 / 1000000 : ℝ) := (by norm_num); have hfl7 : (0.956317 : ℝ) = (956317 / 1000000 : ℝ) := (by norm_num); have hfl8 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl9 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl10 : (2.82843 : ℝ) = (282843 / 100000 : ℝ) := (by norm_num); have hfl11 : (3.0 : ℝ) = (3 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ) := ⟨le_trans lo5_le_sqrt8 hy4.1, hy4.2⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(1228459 : Int), 2499999⟩ : ℝ) = (1228459 / 2500000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(3 : Int), 62499999999⟩ : ℝ) = (3 / 62500000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-104781 : Int), 249999⟩ ⟨(376961 : Int), 4999999⟩ ⟨(252307 : Int), 999999⟩ ⟨(-1 : Int), 1⟩ ⟨(123041 : Int), 499999⟩ ⟨(788717 : Int), 999999⟩ i) : ℝ)) = vec6 (-(104781 / 250000 : ℝ)) ((376961 / 5000000 : ℝ)) ((252307 / 1000000 : ℝ)) (-(1 / 2 : ℝ)) ((123041 / 500000 : ℝ)) ((788717 / 1000000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 2 true ⟨(1228459 : Int), 2499999⟩ (vec6 ⟨(-104781 : Int), 249999⟩ ⟨(376961 : Int), 4999999⟩ ⟨(252307 : Int), 999999⟩ ⟨(-1 : Int), 1⟩ ⟨(123041 : Int), 499999⟩ ⟨(788717 : Int), 999999⟩) ⟨(3 : Int), 62499999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 2 true (1228459 / 2500000 : ℝ) (vec6 (-(104781 / 250000 : ℝ)) ((376961 / 5000000 : ℝ)) ((252307 / 1000000 : ℝ)) (-(1 / 2 : ℝ)) ((123041 / 500000 : ℝ)) ((788717 / 1000000 : ℝ))) (3 / 62500000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 2 true ⟨(1228459 : Int), 2499999⟩ (vec6 ⟨(-104781 : Int), 249999⟩ ⟨(376961 : Int), 4999999⟩ ⟨(252307 : Int), 999999⟩ ⟨(-1 : Int), 1⟩ ⟨(123041 : Int), 499999⟩ ⟨(788717 : Int), 999999⟩) ⟨(3 : Int), 62499999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 2 true (1228459 / 2500000 : ℝ) (vec6 (-(104781 / 250000 : ℝ)) ((376961 / 5000000 : ℝ)) ((252307 / 1000000 : ℝ)) (-(1 / 2 : ℝ)) ((123041 / 500000 : ℝ)) ((788717 / 1000000 : ℝ))) (3 / 62500000000 : ℝ) x := by
    by_cases hc_2_527 : y3 ≤ (113 / 50 : ℝ)
    · by_cases hc_0_181 : y1 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_2763799127_cos_elim_s0 tree_nliLp_2763799127_cos_elim_s0 cert_nliLp_2763799127_cos_elim_s0 fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_2763799127_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_181⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hc_2_527⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · have hp := cosElim_pos_of_treeOK 2 true ⟨(1228459 : Int), 2499999⟩ (vec6 ⟨(-104781 : Int), 249999⟩ ⟨(376961 : Int), 4999999⟩ ⟨(252307 : Int), 999999⟩ ⟨(-1 : Int), 1⟩ ⟨(123041 : Int), 499999⟩ ⟨(788717 : Int), 999999⟩) ⟨(3 : Int), 62499999999⟩ none box_nliLp_2763799127_cos_elim_s1 [] tree_nliLp_2763799127_cos_elim_s1 (lpCert cert_nliLp_2763799127_cos_elim_s1) x (fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_2763799127_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_181, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hc_2_527⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩) (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
    · have hp := cosElim_pos_of_treeOK 2 true ⟨(1228459 : Int), 2499999⟩ (vec6 ⟨(-104781 : Int), 249999⟩ ⟨(376961 : Int), 4999999⟩ ⟨(252307 : Int), 999999⟩ ⟨(-1 : Int), 1⟩ ⟨(123041 : Int), 499999⟩ ⟨(788717 : Int), 999999⟩) ⟨(3 : Int), 62499999999⟩ none box_nliLp_2763799127_cos_elim_s2 [] tree_nliLp_2763799127_cos_elim_s2 (lpCert cert_nliLp_2763799127_cos_elim_s2) x (fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_2763799127_cos_elim_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨le_of_not_ge hc_2_527, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩) (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hres := dihSlot_of_cosElim_box (M_up := (9107 / 10000 : ℝ)) 2 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [↓reduceIte, vec6, Fin.val_two] at hres; linarith

theorem lpW1_3318775219 : lpIneqStatement_074 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → (29853 / 12500 : ℝ) + (y1 * (63 / 200 : ℝ) + y2 * -(207 / 500 : ℝ) + y3 * -(207 / 500 : ℝ) + y4 * (763 / 1000 : ℝ) + y5 * -(207 / 500 : ℝ) + y6 * -(207 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.315 : ℝ) = (63 / 200 : ℝ) := (by norm_num); have hfl2 : (0.414 : ℝ) = (207 / 500 : ℝ) := (by norm_num); have hfl3 : (0.763 : ℝ) = (763 / 1000 : ℝ) := (by norm_num); have hfl4 : (1.629 : ℝ) = (1629 / 1000 : ℝ) := (by norm_num); have hfl5 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl6 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl7 : (8.0 : ℝ) = (8 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (29853 / 12500 : ℝ) + (y1 * (63 / 200 : ℝ) + y2 * -(207 / 500 : ℝ) + y3 * -(207 / 500 : ℝ) + y4 * (763 / 1000 : ℝ) + y5 * -(207 / 500 : ℝ) + y6 * -(207 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ a4 ∧ a4 ≤ (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (29853 / 12500 : ℝ) + (a1 * (63 / 200 : ℝ) + a2 * -(207 / 500 : ℝ) + a3 * -(207 / 500 : ℝ) + a4 * (763 / 1000 : ℝ) + a5 * -(207 / 500 : ℝ) + a6 * -(207 / 500 : ℝ)) < dihY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h6 h5 h4 h3 h2; rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(29853 : Int), 12499⟩ : ℝ) = (29853 / 12500 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 99999999999⟩ : ℝ) = (1 / 100000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(63 : Int), 199⟩ ⟨(-207 : Int), 499⟩ ⟨(-207 : Int), 499⟩ ⟨(763 : Int), 999⟩ ⟨(-207 : Int), 499⟩ ⟨(-207 : Int), 499⟩ i) : ℝ)) = vec6 ((63 / 200 : ℝ)) (-(207 / 500 : ℝ)) (-(207 / 500 : ℝ)) ((763 / 1000 : ℝ)) (-(207 / 500 : ℝ)) (-(207 / 500 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 false ⟨(29853 : Int), 12499⟩ (vec6 ⟨(63 : Int), 199⟩ ⟨(-207 : Int), 499⟩ ⟨(-207 : Int), 499⟩ ⟨(763 : Int), 999⟩ ⟨(-207 : Int), 499⟩ ⟨(-207 : Int), 499⟩) ⟨(1 : Int), 99999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t = true → (tBox b).mem x → 0 < cosElimTarget 0 false (29853 / 12500 : ℝ) (vec6 ((63 / 200 : ℝ)) (-(207 / 500 : ℝ)) (-(207 / 500 : ℝ)) ((763 / 1000 : ℝ)) (-(207 / 500 : ℝ)) (-(207 / 500 : ℝ))) (1 / 100000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 false ⟨(29853 : Int), 12499⟩ (vec6 ⟨(63 : Int), 199⟩ ⟨(-207 : Int), 499⟩ ⟨(-207 : Int), 499⟩ ⟨(763 : Int), 999⟩ ⟨(-207 : Int), 499⟩ ⟨(-207 : Int), 499⟩) ⟨(1 : Int), 99999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hsp0; exact hsp1; exact hsp2) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (29853 / 12500 : ℝ) (vec6 ((63 / 200 : ℝ)) (-(207 / 500 : ℝ)) (-(207 / 500 : ℝ)) ((763 / 1000 : ℝ)) (-(207 / 500 : ℝ)) (-(207 / 500 : ℝ))) (1 / 100000000000 : ℝ) x := by
    by_cases hc_0_992 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_452 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_4_720 : y5 ≤ (113 / 50 : ℝ)
        · exact hrun box_nliLp_3318775219_cos_elim_s0 tree_nliLp_3318775219_cos_elim_s0 cert_nliLp_3318775219_cos_elim_s0 fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_3318775219_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_992⟩; exact ⟨hb2.1, hc_1_452⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hc_4_720⟩; exact ⟨hb6.1, hb6.2⟩
        · exact hrun box_nliLp_3318775219_cos_elim_s1 tree_nliLp_3318775219_cos_elim_s1 cert_nliLp_3318775219_cos_elim_s1 fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_3318775219_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_992⟩; exact ⟨hb2.1, hc_1_452⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨le_of_not_ge hc_4_720, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_3318775219_cos_elim_s2 tree_nliLp_3318775219_cos_elim_s2 cert_nliLp_3318775219_cos_elim_s2 fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_3318775219_cos_elim_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_992⟩; exact ⟨le_of_not_ge hc_1_452, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_3318775219_cos_elim_s3 tree_nliLp_3318775219_cos_elim_s3 cert_nliLp_3318775219_cos_elim_s3 fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_3318775219_cos_elim_s3, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_992, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (803 / 1000 : ℝ)) 0 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero] at hres; linarith

theorem lpW1_9995621667 : lpIneqStatement_077 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → (2817 / 500 : ℝ) + (y1 * (27 / 50 : ℝ) + y2 * -(289 / 500 : ℝ) + y3 * -(289 / 500 : ℝ) + y4 * (0 : ℝ) + y5 * -(289 / 500 : ℝ) + y6 * -(289 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.54 : ℝ) = (27 / 50 : ℝ) := (by norm_num); have hfl2 : (0.578 : ℝ) = (289 / 500 : ℝ) := (by norm_num); have hfl3 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl4 : (2.09 : ℝ) = (209 / 100 : ℝ) := (by norm_num); have hfl5 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl6 : (3.0 : ℝ) = (3 : ℝ) := (by norm_num); have hfl7 : (8.0 : ℝ) = (8 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (2817 / 500 : ℝ) + (y1 * (27 / 50 : ℝ) + y2 * -(289 / 500 : ℝ) + y3 * -(289 / 500 : ℝ) + y4 * (0 : ℝ) + y5 * -(289 / 500 : ℝ) + y6 * -(289 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((3 : ℝ) ≤ a4 ∧ a4 ≤ (3 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (2817 / 500 : ℝ) + (a1 * (27 / 50 : ℝ) + a2 * -(289 / 500 : ℝ) + a3 * -(289 / 500 : ℝ) + a4 * (0 : ℝ) + a5 * -(289 / 500 : ℝ) + a6 * -(289 / 500 : ℝ)) < dihY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h6 h5 h4 h3 h2; rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(2817 : Int), 499⟩ : ℝ) = (2817 / 500 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(9 : Int), 999999999999⟩ : ℝ) = (9 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(27 : Int), 49⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 : Int), 499⟩ i) : ℝ)) = vec6 ((27 / 50 : ℝ)) (-(289 / 500 : ℝ)) (-(289 / 500 : ℝ)) ((0 : ℝ)) (-(289 / 500 : ℝ)) (-(289 / 500 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 false ⟨(2817 : Int), 499⟩ (vec6 ⟨(27 : Int), 49⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 : Int), 499⟩) ⟨(9 : Int), 999999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t = true → (tBox b).mem x → 0 < cosElimTarget 0 false (2817 / 500 : ℝ) (vec6 ((27 / 50 : ℝ)) (-(289 / 500 : ℝ)) (-(289 / 500 : ℝ)) ((0 : ℝ)) (-(289 / 500 : ℝ)) (-(289 / 500 : ℝ))) (9 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 false ⟨(2817 : Int), 499⟩ (vec6 ⟨(27 : Int), 49⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-289 : Int), 499⟩ ⟨(-289 : Int), 499⟩) ⟨(9 : Int), 999999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hsp0; exact hsp1; exact hsp2) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (2817 / 500 : ℝ) (vec6 ((27 / 50 : ℝ)) (-(289 / 500 : ℝ)) (-(289 / 500 : ℝ)) ((0 : ℝ)) (-(289 / 500 : ℝ)) (-(289 / 500 : ℝ))) (9 / 1000000000000 : ℝ) x := by
    by_cases hc_0_992 : y1 ≤ (113 / 50 : ℝ)
    · exact hrun box_nliLp_9995621667_cos_elim_s0 tree_nliLp_9995621667_cos_elim_s0 cert_nliLp_9995621667_cos_elim_s0 fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_9995621667_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_992⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_9995621667_cos_elim_s1 tree_nliLp_9995621667_cos_elim_s1 cert_nliLp_9995621667_cos_elim_s1 fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_9995621667_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_992, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (8001 / 10000 : ℝ)) 0 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero] at hres; linarith

theorem lpW1_4750199435 : lpIneqStatement_026 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0031 : ℝ) = (31 / 10000 : ℝ) := (by norm_num); have hfl1 : (0.036457 : ℝ) = (36457 / 1000000 : ℝ) := (by norm_num); have hfl2 : (0.112679 : ℝ) = (112679 / 1000000 : ℝ) := (by norm_num); have hfl3 : (0.288794 : ℝ) = (144397 / 500000 : ℝ) := (by norm_num); have hfl4 : (0.292829 : ℝ) = (292829 / 1000000 : ℝ) := (by norm_num); have hfl5 : (0.348796 : ℝ) = (87199 / 250000 : ℝ) := (by norm_num); have hfl6 : (0.762602 : ℝ) = (381301 / 500000 : ℝ) := (by norm_num); have hfl7 : (1.08346 : ℝ) = (54173 / 50000 : ℝ) := (by norm_num); have hfl8 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl9 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(3497599 : Int), 12499999⟩ : ℝ) = (3497599 / 12500000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 199999999999⟩ : ℝ) = (1 / 200000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-144397 : Int), 499999⟩ ⟨(292829 : Int), 999999⟩ ⟨(-36457 : Int), 999999⟩ ⟨(-87199 : Int), 249999⟩ ⟨(381301 : Int), 499999⟩ ⟨(112679 : Int), 999999⟩ i) : ℝ)) = vec6 (-(144397 / 500000 : ℝ)) ((292829 / 1000000 : ℝ)) (-(36457 / 1000000 : ℝ)) (-(87199 / 250000 : ℝ)) ((381301 / 500000 : ℝ)) ((112679 / 1000000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 true ⟨(3497599 : Int), 12499999⟩ (vec6 ⟨(-144397 : Int), 499999⟩ ⟨(292829 : Int), 999999⟩ ⟨(-36457 : Int), 999999⟩ ⟨(-87199 : Int), 249999⟩ ⟨(381301 : Int), 499999⟩ ⟨(112679 : Int), 999999⟩) ⟨(1 : Int), 199999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 true (3497599 / 12500000 : ℝ) (vec6 (-(144397 / 500000 : ℝ)) ((292829 / 1000000 : ℝ)) (-(36457 / 1000000 : ℝ)) (-(87199 / 250000 : ℝ)) ((381301 / 500000 : ℝ)) ((112679 / 1000000 : ℝ))) (1 / 200000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 true ⟨(3497599 : Int), 12499999⟩ (vec6 ⟨(-144397 : Int), 499999⟩ ⟨(292829 : Int), 999999⟩ ⟨(-36457 : Int), 999999⟩ ⟨(-87199 : Int), 249999⟩ ⟨(381301 : Int), 499999⟩ ⟨(112679 : Int), 999999⟩) ⟨(1 : Int), 199999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 true (3497599 / 12500000 : ℝ) (vec6 (-(144397 / 500000 : ℝ)) ((292829 / 1000000 : ℝ)) (-(36457 / 1000000 : ℝ)) (-(87199 / 250000 : ℝ)) ((381301 / 500000 : ℝ)) ((112679 / 1000000 : ℝ))) (1 / 200000000000 : ℝ) x := by
    by_cases hc_1_299 : y2 ≤ (113 / 50 : ℝ)
    · by_cases hc_5_147 : y6 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_4750199435_cos_elim_s0 tree_nliLp_4750199435_cos_elim_s0 cert_nliLp_4750199435_cos_elim_s0 fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_4750199435_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hc_1_299⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hc_5_147⟩
      · exact hrun box_nliLp_4750199435_cos_elim_s1 tree_nliLp_4750199435_cos_elim_s1 cert_nliLp_4750199435_cos_elim_s1 fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_4750199435_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hc_1_299⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨le_of_not_ge hc_5_147, hb6.2⟩
    · exact hrun box_nliLp_4750199435_cos_elim_s2 tree_nliLp_4750199435_cos_elim_s2 cert_nliLp_4750199435_cos_elim_s2 fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_4750199435_cos_elim_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨le_of_not_ge hc_1_299, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (761 / 1000 : ℝ)) 1 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [↓reduceIte, vec6, Fin.val_one] at hres; linarith

theorem lpW1_3020140039 : lpIneqStatement_079 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → (843 / 200 : ℝ) + (y1 * (63 / 200 : ℝ) + y2 * -(201 / 500 : ℝ) + y3 * -(201 / 500 : ℝ) + y4 * (0 : ℝ) + y5 * -(201 / 500 : ℝ) + y6 * -(201 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.315 : ℝ) = (63 / 200 : ℝ) := (by norm_num); have hfl2 : (0.402 : ℝ) = (201 / 500 : ℝ) := (by norm_num); have hfl3 : (1.629 : ℝ) = (1629 / 1000 : ℝ) := (by norm_num); have hfl4 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl5 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl6 : (8.0 : ℝ) = (8 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (843 / 200 : ℝ) + (y1 * (63 / 200 : ℝ) + y2 * -(201 / 500 : ℝ) + y3 * -(201 / 500 : ℝ) + y4 * (0 : ℝ) + y5 * -(201 / 500 : ℝ) + y6 * -(201 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ a4 ∧ a4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (843 / 200 : ℝ) + (a1 * (63 / 200 : ℝ) + a2 * -(201 / 500 : ℝ) + a3 * -(201 / 500 : ℝ) + a4 * (0 : ℝ) + a5 * -(201 / 500 : ℝ) + a6 * -(201 / 500 : ℝ)) < dihY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h6 h5 h4 h3 h2; rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(843 : Int), 199⟩ : ℝ) = (843 / 200 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(7 : Int), 999999999999⟩ : ℝ) = (7 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(63 : Int), 199⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 : Int), 499⟩ i) : ℝ)) = vec6 ((63 / 200 : ℝ)) (-(201 / 500 : ℝ)) (-(201 / 500 : ℝ)) ((0 : ℝ)) (-(201 / 500 : ℝ)) (-(201 / 500 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 false ⟨(843 : Int), 199⟩ (vec6 ⟨(63 : Int), 199⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 : Int), 499⟩) ⟨(7 : Int), 999999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t = true → (tBox b).mem x → 0 < cosElimTarget 0 false (843 / 200 : ℝ) (vec6 ((63 / 200 : ℝ)) (-(201 / 500 : ℝ)) (-(201 / 500 : ℝ)) ((0 : ℝ)) (-(201 / 500 : ℝ)) (-(201 / 500 : ℝ))) (7 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 false ⟨(843 : Int), 199⟩ (vec6 ⟨(63 : Int), 199⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-201 : Int), 499⟩ ⟨(-201 : Int), 499⟩) ⟨(7 : Int), 999999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hsp0; exact hsp1; exact hsp2) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (843 / 200 : ℝ) (vec6 ((63 / 200 : ℝ)) (-(201 / 500 : ℝ)) (-(201 / 500 : ℝ)) ((0 : ℝ)) (-(201 / 500 : ℝ)) (-(201 / 500 : ℝ))) (7 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_3020140039_cos_elim tree_nliLp_3020140039_cos_elim cert_nliLp_3020140039_cos_elim fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_3020140039_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (389 / 500 : ℝ)) 0 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero] at hres; linarith

theorem lpW1_7291663656 : lpIneqStatement_022 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0009 : ℝ) = (9 / 10000 : ℝ) := (by norm_num); have hfl1 : (0.100814 : ℝ) = (50407 / 500000 : ℝ) := (by norm_num); have hfl2 : (0.120003 : ℝ) = (120003 / 1000000 : ℝ) := (by norm_num); have hfl3 : (0.157745 : ℝ) = (31549 / 200000 : ℝ) := (by norm_num); have hfl4 : (0.302956 : ℝ) = (75739 / 250000 : ℝ) := (by norm_num); have hfl5 : (0.547359 : ℝ) = (547359 / 1000000 : ℝ) := (by norm_num); have hfl6 : (0.637397 : ℝ) = (637397 / 1000000 : ℝ) := (by norm_num); have hfl7 : (0.947391 : ℝ) = (947391 / 1000000 : ℝ) := (by norm_num); have hfl8 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl9 : (2.2 : ℝ) = (11 / 5 : ℝ) := (by norm_num); have hfl10 : (2.3 : ℝ) = (23 / 10 : ℝ) := (by norm_num); have hfl11 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl12 : (2.65 : ℝ) = (53 / 20 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11, hfl12] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(1417691 : Int), 624999⟩ : ℝ) = (1417691 / 625000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(451 : Int), 999999999999⟩ : ℝ) = (451 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-637397 : Int), 999999⟩ ⟨(120003 : Int), 999999⟩ ⟨(-50407 : Int), 499999⟩ ⟨(-75739 : Int), 249999⟩ ⟨(547359 : Int), 999999⟩ ⟨(-31549 : Int), 199999⟩ i) : ℝ)) = vec6 (-(637397 / 1000000 : ℝ)) ((120003 / 1000000 : ℝ)) (-(50407 / 500000 : ℝ)) (-(75739 / 250000 : ℝ)) ((547359 / 1000000 : ℝ)) (-(31549 / 200000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 false ⟨(1417691 : Int), 624999⟩ (vec6 ⟨(-637397 : Int), 999999⟩ ⟨(120003 : Int), 999999⟩ ⟨(-50407 : Int), 499999⟩ ⟨(-75739 : Int), 249999⟩ ⟨(547359 : Int), 999999⟩ ⟨(-31549 : Int), 199999⟩) ⟨(451 : Int), 999999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 false (1417691 / 625000 : ℝ) (vec6 (-(637397 / 1000000 : ℝ)) ((120003 / 1000000 : ℝ)) (-(50407 / 500000 : ℝ)) (-(75739 / 250000 : ℝ)) ((547359 / 1000000 : ℝ)) (-(31549 / 200000 : ℝ))) (451 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 false ⟨(1417691 : Int), 624999⟩ (vec6 ⟨(-637397 : Int), 999999⟩ ⟨(120003 : Int), 999999⟩ ⟨(-50407 : Int), 499999⟩ ⟨(-75739 : Int), 249999⟩ ⟨(547359 : Int), 999999⟩ ⟨(-31549 : Int), 199999⟩) ⟨(451 : Int), 999999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (1417691 / 625000 : ℝ) (vec6 (-(637397 / 1000000 : ℝ)) ((120003 / 1000000 : ℝ)) (-(50407 / 500000 : ℝ)) (-(75739 / 250000 : ℝ)) ((547359 / 1000000 : ℝ)) (-(31549 / 200000 : ℝ))) (451 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_7291663656_cos_elim tree_nliLp_7291663656_cos_elim cert_nliLp_7291663656_cos_elim fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_7291663656_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (433 / 400 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith

theorem lpW1_5943578801 : lpIneqStatement_011 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0047 : ℝ) = (47 / 10000 : ℝ) := (by norm_num); have hfl1 : (0.0521775 : ℝ) = (20871 / 400000 : ℝ) := (by norm_num); have hfl2 : (0.0771734 : ℝ) = (385867 / 5000000 : ℝ) := (by norm_num); have hfl3 : (0.140759 : ℝ) = (140759 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.591328 : ℝ) = (18479 / 31250 : ℝ) := (by norm_num); have hfl5 : (0.636113 : ℝ) = (636113 / 1000000 : ℝ) := (by norm_num); have hfl6 : (0.936544 : ℝ) = (29267 / 31250 : ℝ) := (by norm_num); have hfl7 : (1.29068 : ℝ) = (32267 / 25000 : ℝ) := (by norm_num); have hfl8 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl9 : (2.1 : ℝ) = (21 / 10 : ℝ) := (by norm_num); have hfl10 : (2.3 : ℝ) = (23 / 10 : ℝ) := (by norm_num); have hfl11 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl12 : (2.82843 : ℝ) = (282843 / 100000 : ℝ) := (by norm_num); have hfl13 : (3.0 : ℝ) = (3 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11, hfl12, hfl13] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ) := ⟨le_trans lo5_le_sqrt8 hy4.1, hy4.2⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(5834960253 : Int), 1249999999⟩ : ℝ) = (5834960253 / 1250000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(21 : Int), 7999999999⟩ : ℝ) = (21 / 8000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-636113 : Int), 999999⟩ ⟨(140759 : Int), 999999⟩ ⟨(-385867 : Int), 4999999⟩ ⟨(-32267 : Int), 24999⟩ ⟨(18479 : Int), 31249⟩ ⟨(-20871 : Int), 399999⟩ i) : ℝ)) = vec6 (-(636113 / 1000000 : ℝ)) ((140759 / 1000000 : ℝ)) (-(385867 / 5000000 : ℝ)) (-(32267 / 25000 : ℝ)) ((18479 / 31250 : ℝ)) (-(20871 / 400000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 false ⟨(5834960253 : Int), 1249999999⟩ (vec6 ⟨(-636113 : Int), 999999⟩ ⟨(140759 : Int), 999999⟩ ⟨(-385867 : Int), 4999999⟩ ⟨(-32267 : Int), 24999⟩ ⟨(18479 : Int), 31249⟩ ⟨(-20871 : Int), 399999⟩) ⟨(21 : Int), 7999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 false (5834960253 / 1250000000 : ℝ) (vec6 (-(636113 / 1000000 : ℝ)) ((140759 / 1000000 : ℝ)) (-(385867 / 5000000 : ℝ)) (-(32267 / 25000 : ℝ)) ((18479 / 31250 : ℝ)) (-(20871 / 400000 : ℝ))) (21 / 8000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 false ⟨(5834960253 : Int), 1249999999⟩ (vec6 ⟨(-636113 : Int), 999999⟩ ⟨(140759 : Int), 999999⟩ ⟨(-385867 : Int), 4999999⟩ ⟨(-32267 : Int), 24999⟩ ⟨(18479 : Int), 31249⟩ ⟨(-20871 : Int), 399999⟩) ⟨(21 : Int), 7999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (5834960253 / 1250000000 : ℝ) (vec6 (-(636113 / 1000000 : ℝ)) ((140759 / 1000000 : ℝ)) (-(385867 / 5000000 : ℝ)) (-(32267 / 25000 : ℝ)) ((18479 / 31250 : ℝ)) (-(20871 / 400000 : ℝ))) (21 / 8000000000 : ℝ) x := by
    exact hrun box_nliLp_5943578801_cos_elim tree_nliLp_5943578801_cos_elim (lpCert cert_nliLp_5943578801_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_5943578801_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (12397 / 10000 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith

theorem lpW1_5756588587 : lpIneqStatement_018 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0025 : ℝ) = (1 / 400 : ℝ) := (by norm_num); have hfl1 : (0.196313 : ℝ) = (196313 / 1000000 : ℝ) := (by norm_num); have hfl2 : (0.208935 : ℝ) = (41787 / 200000 : ℝ) := (by norm_num); have hfl3 : (0.218063 : ℝ) = (218063 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.296776 : ℝ) = (37097 / 125000 : ℝ) := (by norm_num); have hfl5 : (0.360575 : ℝ) = (14423 / 40000 : ℝ) := (by norm_num); have hfl6 : (0.652861 : ℝ) = (652861 / 1000000 : ℝ) := (by norm_num); have hfl7 : (1.16613 : ℝ) = (116613 / 100000 : ℝ) := (by norm_num); have hfl8 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl9 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl10 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (9 / 4 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(6694543 : Int), 3999999⟩ : ℝ) = (6694543 / 4000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 499999999999⟩ : ℝ) = (1 / 500000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-37097 : Int), 124999⟩ ⟨(41787 : Int), 199999⟩ ⟨(-196313 : Int), 999999⟩ ⟨(-14423 : Int), 39999⟩ ⟨(652861 : Int), 999999⟩ ⟨(-218063 : Int), 999999⟩ i) : ℝ)) = vec6 (-(37097 / 125000 : ℝ)) ((41787 / 200000 : ℝ)) (-(196313 / 1000000 : ℝ)) (-(14423 / 40000 : ℝ)) ((652861 / 1000000 : ℝ)) (-(218063 / 1000000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 false ⟨(6694543 : Int), 3999999⟩ (vec6 ⟨(-37097 : Int), 124999⟩ ⟨(41787 : Int), 199999⟩ ⟨(-196313 : Int), 999999⟩ ⟨(-14423 : Int), 39999⟩ ⟨(652861 : Int), 999999⟩ ⟨(-218063 : Int), 999999⟩) ⟨(1 : Int), 499999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 false (6694543 / 4000000 : ℝ) (vec6 (-(37097 / 125000 : ℝ)) ((41787 / 200000 : ℝ)) (-(196313 / 1000000 : ℝ)) (-(14423 / 40000 : ℝ)) ((652861 / 1000000 : ℝ)) (-(218063 / 1000000 : ℝ))) (1 / 500000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 false ⟨(6694543 : Int), 3999999⟩ (vec6 ⟨(-37097 : Int), 124999⟩ ⟨(41787 : Int), 199999⟩ ⟨(-196313 : Int), 999999⟩ ⟨(-14423 : Int), 39999⟩ ⟨(652861 : Int), 999999⟩ ⟨(-218063 : Int), 999999⟩) ⟨(1 : Int), 499999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (6694543 / 4000000 : ℝ) (vec6 (-(37097 / 125000 : ℝ)) ((41787 / 200000 : ℝ)) (-(196313 / 1000000 : ℝ)) (-(14423 / 40000 : ℝ)) ((652861 / 1000000 : ℝ)) (-(218063 / 1000000 : ℝ))) (1 / 500000000000 : ℝ) x := by
    exact hrun box_nliLp_5756588587_cos_elim tree_nliLp_5756588587_cos_elim cert_nliLp_5756588587_cos_elim fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_5756588587_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (7067 / 10000 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith

theorem lpW1_9229542852 : lpIneqStatement_054 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (9 / 4 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (9 / 4 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (9 / 4 : ℝ)) → y2 ≤ y3 → (8029 / 5000 : ℝ) + (y1 * (2357 / 10000 : ℝ) + y2 * -(2493 / 10000 : ℝ) + y3 * -(2493 / 10000 : ℝ) + y4 * (341 / 500 : ℝ) + y5 * -(607 / 2000 : ℝ) + y6 * -(607 / 2000 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.2357 : ℝ) = (2357 / 10000 : ℝ) := (by norm_num); have hfl2 : (0.2493 : ℝ) = (2493 / 10000 : ℝ) := (by norm_num); have hfl3 : (0.3035 : ℝ) = (607 / 2000 : ℝ) := (by norm_num); have hfl4 : (0.682 : ℝ) = (341 / 500 : ℝ) := (by norm_num); have hfl5 : (1.230 : ℝ) = (123 / 100 : ℝ) := (by norm_num); have hfl6 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl7 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl8 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl9 : (4.0 : ℝ) = (4 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (9 / 4 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (9 / 4 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (9 / 4 : ℝ) := hy6
    have hcmp : (8029 / 5000 : ℝ) + (y1 * (2357 / 10000 : ℝ) + y2 * -(2493 / 10000 : ℝ) + y3 * -(2493 / 10000 : ℝ) + y4 * (341 / 500 : ℝ) + y5 * -(607 / 2000 : ℝ) + y6 * -(607 / 2000 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 := by
      by_cases h23 : y2 ≤ y3
      · exact hcore y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 h23
      · have h := hcore y1 y3 y2 y4 y6 y5 hb1 hb3 hb2 hb4 hb6 hb5 (le_of_not_ge h23); rw [← dihY_sym_wing y1 y2 y3 y4 y5 y6] at h; linarith
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(8029 : Int), 4999⟩ : ℝ) = (8029 / 5000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(2357 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(341 : Int), 499⟩ ⟨(-607 : Int), 1999⟩ ⟨(-607 : Int), 1999⟩ i) : ℝ)) = vec6 ((2357 / 10000 : ℝ)) (-(2493 / 10000 : ℝ)) (-(2493 / 10000 : ℝ)) ((341 / 500 : ℝ)) (-(607 / 2000 : ℝ)) (-(607 / 2000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 false ⟨(8029 : Int), 4999⟩ (vec6 ⟨(2357 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(341 : Int), 499⟩ ⟨(-607 : Int), 1999⟩ ⟨(-607 : Int), 1999⟩) ⟨(1 : Int), 999999999999⟩] none [(1, 2)] b t = true → (tBox b).mem x → 0 < cosElimTarget 0 false (8029 / 5000 : ℝ) (vec6 ((2357 / 10000 : ℝ)) (-(2493 / 10000 : ℝ)) (-(2493 / 10000 : ℝ)) ((341 / 500 : ℝ)) (-(607 / 2000 : ℝ)) (-(607 / 2000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 false ⟨(8029 : Int), 4999⟩ (vec6 ⟨(2357 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(-2493 : Int), 9999⟩ ⟨(341 : Int), 499⟩ ⟨(-607 : Int), 1999⟩ ⟨(-607 : Int), 1999⟩) ⟨(1 : Int), 999999999999⟩ none b [(1, 2)] t hchk x hmem (fun p hp => by simp at hp; subst hp; exact hsp0) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (8029 / 5000 : ℝ) (vec6 ((2357 / 10000 : ℝ)) (-(2493 / 10000 : ℝ)) (-(2493 / 10000 : ℝ)) ((341 / 500 : ℝ)) (-(607 / 2000 : ℝ)) (-(607 / 2000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_9229542852_cos_elim tree_nliLp_9229542852_cos_elim cert_nliLp_9229542852_cos_elim fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_9229542852_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (5823 / 10000 : ℝ)) 0 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero] at hres; linarith

theorem lpW1_9922699028 : lpIneqStatement_073 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → dihY y1 y2 y3 y4 y5 y6 < -(2231 / 6250 : ℝ) + (y1 * (91 / 125 : ℝ) + y2 * -(2213 / 10000 : ℝ) + y3 * -(2213 / 10000 : ℝ) + y4 * (913 / 1000 : ℝ) + y5 * -(2213 / 10000 : ℝ) + y6 * -(2213 / 10000 : ℝ)) by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.2213 : ℝ) = (2213 / 10000 : ℝ) := (by norm_num); have hfl2 : (0.728 : ℝ) = (91 / 125 : ℝ) := (by norm_num); have hfl3 : (0.913 : ℝ) = (913 / 1000 : ℝ) := (by norm_num); have hfl4 : (1.6294 : ℝ) = (8147 / 5000 : ℝ) := (by norm_num); have hfl5 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl6 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl7 : (8.0 : ℝ) = (8 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : dihY y1 y2 y3 y4 y5 y6 < -(2231 / 6250 : ℝ) + (y1 * (91 / 125 : ℝ) + y2 * -(2213 / 10000 : ℝ) + y3 * -(2213 / 10000 : ℝ) + y4 * (913 / 1000 : ℝ) + y5 * -(2213 / 10000 : ℝ) + y6 * -(2213 / 10000 : ℝ)) := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ a4 ∧ a4 ≤ (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → dihY a1 a2 a3 a4 a5 a6 < -(2231 / 6250 : ℝ) + (a1 * (91 / 125 : ℝ) + a2 * -(2213 / 10000 : ℝ) + a3 * -(2213 / 10000 : ℝ) + a4 * (913 / 1000 : ℝ) + a5 * -(2213 / 10000 : ℝ) + a6 * -(2213 / 10000 : ℝ)))
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h6 h5 h4 h3 h2; rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(-2231 : Int), 6249⟩ : ℝ) = -(2231 / 6250 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(3 : Int), 999999999999⟩ : ℝ) = (3 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(91 : Int), 124⟩ ⟨(-2213 : Int), 9999⟩ ⟨(-2213 : Int), 9999⟩ ⟨(913 : Int), 999⟩ ⟨(-2213 : Int), 9999⟩ ⟨(-2213 : Int), 9999⟩ i) : ℝ)) = vec6 ((91 / 125 : ℝ)) (-(2213 / 10000 : ℝ)) (-(2213 / 10000 : ℝ)) ((913 / 1000 : ℝ)) (-(2213 / 10000 : ℝ)) (-(2213 / 10000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 0 true ⟨(-2231 : Int), 6249⟩ (vec6 ⟨(91 : Int), 124⟩ ⟨(-2213 : Int), 9999⟩ ⟨(-2213 : Int), 9999⟩ ⟨(913 : Int), 999⟩ ⟨(-2213 : Int), 9999⟩ ⟨(-2213 : Int), 9999⟩) ⟨(3 : Int), 999999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t = true → (tBox b).mem x → 0 < cosElimTarget 0 true (-(2231 / 6250 : ℝ)) (vec6 ((91 / 125 : ℝ)) (-(2213 / 10000 : ℝ)) (-(2213 / 10000 : ℝ)) ((913 / 1000 : ℝ)) (-(2213 / 10000 : ℝ)) (-(2213 / 10000 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 0 true ⟨(-2231 : Int), 6249⟩ (vec6 ⟨(91 : Int), 124⟩ ⟨(-2213 : Int), 9999⟩ ⟨(-2213 : Int), 9999⟩ ⟨(913 : Int), 999⟩ ⟨(-2213 : Int), 9999⟩ ⟨(-2213 : Int), 9999⟩) ⟨(3 : Int), 999999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hsp0; exact hsp1; exact hsp2) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 true (-(2231 / 6250 : ℝ)) (vec6 ((91 / 125 : ℝ)) (-(2213 / 10000 : ℝ)) (-(2213 / 10000 : ℝ)) ((913 / 1000 : ℝ)) (-(2213 / 10000 : ℝ)) (-(2213 / 10000 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_9922699028_cos_elim tree_nliLp_9922699028_cos_elim cert_nliLp_9922699028_cos_elim fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_9922699028_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (1797 / 2500 : ℝ)) 0 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [↓reduceIte, vec6, Fin.val_zero] at hres; linarith

theorem lpW1_5835568093 : lpIneqStatement_028 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0402827 : ℝ) = (402827 / 10000000 : ℝ) := (by norm_num); have hfl1 : (0.212119 : ℝ) = (212119 / 1000000 : ℝ) := (by norm_num); have hfl2 : (0.266118 : ℝ) = (133059 / 500000 : ℝ) := (by norm_num); have hfl3 : (0.299046 : ℝ) = (149523 / 500000 : ℝ) := (by norm_num); have hfl4 : (0.404131 : ℝ) = (404131 / 1000000 : ℝ) := (by norm_num); have hfl5 : (0.643273 : ℝ) = (643273 / 1000000 : ℝ) := (by norm_num); have hfl6 : (1.0494 : ℝ) = (5247 / 5000 : ℝ) := (by norm_num); have hfl7 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl8 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl9 : (2.36 : ℝ) = (59 / 25 : ℝ) := (by norm_num); have hfl10 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (59 / 25 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (9 / 4 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(78901003 : Int), 49999999⟩ : ℝ) = (78901003 / 50000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(3 : Int), 999999999999⟩ : ℝ) = (3 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-404131 : Int), 999999⟩ ⟨(212119 : Int), 999999⟩ ⟨(-402827 : Int), 9999999⟩ ⟨(-149523 : Int), 499999⟩ ⟨(643273 : Int), 999999⟩ ⟨(-133059 : Int), 499999⟩ i) : ℝ)) = vec6 (-(404131 / 1000000 : ℝ)) ((212119 / 1000000 : ℝ)) (-(402827 / 10000000 : ℝ)) (-(149523 / 500000 : ℝ)) ((643273 / 1000000 : ℝ)) (-(133059 / 500000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), checkLpTreeAnalytic [.cosElim 1 false ⟨(78901003 : Int), 49999999⟩ (vec6 ⟨(-404131 : Int), 999999⟩ ⟨(212119 : Int), 999999⟩ ⟨(-402827 : Int), 9999999⟩ ⟨(-149523 : Int), 499999⟩ ⟨(643273 : Int), 999999⟩ ⟨(-133059 : Int), 499999⟩) ⟨(3 : Int), 999999999999⟩] none [] b t = true → (tBox b).mem x → 0 < cosElimTarget 1 false (78901003 / 50000000 : ℝ) (vec6 (-(404131 / 1000000 : ℝ)) ((212119 / 1000000 : ℝ)) (-(402827 / 10000000 : ℝ)) (-(149523 / 500000 : ℝ)) ((643273 / 1000000 : ℝ)) (-(133059 / 500000 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_analytic 1 false ⟨(78901003 : Int), 49999999⟩ (vec6 ⟨(-404131 : Int), 999999⟩ ⟨(212119 : Int), 999999⟩ ⟨(-402827 : Int), 9999999⟩ ⟨(-149523 : Int), 499999⟩ ⟨(643273 : Int), 999999⟩ ⟨(-133059 : Int), 499999⟩) ⟨(3 : Int), 999999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (78901003 / 50000000 : ℝ) (vec6 (-(404131 / 1000000 : ℝ)) ((212119 / 1000000 : ℝ)) (-(402827 / 10000000 : ℝ)) (-(149523 / 500000 : ℝ)) ((643273 / 1000000 : ℝ)) (-(133059 / 500000 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_5835568093_cos_elim tree_nliLp_5835568093_cos_elim cert_nliLp_5835568093_cos_elim fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_5835568093_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (7317 / 10000 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_one] at hres; linarith

end Kepler.Nli.LpCompact.CloseW1
