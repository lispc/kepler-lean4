/-
Kepler.Nli.Masters.RestDagGamma3fFastSound — Soundness Bridges for `RestDagGamma3fFast` (`RM2_5400b_G3f{L,H}`).

Proves exact `FoldI evalLpFunI` soundness for:
- `mkEta126GtFastAdapter` (identical target `eta126GtTarget`)
- `mkGamma3fFastAdapter` (identical target `gamma3fTotal`)

Leaves `RestDagCore.lean`, `RestDagSound.lean`, `RestDagGamma3f.lean`, and `RestDagFast*` 100% untouched.
Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.RestDagGamma3fFast
public import Kepler.Nli.Masters.RestDagGamma3f

@[expose] public section

namespace Kepler.Nli.Masters

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI gchi0R gchi1R vec6)
open Kepler.Nli.Engines.LpCompact (evalLpFunI)

set_option autoImplicit false
set_option maxRecDepth 300000

theorem mkEta126GtFastAdapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkEta126GtFastAdapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkEta126GtFastAdapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkEta126GtFastAdapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = eta126GtTarget x) := by
  have h1 : ∀ sqrts,
      (∀ nd ∈ runDag buildEta126GtFastM sqrts, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI (runDag buildEta126GtFastM sqrts) [] = some (ff :: fs) ∧
        ∀ x, ff x = eta126GtTarget x := by
    intro sqrts
    apply runDag_sound_of_step sqrts
    unfold buildEta126GtFastM
    dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    have hd0 := dagInit_ok sqrts; have hp := preludeEq_init sqrts
    have s1 := step_dMul hd0 (hp.hx 0) (hp.hx 1)
    have s2 := step_dMul s1.1 s1.2.2.2 ((hp.hx 5).ext s1.2.1)
    have e2 := s1.2.1.trans s2.2.1
    have s3 := step_dAdd s2.1 ((hp.hx 0).ext e2) ((hp.hx 1).ext e2)
    have e3 := e2.trans s3.2.1
    have s4 := step_dMul s3.1 ((hp.hx 5).ext e3) s3.2.2.2
    have e4 := e3.trans s4.2.1
    have s5 := step_dAdd s4.1 (s1.2.2.2.ext (s2.2.1.trans (s3.2.1.trans s4.2.1))) s4.2.2.2
    have e5 := e4.trans s5.2.1
    have s6 := step_dMul s5.1 (hp.hc2.ext e5) s5.2.2.2
    have e6 := e5.trans s6.2.1
    have s7 := step_dMul s6.1 ((hp.hx 0).ext e6) ((hp.hx 0).ext e6)
    have e7 := e6.trans s7.2.1
    have s8 := step_dMul s7.1 ((hp.hx 1).ext e7) ((hp.hx 1).ext e7)
    have e8 := e7.trans s8.2.1
    have s9 := step_dMul s8.1 ((hp.hx 5).ext e8) ((hp.hx 5).ext e8)
    have e9 := e8.trans s9.2.1
    have s10 := step_dAdd s9.1 (s7.2.2.2.ext (s8.2.1.trans s9.2.1)) (s8.2.2.2.ext s9.2.1)
    have s11 := step_dAdd s10.1 s10.2.2.2 (s9.2.2.2.ext s10.2.1)
    have s12 := step_dSub s11.1 (s6.2.2.2.ext (s7.2.1.trans (s8.2.1.trans (s9.2.1.trans (s10.2.1.trans s11.2.1))))) s11.2.2.2
    have s13 := step_dRat s12.1 (mkQR 4489 2500)
    have s14 := step_dMul s13.1 s13.2.2.2 (s12.2.2.2.ext s13.2.1)
    have e2_14 := s3.2.1.trans (s4.2.1.trans (s5.2.1.trans (s6.2.1.trans (s7.2.1.trans (s8.2.1.trans (s9.2.1.trans (s10.2.1.trans (s11.2.1.trans (s12.2.1.trans (s13.2.1.trans s14.2.1))))))))))
    have s15 := step_dSub s14.1 (s2.2.2.2.ext e2_14) s14.2.2.2
    refine ⟨s15.1, e2.trans (e2_14.trans s15.2.1), s15.2.2.1, s15.2.2.2.congr fun x => by
      rw [qrToQ_mkQR 4489 2500 (by omega)]; unfold eta126GtTarget upsX; norm_num; ring⟩
  exact ⟨fun _ sqrts => (h1 sqrts).1, fun _ sqrts _ =>
    let ⟨ff, fs, hf, heq⟩ := (h1 sqrts).2; ⟨ff, fs, hf, fun x _ => heq x⟩⟩

private theorem buildDihAtanShift_spec {d : DagB} (hd : DagOK d)
    (hc1 : NodeEq d idxC1 (fun _ => 1))
    {tIdx pi2Idx pi4Idx p34Idx : Nat} {ft : (Fin 6 → ℝ) → ℝ}
    (ht : NodeEq d tIdx ft)
    (hpi2 : NodeEq d pi2Idx (fun _ => Real.pi / 2))
    (hpi4 : NodeEq d pi4Idx (fun _ => Real.pi / 4))
    (hp34 : NodeEq d p34Idx (fun _ => Real.pi / 2 + Real.pi / 4))
    (sm : Nat) :
    let r := buildDihAtanShift tIdx sm pi2Idx pi4Idx p34Idx d
    DagStep d r.1 r.2 (fun x =>
      let t := ft x
      if sm == 0 then Real.pi / 2 + Real.arctan t
      else if sm == 1 then Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹)
      else (Real.pi / 2 + Real.pi / 4) + Real.arctan ((t - 1) * (1 + t)⁻¹)) := by
  dsimp only; unfold buildDihAtanShift
  by_cases h0 : (sm == 0) = true
  · simp only [h0, ↓reduceIte]
    dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    have s1 := step_dAtan hd ht
    have s2 := step_dAdd s1.1 (hpi2.ext s1.2.1) s1.2.2.2
    exact ⟨s2.1, s1.2.1.trans s2.2.1, s2.2.2.1, s2.2.2.2⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (sm == 1) = true
    · simp only [h1, ↓reduceIte]
      dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
      have s1 := step_dAdd hd ht hc1
      have s2 := step_dSub s1.1 (hc1.ext s1.2.1) (ht.ext s1.2.1)
      have s3 := step_dInv s2.1 s2.2.2.2
      have s4 := step_dMul s3.1 (s1.2.2.2.ext (s2.2.1.trans s3.2.1)) s3.2.2.2
      have s5 := step_dAtan s4.1 s4.2.2.2
      have e5 := s1.2.1.trans (s2.2.1.trans (s3.2.1.trans (s4.2.1.trans s5.2.1)))
      have s6 := step_dAdd s5.1 (hpi4.ext e5) s5.2.2.2
      exact ⟨s6.1, e5.trans s6.2.1, s6.2.2.1, s6.2.2.2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
      have s1 := step_dSub hd ht hc1
      have s2 := step_dAdd s1.1 (hc1.ext s1.2.1) (ht.ext s1.2.1)
      have s3 := step_dInv s2.1 s2.2.2.2
      have s4 := step_dMul s3.1 (s1.2.2.2.ext (s2.2.1.trans s3.2.1)) s3.2.2.2
      have s5 := step_dAtan s4.1 s4.2.2.2
      have e5 := s1.2.1.trans (s2.2.1.trans (s3.2.1.trans (s4.2.1.trans s5.2.1)))
      have s6 := step_dAdd s5.1 (hp34.ext e5) s5.2.2.2
      exact ⟨s6.1, e5.trans s6.2.1, s6.2.2.1, s6.2.2.2⟩

private theorem inv_half_sqrt8 : (1 / 4 : ℝ) * Real.sqrt 8 = ((1 / 2 : ℝ) * Real.sqrt 8)⁻¹ := by
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hne : (1 / 2 : ℝ) * Real.sqrt 8 ≠ 0 := by positivity
  exact eq_inv_of_mul_eq_one_left (by nlinarith [h8])

private theorem y_cancel_inv {y d w : ℝ} (hy : y ≠ 0) :
    -(y * d) * w⁻¹ = -(y * y * d) * (y * w)⁻¹ := by
  rw [mul_inv]
  calc -(y * d) * w⁻¹ = -(y * 1 * d) * w⁻¹ := by ring
    _ = -(y * (y * y⁻¹) * d) * w⁻¹ := by rw [mul_inv_cancel₀ hy]
    _ = -(y * y * d) * (y⁻¹ * w⁻¹) := by ring

private theorem g3f_final_alg (lm1 : Bool) (cC sD d0 d1 d2 d3 d4 d5 y0 y1 y5 : ℝ) :
    sD * (1 / 12 : ℝ) + (3 / 4 : ℝ) * (8 * mm1) -
      ((1 / 2 : ℝ) * (4 * mm1 / Real.pi) * (d0 + d1 + d2) +
        ((if lm1 then gchi0R + gchi1R * y0 else 4 * mm1 / Real.pi) * d3 +
         ((gchi0R + gchi1R * y1) * d4 + (gchi0R + gchi1R * y5) * d5))) + cC =
    sD * (1 / 12) -
      (((1 / 2) * (4 * mm1 / Real.pi)) * (2 * (d3 + d4 + d5) + (d0 + d1 + d2) - 3 * Real.pi) -
       (8 * mm2 / Real.pi) *
         (if lm1 then ((63 / 13 : ℝ) - (25 / 13 : ℝ) * y0) * d3 +
             (((63 / 13 : ℝ) - (25 / 13 : ℝ) * y1) * d4 + ((63 / 13 : ℝ) - (25 / 13 : ℝ) * y5) * d5)
          else ((63 / 13 : ℝ) - (25 / 13 : ℝ) * y1) * d4 + ((63 / 13 : ℝ) - (25 / 13 : ℝ) * y5) * d5)) + cC := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold gchi0R gchi1R
  cases lm1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hpi]; ring)

theorem mkGamma3fFastAdapter_sound (lm1 : Bool) (cC : OxI.QR) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5)
    (hdx_neg : ∀ x, (tBox root).mem x →
      deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ≤ 0 ∧
      deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) ≤ 0 ∧
      deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) ≤ 0)
    (hdx_pos : ∀ x, (tBox root).mem x →
      0 ≤ deltaX4 (x 0 * x 0) 2 (x 1 * x 1) 2 (x 5 * x 5) 2 ∧
      0 ≤ deltaX4 (x 1 * x 1) 2 (x 5 * x 5) 2 (x 0 * x 0) 2 ∧
      0 ≤ deltaX4 (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2) :
    (∀ tags sqrts nd, nd ∈ mkGamma3fFastAdapter lm1 cC tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkGamma3fFastAdapter lm1 cC tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkGamma3fFastAdapter lm1 cC tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = gamma3fTotal lm1 (qrToQ cC : ℝ) x) := by
  have hbuild : ∀ sig sqrts, sigModeOK (vec6 true true true false false false) sig = true →
      let out := runDag (buildGamma3fFastM lm1 cC sig) sqrts
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = gamma3fTotal lm1 (qrToQ cC : ℝ) x := by
    intro sig sqrts hsig
    suffices hstep : ∃ f, DagStep (DagB.init sqrts) (buildGamma3fFastM lm1 cC sig (DagB.init sqrts)).1
        (buildGamma3fFastM lm1 cC sig (DagB.init sqrts)).2 f ∧
        ∀ x, (tBox root).mem x → f x = gamma3fTotal lm1 (qrToQ cC : ℝ) x by
      obtain ⟨f, hs, hfeq⟩ := hstep
      obtain ⟨hv, ff, fs, hf, hff⟩ := runDag_sound_of_step sqrts hs
      exact ⟨hv, ff, fs, hf, fun x hx => by rw [hff x, hfeq x hx]⟩
    have hd0 := dagInit_ok sqrts; have hp := preludeEq_init sqrts
    unfold buildGamma3fFastM
    refine dag_ex_bind fun dC C hC => ?_
    have sC := buildRestConsts_spec hd0 hp; rw [hC] at sC
    refine ⟨sC.2.1, ?_⟩
    have hp := hp.ext sC.2.1; have hCe := sC.2.2
    refine dag_ex_step (step_dAdd sC.1 hCe.hpi2 hCe.hpi4) fun dP34 p34 okP34 eP34 hp34 => ?_
    have hp := hp.ext eP34; have hCe := hCe.ext eP34
    -- Linear differences d_a, d_b, d_c
    refine dag_ex_step (step_dAdd okP34 (hp.hx 1) (hp.hx 5)) fun d1 s_bc ok1 e1 hs_bc => ?_
    have hp := hp.ext e1; have hCe := hCe.ext e1; have hp34 := hp34.ext e1
    refine dag_ex_step (step_dSub ok1 hs_bc (hp.hx 0)) fun d2 d_a ok2 e2 hd_a => ?_
    have hp := hp.ext e2; have hCe := hCe.ext e2; have hp34 := hp34.ext e2
    refine dag_ex_step (step_dAdd ok2 (hp.hx 0) (hp.hx 5)) fun d3 s_ac ok3 e3 hs_ac => ?_
    have hp := hp.ext e3; have hCe := hCe.ext e3; have hp34 := hp34.ext e3; have hd_a := hd_a.ext e3
    refine dag_ex_step (step_dSub ok3 hs_ac (hp.hx 1)) fun d4 d_b ok4 e4 hd_b => ?_
    have hp := hp.ext e4; have hCe := hCe.ext e4; have hp34 := hp34.ext e4; have hd_a := hd_a.ext e4
    refine dag_ex_step (step_dAdd ok4 (hp.hx 0) (hp.hx 1)) fun d5 s_ab ok5 e5 hs_ab => ?_
    have hp := hp.ext e5; have hCe := hCe.ext e5; have hp34 := hp34.ext e5; have hd_a := hd_a.ext e5; have hd_b := hd_b.ext e5
    refine dag_ex_step (step_dSub ok5 hs_ab (hp.hx 5)) fun d6 d_c ok6 e6 hd_c => ?_
    have hp := hp.ext e6; have hCe := hCe.ext e6; have hp34 := hp34.ext e6; have hd_a := hd_a.ext e6; have hd_b := hd_b.ext e6
    -- Pairwise products & deltaX
    refine dag_ex_step (step_dMul ok6 (hp.hx 0) (hp.hx 1)) fun d7 p_ab ok7 e7 hp_ab => ?_
    have hp := hp.ext e7; have hCe := hCe.ext e7; have hp34 := hp34.ext e7; have hd_a := hd_a.ext e7; have hd_b := hd_b.ext e7; have hd_c := hd_c.ext e7
    refine dag_ex_step (step_dMul ok7 (hp.hx 0) (hp.hx 5)) fun d8 p_ac ok8 e8 hp_ac => ?_
    have hp := hp.ext e8; have hCe := hCe.ext e8; have hp34 := hp34.ext e8; have hd_a := hd_a.ext e8; have hd_b := hd_b.ext e8; have hd_c := hd_c.ext e8; have hp_ab := hp_ab.ext e8
    refine dag_ex_step (step_dMul ok8 (hp.hx 1) (hp.hx 5)) fun d9 p_bc ok9 e9 hp_bc => ?_
    have hp := hp.ext e9; have hCe := hCe.ext e9; have hp34 := hp34.ext e9; have hd_a := hd_a.ext e9; have hd_b := hd_b.ext e9; have hd_c := hd_c.ext e9; have hp_ab := hp_ab.ext e9; have hp_ac := hp_ac.ext e9
    refine dag_ex_step (step_dMul ok9 hp_ab (hp.hx 5)) fun d10 abc ok10 e10 habc => ?_
    have hp := hp.ext e10; have hCe := hCe.ext e10; have hp34 := hp34.ext e10; have hd_a := hd_a.ext e10; have hd_b := hd_b.ext e10; have hd_c := hd_c.ext e10; have hp_ab := hp_ab.ext e10; have hp_ac := hp_ac.ext e10; have hp_bc := hp_bc.ext e10
    refine dag_ex_step (step_dAdd ok10 hp_ab hp_ac) fun d11 sp1 ok11 e11 hsp1 => ?_
    have hp := hp.ext e11; have hCe := hCe.ext e11; have hp34 := hp34.ext e11; have hd_a := hd_a.ext e11; have hd_b := hd_b.ext e11; have hd_c := hd_c.ext e11; have hp_ab := hp_ab.ext e11; have hp_ac := hp_ac.ext e11; have hp_bc := hp_bc.ext e11; have habc := habc.ext e11
    refine dag_ex_step (step_dAdd ok11 hsp1 hp_bc) fun d12 spAll ok12 e12 hspAll => ?_
    have hp := hp.ext e12; have hCe := hCe.ext e12; have hp34 := hp34.ext e12; have hd_a := hd_a.ext e12; have hd_b := hd_b.ext e12; have hd_c := hd_c.ext e12; have hp_ab := hp_ab.ext e12; have hp_ac := hp_ac.ext e12; have hp_bc := hp_bc.ext e12; have habc := habc.ext e12
    refine dag_ex_step (step_dMul ok12 hp.hc4 hspAll) fun d13 p4sp ok13 e13 hp4sp => ?_
    have hp := hp.ext e13; have hCe := hCe.ext e13; have hp34 := hp34.ext e13; have hd_a := hd_a.ext e13; have hd_b := hd_b.ext e13; have hd_c := hd_c.ext e13; have hp_ab := hp_ab.ext e13; have hp_ac := hp_ac.ext e13; have hp_bc := hp_bc.ext e13; have habc := habc.ext e13
    refine dag_ex_step (step_dMul ok13 (hp.hx 0) (hp.hx 0)) fun d14 qa ok14 e14 hqa => ?_
    have hp := hp.ext e14; have hCe := hCe.ext e14; have hp34 := hp34.ext e14; have hd_a := hd_a.ext e14; have hd_b := hd_b.ext e14; have hd_c := hd_c.ext e14; have hp_ab := hp_ab.ext e14; have hp_ac := hp_ac.ext e14; have hp_bc := hp_bc.ext e14; have habc := habc.ext e14; have hp4sp := hp4sp.ext e14
    refine dag_ex_step (step_dMul ok14 (hp.hx 1) (hp.hx 1)) fun d15 qb ok15 e15 hqb => ?_
    have hp := hp.ext e15; have hCe := hCe.ext e15; have hp34 := hp34.ext e15; have hd_a := hd_a.ext e15; have hd_b := hd_b.ext e15; have hd_c := hd_c.ext e15; have hp_ab := hp_ab.ext e15; have hp_ac := hp_ac.ext e15; have hp_bc := hp_bc.ext e15; have habc := habc.ext e15; have hp4sp := hp4sp.ext e15; have hqa := hqa.ext e15
    refine dag_ex_step (step_dMul ok15 (hp.hx 5) (hp.hx 5)) fun d16 qc ok16 e16 hqc => ?_
    have hp := hp.ext e16; have hCe := hCe.ext e16; have hp34 := hp34.ext e16; have hd_a := hd_a.ext e16; have hd_b := hd_b.ext e16; have hd_c := hd_c.ext e16; have hp_ab := hp_ab.ext e16; have hp_ac := hp_ac.ext e16; have hp_bc := hp_bc.ext e16; have habc := habc.ext e16; have hp4sp := hp4sp.ext e16; have hqa := hqa.ext e16; have hqb := hqb.ext e16
    refine dag_ex_step (step_dAdd ok16 hqa hqb) fun d17 q1 ok17 e17 hq1 => ?_
    have hp := hp.ext e17; have hCe := hCe.ext e17; have hp34 := hp34.ext e17; have hd_a := hd_a.ext e17; have hd_b := hd_b.ext e17; have hd_c := hd_c.ext e17; have hp_ab := hp_ab.ext e17; have hp_ac := hp_ac.ext e17; have hp_bc := hp_bc.ext e17; have habc := habc.ext e17; have hp4sp := hp4sp.ext e17; have hqc := hqc.ext e17
    refine dag_ex_step (step_dAdd ok17 hq1 hqc) fun d18 qAll ok18 e18 hqAll => ?_
    have hp := hp.ext e18; have hCe := hCe.ext e18; have hp34 := hp34.ext e18; have hd_a := hd_a.ext e18; have hd_b := hd_b.ext e18; have hd_c := hd_c.ext e18; have hp_ab := hp_ab.ext e18; have hp_ac := hp_ac.ext e18; have hp_bc := hp_bc.ext e18; have habc := habc.ext e18; have hp4sp := hp4sp.ext e18
    refine dag_ex_step (step_dMul ok18 hp.hc2 hqAll) fun d19 p2q ok19 e19 hp2q => ?_
    have hp := hp.ext e19; have hCe := hCe.ext e19; have hp34 := hp34.ext e19; have hd_a := hd_a.ext e19; have hd_b := hd_b.ext e19; have hd_c := hd_c.ext e19; have hp_ab := hp_ab.ext e19; have hp_ac := hp_ac.ext e19; have hp_bc := hp_bc.ext e19; have habc := habc.ext e19; have hp4sp := hp4sp.ext e19
    refine dag_ex_step (step_dSub ok19 hp4sp hp2q) fun d20 twoUps ok20 e20 htwoUps => ?_
    have hp := hp.ext e20; have hCe := hCe.ext e20; have hp34 := hp34.ext e20; have hd_a := hd_a.ext e20; have hd_b := hd_b.ext e20; have hd_c := hd_c.ext e20; have hp_ab := hp_ab.ext e20; have hp_ac := hp_ac.ext e20; have hp_bc := hp_bc.ext e20; have habc := habc.ext e20
    refine dag_ex_step (step_dSub ok20 htwoUps habc) fun d21 dNode ok21 e21 hdNode0 => ?_
    have hp := hp.ext e21; have hCe := hCe.ext e21; have hp34 := hp34.ext e21; have hd_a := hd_a.ext e21; have hd_b := hd_b.ext e21; have hd_c := hd_c.ext e21; have hp_ab := hp_ab.ext e21; have hp_ac := hp_ac.ext e21; have hp_bc := hp_bc.ext e21
    have hdNode : NodeEq d21 dNode (fun x => deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) :=
      hdNode0.congr fun x => by unfold deltaX; ring
    -- dx0..dx2 and n3..n5
    refine dag_ex_step (step_dMul ok21 hp.hc4 hd_a) fun d22 c4da ok22 e22 hc4da => ?_
    have hp := hp.ext e22; have hCe := hCe.ext e22; have hp34 := hp34.ext e22; have hd_a := hd_a.ext e22; have hd_b := hd_b.ext e22; have hd_c := hd_c.ext e22; have hp_ab := hp_ab.ext e22; have hp_ac := hp_ac.ext e22; have hp_bc := hp_bc.ext e22; have hdNode := hdNode.ext e22
    refine dag_ex_step (step_dSub ok22 hc4da hp_bc) fun d23 dx0 ok23 e23 hdx0 => ?_
    have hp := hp.ext e23; have hCe := hCe.ext e23; have hp34 := hp34.ext e23; have hd_a := hd_a.ext e23; have hd_b := hd_b.ext e23; have hd_c := hd_c.ext e23; have hp_ab := hp_ab.ext e23; have hp_ac := hp_ac.ext e23; have hdNode := hdNode.ext e23
    have hdx0 : NodeEq d23 dx0 (fun x => deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) :=
      hdx0.congr fun x => by unfold deltaX4; ring
    refine dag_ex_step (step_dMul ok23 hp.hc4 hd_b) fun d24 c4db ok24 e24 hc4db => ?_
    have hp := hp.ext e24; have hCe := hCe.ext e24; have hp34 := hp34.ext e24; have hd_a := hd_a.ext e24; have hd_b := hd_b.ext e24; have hd_c := hd_c.ext e24; have hp_ab := hp_ab.ext e24; have hp_ac := hp_ac.ext e24; have hdNode := hdNode.ext e24; have hdx0 := hdx0.ext e24
    refine dag_ex_step (step_dSub ok24 hc4db hp_ac) fun d25 dx1 ok25 e25 hdx1 => ?_
    have hp := hp.ext e25; have hCe := hCe.ext e25; have hp34 := hp34.ext e25; have hd_a := hd_a.ext e25; have hd_b := hd_b.ext e25; have hd_c := hd_c.ext e25; have hp_ab := hp_ab.ext e25; have hdNode := hdNode.ext e25; have hdx0 := hdx0.ext e25
    have hdx1 : NodeEq d25 dx1 (fun x => deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0)) :=
      hdx1.congr fun x => by unfold deltaX4; ring
    refine dag_ex_step (step_dMul ok25 hp.hc4 hd_c) fun d26 c4dc ok26 e26 hc4dc => ?_
    have hp := hp.ext e26; have hCe := hCe.ext e26; have hp34 := hp34.ext e26; have hd_a := hd_a.ext e26; have hd_b := hd_b.ext e26; have hd_c := hd_c.ext e26; have hp_ab := hp_ab.ext e26; have hdNode := hdNode.ext e26; have hdx0 := hdx0.ext e26; have hdx1 := hdx1.ext e26
    refine dag_ex_step (step_dSub ok26 hc4dc hp_ab) fun d27 dx2 ok27 e27 hdx2 => ?_
    have hp := hp.ext e27; have hCe := hCe.ext e27; have hp34 := hp34.ext e27; have hd_a := hd_a.ext e27; have hd_b := hd_b.ext e27; have hd_c := hd_c.ext e27; have hdNode := hdNode.ext e27; have hdx0 := hdx0.ext e27; have hdx1 := hdx1.ext e27
    have hdx2 : NodeEq d27 dx2 (fun x => deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1)) :=
      hdx2.congr fun x => by unfold deltaX4; ring
    refine dag_ex_step (step_dMul ok27 (hp.hy 0) hd_a) fun d28 n3 ok28 e28 hn3 => ?_
    have hp := hp.ext e28; have hCe := hCe.ext e28; have hp34 := hp34.ext e28; have hd_b := hd_b.ext e28; have hd_c := hd_c.ext e28; have hdNode := hdNode.ext e28; have hdx0 := hdx0.ext e28; have hdx1 := hdx1.ext e28; have hdx2 := hdx2.ext e28
    refine dag_ex_step (step_dMul ok28 (hp.hy 1) hd_b) fun d29 n4 ok29 e29 hn4 => ?_
    have hp := hp.ext e29; have hCe := hCe.ext e29; have hp34 := hp34.ext e29; have hd_c := hd_c.ext e29; have hdNode := hdNode.ext e29; have hdx0 := hdx0.ext e29; have hdx1 := hdx1.ext e29; have hdx2 := hdx2.ext e29; have hn3 := hn3.ext e29
    refine dag_ex_step (step_dMul ok29 (hp.hy 5) hd_c) fun d30 n5 ok30 e30 hn5 => ?_
    have hp := hp.ext e30; have hCe := hCe.ext e30; have hp34 := hp34.ext e30; have hdNode := hdNode.ext e30; have hdx0 := hdx0.ext e30; have hdx1 := hdx1.ext e30; have hdx2 := hdx2.ext e30; have hn3 := hn3.ext e30; have hn4 := hn4.ext e30
    -- Single sqrt & single shared inverse
    refine dag_ex_step (step_dSqrt ok30 hdNode) fun d31 sD ok31 e31 hsD => ?_
    have hp := hp.ext e31; have hCe := hCe.ext e31; have hp34 := hp34.ext e31; have hdx0 := hdx0.ext e31; have hdx1 := hdx1.ext e31; have hdx2 := hdx2.ext e31; have hn3 := hn3.ext e31; have hn4 := hn4.ext e31; have hn5 := hn5.ext e31
    refine dag_ex_step (step_dMul ok31 hp.hc2 hsD) fun d32 twoSD ok32 e32 htwoSD => ?_
    have hp := hp.ext e32; have hCe := hCe.ext e32; have hp34 := hp34.ext e32; have hdx0 := hdx0.ext e32; have hdx1 := hdx1.ext e32; have hdx2 := hdx2.ext e32; have hn3 := hn3.ext e32; have hn4 := hn4.ext e32; have hn5 := hn5.ext e32; have hsD := hsD.ext e32
    refine dag_ex_step (step_dInv ok32 htwoSD) fun d33 inv2SD ok33 e33 hinv2SD => ?_
    have hp := hp.ext e33; have hCe := hCe.ext e33; have hp34 := hp34.ext e33; have hdx0 := hdx0.ext e33; have hdx1 := hdx1.ext e33; have hdx2 := hdx2.ext e33; have hn3 := hn3.ext e33; have hn4 := hn4.ext e33; have hn5 := hn5.ext e33; have hsD := hsD.ext e33
    refine dag_ex_step (step_dNeg ok33 hp.hc0 hinv2SD) fun d34 negInv2SD ok34 e34 hnegInv2SD => ?_
    have hp := hp.ext e34; have hCe := hCe.ext e34; have hp34 := hp34.ext e34; have hdx0 := hdx0.ext e34; have hdx1 := hdx1.ext e34; have hdx2 := hdx2.ext e34; have hn3 := hn3.ext e34; have hn4 := hn4.ext e34; have hn5 := hn5.ext e34; have hsD := hsD.ext e34
    refine dag_ex_step (step_dRat ok34 (mkQR 1 4)) fun d35 cQtr ok35 e35 hcQtr => ?_
    have hp := hp.ext e35; have hCe := hCe.ext e35; have hp34 := hp34.ext e35; have hdx0 := hdx0.ext e35; have hdx1 := hdx1.ext e35; have hdx2 := hdx2.ext e35; have hn3 := hn3.ext e35; have hn4 := hn4.ext e35; have hn5 := hn5.ext e35; have hsD := hsD.ext e35; have hnegInv2SD := hnegInv2SD.ext e35
    refine dag_ex_step (step_dMul ok35 hcQtr hp.hsqrt8) fun d36 invR ok36 e36 hinvR => ?_
    have hp := hp.ext e36; have hCe := hCe.ext e36; have hp34 := hp34.ext e36; have hdx0 := hdx0.ext e36; have hdx1 := hdx1.ext e36; have hdx2 := hdx2.ext e36; have hn3 := hn3.ext e36; have hn4 := hn4.ext e36; have hn5 := hn5.ext e36; have hsD := hsD.ext e36; have hnegInv2SD := hnegInv2SD.ext e36
    refine dag_ex_step (step_dMul ok36 hinvR hnegInv2SD) fun d37 negInv2rSD ok37 e37 hnegInv2rSD => ?_
    have hp := hp.ext e37; have hCe := hCe.ext e37; have hp34 := hp34.ext e37; have hdx0 := hdx0.ext e37; have hdx1 := hdx1.ext e37; have hdx2 := hdx2.ext e37; have hn3 := hn3.ext e37; have hn4 := hn4.ext e37; have hn5 := hn5.ext e37; have hsD := hsD.ext e37; have hnegInv2SD := hnegInv2SD.ext e37
    -- Helper real ratio functions
    let rD : ℝ := (1 / 2 : ℝ) * Real.sqrt 8
    let twoSDR (x : Fin 6 → ℝ) : ℝ := 2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    let tF (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
      match k with
      | ⟨0, _⟩ => -(deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) * (rD * twoSDR x)⁻¹
      | ⟨1, _⟩ => -(deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0)) * (rD * twoSDR x)⁻¹
      | ⟨2, _⟩ => -(deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1)) * (rD * twoSDR x)⁻¹
      | ⟨3, _⟩ => -(x 0 * (x 1 * x 1 + x 5 * x 5 - x 0 * x 0)) * (twoSDR x)⁻¹
      | ⟨4, _⟩ => -(x 1 * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1)) * (twoSDR x)⁻¹
      | ⟨5, _⟩ => -(x 5 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) * (twoSDR x)⁻¹
    let gDih (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
      let t := tF k x
      let sm := (sig >>> (2 * k.val)) &&& 3
      if sm == 0 then Real.pi / 2 + Real.arctan t
      else if sm == 1 then Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹)
      else (Real.pi / 2 + Real.pi / 4) + Real.arctan ((t - 1) * (1 + t)⁻¹)
    have hinvR_eq : (qrToQ (mkQR 1 4) : ℝ) * Real.sqrt 8 = rD⁻¹ := by
      rw [qrToQ_mkQR 1 4 (by omega)]; push_cast; exact inv_half_sqrt8
    -- 6 dihedrals
    refine dag_ex_step (step_dMul ok37 hdx0 hnegInv2rSD) fun dt0 t0 okt0 et0 ht0 => ?_
    have hp := hp.ext et0; have hCe := hCe.ext et0; have hp34 := hp34.ext et0; have hdx1 := hdx1.ext et0; have hdx2 := hdx2.ext et0; have hn3 := hn3.ext et0; have hn4 := hn4.ext et0; have hn5 := hn5.ext et0; have hsD := hsD.ext et0; have hnegInv2SD := hnegInv2SD.ext et0; have hnegInv2rSD := hnegInv2rSD.ext et0
    have ht0 : NodeEq dt0 t0 (tF 0) := ht0.congr fun x => by dsimp only [tF, twoSDR]; rw [hinvR_eq, mul_inv]; ring
    refine dag_ex_step (buildDihAtanShift_spec okt0 hp.hc1 ht0 hCe.hpi2 hCe.hpi4 hp34 ((sig >>> 0) &&& 3)) fun dd0 n0 okd0 ed0 hn0 => ?_
    have hn0 : NodeEq dd0 n0 (gDih 0) := hn0
    have hp := hp.ext ed0; have hCe := hCe.ext ed0; have hp34 := hp34.ext ed0; have hdx1 := hdx1.ext ed0; have hdx2 := hdx2.ext ed0; have hn3 := hn3.ext ed0; have hn4 := hn4.ext ed0; have hn5 := hn5.ext ed0; have hsD := hsD.ext ed0; have hnegInv2SD := hnegInv2SD.ext ed0; have hnegInv2rSD := hnegInv2rSD.ext ed0
    refine dag_ex_step (step_dMul okd0 hdx1 hnegInv2rSD) fun dt1 t1 okt1 et1 ht1 => ?_
    have hp := hp.ext et1; have hCe := hCe.ext et1; have hp34 := hp34.ext et1; have hdx2 := hdx2.ext et1; have hn3 := hn3.ext et1; have hn4 := hn4.ext et1; have hn5 := hn5.ext et1; have hsD := hsD.ext et1; have hnegInv2SD := hnegInv2SD.ext et1; have hnegInv2rSD := hnegInv2rSD.ext et1; have hn0 := hn0.ext et1
    have ht1 : NodeEq dt1 t1 (tF 1) := ht1.congr fun x => by dsimp only [tF, twoSDR]; rw [hinvR_eq, mul_inv]; ring
    refine dag_ex_step (buildDihAtanShift_spec okt1 hp.hc1 ht1 hCe.hpi2 hCe.hpi4 hp34 ((sig >>> 2) &&& 3)) fun dd1 n1 okd1 ed1 hn1 => ?_
    have hn1 : NodeEq dd1 n1 (gDih 1) := hn1
    have hp := hp.ext ed1; have hCe := hCe.ext ed1; have hp34 := hp34.ext ed1; have hdx2 := hdx2.ext ed1; have hn3 := hn3.ext ed1; have hn4 := hn4.ext ed1; have hn5 := hn5.ext ed1; have hsD := hsD.ext ed1; have hnegInv2SD := hnegInv2SD.ext ed1; have hnegInv2rSD := hnegInv2rSD.ext ed1; have hn0 := hn0.ext ed1
    refine dag_ex_step (step_dMul okd1 hdx2 hnegInv2rSD) fun dt2 t2 okt2 et2 ht2 => ?_
    have hp := hp.ext et2; have hCe := hCe.ext et2; have hp34 := hp34.ext et2; have hn3 := hn3.ext et2; have hn4 := hn4.ext et2; have hn5 := hn5.ext et2; have hsD := hsD.ext et2; have hnegInv2SD := hnegInv2SD.ext et2; have hn0 := hn0.ext et2; have hn1 := hn1.ext et2
    have ht2 : NodeEq dt2 t2 (tF 2) := ht2.congr fun x => by dsimp only [tF, twoSDR]; rw [hinvR_eq, mul_inv]; ring
    refine dag_ex_step (buildDihAtanShift_spec okt2 hp.hc1 ht2 hCe.hpi2 hCe.hpi4 hp34 ((sig >>> 4) &&& 3)) fun dd2 n2 okd2 ed2 hn2 => ?_
    have hn2 : NodeEq dd2 n2 (gDih 2) := hn2
    have hp := hp.ext ed2; have hCe := hCe.ext ed2; have hp34 := hp34.ext ed2; have hn3 := hn3.ext ed2; have hn4 := hn4.ext ed2; have hn5 := hn5.ext ed2; have hsD := hsD.ext ed2; have hnegInv2SD := hnegInv2SD.ext ed2; have hn0 := hn0.ext ed2; have hn1 := hn1.ext ed2
    refine dag_ex_step (step_dMul okd2 hn3 hnegInv2SD) fun dt3 t3 okt3 et3 ht3 => ?_
    have hp := hp.ext et3; have hCe := hCe.ext et3; have hp34 := hp34.ext et3; have hn4 := hn4.ext et3; have hn5 := hn5.ext et3; have hsD := hsD.ext et3; have hnegInv2SD := hnegInv2SD.ext et3; have hn0 := hn0.ext et3; have hn1 := hn1.ext et3; have hn2 := hn2.ext et3
    have ht3 : NodeEq dt3 t3 (tF 3) := ht3.congr fun x => by dsimp only [tF, twoSDR]; ring
    refine dag_ex_step (buildDihAtanShift_spec okt3 hp.hc1 ht3 hCe.hpi2 hCe.hpi4 hp34 ((sig >>> 6) &&& 3)) fun dd3 n3 okd3 ed3 hnd3 => ?_
    have hnd3 : NodeEq dd3 n3 (gDih 3) := hnd3
    have hp := hp.ext ed3; have hCe := hCe.ext ed3; have hp34 := hp34.ext ed3; have hn4 := hn4.ext ed3; have hn5 := hn5.ext ed3; have hsD := hsD.ext ed3; have hnegInv2SD := hnegInv2SD.ext ed3; have hn0 := hn0.ext ed3; have hn1 := hn1.ext ed3; have hn2 := hn2.ext ed3
    refine dag_ex_step (step_dMul okd3 hn4 hnegInv2SD) fun dt4 t4 okt4 et4 ht4 => ?_
    have hp := hp.ext et4; have hCe := hCe.ext et4; have hp34 := hp34.ext et4; have hn5 := hn5.ext et4; have hsD := hsD.ext et4; have hnegInv2SD := hnegInv2SD.ext et4; have hn0 := hn0.ext et4; have hn1 := hn1.ext et4; have hn2 := hn2.ext et4; have hnd3 := hnd3.ext et4
    have ht4 : NodeEq dt4 t4 (tF 4) := ht4.congr fun x => by dsimp only [tF, twoSDR]; ring
    refine dag_ex_step (buildDihAtanShift_spec okt4 hp.hc1 ht4 hCe.hpi2 hCe.hpi4 hp34 ((sig >>> 8) &&& 3)) fun dd4 n4 okd4 ed4 hnd4 => ?_
    have hnd4 : NodeEq dd4 n4 (gDih 4) := hnd4
    have hp := hp.ext ed4; have hCe := hCe.ext ed4; have hp34 := hp34.ext ed4; have hn5 := hn5.ext ed4; have hsD := hsD.ext ed4; have hnegInv2SD := hnegInv2SD.ext ed4; have hn0 := hn0.ext ed4; have hn1 := hn1.ext ed4; have hn2 := hn2.ext ed4; have hnd3 := hnd3.ext ed4
    refine dag_ex_step (step_dMul okd4 hn5 hnegInv2SD) fun dt5 t5 okt5 et5 ht5 => ?_
    have hp := hp.ext et5; have hCe := hCe.ext et5; have hp34 := hp34.ext et5; have hsD := hsD.ext et5; have hn0 := hn0.ext et5; have hn1 := hn1.ext et5; have hn2 := hn2.ext et5; have hnd3 := hnd3.ext et5; have hnd4 := hnd4.ext et5
    have ht5 : NodeEq dt5 t5 (tF 5) := ht5.congr fun x => by dsimp only [tF, twoSDR]; ring
    refine dag_ex_step (buildDihAtanShift_spec okt5 hp.hc1 ht5 hCe.hpi2 hCe.hpi4 hp34 ((sig >>> 10) &&& 3)) fun dd5 n5 okd5 ed5 hnd5 => ?_
    have hnd5 : NodeEq dd5 n5 (gDih 5) := hnd5
    have hp := hp.ext ed5; have hCe := hCe.ext ed5; have hsD := hsD.ext ed5
    have hn0 := hn0.ext ed5; have hn1 := hn1.ext ed5; have hn2 := hn2.ext ed5; have hnd3 := hnd3.ext ed5; have hnd4 := hnd4.ext ed5
    -- Fused vol3r - vol3f + cC
    refine dag_ex_step (step_dAdd okd5 hn0 hn1) fun ds01 sr01 oks01 es01 hsr01 => ?_
    have hp := hp.ext es01; have hCe := hCe.ext es01; have hsD := hsD.ext es01; have hn2 := hn2.ext es01; have hnd3 := hnd3.ext es01; have hnd4 := hnd4.ext es01; have hnd5 := hnd5.ext es01
    refine dag_ex_step (step_dAdd oks01 hsr01 hn2) fun dsR sumR oksR esR hsumR => ?_
    have hp := hp.ext esR; have hCe := hCe.ext esR; have hsD := hsD.ext esR; have hnd3 := hnd3.ext esR; have hnd4 := hnd4.ext esR; have hnd5 := hnd5.ext esR
    refine dag_ex_step (step_dRat oksR (mkQR 1 2)) fun dH cH okH eH hcH => ?_
    have hp := hp.ext eH; have hCe := hCe.ext eH; have hsD := hsD.ext eH; have hsumR := hsumR.ext eH; have hnd3 := hnd3.ext eH; have hnd4 := hnd4.ext eH; have hnd5 := hnd5.ext eH
    refine dag_ex_step (step_dMul okH hcH hCe.hc4mm1) fun d2m c2m ok2m e2m hc2m => ?_
    have hp := hp.ext e2m; have hCe := hCe.ext e2m; have hsD := hsD.ext e2m; have hsumR := hsumR.ext e2m; have hnd3 := hnd3.ext e2m; have hnd4 := hnd4.ext e2m; have hnd5 := hnd5.ext e2m
    refine dag_ex_step (step_dMul ok2m hc2m hsumR) fun dtR tR oktR etR htR => ?_
    have hp := hp.ext etR; have hCe := hCe.ext etR; have hsD := hsD.ext etR; have hnd3 := hnd3.ext etR; have hnd4 := hnd4.ext etR; have hnd5 := hnd5.ext etR
    refine dag_ex_step (step_dMul oktR hCe.hgchi1 (hp.hy 1)) fun dg4 g1y2 okg4 eg4 hg1y2 => ?_
    have hp := hp.ext eg4; have hCe := hCe.ext eg4; have hsD := hsD.ext eg4; have htR := htR.ext eg4; have hnd3 := hnd3.ext eg4; have hnd4 := hnd4.ext eg4; have hnd5 := hnd5.ext eg4
    refine dag_ex_step (step_dAdd okg4 hCe.hgchi0 hg1y2) fun dc4 coef4 okc4 ec4 hcoef4 => ?_
    have hp := hp.ext ec4; have hCe := hCe.ext ec4; have hsD := hsD.ext ec4; have htR := htR.ext ec4; have hnd3 := hnd3.ext ec4; have hnd4 := hnd4.ext ec4; have hnd5 := hnd5.ext ec4
    refine dag_ex_step (step_dMul okc4 hcoef4 hnd4) fun dw4 w4 okw4 ew4 hw4 => ?_
    have hp := hp.ext ew4; have hCe := hCe.ext ew4; have hsD := hsD.ext ew4; have htR := htR.ext ew4; have hnd3 := hnd3.ext ew4; have hnd5 := hnd5.ext ew4
    refine dag_ex_step (step_dMul okw4 hCe.hgchi1 (hp.hy 5)) fun dg5 g1y6 okg5 eg5 hg1y6 => ?_
    have hp := hp.ext eg5; have hCe := hCe.ext eg5; have hsD := hsD.ext eg5; have htR := htR.ext eg5; have hnd3 := hnd3.ext eg5; have hnd5 := hnd5.ext eg5; have hw4 := hw4.ext eg5
    refine dag_ex_step (step_dAdd okg5 hCe.hgchi0 hg1y6) fun dc5 coef5 okc5 ec5 hcoef5 => ?_
    have hp := hp.ext ec5; have hCe := hCe.ext ec5; have hsD := hsD.ext ec5; have htR := htR.ext ec5; have hnd3 := hnd3.ext ec5; have hnd5 := hnd5.ext ec5; have hw4 := hw4.ext ec5
    refine dag_ex_step (step_dMul okc5 hcoef5 hnd5) fun dw5 w5 okw5 ew5 hw5 => ?_
    have hp := hp.ext ew5; have hCe := hCe.ext ew5; have hsD := hsD.ext ew5; have htR := htR.ext ew5; have hnd3 := hnd3.ext ew5; have hw4 := hw4.ext ew5
    refine dag_ex_step (step_dAdd okw5 hw4 hw5) fun dw45 w45 okw45 ew45 hw45 => ?_
    have hp := hp.ext ew45; have hCe := hCe.ext ew45; have hsD := hsD.ext ew45; have htR := htR.ext ew45; have hnd3 := hnd3.ext ew45
    have htail : ∀ (dW3 : DagB) (w3 : Nat),
        DagOK dW3 → DagExt dw45 dW3 →
        NodeEq dW3 w3 (fun x => (if lm1 then gchi0R + gchi1R * x 0 else 4 * mm1 / Real.pi) * gDih 3 x) →
        ∃ f, DagStep dW3 ((do
            let w345 ← dAdd w3 w45
            let subTot ← dAdd tR w345
            let c12th ← dRat (mkQR 1 12)
            let vol3r ← dMul sD c12th
            let c3_4 ← dRat (mkQR 3 4)
            let c6mm1 ← dMul c3_4 C.c8mm1
            let posBase ← dAdd vol3r c6mm1
            let g3f ← dSub posBase subTot
            if (cC.n != 0) = true then do
              let cNode ← dRat cC
              dAdd g3f cNode
            else pure g3f) dW3).1
          ((do
            let w345 ← dAdd w3 w45
            let subTot ← dAdd tR w345
            let c12th ← dRat (mkQR 1 12)
            let vol3r ← dMul sD c12th
            let c3_4 ← dRat (mkQR 3 4)
            let c6mm1 ← dMul c3_4 C.c8mm1
            let posBase ← dAdd vol3r c6mm1
            let g3f ← dSub posBase subTot
            if (cC.n != 0) = true then do
              let cNode ← dRat cC
              dAdd g3f cNode
            else pure g3f) dW3).2 f ∧
          ∀ x, (tBox root).mem x → f x = gamma3fTotal lm1 (qrToQ cC : ℝ) x := by
      intro dW3 w3 okW3 eW3 hw3
      have hCe := hCe.ext eW3; have hsD := hsD.ext eW3; have htR := htR.ext eW3; have hw45 := hw45.ext eW3
      refine dag_ex_step (step_dAdd okW3 hw3 hw45) fun dw345 w345 okw345 ew345 hw345 => ?_
      have hCe := hCe.ext ew345; have hsD := hsD.ext ew345; have htR := htR.ext ew345
      refine dag_ex_step (step_dAdd okw345 htR hw345) fun dSub subTot okSub eSub hsubTot => ?_
      have hCe := hCe.ext eSub; have hsD := hsD.ext eSub
      refine dag_ex_step (step_dRat okSub (mkQR 1 12)) fun d12 c12 ok12 e12 hc12 => ?_
      have hCe := hCe.ext e12; have hsD := hsD.ext e12; have hsubTot := hsubTot.ext e12
      refine dag_ex_step (step_dMul ok12 hsD hc12) fun dV3 vol3r okV3 eV3 hvol3r => ?_
      have hCe := hCe.ext eV3; have hsubTot := hsubTot.ext eV3
      refine dag_ex_step (step_dRat okV3 (mkQR 3 4)) fun d34 c34 ok34 e34 hc34 => ?_
      have hCe := hCe.ext e34; have hsubTot := hsubTot.ext e34; have hvol3r := hvol3r.ext e34
      refine dag_ex_step (step_dMul ok34 hc34 hCe.hc8mm1) fun d6m c6m ok6m e6m hc6m => ?_
      have hsubTot := hsubTot.ext e6m; have hvol3r := hvol3r.ext e6m
      refine dag_ex_step (step_dAdd ok6m hvol3r hc6m) fun dPB posBase okPB ePB hposBase => ?_
      have hsubTot := hsubTot.ext ePB
      refine dag_ex_step_top (step_dSub okPB hposBase hsubTot) fun dg3f g3f okg3f eg3f htopg3f hg3f => ?_
      have hslot := sigModeOK_slot hsig
      have htF_eq : ∀ (k : Fin 6) (x : Fin 6 → ℝ), (tBox root).mem x →
          tF k x =
          (let ysT : Fin 6 → ℝ := vec6 rD rD rD (x 0) (x 1) (x 5)
           let xsT : Fin 6 → ℝ := vec6 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
           let p := restDihPerm k.val
           let dx4 := deltaX4 (xsT (p 0)) (xsT (p 1)) (xsT (p 2)) (xsT (p 3)) (xsT (p 4)) (xsT (p 5))
           (-dx4) * (ysT (p 0) * twoSDR x)⁻¹) := by
        intro k x hx
        fin_cases k
        · rfl
        · rfl
        · rfl
        · have hy := ne_of_gt (hpos x hx).1
          simp only [tF, vec6, restDihPerm, Fin.isValue]
          have hdx : deltaX4 (x 0 * x 0) 2 (x 1 * x 1) 2 (x 5 * x 5) 2 =
              x 0 * x 0 * (x 1 * x 1 + x 5 * x 5 - x 0 * x 0) := by unfold deltaX4; ring
          rw [hdx]; exact y_cancel_inv hy
        · have hy := ne_of_gt (hpos x hx).2.1
          simp only [tF, vec6, restDihPerm, Fin.isValue]
          have hdx : deltaX4 (x 1 * x 1) 2 (x 5 * x 5) 2 (x 0 * x 0) 2 =
              x 1 * x 1 * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1) := by unfold deltaX4; ring
          rw [hdx]; exact y_cancel_inv hy
        · have hy := ne_of_gt (hpos x hx).2.2
          simp only [tF, vec6, restDihPerm, Fin.isValue]
          have hdx : deltaX4 (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2 =
              x 5 * x 5 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) := by unfold deltaX4; ring
          rw [hdx]; exact y_cancel_inv hy
      have hmode_g3f : ∀ (k : Fin 6) (x : Fin 6 → ℝ), (tBox root).mem x →
          gDih k x =
          (let ysT : Fin 6 → ℝ := vec6 rD rD rD (x 0) (x 1) (x 5)
           let xsT : Fin 6 → ℝ := vec6 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
           let p := restDihPerm k.val
           let dx4 := deltaX4 (xsT (p 0)) (xsT (p 1)) (xsT (p 2)) (xsT (p 3)) (xsT (p 4)) (xsT (p 5))
           Real.pi / 2 + Real.arctan (-dx4 * (ysT (p 0) * twoSDR x)⁻¹)) := by
        intro k x hx
        have hk := hslot k
        have hrp : 0 < rD := by dsimp only [rD]; positivity
        have hsd_nn : 0 ≤ twoSDR x := by dsimp only [twoSDR]; positivity
        dsimp only [gDih]
        rw [htF_eq k x hx]
        apply dih_mode_eq
        · intro h1; fin_cases k
          · dsimp only [vec6, Fin.isValue] at hk h1; simp only [↓reduceIte] at hk; rcases hk with h | h <;> (rw [h] at h1; exact absurd h1 (by decide))
          · dsimp only [vec6, Fin.isValue] at hk h1; simp only [↓reduceIte] at hk; rcases hk with h | h <;> (rw [h] at h1; exact absurd h1 (by decide))
          · dsimp only [vec6, Fin.isValue] at hk h1; simp only [↓reduceIte] at hk; rcases hk with h | h <;> (rw [h] at h1; exact absurd h1 (by decide))
          · have hdx := (hdx_pos x hx).1; have hy := (hpos x hx).1
            have hden : 0 ≤ x 0 * twoSDR x := by positivity
            have : -(deltaX4 (x 0 * x 0) 2 (x 1 * x 1) 2 (x 5 * x 5) 2) * (x 0 * twoSDR x)⁻¹ ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_le_of_lt this (by norm_num : (0 : ℝ) < 1)
          · have hdx := (hdx_pos x hx).2.1; have hy := (hpos x hx).2.1
            have hden : 0 ≤ x 1 * twoSDR x := by positivity
            have : -(deltaX4 (x 1 * x 1) 2 (x 5 * x 5) 2 (x 0 * x 0) 2) * (x 1 * twoSDR x)⁻¹ ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_le_of_lt this (by norm_num : (0 : ℝ) < 1)
          · have hdx := (hdx_pos x hx).2.2; have hy := (hpos x hx).2.2
            have hden : 0 ≤ x 5 * twoSDR x := by positivity
            have : -(deltaX4 (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2) * (x 5 * twoSDR x)⁻¹ ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_le_of_lt this (by norm_num : (0 : ℝ) < 1)
        · intro h0 h1; fin_cases k
          · have hdx := (hdx_neg x hx).1
            have hden : 0 ≤ rD * twoSDR x := by positivity
            have : 0 ≤ -(deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) * (rD * twoSDR x)⁻¹ :=
              mul_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) this
          · have hdx := (hdx_neg x hx).2.1
            have hden : 0 ≤ rD * twoSDR x := by positivity
            have : 0 ≤ -(deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0)) * (rD * twoSDR x)⁻¹ :=
              mul_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) this
          · have hdx := (hdx_neg x hx).2.2
            have hden : 0 ≤ rD * twoSDR x := by positivity
            have : 0 ≤ -(deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1)) * (rD * twoSDR x)⁻¹ :=
              mul_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) this
          · dsimp only [vec6, Fin.isValue] at hk h0 h1; simp only [Bool.false_eq_true, ↓reduceIte] at hk; rcases hk with h | h <;> [exact absurd h h0; exact absurd h h1]
          · dsimp only [vec6, Fin.isValue] at hk h0 h1; simp only [Bool.false_eq_true, ↓reduceIte] at hk; rcases hk with h | h <;> [exact absurd h h0; exact absurd h h1]
          · dsimp only [vec6, Fin.isValue] at hk h0 h1; simp only [Bool.false_eq_true, ↓reduceIte] at hk; rcases hk with h | h <;> [exact absurd h h0; exact absurd h h1]
      have hqr12 : (qrToQ (mkQR 1 2) : ℝ) = (1 / 2 : ℝ) := by rw [qrToQ_mkQR 1 2 (by omega)]; norm_num
      have hqr112 : (qrToQ (mkQR 1 12) : ℝ) = (1 / 12 : ℝ) := by rw [qrToQ_mkQR 1 12 (by omega)]; norm_num
      have hqr34 : (qrToQ (mkQR 3 4) : ℝ) = (3 / 4 : ℝ) := by rw [qrToQ_mkQR 3 4 (by omega)]; norm_num
      by_cases hcn : (cC.n != 0) = true
      · simp only [hcn, ↓reduceIte]
        dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
        have sc := step_dRat okg3f cC
        have sfin := step_dAdd sc.1 (hg3f.ext sc.2.1) sc.2.2.2
        refine ⟨_, ⟨sfin.1, sc.2.1.trans sfin.2.1, sfin.2.2.1, sfin.2.2.2⟩, fun x hx => ?_⟩
        rw [hqr12, hqr112, hqr34,
            hmode_g3f 0 x hx, hmode_g3f 1 x hx, hmode_g3f 2 x hx,
            hmode_g3f 3 x hx, hmode_g3f 4 x hx, hmode_g3f 5 x hx]
        exact g3f_final_alg lm1 (qrToQ cC : ℝ) _ _ _ _ _ _ _ (x 0) (x 1) (x 5)
      · simp only [Bool.not_eq_true] at hcn
        have hc0 : cC.n = 0 := by simpa using hcn
        have hcq0 : (qrToQ cC : ℝ) = 0 := by simp [qrToQ_def, hc0]
        simp only [hcn, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Pure.pure, Applicative.toPure, Monad.toApplicative]
        refine ⟨_, ⟨okg3f, DagExt.refl dg3f, htopg3f, hg3f⟩, fun x hx => ?_⟩
        rw [hqr12, hqr112, hqr34, hcq0,
            hmode_g3f 0 x hx, hmode_g3f 1 x hx, hmode_g3f 2 x hx,
            hmode_g3f 3 x hx, hmode_g3f 4 x hx, hmode_g3f 5 x hx]
        unfold gamma3fTotal
        simpa only [add_zero] using g3f_final_alg lm1 0 _ _ _ _ _ _ _ (x 0) (x 1) (x 5)
    cases hlm1 : lm1
    · simp only [hlm1, Bool.false_eq_true, ↓reduceIte] at htail ⊢
      refine dag_ex_step (step_dMul okw45 hCe.hc4mm1 hnd3) fun dw3 w3 okw3 ew3 hw3 => ?_
      exact htail dw3 w3 okw3 ew3 hw3
    · simp only [hlm1, ↓reduceIte] at htail ⊢
      refine dag_ex_step (step_dMul okw45 hCe.hgchi1 (hp.hy 0)) fun dg3 g1y1 okg3 eg3 hg1y1 => ?_
      have hCe := hCe.ext eg3; have hnd3 := hnd3.ext eg3
      refine dag_ex_step (step_dAdd okg3 hCe.hgchi0 hg1y1) fun dc3 coef3 okc3 ec3 hcoef3 => ?_
      have hnd3 := hnd3.ext ec3
      refine dag_ex_step (step_dMul okc3 hcoef3 hnd3) fun dw3 w3 okw3 ew3 hw3 => ?_
      exact htail dw3 w3 okw3 (eg3.trans (ec3.trans ew3)) hw3
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · unfold mkGamma3fFastAdapter at hnd
    split at hnd
    · exact (hbuild tags sqrts ‹_›).1 nd hnd
    · simp at hnd
  · unfold mkGamma3fFastAdapter at hne ⊢
    by_cases hsig : sigModeOK (vec6 true true true false false false) tags = true
    · simp only [hsig, ↓reduceIte]; exact (hbuild tags sqrts hsig).2
    · simp only [hsig, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne

end Kepler.Nli.Masters
