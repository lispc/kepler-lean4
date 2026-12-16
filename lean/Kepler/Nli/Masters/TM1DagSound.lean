/-
Kepler.Nli.Masters.TM1DagSound — Soundness of ALL 18 `TM1DagCore` Adapters (`M_T11_BOXB13`).

Re-exports `TM1DagBase`, `TM1DagPoly`, and `TM1DagSec`, and proves the 18 adapter soundness
theorems using linear-term `dag_step_bind` chains (zero exponential `isDefEq` blowup).

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.TM1DagPoly
public import Kepler.Nli.Masters.TM1DagSec

@[expose] public section

namespace Kepler.Nli.Masters

open OxI hiding idxGetG
open Kepler.Text
open OxI (idxGetG)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY vec6 mk2 mkc FoldI)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

private theorem idxGetG_cons_top {α : Type} (a : α) (l : List α) : idxGetG (a :: l) l.length = some a := by
  simp [idxGetG, OxI.nthOptG]

private theorem simple_runDag_sound (m : DagM Nat) (F : (Fin 6 → ℝ) → ℝ) (root : CBox6)
    (hm : ∀ sqrts, let r := m (DagB.init sqrts); DagStep (DagB.init sqrts) r.1 r.2 F) :
    (∀ (tags : Nat) (sqrts : List OxI.QR) nd, nd ∈ (fun (_ : Nat) (sqrts : List OxI.QR) => runDag m sqrts) tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ (tags : Nat) (sqrts : List OxI.QR), (fun (_ : Nat) (sqrts : List OxI.QR) => runDag m sqrts) tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI ((fun (_ : Nat) (sqrts : List OxI.QR) => runDag m sqrts) tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = F x) :=
  ⟨fun _ sqrts => (runDag_sound_of_step sqrts (hm sqrts)).1,
   fun _ sqrts _ => let ⟨ff, fs, hf, hfeq⟩ := (runDag_sound_of_step sqrts (hm sqrts)).2; ⟨ff, fs, hf, fun x _ => hfeq x⟩⟩

theorem mkTm1_3665Adapter_sound (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hd : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo : ∀ x, (tBox root).mem x →
      -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    (∀ tags sqrts nd, nd ∈ mkTm1_3665Adapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_3665Adapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_3665Adapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - 541 / 1000) := by
  have hbuild : ∀ sig (hsig : sig ≤ 1) s0 s1 s2 s3,
      let out := mkEulerTaumNodes qrZero (mkQR (-541) 1000) zeroVec6 sig s0 s1 s2 s3
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - 541 / 1000 := by
    intro sig hsig s0 s1 s2 s3
    set out := mkEulerTaumNodes qrZero (mkQR (-541) 1000) zeroVec6 sig s0 s1 s2 s3
    have hwf := revWF_mkEulerTaumNodes qrZero (mkQR (-541) 1000) zeroVec6 sig s0 s1 s2 s3
    obtain ⟨ff, fs, hfold, _, hff⟩ := fold_mkEulerTaumNodes_sigLe1 hpos hd hlo hu1 hu2 hu3 hea (mkQR (-541) 1000) sig hsig s0 s1 s2 s3
    have hne : out.reverse ≠ [] := by intro h; have h0 : out = [] := List.reverse_eq_nil_iff.mp h; dsimp only [out] at h0; rw [h0] at hfold; simp [FoldI] at hfold
    obtain ⟨hv, _, _, _, _⟩ := foldI_evalLpFunI_of_revWF hwf hne
    rw [List.reverse_reverse] at hv
    refine ⟨hv, ff, fs, hfold, fun x hx => ?_⟩
    rw [hff x hx, qrToQ_mkQR (-541) 1000 (by omega)]; push_cast; ring
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · match sqrts with
    | [s0, s1, s2, s3] =>
      by_cases hlt : 1 < tags
      · simp [mkTm1_3665Adapter, hlt] at hnd
      · simp only [mkTm1_3665Adapter, hlt, ↓reduceIte] at hnd
        exact (hbuild tags (by omega) s0 s1 s2 s3).1 nd hnd
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [mkTm1_3665Adapter] at hnd
  · match sqrts with
    | [s0, s1, s2, s3] =>
      by_cases hlt : 1 < tags
      · simp [mkTm1_3665Adapter, hlt] at hne
      · simp only [mkTm1_3665Adapter, hlt, ↓reduceIte]
        exact (hbuild tags (by omega) s0 s1 s2 s3).2
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne

theorem mkTm1_TaumMinusP3DAdapter_sound (mono3 : List Mono3Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hd : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo : ∀ x, (tBox root).mem x →
      -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    (∀ tags sqrts nd, nd ∈ mkTm1_TaumMinusP3DAdapter mono3 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_TaumMinusP3DAdapter mono3 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_TaumMinusP3DAdapter mono3 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - evalPoly3D mono3 x) := by
  have hbuild : ∀ sig (hsig : sig ≤ 1) s0 s1 s2 s3,
      let base := mkEulerTaumNodes qrZero qrZero zeroVec6 sig s0 s1 s2 s3
      let out := runDagFrom base (fun ti => do let p3 ← buildPoly3DM mono3; dSub ti p3) []
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - evalPoly3D mono3 x := by
    intro sig hsig s0 s1 s2 s3
    set base := mkEulerTaumNodes qrZero qrZero zeroVec6 sig s0 s1 s2 s3
    have hwf : revWF base.reverse = true := revWF_mkEulerTaumNodes qrZero qrZero zeroVec6 sig s0 s1 s2 s3
    obtain ⟨ft, fs0, hfold0, hinv0, hft_eq⟩ := fold_mkEulerTaumNodes_sigLe1 hpos hd hlo hu1 hu2 hu3 hea qrZero sig hsig s0 s1 s2 s3
    have hne : base ≠ [] := by intro h; dsimp only [base] at h; rw [h] at hfold0; simp [FoldI] at hfold0
    obtain ⟨hok0, hlen0, hnode0⟩ := nodeEq_of_foldI_base hwf hfold0 []
    have hp0 := preludeEq_of_lpPreludeInv hwf hfold0 hinv0 []
    have htop0 : NodeEq (DagB.initFrom base []) (base.length - 1) ft := by
      have hpos' : 0 < base.length := List.length_pos_iff_ne_nil.mpr hne
      apply hnode0 (base.length - 1) ft (by omega)
      have : base.length - 1 = fs0.length := by simp at hlen0; omega
      rw [this]; exact idxGetG_cons_top ft fs0
    let m : Nat → DagM Nat := fun ti => do let p3 ← buildPoly3DM mono3; dSub ti p3
    have hstep : let r := m (base.length - 1) (DagB.initFrom base [])
        DagStep (DagB.initFrom base []) r.1 r.2 (fun x => ft x - evalPoly3D mono3 x) := by
      refine dag_nstep_to_step_bind (buildPoly3DM_spec hok0 hp0 mono3 hdeg3) fun d1 p3 hd1 he1 hp3 => ?_
      exact step_dSub hd1 (htop0.ext he1) hp3
    obtain ⟨hv, ff, fs, hf, hff⟩ := runDagFrom_sound_of_step m [] hne hwf hstep
    refine ⟨hv, ff, fs, hf, fun x hx => ?_⟩
    rw [hff x, hft_eq x hx, qr_zero_eq qrZero rfl]; ring
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · match sqrts with
    | [s0, s1, s2, s3] =>
      by_cases hlt : 1 < tags
      · simp [mkTm1_TaumMinusP3DAdapter, hlt] at hnd
      · simp only [mkTm1_TaumMinusP3DAdapter, hlt, ↓reduceIte] at hnd
        exact (hbuild tags (by omega) s0 s1 s2 s3).1 nd hnd
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [mkTm1_TaumMinusP3DAdapter] at hnd
  · match sqrts with
    | [s0, s1, s2, s3] =>
      by_cases hlt : 1 < tags
      · simp [mkTm1_TaumMinusP3DAdapter, hlt] at hne
      · simp only [mkTm1_TaumMinusP3DAdapter, hlt, ↓reduceIte]
        exact (hbuild tags (by omega) s0 s1 s2 s3).2
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne

private theorem xrrM_spec {dC : DagB} (a b c : Fin 6) (hokC : DagOK dC) (hpC : PreludeEq dC) :
    let r := (do
      let sab ← dAdd (6 + a.val) (6 + b.val)
      let dm ← dSub sab (6 + c.val)
      let num ← dMul idxC4 dm
      let pab ← dMul a.val b.val
      let ipab ← dInv pab
      let q ← dMul num ipab
      let c8 ← dRat (mkQR 8 1)
      dSub c8 q) dC
    DagStep dC r.1 r.2 (fun x => xrr (x a) (x b) (x c)) := by
  refine dag_step_bind (step_dAdd hokC (hpC.hx a) (hpC.hx b)) fun d1 sab hd1 he1 hsab => ?_
  refine dag_step_bind (step_dSub hd1 hsab ((hpC.hx c).ext he1)) fun d2 dm hd2 he2 hdm => ?_
  have e2 := he1.trans he2
  refine dag_step_bind (step_dMul hd2 (hpC.hc4.ext e2) hdm) fun d3 num hd3 he3 hnum => ?_
  have e3 := e2.trans he3
  refine dag_step_bind (step_dMul hd3 ((hpC.hy a).ext e3) ((hpC.hy b).ext e3)) fun d4 pab hd4 he4 hpab => ?_
  refine dag_step_bind (step_dInv hd4 hpab) fun d5 ipab hd5 he5 hipab => ?_
  refine dag_step_bind (step_dMul hd5 (hnum.ext (he4.trans he5)) hipab) fun d6 q hd6 he6 hq => ?_
  refine dag_step_bind (step_dRat hd6 (mkQR 8 1)) fun d7 c8 hd7 he7 hc8 => ?_
  have s8 := step_dSub hd7 hc8 (hq.ext he7)
  exact ⟨s8.1, s8.2.1, s8.2.2.1, s8.2.2.2.congr fun x => by
    rw [qrToQ_mkQR 8 1 (by omega)]; unfold xrr
    by_cases hab : x a * x b = 0
    · have h2 : 2 * x a * x b = 0 := by linarith
      simp [hab, h2]
    · have h2 : 2 * x a * x b ≠ 0 := by intro h; apply hab; linarith
      field_simp; ring⟩

theorem mkTm1_Q5SlopeAdapter_sound (q5 : List Q5Entry) (root : CBox6)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3)
    (hnz_any : ∃ e ∈ q5, e.2.2.2.2.2.n ≠ 0) :
    (∀ tags sqrts nd, nd ∈ mkTm1_Q5SlopeAdapter q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_Q5SlopeAdapter q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_Q5SlopeAdapter q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = q5SlopeTarget q5 x) := by
  have hbuild : ∀ s0 s1 s2 s3,
      let out := mkTm1_Q5SlopeAdapter q5 0 [s0, s1, s2, s3]
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧ ∀ x, ff x = q5SlopeTarget q5 x := by
    intro s0 s1 s2 s3
    set base := lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24
    have hwf : revWF base.reverse = true := revWF_lpPreludeDelta s0 s1 s2 s3
    obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
    have hne : base ≠ [] := by simp [base, lpPreludeNodes]
    obtain ⟨hok0, hlen0', hnode0⟩ := nodeEq_of_foldI_base hwf hfold0 []
    have hp0 := preludeEq_of_lpPreludeInv hwf hfold0 hinv0.toLpPreludeInv []
    have hsD0 : NodeEq (DagB.initFrom base []) 45 (fun x => Real.sqrt (deltaXY x)) :=
      hnode0 45 _ (by omega) hinv0.hsqrtD
    let m : Nat → DagM Nat := fun _ => do
        let sDelta : Nat := 45
        let xrrN (a b c : Nat) : DagM Nat := do
          let xa := 6 + a; let xb := 6 + b; let xc := 6 + c
          let sab ← dAdd xa xb; let d ← dSub sab xc; let num ← dMul idxC4 d
          let pab ← dMul a b; let ipab ← dInv pab; let q ← dMul num ipab
          let c8 ← dRat (mkQR 8 1)
          dSub c8 q
        let v4 ← xrrN 1 2 3; let v5 ← xrrN 0 2 4; let v6 ← xrrN 0 1 5
        let r1 ← dRho 0; let r2 ← dRho 1; let r3 ← dRho 2
        let c8 ← dRat (mkQR 8 1); let c16 ← dRat (mkQR 16 1)
        let v5sq ← dMul v5 v5; let p1 ← dMul v5sq r2
        let dv64 ← dSub v6 v4; let dr31 ← dSub r3 r1; let dprod ← dMul dv64 dr31; let p2 ← dMul c8 dprod
        let t16r2 ← dMul c16 r2
        let v6m8 ← dSub v6 c8; let tv6 ← dMul v6m8 r3
        let v4m8 ← dSub v4 c8; let tv4 ← dMul v4m8 r1
        let tv46 ← dAdd tv6 tv4; let qIn ← dAdd t16r2 tv46
        let p3 ← dMul v5 qIn
        let p12 ← dAdd p1 p2; let p123 ← dSub p12 p3
        let cNeg4 ← dRat (mkQR (-4) 1)
        let num1Val ← dMul cNeg4 p123
        let ny2 ← dMul num1Val 1; let lhs ← dMul ny2 4
        let q5Val ← buildQ5M q5 0 1 2 4 5
        let c16m ← dSub c16 v5; let d1 ← dMul c16m sDelta; let d2 ← dMul v5 d1; let den ← dMul idxC2 d2
        let rhs ← dMul q5Val den
        dSub lhs rhs
    have hstep : let r := m (base.length - 1) (DagB.initFrom base [])
        DagStep (DagB.initFrom base []) r.1 r.2 (q5SlopeTarget q5) := by
      refine dag_step_bind (xrrM_spec 1 2 3 hok0 hp0) fun d1 v4 hd1 he1 hv4 => ?_
      refine dag_step_bind (xrrM_spec 0 2 4 hd1 (hp0.ext he1)) fun d2 v5 hd2 he2 hv5 => ?_
      have e2 := he1.trans he2
      refine dag_step_bind (xrrM_spec 0 1 5 hd2 (hp0.ext e2)) fun d3 v6 hd3 he3 hv6 => ?_
      have e3 := e2.trans he3; have hp3 := hp0.ext e3
      refine dag_step_bind (step_dRho hd3 hp3.hc1 hp3.hc2 hp3.hrhoSlope (hp3.hy 0)) fun d4 r1 hd4 he4 hr1 => ?_
      have hp4 := hp3.ext he4
      refine dag_step_bind (step_dRho hd4 hp4.hc1 hp4.hc2 hp4.hrhoSlope (hp4.hy 1)) fun d5 r2 hd5 he5 hr2 => ?_
      have hp5 := hp4.ext he5
      refine dag_step_bind (step_dRho hd5 hp5.hc1 hp5.hc2 hp5.hrhoSlope (hp5.hy 2)) fun d6 r3 hd6 he6 hr3 => ?_
      refine dag_step_bind (step_dRat hd6 (mkQR 8 1)) fun d7 c8 hd7 he7 hc8 => ?_
      refine dag_step_bind (step_dRat hd7 (mkQR 16 1)) fun d8 c16 hd8 he8 hc16 => ?_
      have e38 := he4.trans (he5.trans (he6.trans (he7.trans he8)))
      have e08 := e3.trans e38
      have hv4' := hv4.ext (he2.trans (he3.trans e38))
      have hv5' := hv5.ext (he3.trans e38)
      have hv6' := hv6.ext e38
      have hr1' := hr1.ext (he5.trans (he6.trans (he7.trans he8)))
      have hr2' := hr2.ext (he6.trans (he7.trans he8))
      have hr3' := hr3.ext (he7.trans he8)
      have hc8' : NodeEq d8 c8 (fun _ => (8 : ℝ)) := (hc8.ext he8).congr fun _ => by rw [qrToQ_mkQR 8 1 (by omega)]; norm_num
      have hc16' : NodeEq d8 c16 (fun _ => (16 : ℝ)) := hc16.congr fun _ => by rw [qrToQ_mkQR 16 1 (by omega)]; norm_num
      have hp8 := hp0.ext e08
      have hsD8 := hsD0.ext e08
      refine dag_step_bind (step_dMul hd8 hv5' hv5') fun d9 v5sq hd9 he9 hv5sq => ?_
      refine dag_step_bind (step_dMul hd9 hv5sq (hr2'.ext he9)) fun d10 p1 hd10 he10 hp1 => ?_
      have e8_10 := he9.trans he10
      refine dag_step_bind (step_dSub hd10 (hv6'.ext e8_10) (hv4'.ext e8_10)) fun d11 dv64 hd11 he11 hdv64 => ?_
      have e8_11 := e8_10.trans he11
      refine dag_step_bind (step_dSub hd11 (hr3'.ext e8_11) (hr1'.ext e8_11)) fun d12 dr31 hd12 he12 hdr31 => ?_
      refine dag_step_bind (step_dMul hd12 (hdv64.ext he12) hdr31) fun d13 dprod hd13 he13 hdprod => ?_
      have e8_13 := e8_11.trans (he12.trans he13)
      refine dag_step_bind (step_dMul hd13 (hc8'.ext e8_13) hdprod) fun d14 p2 hd14 he14 hp2 => ?_
      have e8_14 := e8_13.trans he14
      refine dag_step_bind (step_dMul hd14 (hc16'.ext e8_14) (hr2'.ext e8_14)) fun d15 t16r2 hd15 he15 ht16r2 => ?_
      have e8_15 := e8_14.trans he15
      refine dag_step_bind (step_dSub hd15 (hv6'.ext e8_15) (hc8'.ext e8_15)) fun d16 v6m8 hd16 he16 hv6m8 => ?_
      have e8_16 := e8_15.trans he16
      refine dag_step_bind (step_dMul hd16 hv6m8 (hr3'.ext e8_16)) fun d17 tv6 hd17 he17 htv6 => ?_
      have e8_17 := e8_16.trans he17
      refine dag_step_bind (step_dSub hd17 (hv4'.ext e8_17) (hc8'.ext e8_17)) fun d18 v4m8 hd18 he18 hv4m8 => ?_
      have e8_18 := e8_17.trans he18
      refine dag_step_bind (step_dMul hd18 hv4m8 (hr1'.ext e8_18)) fun d19 tv4 hd19 he19 htv4 => ?_
      refine dag_step_bind (step_dAdd hd19 (htv6.ext (he18.trans he19)) htv4) fun d20 tv46 hd20 he20 htv46 => ?_
      have e15_20 := he16.trans (he17.trans (he18.trans (he19.trans he20)))
      refine dag_step_bind (step_dAdd hd20 (ht16r2.ext e15_20) htv46) fun d21 qIn hd21 he21 hqIn => ?_
      have e8_21 := e8_15.trans (e15_20.trans he21)
      refine dag_step_bind (step_dMul hd21 (hv5'.ext e8_21) hqIn) fun d22 p3 hd22 he22 hp3' => ?_
      have e14_22 := he15.trans (e15_20.trans (he21.trans he22))
      have e10_22 := he11.trans (he12.trans (he13.trans (he14.trans e14_22)))
      refine dag_step_bind (step_dAdd hd22 (hp1.ext e10_22) (hp2.ext e14_22)) fun d23 p12 hd23 he23 hp12 => ?_
      refine dag_step_bind (step_dSub hd23 hp12 (hp3'.ext he23)) fun d24 p123 hd24 he24 hp123 => ?_
      refine dag_step_bind (step_dRat hd24 (mkQR (-4) 1)) fun d25 cN4 hd25 he25 hcN4 => ?_
      refine dag_step_bind (step_dMul hd25 hcN4 (hp123.ext he25)) fun d26 num1V hd26 he26 hnum1V => ?_
      have e8_26 := e8_21.trans (he22.trans (he23.trans (he24.trans (he25.trans he26))))
      refine dag_step_bind (step_dMul hd26 hnum1V ((hp8.hy 1).ext e8_26)) fun d27 ny2 hd27 he27 hny2 => ?_
      have e8_27 := e8_26.trans he27
      refine dag_step_bind (step_dMul hd27 hny2 ((hp8.hy 4).ext e8_27)) fun d28 lhs hd28 he28 hlhs => ?_
      have e8_28 := e8_27.trans he28
      refine dag_step_bind (buildQ5M_spec hd28 (hp8.ext e8_28) q5 0 1 2 4 5 hdeg5 hnz_any) fun d29 q5V hd29 he29 hq5V => ?_
      have e8_29 := e8_28.trans he29
      refine dag_step_bind (step_dSub hd29 (hc16'.ext e8_29) (hv5'.ext e8_29)) fun d30 c16m hd30 he30 hc16m => ?_
      have e8_30 := e8_29.trans he30
      refine dag_step_bind (step_dMul hd30 hc16m (hsD8.ext e8_30)) fun d31 dd1 hd31 he31 hdd1 => ?_
      have e8_31 := e8_30.trans he31
      refine dag_step_bind (step_dMul hd31 (hv5'.ext e8_31) hdd1) fun d32 dd2 hd32 he32 hdd2 => ?_
      have e8_32 := e8_31.trans he32
      refine dag_step_bind (step_dMul hd32 (hp8.hc2.ext e8_32) hdd2) fun d33 den hd33 he33 hden => ?_
      have e29_33 := he30.trans (he31.trans (he32.trans he33))
      refine dag_step_bind (step_dMul hd33 (hq5V.ext e29_33) hden) fun d34 rhs hd34 he34 hrhs => ?_
      have sFin := step_dSub hd34 (hlhs.ext (he29.trans (e29_33.trans he34))) hrhs
      exact ⟨sFin.1, sFin.2.1, sFin.2.2.1, sFin.2.2.2.congr fun _ => by
        rw [qrToQ_mkQR (-4) 1 (by omega)]; unfold q5SlopeTarget num1; push_cast; ring⟩
    exact runDagFrom_sound_of_step m [] hne hwf hstep
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · match sqrts with
    | [s0, s1, s2, s3] => exact (hbuild s0 s1 s2 s3).1 nd hnd
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [mkTm1_Q5SlopeAdapter] at hnd
  · match sqrts with
    | [s0, s1, s2, s3] =>
      obtain ⟨ff, fs, hf, hfeq⟩ := (hbuild s0 s1 s2 s3).2
      exact ⟨ff, fs, hf, fun x _ => hfeq x⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne

theorem mkTm1_Q5PosAdapter_sound (q5 : List Q5Entry) (root : CBox6)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3)
    (hnz_any : ∃ e ∈ q5, e.2.2.2.2.2.n ≠ 0) :
    (∀ tags sqrts nd, nd ∈ mkTm1_Q5PosAdapter q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_Q5PosAdapter q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_Q5PosAdapter q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalQ5 q5 (x 0) (x 1) (x 2) (x 4) (x 5)) :=
  simple_runDag_sound _ _ root fun sqrts => buildQ5M_spec (dagInit_ok sqrts) (preludeEq_init sqrts) q5 0 1 2 4 5 hdeg5 hnz_any

theorem mkTm1_D126Gt0Adapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkTm1_D126Gt0Adapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_D126Gt0Adapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_D126Gt0Adapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = delta126H0Target x) :=
  simple_runDag_sound _ _ root fun sqrts => buildDelta126H0M_spec (dagInit_ok sqrts) (preludeEq_init sqrts)

theorem mkTm1_D126Lt0Adapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkTm1_D126Lt0Adapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_D126Lt0Adapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_D126Lt0Adapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = -delta126H0Target x) :=
  simple_runDag_sound _ _ root fun sqrts => by
    refine dag_step_bind (buildDelta126H0M_spec (dagInit_ok sqrts) (preludeEq_init sqrts)) fun d1 n1 hd1 he1 hn1 => ?_
    exact step_dNeg hd1 ((preludeEq_init sqrts).hc0.ext he1) hn1

theorem mkTm1_D126Gt20Adapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkTm1_D126Gt20Adapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_D126Gt20Adapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_D126Gt20Adapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = delta126H0Target x - 20) :=
  simple_runDag_sound _ _ root fun sqrts => by
    refine dag_step_bind (buildDelta126H0M_spec (dagInit_ok sqrts) (preludeEq_init sqrts)) fun d1 n1 hd1 _ hn1 => ?_
    refine dag_step_bind (step_dRat hd1 (mkQR 20 1)) fun d2 c20 hd2 he2 hc20 => ?_
    have s3 := step_dSub hd2 (hn1.ext he2) hc20
    exact ⟨s3.1, s3.2.1, s3.2.2.1, s3.2.2.2.congr fun _ => by rw [qrToQ_mkQR 20 1 (by omega)]; norm_num⟩

theorem mkTm1_D126Lt20Adapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkTm1_D126Lt20Adapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_D126Lt20Adapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_D126Lt20Adapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = 20 - delta126H0Target x) :=
  simple_runDag_sound _ _ root fun sqrts => by
    refine dag_step_bind (step_dRat (dagInit_ok sqrts) (mkQR 20 1)) fun d1 c20 hd1 he1 hc20 => ?_
    refine dag_step_bind (buildDelta126H0M_spec hd1 ((preludeEq_init sqrts).ext he1)) fun d2 n2 hd2 he2 hn2 => ?_
    have s3 := step_dSub hd2 (hc20.ext he2) hn2
    exact ⟨s3.1, s3.2.1, s3.2.2.1, s3.2.2.2.congr fun _ => by rw [qrToQ_mkQR 20 1 (by omega)]; norm_num⟩

theorem mkTm1_D135Gt20Adapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkTm1_D135Gt20Adapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_D135Gt20Adapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_D135Gt20Adapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = delta135H0Target x - 20) :=
  simple_runDag_sound _ _ root fun sqrts => by
    refine dag_step_bind (buildDelta135H0M_spec (dagInit_ok sqrts) (preludeEq_init sqrts)) fun d1 n1 hd1 _ hn1 => ?_
    refine dag_step_bind (step_dRat hd1 (mkQR 20 1)) fun d2 c20 hd2 he2 hc20 => ?_
    have s3 := step_dSub hd2 (hn1.ext he2) hc20
    exact ⟨s3.1, s3.2.1, s3.2.2.1, s3.2.2.2.congr fun _ => by rw [qrToQ_mkQR 20 1 (by omega)]; norm_num⟩

theorem mkTm1_D135Lt20Adapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkTm1_D135Lt20Adapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_D135Lt20Adapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_D135Lt20Adapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = 20 - delta135H0Target x) :=
  simple_runDag_sound _ _ root fun sqrts => by
    refine dag_step_bind (step_dRat (dagInit_ok sqrts) (mkQR 20 1)) fun d1 c20 hd1 he1 hc20 => ?_
    refine dag_step_bind (buildDelta135H0M_spec hd1 ((preludeEq_init sqrts).ext he1)) fun d2 n2 hd2 he2 hn2 => ?_
    have s3 := step_dSub hd2 (hc20.ext he2) hn2
    exact ⟨s3.1, s3.2.1, s3.2.2.1, s3.2.2.2.congr fun _ => by rw [qrToQ_mkQR 20 1 (by omega)]; norm_num⟩

theorem mkTm1_D135Lt260Adapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkTm1_D135Lt260Adapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_D135Lt260Adapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_D135Lt260Adapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = 260 - delta135H0Target x) :=
  simple_runDag_sound _ _ root fun sqrts => by
    refine dag_step_bind (step_dRat (dagInit_ok sqrts) (mkQR 260 1)) fun d1 c260 hd1 he1 hc260 => ?_
    refine dag_step_bind (buildDelta135H0M_spec hd1 ((preludeEq_init sqrts).ext he1)) fun d2 n2 hd2 he2 hn2 => ?_
    have s3 := step_dSub hd2 (hc260.ext he2) hn2
    exact ⟨s3.1, s3.2.1, s3.2.2.1, s3.2.2.2.congr fun _ => by rw [qrToQ_mkQR 260 1 (by omega)]; norm_num⟩

theorem mkTm1_5708MainAdapter_sound (mono3 : List Mono3Entry) (q5 : List Q5Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    (∀ tags sqrts nd, nd ∈ mkTm1_5708MainAdapter mono3 q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_5708MainAdapter mono3 q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_5708MainAdapter mono3 q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalTaumLb mono3 q5 x - 563 / 1000) :=
  simple_runDag_sound _ _ root fun sqrts => by
    refine dag_step_bind (buildTaumLbM_spec (dagInit_ok sqrts) (preludeEq_init sqrts) mono3 q5 hdeg3 hdeg5) fun d1 lb hd1 _ hlb => ?_
    refine dag_step_bind (step_dRat hd1 (mkQR 563 1000)) fun d2 c hd2 he2 hc => ?_
    have s3 := step_dSub hd2 (hlb.ext he2) hc
    exact ⟨s3.1, s3.2.1, s3.2.2.1, s3.2.2.2.congr fun _ => by rw [qrToQ_mkQR 563 1000 (by omega)]; push_cast; ring⟩

theorem mkTm1_5546MainAdapter_sound (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hd : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo : ∀ x, (tBox root).mem x →
      -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    (∀ tags sqrts nd, nd ∈ mkTm1_5546MainAdapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_5546MainAdapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_5546MainAdapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - 496 / 1000 + flatTerm2Target 0 0 1 5 false x) := by
  have hbuild : ∀ sig (hsig : sig ≤ 1) s0 s1 s2 s3 rem,
      let base := mkEulerTaumNodes qrZero (mkQR (-496) 1000) zeroVec6 sig s0 s1 s2 s3
      let out := runDagFrom base (fun ti => do let ft ← buildFlatTerm2M qrZero 6 7 11; dAdd ti ft) rem
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - 496 / 1000 + flatTerm2Target 0 0 1 5 false x := by
    intro sig hsig s0 s1 s2 s3 rem
    set base := mkEulerTaumNodes qrZero (mkQR (-496) 1000) zeroVec6 sig s0 s1 s2 s3
    have hwf := revWF_mkEulerTaumNodes qrZero (mkQR (-496) 1000) zeroVec6 sig s0 s1 s2 s3
    obtain ⟨ft, fs0, hfold0, hinv0, hft_eq⟩ := fold_mkEulerTaumNodes_sigLe1 hpos hd hlo hu1 hu2 hu3 hea (mkQR (-496) 1000) sig hsig s0 s1 s2 s3
    have hne : base ≠ [] := by intro h; dsimp only [base] at h; rw [h] at hfold0; simp [FoldI] at hfold0
    obtain ⟨hok0, hlen0, hnode0⟩ := nodeEq_of_foldI_base hwf hfold0 rem
    have hp0 := preludeEq_of_lpPreludeInv hwf hfold0 hinv0 rem
    have htop0 : NodeEq (DagB.initFrom base rem) (base.length - 1) ft := by
      have hpos' : 0 < base.length := List.length_pos_iff_ne_nil.mpr hne
      dsimp only [base] at hpos' ⊢
      apply hnode0 (base.length - 1) ft (by dsimp only [base]; omega)
      rw [show base.length - 1 = fs0.length by dsimp only [base]; simp at hlen0; omega]; exact idxGetG_cons_top ft fs0
    let m : Nat → DagM Nat := fun ti => do let ft' ← buildFlatTerm2M qrZero 6 7 11; dAdd ti ft'
    have hstep : let r := m (base.length - 1) (DagB.initFrom base rem)
        DagStep (DagB.initFrom base rem) r.1 r.2 (fun x => ft x + flatTerm2Target (qrToQ qrZero : ℝ) 0 1 5 false x) := by
      refine dag_step_bind (buildFlatTerm2M_spec hok0 hp0 qrZero 0 1 5 false) fun d1 ft' hd1 he1 hft' => ?_
      exact step_dAdd hd1 (htop0.ext he1) hft'
    obtain ⟨hv, ff, fs, hf, hff⟩ := runDagFrom_sound_of_step m rem hne hwf hstep
    refine ⟨hv, ff, fs, hf, fun x hx => ?_⟩
    rw [hff x, hft_eq x hx, qrToQ_mkQR (-496) 1000 (by omega), qr_zero_eq qrZero rfl]; norm_num; ring
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · match sqrts with
    | s0 :: s1 :: s2 :: s3 :: rem =>
      by_cases hlt : 1 < tags
      · simp [mkTm1_5546MainAdapter, hlt] at hnd
      · simp only [mkTm1_5546MainAdapter, hlt, ↓reduceIte] at hnd
        exact (hbuild tags (by omega) s0 s1 s2 s3 rem).1 nd hnd
    | [] | [_] | [_, _] | [_, _, _] => simp [mkTm1_5546MainAdapter] at hnd
  · match sqrts with
    | s0 :: s1 :: s2 :: s3 :: rem =>
      by_cases hlt : 1 < tags
      · simp [mkTm1_5546MainAdapter, hlt] at hne
      · simp only [mkTm1_5546MainAdapter, hlt, ↓reduceIte]
        exact (hbuild tags (by omega) s0 s1 s2 s3 rem).2
    | [] | [_] | [_, _] | [_, _, _] => exact absurd rfl hne

theorem mkTm1_7903MainAdapter_sound (mono3 : List Mono3Entry) (q5 : List Q5Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    (∀ tags sqrts nd, nd ∈ mkTm1_7903MainAdapter mono3 q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_7903MainAdapter mono3 q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_7903MainAdapter mono3 q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalTaumLb mono3 q5 x + mud126_2Target x - sol0 - 496 / 1000) :=
  simple_runDag_sound _ _ root fun sqrts => by
    have hp := preludeEq_init sqrts
    refine dag_step_bind (buildTaumLbM_spec (dagInit_ok sqrts) hp mono3 q5 hdeg3 hdeg5) fun d1 lb hd1 he1 hlb => ?_
    refine dag_step_bind (buildMud126_2M_spec hd1 (hp.ext he1)) fun d2 m hd2 he2 hm => ?_
    refine dag_step_bind (step_dAdd hd2 (hlb.ext he2) hm) fun d3 s1 hd3 he3 hs1 => ?_
    refine dag_step_bind (step_dSub hd3 hs1 (hp.hsol0.ext (he1.trans (he2.trans he3)))) fun d4 s2 hd4 he4 hs2 => ?_
    refine dag_step_bind (step_dRat hd4 (mkQR 496 1000)) fun d5 c hd5 he5 hc => ?_
    have s6 := step_dSub hd5 (hs2.ext he5) hc
    exact ⟨s6.1, s6.2.1, s6.2.2.1, s6.2.2.2.congr fun _ => by rw [qrToQ_mkQR 496 1000 (by omega)]; push_cast; ring⟩

theorem mkTm1_2320MainAdapter_sound (mono3 : List Mono3Entry) (q5 : List Q5Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    (∀ tags sqrts nd, nd ∈ mkTm1_2320MainAdapter mono3 q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_2320MainAdapter mono3 q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_2320MainAdapter mono3 q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalTaumLb mono3 q5 x + mud135_2Target x - sol0 - 563 / 1000) :=
  simple_runDag_sound _ _ root fun sqrts => by
    have hp := preludeEq_init sqrts
    refine dag_step_bind (buildTaumLbM_spec (dagInit_ok sqrts) hp mono3 q5 hdeg3 hdeg5) fun d1 lb hd1 he1 hlb => ?_
    refine dag_step_bind (buildMud135_2M_spec hd1 (hp.ext he1)) fun d2 m hd2 he2 hm => ?_
    refine dag_step_bind (step_dAdd hd2 (hlb.ext he2) hm) fun d3 s1 hd3 he3 hs1 => ?_
    refine dag_step_bind (step_dSub hd3 hs1 (hp.hsol0.ext (he1.trans (he2.trans he3)))) fun d4 s2 hd4 he4 hs2 => ?_
    refine dag_step_bind (step_dRat hd4 (mkQR 563 1000)) fun d5 c hd5 he5 hc => ?_
    have s6 := step_dSub hd5 (hs2.ext he5) hc
    exact ⟨s6.1, s6.2.1, s6.2.2.1, s6.2.2.2.congr fun _ => by rw [qrToQ_mkQR 563 1000 (by omega)]; push_cast; ring⟩

theorem mkTm1_7997MainAdapter_sound (mono3 : List Mono3Entry) (q5 : List Q5Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    (∀ tags sqrts nd, nd ∈ mkTm1_7997MainAdapter mono3 q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_7997MainAdapter mono3 q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_7997MainAdapter mono3 q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalTaumLb mono3 q5 x + (mud126_2Target x + mud135_2Target x) - 2 * sol0 - 616 / 1000) :=
  simple_runDag_sound _ _ root fun sqrts => by
    have hp := preludeEq_init sqrts
    refine dag_step_bind (buildTaumLbM_spec (dagInit_ok sqrts) hp mono3 q5 hdeg3 hdeg5) fun d1 lb hd1 he1 hlb => ?_
    refine dag_step_bind (buildMud126_2M_spec hd1 (hp.ext he1)) fun d2 m1 hd2 he2 hm1 => ?_
    refine dag_step_bind (buildMud135_2M_spec hd2 (hp.ext (he1.trans he2))) fun d3 m2 hd3 he3 hm2 => ?_
    refine dag_step_bind (step_dAdd hd3 (hm1.ext he3) hm2) fun d4 m12 hd4 he4 hm12 => ?_
    refine dag_step_bind (step_dAdd hd4 (hlb.ext (he2.trans (he3.trans he4))) hm12) fun d5 s1 hd5 he5 hs1 => ?_
    have e5 := he1.trans (he2.trans (he3.trans (he4.trans he5)))
    refine dag_step_bind (step_dMul hd5 (hp.hc2.ext e5) (hp.hsol0.ext e5)) fun d6 twoSol hd6 he6 htwoSol => ?_
    refine dag_step_bind (step_dSub hd6 (hs1.ext he6) htwoSol) fun d7 s2 hd7 he7 hs2 => ?_
    refine dag_step_bind (step_dRat hd7 (mkQR 616 1000)) fun d8 c hd8 he8 hc => ?_
    have s9 := step_dSub hd8 (hs2.ext he8) hc
    exact ⟨s9.1, s9.2.1, s9.2.2.1, s9.2.2.2.congr fun _ => by rw [qrToQ_mkQR 616 1000 (by omega)]; push_cast; ring⟩

theorem mkTm1_5429MainAdapter_sound (mono3 : List Mono3Entry) (q5 : List Q5Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    (∀ tags sqrts nd, nd ∈ mkTm1_5429MainAdapter mono3 q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_5429MainAdapter mono3 q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_5429MainAdapter mono3 q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalTaumLb mono3 q5 x + mud135_2Target x - sol0 - 616 / 1000) :=
  simple_runDag_sound _ _ root fun sqrts => by
    have hp := preludeEq_init sqrts
    refine dag_step_bind (buildTaumLbM_spec (dagInit_ok sqrts) hp mono3 q5 hdeg3 hdeg5) fun d1 lb hd1 he1 hlb => ?_
    refine dag_step_bind (buildMud135_2M_spec hd1 (hp.ext he1)) fun d2 m hd2 he2 hm => ?_
    refine dag_step_bind (step_dAdd hd2 (hlb.ext he2) hm) fun d3 s1 hd3 he3 hs1 => ?_
    refine dag_step_bind (step_dSub hd3 hs1 (hp.hsol0.ext (he1.trans (he2.trans he3)))) fun d4 s2 hd4 he4 hs2 => ?_
    refine dag_step_bind (step_dRat hd4 (mkQR 616 1000)) fun d5 c hd5 he5 hc => ?_
    have s6 := step_dSub hd5 (hs2.ext he5) hc
    exact ⟨s6.1, s6.2.1, s6.2.2.1, s6.2.2.2.congr fun _ => by rw [qrToQ_mkQR 616 1000 (by omega)]; push_cast; ring⟩

theorem mkTm1_2565MainAdapter_sound (mono3 : List Mono3Entry) (q5 : List Q5Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    (∀ tags sqrts nd, nd ∈ mkTm1_2565MainAdapter mono3 q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_2565MainAdapter mono3 q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_2565MainAdapter mono3 q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalTaumLb mono3 q5 x + (flatTerm2Target 0 0 1 5 false x + mud135_2Target x) - sol0 - 616 / 1000) :=
  simple_runDag_sound _ _ root fun sqrts => by
    have hp := preludeEq_init sqrts
    refine dag_step_bind (buildTaumLbM_spec (dagInit_ok sqrts) hp mono3 q5 hdeg3 hdeg5) fun d1 lb hd1 he1 hlb => ?_
    refine dag_step_bind (buildFlatTerm2M_spec hd1 (hp.ext he1) qrZero 0 1 5 false) fun d2 ft hd2 he2 hft => ?_
    refine dag_step_bind (buildMud135_2M_spec hd2 (hp.ext (he1.trans he2))) fun d3 m hd3 he3 hm => ?_
    refine dag_step_bind (step_dAdd hd3 (hft.ext he3) hm) fun d4 fm hd4 he4 hfm => ?_
    refine dag_step_bind (step_dAdd hd4 (hlb.ext (he2.trans (he3.trans he4))) hfm) fun d5 s1 hd5 he5 hs1 => ?_
    have e5 := he1.trans (he2.trans (he3.trans (he4.trans he5)))
    refine dag_step_bind (step_dSub hd5 hs1 (hp.hsol0.ext e5)) fun d6 s2 hd6 he6 hs2 => ?_
    refine dag_step_bind (step_dRat hd6 (mkQR 616 1000)) fun d7 c hd7 he7 hc => ?_
    have s8 := step_dSub hd7 (hs2.ext he7) hc
    exact ⟨s8.1, s8.2.1, s8.2.2.1, s8.2.2.2.congr fun _ => by rw [qrToQ_mkQR 616 1000 (by omega), qr_zero_eq qrZero rfl]; push_cast; ring⟩

theorem mkTm1_1948MainAdapter_sound (mono3 : List Mono3Entry) (q5 : List Q5Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    (∀ tags sqrts nd, nd ∈ mkTm1_1948MainAdapter mono3 q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_1948MainAdapter mono3 q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_1948MainAdapter mono3 q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalTaumLb mono3 q5 x + (flatTerm2Target 0 0 1 5 false x + mud135_2h0SecTarget x) - 616 / 1000) :=
  simple_runDag_sound _ _ root fun sqrts => by
    have hp := preludeEq_init sqrts
    refine dag_step_bind (buildTaumLbM_spec (dagInit_ok sqrts) hp mono3 q5 hdeg3 hdeg5) fun d1 lb hd1 he1 hlb => ?_
    refine dag_step_bind (buildFlatTerm2M_spec hd1 (hp.ext he1) qrZero 0 1 5 false) fun d2 ft hd2 he2 hft => ?_
    refine dag_step_bind (buildMud135_2h0SecM_spec hd2 (hp.ext (he1.trans he2))) fun d3 m hd3 he3 hm => ?_
    refine dag_step_bind (step_dAdd hd3 (hft.ext he3) hm) fun d4 fm hd4 he4 hfm => ?_
    refine dag_step_bind (step_dAdd hd4 (hlb.ext (he2.trans (he3.trans he4))) hfm) fun d5 s1 hd5 he5 hs1 => ?_
    refine dag_step_bind (step_dRat hd5 (mkQR 616 1000)) fun d6 c hd6 he6 hc => ?_
    have s7 := step_dSub hd6 (hs1.ext he6) hc
    exact ⟨s7.1, s7.2.1, s7.2.2.1, s7.2.2.2.congr fun _ => by rw [qrToQ_mkQR 616 1000 (by omega), qr_zero_eq qrZero rfl]; push_cast; ring⟩

theorem mkTm1_8875MainAdapter_sound (mono3 : List Mono3Entry) (q5 : List Q5Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    (∀ tags sqrts nd, nd ∈ mkTm1_8875MainAdapter mono3 q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_8875MainAdapter mono3 q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_8875MainAdapter mono3 q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalTaumLb mono3 q5 x + (flatTerm2Target 20 0 2 4 false x + (lin135Target x + mud126_2h0SecTarget x)) - 616 / 1000) :=
  simple_runDag_sound _ _ root fun sqrts => by
    have hp := preludeEq_init sqrts
    refine dag_step_bind (buildTaumLbM_spec (dagInit_ok sqrts) hp mono3 q5 hdeg3 hdeg5) fun d1 lb hd1 he1 hlb => ?_
    refine dag_step_bind (buildFlatTerm2M_spec hd1 (hp.ext he1) (mkQR 20 1) 0 2 4 false) fun d2 ft hd2 he2 hft => ?_
    refine dag_step_bind (buildLin135M_spec hd2 (hp.ext (he1.trans he2))) fun d3 ln hd3 he3 hln => ?_
    refine dag_step_bind (buildMud126_2h0SecM_spec hd3 (hp.ext (he1.trans (he2.trans he3)))) fun d4 m hd4 he4 hm => ?_
    refine dag_step_bind (step_dAdd hd4 (hln.ext he4) hm) fun d5 lm hd5 he5 hlm => ?_
    refine dag_step_bind (step_dAdd hd5 (hft.ext (he3.trans (he4.trans he5))) hlm) fun d6 flm hd6 he6 hflm => ?_
    refine dag_step_bind (step_dAdd hd6 (hlb.ext (he2.trans (he3.trans (he4.trans (he5.trans he6))))) hflm) fun d7 s1 hd7 he7 hs1 => ?_
    refine dag_step_bind (step_dRat hd7 (mkQR 616 1000)) fun d8 c hd8 he8 hc => ?_
    have s9 := step_dSub hd8 (hs1.ext he8) hc
    exact ⟨s9.1, s9.2.1, s9.2.2.1, s9.2.2.2.congr fun _ => by rw [qrToQ_mkQR 616 1000 (by omega), qrToQ_mkQR 20 1 (by omega)]; norm_num⟩

theorem mkTm1_1586LbAdapter_sound (mono3 : List Mono3Entry) (q5 : List Q5Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    (∀ tags sqrts nd, nd ∈ mkTm1_1586LbAdapter mono3 q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_1586LbAdapter mono3 q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_1586LbAdapter mono3 q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalTaumLb mono3 q5 x + (flatTerm2Target 20 0 2 4 false x + lin135Target x) - 616 / 1000) :=
  simple_runDag_sound _ _ root fun sqrts => by
    have hp := preludeEq_init sqrts
    refine dag_step_bind (buildTaumLbM_spec (dagInit_ok sqrts) hp mono3 q5 hdeg3 hdeg5) fun d1 lb hd1 he1 hlb => ?_
    refine dag_step_bind (buildFlatTerm2M_spec hd1 (hp.ext he1) (mkQR 20 1) 0 2 4 false) fun d2 ft hd2 he2 hft => ?_
    refine dag_step_bind (buildLin135M_spec hd2 (hp.ext (he1.trans he2))) fun d3 ln hd3 he3 hln => ?_
    refine dag_step_bind (step_dAdd hd3 (hft.ext he3) hln) fun d4 fl hd4 he4 hfl => ?_
    refine dag_step_bind (step_dAdd hd4 (hlb.ext (he2.trans (he3.trans he4))) hfl) fun d5 s1 hd5 he5 hs1 => ?_
    refine dag_step_bind (step_dRat hd5 (mkQR 616 1000)) fun d6 c hd6 he6 hc => ?_
    have s7 := step_dSub hd6 (hs1.ext he6) hc
    exact ⟨s7.1, s7.2.1, s7.2.2.1, s7.2.2.2.congr fun _ => by rw [qrToQ_mkQR 616 1000 (by omega), qrToQ_mkQR 20 1 (by omega)]; norm_num⟩

theorem mkTm1_1586ExactAdapter_sound (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hd : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo : ∀ x, (tBox root).mem x →
      -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    (∀ tags sqrts nd, nd ∈ mkTm1_1586ExactAdapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_1586ExactAdapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_1586ExactAdapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - 616 / 1000 + (flatTerm2Target 20 0 2 4 false x + lin135Target x)) := by
  have hbuild : ∀ sig (hsig : sig ≤ 1) s0 s1 s2 s3 rem,
      let base := mkEulerTaumNodes qrZero (mkQR (-616) 1000) zeroVec6 sig s0 s1 s2 s3
      let out := runDagFrom base (fun ti => do let ft ← buildFlatTerm2M (mkQR 20 1) 6 8 10; let ln ← buildLin135M; let fl ← dAdd ft ln; dAdd ti fl) rem
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - 616 / 1000 + (flatTerm2Target 20 0 2 4 false x + lin135Target x) := by
    intro sig hsig s0 s1 s2 s3 rem
    set base := mkEulerTaumNodes qrZero (mkQR (-616) 1000) zeroVec6 sig s0 s1 s2 s3
    have hwf := revWF_mkEulerTaumNodes qrZero (mkQR (-616) 1000) zeroVec6 sig s0 s1 s2 s3
    obtain ⟨ft, fs0, hfold0, hinv0, hft_eq⟩ := fold_mkEulerTaumNodes_sigLe1 hpos hd hlo hu1 hu2 hu3 hea (mkQR (-616) 1000) sig hsig s0 s1 s2 s3
    have hne : base ≠ [] := by intro h; dsimp only [base] at h; rw [h] at hfold0; simp [FoldI] at hfold0
    obtain ⟨hok0, hlen0, hnode0⟩ := nodeEq_of_foldI_base hwf hfold0 rem
    have hp0 := preludeEq_of_lpPreludeInv hwf hfold0 hinv0 rem
    have htop0 : NodeEq (DagB.initFrom base rem) (base.length - 1) ft := by
      have hpos' : 0 < base.length := List.length_pos_iff_ne_nil.mpr hne
      dsimp only [base] at hpos' ⊢
      apply hnode0 (base.length - 1) ft (by dsimp only [base]; omega)
      rw [show base.length - 1 = fs0.length by dsimp only [base]; simp at hlen0; omega]; exact idxGetG_cons_top ft fs0
    let m : Nat → DagM Nat := fun ti => do let ft' ← buildFlatTerm2M (mkQR 20 1) 6 8 10; let ln ← buildLin135M; let fl ← dAdd ft' ln; dAdd ti fl
    have hstep : let r := m (base.length - 1) (DagB.initFrom base rem)
        DagStep (DagB.initFrom base rem) r.1 r.2 (fun x => ft x + (flatTerm2Target (qrToQ (mkQR 20 1) : ℝ) 0 2 4 false x + lin135Target x)) := by
      refine dag_step_bind (buildFlatTerm2M_spec hok0 hp0 (mkQR 20 1) 0 2 4 false) fun d1 ft' hd1 he1 hft' => ?_
      refine dag_step_bind (buildLin135M_spec hd1 (hp0.ext he1)) fun d2 ln hd2 he2 hln => ?_
      refine dag_step_bind (step_dAdd hd2 (hft'.ext he2) hln) fun d3 fl hd3 he3 hfl => ?_
      exact step_dAdd hd3 (htop0.ext (he1.trans (he2.trans he3))) hfl
    obtain ⟨hv, ff, fs, hf, hff⟩ := runDagFrom_sound_of_step m rem hne hwf hstep
    refine ⟨hv, ff, fs, hf, fun x hx => ?_⟩
    rw [hff x, hft_eq x hx, qrToQ_mkQR (-616) 1000 (by omega), qrToQ_mkQR 20 1 (by omega)]; norm_num; ring
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · match sqrts with
    | s0 :: s1 :: s2 :: s3 :: rem =>
      by_cases hlt : 1 < tags
      · simp [mkTm1_1586ExactAdapter, hlt] at hnd
      · simp only [mkTm1_1586ExactAdapter, hlt, ↓reduceIte] at hnd
        exact (hbuild tags (by omega) s0 s1 s2 s3 rem).1 nd hnd
    | [] | [_] | [_, _] | [_, _, _] => simp [mkTm1_1586ExactAdapter] at hnd
  · match sqrts with
    | s0 :: s1 :: s2 :: s3 :: rem =>
      by_cases hlt : 1 < tags
      · simp [mkTm1_1586ExactAdapter, hlt] at hne
      · simp only [mkTm1_1586ExactAdapter, hlt, ↓reduceIte]
        exact (hbuild tags (by omega) s0 s1 s2 s3 rem).2
    | [] | [_] | [_, _] | [_, _, _] => exact absurd rfl hne

theorem mkTm1_1008MainAdapter_sound (mono3 : List Mono3Entry) (q5 : List Q5Entry) (root : CBox6)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    (∀ tags sqrts nd, nd ∈ mkTm1_1008MainAdapter mono3 q5 tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkTm1_1008MainAdapter mono3 q5 tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkTm1_1008MainAdapter mono3 q5 tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = evalTaumLb mono3 q5 x + ((705 / 1000 : ℝ) * flatTerm2Target 20 0 2 4 false x + (lin135Target x + flatTerm2Target 0 0 1 5 true x)) - 616 / 1000) :=
  simple_runDag_sound _ _ root fun sqrts => by
    have hp := preludeEq_init sqrts
    refine dag_step_bind (buildTaumLbM_spec (dagInit_ok sqrts) hp mono3 q5 hdeg3 hdeg5) fun d1 lb hd1 he1 hlb => ?_
    refine dag_step_bind (step_dRat hd1 (mkQR 705 1000)) fun d2 c705 hd2 he2 hc705 => ?_
    refine dag_step_bind (buildFlatTerm2M_spec hd2 (hp.ext (he1.trans he2)) (mkQR 20 1) 0 2 4 false) fun d3 ft135 hd3 he3 hft135 => ?_
    refine dag_step_bind (step_dMul hd3 (hc705.ext he3) hft135) fun d4 sft135 hd4 he4 hsft135 => ?_
    have e4 := he1.trans (he2.trans (he3.trans he4))
    refine dag_step_bind (buildLin135M_spec hd4 (hp.ext e4)) fun d5 ln hd5 he5 hln => ?_
    refine dag_step_bind (buildFlatTerm2M_spec hd5 (hp.ext (e4.trans he5)) qrZero 0 1 5 true) fun d6 ft126 hd6 he6 hft126 => ?_
    refine dag_step_bind (step_dAdd hd6 (hln.ext he6) hft126) fun d7 lf hd7 he7 hlf => ?_
    refine dag_step_bind (step_dAdd hd7 (hsft135.ext (he5.trans (he6.trans he7))) hlf) fun d8 s2 hd8 he8 hs2 => ?_
    refine dag_step_bind (step_dAdd hd8 (hlb.ext (he2.trans (he3.trans (he4.trans (he5.trans (he6.trans (he7.trans he8))))))) hs2) fun d9 s1 hd9 he9 hs1 => ?_
    refine dag_step_bind (step_dRat hd9 (mkQR 616 1000)) fun d10 c hd10 he10 hc => ?_
    have s11 := step_dSub hd10 (hs1.ext he10) hc
    exact ⟨s11.1, s11.2.1, s11.2.2.1, s11.2.2.2.congr fun _ => by
      rw [qrToQ_mkQR 705 1000 (by omega), qrToQ_mkQR 20 1 (by omega), qrToQ_mkQR 616 1000 (by omega), qr_zero_eq qrZero rfl]; norm_num⟩

end Kepler.Nli.Masters
