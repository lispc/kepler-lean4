/-
Kepler.Nli.Masters.MastersAnalytic56Sound — Soundness of `MastersAnalytic56Core`
reusing `Analytic56SoundBase`, `Analytic56Sound`, and `CornerGuardSound`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Masters.MastersAnalytic56Core
public import Kepler.Nli.Engines.RestCompact.Analytic56Sound
public import Kepler.Nli.Engines.RestCompact.CornerGuardSound
public import Kepler.Nli.Masters.RestDagSoundExt

@[expose] public section

namespace Kepler.Nli.Masters

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox
  qrToQ qrToQ_def qrVal qrVal_le deltaXY vec6 gchi0R gchi1R)
open Kepler.Nli.Engines.LpCompact (SBox56 SI siAddK siMul56K siDblK mkSBox56
  sSlackOk56 sCheckQuadCert56 sCheckDualChol56 sCheckQuadCert56_pos sCheckDualChol56_pos)
open Kepler.Nli.Engines.LpCompact.V2Sound (siMem boxMemV2 boxMidV2
  mkSBox56_ok sBoxOk_delta_bound sSlackOk56_pos)
open Kepler.Nli.Engines.RestCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2400000

private theorem fin6_m (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

private theorem box_shared_m {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
    let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
    let Y0 := ziInfA y0 box.w.w0; let Y1 := ziInfA y1 box.w.w1; let Y2 := ziInfA y2 box.w.w2
    let Y3 := ziInfA y3 box.w.w3; let Y4 := ziInfA y4 box.w.w4; let Y5 := ziInfA y5 box.w.w5
    let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
    let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
    let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
    let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
    let S := siAddK (siAddK (siAddK x0 x1) x2) (siAddK (siAddK x3 x4) x5)
    let y10 := siDblK (siDblK (siMul56K Y1 Y0))
    let y20 := siDblK (siDblK (siMul56K Y2 Y0)); let y21 := siDblK (siDblK (siMul56K Y2 Y1))
    let y30 := siDblK (siDblK (siMul56K Y3 Y0)); let y31 := siDblK (siDblK (siMul56K Y3 Y1))
    let y32 := siDblK (siDblK (siMul56K Y3 Y2))
    let y40 := siDblK (siDblK (siMul56K Y4 Y0)); let y41 := siDblK (siDblK (siMul56K Y4 Y1))
    let y42 := siDblK (siDblK (siMul56K Y4 Y2)); let y43 := siDblK (siDblK (siMul56K Y4 Y3))
    let y50 := siDblK (siDblK (siMul56K Y5 Y0)); let y51 := siDblK (siDblK (siMul56K Y5 Y1))
    let y52 := siDblK (siDblK (siMul56K Y5 Y2)); let y53 := siDblK (siDblK (siMul56K Y5 Y3))
    let y54 := siDblK (siDblK (siMul56K Y5 Y4))
    (∀ i : Fin 6, siMem (match i.val with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i)) ∧
    (∀ i : Fin 6, siMem (match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i)) ∧
    (∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i)) ∧
    siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 +
      boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5) ∧
    (∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54)
      ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) := by
  dsimp only
  have hb := mkSBox56_ok hv
  have hy : ∀ i : Fin 6, siMem ((mkSBox56 b).c.get i) (boxMidV2 b i) := hb.c_mem
  have hY : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (ziInfA ((mkSBox56 b).c.get i) ((mkSBox56 b).w.get i)) (ξ i) :=
    fun ξ hξ i => siMem_ziInfA (hb.c_mem i) (sBoxOk_delta_bound hb hξ i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rcases fin6_m i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hy 0
    · exact hy 1
    · exact hy 2
    · exact hy 3
    · exact hy 4
    · exact hy 5
  · intro i; rcases fin6_m i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siMem_mul56K (hy 0) (hy 0)
    · exact siMem_mul56K (hy 1) (hy 1)
    · exact siMem_mul56K (hy 2) (hy 2)
    · exact siMem_mul56K (hy 3) (hy 3)
    · exact siMem_mul56K (hy 4) (hy 4)
    · exact siMem_mul56K (hy 5) (hy 5)
  · intro ξ hξ i; rcases fin6_m i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact siMem_mul56K (hY ξ hξ 0) (hY ξ hξ 0)
    · exact siMem_mul56K (hY ξ hξ 1) (hY ξ hξ 1)
    · exact siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 2)
    · exact siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 3)
    · exact siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 4)
    · exact siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 5)
  · exact siMem_addK (siMem_addK (siMem_addK (siMem_mul56K (hy 0) (hy 0)) (siMem_mul56K (hy 1) (hy 1)))
      (siMem_mul56K (hy 2) (hy 2)))
      (siMem_addK (siMem_addK (siMem_mul56K (hy 3) (hy 3)) (siMem_mul56K (hy 4) (hy 4))) (siMem_mul56K (hy 5) (hy 5)))
      |> fun h => by
        rw [show boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 +
            boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5 =
            ((boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2) +
            (boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5)) by ring]
        exact h
  · intro ξ hξ i j hji
    rcases fin6_m i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_m j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | (exfalso; omega)
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 1) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 2) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 3) (hY ξ hξ 2)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 2)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 4) (hY ξ hξ 3)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 0)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 1)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 2)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 3)))
      | exact siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ 5) (hY ξ hξ 4)))

theorem evalDeltaPosAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    AEncl b deltaXY (evalDeltaPosAJ (mkSBox56 b)) := by
  obtain ⟨hy, hx, hX, hS, hY⟩ := box_shared_m hv
  have hdx0 := mkDx0A_encl hv hy hx hX hS hY
  have hdx1 := mkDx1A_encl hv hy hx hX hS hY
  have hdx2 := mkDx2A_encl hv hy hx hX hS hY
  have hdx3 := mkDx3A_encl hv hy hx hX hS hY
  have hdx4 := mkDx4A_encl hv hy hx hX hS hY
  have hdx5 := mkDx5A_encl hv hy hx hX hS hY
  exact mkDeltaA_encl hv hy hx hX (fun i => by
    rcases fin6_m i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hdx0.v_mem | exact hdx1.v_mem | exact hdx2.v_mem |
        exact hdx3.v_mem | exact hdx4.v_mem | exact hdx5.v_mem) hY

noncomputable def MastersAnalyticSpec.target : MastersAnalyticSpec → (Fin 6 → ℝ) → ℝ
  | .rad2Gt2 => rhoSub8DeltaY
  | .deltaPos => deltaXY
  | .deriv axis cfg => restDerivTarget axis cfg
  | .gamma4 cfg => restGamma4Target cfg

private theorem checkMastersLeaf_sound {root cur : CBox6} (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (sp : MastersAnalyticSpec)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (leaf : RestTree) (hchk : checkMastersLeaf sp cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < sp.target x := by
  have hcheck_encl : ∀ {tags : Nat} {sqrts : List QR} {A : AJ},
      boxValidB cur.lo cur.hi = true → sp.eval tags sqrts (mkSBox56 cur) = some A →
      AEncl cur sp.target A := fun {tags} {sqrts} {A} hv he => by
    cases sp with
    | rad2Gt2 => cases he
    | deltaPos => cases he; exact evalDeltaPosAJ_encl hv
    | deriv axis cfg =>
      exact evalRestDerivAJ_encl hv axis cfg tags sqrts
        (fun x hx => hpos x (hsub x ((boxMemV2_iff_tBox cur x).mp hx)))
        (fun x hx => hdel x (hsub x ((boxMemV2_iff_tBox cur x).mp hx))) he
    | gamma4 cfg =>
      exact evalRestGamma4AJ_encl hv cfg tags sqrts
        (fun x hx => hpos x (hsub x ((boxMemV2_iff_tBox cur x).mp hx)))
        (fun x hx => hdel x (hsub x ((boxMemV2_iff_tBox cur x).mp hx))) he
  cases leaf with
  | k2t tags sqrts =>
    unfold checkMastersLeaf at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases he : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [he] at hchk; cases hchk
      | some A =>
        rw [he] at hchk
        exact fun x hx => sSlackOk56_pos (mkSBox56_ok hv) (hcheck_encl hv he).toSActiveEncl hchk x ((boxMemV2_iff_tBox cur x).mpr hx)
  | quad tags sqrts =>
    unfold checkMastersLeaf at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases he : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [he] at hchk; cases hchk
      | some A =>
        rw [he] at hchk
        exact fun x hx => sCheckQuadCert56_pos hv (hcheck_encl hv he).toSActiveEncl hchk x hx
  | dualChol tags sqrts lam =>
    unfold checkMastersLeaf at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases he : sp.eval tags sqrts (mkSBox56 cur) with
      | none => rw [he] at hchk; cases hchk
      | some A =>
        rw [he] at hchk
        exact fun x hx => sCheckDualChol56_pos hv (hcheck_encl hv he).toSActiveEncl lam hchk x hx
  | _ => cases hchk

private theorem rhoSub8DeltaY_pos_of_rad2Gt2 {x : Fin 6 → ℝ}
    (hdel : 0 < deltaXY x) (hrad : yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) :
    0 < rhoSub8DeltaY x := by
  unfold yOfX rad2X at hrad; unfold deltaXY at hdel
  rw [gt_iff_lt, lt_div_iff₀ (by linarith)] at hrad
  unfold rhoSub8DeltaY rhoSub8Delta; linarith

private theorem qrVal_le_of_qrToQ_le {a b : QR} (h : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ)) :
    (qrVal a : ℝ) ≤ (qrVal b : ℝ) := by
  have h1 : qrToQ a ≤ qrToQ b := by exact_mod_cast h
  have h2 : a.le b = true := (qrVal_le a b).mpr (by simpa [qrVal, qrToQ_def] using h1)
  exact_mod_cast (qrVal_le a b).mp h2

private theorem restBoxDom_mono_m {b1 b2 : CBox6} (hdom : RestBoxDom b1)
    (hle : ∀ i : Fin 6, (qrToQ (b1.lo i) : ℝ) ≤ (qrToQ (b2.lo i) : ℝ)) :
    RestBoxDom b2 :=
  ⟨le_trans hdom.1 (qrVal_le_of_qrToQ_le (hle 0)),
   fun i => le_trans (hdom.2 i) (qrVal_le_of_qrToQ_le (hle i))⟩

theorem checkMastersTree_sound (specs : List MastersAnalyticSpec) (root : CBox6)
    (hrad_mem : .rad2Gt2 ∈ specs)
    (_hbdom : RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (tree : RestTree) :
    ∀ cur, (∀ x, (tBox cur).mem x → (tBox root).mem x) → RestBoxDom cur →
      checkMastersTree specs cur tree = true →
      ∀ x, (tBox cur).mem x → RestCornerDom x → ∃ sp ∈ specs, 0 < sp.target x := by
  induction tree with
  | k2t tags sqrts =>
    intro cur hsub _ hchk x hx _; unfold checkMastersTree at hchk
    cases h0 : specs[0]? with
    | none => rw [h0] at hchk; cases hchk
    | some sp =>
      rw [h0] at hchk; have hm := List.mem_of_getElem? h0
      exact ⟨sp, hm, checkMastersLeaf_sound hsub sp hpos hdel _ hchk x hx⟩
  | quad tags sqrts =>
    intro cur hsub _ hchk x hx _; unfold checkMastersTree at hchk
    cases h0 : specs[0]? with
    | none => rw [h0] at hchk; cases hchk
    | some sp =>
      rw [h0] at hchk; have hm := List.mem_of_getElem? h0
      exact ⟨sp, hm, checkMastersLeaf_sound hsub sp hpos hdel _ hchk x hx⟩
  | dualChol tags sqrts lam =>
    intro cur hsub _ hchk x hx _; unfold checkMastersTree at hchk
    cases h0 : specs[0]? with
    | none => rw [h0] at hchk; cases hchk
    | some sp =>
      rw [h0] at hchk; have hm := List.mem_of_getElem? h0
      exact ⟨sp, hm, checkMastersLeaf_sound hsub sp hpos hdel _ hchk x hx⟩
  | corner cg =>
    intro cur hsub hbd hchk x hx hcdom
    cases cg with
    | rad2Gt2 =>
      unfold checkMastersTree at hchk; rw [Bool.and_eq_true] at hchk
      have hrad := checkCornerGuardB_sound .rad2Gt2 cur x hcdom hbd hx hchk.2
      exact ⟨.rad2Gt2, hrad_mem, rhoSub8DeltaY_pos_of_rad2Gt2 (hdel x (hsub x hx)) hrad⟩
    | _ => cases hchk
  | disj idx leaf =>
    intro cur hsub _ hchk x hx _; unfold checkMastersTree at hchk
    cases hi : specs[idx]? with
    | none => rw [hi] at hchk; cases hchk
    | some sp =>
      rw [hi] at hchk; have hm := List.mem_of_getElem? hi
      exact ⟨sp, hm, checkMastersLeaf_sound hsub sp hpos hdel _ hchk x hx⟩
  | bisect dim cut l r ihl ihr =>
    intro cur hsub hbd hchk x hx hcdom; unfold checkMastersTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hc, hl⟩, hr⟩ := hchk
    have hlo_c : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by exact_mod_cast (qrVal_le _ _).mp hc.1
    have hhi_c : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by exact_mod_cast (qrVal_le _ _).mp hc.2
    have hlo : ∀ b : CBox6, ∀ j : Fin 6, (((tBox b).lo j).toQ : ℝ) = (qrToQ (b.lo j) : ℝ) := fun b j => by simp [tBox, qrToQ_def]
    have hhi : ∀ b : CBox6, ∀ j : Fin 6, (((tBox b).hi j).toQ : ℝ) = (qrToQ (b.hi j) : ℝ) := fun b j => by simp [tBox, qrToQ_def]
    have hLsub : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox cur).mem y := fun y hy i => by
      rw [hlo, hhi]
      have hyi := hy i
      change (((tBox (boxSplitLeft cur dim cut)).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox (boxSplitLeft cur dim cut)).hi i).toQ : ℝ) at hyi
      rw [hlo, hhi] at hyi
      by_cases hi : i = dim
      · subst hi; simp only [boxSplitLeft, ↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hhi_c⟩
      · simp only [boxSplitLeft, hi, ↓reduceIte] at hyi; exact hyi
    have hRsub : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox cur).mem y := fun y hy i => by
      rw [hlo, hhi]
      have hyi := hy i
      change (((tBox (boxSplitRight cur dim cut)).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox (boxSplitRight cur dim cut)).hi i).toQ : ℝ) at hyi
      rw [hlo, hhi] at hyi
      by_cases hi : i = dim
      · subst hi; simp only [boxSplitRight, ↓reduceIte] at hyi; exact ⟨le_trans hlo_c hyi.1, hyi.2⟩
      · simp only [boxSplitRight, hi, ↓reduceIte] at hyi; exact hyi
    rcases le_total (x dim) (qrToQ cut : ℝ) with hle | hge
    · refine ihl _ (fun y hy => hsub y (hLsub y hy)) (restBoxDom_mono_m hbd (fun i => by simp [boxSplitLeft])) hl x (fun i => ?_) hcdom
      rw [hlo, hhi]
      have hxi := hx i
      change (((tBox cur).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox cur).hi i).toQ : ℝ) at hxi; rw [hlo, hhi] at hxi
      by_cases hi : i = dim
      · subst hi; simp only [boxSplitLeft, ↓reduceIte]; exact ⟨hxi.1, hle⟩
      · simp only [boxSplitLeft, hi, ↓reduceIte]; exact hxi
    · refine ihr _ (fun y hy => hsub y (hRsub y hy)) (restBoxDom_mono_m hbd (fun i => by
        by_cases hi : i = dim
        · subst hi; simp only [boxSplitRight, ↓reduceIte]; exact hlo_c
        · simp only [boxSplitRight, hi, ↓reduceIte]; exact le_rfl)) hr x (fun i => ?_) hcdom
      rw [hlo, hhi]
      have hxi := hx i
      change (((tBox cur).lo i).toQ : ℝ) ≤ _ ∧ _ ≤ (((tBox cur).hi i).toQ : ℝ) at hxi; rw [hlo, hhi] at hxi
      by_cases hi : i = dim
      · subst hi; simp only [boxSplitRight, ↓reduceIte]; exact ⟨hge, hxi.2⟩
      · simp only [boxSplitRight, hi, ↓reduceIte]; exact hxi
  | _ => intro _ _ _ hchk; cases hchk

/-- Equivalence lemma: `schlafliTarget axis lmMask x = restDerivTarget axis ⟨⟨1,1⟩, lmMask, ⟨0,0⟩, ⟨0,0⟩, false⟩ x`. -/
theorem schlafliTarget_eq_restDerivTarget (axis : Fin 6) (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ) :
    schlafliTarget axis lmMask x = restDerivTarget axis ⟨⟨1, 1⟩, lmMask, ⟨0, 0⟩, ⟨0, 0⟩, false⟩ x := by
  let c : Fin 6 → ℝ := fun k => -(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi)
  have hg : (qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 := by rw [qrToQ_def]; norm_num
  have hb : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by rw [qrToQ_def]; norm_num
  have hc : ∀ k : Fin 6, restDerivCoef ⟨⟨1, 1⟩, lmMask, ⟨0, 0⟩, ⟨0, 0⟩, false⟩ k x = c k := fun k => by
    unfold restDerivCoef; rw [hg, hb]; dsimp only [c]
    simp only [add_zero, ite_self]
    by_cases hlm : lmMask k = true <;> simp [hlm] <;> ring
  have hc_def : ∀ k : Fin 6, -(1 / 2 : ℝ) * (if lmMask k = true then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi) = c k :=
    fun _ => rfl
  have hup : ∀ a b d : ℝ, upsX a b d = -a*a - b*b - d*d + 2*a*b + 2*a*d + 2*b*d := fun _ _ _ => by
    unfold upsX; ring
  unfold schlafliTarget restDerivTarget
  simp only [hc, hc_def, hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
  rcases fin6_m axis with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [schlafliAxisTable, fin6Of, Fin.val_zero, Fin.val_one, Fin.val_two];
     simp only [show ((3 : Fin 6) : Nat) = 3 from rfl, show ((4 : Fin 6) : Nat) = 4 from rfl,
       show ((5 : Fin 6) : Nat) = 5 from rfl,
       show (⟨0 % 6, by omega⟩ : Fin 6) = 0 from rfl, show (⟨1 % 6, by omega⟩ : Fin 6) = 1 from rfl,
       show (⟨2 % 6, by omega⟩ : Fin 6) = 2 from rfl, show (⟨3 % 6, by omega⟩ : Fin 6) = 3 from rfl,
       show (⟨4 % 6, by omega⟩ : Fin 6) = 4 from rfl,
       show (⟨5 % 6, by omega⟩ : Fin 6) = 5 from rfl, hup];
     split_ifs <;> ring)

/-- Equivalence lemma: `gamma4DivTarget 2 (-57/10000) x = restGamma4F ⟨⟨1,1⟩, lmMask, ⟨0,0⟩, ⟨-57,9999⟩, false⟩ x`. -/
theorem gamma4DivTarget_eq_restGamma4F (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ) :
    gamma4DivTarget 2 (-57 / 10000 : ℝ) x = restGamma4F ⟨⟨1, 1⟩, lmMask, ⟨0, 0⟩, ⟨-57, 9999⟩, false⟩ x := by
  unfold gamma4DivTarget restGamma4F
  rw [show (qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 by rw [qrToQ_def]; norm_num,
      show (qrToQ ⟨0, 0⟩ : ℝ) = 0 by rw [qrToQ_def]; norm_num,
      show (qrToQ ⟨-57, 9999⟩ : ℝ) = -57 / 10000 by rw [qrToQ_def]; norm_num]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
  ring

end Kepler.Nli.Masters
