/-
Kepler.Nli.Masters.TM1_BoxB_Part1 — First 7 verbatim `LocalAuto1.mainEstimate_*` Box B theorems:
  1. `mainEstimate_3665919985_proved`
  2. `mainEstimate_4680581274_2x_proved`
  3. `mainEstimate_5708641738_proved`
  4. `mainEstimate_5546286427_proved`
  5. `mainEstimate_7903347843_proved`
  6. `mainEstimate_2320951108_proved`
  7. `mainEstimate_7997589055_proved`

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.TM1_MasterCore
public import Kepler.Nli.Masters.Shards.TM1_3D_3665
public import Kepler.Nli.Masters.Shards.TM1_SecA

@[expose] public section

namespace Kepler.Nli.Masters.TM1_BoxB13

open OxI Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def deltaXY vec6)
open Kepler.Nli.Engines.LpCompact (checkLpTreeFlat56 checkLpTreeFlat56_sound twoEulerAY)
open Kepler.Nli.Masters
open Kepler.Nli.Masters.Shards
open Kepler.Nli.Kc

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

private theorem hspec1 {α β : Type} {P : α → β → Prop} {a0 : α} {b0 : β} (h0 : P a0 b0) :
    ∀ (idx : Nat) a b, [a0][idx]? = some a → [b0][idx]? = some b → P a b
  | 0, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h0
  | _ + 1, _, _, ha, _ => nomatch ha

private theorem hspec2 {α β : Type} {P : α → β → Prop} {a0 a1 : α} {b0 b1 : β}
    (h0 : P a0 b0) (h1 : P a1 b1) :
    ∀ (idx : Nat) a b, [a0, a1][idx]? = some a → [b0, b1][idx]? = some b → P a b
  | 0, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h0
  | 1, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h1
  | _ + 2, _, _, ha, _ => nomatch ha

/-- TM1 #1: `mainEstimate_3665919985` (3D `tm1_3665_ok` + `taum` monotonicity in `y5, y6`). -/
theorem mainEstimate_3665919985_proved : mainEstimate_3665919985 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l
  subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hstep1 := taum_mono_y5_boxB h1 h2 h3 h5 h6
  have hstep2 := taum_mono_y5_boxB h1 h3 h2 h6 ⟨le_refl _, by norm_num⟩
  rw [taum_swap23_56 y1 y2 y3 2 (301 / 100) (301 / 100), taum_swap23_56 y1 y2 y3 2 (301 / 100) y6] at hstep2
  have hbox_g : ∀ x, (tBox tm1_3665_box).mem x →
      (∀ i : Fin 6, 0 < x i) ∧ 0 < deltaXY x ∧
      -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1 ∧
      0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧
      0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
      0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ∧
      0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    intro x hx
    have hb : (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
        (2 ≤ x 3 ∧ x 3 ≤ 2) ∧ (301 / 100 ≤ x 4 ∧ x 4 ≤ 3237 / 1000) ∧ (301 / 100 ≤ x 5 ∧ x 5 ≤ 3237 / 1000) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := hx 0; dsimp [tBox, tm1_3665_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 1; dsimp [tBox, tm1_3665_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 2; dsimp [tBox, tm1_3665_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 3; dsimp [tBox, tm1_3665_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 4; dsimp [tBox, tm1_3665_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 5; dsimp [tBox, tm1_3665_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
    have g := tm1_boxB_geom x hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    exact ⟨g.1, by linarith [g.2.1], g.2.2.2.2.2.2, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_3665Adapter]
    [fun x => taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - 541 / 1000] none tm1_3665_box rfl
    (hspec1 (mkTm1_3665Adapter_sound tm1_3665_box
      (fun x hx => (hbox_g x hx).1) (fun x hx => (hbox_g x hx).2.1)
      (fun x hx => (hbox_g x hx).2.2.1) (fun x hx => (hbox_g x hx).2.2.2.1)
      (fun x hx => (hbox_g x hx).2.2.2.2.1) (fun x hx => (hbox_g x hx).2.2.2.2.2.1)
      (fun x hx => (hbox_g x hx).2.2.2.2.2.2)))
    tm1_3665_tree [(1, 2)] tm1_3665_box (fun _ h => h) tm1_3665_ok
  have h3d : (541 / 1000 : ℝ) < taum y1 y2 y3 2 (301 / 100) (301 / 100) := by
    have hord : ∀ a b c : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) → (2 ≤ c ∧ c ≤ 63 / 25) → b ≤ c →
        (541 / 1000 : ℝ) < taum a b c 2 (301 / 100) (301 / 100) := by
      intro a b c ha hb hc hbc
      have hx : (tBox tm1_3665_box).mem (vec6 a b c 2 (301 / 100) (301 / 100)) := by
        intro i; fin_cases i <;>
          (dsimp [tBox, tm1_3665_box, vec6]; simp only [qrToQ_def]; norm_num; first | done | (constructor <;> linarith))
      obtain ⟨F, hFm, hFp⟩ := hsound (vec6 a b c 2 (301 / 100) (301 / 100)) hx (by simp [vec6, hbc]) trivial
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
      subst hFm; dsimp [vec6] at hFp; linarith
    by_cases h23 : y2 ≤ y3
    · exact hord y1 y2 y3 h1 h2 h3 h23
    · have h := hord y1 y3 y2 h1 h3 h2 (le_of_not_ge h23)
      rw [taum_swap23_56] at h; exact h
  norm_num; linarith

/-- TM1 #2: `mainEstimate_4680581274_2x` (5-line $S_3$ cyclic corollary of `mainEstimate_3665919985`!). -/
theorem mainEstimate_4680581274_2x_proved : mainEstimate_4680581274_2x := by
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsq : ∀ {a b x : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ x → x ≤ b ^ 2 → a ≤ Real.sqrt x ∧ Real.sqrt x ≤ b := by
    intro a b x ha hb h1 h2
    exact ⟨by have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq ha] at this,
           by have := Real.sqrt_le_sqrt h2; rwa [Real.sqrt_sq hb] at this⟩
  have hy1 := hsq (a := 2) (b := 2.52) (x := x1) (by norm_num) (by norm_num) (by norm_num at h1l ⊢; linarith) (by norm_num [h0] at h1h ⊢; linarith)
  have hy2 := hsq (a := 2) (b := 2.52) (x := x2) (by norm_num) (by norm_num) (by norm_num at h2l ⊢; linarith) (by norm_num [h0] at h2h ⊢; linarith)
  have hy3 := hsq (a := 2) (b := 2.52) (x := x3) (by norm_num) (by norm_num) (by norm_num at h3l ⊢; linarith) (by norm_num [h0] at h3h ⊢; linarith)
  have hy4 := hsq (a := 3.01) (b := 3.166) (x := x4) (by norm_num) (by norm_num) h4l h4h
  have hy5 := hsq (a := 3.01) (b := 3.01) (x := x5) (by norm_num) (by norm_num) h5l h5h
  have hy6 := hsq (a := 2) (b := 2) (x := x6) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [taumX_eq_taum (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith), ← taum_cyc]
  exact mainEstimate_3665919985_proved _ _ _ _ _ _ hy3.1 hy3.2 hy1.1 hy1.2 hy2.1 hy2.2 hy6.1 hy6.2 hy4.1 (by linarith [hy4.2]) hy5.1 (by linarith [hy5.2])

/-- TM1 #3: `mainEstimate_5708641738`. -/
theorem mainEstimate_5708641738_proved : mainEstimate_5708641738 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_D126Gt20Adapter, mkTm1_5708MainAdapter tm1Mono3 tm1Q5]
    [fun x => delta126H0Target x - 20, fun x => evalTaumLb tm1Mono3 tm1Q5 x - 563 / 1000] none tm1_b5708_box rfl
    (hspec2 (mkTm1_D126Gt20Adapter_sound tm1_b5708_box)
            (mkTm1_5708MainAdapter_sound tm1Mono3 tm1Q5 tm1_b5708_box tm1Mono3_deg tm1Q5_deg))
    tm1_b5708_tree [] tm1_b5708_box (fun _ h => h) tm1_b5708_ok
  let x := vec6 y1 y2 y3 2 y5 y6
  have hx := boxB_mem_vec6 (b := tm1_b5708_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl
  · right; have hd := delta126_eq_target x; dsimp [x, vec6] at hd; rw [hd]; linarith
  · left; have hlb := taum_gt_evalTaumLb_boxB h1 h2 h3 h5 h6; norm_num; linarith

/-- TM1 #4: `mainEstimate_5546286427` (4D `y5 = 3.01` + `taum` monotonicity in `y5`!). -/
theorem mainEstimate_5546286427_proved : mainEstimate_5546286427 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hbox_g : ∀ x, (tBox tm1_b5546_box).mem x →
      (∀ i : Fin 6, 0 < x i) ∧ 0 < deltaXY x ∧
      -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1 ∧
      0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧
      0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
      0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ∧
      0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    intro x hx
    have hb : (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
        (2 ≤ x 3 ∧ x 3 ≤ 2) ∧ (301 / 100 ≤ x 4 ∧ x 4 ≤ 3237 / 1000) ∧ (301 / 100 ≤ x 5 ∧ x 5 ≤ 3237 / 1000) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := hx 0; dsimp [tBox, tm1_b5546_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 1; dsimp [tBox, tm1_b5546_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 2; dsimp [tBox, tm1_b5546_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 3; dsimp [tBox, tm1_b5546_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 4; dsimp [tBox, tm1_b5546_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 5; dsimp [tBox, tm1_b5546_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
    have g := tm1_boxB_geom x hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    exact ⟨g.1, by linarith [g.2.1], g.2.2.2.2.2.2, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_D126Gt0Adapter, mkTm1_5546MainAdapter]
    [delta126H0Target, fun x => taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - 496 / 1000 + flatTerm2Target 0 0 1 5 false x]
    none tm1_b5546_box rfl
    (hspec2 (mkTm1_D126Gt0Adapter_sound tm1_b5546_box)
            (mkTm1_5546MainAdapter_sound tm1_b5546_box
              (fun x hx => (hbox_g x hx).1) (fun x hx => (hbox_g x hx).2.1)
              (fun x hx => (hbox_g x hx).2.2.1) (fun x hx => (hbox_g x hx).2.2.2.1)
              (fun x hx => (hbox_g x hx).2.2.2.2.1) (fun x hx => (hbox_g x hx).2.2.2.2.2.1)
              (fun x hx => (hbox_g x hx).2.2.2.2.2.2)))
    tm1_b5546_tree [] tm1_b5546_box (fun _ h => h) tm1_b5546_ok
  let x := vec6 y1 y2 y3 2 (301 / 100) y6
  have hx : (tBox tm1_b5546_box).mem x := by
    intro i; fin_cases i <;>
      (dsimp [tBox, x, tm1_b5546_box, vec6]; simp only [qrToQ_def]; norm_num; first | done | (constructor <;> linarith))
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl
  · right
    have hd := delta126_eq_target (vec6 y1 y2 y3 2 y5 y6)
    have hd' : delta126H0Target (vec6 y1 y2 y3 2 y5 y6) = delta126H0Target x := by simp [delta126H0Target, x, vec6]
    dsimp [vec6] at hd; rw [hd, hd']; exact hFp
  · left
    have hm := taum_mono_y5_boxB h1 h2 h3 h5 h6
    have hft := flatTerm2_126_eq_target 0 (vec6 y1 y2 y3 2 y5 y6) (by dsimp [vec6]; linarith)
    have hft' : flatTerm2Target 0 0 1 5 false (vec6 y1 y2 y3 2 y5 y6) = flatTerm2Target 0 0 1 5 false x := by
      simp [flatTerm2Target, x, vec6]
    dsimp [x, vec6] at hFp hft hft' ⊢; rw [hft, hft']; norm_num; linarith

/-- TM1 #5: `mainEstimate_7903347843`. -/
theorem mainEstimate_7903347843_proved : mainEstimate_7903347843 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_7903MainAdapter tm1Mono3 tm1Q5]
    [fun x => evalTaumLb tm1Mono3 tm1Q5 x + mud126_2Target x - sol0 - 496 / 1000] none tm1_b7903_box rfl
    (hspec1 (mkTm1_7903MainAdapter_sound tm1Mono3 tm1Q5 tm1_b7903_box tm1Mono3_deg tm1Q5_deg))
    tm1_b7903_tree [] tm1_b7903_box (fun _ h => h) tm1_b7903_ok
  let x := vec6 y1 y2 y3 2 y5 y6
  have hx := boxB_mem_vec6 (b := tm1_b7903_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm; subst hFm
  have hlb := taum_gt_evalTaumLb_boxB h1 h2 h3 h5 h6
  have hm := mud126_2_eq_target x (by dsimp [x, vec6]; linarith) (by dsimp [x, vec6]; linarith)
  dsimp [x, vec6] at hm; rw [hm]; norm_num; linarith

/-- TM1 #6: `mainEstimate_2320951108`. -/
theorem mainEstimate_2320951108_proved : mainEstimate_2320951108 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_2320MainAdapter tm1Mono3 tm1Q5]
    [fun x => evalTaumLb tm1Mono3 tm1Q5 x + mud135_2Target x - sol0 - 563 / 1000] none tm1_b2320_box rfl
    (hspec1 (mkTm1_2320MainAdapter_sound tm1Mono3 tm1Q5 tm1_b2320_box tm1Mono3_deg tm1Q5_deg))
    tm1_b2320_tree [] tm1_b2320_box (fun _ h => h) tm1_b2320_ok
  let x := vec6 y1 y2 y3 2 y5 y6
  have hx := boxB_mem_vec6 (b := tm1_b2320_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm; subst hFm
  have hlb := taum_gt_evalTaumLb_boxB h1 h2 h3 h5 h6
  have hm := mud135_2_eq_target x (by dsimp [x, vec6]; linarith) (by dsimp [x, vec6]; linarith)
  dsimp [x, vec6] at hm; rw [hm]; norm_num; linarith

/-- TM1 #7: `mainEstimate_7997589055`. -/
theorem mainEstimate_7997589055_proved : mainEstimate_7997589055 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_7997MainAdapter tm1Mono3 tm1Q5]
    [fun x => evalTaumLb tm1Mono3 tm1Q5 x + (mud126_2Target x + mud135_2Target x) - 2 * sol0 - 616 / 1000] none tm1_b7997_box rfl
    (hspec1 (mkTm1_7997MainAdapter_sound tm1Mono3 tm1Q5 tm1_b7997_box tm1Mono3_deg tm1Q5_deg))
    tm1_b7997_tree [] tm1_b7997_box (fun _ h => h) tm1_b7997_ok
  let x := vec6 y1 y2 y3 2 y5 y6
  have hx := boxB_mem_vec6 (b := tm1_b7997_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm; subst hFm
  have hlb := taum_gt_evalTaumLb_boxB h1 h2 h3 h5 h6
  have hm1 := mud126_2_eq_target x (by dsimp [x, vec6]; linarith) (by dsimp [x, vec6]; linarith)
  have hm2 := mud135_2_eq_target x (by dsimp [x, vec6]; linarith) (by dsimp [x, vec6]; linarith)
  dsimp [x, vec6] at hm1 hm2; rw [hm1, hm2]; norm_num; linarith

end Kepler.Nli.Masters.TM1_BoxB13
