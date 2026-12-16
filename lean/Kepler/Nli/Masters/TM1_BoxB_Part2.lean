/-
Kepler.Nli.Masters.TM1_BoxB_Part2 — Remaining 6 verbatim `LocalAuto1.mainEstimate_*` Box B theorems:
  8. `mainEstimate_5429238960_proved`
  9. `mainEstimate_2565248885_proved`
  10. `mainEstimate_1948775510_proved`
  11. `mainEstimate_8875146520_proved`
  12. `mainEstimate_1586903463_proved`
  13. `mainEstimate_1008824382_proved`

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.TM1_MasterCore
public import Kepler.Nli.Masters.Shards.TM1_SecB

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

private theorem hspec2 {α β : Type} {P : α → β → Prop} {a0 a1 : α} {b0 b1 : β}
    (h0 : P a0 b0) (h1 : P a1 b1) :
    ∀ (idx : Nat) a b, [a0, a1][idx]? = some a → [b0, b1][idx]? = some b → P a b
  | 0, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h0
  | 1, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h1
  | _ + 2, _, _, ha, _ => nomatch ha

private theorem hspec3 {α β : Type} {P : α → β → Prop} {a0 a1 a2 : α} {b0 b1 b2 : β}
    (h0 : P a0 b0) (h1 : P a1 b1) (h2 : P a2 b2) :
    ∀ (idx : Nat) a b, [a0, a1, a2][idx]? = some a → [b0, b1, b2][idx]? = some b → P a b
  | 0, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h0
  | 1, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h1
  | 2, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h2
  | _ + 3, _, _, ha, _ => nomatch ha

private theorem hspec5 {α β : Type} {P : α → β → Prop} {a0 a1 a2 a3 a4 : α} {b0 b1 b2 b3 b4 : β}
    (h0 : P a0 b0) (h1 : P a1 b1) (h2 : P a2 b2) (h3 : P a3 b3) (h4 : P a4 b4) :
    ∀ (idx : Nat) a b, [a0, a1, a2, a3, a4][idx]? = some a → [b0, b1, b2, b3, b4][idx]? = some b → P a b
  | 0, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h0
  | 1, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h1
  | 2, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h2
  | 3, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h3
  | 4, _, _, ha, hb => by rw [Option.some.inj ha.symm, Option.some.inj hb.symm]; exact h4
  | _ + 5, _, _, ha, _ => nomatch ha

/-- TM1 #8: `mainEstimate_5429238960`. -/
theorem mainEstimate_5429238960_proved : mainEstimate_5429238960 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_D126Gt20Adapter, mkTm1_5429MainAdapter tm1Mono3 tm1Q5]
    [fun x => delta126H0Target x - 20, fun x => evalTaumLb tm1Mono3 tm1Q5 x + mud135_2Target x - sol0 - 616 / 1000] none tm1_b5429_box rfl
    (hspec2 (mkTm1_D126Gt20Adapter_sound tm1_b5429_box)
            (mkTm1_5429MainAdapter_sound tm1Mono3 tm1Q5 tm1_b5429_box tm1Mono3_deg tm1Q5_deg))
    tm1_b5429_tree [] tm1_b5429_box (fun _ h => h) tm1_b5429_ok
  let x := vec6 y1 y2 y3 2 y5 y6
  have hx := boxB_mem_vec6 (b := tm1_b5429_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl
  · left; have hd := delta126_eq_target x; dsimp [x, vec6] at hd; rw [hd]; linarith
  · right
    have hlb := taum_gt_evalTaumLb_boxB h1 h2 h3 h5 h6
    have hm := mud135_2_eq_target x (by dsimp [x, vec6]; linarith) (by dsimp [x, vec6]; linarith)
    dsimp [x, vec6] at hm; rw [hm]; norm_num; linarith

/-- TM1 #9: `mainEstimate_2565248885`. -/
theorem mainEstimate_2565248885_proved : mainEstimate_2565248885 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_D126Gt0Adapter, mkTm1_2565MainAdapter tm1Mono3 tm1Q5]
    [delta126H0Target, fun x => evalTaumLb tm1Mono3 tm1Q5 x + (flatTerm2Target 0 0 1 5 false x + mud135_2Target x) - sol0 - 616 / 1000] none tm1_b2565_box rfl
    (hspec2 (mkTm1_D126Gt0Adapter_sound tm1_b2565_box)
            (mkTm1_2565MainAdapter_sound tm1Mono3 tm1Q5 tm1_b2565_box tm1Mono3_deg tm1Q5_deg))
    tm1_b2565_tree [] tm1_b2565_box (fun _ h => h) tm1_b2565_ok
  let x := vec6 y1 y2 y3 2 y5 y6
  have hx := boxB_mem_vec6 (b := tm1_b2565_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl
  · right; have hd := delta126_eq_target x; dsimp [x, vec6] at hd; rw [hd]; exact hFp
  · left
    have hlb := taum_gt_evalTaumLb_boxB h1 h2 h3 h5 h6
    have hft := flatTerm2_126_eq_target 0 x (by dsimp [x, vec6]; linarith)
    have hm := mud135_2_eq_target x (by dsimp [x, vec6]; linarith) (by dsimp [x, vec6]; linarith)
    dsimp [x, vec6] at hft hm; rw [hft, hm]; norm_num; linarith

/-- TM1 #10: `mainEstimate_1948775510` (0-`sqrt` secant on `delta135 ∈ [20, 260]`!). -/
theorem mainEstimate_1948775510_proved : mainEstimate_1948775510 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_D135Lt20Adapter, mkTm1_D126Gt0Adapter, mkTm1_1948MainAdapter tm1Mono3 tm1Q5]
    [fun x => 20 - delta135H0Target x, delta126H0Target,
     fun x => evalTaumLb tm1Mono3 tm1Q5 x + (flatTerm2Target 0 0 1 5 false x + mud135_2h0SecTarget x) - 616 / 1000] none tm1_b1948_box rfl
    (hspec3 (mkTm1_D135Lt20Adapter_sound tm1_b1948_box)
            (mkTm1_D126Gt0Adapter_sound tm1_b1948_box)
            (mkTm1_1948MainAdapter_sound tm1Mono3 tm1Q5 tm1_b1948_box tm1Mono3_deg tm1Q5_deg))
    tm1_b1948_tree [] tm1_b1948_box (fun _ h => h) tm1_b1948_ok
  let x := vec6 y1 y2 y3 2 y5 y6
  have hx := boxB_mem_vec6 (b := tm1_b1948_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl
  · right; left; have hd := delta135_eq_target x; dsimp [x, vec6] at hd; rw [hd]; linarith
  · right; right; have hd := delta126_eq_target x; dsimp [x, vec6] at hd; rw [hd]; exact hFp
  · by_cases hd135 : delta135H0Target x < 20
    · right; left; have hd := delta135_eq_target x; dsimp [x, vec6] at hd; rw [hd]; exact hd135
    · left
      have hlb := taum_gt_evalTaumLb_boxB h1 h2 h3 h5 h6
      have hft := flatTerm2_126_eq_target 0 x (by dsimp [x, vec6]; linarith)
      have hd_hi := tm1_d135_lt260_proved h1 h2 h3 h5 h6
      have hsec := mud135_2h0_ge_sec x h1.1 h1.2 h3.1 h3.2 (le_of_not_gt hd135) (le_of_lt hd_hi)
      dsimp [x, vec6] at hft hsec; rw [hft]; norm_num; linarith

/-- TM1 #11: `mainEstimate_8875146520` (0-`sqrt` secant on `delta126 ∈ [20, 260]`!). -/
theorem mainEstimate_8875146520_proved : mainEstimate_8875146520 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_D135Gt20Adapter, mkTm1_D126Lt20Adapter, mkTm1_8875MainAdapter tm1Mono3 tm1Q5]
    [fun x => delta135H0Target x - 20, fun x => 20 - delta126H0Target x,
     fun x => evalTaumLb tm1Mono3 tm1Q5 x + (flatTerm2Target 20 0 2 4 false x + (lin135Target x + mud126_2h0SecTarget x)) - 616 / 1000] none tm1_b8875_box rfl
    (hspec3 (mkTm1_D135Gt20Adapter_sound tm1_b8875_box)
            (mkTm1_D126Lt20Adapter_sound tm1_b8875_box)
            (mkTm1_8875MainAdapter_sound tm1Mono3 tm1Q5 tm1_b8875_box tm1Mono3_deg tm1Q5_deg))
    tm1_b8875_tree [] tm1_b8875_box (fun _ h => h) tm1_b8875_ok
  let x := vec6 y1 y2 y3 2 y5 y6
  have hx := boxB_mem_vec6 (b := tm1_b8875_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl
  · right; left; have hd := delta135_eq_target x; dsimp [x, vec6] at hd; rw [hd]; linarith
  · right; right; have hd := delta126_eq_target x; dsimp [x, vec6] at hd; rw [hd]; linarith
  · by_cases hd126 : delta126H0Target x < 20
    · right; right; have hd := delta126_eq_target x; dsimp [x, vec6] at hd; rw [hd]; exact hd126
    · left
      have hlb := taum_gt_evalTaumLb_boxB h1 h2 h3 h5 h6
      have hft := flatTerm2_135_eq_target 20 x (by dsimp [x, vec6]; linarith)
      have hln := lin135_eq_target x
      have hd_hi := tm1_d126_lt260_proved h1 h2 h3 h5 h6
      have hsec := mud126_2h0_ge_sec x h1.1 h1.2 h2.1 h2.2 (le_of_not_gt hd126) (le_of_lt hd_hi)
      dsimp [x, vec6] at hft hln hsec; rw [hft, hln]; norm_num; linarith

/-- TM1 #12: `mainEstimate_1586903463` (hybrid `taum_lb` + 8-leaf exact `euler_taum` fallback!). -/
theorem mainEstimate_1586903463_proved : mainEstimate_1586903463 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hbox_g : ∀ x, (tBox tm1_b1586_box).mem x →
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
      · have h := hx 0; dsimp [tBox, tm1_b1586_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 1; dsimp [tBox, tm1_b1586_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 2; dsimp [tBox, tm1_b1586_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 3; dsimp [tBox, tm1_b1586_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 4; dsimp [tBox, tm1_b1586_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
      · have h := hx 5; dsimp [tBox, tm1_b1586_box, vec6] at h; simp only [qrToQ_def] at h; norm_num at h; constructor <;> linarith
    have g := tm1_boxB_geom x hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    exact ⟨g.1, by linarith [g.2.1], g.2.2.2.2.2.2, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1⟩
  have hsound := checkLpTreeFlat56_sound
    [mkTm1_D135Gt20Adapter, mkTm1_D126Lt0Adapter, mkTm1_D126Gt20Adapter,
     mkTm1_1586LbAdapter tm1Mono3 tm1Q5, mkTm1_1586ExactAdapter]
    [fun x => delta135H0Target x - 20, fun x => -delta126H0Target x, fun x => delta126H0Target x - 20,
     fun x => evalTaumLb tm1Mono3 tm1Q5 x + (flatTerm2Target 20 0 2 4 false x + lin135Target x) - 616 / 1000,
     fun x => taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) - 616 / 1000 + (flatTerm2Target 20 0 2 4 false x + lin135Target x)]
    none tm1_b1586_box rfl
    (hspec5 (mkTm1_D135Gt20Adapter_sound tm1_b1586_box)
            (mkTm1_D126Lt0Adapter_sound tm1_b1586_box)
            (mkTm1_D126Gt20Adapter_sound tm1_b1586_box)
            (mkTm1_1586LbAdapter_sound tm1Mono3 tm1Q5 tm1_b1586_box tm1Mono3_deg tm1Q5_deg)
            (mkTm1_1586ExactAdapter_sound tm1_b1586_box
              (fun x hx => (hbox_g x hx).1) (fun x hx => (hbox_g x hx).2.1)
              (fun x hx => (hbox_g x hx).2.2.1) (fun x hx => (hbox_g x hx).2.2.2.1)
              (fun x hx => (hbox_g x hx).2.2.2.2.1) (fun x hx => (hbox_g x hx).2.2.2.2.2.1)
              (fun x hx => (hbox_g x hx).2.2.2.2.2.2)))
    tm1_b1586_tree [] tm1_b1586_box (fun _ h => h) tm1_b1586_ok
  let x := vec6 y1 y2 y3 2 y5 y6
  have hx := boxB_mem_vec6 (b := tm1_b1586_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl | rfl
  · right; left; have hd := delta135_eq_target x; dsimp [x, vec6] at hd; rw [hd]; linarith
  · right; right; left; have hd := delta126_eq_target x; dsimp [x, vec6] at hd; rw [hd]; linarith
  · right; right; right; have hd := delta126_eq_target x; dsimp [x, vec6] at hd; rw [hd]; linarith
  · left
    have hlb := taum_gt_evalTaumLb_boxB h1 h2 h3 h5 h6
    have hft := flatTerm2_135_eq_target 20 x (by dsimp [x, vec6]; linarith)
    have hln := lin135_eq_target x
    dsimp [x, vec6] at hft hln; rw [hft, hln]; norm_num; linarith
  · left
    have hft := flatTerm2_135_eq_target 20 x (by dsimp [x, vec6]; linarith)
    have hln := lin135_eq_target x
    dsimp [x, vec6] at hFp hft hln; rw [hft, hln]; norm_num; linarith

/-- TM1 #13: `mainEstimate_1008824382` (3-`sqrt` concave secant on `flatTerm2_126(0)`!). -/
theorem mainEstimate_1008824382_proved : mainEstimate_1008824382 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy4 : y4 = 2 := le_antisymm h4h h4l; subst hy4
  have h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1l, by norm_num at h1h ⊢; linarith⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2l, by norm_num at h2h ⊢; linarith⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3l, by norm_num at h3h ⊢; linarith⟩
  have h5 : 301 / 100 ≤ y5 ∧ y5 ≤ 3237 / 1000 := ⟨by norm_num at h5l ⊢; linarith, by norm_num at h5h ⊢; linarith⟩
  have h6 : 301 / 100 ≤ y6 ∧ y6 ≤ 3237 / 1000 := ⟨by norm_num at h6l ⊢; linarith, by norm_num at h6h ⊢; linarith⟩
  have hsound := checkLpTreeFlat56_sound [mkTm1_D135Gt20Adapter, mkTm1_D126Gt0Adapter, mkTm1_1008MainAdapter tm1Mono3 tm1Q5]
    [fun x => delta135H0Target x - 20, delta126H0Target,
     fun x => evalTaumLb tm1Mono3 tm1Q5 x + ((705 / 1000 : ℝ) * flatTerm2Target 20 0 2 4 false x + (lin135Target x + flatTerm2Target 0 0 1 5 true x)) - 616 / 1000] none tm1_b1008_box rfl
    (hspec3 (mkTm1_D135Gt20Adapter_sound tm1_b1008_box)
            (mkTm1_D126Gt0Adapter_sound tm1_b1008_box)
            (mkTm1_1008MainAdapter_sound tm1Mono3 tm1Q5 tm1_b1008_box tm1Mono3_deg tm1Q5_deg))
    tm1_b1008_tree [] tm1_b1008_box (fun _ h => h) tm1_b1008_ok
  let x := vec6 y1 y2 y3 2 y5 y6
  have hx := boxB_mem_vec6 (b := tm1_b1008_box) rfl h1 h2 h3 h5 h6
  obtain ⟨F, hFm, hFp⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl
  · right; left; have hd := delta135_eq_target x; dsimp [x, vec6] at hd; rw [hd]; linarith
  · right; right; have hd := delta126_eq_target x; dsimp [x, vec6] at hd; rw [hd]; exact hFp
  · by_cases hd126 : 0 < delta126H0Target x
    · right; right; have hd := delta126_eq_target x; dsimp [x, vec6] at hd; rw [hd]; exact hd126
    · left
      have hlb := taum_gt_evalTaumLb_boxB h1 h2 h3 h5 h6
      have hft135 := flatTerm2_135_eq_target 20 x (by dsimp [x, vec6]; linarith)
      have hln := lin135_eq_target x
      have hft126 := flatTerm2_126_0_ge_sec x h1 h2 h6 (le_of_not_gt hd126)
      dsimp [x, vec6] at hft135 hln hft126; rw [hft135, hln]; norm_num; linarith

end Kepler.Nli.Masters.TM1_BoxB13
