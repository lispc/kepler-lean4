/-
Kepler.Nli.RestCompact.CombinatorsW0 — Reusable Multi-Axis Downward-Fermat
Combinators for `CloseW0A`, `CloseW0B`, and future `W1-W3` lanes.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.SharedW0

@[expose] public section

namespace Kepler.Nli.RestCompact.CombinatorsW0

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0

set_option autoImplicit false
set_option Elab.async false

private theorem v4_lmMask_perm (cfg : RestFormulaCfg)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) (i : Fin 6) :
    cfg.lmMask (p i) = cfg.lmMask i := by
  rcases hp with rfl | rfl | rfl <;> fin_cases i <;>
    simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]

private theorem v4_invol {p : Fin 6 → Fin 6} (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) (i : Fin 6) :
    p (p i) = i := by
  rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl

private theorem v4_pin_of_not_mem {S : Finset (Fin 6)} {root : CBox6} {p : Fin 6 → Fin 6}
    (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (hpin : ∀ k ∈ S, p k ∉ S → (qrToQ (root.hi (p k)) : ℝ) ≤ 2)
    {x : Fin 6 → ℝ} (hpx : (tBox root).mem (permAct p x))
    (hnot : ¬∀ k ∈ S, p k ∈ S) : ∃ k ∈ S, x k ≤ 2 := by
  push Not at hnot
  obtain ⟨k, hkS, hpk_not⟩ := hnot
  have hpx_pk := (hpx (p k)).2
  have hval : permAct p x (p k) = x k := by unfold permAct; rw [v4_invol hp k]
  rw [hval] at hpx_pk
  exact ⟨k, hkS, le_trans hpx_pk (hpin k hkS hpk_not)⟩

private theorem v4_pin_wings {S : Finset (Fin 6)} {root : CBox6}
    (hS_sub : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    {p : Fin 6 → Fin 6} (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) :
    ∀ k ∈ S, p k ∉ S → (qrToQ (root.hi (p k)) : ℝ) ≤ 2 := by
  intro k hkS hpk_not
  have hk_wing : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 := by
    rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have : p 3 = 3 := by rcases hp with rfl | rfl | rfl <;> rfl
      rw [this] at hpk_not; exact absurd hkS hpk_not
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hpk_wing : p k = 1 ∨ p k = 2 ∨ p k = 4 ∨ p k = 5 := by
    rcases hp with rfl | rfl | rfl <;> rcases hk_wing with rfl | rfl | rfl | rfl <;>
      simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6]
  exact hpin (p k) hpk_wing hpk_not

private theorem hlm_root_adapt {cfg : RestFormulaCfg} {S : Finset (Fin 6)}
    {cgs : List CornerGuardKind} {ords : List (Fin 6 × Fin 6)} {specs : List RestDagSpec} {root : CBox6}
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | .gamma3f _ _ _ => ∀ x : Fin 6 → ℝ, (tBox root).mem x → RestTreeActive cgs ords x →
          0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      | .deriv _ _ => True
      | .cosDih _ _ => True := fun s hs => by
  have := hlm_root s hs
  cases s with
  | gamma4 _ => exact this
  | deriv _ _ => trivial
  | gamma3f _ _ _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h
  | cosDih _ _ => trivial

/-! ## 1. Universal `V4` Non-`rad2` Face Evaluators (`cgs = []`) -/

theorem fermat_v4_norad2_face_eval (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) [] [] .v4 root tree)
    (hlen : 2 ≤ specs.length)
    (hS_sub : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (root.lo 0) : ℝ))
    (h0h : (qrToQ (root.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (root.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → (∀ k ∈ S, 2 < x k) →
      ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x)) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ 2) ∨ ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x))
  have hsym_step : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal x := by
    intro p hp x _ hpx hGp
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | ⟨hmem, hF⟩ | ⟨k, hkS, hD⟩
      · exact Or.inl ⟨p k, hpres k hkS, hle⟩
      · exact Or.inr (Or.inl ⟨hmem, by rwa [restGamma4F_perm_V4 cfg p hp x] at hF⟩)
      · exact Or.inr (Or.inr ⟨p k, hpres k hkS, by
          rwa [restDerivTarget_perm_V4_all k cfg p hp (v4_lmMask_perm cfg hlm_v4 p hp) x] at hD⟩)
    · exact Or.inl (v4_pin_of_not_mem hp (v4_pin_wings hS_sub hpin hp) hpx hpres)
  have hmain := restSpec_tree_sound_goal_any specs [] [] .v4 root tree Goal hchk
    (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo) (tBox_del_of_wide8001 h0l h0h hlo hhi)
    (hlm_root_adapt hspecs_ok hlm_root)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨_, hcg, _⟩ | ⟨_, hp, _⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr ⟨k, hkS, hFpos⟩)
        · exact Or.inr (Or.inl ⟨hs, hFpos⟩)
      · cases hcg
      · cases hp)
    ⟨hsym_step cOxIdx1 (Or.inl rfl), hsym_step cOxIdx2 (Or.inr (Or.inl rfl)), hsym_step cOxIdx3 (Or.inr (Or.inr rfl))⟩
    (fun F _ _ hEq => by have h1 : (specs.map RestDagSpec.target).length = 1 := by rw [hEq]; rfl
                         rw [List.length_map] at h1; omega)
  intro x hx hgt
  rcases hmain x hx (fun h => absurd rfl h) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

/-- Universal `V4` non-`rad2` face evaluator (`cgs = []`, arbitrary `ords`, `specs.length ≥ 1`
when `restTreeNoMonoConcave tree = true`, generic `hdel` so it also works on Tsk boxes!). -/
theorem fermat_v4_norad2_face_eval_noMC (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (ords : List (Fin 6 × Fin 6))
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) [] ords .v4 root tree)
    (hnoMC : restTreeNoMonoConcave tree = true)
    (hS_sub : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hord_inv : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (∃ q ∈ ords, permAct p x q.1 < permAct p x q.2) → (∃ q ∈ ords, x q.1 < x q.2))
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hdel : ∀ x : Fin 6 → ℝ, (tBox root).mem x → 0 < deltaXY x)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → (∀ k ∈ S, 2 < x k) →
      ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
       (∃ q ∈ ords, x q.1 < x q.2)) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ 2) ∨
    ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨ (∃ q ∈ ords, x q.1 < x q.2))
  have hsym_step : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal x := by
    intro p hp x _ hpx hGp
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | ⟨hmem, hF⟩ | ⟨k, hkS, hD⟩ | hord
      · exact Or.inl ⟨p k, hpres k hkS, hle⟩
      · exact Or.inr (Or.inl ⟨hmem, by rwa [restGamma4F_perm_V4 cfg p hp x] at hF⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p k, hpres k hkS, by
          rwa [restDerivTarget_perm_V4_all k cfg p hp (v4_lmMask_perm cfg hlm_v4 p hp) x] at hD⟩))
      · exact Or.inr (Or.inr (Or.inr (hord_inv p hp x hord)))
    · exact Or.inl (v4_pin_of_not_mem hp (v4_pin_wings hS_sub hpin hp) hpx hpres)
  have hmain := restSpec_tree_sound_goal_noMC_any specs [] ords .v4 root tree Goal hchk hnoMC
    (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo) hdel (hlm_root_adapt hspecs_ok hlm_root)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨_, hcg, _⟩ | hord
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hkS, hFpos⟩))
        · exact Or.inr (Or.inl ⟨hs, hFpos⟩)
      · cases hcg
      · exact Or.inr (Or.inr (Or.inr hord)))
    ⟨hsym_step cOxIdx1 (Or.inl rfl), hsym_step cOxIdx2 (Or.inr (Or.inl rfl)), hsym_step cOxIdx3 (Or.inr (Or.inr rfl))⟩
  intro x hx hgt
  rcases hmain x hx (fun h => absurd rfl h) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

/-! ## 2. Universal `Z2` / `ID` `rad2 > 2` Face Evaluator (`cgs = [.rad2Gt2]`) -/

theorem fermat_sym_rad2_face_eval (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (symGrp : SymGroupKind) (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] symGrp root tree)
    (hpin : ∀ p : Fin 6 → Fin 6,
      ((symGrp = .z2_12_45 ∧ p = cOxIdx1) ∨
       (symGrp = .z2_14_25 ∧ p = cOxIdx2) ∨
       (symGrp = .z2_15_24 ∧ p = cOxIdx3) ∨
       (symGrp = .v4 ∧ (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3))) →
      (∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i) ∧
      (∀ k ∈ S, p k ∉ S → (qrToQ (root.hi (p k)) : ℝ) ≤ 2))
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (root.lo 0) : ℝ))
    (h0h : (qrToQ (root.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (root.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → RestCornerDom x → (∀ k ∈ S, 2 < x k) →
      (0 < restGamma4F cfg x ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
       yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ 2) ∨
    (0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
  have hsym_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      (∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i) →
      (∀ k ∈ S, p k ∉ S → (qrToQ (root.hi (p k)) : ℝ) ≤ 2) →
      ∀ x : Fin 6 → ℝ, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal x := by
    intro p hp hlm_p hpin_p x _ hpx hGp
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | hF | ⟨k, hkS, hD⟩ | hrad
      · exact Or.inl ⟨p k, hpres k hkS, hle⟩
      · exact Or.inr (Or.inl (by rwa [restGamma4F_perm_V4 cfg p hp x] at hF))
      · exact Or.inr (Or.inr (Or.inl ⟨p k, hpres k hkS, by rwa [restDerivTarget_perm_V4_all k cfg p hp hlm_p x] at hD⟩))
      · exact Or.inr (Or.inr (Or.inr (by rwa [(v4_perm_invariants p hp x).2.1] at hrad)))
    · exact Or.inl (v4_pin_of_not_mem hp hpin_p hpx hpres)
  have hsymOn : SymInvariantOn symGrp (tBox root).mem Goal := by
    cases symGrp with
    | id => trivial
    | z2_12_45 => have h := hpin cOxIdx1 (Or.inl ⟨rfl, rfl⟩); exact hsym_p cOxIdx1 (Or.inl rfl) h.1 h.2
    | z2_14_25 => have h := hpin cOxIdx2 (Or.inr (Or.inl ⟨rfl, rfl⟩)); exact hsym_p cOxIdx2 (Or.inr (Or.inl rfl)) h.1 h.2
    | z2_15_24 => have h := hpin cOxIdx3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))); exact hsym_p cOxIdx3 (Or.inr (Or.inr rfl)) h.1 h.2
    | v4 =>
      have h1 := hpin cOxIdx1 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
      have h2 := hpin cOxIdx2 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)))
      have h3 := hpin cOxIdx3 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)))
      exact ⟨hsym_p cOxIdx1 (Or.inl rfl) h1.1 h1.2, hsym_p cOxIdx2 (Or.inr (Or.inl rfl)) h2.1 h2.2,
             hsym_p cOxIdx3 (Or.inr (Or.inr rfl)) h3.1 h3.2⟩
  have hmain := restSpec_tree_sound_goal_any specs [.rad2Gt2] [] symGrp root tree Goal hchk
    (fun _ => restBoxDom_of_rat h0l hlo) (tBox_pos_of_ge2 hlo) (tBox_del_of_wide8001 h0l h0h hlo hhi)
    (hlm_root_adapt hspecs_ok hlm_root)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, hp, _⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hkS, hFpos⟩))
        · exact Or.inr (Or.inl hFpos)
      · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr (Or.inr (Or.inr hcgp))
      · cases hp)
    hsymOn (fun _ _ _ _ hc => by cases hc)
  intro x hx hdom hgt
  rcases hmain x hx (fun _ => hdom) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

/-! ## 3. Single-Axis Sequential Downward-Fermat Step (`cgs = [.rad2Gt2]`, `sym = .id`) -/

theorem rad2_id_pin_step (k : Fin 6) (cfg : RestFormulaCfg)
    {a b : Fin 6 → ℝ}
    (hak : a k = 2) (hlmk : cfg.lmMask k = true)
    (hdom : ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ b i) → RestCornerDom y)
    (hlm : ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ b i) → ∀ i : Fin 6,
      if cfg.lmMask i then y i ≤ 2 * h0 else 2 * h0 ≤ y i)
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] .id root tree)
    (hspecs_ok : ∀ s ∈ specs, s = .deriv k cfg ∨ s = .gamma4 cfg)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (root.lo 0) : ℝ))
    (h0h : (qrToQ (root.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (root.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True)
    (hsub : ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ b i) → (tBox root).mem y)
    (hface : ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ b i) → y k = 2 →
      0 < restGamma4F cfg y ∨ yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2) :
    ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ b i) →
      0 < restGamma4F cfg y ∨ yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2 := by
  have hev := fermat_sym_rad2_face_eval cfg {k} .id specs root tree hchk
    (fun _ hp => by rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
    (fun s hs => by rcases hspecs_ok s hs with h | h; exact Or.inl ⟨k, Finset.mem_singleton_self k, h⟩; exact Or.inr h)
    h0l h0h hlo hhi hlm_root
  have hres := pin_axis_down_left k cfg (c_const := 0) (a := a) (b := b)
    (G := fun y => yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2)
    (fun y hy i => by linarith [((hdom y hy).2.2.1 i).1])
    (fun y hy => (hdom y hy).2.2.2) hlm (fun _ _ _ h => by rw [hlmk] at h; cases h)
    (fun y z hzy hyb _ hGz =>
      rad2Gt2_downward (hdom y fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩)
        (hdom z fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩) (fun i => (hzy i).2) hGz)
    (fun y hy hyk => by simpa only [add_zero] using hface y hy (by rwa [hak] at hyk))
    (fun y hy hltk => by
      have hgt : ∀ j ∈ ({k} : Finset (Fin 6)), 2 < y j := fun j hj => by rw [Finset.mem_singleton.mp hj]; rwa [hak] at hltk
      rcases hev y (hsub y hy) (hdom y hy) hgt with hF | ⟨j, hj, hD⟩ | hR
      · exact Or.inl (by simpa only [add_zero] using hF)
      · rw [Finset.mem_singleton.mp hj] at hD; exact Or.inr (Or.inr hD)
      · exact Or.inr (Or.inl hR))
  intro y hy; simpa only [add_zero] using hres y hy

/-! ## 4. Universal 3-Axis `{a, b, c}` Downward-Fermat Cube (`cgs = [.rad2Gt2]`) -/

theorem fermat_cube3_rad2 (cfg : RestFormulaCfg) (ax1 ax2 ax3 : Fin 6)
    (h12 : ax1 ≠ ax2) (h13 : ax1 ≠ ax3) (h23 : ax2 ≠ ax3)
    (hlm123 : cfg.lmMask ax1 = true ∧ cfg.lmMask ax2 = true ∧ cfg.lmMask ax3 = true)
    (base : Fin 6 → ℝ)
    (hdom_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) → RestCornerDom x)
    (hlm_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) →
      ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h000 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → x ax2 = 2 → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h100 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ 0 < restDerivTarget ax1 cfg x ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h010 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → 2 < x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ 0 < restDerivTarget ax2 cfg x ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h001 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → x ax2 = 2 → 2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ 0 < restDerivTarget ax3 cfg x ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h110 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → 2 < x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax1, ax2} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h101 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → 2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax1, ax3} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h011 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → 2 < x ax2 → x ax2 ≤ 2 * hminus → 2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax2, ax3} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h111 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → 2 < x ax2 → x ax2 ≤ 2 * hminus →
      2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax1, ax2, ax3} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus →
      2 ≤ x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  let P : (Fin 6 → ℝ) → Prop := fun x =>
    0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2
  have h2m : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have hstep : ∀ (S : Finset (Fin 6)), (∀ k ∈ S, k = ax1 ∨ k = ax2 ∨ k = ax3) →
      (∀ k ∈ S, ∀ x, (∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) → x k = 2 → P x) →
      (∀ x, (∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) →
        (∀ k ∈ S, 2 < x k) →
        0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
          yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) →
      ∀ x, (∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) → P x := by
    intro S hS_sub hfaces hbulk x hfix hbox
    let lo : Fin 6 → ℝ := fun i => if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i
    let hi : Fin 6 → ℝ := fun i => if i = ax1 ∨ i = ax2 ∨ i = ax3 then (if i ∈ S then 2 * hminus else 2) else base i
    have hsub_all : ∀ z : Fin 6 → ℝ, (∀ i, lo i ≤ z i ∧ z i ≤ hi i) →
        ∀ i, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ z i ∧
             z i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i) := fun z hz i => by
      have hzi := hz i; by_cases h : i = ax1 ∨ i = ax2 ∨ i = ax3
      · simp only [lo, hi, h, ↓reduceIte] at hzi ⊢; exact ⟨hzi.1, le_trans hzi.2 (by split_ifs <;> linarith)⟩
      · simpa only [lo, hi, h, ↓reduceIte] using hzi
    have hfix_z : ∀ z : Fin 6 → ℝ, (∀ i, lo i ≤ z i ∧ z i ≤ hi i) → ∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → z i = base i := fun z hz i h1 h2 h3 => by
      have hn : ¬(i = ax1 ∨ i = ax2 ∨ i = ax3) := by tauto
      have hzi := hz i; simp only [lo, hi, hn, ↓reduceIte] at hzi; exact le_antisymm hzi.2 hzi.1
    have hbox_z : ∀ z : Fin 6 → ℝ, (∀ i, lo i ≤ z i ∧ z i ≤ hi i) →
        ∀ j, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ z j ∧ z j ≤ (if j ∈ S then 2 * hminus else 2) :=
      fun z hz j hj => by simpa only [lo, hi, hj, ↓reduceIte] using hz j
    refine pos_of_downward_fermat_left (S := S) (a := lo) (b := hi)
      (G := fun z => yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2)
      (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (lo i) (hi i))
        (fun z hz i => by linarith [((hdom_all z (hsub_all z fun j => hz j (Set.mem_univ j))).2.2.1 i).1])
        (fun z hz => (hdom_all z (hsub_all z fun j => hz j (Set.mem_univ j))).2.2.2))
      (fun y z hzy hyb _ hGz => rad2Gt2_downward
        (hdom_all y (hsub_all y fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩))
        (hdom_all z (hsub_all z fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)) (fun i => (hzy i).2) hGz)
      (fun k hkS z hz hzk => hfaces k hkS z (hfix_z z hz) (hbox_z z hz) (by rwa [show lo k = 2 by simp [lo, hS_sub k hkS]] at hzk))
      (fun z hz hgt => by
        have hgt2 : ∀ k ∈ S, 2 < z k := fun k hkS => by have := hgt k hkS; rwa [show lo k = 2 by simp [lo, hS_sub k hkS]] at this
        rcases hbulk z (hfix_z z hz) (hbox_z z hz) hgt2 with hF | ⟨k, hkS, hD⟩ | hR
        · exact Or.inl hF
        · have hlmk : cfg.lmMask k = true := by rcases hS_sub k hkS with rfl | rfl | rfl; exacts [hlm123.1, hlm123.2.1, hlm123.2.2]
          have hdz := hdom_all z (hsub_all z hz)
          exact Or.inr (Or.inr ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z),
            restGamma4F_hasDerivWithinAt_axis k cfg z (fun i => by linarith [(hdz.2.2.1 i).1]) hdz.2.2.2
              (hlm_all z (hsub_all z hz)) (fun h => by rw [hlmk] at h; cases h),
            div_pos hD (Real.sqrt_pos.mpr hdz.2.2.2)⟩)
        · exact Or.inr (Or.inl hR))
      x (fun i => by
        by_cases h : i = ax1 ∨ i = ax2 ∨ i = ax3
        · simpa only [lo, hi, h, ↓reduceIte] using hbox i h
        · simp only [lo, hi, h, ↓reduceIte]; have heq := hfix i (by tauto) (by tauto) (by tauto); exact ⟨le_of_eq heq.symm, le_of_eq heq⟩)
  -- Induct on `S ⊆ {ax1, ax2, ax3}` by cardinality (covers all 8 subsets in one shot!)
  have hcube : ∀ (n : ℕ) (S : Finset (Fin 6)), S.card = n → (∀ k ∈ S, k = ax1 ∨ k = ax2 ∨ k = ax3) →
      ∀ x, (∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) → P x := by
    intro n; induction n with
    | zero =>
      intro S hcard _ x hfix hbox
      have hSe : S = ∅ := Finset.card_eq_zero.mp hcard; subst hSe
      have hx1 := hbox ax1 (Or.inl rfl); have hx2 := hbox ax2 (Or.inr (Or.inl rfl)); have hx3 := hbox ax3 (Or.inr (Or.inr rfl))
      simp only [Finset.notMem_empty, ↓reduceIte] at hx1 hx2 hx3
      exact h000 x hfix (le_antisymm hx1.2 hx1.1) (le_antisymm hx2.2 hx2.1) (le_antisymm hx3.2 hx3.1)
    | succ m ih =>
      intro S hcard hS_sub x hfix hbox
      refine hstep S hS_sub
        (fun k hkS z hfz hbz hzk => ih (S.erase k) (by rw [Finset.card_erase_of_mem hkS, hcard]; omega)
          (fun j hj => hS_sub j (Finset.mem_of_mem_erase hj)) z hfz fun j hj => by
            by_cases hjk : j = k
            · subst hjk; simp [hzk]
            · have := hbz j hj; simpa [Finset.mem_erase, hjk] using this)
        (fun z hfz hbz hgt => by
          have hb1 := hbz ax1 (Or.inl rfl); have hb2 := hbz ax2 (Or.inr (Or.inl rfl)); have hb3 := hbz ax3 (Or.inr (Or.inr rfl))
          by_cases h1 : ax1 ∈ S <;> by_cases h2 : ax2 ∈ S <;> by_cases h3 : ax3 ∈ S
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            have hSeq : S = {ax1, ax2, ax3} := Finset.ext fun j => ⟨fun hj => by rcases hS_sub j hj with rfl | rfl | rfl <;> simp,
              fun hj => by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with rfl | rfl | rfl <;> assumption⟩
            rw [hSeq]; exact h111 z hfz (hgt ax1 h1) hb1.2 (hgt ax2 h2) hb2.2 (hgt ax3 h3) hb3.2
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            have hSeq : S = {ax1, ax2} := Finset.ext fun j => ⟨fun hj => by rcases hS_sub j hj with rfl | rfl | rfl; simp; simp; exact absurd hj h3,
              fun hj => by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with rfl | rfl <;> assumption⟩
            rw [hSeq]; exact h110 z hfz (hgt ax1 h1) hb1.2 (hgt ax2 h2) hb2.2 (le_antisymm hb3.2 hb3.1)
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            have hSeq : S = {ax1, ax3} := Finset.ext fun j => ⟨fun hj => by rcases hS_sub j hj with rfl | rfl | rfl; simp; exact absurd hj h2; simp,
              fun hj => by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with rfl | rfl <;> assumption⟩
            rw [hSeq]; exact h101 z hfz (hgt ax1 h1) hb1.2 (le_antisymm hb2.2 hb2.1) (hgt ax3 h3) hb3.2
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            rcases h100 z hfz (hgt ax1 h1) hb1.2 (le_antisymm hb2.2 hb2.1) (le_antisymm hb3.2 hb3.1) with hF | hD | hR
            · exact Or.inl hF
            · exact Or.inr (Or.inl ⟨ax1, h1, hD⟩)
            · exact Or.inr (Or.inr hR)
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            have hSeq : S = {ax2, ax3} := Finset.ext fun j => ⟨fun hj => by rcases hS_sub j hj with rfl | rfl | rfl; exact absurd hj h1; simp; simp,
              fun hj => by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with rfl | rfl <;> assumption⟩
            rw [hSeq]; exact h011 z hfz (le_antisymm hb1.2 hb1.1) (hgt ax2 h2) hb2.2 (hgt ax3 h3) hb3.2
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            rcases h010 z hfz (le_antisymm hb1.2 hb1.1) (hgt ax2 h2) hb2.2 (le_antisymm hb3.2 hb3.1) with hF | hD | hR
            · exact Or.inl hF
            · exact Or.inr (Or.inl ⟨ax2, h2, hD⟩)
            · exact Or.inr (Or.inr hR)
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            rcases h001 z hfz (le_antisymm hb1.2 hb1.1) (le_antisymm hb2.2 hb2.1) (hgt ax3 h3) hb3.2 with hF | hD | hR
            · exact Or.inl hF
            · exact Or.inr (Or.inl ⟨ax3, h3, hD⟩)
            · exact Or.inr (Or.inr hR)
          · have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
              rcases hS_sub j hj with rfl | rfl | rfl <;> contradiction
            rw [hSe] at hcard; simp at hcard)
        x hfix hbox
  intro x hfix h1l h1h h2l h2h h3l h3h
  exact hcube _ {ax1, ax2, ax3} rfl (fun k hk => by simp at hk; rcases hk with rfl | rfl | rfl <;> tauto) x hfix fun j hj => by
    rcases hj with rfl | rfl | rfl <;> simp [h1l, h1h, h2l, h2h, h3l, h3h]

/-! ## 5. 5-Wing `{1, 2, 3, 4, 5}` `V4` Downward-Fermat Cascade (`cgs = []`) -/

theorem v4_fermat_cascade_5 (cfg : RestFormulaCfg) (y1 : ℝ)
    (h1l : (2.4635 : ℝ) ≤ y1) (h1h : y1 ≤ 2.6508)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm_w : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 3 = true ∧
      cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hy4eq2 : ∀ y2 y3 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 2 y5 y6))
    (hp2356 : ∀ y4, 2 < y4 → y4 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) ∨ 0 < restDerivTarget 3 cfg (vec6 y1 2 2 y4 2 2))
    (hp235 : ∀ y4 y6, 2 < y4 → y4 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) ∨
      (∃ k ∈ ({3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 2 y6)))
    (hp23 : ∀ y4 y5 y6, 2 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) ∨
      (∃ k ∈ ({3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 y5 y6)))
    (hp25 : ∀ y3 y4 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y4 → y4 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) ∨
      (∃ k ∈ ({2, 3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 2 y6)))
    (hp26 : ∀ y3 y4 y5, 2 < y3 → y3 ≤ 2 * hminus → 2 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) ∨
      (∃ k ∈ ({2, 3, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 2)))
    (hp2 : ∀ y3 y4 y5 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y4 → y4 ≤ 2 * hminus →
      2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) ∨
      (∃ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 y6)))
    (hpnone : ∀ y2 y3 y4 y5 y6, 2 < y2 → y2 ≤ 2 * hminus → 2 < y3 → y3 ≤ 2 * hminus →
      2 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨
      (∃ k ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 y4 y5 y6))) :
    ∀ y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) := by
  have h2m : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have hP_v4 : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x, 0 < restGamma4F cfg (permAct p x) → 0 < restGamma4F cfg x := fun p hp x h => by
    rwa [restGamma4F_perm_V4 cfg p hp x] at h
  have hvec : ∀ z : Fin 6 → ℝ, z = vec6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z => by funext i; fin_cases i <;> rfl
  have hrun : ∀ (S : Finset (Fin 6)), 0 ∉ S →
      (∀ k ∈ S, ∀ z, z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ (if i ∈ S then 2 * hminus else 2)) →
        z k = 2 → 0 < restGamma4F cfg z) →
      (∀ z, z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ (if i ∈ S then 2 * hminus else 2)) →
        (∀ k ∈ S, 2 < z k) → 0 < restGamma4F cfg z ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg z)) →
      ∀ x, x 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ x i ∧ x i ≤ (if i ∈ S then 2 * hminus else 2)) →
        0 < restGamma4F cfg x := by
    intro S h0S hfaces hbulk x hx0 hbox
    let lo : Fin 6 → ℝ := fun i => if i = 0 then y1 else 2
    let hi : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i ∈ S then 2 * hminus else 2
    have hdom_z : ∀ z : Fin 6 → ℝ, (∀ i, lo i ≤ z i ∧ z i ≤ hi i) → RestCornerDom z := fun z hz => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz 0).1)
      refine restCornerDom_of_bounds (by linarith) (by linarith) fun i => ?_
      by_cases hi0 : i = 0
      · subst hi0; exact ⟨by linarith [hz0], by linarith [hz0, two_hplus_le_sqrt8, two_hplus_eq]⟩
      · have hzi := hz i; simp only [lo, hi, hi0, ↓reduceIte] at hzi
        exact ⟨hzi.1, le_trans hzi.2 (by split_ifs <;> linarith [two_hminus_le_sqrt8, nb17_two_hminus_bounds.1])⟩
    have hlm_z : ∀ z : Fin 6 → ℝ, (∀ i, lo i ≤ z i ∧ z i ≤ hi i) → ∀ i, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun z hz i => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz 0).1)
      have hzi := (hz i).2
      by_cases hi0 : i = 0
      · subst hi0; rwa [hz0]
      · have hi_w : cfg.lmMask i = true := by
          fin_cases i <;> first | exact absurd rfl hi0 | exact hlm_w.1 | exact hlm_w.2.1 | exact hlm_w.2.2.1 | exact hlm_w.2.2.2.1 | exact hlm_w.2.2.2.2
        simp only [hi, hi0, ↓reduceIte] at hzi
        simp only [hi_w, ↓reduceIte]
        split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
    have hres := pos_of_downward_fermat_left (S := S) (a := lo) (b := hi) (G := fun _ => False)
      (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (lo i) (hi i))
        (fun z hz i => by linarith [((hdom_z z fun j => hz j (Set.mem_univ j)).2.2.1 i).1])
        (fun z hz => (hdom_z z fun j => hz j (Set.mem_univ j)).2.2.2))
      (fun _ _ _ _ _ h => False.elim h)
      (fun k hkS z hz hzk => by
        have hk0 : k ≠ 0 := fun h => h0S (h ▸ hkS)
        have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz 0).1)
        exact Or.inl (hfaces k hkS z hz0 (fun i hi0 => by simpa [lo, hi, hi0] using hz i) (by simpa [lo, hk0] using hzk)))
      (fun z hz hgt => by
        have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz 0).1)
        have hgt2 : ∀ k ∈ S, 2 < z k := fun k hkS => by
          have hk0 : k ≠ 0 := fun h => h0S (h ▸ hkS); simpa [lo, hk0] using hgt k hkS
        rcases hbulk z hz0 (fun i hi0 => by simpa [lo, hi, hi0] using hz i) hgt2 with hF | ⟨k, hkS, hD⟩
        · exact Or.inl hF
        · have hlmk : cfg.lmMask k = true := by
            rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hkS h0S
            · exact hlm_w.1
            · exact hlm_w.2.1
            · exact hlm_w.2.2.1
            · exact hlm_w.2.2.2.1
            · exact hlm_w.2.2.2.2
          have hdz := hdom_z z hz
          exact Or.inr (Or.inr ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z),
            restGamma4F_hasDerivWithinAt_axis k cfg z (fun i => by linarith [(hdz.2.2.1 i).1]) hdz.2.2.2
              (hlm_z z hz) (fun h => by rw [hlmk] at h; cases h),
            div_pos hD (Real.sqrt_pos.mpr hdz.2.2.2)⟩))
      x (fun i => by by_cases hi0 : i = 0; subst hi0; simp [lo, hi, hx0]; simpa [lo, hi, hi0] using hbox i hi0)
    exact hres.resolve_right id
  -- Helper: V4 symmetry transport of `0 < restGamma4F cfg (vec6 ...)`
  have h1s : ∀ z : Fin 6 → ℝ, (∀ i, i ≠ 0 → 2 ≤ z i ∧ z i ≤ (if i ∈ ({3} : Finset (Fin 6)) then 2 * hminus else 2)) →
      z 1 = 2 ∧ z 2 = 2 ∧ z 4 = 2 ∧ z 5 = 2 ∧ 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := fun z h => by
    have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
    have h4 := h 4 (by decide); have h5 := h 5 (by decide); simp at h1 h2 h3 h4 h5
    exact ⟨le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1, le_antisymm h5.2 h5.1, h3.1, h3.2⟩
  -- Layer 1: S = {3}
  have c3 : ∀ y4, 2 ≤ y4 → y4 ≤ 2 * hminus → 0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) := fun y4 h4l h4h =>
    hrun {3} (by decide)
      (fun k hk z hz0 hbz hzk => by
        simp at hk; subst hk; obtain ⟨e1, e2, e4, e5, _, _⟩ := h1s z hbz
        rw [hvec z, hz0, e1, e2, hzk, e4, e5]; exact hy4eq2 2 2 2 2 le_rfl h2m le_rfl h2m le_rfl h2m le_rfl h2m)
      (fun z hz0 hbz hgt => by
        obtain ⟨e1, e2, e4, e5, _, h3h⟩ := h1s z hbz; rw [hvec z, hz0, e1, e2, e4, e5]
        exact (hp2356 (z 3) (hgt 3 (by simp)) h3h).imp id fun hD => ⟨3, by simp, hD⟩)
      (vec6 y1 2 2 y4 2 2) rfl (fun i hi => by fin_cases i <;> simp [vec6, h4l, h4h] at hi ⊢)
  -- Layer 2: S = {3, 5} and V4 orbit
  have c35 : ∀ y4 y6, 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) := fun y4 y6 h4l h4h h6l h6h =>
    hrun {3, 5} (by decide)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
        have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1]
        simp at hk; rcases hk with rfl | rfl
        · rw [hzk]; exact hy4eq2 2 2 2 (z 5) le_rfl h2m le_rfl h2m le_rfl h2m h5.1 h5.2
        · rw [hzk]; exact c3 (z 3) h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
        have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1]
        exact hp235 (z 3) (z 5) (hgt 3 (by simp)) h3.2 (hgt 5 (by simp)) h5.2)
      (vec6 y1 2 2 y4 2 y6) rfl (fun i hi => by fin_cases i <;> simp [vec6, h4l, h4h, h6l, h6h] at hi ⊢)
  have c34 : ∀ y4 y5, 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 2) := fun y4 y5 h4l h4h h5l h5h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [show permAct cOxIdx1 (vec6 y1 2 2 y4 y5 2) = vec6 y1 2 2 y4 2 y5 by funext i; fin_cases i <;> rfl]; exact c35 y4 y5 h4l h4h h5l h5h)
  have c23 : ∀ y3 y4, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 2) := fun y3 y4 h3l h3h h4l h4h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [show permAct cOxIdx2 (vec6 y1 2 y3 y4 2 2) = vec6 y1 2 2 y4 2 y3 by funext i; fin_cases i <;> rfl]; exact c35 y4 y3 h4l h4h h3l h3h)
  -- Layer 3: S = {3,4,5}, {2,3,5}, {2,3,4}
  have c345 : ∀ y4 y5 y6, 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) := fun y4 y5 y6 h4l h4h h5l h5h h6l h6h =>
    hrun {3, 4, 5} (by decide)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
        have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1]
        simp at hk; rcases hk with rfl | rfl | rfl
        · rw [hzk]; exact hy4eq2 2 2 (z 4) (z 5) le_rfl h2m le_rfl h2m h4.1 h4.2 h5.1 h5.2
        · rw [hzk]; exact c35 (z 3) (z 5) h3.1 h3.2 h5.1 h5.2
        · rw [hzk]; exact c34 (z 3) (z 4) h3.1 h3.2 h4.1 h4.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
        have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1]
        exact hp23 (z 3) (z 4) (z 5) (hgt 3 (by simp)) h3.2 (hgt 4 (by simp)) h4.2 (hgt 5 (by simp)) h5.2)
      (vec6 y1 2 2 y4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp [vec6, h4l, h4h, h5l, h5h, h6l, h6h] at hi ⊢)
  have c235 : ∀ y3 y4 y6, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) := fun y3 y4 y6 h3l h3h h4l h4h h6l h6h =>
    hrun {2, 3, 5} (by decide)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
        have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h4.2 h4.1]
        simp at hk; rcases hk with rfl | rfl | rfl
        · rw [hzk]; exact c35 (z 3) (z 5) h3.1 h3.2 h5.1 h5.2
        · rw [hzk]; exact hy4eq2 2 (z 2) 2 (z 5) le_rfl h2m h2.1 h2.2 le_rfl h2m h5.1 h5.2
        · rw [hzk]; exact c23 (z 2) (z 3) h2.1 h2.2 h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
        have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h4.2 h4.1]
        exact hp25 (z 2) (z 3) (z 5) (hgt 2 (by simp)) h2.2 (hgt 3 (by simp)) h3.2 (hgt 5 (by simp)) h5.2)
      (vec6 y1 2 y3 y4 2 y6) rfl (fun i hi => by fin_cases i <;> simp [vec6, h3l, h3h, h4l, h4h, h6l, h6h] at hi ⊢)
  have c234 : ∀ y3 y4 y5, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) := fun y3 y4 y5 h3l h3h h4l h4h h5l h5h =>
    hrun {2, 3, 4} (by decide)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
        have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h5.2 h5.1]
        simp at hk; rcases hk with rfl | rfl | rfl
        · rw [hzk]; exact c34 (z 3) (z 4) h3.1 h3.2 h4.1 h4.2
        · rw [hzk]; exact hy4eq2 2 (z 2) (z 4) 2 le_rfl h2m h2.1 h2.2 h4.1 h4.2 le_rfl h2m
        · rw [hzk]; exact c23 (z 2) (z 3) h2.1 h2.2 h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
        have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h5.2 h5.1]
        exact hp26 (z 2) (z 3) (z 4) (hgt 2 (by simp)) h2.2 (hgt 3 (by simp)) h3.2 (hgt 4 (by simp)) h4.2)
      (vec6 y1 2 y3 y4 y5 2) rfl (fun i hi => by fin_cases i <;> simp [vec6, h3l, h3h, h4l, h4h, h5l, h5h] at hi ⊢)
  -- Layer 4: S = {2,3,4,5}
  have c2345 : ∀ y3 y4 y5 y6, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) := fun y3 y4 y5 y6 h3l h3h h4l h4h h5l h5h h6l h6h =>
    hrun {2, 3, 4, 5} (by decide)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
        have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1]
        simp at hk; rcases hk with rfl | rfl | rfl | rfl
        · rw [hzk]; exact c345 (z 3) (z 4) (z 5) h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
        · rw [hzk]; exact hy4eq2 2 (z 2) (z 4) (z 5) le_rfl h2m h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
        · rw [hzk]; exact c235 (z 2) (z 3) (z 5) h2.1 h2.2 h3.1 h3.2 h5.1 h5.2
        · rw [hzk]; exact c234 (z 2) (z 3) (z 4) h2.1 h2.2 h3.1 h3.2 h4.1 h4.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
        have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1]
        exact hp2 (z 2) (z 3) (z 4) (z 5) (hgt 2 (by simp)) h2.2 (hgt 3 (by simp)) h3.2 (hgt 4 (by simp)) h4.2 (hgt 5 (by simp)) h5.2)
      (vec6 y1 2 y3 y4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp [vec6, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h] at hi ⊢)
  -- Layer 5: full 5-wing {1,2,3,4,5}
  intro y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  refine hrun {1, 2, 3, 4, 5} (by decide)
    (fun k hk z hz0 hbz hzk => by
      have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
      have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
      rw [hvec z, hz0]
      simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl
      · rw [hzk]; exact c2345 (z 2) (z 3) (z 4) (z 5) h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
      · rw [hzk]; exact hP_v4 cOxIdx1 (Or.inl rfl) _
          (by rw [show permAct cOxIdx1 (vec6 y1 (z 1) 2 (z 3) (z 4) (z 5)) = vec6 y1 2 (z 1) (z 3) (z 5) (z 4) by funext i; fin_cases i <;> rfl]
              exact c2345 (z 1) (z 3) (z 5) (z 4) h1.1 h1.2 h3.1 h3.2 h5.1 h5.2 h4.1 h4.2)
      · rw [hzk]; exact hy4eq2 (z 1) (z 2) (z 4) (z 5) h1.1 h1.2 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
      · rw [hzk]; exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _
          (by rw [show permAct cOxIdx2 (vec6 y1 (z 1) (z 2) (z 3) 2 (z 5)) = vec6 y1 2 (z 5) (z 3) (z 1) (z 2) by funext i; fin_cases i <;> rfl]
              exact c2345 (z 5) (z 3) (z 1) (z 2) h5.1 h5.2 h3.1 h3.2 h1.1 h1.2 h2.1 h2.2)
      · rw [hzk]; exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _
          (by rw [show permAct cOxIdx3 (vec6 y1 (z 1) (z 2) (z 3) (z 4) 2) = vec6 y1 2 (z 4) (z 3) (z 2) (z 1) by funext i; fin_cases i <;> rfl]
              exact c2345 (z 4) (z 3) (z 2) (z 1) h4.1 h4.2 h3.1 h3.2 h2.1 h2.2 h1.1 h1.2))
    (fun z hz0 hbz hgt => by
      have h1 := hbz 1 (by decide); have h2 := hbz 2 (by decide); have h3 := hbz 3 (by decide)
      have h4 := hbz 4 (by decide); have h5 := hbz 5 (by decide); simp at h1 h2 h3 h4 h5
      rw [hvec z, hz0]
      exact hpnone (z 1) (z 2) (z 3) (z 4) (z 5) (hgt 1 (by simp)) h1.2 (hgt 2 (by simp)) h2.2
        (hgt 3 (by simp)) h3.2 (hgt 4 (by simp)) h4.2 (hgt 5 (by simp)) h5.2)
    (vec6 y1 y2 y3 y4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp [vec6, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h] at hi ⊢)

end Kepler.Nli.RestCompact.CombinatorsW0
