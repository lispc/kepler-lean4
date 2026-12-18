module

public import Kepler.Text.Local.LocalFan.WedgeAzimOrder

@[expose] public section

/-!
# Local Fan Dart Bijections and Interior Angles (`local_lemmas.hl` Part 3, `OZQVSFF`)

Port of the dart-set decomposition, vertex-orbit bijection, and half-plane
interior-angle theorems from Flyspeck `local/local_lemmas.hl`:
* `WEDGE_GE_AZIM_LE`, `LOFA_DARTS_FF_UNION_SWITCH_FF`, `SELF_CYCLIC_IMP_BIJ`.
* `LOFA_IMP_EE_TWO_ELMS`, `LOFA_IMP_BIJ_VV`, `MOST_EXPAND_IN_WEDGE_GE`.
* `OZQVSFF` and `IN_CONV0`.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-- HOL `WEDGE_GE_AZIM_LE` (local_lemmas.hl:1741). -/
theorem WEDGE_GE_AZIM_LE (x v0 v1 w1 w2 : V3) :
    x ∈ wedgeGe_p2 v0 v1 w1 w2 ↔ azim v0 v1 w1 x ≤ azim v0 v1 w1 w2 :=
  ⟨fun h => h.2, fun h => ⟨azim_nonneg v0 v1 w1 x, h⟩⟩

/-- HOL `IN_WEDGE_IMP_AZIM_LE` (local_lemmas.hl:1747). -/
theorem IN_WEDGE_IMP_AZIM_LE {v0 v1 w1 w2 x y : V3} (hy : y ∈ wedgeGe_p2 v0 v1 w1 w2)
    (hxy : azim v0 v1 w1 x ≤ azim v0 v1 w1 y)
    (hx : ¬ Collinear ℝ ({v0, v1, x} : Set V3))
    (hy2 : ¬ Collinear ℝ ({v0, v1, y} : Set V3))
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3)) :
    azim v0 v1 x y ≤ azim v0 v1 w1 w2 := by
  have e1 := sum4_azim_fan (fun h => hw1 (collinear3_of_eq h)) hw1 hx hy2 hxy
  linarith [azim_nonneg v0 v1 w1 x, hy.2]

/-- HOL `LOFA_IN_V_SO_DO_RHO_NODE_V` (local_lemmas.hl:1776). -/
theorem LOFA_IN_V_SO_DO_RHO_NODE_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    rhoNode1_p2 FF v ∈ V := by
  have h1 : rhoNode1_p2 FF v ∈ orbitF_p2 (rhoNode1_p2 FF) v := ⟨1, rfl⟩
  rwa [LOCAL_FAN_ORBIT_MAP_V h hv] at h1

/-- HOL `EXISTS_INVERSE_OF_V` (local_lemmas.hl:1769). -/
theorem EXISTS_INVERSE_OF_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∃ vv : V3, vv ∈ V ∧ rhoNode1_p2 FF vv = v := by
  obtain ⟨p, hp0, hpx, -⟩ := la5_orbit_cycle (fun _u hu => LOCAL_FAN_ORBIT_MAP_V h hu) hv
  refine ⟨(rhoNode1_p2 FF)^[p - 1] v, LOCAL_FAN_ITER_RHO_NODE_IN_V h hv (p - 1), ?_⟩
  rw [← Function.iterate_succ_apply' (rhoNode1_p2 FF), show (p - 1).succ = p by omega, hpx]

/-- HOL `LOFA_IMAGE_RHO_NODE_IDE` (local_lemmas.hl:1762). -/
theorem LOFA_IMAGE_RHO_NODE_IDE (h : localFan_p2 V E FF) :
    Set.image (rhoNode1_p2 FF) V = V := by
  ext x
  exact ⟨fun ⟨_, hy, hx⟩ => hx ▸ LOFA_IN_V_SO_DO_RHO_NODE_V h hy, EXISTS_INVERSE_OF_V h⟩

/-- HOL `HYP_MAPS_INVERSABLE` (local_lemmas.hl:1784). -/
theorem HYP_MAPS_INVERABLE {α : Type*} [DecidableEq α] (H : Hypermap α) :
    H.faceMap.symm.trans H.faceMap = Equiv.refl α ∧
      H.nodeMap.symm.trans H.nodeMap = Equiv.refl α ∧
      H.edgeMap.symm.trans H.edgeMap = Equiv.refl α ∧
      H.faceMap.trans H.faceMap.symm = Equiv.refl α ∧
      H.nodeMap.trans H.nodeMap.symm = Equiv.refl α ∧
      H.edgeMap.trans H.edgeMap.symm = Equiv.refl α :=
  ⟨Equiv.symm_trans_self _, Equiv.symm_trans_self _, Equiv.symm_trans_self _,
   Equiv.self_trans_symm _, Equiv.self_trans_symm _, Equiv.self_trans_symm _⟩

/-- HOL `LOFA_DARTS_FF_UNION_SWITCH_FF` (local_lemmas.hl:1795). -/
theorem LOFA_DARTS_FF_UNION_SWITCH_FF (h : localFan_p2 V E FF) :
    dartsOfHyp_p2 E V = FF ∪ {p : V3 × V3 | (p.2, p.1) ∈ FF} := by
  have hkeep := h
  obtain ⟨HS, hd, hE, -, -, -, ⟨x, hx, hFx⟩, -, hunion, -⟩ := h
  have hswap : ∀ d ∈ (↑HS.darts : Set (V3 × V3)),
      (HS.edgeMap : V3 × V3 → V3 × V3) d = (d.2, d.1) := fun d hdD => by
    rw [hE]; simp [eeOfHyp_p2, hd ▸ hdD]
  have hswapSymm : ∀ d ∈ (↑HS.darts : Set (V3 × V3)),
      (HS.edgeMap.symm : V3 × V3 → V3 × V3) d = (d.2, d.1) := fun d hdD => by
    have h1 := hswap _ (Finset.mem_coe.mpr (HS.edgeMap_symm_apply_mem (Finset.mem_coe.mp hdD)))
    rw [Equiv.apply_symm_apply] at h1
    exact Prod.ext (congrArg Prod.snd h1).symm (congrArg Prod.fst h1).symm
  have hnode : ∀ u ∈ FF, (HS.nodeMap : V3 × V3 → V3 × V3) u =
      (((HS.faceMap.symm : V3 × V3 → V3 × V3) u).2,
       ((HS.faceMap.symm : V3 × V3 → V3 × V3) u).1) := fun u huF => by
    have hsymmF : (HS.faceMap.symm : V3 × V3 → V3 × V3) u ∈ FF :=
      hFx ▸ HS.face_symm_mem (hFx ▸ huF)
    have hNF : (HS.nodeMap : V3 × V3 → V3 × V3) u =
        (HS.edgeMap.symm : V3 × V3 → V3 × V3) ((HS.faceMap.symm : V3 × V3 → V3 × V3) u) := by
      have h0 := congrArg (fun p : Equiv.Perm (V3 × V3) => p (HS.faceMap.symm u))
        HS.nodeMap_mul_faceMap
      simpa [Equiv.Perm.mul_apply] using h0
    rw [hNF, hswapSymm _ (hd ▸ la5_FF_subset_darts hkeep hsymmF)]
  ext d
  constructor
  · intro dmem
    rw [← hd, hunion x hx, ← hFx] at dmem
    rcases dmem with h1 | ⟨u, huF, rfl⟩
    · exact Or.inl h1
    · right
      show ((HS.nodeMap u).2, (HS.nodeMap u).1) ∈ FF
      rw [hnode u huF]
      exact hFx ▸ HS.face_symm_mem (hFx ▸ huF)
  · rintro (h1 | h2)
    · exact la5_FF_subset_darts hkeep h1
    · have hsd : (d.2, d.1) ∈ (↑HS.darts : Set (V3 × V3)) := hd ▸ la5_FF_subset_darts hkeep h2
      have hed : (HS.edgeMap : V3 × V3 → V3 × V3) (d.2, d.1) = d := hswap (d.2, d.1) hsd
      rw [← hd, ← hed]
      exact Finset.mem_coe.mpr (HS.edgeMap_apply_mem (Finset.mem_coe.mp hsd))

private theorem la5_orbit_period {α : Type*} (f : α → α) {S : Set α}
    (h : ∀ x ∈ S, S = orbitF_p2 f x) {x : α} (hx : x ∈ S) :
    ∃ p : ℕ, 0 < p ∧ f^[p] x = x := by
  have hfx : f x ∈ S := (h x hx).symm ▸ ⟨1, rfl⟩
  obtain ⟨n, hn⟩ : x ∈ orbitF_p2 f (f x) := (h (f x) hfx) ▸ hx
  exact ⟨n + 1, Nat.succ_pos n, by rwa [Function.iterate_succ_apply]⟩

private theorem la5_iterate_mod {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (n : ℕ) : f^[n] x = f^[n % q] x := by
  have hmul : ∀ k, f^[k * q] x = x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hqx, ih]
  calc f^[n] x = f^[n % q + n / q * q] x := by rw [Nat.add_comm, Nat.div_add_mod']
    _ = f^[n % q] (f^[n / q * q] x) := Function.iterate_add_apply _ _ _ _
    _ = f^[n % q] x := by rw [hmul]

/-- HOL `SELF_CYCLIC_IMP_FINITE` (local_lemmas.hl:1843). -/
theorem SELF_CYCLIC_IMP_FINITE {α : Type*} (f : α → α) (V : Set α)
    (h : ∀ x ∈ V, V = orbitF_p2 f x) : V.Finite := by
  by_cases hV : V = ∅
  · simp [hV]
  · obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.mp hV
    obtain ⟨p, hp0, hper⟩ := la5_orbit_period f h hx₀
    refine (FINTE_OF_N_FIRST_ELMS2 f x₀ p).subset fun y hy => ?_
    obtain ⟨m, rfl⟩ : y ∈ orbitF_p2 f x₀ := (h x₀ hx₀) ▸ hy
    exact ⟨m % p, Nat.mod_lt _ hp0, (la5_iterate_mod f hper m).symm⟩

/-- HOL `SELF_CYCLIC_IMP_BIJ` (local_lemmas.hl:1879). -/
theorem SELF_CYCLIC_IMP_BIJ {α : Type*} (f : α → α) (S : Set α)
    (h : ∀ x ∈ S, S = orbitF_p2 f x) : Set.BijOn f S S := by
  refine ⟨fun y hy => (h y hy).symm ▸ ⟨1, rfl⟩, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨q, hq0, hqb⟩ := la5_orbit_period f h hb
    obtain ⟨m, rfl⟩ : a ∈ orbitF_p2 f b := (h b hb) ▸ ha
    have hc : f^[m] (f b) = f b := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hab]
    have hbq : b = f^[q - 1] (f b) := by
      rw [← Function.iterate_succ_apply, show (q - 1).succ = q by omega, hqb]
    calc f^[m] b = f^[m] (f^[q - 1] (f b)) := by rw [← hbq]
      _ = f^[q - 1] (f^[m] (f b)) := by
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      _ = b := by rw [hc, ← hbq]
  · intro z hz
    obtain ⟨q, hq0, hqz⟩ := la5_orbit_period f h hz
    refine ⟨f^[q - 1] z, (h z hz).symm ▸ ⟨q - 1, rfl⟩, ?_⟩
    rw [← Function.iterate_succ_apply' f, show (q - 1).succ = q by omega, hqz]

/-- HOL `LOFA_IN_E_IMP_IN_FF` (local_lemmas.hl:1887). -/
theorem LOFA_IN_E_IMP_IN_FF (h : localFan_p2 V E FF) {a b : V3}
    (he : ({a, b} : Set V3) ∈ E) : (a, b) ∈ FF ∨ (b, a) ∈ FF := by
  have h1 : (a, b) ∈ dartsOfHyp_p2 E V := Or.inl he
  rwa [LOFA_DARTS_FF_UNION_SWITCH_FF h] at h1

/-- HOL `LOFA_IMP_EE_TWO_ELMS` (local_lemmas.hl:1899). -/
theorem LOFA_IMP_EE_TWO_ELMS (h : localFan_p2 V E FF) {vv v : V3} (hvv : vv ∈ V)
    (hr : rhoNode1_p2 FF vv = v) : EE_p2 v E = {rhoNode1_p2 FF v, vv} := by
  have hvV : v ∈ V := hr ▸ LOFA_IN_V_SO_DO_RHO_NODE_V h hvv
  have hpro := LOCAL_FAN_RHO_NODE_PROS h
  have hinj : Set.InjOn (rhoNode1_p2 FF) V :=
    (SELF_CYCLIC_IMP_BIJ (rhoNode1_p2 FF) V fun x hx => (LOCAL_FAN_ORBIT_MAP_V h hx).symm).2.1
  ext w
  simp only [EE_p2, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    rcases LOFA_IN_E_IMP_IN_FF h hw with hF | hF
    · exact Or.inl (congrArg Prod.snd (hpro.2 (v, w) hF))
    · have hwV := (LOCAL_FAN_IMP_IN_V h hF hF).1
      exact Or.inr (hinj hwV hvv ((congrArg Prod.snd (hpro.2 (w, v) hF)).symm.trans hr.symm))
  · rintro (hc | hc)
    · rw [hc]; exact LOCAL_FAN_IN_FF_IN_ORD_PAIRS h (hpro.1 v hvV)
    · rw [hc]
      have h2 : ({vv, rhoNode1_p2 FF vv} : Set V3) ∈ E :=
        LOCAL_FAN_IN_FF_IN_ORD_PAIRS h (hpro.1 vv hvv)
      rwa [hr, Set.pair_comm] at h2

/-- HOL `LOFA_CARD_EE_V_2` (local_lemmas.hl:1959). -/
theorem LOFA_CARD_EE_V_2 (h : localFan_p2 V E FF) {vv v : V3} (hvv : vv ∈ V)
    (hr : rhoNode1_p2 FF vv = v) : (EE_p2 v E).ncard = 2 := by
  have hne : rhoNode1_p2 FF v ≠ vv := hr ▸ LOCAL_FAN_IMP_NOT_SEMI_IDE h hvv
  rw [LOFA_IMP_EE_TWO_ELMS h hvv hr, Set.ncard_pair hne]

/-- HOL `LOFA_CARD_EE_V_1` (local_lemmas.hl:1967). -/
theorem LOFA_CARD_EE_V_1 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (EE_p2 v E).ncard = 2 := by
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h hv
  exact LOFA_CARD_EE_V_2 h hvv hrv

/-- HOL `RHO_NODE_INVERSE_POINT` (local_lemmas.hl:1976). -/
theorem RHO_NODE_INVERSE_POINT {w v : V3} (hw : (w, v) ∈ FF)
    (hun : ∀ ww : V3, (ww, v) ∈ FF → ww = w) : ivsRhoNode1_p2 FF v = w :=
  epsilonFixed hw hun

/-- HOL `AZIM_CYCLE_TWO_POINT_SET` (local_lemmas.hl:1982). -/
theorem AZIM_CYCLE_TWO_POINT_SET (a b v w : V3) :
    azimCycle_p2 ({a, b} : Set V3) v w a = b := by
  by_cases hab : a = b
  · subst hab; simp [azimCycle_p2]
  · have hcond : ¬(({a, b} : Set V3) ⊆ {a}) := fun hs => hab (hs (by simp)).symm
    simp only [azimCycle_p2, hcond, ↓reduceIte]
    refine epsilonFixed ⟨Ne.symm hab, by simp, fun q hq hqa => ?_⟩ fun u hu => ?_
    · rcases hq with rfl | rfl
      · exact absurd rfl hqa
      · exact Or.inr ⟨rfl, le_rfl⟩
    · rcases hu.2.1 with rfl | rfl
      · exact absurd rfl hu.1
      · rfl

/-- HOL `LOFA_IMP_BIJ_VV` (local_lemmas.hl:2016). -/
theorem LOFA_IMP_BIJ_VV (h : localFan_p2 V E FF) :
    Set.BijOn (rhoNode1_p2 FF) V V :=
  SELF_CYCLIC_IMP_BIJ (rhoNode1_p2 FF) V fun _ hx => (LOCAL_FAN_ORBIT_MAP_V h hx).symm

/-- HOL `MOST_EXPAND_IN_WEDGE_GE` (local_lemmas.hl:2027). -/
theorem MOST_EXPAND_IN_WEDGE_GE {v0 v1 w1 w2 x y : V3}
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
    (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3))
    (hx : ¬ Collinear ℝ ({v0, v1, x} : Set V3))
    (hy : ¬ Collinear ℝ ({v0, v1, y} : Set V3))
    (hyw : y ∈ wedgeGe_p2 v0 v1 w1 w2)
    (hxy : azim v0 v1 w1 x ≤ azim v0 v1 w1 y)
    (heq : azim v0 v1 x y = azim v0 v1 w1 w2) :
    azim v0 v1 w1 x = 0 ∧ azim v0 v1 y w2 = 0 := by
  have hv10 : v1 ≠ v0 := fun h => hw1 (collinear3_of_eq h)
  have e1 := sum4_azim_fan hv10 hw1 hx hy hxy
  have e2 := sum4_azim_fan hv10 hw1 hy hw2 hyw.2
  exact ⟨by linarith [azim_nonneg v0 v1 w1 x, azim_nonneg v0 v1 y w2],
         by linarith [azim_nonneg v0 v1 w1 x, azim_nonneg v0 v1 y w2]⟩

private theorem ozq_conv02_extract {a b x : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ x = α • a + β • b := by
  obtain ⟨f, hfin, hvec, hpos, hsum⟩ := hx
  by_cases hab : a = b
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    subst hab
    have hEq : hfin.toFinset = {a} := by ext w; simp
    rw [hEq, Finset.sum_singleton] at hvec hsum
    rw [hvec, hsum]; module
  · have hEq : hfin.toFinset = {a, b} := by ext w; simp
    rw [hEq, Finset.sum_pair hab] at hvec hsum
    exact ⟨f a, f b, hpos a (by simp), hpos b (by simp), hsum, hvec⟩

private theorem ozq_azim_pi_of_pos_combo {v w u : V3}
    (hw : ¬ Collinear ℝ ({0, v, w} : Set V3)) (hu : ¬ Collinear ℝ ({0, v, u} : Set V3))
    {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcombo : α • w + β • u = t • v) :
    azim 0 v w u = Real.pi := by
  have hv0 : v ≠ 0 := fun h => hw ((collinear_triple_iff (x := 0) (v := v) (u := w)).mpr (Or.inr h.symm))
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (by simpa using hv0)
  have hax : v - 0 = dist v 0 • e3 := by rw [dist_eq_norm]; exact halign
  have hvaxis : v = dist v 0 • e3 := by simpa using hax
  obtain ⟨hd11, hd22, -, hd12, hd13, hd23, -⟩ := id hon
  have hvz1 : v ⬝ᵥ e1 = 0 := by
    rw [hvaxis, WithLp.ofLp_smul 2, smul_dotProduct, dotProduct_comm, hd13]; simp
  have hvz2 : v ⬝ᵥ e2 = 0 := by
    rw [hvaxis, WithLp.ofLp_smul 2, smul_dotProduct, dotProduct_comm, hd23]; simp
  obtain ⟨-, -, h1f, h2f, hframes⟩ := azim_master 0 v w u
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 hon hax (by simpa using hv0)
  have hr1' : 0 < r1 := hr1 hw
  have hr2' : 0 < r2 := hr2 hu
  simp only [sub_zero] at hrep1 hrep2
  set θ := azim 0 v w u
  have he21 : e2 ⬝ᵥ e1 = 0 := dotProduct_comm e2 e1 ▸ hd12
  have dot1 : ∀ (a b c : ℝ), (a • e1 + b • e2 + c • v) ⬝ᵥ e1 = a := fun a b c => by
    simp [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, hd11, he21, hvz1]
  have dot2 : ∀ (a b c : ℝ), (a • e1 + b • e2 + c • v) ⬝ᵥ e2 = b := fun a b c => by
    simp [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, hd12, hd22, hvz2]
  have d1 : α * (r1 * Real.cos ψ) + β * (r2 * Real.cos (ψ + θ)) = 0 := by
    have h := congrArg (fun p : V3 => p ⬝ᵥ e1) hcombo
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
      hvz1, mul_zero] at h
    rwa [hrep1, dot1, hrep2, dot1] at h
  have d2 : α * (r1 * Real.sin ψ) + β * (r2 * Real.sin (ψ + θ)) = 0 := by
    have h := congrArg (fun p : V3 => p ⬝ᵥ e2) hcombo
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
      hvz2, mul_zero] at h
    rwa [hrep1, dot2, hrep2, dot2] at h
  have hβr2eq : β * r2 = α * r1 := by
    have h1 : β * r2 * Real.cos (ψ + θ) = -(α * r1 * Real.cos ψ) := by linarith
    have h2 : β * r2 * Real.sin (ψ + θ) = -(α * r1 * Real.sin ψ) := by linarith
    have hsq : (β * r2) ^ 2 = (α * r1) ^ 2 := by
      have hc1 := Real.cos_sq_add_sin_sq ψ
      have hc2 := Real.cos_sq_add_sin_sq (ψ + θ)
      calc (β * r2) ^ 2 = (β * r2) ^ 2 * (Real.cos (ψ + θ) ^ 2 + Real.sin (ψ + θ) ^ 2) := by
            rw [hc2, mul_one]
        _ = (β * r2 * Real.cos (ψ + θ)) ^ 2 + (β * r2 * Real.sin (ψ + θ)) ^ 2 := by ring
        _ = (-(α * r1 * Real.cos ψ)) ^ 2 + (-(α * r1 * Real.sin ψ)) ^ 2 := by rw [h1, h2]
        _ = (α * r1) ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
        _ = (α * r1) ^ 2 := by rw [hc1, mul_one]
    nlinarith [mul_pos hβ hr2', mul_pos hα hr1']
  have hαr1ne : α * r1 ≠ 0 := ne_of_gt (mul_pos hα hr1')
  have hcos : Real.cos ψ + Real.cos (ψ + θ) = 0 :=
    (mul_eq_zero.mp (by rw [← mul_assoc, ← mul_assoc, hβr2eq] at d1; linarith)).resolve_left hαr1ne
  have hsin : Real.sin ψ + Real.sin (ψ + θ) = 0 :=
    (mul_eq_zero.mp (by rw [← mul_assoc, ← mul_assoc, hβr2eq] at d2; linarith)).resolve_left hαr1ne
  rw [Real.cos_add] at hcos
  rw [Real.sin_add] at hsin
  have hcosm1 : Real.cos θ = -1 := by
    linear_combination Real.cos ψ * hcos + Real.sin ψ * hsin -
      (Real.cos θ + 1) * Real.cos_sq_add_sin_sq ψ
  have hsin0 : Real.sin θ = 0 := by nlinarith [Real.cos_sq_add_sin_sq θ]
  rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
  have hr0 : 0 ≤ (k : ℝ) * Real.pi := hk ▸ azim_nonneg 0 v w u
  have hr2 : (k : ℝ) * Real.pi < 2 * Real.pi := hk ▸ azim_lt_two_pi 0 v w u
  have hk1 : k = 1 := by
    have h0 : 0 ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
    have h2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast h0
    have hklt : k < 2 := by exact_mod_cast h2
    have hne0 : k ≠ 0 := by
      rintro rfl
      have hθ0 : θ = 0 := by simpa using hk.symm
      rw [hθ0, Real.cos_zero] at hcosm1; linarith
    omega
  subst hk1; simpa using hk.symm

private theorem ozq_affCombo_of_azim_0_or_pi {v a b : V3}
    (ha : ¬ Collinear ℝ ({0, v, a} : Set V3)) (_hb : ¬ Collinear ℝ ({0, v, b} : Set V3))
    (hz : azim 0 v a b = 0 ∨ azim 0 v a b = Real.pi) :
    ∃ c d : ℝ, b = c • a + d • v := by
  have hv0 : v ≠ 0 := fun h => ha ((collinear_triple_iff (x := 0) (v := v) (u := a)).mpr (Or.inr h.symm))
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (by simpa using hv0)
  have hax : v - 0 = dist v 0 • e3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨-, -, h1f, h2f, hframes⟩ := azim_master 0 v a b
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, -⟩ := hframes e1 e2 e3 hon hax (by simpa using hv0)
  have hr1ne : r1 ≠ 0 := ne_of_gt (hr1 ha)
  simp only [sub_zero] at hrep1 hrep2
  rcases hz with hz | hz
  · refine ⟨r2 / r1, h2f - r2 / r1 * h1f, (smul_right_injective (M := V3) hr1ne ?_).symm⟩
    dsimp only; rw [hz, add_zero] at hrep2
    rw [hrep1, hrep2, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr1ne,
      mul_sub, ← mul_assoc, mul_div_cancel₀ _ hr1ne]
    module
  · refine ⟨-(r2 / r1), h2f + r2 / r1 * h1f, (smul_right_injective (M := V3) hr1ne ?_).symm⟩
    dsimp only; rw [hz, Real.cos_add_pi, Real.sin_add_pi] at hrep2
    rw [hrep1, hrep2, smul_add, smul_smul, smul_smul, mul_neg, mul_div_cancel₀ _ hr1ne,
      mul_add, ← mul_assoc, mul_div_cancel₀ _ hr1ne]
    module

/-- HOL `OZQVSFF`: a plane passing through `0, u, v, w` separating `u, w` across line `0v` forces `interiorAngle1_p2 0 FF v = π`. -/
theorem OZQVSFF (h : convexLocalFan_p2 V E FF) {u v w : V3} {P : Set V3}
    (hsub : ({u, v, w} : Set V3) ⊆ V) (hP : plane_p2 P)
    (hsub2 : ({0, u, v, w} : Set V3) ⊆ P)
    (hdis : ({u, w} : Set V3) ∩ affineSpan ℝ ({0, v} : Set V3) = ∅)
    (hne : ¬ (((affineSpan ℝ ({v, 0} : Set V3) : Set V3) ∩
      conv0_p2 ({w, u} : Set V3)) = ∅)) :
    interiorAngle1_p2 0 FF v = Real.pi ∧
      rhoNode1_p2 FF v ∈ P ∧ ivsRhoNode1_p2 FF v ∈ P := by
  obtain ⟨hlo, hcvx⟩ := h
  have hlo' := hlo
  obtain ⟨-, -, -, -, -, hfan, -⟩ := hlo'
  have hvV : v ∈ V := hsub (by simp)
  have huV : u ∈ V := hsub (by simp)
  have hwV : w ∈ V := hsub (by simp)
  have hv0 : v ≠ 0 := fun hcon => hfan.2.2.2.1 (hcon ▸ hvV)
  have hpro := LOCAL_FAN_RHO_NODE_PROS hlo
  set ρ : V3 := rhoNode1_p2 FF v
  have hd0 : (v, ρ) ∈ FF := hpro.1 v hvV
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V hlo hvV
  have hEE : EE_p2 v E = {ρ, vv} := LOFA_IMP_EE_TWO_ELMS hlo hvv hrv
  have hcard : (EE_p2 v E).ncard = 2 := LOFA_CARD_EE_V_2 hlo hvv hrv
  have hdstar : azimCycle_p2 (EE_p2 v E) 0 v ρ = vv := by
    rw [hEE]; exact AZIM_CYCLE_TWO_POINT_SET ρ vv 0 v
  have hvivs : ivsRhoNode1_p2 FF v = vv := by
    refine RHO_NODE_INVERSE_POINT (hrv ▸ hpro.1 vv hvv) fun ww hww => ?_
    have hwwV := (LOCAL_FAN_IMP_IN_V hlo hww hww).1
    have hEq := congrArg Prod.snd (hpro.2 (ww, v) hww)
    exact (LOFA_IMP_BIJ_VV hlo).2.1 hwwV hvv (hEq.symm.trans hrv.symm)
  obtain ⟨hinfan, hwedge⟩ := hcvx (v, ρ) hd0
  simp only [azimInFan_p2, wedgeInFanGe_p2, hcard, Nat.one_lt_ofNat, ↓reduceIte, hdstar]
    at hinfan hwedge
  have hcolρ : ¬ Collinear ℝ ({0, v, ρ} : Set V3) :=
    hfan.2.2.2.2.1 {v, ρ} (LOCAL_FAN_IN_FF_IN_ORD_PAIRS hlo hd0)
  have hcolOf : ∀ q ∈ ({u, w} : Set V3), ¬ Collinear ℝ ({0, v, q} : Set V3) := fun q hq hcol => by
    rcases (collinear_triple_iff (x := 0) (v := v) (u := q)).mp hcol with hmem | hzero
    · exact absurd (Set.mem_inter hq hmem) (by rw [hdis]; simp)
    · exact hv0 hzero.symm
  have hcolU := hcolOf u (by simp)
  have hcolW := hcolOf w (by simp)
  obtain ⟨x, hxline, hxconv⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨α, β, hα, hβ, -, hxcombo⟩ := ozq_conv02_extract hxconv
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm hv0)).mp
    ((collinear_triple_iff (x := v) (v := 0) (u := x)).mpr (Or.inl hxline))
  have hapi : azim 0 v w u = Real.pi :=
    ozq_azim_pi_of_pos_combo hcolW hcolU hα hβ (t := 1 - c)
      (by rw [← hxcombo, sub_eq_iff_eq_add.mp hc]; module)
  have hθu : azim 0 v ρ u ≤ azim 0 v ρ vv := (hwedge huV).2
  have hθw : azim 0 v ρ w ≤ azim 0 v ρ vv := (hwedge hwV).2
  obtain ⟨hθdπ, hsector⟩ : azim 0 v ρ vv = Real.pi ∧
      (azim 0 v ρ u = Real.pi ∨ azim 0 v ρ u = 0) := by
    rcases le_total (azim 0 v ρ w) (azim 0 v ρ u) with hcase | hcase
    · have hsum := sum4_azim_fan hv0 hcolρ hcolW hcolU hcase
      have h0 := azim_nonneg 0 v ρ w
      exact ⟨by linarith, Or.inl (by linarith)⟩
    · have hcompl : azim 0 v u w = Real.pi := by
        have h2 := azim_compl hcolW hcolU
        simp only [hapi, Real.pi_ne_zero, ↓reduceIte] at h2; linarith
      have hsum := sum4_azim_fan hv0 hcolρ hcolU hcolW hcase
      have h0 := azim_nonneg 0 v ρ u
      exact ⟨by linarith, Or.inr (by linarith)⟩
  obtain ⟨p1, p2, p3, -, hPeq⟩ := hP
  have memSpan : ∀ {q a : V3}, a ∈ P → ¬ Collinear ℝ ({0, v, a} : Set V3) →
      ¬ Collinear ℝ ({0, v, q} : Set V3) → (azim 0 v a q = 0 ∨ azim 0 v a q = Real.pi) →
      q ∈ P := by
    intro q a haP hca hcq haz
    obtain ⟨c1, d1, hq⟩ := ozq_affCombo_of_azim_0_or_pi hca hcq haz
    rw [hPeq] at haP ⊢
    have h0Q : (0 : V3) ∈ (affineSpan ℝ ({p1, p2, p3} : Set V3) : Set V3) := hPeq ▸ hsub2 (by simp)
    have hvQ : v ∈ (affineSpan ℝ ({p1, p2, p3} : Set V3) : Set V3) := hPeq ▸ hsub2 (by simp)
    have hmem := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({p1, p2, p3} : Set V3))
      d1 hvQ h0Q (AffineSubspace.smul_vsub_vadd_mem _ c1 haP h0Q h0Q)
    convert SetLike.mem_coe.mpr hmem using 1
    rw [hq]; simp only [vadd_eq_add, vsub_eq_sub, sub_zero]; module
  have huρ : azim 0 v u ρ = 0 ∨ azim 0 v u ρ = Real.pi := by
    have h2 := azim_compl hcolρ hcolU
    rcases hsector with h1 | h1
    · simp only [h1, Real.pi_ne_zero, ↓reduceIte] at h2; exact Or.inr (by linarith)
    · simp only [h1, ↓reduceIte] at h2; exact Or.inl h2
  have hρP : ρ ∈ P := memSpan (hsub2 (by simp)) hcolU hcolρ huρ
  have hcolV : ¬ Collinear ℝ ({0, v, vv} : Set V3) := fun hcol => by
    have hz : azim 0 v ρ vv = 0 := by
      simp only [azim, show Collinear3 0 v vv from hcol, or_true, ↓reduceIte]
    linarith [Real.pi_pos]
  refine ⟨?_, hρP, hvivs ▸ memSpan hρP hcolρ hcolV (Or.inr hθdπ)⟩
  show azim 0 v ρ (ivsRhoNode1_p2 FF v) = Real.pi
  rwa [hvivs]

/-- HOL `REAL_LT_DIV_NEG` (local_lemmas.hl:2230). -/
theorem REAL_LT_DIV_NEG {a b : ℝ} (ha : a < 0) (hb : b < 0) : 0 < a / b :=
  div_pos_of_neg_of_neg ha hb

/-- HOL `IN_CONV0` (local_lemmas.hl:2235). -/
theorem IN_CONV0 {x y : V3} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((1 / (a + b)) • (a • x + b • y) : V3) ∈ conv0_p2 ({x, y} : Set V3) := by
  have habs : 0 < a + b := by linarith
  have hfin : ((∅ ∪ ({x, y} : Set V3) : Set V3)).Finite := by simp
  by_cases hxy : x = y
  · subst hxy
    have hEq : hfin.toFinset = {x} := by ext w; simp
    refine ⟨fun w => if w = x then 1 else 0, hfin, ?_, by simp, by simp⟩
    rw [hEq, Finset.sum_singleton]
    simp only [↓reduceIte, one_smul, ← add_smul, smul_smul]
    rw [one_div_mul_cancel habs.ne', one_smul]
  · have hEq : hfin.toFinset = {x, y} := by ext w; simp
    refine ⟨fun w => if w = x then a / (a + b) else if w = y then b / (a + b) else 0, hfin,
      ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_pair hxy]
      simp only [↓reduceIte, Ne.symm hxy, smul_add, smul_smul, div_eq_inv_mul, mul_one]
    · rintro w (rfl | rfl)
      · simpa using div_pos ha habs
      · simpa [Ne.symm hxy] using div_pos hb habs
    · rw [hEq, Finset.sum_pair hxy]
      simp only [↓reduceIte, Ne.symm hxy]; field_simp

end Kepler.Text
