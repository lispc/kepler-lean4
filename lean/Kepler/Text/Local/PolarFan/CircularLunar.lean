/-
Kepler.Text.Local.PolarFan.CircularLunar — Circular & lunar `fanPerimeter ≤ 2π`
branches (`scripts/local/polar_fan.hl:2272-2537`).
-/
module

public import Kepler.Text.Local.PolarFan.OrbitPerimeter

@[expose] public section

attribute [local instance 2000] instDecidableEqProd

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

private theorem p9w_azimSpec_axis_smul {v w u w1 w2 : V3} {θ c : ℝ}
    (hc : 0 < c) (hu : u - v = c • (w - v)) (hspec : AzimSpec v w w1 w2 θ) :
    AzimSpec v u w1 w2 θ := by
  obtain ⟨hθ0, hθ1, h1, h2, hframes⟩ := hspec
  refine ⟨hθ0, hθ1, h1 / c, h2 / c, fun e1 e2 e3 he hax hu_ne => ?_⟩
  have hwv : w ≠ v := fun h => hu_ne (sub_eq_zero.mp (by rw [hu, h, sub_self, smul_zero]))
  have hwv_eq : (w - v : V3) = (c⁻¹ * dist u v) • e3 := by
    rw [mul_smul, ← hax, hu, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have he3 : ‖e3‖ = 1 := by
    have hsq : ‖e3‖ ^ 2 = 1 := by rw [norm_sq_eq_dot, he.2.2.1]
    nlinarith [norm_nonneg e3]
  have hdist : dist w v = c⁻¹ * dist u v := by
    rw [dist_eq_norm, hwv_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) dist_nonneg), he3, mul_one]
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 he (hdist ▸ hwv_eq) hwv
  exact ⟨ψ, r1, r2, by rw [hrep1, hu, smul_smul, div_mul_cancel₀ _ hc.ne'],
    by rw [hrep2, hu, smul_smul, div_mul_cancel₀ _ hc.ne'], hr1, hr2⟩

private theorem p9w_collinear3_axis_smul {e z : V3} {a : ℝ} (ha : a ≠ 0) (hw : e ≠ 0) :
    Collinear3 0 (a • e) z ↔ Collinear3 0 e z := by
  constructor <;> intro hcol <;> by_cases hwz : z = 0
  · exact hwz ▸ p7w_col_131 0 e
  · obtain ⟨t, ht⟩ := (collinear3_iff_smul (smul_ne_zero ha hw)).mp hcol
    exact (collinear3_iff_smul hw).mpr ⟨t * a, by simp only [ht, sub_zero, smul_smul]⟩
  · exact hwz ▸ p7w_col_131 0 (a • e)
  · obtain ⟨t, ht⟩ := (collinear3_iff_smul hw).mp hcol
    exact (collinear3_iff_smul (smul_ne_zero ha hw)).mpr
      ⟨t / a, by simp only [ht, sub_zero, smul_smul, div_mul_cancel₀ _ ha]⟩

private theorem p9w_azim_axis_smul {e u w1 w2 : V3} {a : ℝ} (ha : 0 < a) (hu : u = a • e) :
    azim 0 u w1 w2 = azim 0 e w1 w2 := by
  have hct : ∀ z : V3, Collinear3 0 u z ↔ Collinear3 0 e z := fun z => by
    by_cases hw : e = 0
    · subst hw; rw [hu, smul_zero]
    · rw [hu]; exact p9w_collinear3_axis_smul ha.ne' hw
  by_cases h1c : Collinear3 0 e w1
  · simp only [azim, h1c, (hct w1).mpr h1c, true_or, ↓reduceIte]
  · by_cases h2c : Collinear3 0 e w2
    · simp only [azim, h2c, (hct w2).mpr h2c, or_true, ↓reduceIte]
    · have hn1 : ¬ Collinear3 0 u w1 := mt (hct w1).mp h1c
      have hn2 : ¬ Collinear3 0 u w2 := mt (hct w2).mp h2c
      have hspecE : AzimSpec 0 e w1 w2 (azim 0 e w1 w2) := by
        unfold azim; simp only [h1c, h2c, or_self, ↓reduceIte]
        exact Classical.epsilon_spec (azimSpec_exists h1c h2c)
      exact azim_eq_of_spec hn1 hn2
        (p9w_azimSpec_axis_smul ha (by rw [hu, sub_zero, sub_zero]) hspecE)

private theorem p9w_smul_mem_affineSpan_zero (a : V3) (c : ℝ) :
    c • a ∈ affineSpan ℝ ({0, a} : Set V3) := by
  show c • a ∈ (affineSpan ℝ (insert 0 ({a} : Set V3)) : Set V3)
  rw [affineSpan_insert_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a))

private theorem p9w_notCollinear3_of_cyclicSet {W : Set V3} {e x : V3}
    (hcy : cyclicSet_p3 W 0 e) (hx : x ∈ W) : ¬ Collinear3 0 e x := fun hcol => by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm hcy.1)).mp hcol
  simp only [sub_zero] at hc
  exact Set.notMem_empty x <| hcy.2.2.2 ▸ Set.mem_inter hx (hc ▸ p9w_smul_mem_affineSpan_zero e c)

private theorem dot_cross_ortho_id (a b c d : Fin 3 → ℝ) :
    (a ⬝ᵥ a) * (crossProduct b c ⬝ᵥ d) - (crossProduct b c ⬝ᵥ a) * (a ⬝ᵥ d) =
      (a ⬝ᵥ b) * (crossProduct a c ⬝ᵥ d) - (a ⬝ᵥ c) * (crossProduct a b ⬝ᵥ d) := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring

private theorem dot_self_pos_of_ne_zero {v : V3} (hv : v ≠ 0) :
    (0 : ℝ) < ((v : V3) : Fin 3 → ℝ) ⬝ᵥ ((v : V3) : Fin 3 → ℝ) := by
  have : (0 : ℝ) < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  rwa [norm_sq_eq_dot, p7w_dot_coe] at this

private theorem kchmamg_of_planar {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h2 : localFan_p2 V E FF)
    (hplane : ∃ P : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        P = affineSpan ℝ ({u, v, w} : Set V3)) ∧ (0 : V3) ∈ P ∧ V ⊆ P) :
    ∃ A : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        A = affineSpan ℝ ({u, v, w} : Set V3)) ∧
      (0 : V3) ∈ A ∧ V ⊆ A ∧
      ∃ e : V3,
        (∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) ∧
        cyclicSet_p3 V 0 e ∧
        ∀ v ∈ V,
          azimCycle_p2 V 0 e v = rhoNode1_p2 FF v ∧
            azim 0 e v (rhoNode1_p2 FF v) = dihV 0 e v (rhoNode1_p2 FF v) ∧
            azim 0 e v (rhoNode1_p2 FF v) = arcV 0 v (rhoNode1_p2 FF v) ∧
            azim 0 e v (rhoNode1_p2 FF v) < Real.pi := by
  obtain ⟨P, ⟨uP, vP, wP, hncP, hdefP⟩, h0P, hVP⟩ := hplane
  have ⟨_, _, _, _, _, _, ⟨z0, _, hFFz⟩, _⟩ := h2
  set p : V3 := z0.1
  have hp : p ∈ V := (WRGCVDR_BIJ h2).1 (hFFz ▸ ⟨0, rfl⟩)
  set q : V3 := rhoNode1_p2 FF p
  have hq : q ∈ V := LOFA_IN_V_SO_DO_RHO_NODE_V h2 hp
  have hnc : ¬ Collinear ℝ ({(0 : V3), p, q} : Set V3) := LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hp
  set e : V3 := WithLp.toLp 2 (crossProduct ((p : V3) : Fin 3 → ℝ) ((q : V3) : Fin 3 → ℝ))
  have hne0 : e ≠ 0 := fun hc => hnc (COLLINEAR_CROSS_0.mpr (by simpa [sub_zero, e] using hc))
  have h2e := dot_self_pos_of_ne_zero hne0
  set n : Fin 3 → ℝ := crossProduct ((vP - uP : V3) : Fin 3 → ℝ) ((wP - uP : V3) : Fin 3 → ℝ)
  have hnn : (0 : ℝ) < n ⬝ᵥ n :=
    dot_self_pos_of_ne_zero (v := WithLp.toLp 2 n) (fun h => hncP (COLLINEAR_CROSS_0.mpr h))
  have hn_sub : ∀ x ∈ P, n ⬝ᵥ ((x - uP : V3) : Fin 3 → ℝ) = 0 := by
    let f : V3 →ₗ[ℝ] ℝ :=
      { toFun := fun y => n ⬝ᵥ ((y : V3) : Fin 3 → ℝ)
        map_add' := fun a b => dotProduct_add _ _ _
        map_smul' := fun c a => by simp [dotProduct_smul] }
    have hsubS : affineSpan ℝ ({uP, vP, wP} : Set V3) ≤ AffineSubspace.mk' uP (LinearMap.ker f) :=
      affineSpan_le.mpr fun y hy => by
        change f (y -ᵥ uP) = 0
        rcases hy with hy | hy | hy
        · rw [hy]; simp [f]
        · rw [hy]; show n ⬝ᵥ ((vP - uP : V3) : Fin 3 → ℝ) = 0
          exact (dotProduct_comm _ _).trans (dot_self_cross _ _)
        · rw [hy]; show n ⬝ᵥ ((wP - uP : V3) : Fin 3 → ℝ) = 0
          exact (dotProduct_comm _ _).trans (dot_cross_self _ _)
    exact fun x hx => by rw [hdefP] at hx; exact hsubS hx
  have hn_zero : ∀ x ∈ P, n ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 := fun x hx => by
    have h1 : n ⬝ᵥ ((x : V3) : Fin 3 → ℝ) - n ⬝ᵥ ((uP : V3) : Fin 3 → ℝ) = 0 := by
      simpa [coe_subP, dotProduct_sub] using hn_sub x hx
    have h0 : -(n ⬝ᵥ ((uP : V3) : Fin 3 → ℝ)) = 0 := by
      simpa [coe_subP, coe_zeroV, dotProduct_sub] using hn_sub 0 h0P
    linarith
  have hdotA : ∀ x ∈ P, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 := fun x hx => by
    have hid := dot_cross_ortho_id n p q x
    rw [hn_zero p (hVP hp), hn_zero q (hVP hq), hn_zero x hx] at hid
    simp only [zero_mul, mul_zero, sub_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left hnn.ne'
  have hVset : {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} = V :=
    LOOP_SET_DETER_FIRTS_ELMS (fun y hy => LOCAL_FAN_ORBIT_MAP_V h2 hy) p hp
  have hU : {(rhoNode1_p2 FF)^[n0] p | n0 ≤ V.ncard} = V := by
    have hUins : {(rhoNode1_p2 FF)^[n0] p | n0 ≤ V.ncard} =
        insert ((rhoNode1_p2 FF)^[V.ncard] p) {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} := by
      ext z; constructor
      · rintro ⟨m, hm, rfl⟩
        rcases lt_or_eq_of_le hm with h | rfl
        · exact Or.inr ⟨m, h, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨V.ncard, le_rfl, rfl⟩
        · exact ⟨m, hm.le, rfl⟩
    rw [hUins, hVset, Set.insert_eq_of_mem (LOCAL_FAN_ORBIT_MAP_VITER h2 hp _)]
  obtain ⟨hcyc, hpos, hcycaz, -⟩ := KOMWBWC (v := p) (l := V.ncard) (U := V)
    (P := P) (e := e) (ls := q) h2 hp hU ⟨uP, vP, wP, hncP, hdefP⟩ h0P hVP rfl
  refine ⟨P, ⟨uP, vP, wP, hncP, hdefP⟩, h0P, hVP, e, hdotA, hcyc, fun z hzV => ?_⟩
  have hncE : ∀ y ∈ V, ¬ Collinear3 0 e y := fun y hy hc2 =>
    CYCLIC_SET_IMP_NOT_COLLINEAR hcyc y hy <| by
      show Collinear ℝ ({y, (0 : V3), e} : Set V3)
      rw [show ({y, (0 : V3), e} : Set V3) = {0, e, y} by ext; simp; tauto]; exact hc2
  obtain ⟨m, hm, hzm⟩ := hVset.symm ▸ hzV
  have hrz : rhoNode1_p2 FF z = (rhoNode1_p2 FF)^[m + 1] p := by rw [Function.iterate_succ_apply', ← hzm]
  have hmix : 0 < (WithLp.toLp 2 (crossProduct ((e : V3) : Fin 3 → ℝ)
      ((z : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (rhoNode1_p2 FF z : V3) := by
    show crossProduct ((e : V3) : Fin 3 → ℝ) ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) > 0
    rw [show crossProduct ((e : V3) : Fin 3 → ℝ) ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) =
      crossProduct ((z : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) by
      simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring, hrz, ← hzm]
    exact hpos m hm
  have hrzV := LOFA_IN_V_SO_DO_RHO_NODE_V h2 hzV
  have hpair := MIXED_PROD_POS_IMP_RANGE_AZIM (hncE z hzV) (hncE _ hrzV) hmix
  have hdih := azim_dihv_same (hncE z hzV) (hncE _ hrzV) hpair.2
  refine ⟨hcycaz z m hzm.symm hm, hdih, ?_, hpair.2⟩
  have hve' : ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]; exact hdotA z (hVP hzV)
  have hrve' : ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]; exact hdotA _ (hVP hrzV)
  rw [hdih]; unfold dihV
  simp only [sub_zero, hve', hrve', zero_smul, sub_zero]
  exact (WHEN_A_B_POS_ARCV_STABLE h2e h2e).symm

theorem FAN_PERIMETER_LE_2PI_OF_CIRCULAR_STRUCT {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    (hplane : ∃ P : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        P = affineSpan ℝ ({u, v, w} : Set V3)) ∧ (0 : V3) ∈ P ∧ V ⊆ P)
    (_hint : ∀ v ∈ V, interiorAngle1 0 FF v = Real.pi) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  have hcl' : LocalFan V E FF := hcl.1
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl' hed
  obtain ⟨A, ⟨uP, vP, wP, hncP, hdefP⟩, h0A, hVA, e, heA, hcyc, hvc⟩ := kchmamg_of_planar h2 hplane
  obtain ⟨d0, hd0⟩ := Set.ne_empty_iff_nonempty.mp (LOCAL_FAN_NOT_EMPTY_FF hcl')
  have hv0 : d0.1 ∈ V := (WRGCVDR_BIJ h2).1 hd0
  have hmem : ∀ i : ℕ, (rhoNode1 FF)^[i] d0.1 ∈ V := w6a_iter_rho_mem h2 hv0
  have hncE : ∀ z ∈ V, ¬ Collinear ℝ ({(0 : V3), e, z} : Set V3) :=
    fun z hz => p9w_notCollinear3_of_cyclicSet hcyc hz
  have he0 : e ≠ 0 := fun hz => hncE (rhoNode1 FF d0.1) (hmem 1) (hz ▸ collinear3_of_eq rfl)
  have hv0ne : d0.1 ≠ 0 := fun hz =>
    LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hv0 (hz ▸ collinear3_of_eq rfl)
  have hpos : 0 < azim 0 e d0.1 (rhoNode1 FF d0.1) :=
    lt_of_le_of_ne (azim_nonneg _ _ _ _) <| Ne.symm fun hz0 => by
      obtain ⟨c', hc'0, e', hx'⟩ := (affGt_pair_iff
        (fun h => hncE d0.1 hv0 (by rw [h]; exact collinear3_of_eq rfl))
        hv0ne (fun h => hncE d0.1 hv0 (by rw [h]; exact collinear3_pair_right rfl))).mp
        ((azim_eq_zero_iff_alt (hncE d0.1 hv0) (hncE _ (hmem 1))).mp hz0)
      have hx'' : rhoNode1 FF d0.1 = e' • e + c' • d0.1 := by simpa [add_comm] using hx'
      have hcongr : e' * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) = 0 := by
        have h := congrArg (fun w : V3 => ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((w : V3) : Fin 3 → ℝ)) hx''
        simp only [show ∀ a b : V3, ((a + b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) + (b : Fin 3 → ℝ) from
          fun _ _ => rfl, coe_smulP, dotProduct_add, dotProduct_smul, smul_eq_mul,
          heA _ (hVA hv0), mul_zero, add_zero] at h
        rw [heA (rhoNode1 FF d0.1) (hVA (hmem 1))] at h
        exact h.symm
      have he'0 : e' = 0 := (mul_eq_zero.mp hcongr).resolve_right (dot_self_pos_of_ne_zero he0).ne'
      exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hv0
        ((collinear3_iff_smul hv0ne).mpr ⟨c', by
          simp only [sub_zero]
          change rhoNode1 FF d0.1 = c' • d0.1
          rw [hx'', he'0, zero_smul, zero_add]⟩)
  obtain ⟨a, ha0, hcpl⟩ := CROSS_POSITIVE_MULTIPLE_AZIM_AXIS he0
    (by rw [p7w_dot_coe]; exact heA d0.1 (hVA hv0))
    (by rw [p7w_dot_coe]; exact heA _ (hVA (hmem 1))) hpos (hvc d0.1 hv0).2.2.2
  have hcnc : ∀ z ∈ V, ¬ Collinear ℝ ({(0 : V3), cross3 d0.1 (rhoNode1 FF d0.1), z} : Set V3) :=
    fun z hz hc => hncE z hz ((p9w_collinear3_axis_smul ha0.ne' he0).mp (hcpl ▸ hc))
  have hge2 : 2 ≤ V.ncard := (LOFA_IMP_CARD_FF_V_EQ h2) ▸ LOCAL_FAN_NOT_CARD_FF_GE_2 hcl'
  have hmono := RHO_NODE1_MONO_WITH_AZIM h2 hv0 (l := V.ncard - 1)
    (U := {(rhoNode1_p2 FF)^[n] d0.1 | n ≤ V.ncard - 1}) rfl ⟨uP, vP, wP, hncP, hdefP⟩ h0A
    (fun _ ⟨n, _, hEq⟩ => hEq ▸ hVA (hmem n)) (p7w_v3_eq rfl)
  have hsum := ORDER_AZIM_SUM2Pi_0 (x := 0) (y := cross3 d0.1 (rhoNode1 FF d0.1)) (z := d0.1)
    (n := V.ncard - 1) (g := fun i => (rhoNode1 FF)^[i] d0.1)
    (hcnc d0.1 hv0) (fun i _ => hcnc _ (hmem i))
    (by rw [show V.ncard - 1 + 1 = V.ncard by omega]; exact w6a_iter_rho_card h2 hv0)
    (by omega) (fun j hj k hk hjk => hmono j k hjk (by simp at hk; omega) (by simp at hk; omega))
  refine le_of_eq ?_
  rw [FAN_PERIMETER_INVARIANT hcl' hed d0.1 hv0, LOFA_IMP_CARD_FF_V_EQ h2]
  rw [show (Finset.Ico 0 (V.ncard - 1 + 1)) = Finset.range (V.ncard - 1 + 1) by ext; simp] at hsum
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum
  rw [p9w_azim_axis_smul ha0 hcpl, Function.iterate_succ_apply']
  exact (hvc _ (hmem i)).2.2.1.symm

private theorem p10w_sum_range_telescope (f : ℕ → ℝ) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, (f (k + 1) - f k)) = f n - f 0
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, p10w_sum_range_telescope f n]; ring

private theorem p10w_half_sum {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h2 : localFan_p2 V E FF) {b e : V3} (hb : b ∈ V) {p : ℕ} (hp0 : 0 < p)
    (hpV : p < V.ncard) (hend : (rhoNode1 FF)^[p] b = e)
    (hcol : Collinear ℝ ({(0 : V3), b, e} : Set V3))
    (hperp : ∀ k : ℕ, k ≤ p → (cross3 b (rhoNode1 FF b)) ⬝ᵥ ((rhoNode1 FF)^[k] b) = 0)
    (hplane : ∀ k : ℕ, k ≤ p →
      (rhoNode1 FF)^[k] b ∈ affineSpan ℝ ({(0 : V3), b, rhoNode1 FF b} : Set V3)) :
    (∑ k ∈ Finset.range p, arcV (0 : V3) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b)) ≤ Real.pi := by
  have hmem := w6a_iter_rho_mem h2 hb
  have hnc0 := LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hb
  have haxne : cross3 b (rhoNode1 FF b) ≠ 0 := fun hz => hnc0 <| COLLINEAR_CROSS_0.mpr <| by
    have hcoe : (WithLp.toLp 2 (crossProduct ((b - 0 : V3) : Fin 3 → ℝ)
        ((rhoNode1 FF b - 0 : V3) : Fin 3 → ℝ)) : V3) = cross3 b (rhoNode1 FF b) :=
      p7w_v3_eq (by rw [coe_toLp, coe_subP, coe_subP, coe_zeroV, sub_zero, sub_zero, coe_cross3P])
    change WithLp.toLp 2 (crossProduct ((b - 0 : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF b - 0 : V3) : Fin 3 → ℝ)) = 0
    rw [hcoe, hz]
  have hcnc : ∀ k ≤ p, ¬ Collinear3 0 (cross3 b (rhoNode1 FF b)) ((rhoNode1 FF)^[k] b) := fun k hk hcon => by
    obtain ⟨c, hc⟩ := (collinear3_iff_smul haxne).mp hcon
    simp only [sub_zero] at hc
    have hd : c * (((cross3 b (rhoNode1 FF b) : V3) : Fin 3 → ℝ) ⬝ᵥ (cross3 b (rhoNode1 FF b) : V3)) = 0 := by
      have h := hperp k hk; rwa [hc, p7w_dot_coe, coe_smulP, dotProduct_smul] at h
    have hc0 : c = 0 := (mul_eq_zero.mp hd).resolve_right (dot_self_pos_of_ne_zero haxne).ne'
    exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 (hmem k) (by
      change Collinear ℝ ({0, (rhoNode1 FF)^[k] b, rhoNode1 FF ((rhoNode1 FF)^[k] b)} : Set V3)
      rw [hc, hc0, zero_smul]; exact collinear3_of_eq rfl)
  have hmono := RHO_NODE1_MONO_WITH_AZIM h2 hb (l := p) (U := {(rhoNode1_p2 FF)^[n'] b | n' ≤ p})
    rfl ⟨0, b, rhoNode1 FF b, hnc0, rfl⟩ (subset_affineSpan ℝ _ (by simp))
    (fun _ ⟨n', hn', hEq⟩ => hEq ▸ hplane n' hn') (p7w_v3_eq rfl)
  set A : ℕ → ℝ := fun k => azim 0 (cross3 b (rhoNode1 FF b)) b ((rhoNode1 FF)^[k] b)
  have hAend : A p ≤ Real.pi := by
    rw [show A p = azim 0 (cross3 b (rhoNode1 FF b)) b e by simp [A, hend]]
    rcases COLLINEAR_AZIM_0_OR_PI 0 (cross3 b (rhoNode1 FF b)) b e hcol with h | h <;> linarith [Real.pi_pos]
  have hdiff : ∀ k < p, azim 0 (cross3 b (rhoNode1 FF b)) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b) =
      A (k + 1) - A k := fun k hk => by
    have hsum4 := sum4_azim_fan (x := 0) (v := cross3 b (rhoNode1 FF b)) (u := b)
      (w1 := (rhoNode1 FF)^[k] b) (w2 := (rhoNode1 FF)^[k + 1] b)
      haxne (hcnc 0 (by omega)) (hcnc k (by omega)) (hcnc (k + 1) (by omega)) <| by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [azim_self, azim_nonneg]
        · exact (hmono k (k + 1) (by omega) (by omega) (by omega)).le
    linarith [hsum4]
  have hterm : ∀ k < p, arcV (0 : V3) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b) = A (k + 1) - A k :=
    fun k hk => by
      have hAk : A (k + 1) ≤ Real.pi := by
        rcases lt_or_eq_of_le (show k + 1 ≤ p by omega) with hlt | heq
        · exact (hmono (k + 1) p hlt hpV le_rfl).le.trans hAend
        · exact heq ▸ hAend
      have hpi : azim 0 (cross3 b (rhoNode1 FF b)) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b) ≤ Real.pi := by
        linarith [hdiff k hk, azim_nonneg 0 (cross3 b (rhoNode1 FF b)) b ((rhoNode1 FF)^[k] b)]
      rw [← AZIM_ARCV (by simpa using hperp k (by omega)) (by simpa using hperp (k + 1) (by omega))
        (hcnc k (by omega)) (hcnc (k + 1) (by omega)) hpi]
      exact hdiff k hk
  calc _ = ∑ k ∈ Finset.range p, (A (k + 1) - A k) :=
          Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk)
    _ = A p - A 0 := p10w_sum_range_telescope A p
    _ ≤ Real.pi := by simp only [A, Function.iterate_zero_apply, azim_self, sub_zero]; exact hAend

theorem FAN_PERIMETER_LE_2PI_OF_LUNAR_STRUCT {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hvV : v ∈ V) (hwV : w ∈ V)
    (hcol : Collinear ℝ ({(0 : V3), v, w} : Set V3))
    (m n : ℕ) (hn0 : 0 < n) (hm0 : 0 < m)
    (hmV : m < V.ncard) (hnV : n < V.ncard)
    (hvw : v = (rhoNode1 FF)^[n] w) (hwv : w = (rhoNode1 FF)^[m] v)
    (hperp1 : ∀ k : ℕ, k ≤ n → (cross3 w (rhoNode1 FF w)) ⬝ᵥ ((rhoNode1 FF)^[k] w) = 0)
    (hperp2 : ∀ k : ℕ, k ≤ m → (cross3 v (rhoNode1 FF v)) ⬝ᵥ ((rhoNode1 FF)^[k] v) = 0)
    (hplane1 : ∀ k : ℕ, k ≤ n →
      (rhoNode1 FF)^[k] w ∈ affineSpan ℝ ({(0 : V3), w, rhoNode1 FF w} : Set V3))
    (hplane2 : ∀ k : ℕ, k ≤ m →
      (rhoNode1 FF)^[k] v ∈ affineSpan ℝ ({(0 : V3), v, rhoNode1 FF v} : Set V3)) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl.1 hed
  have hperw : (rhoNode1 FF)^[V.ncard] w = w := w6a_iter_rho_card h2 hwV
  have hpermn : (rhoNode1 FF)^[m + n] w = w := by rw [Function.iterate_add_apply, ← hvw, ← hwv]
  have hpdiv : V.ncard ∣ m + n := by
    have hmod : (rhoNode1 FF)^[(m + n) % V.ncard] w = w := by
      rw [← w6a_period_mod (rhoNode1 FF) hperw (m + n), hpermn]
    rcases Nat.eq_zero_or_pos ((m + n) % V.ncard) with h0 | hpos
    · exact Nat.dvd_of_mod_eq_zero h0
    · obtain ⟨p', -, -, hdis, -, hcard_eq⟩ := w6a_orbit_cycle (WRGCVDR_ORBIT h2) hwV
      exact absurd hmod.symm (hdis 0 _ hpos (hcard_eq ▸ Nat.mod_lt _ (by omega)))
  have hcard : V.ncard = m + n := by
    obtain ⟨q, hq⟩ := hpdiv
    have hq1 : q = 1 := by
      have : q < 2 := Nat.lt_of_mul_lt_mul_left (show V.ncard * q < V.ncard * 2 by omega)
      have : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hq; omega
      omega
    rw [hq1, mul_one] at hq; omega
  rw [FAN_PERIMETER_INVARIANT hcl.1 hed w hwV, LOFA_IMP_CARD_FF_V_EQ h2,
    show V.ncard - 1 + 1 = n + m by omega, Finset.sum_range_add]
  have h1 := p10w_half_sum h2 hwV hn0 hnV hvw.symm (by simpa [Set.pair_comm] using hcol) hperp1 hplane1
  have h2' := p10w_half_sum h2 hvV hm0 hmV hwv.symm hcol hperp2 hplane2
  have hshift : (∑ i ∈ Finset.range m, arcV (0 : V3) ((rhoNode1 FF)^[n + i] w) ((rhoNode1 FF)^[n + i + 1] w)) =
      ∑ i ∈ Finset.range m, arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Nat.add_comm n i, Function.iterate_add_apply, ← hvw,
        show i + n + 1 = (i + 1) + n by omega, Function.iterate_add_apply, ← hvw]
  linarith

private theorem p10w_affine_perp {a b x : V3}
    (hx : x ∈ affineSpan ℝ ({(0 : V3), a, b} : Set V3)) :
    (cross3 a b) ⬝ᵥ x = 0 := by
  have hx' : x ∈ Submodule.span ℝ ({a, b} : Set V3) := by
    have h := affineSpan_subset_span (k := ℝ) hx
    rwa [SetLike.mem_coe, show ({(0 : V3), a, b} : Set V3) = insert 0 ({a, b} : Set V3) from rfl,
      Submodule.span_insert_zero] at h
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hx'
  rw [p7w_dot_coe, show ((α • a + β • b : V3) : Fin 3 → ℝ) = α • (a : Fin 3 → ℝ) + β • (b : Fin 3 → ℝ) from rfl,
    dotProduct_add, dotProduct_smul, dotProduct_smul, coe_cross3P,
    dotProduct_comm _ (a : Fin 3 → ℝ), dot_self_cross,
    dotProduct_comm _ (b : Fin 3 → ℝ), dot_cross_self]; simp

private theorem p10w_lunar_half_plane {V : Set V3} {FF : Set (V3 × V3)} {a b : V3} {p : ℕ} {c : ℝ}
    (hb : b = (rhoNode1 FF)^[p] a) (hcb : b = c • a)
    (harc : ((fun l => (rhoNode1 FF)^[l] a) '' {l : ℕ | 0 < l ∧ l < p}) =
      (affGt ({0, a} : Set V3) ({rhoNode1 FF a} : Set V3) ∩ V)) :
    ∀ k ≤ p, (rhoNode1 FF)^[k] a ∈ affineSpan ℝ ({(0 : V3), a, rhoNode1 FF a} : Set V3) := fun k hk => by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact subset_affineSpan ℝ _ (by simp)
  · rcases lt_or_eq_of_le hk with hlt | rfl
    · have hmem : (rhoNode1 FF)^[k] a ∈ affGt ({0, a} : Set V3) {rhoNode1 FF a} ∩ V :=
        harc ▸ ⟨k, ⟨hkpos, hlt⟩, rfl⟩
      have hres := AFF_GT_SUB_AFF_UNION ({0, a} : Set V3) {rhoNode1 FF a} hmem.1
      rwa [show ({0, a} : Set V3) ∪ {rhoNode1 FF a} = {0, a, rhoNode1 FF a} by ext; simp; tauto] at hres
    · rw [← hb, hcb]
      exact affineSpan_mono ℝ (by intro z hz; rcases hz with rfl | rfl <;> simp)
        (p9w_smul_mem_affineSpan_zero a c)

private theorem p10w_lunar_data {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    ∃ (m n : ℕ), 0 < m ∧ 0 < n ∧ m < V.ncard ∧ n < V.ncard ∧
      w = (rhoNode1 FF)^[m] v ∧ v = (rhoNode1 FF)^[n] w ∧
      ((fun l => (rhoNode1 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < m}) =
        (affGt ({0, v} : Set V3) ({rhoNode1 FF v} : Set V3) ∩ V) ∧
      ((fun l => (rhoNode1 FF)^[l] w) '' {l : ℕ | 0 < l ∧ l < n}) =
        (affGt ({0, v} : Set V3) ({ivsRhoNode1 FF v} : Set V3) ∩ V) := by
  obtain ⟨-, -, -, -, ⟨i, hiV, _, hi1, hiw, hiarc⟩, ⟨j, hjV, _, hj1, hjv, hjarc⟩⟩ :=
    HKIRPEP (w6a9_clf2 hcl hed) hlun
  exact ⟨i, j, by omega, by omega, hiV, hjV, hiw, hjv, hiarc, hjarc⟩

theorem LUNAR_VHALF_SLOTS {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    ∃ m : ℕ, 0 < m ∧ m < V.ncard ∧ w = (rhoNode1 FF)^[m] v ∧
      (∀ k : ℕ, k ≤ m →
        (rhoNode1 FF)^[k] v ∈ affineSpan ℝ ({(0 : V3), v, rhoNode1 FF v} : Set V3)) ∧
      (∀ k : ℕ, k ≤ m →
        (cross3 v (rhoNode1 FF v)) ⬝ᵥ ((rhoNode1 FF)^[k] v) = 0) := by
  obtain ⟨m, _, hm0, _, hmV, _, hwv, _, harc, -⟩ := p10w_lunar_data hcl hed hlun
  have hvV : v ∈ V := hlun.2.1 (Set.mem_insert v {w})
  have hvne : v ≠ 0 := fun hz => LOCAL_FAN_CHARACTER_OF_RHO_NODE2 (w6a_to_p2 hcl.1 hed)
    hvV (by rw [hz]; exact collinear3_of_eq rfl)
  obtain ⟨c, hc⟩ := (collinear3_iff_smul hvne).mp hlun.2.2.2
  have hpl := p10w_lunar_half_plane hwv (by simpa using hc) harc
  exact ⟨m, hm0, hmV, hwv, hpl, fun k hk => p10w_affine_perp (hpl k hk)⟩

theorem LUNAR_WHALF_SLOTS {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    ∃ n : ℕ, 0 < n ∧ n < V.ncard ∧ v = (rhoNode1 FF)^[n] w ∧
      (∀ k : ℕ, k ≤ n →
        (rhoNode1 FF)^[k] w ∈ affineSpan ℝ ({(0 : V3), w, rhoNode1 FF w} : Set V3)) ∧
      (∀ k : ℕ, k ≤ n →
        (cross3 w (rhoNode1 FF w)) ⬝ᵥ ((rhoNode1 FF)^[k] w) = 0) := by
  obtain ⟨_, n, _, hn0, _, hnV, _, hvw, -, harc2⟩ := p10w_lunar_data hcl hed hlun
  have h2 := w6a_to_p2 hcl.1 hed
  have hvV : v ∈ V := hlun.2.1 (Set.mem_insert v {w})
  have hwV : w ∈ V := hlun.2.1 (Set.mem_insert_of_mem v rfl)
  have hvne : v ≠ 0 := fun hz => LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hvV (by rw [hz]; exact collinear3_of_eq rfl)
  have hwne : w ≠ 0 := fun hz => LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hwV (by rw [hz]; exact collinear3_of_eq rfl)
  obtain ⟨c, hc⟩ := (collinear3_iff_smul hvne).mp hlun.2.2.2
  have hcw : w = c • v := by simpa using hc
  have hcne : c ≠ 0 := fun hz => hwne (by rw [hcw, hz, zero_smul])
  have hcv : v = c⁻¹ • w := by rw [hcw, smul_smul, inv_mul_cancel₀ hcne, one_smul]
  have hcone : affGt ({0, v} : Set V3) ({ivsRhoNode1 FF v} : Set V3) =
      affGt ({0, w} : Set V3) ({rhoNode1 FF w} : Set V3) := (AFF_IVS_RHO_NODE_EQQ (w6a9_clf2 hcl hed) hlun).symm
  have harc2' := harc2.trans (by rw [hcone])
  have hpl := p10w_lunar_half_plane hvw hcv harc2'
  exact ⟨n, hn0, hnV, hvw, hpl, fun k hk => p10w_affine_perp (hpl k hk)⟩

private theorem p10w_iter_inj {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h2 : localFan_p2 V E FF) {a : V3} (ha : a ∈ V) {i j : ℕ}
    (hi : i < V.ncard) (hj : j < V.ncard) (heq : (rhoNode1 FF)^[i] a = (rhoNode1 FF)^[j] a) :
    i = j := by_contra fun hne => by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact LOFA_IMP_DIS_ELMS2 h2 ha i j hlt ((LOFA_IMP_CARD_FF_V_EQ h2).symm ▸ hj) heq.symm
  · exact LOFA_IMP_DIS_ELMS2 h2 ha j i hgt ((LOFA_IMP_CARD_FF_V_EQ h2).symm ▸ hi) heq

theorem FAN_PERIMETER_LE_2PI_OF_LUNAR {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  obtain ⟨m, n, hm0, hn0, hmV, hnV, hwv, hvw, -, -⟩ := p10w_lunar_data hcl hed hlun
  obtain ⟨m', _, hmV', hwv', hpl2, hperp2⟩ := LUNAR_VHALF_SLOTS hcl hed hlun
  obtain ⟨n', _, hnV', hvw', hpl1, hperp1⟩ := LUNAR_WHALF_SLOTS hcl hed hlun
  have hvV : v ∈ V := hlun.2.1 (by simp)
  have hwV : w ∈ V := hlun.2.1 (by simp)
  have h2 := w6a_to_p2 hcl.1 hed
  have hmm := p10w_iter_inj h2 hvV hmV hmV' (hwv.symm.trans hwv')
  have hnn := p10w_iter_inj h2 hwV hnV hnV' (hvw.symm.trans hvw')
  subst hmm; subst hnn
  exact FAN_PERIMETER_LE_2PI_OF_LUNAR_STRUCT hcl hed hvV hwV hlun.2.2.2 m n hn0 hm0
    hmV hnV hvw hwv hperp1 hperp2 hpl1 hpl2

theorem FAN_PERIMETER_LE_2PI_OF_CIRCULAR {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hcirc : Circular V E) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  obtain ⟨a, b, c, he, hcV, hne⟩ := hcirc
  have hclf2 := w6a9_clf2 hcl hedge
  have hpair : V ⊆ (affineSpan ℝ ({a, b, (0 : V3)} : Set V3) : Set V3) ∧
      ¬ Collinear ℝ ({a, b, (0 : V3)} : Set V3) := by
    rcases LOFA_IN_E_IMP_IN_FF (w6a_to_p2 hcl.1 hedge) he with hFF | hFF
    · obtain ⟨h1, h2⟩ := LOFA_V_SUBSET_AFF_HULL hFF hclf2 hcV hne
      exact ⟨h1, by rwa [show ({(0 : V3), a, b} : Set V3) = {a, b, 0} by ext; simp; tauto] at h2⟩
    · obtain ⟨h1, h2⟩ := LOFA_V_SUBSET_AFF_HULL hFF hclf2 hcV (by rwa [Set.pair_comm])
      exact ⟨by rwa [show ({b, a, (0 : V3)} : Set V3) = {a, b, 0} by ext; simp; tauto] at h1,
        by rwa [show ({(0 : V3), b, a} : Set V3) = {a, b, 0} by ext; simp; tauto] at h2⟩
  exact FAN_PERIMETER_LE_2PI_OF_CIRCULAR_STRUCT hcl hedge
    ⟨affineSpan ℝ ({a, b, (0 : V3)} : Set V3), ⟨a, b, 0, hpair.2, rfl⟩,
      subset_affineSpan ℝ _ (by simp), hpair.1⟩
    (KCHMAMG hclf2 ⟨a, b, c, he, hcV, hne⟩).1

end Kepler.Text
