/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Single-face bijection (`faceCone_bijection_components`), degree-1 `S^2`
partition (`faceCones_partition_yfan`), `Simple H`, `|f| >= 3`, and strict
convexity of face cones (`face_vertex_strict_pos`).
-/
module

public import Kepler.Text.Fan.GaussBonnet.FaceBijectionA

@[expose] public section

set_option autoImplicit false

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical
open scoped Topology BigOperators

private theorem face_mem_dart {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet) {d : V3 × V3} (hd : d ∈ f) :
    d ∈ (hypermapOfFan 0 V E hfan).darts ∧ d ∈ dart1OfFan V E := by
  obtain ⟨d0, hd0, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hd
  have hH := (hypermapOfFan 0 V E hfan).faceMap_permutes.pow_apply_mem k hd0
  exact ⟨hH, (finite_dart1_fan hfan).mem_toFinset.mp hH⟩

private theorem prev_dart_spec {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet)
    {d : V3 × V3} (hd : d ∈ f) :
    let z := sigmaFan 0 V E d.1 d.2
    {d.1, z} ∈ E ∧ (z, d.1) ∈ f ∧ (hypermapOfFan 0 V E hfan).faceMap (z, d.1) = d := by
  set H := hypermapOfFan 0 V E hfan
  have ⟨_, hd1⟩ := face_mem_dart hfan hf hd
  have hv : d.1 ∈ V := (fan_mem_of_edge hfan hd1).1
  have hw := (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd1
  have hne : setOfEdge d.1 V E ≠ {d.2} := fun hs => by
    have := hcard d.1 hv; rw [hs, Set.ncard_singleton] at this; omega
  have hσ_e : {d.1, sigmaFan 0 V E d.1 d.2} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr (SIGMA_FAN hne hfan hw).1
  set dp : V3 × V3 := (sigmaFan 0 V E d.1 d.2, d.1)
  have hdp1 : dp ∈ dart1OfFan V E := by show {sigmaFan 0 V E d.1 d.2, d.1} ∈ E; rwa [Set.pair_comm]
  have hdpH : dp ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hdp1
  have hfp : H.faceMap dp = d := by
    rw [hypermapOfFan_faceMap_apply hfan hdpH]; unfold fFanPair
    refine Prod.ext rfl ?_
    show inverseSigmaFan 0 V E d.1 (sigmaFan 0 V E d.1 d.2) = d.2
    rw [← inverse_sigma_fan_eq_inverse1 hfan hσ_e]
    exact (INVERSE1_SIGMA_FAN (v := d.1) hfan).2.2 d.2 hd1
  obtain ⟨d0, _, rfl⟩ := hf
  have hdp_f : dp ∈ H.face d0 := by
    have h1 : d ∈ H.face dp := ⟨1, by simpa using hfp⟩
    rw [Hypermap.face_eq_of_mem H hd, ← Hypermap.face_eq_of_mem H h1]
    exact mem_orbitMap_self _ dp
  exact ⟨hσ_e, hdp_f, hfp⟩

private theorem unit_midpoint_spec {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {d : V3 × V3} (hd1 : d ∈ dart1OfFan V E) (hcd : compOfDart hfan d = U) :
    ∃ z : V3, dotV z z = 1 ∧ z ∈ affGt ({0} : Set V3) {d.1, d.2} ∧
      z ∈ affGe ({0} : Set V3) {d.1, d.2} ∧ z ∈ closure U ∧ z ∉ U := by
  have hnc := hfan.2.2.2.2.1 _ hd1
  set m := d.1 + d.2
  have hm0 : m ≠ 0 := fun h0 => by
    have hcw := congrArg (crossV · d.2) h0
    simp only [m, crossV_add_left, crossV_self, add_zero] at hcw
    have hz : crossV 0 d.2 = 0 := by
      ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
    exact (crossV_ne_zero_iff_not_collinear3.mpr hnc) (hcw.trans hz)
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
  set z : V3 := (‖m‖)⁻¹ • m
  have hdz : dotV z z = 1 := by
    rw [dotV_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos),
      inv_mul_cancel₀ hm_pos.ne', one_pow]
  have hz_gt : z ∈ affGt ({0} : Set V3) {d.1, d.2} :=
    (mem_affGt_zero_pair_iff hnc).mpr ⟨(‖m‖)⁻¹, (‖m‖)⁻¹, inv_pos.mpr hm_pos, inv_pos.mpr hm_pos,
      by simp [z, m, smul_add]⟩
  have hz_ge : z ∈ affGe ({0} : Set V3) {d.1, d.2} :=
    (mem_affGe_zero_pair_iff hnc).mpr ⟨(‖m‖)⁻¹, (‖m‖)⁻¹, (inv_pos.mpr hm_pos).le,
      (inv_pos.mpr hm_pos).le, by simp [z, m, smul_add]⟩
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU; exact connectedComponentIn_subset (yfan 0 V E) b0
  have hz_notU : z ∉ U := fun h => (hU_sub h).2 ⟨{d.1, d.2}, hd1, hz_ge⟩
  have hz_cl : z ∈ closure U := by
    obtain ⟨δm, hδm, hhb⟩ := edge_halfBall_subset_compOfDart hfan hd1 hz_gt
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcr := crossV_ne_zero_iff_not_collinear3.mpr hnc
    have hcr_pos : 0 < ‖crossV d.1 d.2‖ := norm_pos_iff.mpr hcr
    set r := min (δm / (2 * ‖crossV d.1 d.2‖)) (ε / (2 * ‖crossV d.1 d.2‖))
    have hr : 0 < r := lt_min (div_pos hδm (by positivity)) (div_pos hε (by positivity))
    refine ⟨z + r • crossV d.1 d.2, ?_, ?_⟩
    · rw [← hcd]; apply hhb
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr]
        have h1 : r ≤ δm / (2 * ‖crossV d.1 d.2‖) := min_le_left _ _
        have h2 : δm / (2 * ‖crossV d.1 d.2‖) * ‖crossV d.1 d.2‖ = δm / 2 := by field_simp
        nlinarith [hcr_pos]
      · show 0 < dotV (crossV d.1 d.2) (z + r • crossV d.1 d.2)
        simp only [z, m, dotV_add_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right, add_zero, mul_zero, zero_add]
        exact mul_pos hr (dotV_self_pos hcr)
    · rw [dist_eq_norm, show z - (z + r • crossV d.1 d.2) = -(r • crossV d.1 d.2) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have h1 : r ≤ ε / (2 * ‖crossV d.1 d.2‖) := min_le_right _ _
      have h2 : ε / (2 * ‖crossV d.1 d.2‖) * ‖crossV d.1 d.2‖ = ε / 2 := by field_simp
      nlinarith [hcr_pos]
  exact ⟨z, hdz, hz_gt, hz_ge, hz_cl, hz_notU⟩

/-- **Claim 2c (Single-Face Bijection via Clopenness on `ℝ → ∂U ∩ S²`)**:
For every connected component `U` of `yfan 0 V E`, `FU = {d ∈ dart1OfFan V E | compOfDart hfan d = U}`
is a SINGLE face `f ∈ (hypermapOfFan 0 V E hfan).faceSet`, and `U = faceCone f`! -/
theorem component_eq_unique_faceCone {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) :
    ∃ f ∈ (hypermapOfFan 0 V E hfan).faceSet,
      {d ∈ dart1OfFan V E | compOfDart hfan d = U} = f ∧ U = faceCone f := by
  set H := hypermapOfFan 0 V E hfan
  set FU : Set (V3 × V3) := {d ∈ dart1OfFan V E | compOfDart hfan d = U}
  obtain ⟨⟨d0, hd0, hcd0⟩, hU_eq⟩ := component_eq_iInter_FU hfan hcard h80 hU
  have hd0_H : d0 ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hd0
  set f : Set (V3 × V3) := H.face d0
  have hf_mem : f ∈ H.faceSet := ⟨d0, hd0_H, rfl⟩
  have hf_sub_FU : f ⊆ FU := fun d hd =>
    ⟨(face_mem_dart hfan hf_mem hd).2,
     (compOfDart_eq_of_mem_face hfan hcard h80 hd0_H hd).trans hcd0⟩
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU; exact connectedComponentIn_subset (yfan 0 V E) b0
  obtain ⟨p, hpU⟩ : U.Nonempty := by obtain ⟨b0, hb0, rfl⟩ := hU; exact ⟨b0, mem_connectedComponentIn hb0⟩
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr (ne_zero_of_mem_yfan hfan hcard (hU_sub hpU))
  set p0 : V3 := (‖p‖)⁻¹ • p
  have hp0U : p0 ∈ U := smul_mem_component_yfan hfan hU hpU (inv_pos.mpr hp_pos)
  have hp0_norm : ‖p0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
  have dp0 : dotV p0 p0 = 1 := by rw [dotV_self_eq_norm_sq, hp0_norm, one_pow]
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (p0 - 0) (by
    simp only [sub_zero]; intro h; rw [h, norm_zero] at hp0_norm; norm_num at hp0_norm)
  have hon_keep := hon
  have he3_eq : e3 = p0 := by simp only [sub_zero, hp0_norm, one_smul] at halign; exact halign.symm
  obtain ⟨d11, d22, d33, d12, d13, d23, _⟩ := hon
  rw [dotV_eq_dotProduct] at d11 d22 d33 d12 d13 d23; rw [he3_eq] at d13 d23
  have d21 : dotV e2 e1 = 0 := dotV_comm e2 e1 ▸ d12
  have hFU_fin : FU.Finite := (finite_dart1_fan hfan).subset fun _ h => h.1
  have hFU_fs_ne : hFU_fin.toFinset.Nonempty := ⟨d0, hFU_fin.mem_toFinset.mpr ⟨hd0, hcd0⟩⟩
  set u : ℝ → V3 := fun θ => Real.cos θ • e1 + Real.sin θ • e2
  have hu_cont : Continuous u :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  set g : (V3 × V3) → ℝ → ℝ := fun d θ => -(dotV (crossV d.1 d.2) (u θ)) / dotV (crossV d.1 d.2) p0
  set M : ℝ → ℝ := fun θ => hFU_fin.toFinset.sup' hFU_fs_ne (fun d => g d θ)
  have hg_cont : ∀ d, Continuous (g d) := fun _ =>
    (((dotV_continuous_right _).comp hu_cont).neg).div_const _
  have hM_cont : Continuous M := by
    have hsup : ∀ (S : Finset (V3 × V3)) (hS : S.Nonempty),
        Continuous (fun θ => S.sup' hS (fun d => g d θ)) := fun S => by
      induction S using Finset.induction_on with
      | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
      | insert a s _ ih =>
        intro hS'
        by_cases hs : s.Nonempty
        · have heq : (fun θ => (insert a s).sup' hS' (fun d => g d θ)) =
              fun θ => max (g a θ) (s.sup' hs (fun d => g d θ)) :=
            funext fun θ => Finset.sup'_insert hs (fun d => g d θ)
          exact heq ▸ (hg_cont a).max (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
          simpa using hg_cont a
    exact hsup hFU_fin.toFinset hFU_fs_ne
  set tθ : ℝ → ℝ := fun θ => Real.pi / 2 - Real.arctan (M θ)
  have htθ_cont : Continuous tθ := continuous_const.sub (Real.continuous_arctan.comp hM_cont)
  have htθ_mem : ∀ θ : ℝ, tθ θ ∈ Set.Ioo (0 : ℝ) Real.pi := fun θ => by
    simp only [tθ, Set.mem_Ioo]
    exact ⟨by linarith [Real.arctan_lt_pi_div_two (M θ)],
      by linarith [Real.neg_pi_div_two_lt_arctan (M θ)]⟩
  set Φ : ℝ → V3 := fun θ => Real.cos (tθ θ) • p0 + Real.sin (tθ θ) • u θ
  have hΦ_cont : Continuous Φ :=
    ((Real.continuous_cos.comp htθ_cont).smul continuous_const).add
      ((Real.continuous_sin.comp htθ_cont).smul hu_cont)
  have hp0_pos : ∀ d ∈ FU, 0 < dotV (crossV d.1 d.2) p0 := fun d hd =>
    Set.mem_iInter₂.mp (hU_eq ▸ hp0U) d hd
  have hsin_tθ_pos : ∀ θ : ℝ, 0 < Real.sin (tθ θ) :=
    fun θ => Real.sin_pos_of_pos_of_lt_pi (htθ_mem θ).1 (htθ_mem θ).2
  have hcot_tθ : ∀ θ : ℝ, Real.cos (tθ θ) / Real.sin (tθ θ) = M θ := fun θ => by
    simp only [tθ, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hcl_nonneg : ∀ d ∈ FU, ∀ y ∈ closure U, 0 ≤ dotV (crossV d.1 d.2) y := fun d hd _ hy =>
    closure_minimal (fun x hx => le_of_lt (Set.mem_iInter₂.mp (hU_eq ▸ hx) d hd))
      (isClosed_le continuous_const (dotV_continuous_right _)) hy
  -- Property 1: `Φ θ ∈ closure U` and `Φ θ ∈ xfan 0 V E`.
  have hΦ_cl_xf : ∀ θ : ℝ, Φ θ ∈ closure U ∧ Φ θ ∈ xfan 0 V E := fun θ => by
    have hlt_U : ∀ s ∈ Set.Ioo (0 : ℝ) (tθ θ), Real.cos s • p0 + Real.sin s • u θ ∈ U := by
      intro s hs
      rw [hU_eq]; simp only [Set.mem_iInter]
      intro d hd
      change 0 < dotV (crossV d.1 d.2) (Real.cos s • p0 + Real.sin s • u θ)
      rw [dotV_add_right, dotV_smul_right _ (Real.cos s) p0, dotV_smul_right _ (Real.sin s) (u θ)]
      have hsin_s := Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (htθ_mem θ).2)
      have hcot_gt : M θ < Real.cos s / Real.sin s := by
        rw [← hcot_tθ θ, div_lt_div_iff₀ (hsin_tθ_pos θ) hsin_s]
        have hdiff := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.2)
          (by linarith [(htθ_mem θ).2, hs.1])
        rw [Real.sin_sub] at hdiff; linarith
      have hgt : g d θ < Real.cos s / Real.sin s :=
        (Finset.le_sup' (fun d' => g d' θ) (hFU_fin.mem_toFinset.mpr hd)).trans_lt hcot_gt
      simp only [g] at hgt; rw [div_lt_div_iff₀ (hp0_pos d hd) hsin_s] at hgt; linarith
    have hcl : Φ θ ∈ closure U := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcs : Continuous (fun s : ℝ => Real.cos s • p0 + Real.sin s • u θ) :=
        (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcs (tθ θ) ε hε
      set s := max (tθ θ / 2) (tθ θ - δ / 2)
      have hs_pos : 0 < s := (half_pos (htθ_mem θ).1).trans_le (le_max_left _ _)
      have hs_lt : s < tθ θ := max_lt (half_lt_self (htθ_mem θ).1) (by linarith)
      refine ⟨Real.cos s • p0 + Real.sin s • u θ, hlt_U s ⟨hs_pos, hs_lt⟩,
        by rw [dist_comm]; exact hball s (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]; linarith [le_max_right (tθ θ / 2) (tθ θ - δ / 2)])⟩
    have hnotU : Φ θ ∉ U := fun hmemU => by
      obtain ⟨dm, hdm_fs, hdm_eq⟩ := Finset.exists_mem_eq_sup' hFU_fs_ne (fun d => g d θ)
      have hdm := hFU_fin.mem_toFinset.mp hdm_fs
      have hpos : 0 < dotV (crossV dm.1 dm.2) (Φ θ) := Set.mem_iInter₂.mp (hU_eq ▸ hmemU) dm hdm
      have hcos_eq : Real.cos (tθ θ) = g dm θ * Real.sin (tθ θ) :=
        (div_eq_iff (hsin_tθ_pos θ).ne').mp ((hcot_tθ θ).trans hdm_eq)
      have h0 : dotV (crossV dm.1 dm.2) (Φ θ) = 0 := by
        simp only [Φ, dotV_add_right, dotV_smul_right, hcos_eq, g]
        have := (hp0_pos dm hdm).ne'; field_simp; ring
      exact hpos.ne' h0
    have hxf : Φ θ ∈ xfan 0 V E := by
      by_contra hnot_xf
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_yfan hfan) (Φ θ) ⟨Set.mem_univ _, hnot_xf⟩
      obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hcl ε hε
      obtain ⟨b0, _, hUb0⟩ := hU
      rw [← hUb0] at hyU
      have hsub := (convex_ball (Φ θ) ε).isPreconnected.subset_connectedComponentIn
        (by simpa [Metric.mem_ball, dist_comm] using hyd) hball
      have hmem := hsub (Metric.mem_ball_self hε)
      rw [← connectedComponentIn_eq hyU, hUb0] at hmem; exact hnotU hmem
    exact ⟨hcl, hxf⟩
  -- Property 2: Surjectivity onto unit boundary points.
  have hΦ_surj : ∀ z : V3, z ∈ closure U → z ∉ U → dotV z z = 1 → ∃ θ : ℝ, Φ θ = z := by
    intro z hz_cl hz_notU hdz
    have hz_exp := on3_expand hon_keep z
    simp only [dotV_eq_dotProduct, dotV_comm z, he3_eq] at hz_exp
    set c1 := dotV e1 z; set c2 := dotV e2 z; set c3 := dotV p0 z
    have hsum_sq : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1 := by
      have := hdz; conv_lhs at this => rw [hz_exp]
      simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
        d11, d22, dp0, d12, d21, d13, d23, dotV_comm p0 e1, dotV_comm p0 e2] at this
      nlinarith
    have hρ_pos : 0 < Real.sqrt (c1 ^ 2 + c2 ^ 2) := Real.sqrt_pos.mpr <|
      (by positivity : 0 ≤ c1 ^ 2 + c2 ^ 2).lt_of_ne' fun h0 => by
        have hc1 : c1 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2]
        have hc2 : c2 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2]
        rcases sq_eq_one_iff.mp (by linarith : c3 ^ 2 = 1) with hc3 | hc3
        · exact hz_notU ((by rw [hz_exp, hc1, hc2, hc3]; simp : z = p0).symm ▸ hp0U)
        · have hnn := hcl_nonneg d0 ⟨hd0, hcd0⟩ z hz_cl
          rw [show z = -p0 by rw [hz_exp, hc1, hc2, hc3]; simp, dotV_neg_right] at hnn
          linarith [hp0_pos d0 ⟨hd0, hcd0⟩]
    set ρ := Real.sqrt (c1 ^ 2 + c2 ^ 2); set zc : ℂ := ⟨c1, c2⟩
    have hzc_ne : zc ≠ 0 := fun h => by
      have h1 : c1 = 0 := congrArg Complex.re h
      have h2 : c2 = 0 := congrArg Complex.im h
      have : ρ = 0 := by simp [ρ, h1, h2]
      linarith
    set θ := Complex.arg zc
    have hnorm_zc : ‖zc‖ = ρ := by rw [Complex.norm_def, Complex.normSq_apply]; simp [zc, ρ, sq]
    have hz_u : z = c3 • p0 + ρ • u θ := by
      rw [hz_exp]
      simp only [u, show Real.cos θ = c1 / ρ by simpa [θ, hnorm_zc] using Complex.cos_arg hzc_ne,
        show Real.sin θ = c2 / ρ by simpa [θ, hnorm_zc] using Complex.sin_arg zc,
        smul_add, smul_smul, mul_div_cancel₀ _ hρ_pos.ne']; abel
    have hM_le : M θ ≤ c3 / ρ := Finset.sup'_le hFU_fs_ne _ fun d hd_fs => by
      have hd := hFU_fin.mem_toFinset.mp hd_fs
      have hnn := hcl_nonneg d hd z hz_cl
      rw [hz_u, dotV_add_right, dotV_smul_right _ c3 p0, dotV_smul_right _ ρ (u θ)] at hnn
      simp only [g]; rw [div_le_div_iff₀ (hp0_pos d hd) hρ_pos]; linarith
    have hM_ge : c3 / ρ ≤ M θ := by
      have hex : ∃ d ∈ FU, dotV (crossV d.1 d.2) z = 0 := by
        by_contra hall; push Not at hall; apply hz_notU
        rw [hU_eq]; simp only [Set.mem_iInter]
        exact fun d hd => (hcl_nonneg d hd z hz_cl).lt_of_ne' (hall d hd)
      obtain ⟨d, hd, h0⟩ := hex
      rw [hz_u, dotV_add_right, dotV_smul_right _ c3 p0, dotV_smul_right _ ρ (u θ)] at h0
      have hgd : g d θ = c3 / ρ := by
        simp only [g]; rw [div_eq_div_iff (hp0_pos d hd).ne' hρ_pos.ne']; linarith
      exact hgd ▸ Finset.le_sup' (fun d' => g d' θ) (hFU_fin.mem_toFinset.mpr hd)
    have hM_eq : M θ = c3 / ρ := le_antisymm hM_le hM_ge
    have hρ_sq : ρ ^ 2 = c1 ^ 2 + c2 ^ 2 := Real.sq_sqrt (by positivity)
    have h1_eq : 1 + (c3 / ρ) ^ 2 = (1 / ρ) ^ 2 := by field_simp; nlinarith
    have hsin_val : Real.sin (tθ θ) = ρ := by
      simp only [tθ, Real.sin_pi_div_two_sub, hM_eq, Real.cos_arctan, h1_eq,
        Real.sqrt_sq (div_pos one_pos hρ_pos).le]; field_simp
    have hcos_val : Real.cos (tθ θ) = c3 := by
      have h := hcot_tθ θ; rw [hsin_val, hM_eq] at h
      exact mul_right_cancel₀ hρ_pos.ne' ((div_eq_div_iff hρ_pos.ne' hρ_pos.ne').mp h)
    exact ⟨θ, by simp only [Φ, hcos_val, hsin_val, hz_u]⟩
  set Af : Set V3 := ⋃ d ∈ f, affGe ({0} : Set V3) {d.1, d.2}
  set Sf : Set ℝ := {θ : ℝ | Φ θ ∈ Af}
  -- 1. `Sf` is nonempty (unit midpoint of `d0 ∈ f`).
  have hSf_ne : Sf.Nonempty := by
    obtain ⟨z0, hdz0, _, hz0_ge, hz0_cl, hz0_notU⟩ := unit_midpoint_spec hfan hU hd0 hcd0
    obtain ⟨θ0, hθ0⟩ := hΦ_surj z0 hz0_cl hz0_notU hdz0
    exact ⟨θ0, show Φ θ0 ∈ Af by rw [hθ0]; exact Set.mem_biUnion (mem_orbitMap_self _ d0) hz0_ge⟩
  -- 2. `Sf` is closed.
  have hSf_closed : IsClosed Sf :=
    (Set.Finite.isClosed_biUnion (Hypermap.face_finite H d0) fun d hd =>
      isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ (hf_sub_FU hd).1)).preimage hΦ_cont
  -- 3. `Sf` is open (unified vertex case via `d* ∈ f`!).
  have hSf_open : IsOpen Sf := by
    rw [isOpen_iff_mem_nhds]
    intro θ hθ
    set z := Φ θ
    have hz_Af : z ∈ Af := hθ; simp only [Af, Set.mem_iUnion] at hz_Af
    obtain ⟨d, hd_f, hz_ge⟩ := hz_Af
    have hd1 : d ∈ dart1OfFan V E := (hf_sub_FU hd_f).1
    have hnc := hfan.2.2.2.2.1 _ hd1
    obtain ⟨a, b, ha, hb, hzeq⟩ := (mem_affGe_zero_pair_iff hnc).mp hz_ge
    have hz_ne0 : z ≠ 0 := fun h0 => by
      have hd : dotV z z = 1 := by
        simp only [z, Φ, u, dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
          dp0, d11, d22, d12, d21, d13, d23, dotV_comm p0 e1, dotV_comm p0 e2]
        nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (tθ θ)]
      rw [h0, dotV_zero_left] at hd; norm_num at hd
    have hvertex : ∀ {d' : V3 × V3} {c : ℝ}, d' ∈ f → 0 < c → z = c • d'.1 →
        ∃ W : Set V3, IsOpen W ∧ z ∈ W ∧ W ∩ closure U ∩ xfan 0 V E ⊆ Af := by
      intro d' c hd'_f hc hzc
      have hd'1 : d' ∈ dart1OfFan V E := (hf_sub_FU hd'_f).1
      have hnc' := hfan.2.2.2.2.1 _ hd'1
      have hv : d'.1 ∈ V := (fan_mem_of_edge hfan hd'1).1
      obtain ⟨δ, hδ, hball⟩ := exists_ball_vertex hfan hv hc
      obtain ⟨hσ_e, hdp_f, _⟩ := prev_dart_spec hfan hcard hf_mem hd'_f
      refine ⟨Metric.ball z δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun y ⟨⟨hyb, hycl⟩, hyx⟩ => ?_⟩
      have hy_edges := hball ⟨hzc ▸ hyb, hyx⟩; simp only [Set.mem_iUnion] at hy_edges
      obtain ⟨u', hu'_mem, hy_ge⟩ := hy_edges
      have hu'_e := (properties_of_setOfEdge_fan 0 V E d'.1 u' hfan).mpr hu'_mem
      have hnc_u := hfan.2.2.2.2.1 _ hu'_e
      obtain ⟨a', b', ha', hb', rfl⟩ := (mem_affGe_zero_pair_iff hnc_u).mp hy_ge
      rcases eq_or_lt_of_le hb' with rfl | hb'_pos
      · exact Set.mem_biUnion hd'_f ((mem_affGe_zero_pair_iff hnc').mpr ⟨a', 0, ha', le_rfl, by simp⟩)
      · have hcl1 := hcl_nonneg d' (hf_sub_FU hd'_f) _ hycl
        have hcl2 := hcl_nonneg (sigmaFan 0 V E d'.1 d'.2, d'.1) (hf_sub_FU hdp_f) _ hycl
        rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left, mul_zero, zero_add] at hcl1
        rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right, mul_zero, zero_add] at hcl2
        have hnn1 := nonneg_of_mul_nonneg_right hcl1 hb'_pos
        have hnn2 := nonneg_of_mul_nonneg_right hcl2 hb'_pos
        by_cases hu_w : u' = d'.2
        · subst hu_w; exact Set.mem_biUnion hd'_f hy_ge
        by_cases hu_σ : u' = sigmaFan 0 V E d'.1 d'.2
        · subst hu_σ; exact Set.mem_biUnion hdp_f (Set.pair_comm d'.1 _ ▸ hy_ge)
        exfalso
        have hw_mem := (properties_of_setOfEdge_fan 0 V E d'.1 d'.2 hfan).mp hd'1
        have hne_s : setOfEdge d'.1 V E ≠ {d'.2} := fun hs => by
          have := hcard d'.1 hv; rw [hs, Set.ncard_singleton] at this; omega
        obtain ⟨_, _, hσ_min⟩ := SIGMA_FAN hne_s hfan hw_mem
        have hnc_σ := hfan.2.2.2.2.1 _ hσ_e
        have ⟨hσ_pos, hσ_lt⟩ := h80 d'.1 d'.2 hd'1
        have hpos1 : 0 < dotV (crossV d'.1 d'.2) u' := hnn1.lt_of_ne' fun h0 => by
          obtain ⟨k, hk, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc' hnc_u
          have hsin0 : Real.sin (azim 0 d'.1 d'.2 u') = 0 :=
            (mul_eq_zero.mp (h0 ▸ hdot).symm).resolve_left hk.ne'
          rcases sin_eq_zero_of_mem_Ico_two_pi (azim_nonneg _ _ _ _) (azim_lt_two_pi _ _ _ _) hsin0 with h | h
          · exact hu_w (unique_azim0_point_fan hfan hd'1 hu'_e h).symm
          · have hadd := azim_add_of_le hnc' hnc_σ hnc_u (by linarith)
            have hp := (crossV_dot_pos_iff_azim hnc_σ hnc_u).mpr ⟨by linarith, by linarith⟩
            rw [crossV_anticomm, dotV_neg_left] at hp; linarith
        have hpos2 : 0 < dotV (crossV (sigmaFan 0 V E d'.1 d'.2) d'.1) u' := hnn2.lt_of_ne' fun h0 => by
          obtain ⟨k, hk, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc_σ hnc_u
          have h0' : dotV (crossV d'.1 (sigmaFan 0 V E d'.1 d'.2)) u' = 0 := by
            rw [crossV_anticomm, dotV_neg_left, h0, neg_zero]
          have hsin0 : Real.sin (azim 0 d'.1 (sigmaFan 0 V E d'.1 d'.2) u') = 0 :=
            (mul_eq_zero.mp (h0' ▸ hdot).symm).resolve_left hk.ne'
          rcases sin_eq_zero_of_mem_Ico_two_pi (azim_nonneg _ _ _ _) (azim_lt_two_pi _ _ _ _) hsin0 with h | h
          · exact hu_σ (unique_azim0_point_fan hfan hσ_e hu'_e h).symm
          · have h1_lt := ((crossV_dot_pos_iff_azim hnc' hnc_u).mp hpos1).2
            by_cases hle : azim 0 d'.1 d'.2 u' ≤ azim 0 d'.1 d'.2 (sigmaFan 0 V E d'.1 d'.2)
            · exact hu_σ (unique_azim_point_fan hfan hd'1 hu'_e hσ_e (le_antisymm hle (hσ_min u' hu'_mem hu_w)))
            · linarith [azim_add_of_le hnc' hnc_σ hnc_u (le_of_not_ge hle)]
        have hu_wedge : u' ∈ wedge 0 d'.1 d'.2 (sigmaFan 0 V E d'.1 d'.2) :=
          (wedge_eq_inter_halfSpaces hnc' hnc_σ hσ_pos hσ_lt).symm ▸ ⟨hpos1, hpos2⟩
        linarith [hσ_min u' hu'_mem hu_w, hu_wedge.2.2]
    have hW_ex : ∃ W : Set V3, IsOpen W ∧ z ∈ W ∧ W ∩ closure U ∩ xfan 0 V E ⊆ Af := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb_pos := hb.lt_of_ne' fun h => hz_ne0 (by simp [hzeq, h])
        have hdn_f : H.faceMap d ∈ f := by
          obtain ⟨k, rfl⟩ := hd_f; exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
        have h1_eq : (H.faceMap d).1 = d.2 := by
          rw [hypermapOfFan_faceMap_apply hfan ((finite_dart1_fan hfan).mem_toFinset.mpr hd1)]; rfl
        exact hvertex hdn_f hb_pos (by simp [hzeq, h1_eq])
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · exact hvertex hd_f ha_pos (by simp [hzeq])
        · obtain ⟨δ, hδ, hball⟩ := exists_ball_edge_interior hfan hd1
            ((mem_affGt_zero_pair_iff hnc).mpr ⟨a, b, ha_pos, hb_pos, hzeq⟩)
          exact ⟨Metric.ball z δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
            fun y ⟨⟨hyb, _⟩, hyx⟩ => Set.mem_biUnion hd_f (hball ⟨hyb, hyx⟩)⟩
    obtain ⟨W, hW_open, hzW, hW_sub⟩ := hW_ex
    refine Filter.mem_of_superset (hΦ_cont.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hzW)) fun θ' hθ' => ?_
    exact hW_sub ⟨⟨hθ', (hΦ_cl_xf θ').1⟩, (hΦ_cl_xf θ').2⟩
  -- 4. Connectedness of `ℝ` gives `Sf = Set.univ`, hence `FU = f`!
  have hSf_univ : Sf = Set.univ := isClopen_iff.mp ⟨hSf_closed, hSf_open⟩ |>.resolve_left hSf_ne.ne_empty
  have hFU_eq_f : FU = f := Set.Subset.antisymm (fun d' hd' => by
    obtain ⟨z', hdz', hz'_gt, _, hz'_cl, hz'_notU⟩ := unit_midpoint_spec hfan hU hd'.1 hd'.2
    obtain ⟨θ', hθ'⟩ := hΦ_surj z' hz'_cl hz'_notU hdz'
    have hz'_Af : z' ∈ Af := hθ' ▸ (hSf_univ.symm ▸ Set.mem_univ θ' : θ' ∈ Sf)
    simp only [Af, Set.mem_iUnion] at hz'_Af
    obtain ⟨d, hd_f, hz'_ge⟩ := hz'_Af
    have heq_set : ({d.1, d.2} : Set V3) = {d'.1, d'.2} := by_contra fun hne =>
      not_mem_other_edge_of_affGt hfan hd'.1 hz'_gt (hf_sub_FU hd_f).1 hne hz'_ge
    have h1 : d'.1 ∈ ({d.1, d.2} : Set V3) := heq_set.symm ▸ Set.mem_insert _ _
    have h2 : d'.2 ∈ ({d.1, d.2} : Set V3) := heq_set.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    have hne' := edge_ne_of_fan hfan hd'.1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · exact Prod.ext h1 h2 ▸ hd_f
    · have hswap : d' = (d.2, d.1) := Prod.ext h1 h2
      have hp1 := hp0_pos d' hd'; have hp2 := hp0_pos d (hf_sub_FU hd_f)
      rw [hswap, crossV_anticomm, dotV_neg_left] at hp1; linarith
    · exact absurd (h1.trans h2.symm) hne') hf_sub_FU
  exact ⟨f, hf_mem, hFU_eq_f, hU_eq.trans (by change ⋂ d ∈ FU, halfSpace d = faceCone f; rw [hFU_eq_f]; rfl)⟩

/-- **Degree-1 Face-Cone Bijection (`conformingBijectionFan` & `conformingHalfSpaceFan`)**:
`f ↦ faceCone f` is a bijection between `(hypermapOfFan 0 V E hfan).faceSet` and
`topologicalComponentYfan 0 V E`! -/
theorem faceCone_bijection_components {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    (∀ f ∈ (hypermapOfFan 0 V E hfan).faceSet,
      faceCone f ∈ topologicalComponentYfan 0 V E ∧
      ∀ d ∈ f, compOfDart hfan d = faceCone f) ∧
    (∀ U ∈ topologicalComponentYfan 0 V E,
      ∃! f, f ∈ (hypermapOfFan 0 V E hfan).faceSet ∧ U = faceCone f) := by
  set H := hypermapOfFan 0 V E hfan
  have hface_eq : ∀ f ∈ H.faceSet, faceCone f ∈ topologicalComponentYfan 0 V E ∧
      ∀ d ∈ f, compOfDart hfan d = faceCone f := by
    rintro f ⟨d0, hd0, rfl⟩
    have hd01 := (finite_dart1_fan hfan).mem_toFinset.mp hd0
    have hU := compOfDart_mem_components hfan hd01
    obtain ⟨f', hf', hFU_eq, hU_eq⟩ := component_eq_unique_faceCone hfan hcard h80 hU
    have hd0_f' : d0 ∈ f' := hFU_eq ▸ ⟨hd01, rfl⟩
    obtain ⟨d', _, rfl⟩ := hf'
    have hff : H.face d0 = H.face d' := (Hypermap.face_eq_of_mem H hd0_f').symm
    have hU_eq' : compOfDart hfan d0 = faceCone (H.face d') := hU_eq
    change faceCone (H.face d0) ∈ topologicalComponentYfan 0 V E ∧
      ∀ d ∈ H.face d0, compOfDart hfan d = faceCone (H.face d0)
    rw [hff, ← hU_eq']
    exact ⟨hU, fun d hd => compOfDart_eq_of_mem_face hfan hcard h80 hd0 (hff ▸ hd)⟩
  refine ⟨hface_eq, fun U hU => ?_⟩
  obtain ⟨f, hf, hFU, hU_eq⟩ := component_eq_unique_faceCone hfan hcard h80 hU
  refine ⟨f, ⟨hf, hU_eq⟩, fun f' ⟨hf', hU_eq'⟩ => ?_⟩
  obtain ⟨d', hd', rfl⟩ := hf'
  have hd'1 := (finite_dart1_fan hfan).mem_toFinset.mp hd'
  have hc := ((hface_eq _ ⟨d', hd', rfl⟩).2 d' (mem_orbitMap_self _ d')).trans hU_eq'.symm
  have hd'_f : d' ∈ f := hFU ▸ ⟨hd'1, hc⟩
  obtain ⟨d0, _, rfl⟩ := hf
  exact (Hypermap.face_eq_of_mem H hd'_f).symm

/-- Pairwise disjointness and full `yfan` coverage by `{faceCone f | f ∈ H.faceSet}`! -/
theorem faceCones_partition_yfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    ((hypermapOfFan 0 V E hfan).faceSet.PairwiseDisjoint faceCone) ∧
    (⋃ f ∈ (hypermapOfFan 0 V E hfan).faceSet, faceCone f) = yfan 0 V E := by
  obtain ⟨hmem_comp, hbij⟩ := faceCone_bijection_components hfan hcard h80
  refine ⟨fun f1 hf1 f2 hf2 hne => Set.disjoint_left.mpr fun x hx1 hx2 => ?_, ?_⟩
  · obtain ⟨b1, _, hb1⟩ := (hmem_comp f1 hf1).1; obtain ⟨b2, _, hb2⟩ := (hmem_comp f2 hf2).1
    have hEq : faceCone f1 = faceCone f2 := by
      rw [← hb1] at hx1 ⊢; rw [← hb2] at hx2 ⊢
      rw [connectedComponentIn_eq hx1, ← connectedComponentIn_eq hx2]
    obtain ⟨_, _, huniq⟩ := hbij (faceCone f1) (hmem_comp f1 hf1).1
    exact hne ((huniq f1 ⟨hf1, rfl⟩).trans (huniq f2 ⟨hf2, hEq⟩).symm)
  · ext x; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨f, hf, hxf⟩ => ?_, fun hx => ?_⟩
    · obtain ⟨b, _, hb⟩ := (hmem_comp f hf).1
      exact connectedComponentIn_subset (yfan 0 V E) b (hb.symm ▸ hxf)
    · obtain ⟨f, ⟨hf, hEq⟩, _⟩ := hbij _ ⟨x, hx, rfl⟩
      exact ⟨f, hf, hEq ▸ mem_connectedComponentIn hx⟩

/-- **`SRPRNPL` in 15 lines (`(hypermapOfFan 0 V E hfan).Simple`)**:
Every face visits each vertex at most once! -/
theorem simple_hypermapOfFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    (hypermapOfFan 0 V E hfan).Simple := by
  set H := hypermapOfFan 0 V E hfan
  intro d hd; ext d'; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hd'_n, hd'_f⟩ => ?_, fun h => h ▸ ⟨mem_orbitMap_self _ _, mem_orbitMap_self _ _⟩⟩
  have h1_eq : d'.1 = d.1 := by
    have hpow : ∀ k : ℕ, ((H.nodeMap ^ k) d).1 = d.1 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply,
          hypermapOfFan_nodeMap_apply hfan (H.nodeMap_permutes.pow_apply_mem k hd)]
        exact ih
    obtain ⟨k, rfl⟩ := hd'_n; exact hpow k
  by_contra hne
  have h2_ne : d.2 ≠ d'.2 := fun h => hne (Prod.ext h1_eq h.symm)
  have hf : H.face d ∈ H.faceSet := ⟨d, hd, rfl⟩
  have hd1 := (finite_dart1_fan hfan).mem_toFinset.mp hd
  have hd'1 := (face_mem_dart hfan hf hd'_f).2
  obtain ⟨b0, hb0, hb0_eq⟩ := (faceCone_bijection_components hfan hcard h80).1 _ hf |>.1
  have hp : b0 ∈ faceCone (H.face d) := hb0_eq ▸ mem_connectedComponentIn hb0
  have hsub_wedge : ∀ e ∈ H.face d, b0 ∈ wedge 0 e.1 e.2 (sigmaFan 0 V E e.1 e.2) := fun e he_f => by
    have he1 := (face_mem_dart hfan hf he_f).2
    obtain ⟨hσ_e, he_prev_f, _⟩ := prev_dart_spec hfan hcard hf he_f
    have ⟨hpos, hlt⟩ := h80 e.1 e.2 he1
    rw [wedge_eq_inter_halfSpaces (hfan.2.2.2.2.1 _ he1) (hfan.2.2.2.2.1 _ hσ_e) hpos hlt]
    exact ⟨Set.mem_iInter₂.mp hp e he_f, Set.mem_iInter₂.mp hp _ he_prev_f⟩
  exact Set.disjoint_left.mp (vertex_wedges_disjoint hfan hcard h80 hd1 (h1_eq ▸ hd'1) h2_ne)
    (hsub_wedge d (mem_orbitMap_self _ d)) (h1_eq ▸ hsub_wedge d' hd'_f)

/-- Every face of a fully-surrounded fan has size `≥ 3`! -/
theorem face_ncard_ge_three {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet) :
    3 ≤ f.ncard := by
  set H := hypermapOfFan 0 V E hfan
  obtain ⟨d0, hd0, rfl⟩ := hf
  have hd01 := (finite_dart1_fan hfan).mem_toFinset.mp hd0
  set d1 := H.faceMap d0; set d2 := H.faceMap d1
  have hd0_f : d0 ∈ H.face d0 := mem_orbitMap_self _ d0
  have hd1_f : d1 ∈ H.face d0 := ⟨1, by simp [d1]⟩
  have hd2_f : d2 ∈ H.face d0 := ⟨2, by simp [d2, d1, pow_succ', Equiv.Perm.mul_apply]⟩
  have hd1_eq : d1 = fFanPair 0 V E d0 := hypermapOfFan_faceMap_apply hfan hd0
  have hd1H := H.faceMap_permutes.apply_mem hd0
  have hd11 := (finite_dart1_fan hfan).mem_toFinset.mp hd1H
  have hd2_eq : d2 = fFanPair 0 V E d1 := hypermapOfFan_faceMap_apply hfan hd1H
  have hd0_ne_d1 : d0 ≠ d1 := hd1_eq ▸ (f_fan_no_fix hfan d0 hd01).symm
  have hd1_ne_d2 : d1 ≠ d2 := hd2_eq ▸ (f_fan_no_fix hfan d1 hd11).symm
  have hd0_ne_d2 : d0 ≠ d2 := fun heq => by
    have hd1_swap : d1 = (d0.2, d0.1) := Prod.ext (by rw [hd1_eq]; rfl)
      (by have := congrArg Prod.fst heq; rw [hd2_eq] at this; exact this.symm)
    obtain ⟨b0, hb0, hb0_eq⟩ := (faceCone_bijection_components hfan hcard h80).1 _ ⟨d0, hd0, rfl⟩ |>.1
    have hp : b0 ∈ faceCone (H.face d0) := hb0_eq ▸ mem_connectedComponentIn hb0
    have hpos0 : 0 < dotV (crossV d0.1 d0.2) b0 := Set.mem_iInter₂.mp hp d0 hd0_f
    have hpos1 : 0 < dotV (crossV d1.1 d1.2) b0 := Set.mem_iInter₂.mp hp d1 hd1_f
    rw [hd1_swap, crossV_anticomm, dotV_neg_left] at hpos1; linarith
  have hsub : ({d0, d1, d2} : Set (V3 × V3)) ⊆ H.face d0 := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({d0, d1, d2} : Set (V3 × V3)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hd0_ne_d1, hd0_ne_d2]),
      Set.ncard_insert_of_notMem (by simp [hd1_ne_d2]), Set.ncard_singleton]
  exact le_trans (le_of_eq hcard3.symm) (Set.ncard_le_ncard hsub (Hypermap.face_finite H d0))

/-- Strict convexity of face vertices (also yields `GGZWYRM` / `conformingDiagonalFan`!):
for any dart `d1 ∈ f` and any vertex `v = d2.1` (`d2 ∈ f`) distinct from `d1.1` and `d1.2`,
`0 < dotV (crossV d1.1 d1.2) v`! -/
theorem face_vertex_strict_pos {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet)
    {d1 d2 : V3 × V3} (hd1 : d1 ∈ f) (hd2 : d2 ∈ f)
    (hne1 : d2.1 ≠ d1.1) (hne2 : d2.1 ≠ d1.2) :
    0 < dotV (crossV d1.1 d1.2) d2.1 := by
  set H := hypermapOfFan 0 V E hfan
  obtain ⟨hmem_comp, _⟩ := faceCone_bijection_components hfan hcard h80
  have ⟨hd1H, hd11⟩ := face_mem_dart hfan hf hd1
  have ⟨_, hd21⟩ := face_mem_dart hfan hf hd2
  have hcl_vertex : ∀ d ∈ f, d.1 ∈ closure (faceCone f) := fun d hdf => by
    have hde := (face_mem_dart hfan hf hdf).2
    obtain ⟨δ, hδ, hsub, _⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hde
    obtain ⟨hz_e, _, _⟩ := prev_dart_spec hfan hcard hf hdf
    set z := sigmaFan 0 V E d.1 d.2
    have ⟨hpos, hlt⟩ := h80 d.1 d.2 hde
    have hdot1 : 0 < dotV (crossV d.1 d.2) z :=
      (crossV_dot_pos_iff_azim (hfan.2.2.2.2.1 _ hde) (hfan.2.2.2.2.1 _ hz_e)).mpr ⟨hpos, hlt⟩
    have hdot2 : 0 < dotV (crossV z d.1) d.2 := crossV_dot_cycle z d.1 d.2 ▸ hdot1
    set u := d.2 + z
    have hu0 : u ≠ 0 := fun h0 => hdot1.ne' <| by
      have := congrArg (dotV (crossV d.1 d.2)) h0
      simpa [u, dotV_add_right, crossV_dot_self_right, dotV_zero_right] using this
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    rw [Metric.mem_closure_iff]
    intro ε hε
    set r := min (δ / (2 * ‖u‖)) (ε / (2 * ‖u‖))
    have hr : 0 < r := lt_min (div_pos hδ (by positivity)) (div_pos hε (by positivity))
    refine ⟨d.1 + r • u, ?_, ?_⟩
    · rw [← (hmem_comp f hf).2 d hdf]; apply hsub
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have h1 : r ≤ δ / (2 * ‖u‖) := min_le_left _ _
        have h2 : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by field_simp
        nlinarith [hu_pos]
      · show 0 < dotV (crossV d.1 d.2) (d.1 + r • (d.2 + z))
        rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_left,
          crossV_dot_self_right, zero_add, zero_add]; exact mul_pos hr hdot1
      · show 0 < dotV (crossV z d.1) (d.1 + r • (d.2 + z))
        rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_right,
          crossV_dot_self_left, add_zero, zero_add]; exact mul_pos hr hdot2
    · rw [dist_eq_norm, show d.1 - (d.1 + r • u) = -(r • u) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      have h1 : r ≤ ε / (2 * ‖u‖) := min_le_right _ _
      have h2 : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp
      nlinarith [hu_pos]
  have hcl_nn : ∀ d ∈ f, ∀ d' ∈ f, 0 ≤ dotV (crossV d.1 d.2) d'.1 := fun d hdf d' hd'f =>
    closure_minimal (fun y hy => le_of_lt (Set.mem_iInter₂.mp hy d hdf))
      (isClosed_le continuous_const (dotV_continuous_right _)) (hcl_vertex d' hd'f)
  refine (hcl_nn d1 hd1 d2 hd2).lt_of_ne' fun h0 => ?_
  have hnc1 := hfan.2.2.2.2.1 _ hd11
  have hexp := expand_in_plane (crossV_ne_zero_iff_not_collinear3.mpr hnc1) h0
  set a := dotV (crossV d2.1 d1.2) (crossV d1.1 d1.2) / dotV (crossV d1.1 d1.2) (crossV d1.1 d1.2)
  set b := dotV (crossV d1.1 d2.1) (crossV d1.1 d1.2) / dotV (crossV d1.1 d1.2) (crossV d1.1 d1.2)
  have hv2 : d2.1 ∈ V := (fan_mem_of_edge hfan hd21).1
  have hv2_ne0 : d2.1 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv2)
  have hnot_nn : ¬ (0 ≤ a ∧ 0 ≤ b) := fun ⟨ha, hb⟩ => by
    have hmem2 : d2.1 ∈ affGe ({0} : Set V3) {d2.1} := by
      have hfin : ({0} ∪ {d2.1} : Set V3).Finite := (Set.finite_singleton 0).union (Set.finite_singleton _)
      refine ⟨fun z => if z = d2.1 then 1 else 0, hfin,
        by rw [sum_insert_single_v hfin hv2_ne0.symm]; simp [hv2_ne0.symm],
        fun z hz => by rw [Set.mem_singleton_iff] at hz; subst hz; simp,
        by rw [sum_insert_single_s hfin hv2_ne0.symm]; simp [hv2_ne0.symm]⟩
    have hemp : ({d2.1} ∩ {d1.1, d1.2} : Set V3) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz, h1 | h2⟩; exact hne1 (hz.symm.trans h1); exact hne2 (hz.symm.trans h2)
    have hmem0 : d2.1 ∈ affGe ({0} : Set V3) ∅ :=
      hemp ▸ (hfan.2.2.2.2.2 {d2.1} (Or.inr ⟨d2.1, hv2, rfl⟩) {d1.1, d1.2} (Or.inl hd11)) ▸
        ⟨hmem2, (mem_affGe_zero_pair_iff hnc1).mpr ⟨a, b, ha, hb, hexp⟩⟩
    obtain ⟨g, hfin, hsum, _, _⟩ := hmem0
    have hfs : hfin.toFinset = {0} := by ext z; simp
    rw [hfs, Finset.sum_singleton, smul_zero] at hsum; exact hv2_ne0 hsum
  set d1_next := H.faceMap d1
  have hd1_next_f : d1_next ∈ f := by
    obtain ⟨d0, _, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hd1
    exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have hd1_next_eq : d1_next = fFanPair 0 V E d1 := hypermapOfFan_faceMap_apply hfan hd1H
  have h1_next : d1_next.1 = d1.2 := by rw [hd1_next_eq]; rfl
  have hdot_next : 0 < dotV (crossV d1_next.1 d1_next.2) d1.1 := by
    have hd1_next1 := (face_mem_dart hfan hf hd1_next_f).2
    have hσ : sigmaFan 0 V E d1_next.1 d1_next.2 = d1.1 := by
      have he_sw : {d1.2, d1.1} ∈ E := Set.pair_comm d1.1 d1.2 ▸ hd11
      have hinv : d1_next.2 = inverse1SigmaFan 0 V E d1.2 d1.1 :=
        hd1_next_eq ▸ (inverse_sigma_fan_eq_inverse1 hfan he_sw).symm
      rw [h1_next, hinv]; exact (INVERSE1_SIGMA_FAN (v := d1.2) hfan).2.1 d1.1 he_sw
    have ⟨hp, hl⟩ := h80 d1_next.1 d1_next.2 hd1_next1
    have hnc_σ : ¬ Collinear3 0 d1_next.1 (sigmaFan 0 V E d1_next.1 d1_next.2) := by
      rw [hσ, h1_next]; exact hfan.2.2.2.2.1 _ (Set.pair_comm d1.1 d1.2 ▸ hd11)
    exact hσ ▸ (crossV_dot_pos_iff_azim (hfan.2.2.2.2.1 _ hd1_next1) hnc_σ).mpr ⟨hp, hl⟩
  obtain ⟨hz1_e, hd1_prev_f, _⟩ := prev_dart_spec hfan hcard hf hd1
  set z1 := sigmaFan 0 V E d1.1 d1.2
  have hdot_prev : 0 < dotV (crossV z1 d1.1) d1.2 := by
    have ⟨hp, hl⟩ := h80 d1.1 d1.2 hd11
    exact crossV_dot_cycle z1 d1.1 d1.2 ▸ (crossV_dot_pos_iff_azim hnc1 (hfan.2.2.2.2.1 _ hz1_e)).mpr ⟨hp, hl⟩
  have hdn_eq : dotV (crossV d1_next.1 d1_next.2) d2.1 = a * dotV (crossV d1_next.1 d1_next.2) d1.1 := by
    conv_lhs => rw [hexp]
    rw [dotV_add_right, dotV_smul_right, dotV_smul_right, ← h1_next, crossV_dot_self_left, mul_zero, add_zero]
  have hdp_eq : dotV (crossV z1 d1.1) d2.1 = b * dotV (crossV z1 d1.1) d1.2 := by
    conv_lhs => rw [hexp]
    rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right, mul_zero, zero_add]
  exact hnot_nn ⟨nonneg_of_mul_nonneg_left (hdn_eq ▸ hcl_nn d1_next hd1_next_f d2 hd2) hdot_next,
    nonneg_of_mul_nonneg_left (hdp_eq ▸ hcl_nn (z1, d1.1) hd1_prev_f d2 hd2) hdot_prev⟩

end Kepler.Text.Fan.GaussBonnet
