/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Open half-spaces, face cones, dart collar components, and half-space
characterization of connected components of `yfan 0 V E`.
-/
module

public import Kepler.Text.Fan.GaussBonnet.ConvexComponent

@[expose] public section

set_option autoImplicit false

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical
open scoped Topology BigOperators

def halfSpace (d : V3 × V3) : Set V3 := {p : V3 | 0 < dotV (crossV d.1 d.2) p}
def faceCone (f : Set (V3 × V3)) : Set V3 := ⋂ d ∈ f, halfSpace d

theorem isOpen_halfSpace (d : V3 × V3) : IsOpen (halfSpace d) :=
  isOpen_lt continuous_const (dotV_continuous_right (crossV d.1 d.2))

theorem convex_halfSpace (d : V3 × V3) : Convex ℝ (halfSpace d) := by
  intro x hx y hy a b ha hb hab
  change 0 < dotV (crossV d.1 d.2) x at hx; change 0 < dotV (crossV d.1 d.2) y at hy
  change 0 < dotV (crossV d.1 d.2) (a • x + b • y)
  rw [dotV_add_right, dotV_smul_right, dotV_smul_right]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simpa using hy
  · linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]

theorem hypermapOfFan_edgeMap_apply {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    (hypermapOfFan 0 V E hfan).edgeMap d = eFanPair V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem hypermapOfFan_nodeMap_apply {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    (hypermapOfFan 0 V E hfan).nodeMap d = nFanPair 0 V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem hypermapOfFan_faceMap_apply {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    (hypermapOfFan 0 V E hfan).faceMap d = fFanPair 0 V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem sin_eq_zero_of_mem_Ico_two_pi {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ < 2 * Real.pi)
    (hs : Real.sin θ = 0) : θ = 0 ∨ θ = Real.pi := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hpi := Real.pi_pos
  have hk0 : (0 : ℤ) ≤ k := by
    by_contra hlt; push Not at hlt
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith
  have hk2 : k < 2 := by
    by_contra hge; push Not at hge
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    nlinarith
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [left; right] <;> simpa using hk.symm

theorem isOpen_faceCone {f : Set (V3 × V3)} (hf : f.Finite) : IsOpen (faceCone f) :=
  hf.isOpen_biInter fun d _ => isOpen_halfSpace d

theorem convex_faceCone (f : Set (V3 × V3)) : Convex ℝ (faceCone f) :=
  convex_iInter fun d => convex_iInter fun _ => convex_halfSpace d

theorem smul_mem_halfSpace {d : V3 × V3} {p : V3} (hp : p ∈ halfSpace d) {c : ℝ} (hc : 0 < c) :
    c • p ∈ halfSpace d := by
  change 0 < dotV (crossV d.1 d.2) (c • p); rw [dotV_smul_right]; exact mul_pos hc hp

theorem smul_mem_faceCone {f : Set (V3 × V3)} {p : V3} (hp : p ∈ faceCone f) {c : ℝ} (hc : 0 < c) :
    c • p ∈ faceCone f :=
  Set.mem_iInter₂.mpr fun d hd => smul_mem_halfSpace (Set.mem_iInter₂.mp hp d hd) hc

private theorem add_smul_mem_ball_of_le {x u : V3} {t r : ℝ} (ht : 0 < t)
    (hu : u ≠ 0) (hle : t ≤ r / (2 * ‖u‖)) : x + t • u ∈ Metric.ball x r := by
  have hr : 0 < r := by
    have : 0 < r / (2 * ‖u‖) := lt_of_lt_of_le ht hle
    exact (div_pos_iff_of_pos_right (mul_pos two_pos (norm_pos_iff.mpr hu))).mp this
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have h2 : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp
  nlinarith [norm_nonneg u]

private theorem add_half_smul_mem_ball {x u : V3} {r : ℝ} (hr : 0 < r) (hu : u ≠ 0) :
    x + (r / (2 * ‖u‖)) • u ∈ Metric.ball x r :=
  add_smul_mem_ball_of_le (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hu))) hu le_rfl

private theorem isClosed_biUnion_affGe {V : Set V3} {E S : Set (Set V3)}
    (hfan : FAN 0 V E) (hSE : S ⊆ E) : IsClosed (⋃ e ∈ S, affGe ({0} : Set V3) e) :=
  ((setEdgesFiniteFan hfan).subset hSE).isClosed_biUnion fun e he => by
    obtain ⟨u1, u2, _, rfl⟩ := edge_eq_pair hfan.2.1 (hSE he)
    exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ (hSE he))

private theorem component_eq_of_mem {V : Set V3} {E : Set (Set V3)} {U W : Set V3}
    (hU : U ∈ topologicalComponentYfan 0 V E) (hW : W ∈ topologicalComponentYfan 0 V E)
    {p : V3} (hpU : p ∈ U) (hpW : p ∈ W) : U = W := by
  obtain ⟨b1, _, rfl⟩ := hU; obtain ⟨b2, _, rfl⟩ := hW
  rw [connectedComponentIn_eq hpU, ← connectedComponentIn_eq hpW]

private theorem setOfEdge_ne_singleton {V : Set V3} {E : Set (Set V3)}
    (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) {v w : V3} (hv : v ∈ V) :
    setOfEdge v V E ≠ {w} := fun hs => by
  have := hcard v hv; rw [hs, Set.ncard_singleton] at this; omega

private theorem crossV_zero_right (v : V3) : crossV v 0 = 0 := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]

private theorem affGe_zero_empty_eq {x : V3} (hx : x ∈ affGe ({0} : Set V3) ∅) : x = 0 := by
  obtain ⟨f, hfin, hsum, _, _⟩ := hx
  have hfs : hfin.toFinset = {0} := by ext z; simp
  rw [hfs, Finset.sum_singleton, smul_zero] at hsum; exact hsum

private theorem not_mem_affGe_subset_singleton {v w : V3} {a b : ℝ} {s : Set V3}
    (hnc : ¬ Collinear3 0 v w) (hb : 0 < b) (hs : s ⊆ {v}) :
    a • v + b • w ∉ affGe ({0} : Set V3) s := fun hmem => by
  have h0v : (0 : V3) ≠ v := fun h => hnc (h ▸ collinear3_of_eq rfl)
  have hcr := crossV_ne_zero_iff_not_collinear3.mpr hnc
  rcases Set.subset_singleton_iff_eq.mp hs with rfl | rfl
  · have hcv := congrArg (crossV v) (affGe_zero_empty_eq hmem)
    simp only [crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add, crossV_zero_right] at hcv
    exact hcr ((smul_eq_zero.mp hcv).resolve_left hb.ne')
  · obtain ⟨t, ht⟩ := affGe_ray h0v hmem
    have hcv := congrArg (crossV v) (by simpa using ht)
    simp only [crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add] at hcv
    exact hcr ((smul_eq_zero.mp hcv).resolve_left hb.ne')

theorem not_mem_other_edge_of_affGt {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w m : V3} (he : {v, w} ∈ E)
    (hm : m ∈ affGt ({0} : Set V3) {v, w}) {e' : Set V3} (he' : e' ∈ E) (hne : e' ≠ {v, w}) :
    m ∉ affGe ({0} : Set V3) e' := fun hm' => by
  have hnc := hfan.2.2.2.2.1 {v, w} he
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGt_zero_pair_iff hnc).mp hm
  have hmem : a • v + b • w ∈ affGe ({0} : Set V3) ({v, w} ∩ e') := by
    rw [← hfan.2.2.2.2.2 {v, w} (Or.inl he) e' (Or.inl he')]
    exact ⟨(mem_affGe_zero_pair_iff hnc).mpr ⟨a, b, ha.le, hb.le, rfl⟩, hm'⟩
  have hvw : v ≠ w := edge_ne_of_fan hfan he
  obtain ⟨u1, u2, _, rfl⟩ := edge_eq_pair hfan.2.1 he'
  by_cases hw_in : w ∈ ({u1, u2} : Set V3)
  · have hv_out : v ∉ ({u1, u2} : Set V3) := fun hv_in => hne (Set.ext fun z => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_in hw_in ⊢
      rcases hv_in with rfl | rfl <;> rcases hw_in with rfl | rfl <;> first | exact absurd rfl hvw | tauto)
    have hsub : ({v, w} ∩ {u1, u2} : Set V3) ⊆ {w} := fun z ⟨hz, hzu⟩ =>
      hz.elim (fun h => absurd (h ▸ hzu) hv_out) id
    exact not_mem_affGe_subset_singleton (hfan.2.2.2.2.1 _ (Set.pair_comm v w ▸ he)) ha hsub
      (add_comm (a • v) (b • w) ▸ hmem)
  · exact not_mem_affGe_subset_singleton hnc hb
      (show ({v, w} ∩ {u1, u2} : Set V3) ⊆ {v} from fun z ⟨hz, hzu⟩ => hz.elim id fun h => absurd (h ▸ hzu) hw_in)
      hmem

theorem exists_ball_edge_interior {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w m : V3} (he : {v, w} ∈ E)
    (hm : m ∈ affGt ({0} : Set V3) {v, w}) :
    ∃ δ > 0, Metric.ball m δ ∩ xfan 0 V E ⊆ affGe ({0} : Set V3) {v, w} := by
  have hm_notK : m ∉ ⋃ e' ∈ (E \ {{v, w}}), affGe ({0} : Set V3) e' := by
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, not_exists]
    exact fun e' he' => not_mem_other_edge_of_affGt hfan he hm he'.1 he'.2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isClosed_biUnion_affGe hfan Set.sdiff_subset).isOpen_compl m hm_notK
  refine ⟨δ, hδ, fun y ⟨hyb, e', he', hye'⟩ => ?_⟩
  by_cases heq : e' = {v, w}
  · exact heq ▸ hye'
  · exact absurd (Set.mem_biUnion (show e' ∈ E \ {{v, w}} from ⟨he', heq⟩) hye') (hball hyb)

theorem exists_ball_vertex {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v : V3} (hv : v ∈ V) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, Metric.ball (c • v) δ ∩ xfan 0 V E ⊆
      ⋃ w ∈ setOfEdge v V E, affGe ({0} : Set V3) {v, w} := by
  set E_away : Set (Set V3) := {e ∈ E | v ∉ e}
  have hv0 : v ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv)
  have hcv_notK : c • v ∉ ⋃ e ∈ E_away, affGe ({0} : Set V3) e := by
    simp only [Set.mem_iUnion, not_exists]
    intro e he hmem_e
    have hfin : ({0} ∪ {v} : Set V3).Finite := (Set.finite_singleton 0).union (Set.finite_singleton v)
    have hcv_v : c • v ∈ affGe ({0} : Set V3) {v} :=
      ⟨fun z => if z = v then c else 1 - c, hfin,
        by rw [sum_insert_single_v hfin hv0.symm]; simp [hv0.symm],
        fun z hz => by rw [Set.mem_singleton_iff.mp hz]; simp [hc.le],
        by rw [sum_insert_single_s hfin hv0.symm]; simp [hv0.symm]⟩
    have hemp : ({v} ∩ e : Set V3) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzv, hze⟩ => he.2 (Set.mem_singleton_iff.mp hzv ▸ hze)
    have hmem0 : c • v ∈ affGe ({0} : Set V3) ∅ := by
      rw [← hemp, ← hfan.2.2.2.2.2 {v} (Or.inr ⟨v, hv, rfl⟩) e (Or.inl he.1)]; exact ⟨hcv_v, hmem_e⟩
    exact hv0 ((smul_eq_zero.mp (affGe_zero_empty_eq hmem0)).resolve_left hc.ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isClosed_biUnion_affGe hfan (show E_away ⊆ E from fun _ h => h.1)).isOpen_compl (c • v) hcv_notK
  refine ⟨δ, hδ, fun y ⟨hyb, e, he, hye⟩ => ?_⟩
  by_cases hve : v ∈ e
  · obtain ⟨u1, u2, _, rfl⟩ := edge_eq_pair hfan.2.1 he
    rcases hve with rfl | rfl
    · exact Set.mem_biUnion ⟨he, (fan_mem_of_edge hfan he).2⟩ hye
    · exact Set.mem_biUnion ⟨Set.pair_comm _ _ ▸ he, (fan_mem_of_edge hfan he).1⟩ (Set.pair_comm _ _ ▸ hye)
  · exact absurd (Set.mem_biUnion (show e ∈ E_away from ⟨he, hve⟩) hye) (hball hyb)

theorem exists_dart_collar_pt {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    ∃ ε > 0, (d.1 + d.2) + ε • crossV d.1 d.2 ∈ yfan 0 V E ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) ε, (d.1 + d.2) + t • crossV d.1 d.2 ∈ yfan 0 V E := by
  have hnc : ¬ Collinear3 0 d.1 d.2 := hfan.2.2.2.2.1 {d.1, d.2} hd
  obtain ⟨δ, hδ, hball⟩ := exists_ball_edge_interior hfan (m := d.1 + d.2) hd
    ((mem_affGt_zero_pair_iff hnc).mpr ⟨1, 1, zero_lt_one, zero_lt_one, by simp⟩)
  have hcr_ne : crossV d.1 d.2 ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc
  set ε : ℝ := δ / (2 * ‖crossV d.1 d.2‖)
  have hε : 0 < ε := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hcr_ne))
  have hmem : ∀ t ∈ Set.Ioc (0 : ℝ) ε, (d.1 + d.2) + t • crossV d.1 d.2 ∈ yfan 0 V E := fun t ht =>
    ⟨Set.mem_univ _, fun hx => by
      have h0 := ((mem_affGe_zero_pair_dot_iff hnc).mp
        (hball ⟨add_smul_mem_ball_of_le ht.1 hcr_ne ht.2, hx⟩)).1
      rw [dotV_add_right, dotV_add_right, dotV_smul_right, crossV_dot_self_left,
        crossV_dot_self_right, add_zero, zero_add] at h0
      exact (mul_pos ht.1 (dotV_self_pos hcr_ne)).ne' h0⟩
  exact ⟨ε, hε, hmem ε ⟨hε, le_rfl⟩, hmem⟩

noncomputable def compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (d : V3 × V3) : Set V3 :=
  if hd : d ∈ dart1OfFan V E then
    connectedComponentIn (yfan 0 V E)
      ((d.1 + d.2) + (Classical.choose (exists_dart_collar_pt hfan hd)) • crossV d.1 d.2)
  else ∅

theorem compOfDart_mem_components {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    compOfDart hfan d ∈ topologicalComponentYfan 0 V E := by
  simp only [compOfDart, hd, ↓reduceDIte]
  exact ⟨_, (Classical.choose_spec (exists_dart_collar_pt hfan hd)).2.1, rfl⟩

private theorem connectedComponentIn_eq_of_Icc {V : Set V3} {E : Set (Set V3)}
    {f : ℝ → V3} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hsub : ∀ t ∈ Set.Icc a b, f t ∈ yfan 0 V E) :
    connectedComponentIn (yfan 0 V E) (f a) = connectedComponentIn (yfan 0 V E) (f b) :=
  (connectedComponentIn_eq (((convex_Icc a b).isPreconnected.image f hf.continuousOn).subset_connectedComponentIn
    ⟨b, ⟨hab, le_rfl⟩, rfl⟩ ((Set.image_subset_iff (t := yfan 0 V E)).mpr hsub) ⟨a, ⟨le_rfl, hab⟩, rfl⟩)).symm

private theorem preconnected_subset_compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) {S : Set V3}
    (hS : IsPreconnected S) (hSy : S ⊆ yfan 0 V E) {p : V3} (hpS : p ∈ S) (hpc : p ∈ compOfDart hfan d) :
    S ⊆ compOfDart hfan d := by
  obtain ⟨b0, _, hb0⟩ := compOfDart_mem_components hfan hd
  rw [← hb0] at hpc ⊢; rw [connectedComponentIn_eq hpc]
  exact hS.subset_connectedComponentIn hpS hSy

theorem edge_halfBall_subset_compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E)
    {m : V3} (hm : m ∈ affGt ({0} : Set V3) {d.1, d.2}) :
    ∃ δ > 0, Metric.ball m δ ∩ halfSpace d ⊆ compOfDart hfan d := by
  have hnc : ¬ Collinear3 0 d.1 d.2 := hfan.2.2.2.2.1 {d.1, d.2} hd
  have hcr_ne : crossV d.1 d.2 ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc
  obtain ⟨δm, hδm, hball_m⟩ := exists_ball_edge_interior hfan hd hm
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGt_zero_pair_iff hnc).mp hm
  set m0 : V3 := d.1 + d.2; set m1 : V3 := a • d.1 + b • d.2
  have hseg_gt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • m0 + t • m1 ∈ affGt ({0} : Set V3) {d.1, d.2} :=
    fun t ht => (mem_affGt_zero_pair_iff hnc).mpr ⟨(1 - t) + t * a, (1 - t) + t * b,
      by rcases eq_or_lt_of_le ht.1 with rfl | h <;> nlinarith [ht.2],
      by rcases eq_or_lt_of_le ht.1 with rfl | h <;> nlinarith [ht.2], by simp only [m0, m1]; module⟩
  obtain ⟨δs, hδs, htube⟩ := tube_Icc_of_isOpen
    (isClosed_biUnion_affGe hfan (show E \ {{d.1, d.2}} ⊆ E from Set.sdiff_subset)).isOpen_compl
    (F := fun r t => ((1 - t) • m0 + t • m1) + r • crossV d.1 d.2) (by fun_prop) (s := 0) fun t ht => by
      simp only [zero_smul, add_zero, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff,
        Set.mem_singleton_iff, not_exists]
      exact fun e' he' => not_mem_other_edge_of_affGt hfan hd (hseg_gt t ht) he'.1 he'.2
  set ε0 := Classical.choose (exists_dart_collar_pt hfan hd)
  have hε0_spec := Classical.choose_spec (exists_dart_collar_pt hfan hd)
  set ε : ℝ := min (min (ε0 / 2) (δs / 2)) (δm / (2 * ‖crossV d.1 d.2‖))
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hε0_spec.1) (half_pos hδs))
    (div_pos hδm (mul_pos two_pos (norm_pos_iff.mpr hcr_ne)))
  have hshift_yfan : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) • m0 + t • m1) + ε • crossV d.1 d.2 ∈ yfan 0 V E := fun t ht =>
    ⟨Set.mem_univ _, fun ⟨e', he', hye'⟩ => by
      by_cases heq : e' = {d.1, d.2}
      · have h0 := ((mem_affGe_zero_pair_dot_iff hnc).mp (heq ▸ hye')).1
        simp only [m0, m1, dotV_add_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right, mul_zero, add_zero, zero_add] at h0
        exact (mul_pos hε_pos (dotV_self_pos hcr_ne)).ne' h0
      · exact htube ε (by
          rw [sub_zero, abs_of_pos hε_pos]
          exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδs)) t ht
          (Set.mem_biUnion (show e' ∈ E \ {{d.1, d.2}} from ⟨he', heq⟩) hye')⟩
  have hbase_eq : connectedComponentIn (yfan 0 V E) (m0 + ε • crossV d.1 d.2) = compOfDart hfan d := by
    simp only [compOfDart, hd, ↓reduceDIte]
    exact connectedComponentIn_eq_of_Icc
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (half_lt_self hε0_spec.1).le))
      (by fun_prop) fun r hr => hε0_spec.2.2 r ⟨lt_of_lt_of_le hε_pos hr.1, hr.2⟩
  have hm1_comp : connectedComponentIn (yfan 0 V E) (m1 + ε • crossV d.1 d.2) = compOfDart hfan d := by
    rw [← hbase_eq]
    simpa using (connectedComponentIn_eq_of_Icc (f := fun t => ((1 - t) • m0 + t • m1) + ε • crossV d.1 d.2)
      zero_le_one (by fun_prop) hshift_yfan).symm
  exact ⟨δm, hδm, preconnected_subset_compOfDart hfan hd
    ((convex_ball m1 δm).inter (convex_halfSpace d)).isPreconnected
    (fun y ⟨hyb, hyh⟩ => ⟨Set.mem_univ _, fun hx => hyh.ne' ((mem_affGe_zero_pair_dot_iff hnc).mp (hball_m ⟨hyb, hx⟩)).1⟩)
    ⟨add_smul_mem_ball_of_le hε_pos hcr_ne (min_le_right _ _),
     by change 0 < dotV (crossV d.1 d.2) (m1 + ε • crossV d.1 d.2)
        simp only [m1, dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
          mul_zero, add_zero, zero_add]; exact mul_pos hε_pos (dotV_self_pos hcr_ne)⟩
    (hm1_comp ▸ mem_connectedComponentIn (by simpa using hshift_yfan 1 ⟨zero_le_one, le_rfl⟩))⟩

theorem vertex_wedge_subset_compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v w : V3} (he : {v, w} ∈ E) :
    let z := sigmaFan 0 V E v w
    ∃ δ > 0,
      Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) ⊆ compOfDart hfan (v, w) ∧
      Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) ⊆ compOfDart hfan (z, v) := by
  intro z
  have hv : v ∈ V := (fan_mem_of_edge hfan he).1
  have hw_mem := (properties_of_setOfEdge_fan 0 V E v w hfan).mp he
  obtain ⟨hz_mem, -, hz_min⟩ := SIGMA_FAN (setOfEdge_ne_singleton hcard hv) hfan hw_mem
  have hz_e : {v, z} ∈ E := (properties_of_setOfEdge_fan 0 V E v z hfan).mpr hz_mem
  have hzv_e : {z, v} ∈ E := Set.pair_comm v z ▸ hz_e
  have hnc_w := hfan.2.2.2.2.1 _ he; have hnc_z := hfan.2.2.2.2.1 _ hz_e
  have ⟨haz_pos, haz_lt⟩ := h80 v w he
  have hwedge_eq := wedge_eq_inter_halfSpaces hnc_w hnc_z haz_pos haz_lt
  obtain ⟨δ, hδ, hball_v⟩ := exists_ball_vertex hfan hv zero_lt_one; simp only [one_smul] at hball_v
  have hW_yfan : Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) ⊆ yfan 0 V E :=
    fun y ⟨hyb, hyw, hyz⟩ => ⟨Set.mem_univ _, fun hx => by
      obtain ⟨u, hu_mem, hy_ge⟩ := Set.mem_iUnion₂.mp (hball_v ⟨hyb, hx⟩)
      obtain ⟨a, b, _, hb, rfl⟩ :=
        (mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ ((properties_of_setOfEdge_fan 0 V E v u hfan).mpr hu_mem))).mp hy_ge
      change 0 < dotV (crossV v w) (a • v + b • u) at hyw; change 0 < dotV (crossV z v) (a • v + b • u) at hyz
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left, mul_zero, zero_add] at hyw
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right, mul_zero, zero_add] at hyz
      have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 => by simp [← h0] at hyw
      have hu_hw : 0 < dotV (crossV v w) u := (mul_pos_iff_of_pos_left hb_pos).mp hyw
      have hu_wedge : u ∈ wedge 0 v w z := hwedge_eq.symm ▸ ⟨hu_hw, (mul_pos_iff_of_pos_left hb_pos).mp hyz⟩
      linarith [hz_min u hu_mem (fun h => hu_hw.ne' (h ▸ crossV_dot_self_right v u)), hu_wedge.2.2]⟩
  have hW_conn := ((convex_ball v δ).inter ((convex_halfSpace (v, w)).inter (convex_halfSpace (z, v)))).isPreconnected
  have hdot_vwz : 0 < dotV (crossV v w) z := (crossV_dot_pos_iff_azim hnc_w hnc_z).mpr ⟨haz_pos, haz_lt⟩
  have hhit : ∀ {d d' : V3 × V3} (hd : d ∈ dart1OfFan V E) {u : V3} (hu : u ≠ 0),
      v + (δ / (2 * ‖u‖)) • u ∈ affGt ({0} : Set V3) {d.1, d.2} →
      v + (δ / (2 * ‖u‖)) • u ∈ halfSpace d' → dotV (crossV d.1 d.2) (v + (δ / (2 * ‖u‖)) • u) = 0 →
      ∃ p ∈ Metric.ball v δ ∩ (halfSpace d ∩ halfSpace d'), p ∈ compOfDart hfan d := by
    intro d d' hd u hu hm_gt hm_hs hmdot
    set m := v + (δ / (2 * ‖u‖)) • u
    obtain ⟨δm, hδm, hhb⟩ := edge_halfBall_subset_compOfDart hfan hd hm_gt
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp
      ((Metric.isOpen_ball.inter (isOpen_halfSpace d')).inter Metric.isOpen_ball) m
      ⟨⟨add_half_smul_mem_ball hδ hu, hm_hs⟩, Metric.mem_ball_self hδm⟩
    have hcr := crossV_ne_zero_iff_not_collinear3.mpr (hfan.2.2.2.2.1 _ hd)
    have hp1 := hbr (add_half_smul_mem_ball hr hcr)
    have hp_hs : m + (r / (2 * ‖crossV d.1 d.2‖)) • crossV d.1 d.2 ∈ halfSpace d := by
      change 0 < dotV (crossV d.1 d.2) (m + (r / (2 * ‖crossV d.1 d.2‖)) • crossV d.1 d.2)
      rw [dotV_add_right, hmdot, zero_add, dotV_smul_right]
      exact mul_pos (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hcr))) (dotV_self_pos hcr)
    exact ⟨_, ⟨hp1.1.1, hp_hs, hp1.1.2⟩, hhb ⟨hp1.2, hp_hs⟩⟩
  have hw0 : w ≠ 0 := fun h => hnc_w (by rw [h]; exact collinear3_pair_left rfl)
  have hz0 : z ≠ 0 := fun h => hnc_z (by rw [h]; exact collinear3_pair_left rfl)
  have htw : 0 < δ / (2 * ‖w‖) := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hw0))
  have htz : 0 < δ / (2 * ‖z‖) := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hz0))
  obtain ⟨pw, hpw_W, hpw_c⟩ := hhit (d := (v, w)) (d' := (z, v)) he hw0
    ((mem_affGt_zero_pair_iff hnc_w).mpr ⟨1, δ / (2 * ‖w‖), zero_lt_one, htw, by simp⟩)
    (by change 0 < dotV (crossV z v) _; rw [dotV_add_right, dotV_smul_right, crossV_dot_self_right,
      zero_add, crossV_dot_cycle z v w]; exact mul_pos htw hdot_vwz)
    (by simp [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right])
  obtain ⟨pz, hpz_W, hpz_c⟩ := hhit (d := (z, v)) (d' := (v, w)) hzv_e hz0
    ((mem_affGt_zero_pair_iff (hfan.2.2.2.2.1 _ hzv_e)).mpr ⟨δ / (2 * ‖z‖), 1, htz, zero_lt_one, by simp [add_comm]⟩)
    (by change 0 < dotV (crossV v w) _; rw [dotV_add_right, dotV_smul_right, crossV_dot_self_left,
      zero_add]; exact mul_pos htz hdot_vwz)
    (by simp [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right])
  exact ⟨δ, hδ, preconnected_subset_compOfDart hfan he hW_conn hW_yfan hpw_W hpw_c,
    preconnected_subset_compOfDart hfan hzv_e hW_conn hW_yfan ⟨hpz_W.1, hpz_W.2.2, hpz_W.2.1⟩ hpz_c⟩

theorem compOfDart_faceMap {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    compOfDart hfan ((hypermapOfFan 0 V E hfan).faceMap d) = compOfDart hfan d := by
  have hd1 : d ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd
  rw [hypermapOfFan_faceMap_apply hfan hd]
  set d' := fFanPair 0 V E d
  have hd'1 : d' ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan hd1
  have hd1_e : {d.2, d.1} ∈ E := Set.pair_comm d.1 d.2 ▸ hd1
  have hσ : sigmaFan 0 V E d'.1 d'.2 = d.1 := by
    change sigmaFan 0 V E d.2 (inverseSigmaFan 0 V E d.2 d.1) = d.1
    rw [← inverse_sigma_fan_eq_inverse1 hfan hd1_e]
    exact (INVERSE1_SIGMA_FAN (v := d.2) hfan).2.1 d.1 hd1_e
  obtain ⟨δ, hδ, hsub1, hsub2⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hd'1
  have hnc' := hfan.2.2.2.2.1 _ hd'1; have hnc1 := hfan.2.2.2.2.1 _ hd1_e
  have ⟨hpos, hlt⟩ := h80 d'.1 d'.2 hd'1
  have hdot_pos : 0 < dotV (crossV d'.1 d'.2) d.1 :=
    hσ ▸ (crossV_dot_pos_iff_azim hnc' (hσ.symm ▸ hnc1)).mpr ⟨hpos, hlt⟩
  set u := d'.2 + d.1
  have hu0 : u ≠ 0 := fun h0 => hdot_pos.ne' (by
    have := congrArg (dotV (crossV d'.1 d'.2)) h0
    rwa [dotV_add_right, crossV_dot_self_right, zero_add, dotV_zero_right] at this)
  have ht : 0 < δ / (2 * ‖u‖) := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hu0))
  have hp_mem : d'.1 + (δ / (2 * ‖u‖)) • u ∈
      Metric.ball d'.1 δ ∩ (halfSpace d' ∩ halfSpace (sigmaFan 0 V E d'.1 d'.2, d'.1)) := by
    refine ⟨add_half_smul_mem_ball hδ hu0, ?_, ?_⟩
    · change 0 < dotV (crossV d'.1 d'.2) (d'.1 + (δ / (2 * ‖u‖)) • (d'.2 + d.1))
      rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_left,
        crossV_dot_self_right, zero_add, zero_add]; exact mul_pos ht hdot_pos
    · rw [hσ]; change 0 < dotV (crossV d.1 d'.1) (d'.1 + (δ / (2 * ‖u‖)) • (d'.2 + d.1))
      rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_right,
        crossV_dot_self_left, add_zero, zero_add, crossV_dot_cycle d.1 d'.1 d'.2]
      exact mul_pos ht hdot_pos
  exact component_eq_of_mem (compOfDart_mem_components hfan hd'1) (compOfDart_mem_components hfan hd1)
    (hsub1 hp_mem) ((show (sigmaFan 0 V E d'.1 d'.2, d'.1) = d from Prod.ext hσ rfl) ▸ hsub2 hp_mem)

theorem compOfDart_eq_of_mem_face {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {d d' : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts)
    (hd' : d' ∈ (hypermapOfFan 0 V E hfan).face d) :
    compOfDart hfan d' = compOfDart hfan d := by
  obtain ⟨n, rfl⟩ := hd'
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply,
      compOfDart_faceMap hfan hcard h80 ((hypermapOfFan 0 V E hfan).faceMap_permutes.pow_apply_mem k hd), ih]

theorem component_subset_halfSpace {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    compOfDart hfan d ⊆ halfSpace d := by
  set U := compOfDart hfan d
  have hU : U ∈ topologicalComponentYfan 0 V E := compOfDart_mem_components hfan hd
  have hU_sub : U ⊆ yfan 0 V E := by obtain ⟨b0, _, hUb0⟩ := hU; rw [← hUb0]; exact connectedComponentIn_subset _ b0
  have hnc := hfan.2.2.2.2.1 _ hd
  have hcr_ne := crossV_ne_zero_iff_not_collinear3.mpr hnc
  set n : V3 := crossV d.1 d.2; have hn_pos : 0 < dotV n n := dotV_self_pos hcr_ne
  set m : V3 := d.1 + d.2
  have hnm : dotV n m = 0 := by simp [n, m, dotV_add_right, crossV_dot_self_left, crossV_dot_self_right]
  obtain ⟨δm, hδm, hhb⟩ := edge_halfBall_subset_compOfDart hfan (m := m) hd
    ((mem_affGt_zero_pair_iff hnc).mpr ⟨1, 1, zero_lt_one, zero_lt_one, by simp [m]⟩)
  intro p hpU; by_contra hp_le; change ¬ (0 < dotV n p) at hp_le; push Not at hp_le
  obtain ⟨δp, hδp, hbp⟩ := Metric.isOpen_iff.mp (isOpen_component_yfan hfan hU) p hpU
  have hεp : 0 < δp / (2 * ‖n‖) := div_pos hδp (mul_pos two_pos (norm_pos_iff.mpr hcr_ne))
  set p' : V3 := p + (δp / (2 * ‖-n‖)) • (-n)
  have hp'U : p' ∈ U := hbp (add_half_smul_mem_ball hδp (neg_ne_zero.mpr hcr_ne))
  set a : ℝ := -dotV n p'
  have ha_pos : 0 < a := by
    simp only [a, p', norm_neg, dotV_add_right, dotV_smul_right, dotV_neg_right]; nlinarith [mul_pos hεp hn_pos]
  set c1 : V3 := crossV d.2 n; set c2 : V3 := crossV n d.1
  have hc1_m : 0 < dotV c1 m := by
    simpa only [c1, m, dotV_add_right, crossV_dot_self_left, add_zero,
      crossV_dot_cycle d.2 n d.1, crossV_dot_cycle n d.1 d.2] using hn_pos
  have hc2_m : 0 < dotV c2 m := by
    simpa only [c2, m, dotV_add_right, crossV_dot_self_right, zero_add, crossV_dot_cycle n d.1 d.2] using hn_pos
  obtain ⟨δc, hδc, hbc⟩ := Metric.isOpen_iff.mp
    ((isOpen_lt continuous_const (dotV_continuous_right c1)).inter
      (isOpen_lt continuous_const (dotV_continuous_right c2))) m ⟨hc1_m, hc2_m⟩
  let t : ℝ → ℝ := fun ε => (ε * dotV n n) / (a + ε * dotV n n)
  let g : ℝ → V3 := fun ε => t ε • p' + (1 - t ε) • (m + ε • n)
  obtain ⟨δg, hδg, hgb⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt g 0 by fun_prop (disch := simp [ha_pos.ne'])) δc hδc
  set ε : ℝ := min (δm / (2 * ‖n‖)) (δg / 2)
  have hε_pos : 0 < ε := lt_min (div_pos hδm (mul_pos two_pos (norm_pos_iff.mpr hcr_ne))) (half_pos hδg)
  have hqU : m + ε • n ∈ U := hhb ⟨add_smul_mem_ball_of_le hε_pos hcr_ne (min_le_left _ _),
    by change 0 < dotV n (m + ε • n); rw [dotV_add_right, hnm, zero_add, dotV_smul_right]; exact mul_pos hε_pos hn_pos⟩
  have hb_pos : 0 < ε * dotV n n := mul_pos hε_pos hn_pos
  have ht_pos : 0 < t ε := div_pos hb_pos (add_pos ha_pos hb_pos)
  have ht_lt1 : t ε < 1 := (div_lt_one (add_pos ha_pos hb_pos)).mpr (by linarith)
  have hrU : g ε ∈ U := (isConvex_component_yfan hfan hcard h80 hU) hp'U hqU ht_pos.le (by linarith) (by ring)
  have hr_plane : dotV n (g ε) = 0 := by
    simp only [g, t, dotV_add_right, dotV_smul_right, show dotV n p' = -a by simp [a], hnm, zero_add]
    have hab_ne : a + ε * dotV n n ≠ 0 := (add_pos ha_pos hb_pos).ne'; field_simp; ring
  have ⟨hc1_r, hc2_r⟩ := hbc (show g ε ∈ Metric.ball m δc by
    rw [Metric.mem_ball, show m = g 0 by simp [g, t]]
    exact hgb (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδg)))
  exact (hU_sub hrU).2 ⟨{d.1, d.2}, hd, (mem_affGe_zero_pair_dot_iff hnc).mpr ⟨hr_plane, hc1_r.le, hc2_r.le⟩⟩

theorem vertex_wedges_disjoint {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (_h80 : fan80 0 V E)
    {v w1 w2 : V3} (hw1 : {v, w1} ∈ E) (hw2 : {v, w2} ∈ E) (hne : w1 ≠ w2) :
    Disjoint (wedge 0 v w1 (sigmaFan 0 V E v w1)) (wedge 0 v w2 (sigmaFan 0 V E v w2)) := by
  rw [Set.disjoint_left]; intro p hp1 hp2
  have hv : v ∈ V := (fan_mem_of_edge hfan hw1).1
  have h1m := (properties_of_setOfEdge_fan 0 V E v w1 hfan).mp hw1
  have h2m := (properties_of_setOfEdge_fan 0 V E v w2 hfan).mp hw2
  have hmin1 := (SIGMA_FAN (setOfEdge_ne_singleton hcard hv) hfan h1m).2.2 w2 h2m hne.symm
  have hmin2 := (SIGMA_FAN (setOfEdge_ne_singleton hcard hv) hfan h2m).2.2 w1 h1m hne
  have hnc1 := hfan.2.2.2.2.1 _ hw1; have hnc2 := hfan.2.2.2.2.1 _ hw2; have hncp := hp1.1
  have h1p : azim 0 v w1 p < azim 0 v w1 w2 := lt_of_lt_of_le hp1.2.2 hmin1
  have h2p : azim 0 v w2 p < azim 0 v w2 w1 := lt_of_lt_of_le hp2.2.2 hmin2
  have hadd := azim_add_of_le hnc1 hncp hnc2 h1p.le
  have hp2_pos : 0 < azim 0 v p w2 := by linarith [hp1.2.1]
  have hcompl := azim_compl hncp hnc2; simp only [hp2_pos.ne', ↓reduceIte] at hcompl
  have h12_ne0 : azim 0 v w1 w2 ≠ 0 := fun h0 => hne (unique_azim0_point_fan hfan hw1 hw2 h0)
  have hcompl12 := azim_compl hnc1 hnc2; simp only [h12_ne0, ↓reduceIte] at hcompl12
  linarith [hp1.2.1, hp2.2.1]

theorem exists_vertex_wedge_mem {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v y : V3} (hv : v ∈ V) (hy : ∀ w ∈ setOfEdge v V E, dotV (crossV v w) y ≠ 0) :
    ∃ w ∈ setOfEdge v V E, y ∈ wedge 0 v w (sigmaFan 0 V E v w) := by
  have hfin := remark_finite_fan1 v V E hfan.2.2.1.1
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨w, hw⟩ := (Set.ncard_pos hfin).mp (by have := hcard v hv; omega)
    exact ⟨w, hfin.mem_toFinset.mpr hw⟩
  obtain ⟨w0, hw0_fs, hw0_min⟩ := Finset.exists_min_image hfin.toFinset (fun w => azim 0 v w y) hne
  have hw0 := hfin.mem_toFinset.mp hw0_fs
  have he0 := (properties_of_setOfEdge_fan 0 V E v w0 hfan).mpr hw0
  have hnc0 := hfan.2.2.2.2.1 _ he0
  have hncy := not_collinear3_of_crossV_dot_ne_zero (hy w0 hw0)
  have h0y_pos : 0 < azim 0 v w0 y := lt_of_le_of_ne (azim_nonneg 0 v w0 y) fun h0 => by
    obtain ⟨c, _, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc0 hncy
    rw [← h0, Real.sin_zero, mul_zero] at hdot; exact hy w0 hw0 hdot
  set z := sigmaFan 0 V E v w0
  obtain ⟨hz_mem, -, -⟩ := SIGMA_FAN (setOfEdge_ne_singleton hcard hv) hfan hw0
  have hncz := hfan.2.2.2.2.1 _ ((properties_of_setOfEdge_fan 0 V E v z hfan).mpr hz_mem)
  have h0y_lt : azim 0 v w0 y < azim 0 v w0 z := by
    by_contra hge
    linarith [azim_add_of_le hnc0 hncz hncy (not_lt.mp hge), hw0_min z (hfin.mem_toFinset.mpr hz_mem), (h80 v w0 he0).1]
  exact ⟨w0, hw0, hncy, h0y_pos, h0y_lt⟩

private theorem exists_pt_avoid_planes (S : Finset V3) (hne : ∀ n ∈ S, n ≠ 0)
    (x0 : V3) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ x1 ∈ Metric.ball x0 r0, ∀ n ∈ S, dotV n x1 ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x0, Metric.mem_ball_self hr0, by simp⟩
  | insert n0 S' _ ih =>
    obtain ⟨x1, hx1, hall1⟩ := ih (fun n hn => hne n (Finset.mem_insert_of_mem hn))
    by_cases h0 : dotV n0 x1 ≠ 0
    · exact ⟨x1, hx1, fun n hn => (Finset.mem_insert.mp hn).elim (· ▸ h0) (hall1 n)⟩
    · push Not at h0
      have hn0_ne : n0 ≠ 0 := hne n0 (Finset.mem_insert_self _ _)
      have hopen' : IsOpen (Metric.ball x0 r0 ∩ ⋂ n ∈ S', {p : V3 | dotV n p ≠ 0}) :=
        Metric.isOpen_ball.inter (S'.finite_toSet.isOpen_biInter fun n _ =>
          isOpen_ne_fun (dotV_continuous_right n) continuous_const)
      obtain ⟨r1, hr1, hbr1⟩ := Metric.isOpen_iff.mp hopen' x1 ⟨hx1, Set.mem_iInter₂.mpr hall1⟩
      have hx2_in := hbr1 (add_half_smul_mem_ball hr1 hn0_ne)
      refine ⟨_, hx2_in.1, fun n hn => (Finset.mem_insert.mp hn).elim ?_ (Set.mem_iInter₂.mp hx2_in.2 n)⟩
      rintro rfl; rw [dotV_add_right, h0, zero_add, dotV_smul_right]
      exact (mul_pos (div_pos hr1 (mul_pos two_pos (norm_pos_iff.mpr hn0_ne))) (dotV_self_pos hn0_ne)).ne'

private theorem exists_pt_in_ball_avoid_planes {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {x : V3} {δ : ℝ} (hx : x ∈ closure U) (hδ : 0 < δ) (S : Finset V3) (hne : ∀ n ∈ S, n ≠ 0) :
    ∃ y' ∈ Metric.ball x δ ∩ U, ∀ n ∈ S, dotV n y' ≠ 0 := by
  obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hx δ hδ
  have hopen : IsOpen (Metric.ball x δ ∩ U) := Metric.isOpen_ball.inter (isOpen_component_yfan hfan hU)
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hopen y ⟨by simpa [Metric.mem_ball, dist_comm] using hyd, hyU⟩
  obtain ⟨y', hy'b, hy'off⟩ := exists_pt_avoid_planes S hne y hr
  exact ⟨y', hbr hy'b, hy'off⟩

private theorem exists_dart_of_vertex_ray {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {v z : V3} {a : ℝ} (hvV : v ∈ V) (ha_pos : 0 < a) (hz_v : z = a • v) (hz_cl : z ∈ closure U) :
    ∃ d ∈ dart1OfFan V E, compOfDart hfan d = U ∧ dotV (crossV d.1 d.2) z = 0 := by
  have hv_cl : v ∈ closure U := by
    have him := image_closure_subset_closure_image (continuous_const_smul a⁻¹)
      (⟨z, hz_cl, rfl⟩ : a⁻¹ • z ∈ (a⁻¹ • ·) '' closure U)
    have hsub : (a⁻¹ • ·) '' U ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩; exact smul_mem_component_yfan hfan hU hy (inv_pos.mpr ha_pos)
    exact closure_mono hsub ((by rw [hz_v, inv_smul_smul₀ ha_pos.ne'] : a⁻¹ • z = v) ▸ him)
  have hfin := remark_finite_fan1 v V E hfan.2.2.1.1
  have hne_fs : hfin.toFinset.Nonempty := by
    obtain ⟨w, hw⟩ := (Set.ncard_pos hfin).mp (by have := hcard v hvV; omega)
    exact ⟨w, hfin.mem_toFinset.mpr hw⟩
  choose δu hδu_pos hδu_sub using fun u (hu : u ∈ hfin.toFinset) =>
    let ⟨δ, hδ, h1, _⟩ := vertex_wedge_subset_compOfDart hfan hcard h80
      ((properties_of_setOfEdge_fan 0 V E v u hfan).mpr (hfin.mem_toFinset.mp hu))
    (⟨δ, hδ, h1⟩ : ∃ δ > 0, Metric.ball v δ ∩ (halfSpace (v, u) ∩ halfSpace (sigmaFan 0 V E v u, v)) ⊆ compOfDart hfan (v, u))
  obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image hfin.toFinset
    (fun u => if h : u ∈ hfin.toFinset then δu u h else 1) hne_fs
  set δ := δu u0 hu0
  obtain ⟨y', hy'_in, hy'off⟩ := exists_pt_in_ball_avoid_planes hfan hU hv_cl (hδu_pos u0 hu0)
    (hfin.toFinset.image (fun u => crossV v u)) fun n hn => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
      exact crossV_ne_zero_iff_not_collinear3.mpr
        (hfan.2.2.2.2.1 _ ((properties_of_setOfEdge_fan 0 V E v u hfan).mpr (hfin.mem_toFinset.mp hu)))
  obtain ⟨u, hu_mem, hy'_wedge⟩ := exists_vertex_wedge_mem hfan hcard h80 hvV fun u hu =>
    hy'off (crossV v u) (Finset.mem_image.mpr ⟨u, hfin.mem_toFinset.mpr hu, rfl⟩)
  have hue : {v, u} ∈ E := (properties_of_setOfEdge_fan 0 V E v u hfan).mpr hu_mem
  have hu_fs : u ∈ hfin.toFinset := hfin.mem_toFinset.mpr hu_mem
  have hδ_le : δ ≤ δu u hu_fs := by have := hmin u hu_fs; simpa only [δ, hu0, hu_fs, ↓reduceDIte] using this
  have hσ_e : {v, sigmaFan 0 V E v u} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr (SIGMA_FAN (setOfEdge_ne_singleton hcard hvV) hfan hu_mem).1
  have ⟨hpos_u, hlt_u⟩ := h80 v u hue
  have hy'_hs : y' ∈ halfSpace (v, u) ∩ halfSpace (sigmaFan 0 V E v u, v) := by
    rw [wedge_eq_inter_halfSpaces (hfan.2.2.2.2.1 _ hue) (hfan.2.2.2.2.1 _ hσ_e) hpos_u hlt_u] at hy'_wedge
    exact hy'_wedge
  exact ⟨(v, u), hue, component_eq_of_mem (compOfDart_mem_components hfan hue) hU
    (hδu_sub u hu_fs ⟨Metric.ball_subset_ball hδ_le hy'_in.1, hy'_hs⟩) hy'_in.2,
    by rw [hz_v, dotV_smul_right, crossV_dot_self_left, mul_zero]⟩

theorem exists_dart_of_mem_closure_xfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {z : V3} (hz_cl : z ∈ closure U) (hz_xf : z ∈ xfan 0 V E) (hz0 : z ≠ 0) :
    ∃ d ∈ dart1OfFan V E, compOfDart hfan d = U ∧ dotV (crossV d.1 d.2) z = 0 := by
  obtain ⟨e, he, hze⟩ := hz_xf
  obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hnc := hfan.2.2.2.2.1 _ he
  obtain ⟨a, b, ha, hb, hzeq⟩ := (mem_affGe_zero_pair_iff hnc).mp hze
  by_cases ha_pos : 0 < a
  · by_cases hb_pos : 0 < b
    · have he' : {w, v} ∈ E := Set.pair_comm v w ▸ he
      obtain ⟨δ1, hδ1, hhb1⟩ := edge_halfBall_subset_compOfDart hfan (d := (v, w)) he
        ((mem_affGt_zero_pair_iff hnc).mpr ⟨a, b, ha_pos, hb_pos, hzeq⟩)
      obtain ⟨δ2, hδ2, hhb2⟩ := edge_halfBall_subset_compOfDart hfan (d := (w, v)) (m := z) he'
        ((mem_affGt_zero_pair_iff (hfan.2.2.2.2.1 _ he')).mpr ⟨b, a, hb_pos, ha_pos, by rw [hzeq, add_comm]⟩)
      obtain ⟨y', hy'_in, hy'off⟩ := exists_pt_in_ball_avoid_planes hfan hU hz_cl (lt_min hδ1 hδ2)
        {crossV v w} (by simpa using crossV_ne_zero_iff_not_collinear3.mpr hnc)
      have hdot_z : dotV (crossV v w) z = 0 := by
        rw [hzeq, dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right]; ring
      rcases lt_or_gt_of_ne (hy'off _ (Finset.mem_singleton_self _)) with hneg | hpos
      · exact ⟨(w, v), he', component_eq_of_mem (compOfDart_mem_components hfan he') hU
          (hhb2 ⟨Metric.ball_subset_ball (min_le_right _ _) hy'_in.1,
            by change 0 < dotV (crossV w v) y'; rw [crossV_anticomm, dotV_neg_left]; linarith⟩) hy'_in.2,
          by rw [crossV_anticomm, dotV_neg_left, hdot_z, neg_zero]⟩
      · exact ⟨(v, w), he, component_eq_of_mem (compOfDart_mem_components hfan he) hU
          (hhb1 ⟨Metric.ball_subset_ball (min_le_left _ _) hy'_in.1, hpos⟩) hy'_in.2, hdot_z⟩
    · exact exists_dart_of_vertex_ray hfan hcard h80 hU (fan_mem_of_edge hfan he).1 ha_pos
        (by simp [hzeq, le_antisymm (not_lt.mp hb_pos) hb]) hz_cl
  · have ha0 : a = 0 := le_antisymm (not_lt.mp ha_pos) ha
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 => hz0 (by simp [hzeq, ha0, ← h0])
    exact exists_dart_of_vertex_ray hfan hcard h80 hU (fan_mem_of_edge hfan he).2 hb_pos
      (by simp [hzeq, ha0]) hz_cl

theorem exists_exit_point_of_not_mem {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {p q : V3} (hp : p ∈ U) (hq : q ∉ U) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      (1 - t) • p + t • q ∈ closure U ∧ (1 - t) • p + t • q ∈ xfan 0 V E := by
  set γ : ℝ → V3 := fun t => (1 - t) • p + t • q
  have hγ_cont : Continuous γ := by fun_prop
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∉ U}
  have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  have ht_mem : sInf S ∈ S :=
    (isClosed_Icc.inter ((isOpen_component_yfan hfan hU).isClosed_compl.preimage hγ_cont)).csInf_mem
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hq⟩ hS_bdd
  have ht_pos : 0 < sInf S := lt_of_le_of_ne ht_mem.1.1 fun h0 => ht_mem.2 (by rw [← h0]; simpa [γ] using hp)
  have ht_lt_in : ∀ r ∈ Set.Ico (0 : ℝ) (sInf S), γ r ∈ U := fun r hr => by
    by_contra hnot; linarith [csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans ht_mem.1.2⟩, hnot⟩, hr.2]
  have hz_cl : γ (sInf S) ∈ closure U := Metric.mem_closure_iff.mpr fun ε hε => by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hγ_cont (sInf S) ε hε
    set r := max 0 (sInf S - δ / 2)
    have hr_lt : r < sInf S := max_lt ht_pos (by linarith)
    refine ⟨γ r, ht_lt_in r ⟨le_max_left _ _, hr_lt⟩, ?_⟩
    rw [dist_comm]; exact hball r (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]; linarith [le_max_right (0 : ℝ) (sInf S - δ / 2)])
  have hz_xf : γ (sInf S) ∈ xfan 0 V E := by
    by_contra hnot_xf
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_yfan hfan) (γ (sInf S)) ⟨Set.mem_univ _, hnot_xf⟩
    obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hz_cl ε hε
    obtain ⟨b0, _, hUb0⟩ := hU; rw [← hUb0] at hyU
    have hz_in := (convex_ball (γ (sInf S)) ε).isPreconnected.subset_connectedComponentIn
      (by simpa [Metric.mem_ball, dist_comm] using hyd) hball (Metric.mem_ball_self hε)
    rw [(connectedComponentIn_eq hyU).symm, hUb0] at hz_in; exact ht_mem.2 hz_in
  exact ⟨sInf S, ⟨ht_pos, ht_mem.1.2⟩, hz_cl, hz_xf⟩

theorem component_eq_iInter_FU {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) :
    let FU := {d ∈ dart1OfFan V E | compOfDart hfan d = U}
    FU.Nonempty ∧ U = ⋂ d ∈ FU, halfSpace d := by
  intro FU
  have hU_sub : U ⊆ yfan 0 V E := by obtain ⟨b0, _, rfl⟩ := hU; exact connectedComponentIn_subset _ b0
  obtain ⟨p, hpU⟩ : U.Nonempty := by obtain ⟨b0, hb0, rfl⟩ := hU; exact ⟨b0, mem_connectedComponentIn hb0⟩
  obtain ⟨v0, hv0⟩ := Set.ne_empty_iff_nonempty.mp hfan.2.2.1.2
  obtain ⟨w0, hw0⟩ := (Set.ncard_pos (remark_finite_fan1 v0 V E hfan.2.2.1.1)).mp (by have := hcard v0 hv0; omega)
  have he0 : {v0, w0} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 w0 hfan).mpr hw0
  have hnc0 := hfan.2.2.2.2.1 _ he0
  have hv0_xf : v0 ∈ xfan 0 V E := ⟨{v0, w0}, he0, (mem_affGe_zero_pair_iff hnc0).mpr ⟨1, 0, zero_le_one, le_rfl, by simp⟩⟩
  have hw0_xf : w0 ∈ xfan 0 V E := ⟨{v0, w0}, he0, (mem_affGe_zero_pair_iff hnc0).mpr ⟨0, 1, le_rfl, zero_le_one, by simp⟩⟩
  have hq_ex : ∃ q ∈ xfan 0 V E, ¬ Collinear3 0 p q := by
    by_cases h1 : ¬ Collinear3 0 p v0
    · exact ⟨v0, hv0_xf, h1⟩
    · push Not at h1
      refine ⟨w0, hw0_xf, fun h2 => hnc0 ?_⟩
      have hp0 := ne_zero_of_mem_yfan hfan hcard (hU_sub hpU)
      obtain ⟨c1, hc1⟩ := (collinear3_iff_smul hp0).mp h1
      obtain ⟨c2, hc2⟩ := (collinear3_iff_smul hp0).mp h2
      simp only [sub_zero] at hc1 hc2
      have hv0_ne : v0 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv0)
      have hc1_ne : c1 ≠ 0 := fun h => hv0_ne (by simp [hc1, h])
      exact (collinear3_iff_smul hv0_ne).mpr ⟨c2 / c1, by simp only [sub_zero, hc1, hc2, smul_smul]; congr 1; field_simp⟩
  obtain ⟨q, hq_xf, hnc_pq⟩ := hq_ex
  obtain ⟨t1, ht1, hz1_cl, hz1_xf⟩ := exists_exit_point_of_not_mem hfan hU hpU (fun h => (hU_sub h).2 hq_xf)
  have hz1_ne0 : (1 - t1) • p + t1 • q ≠ 0 := fun h0 => by
    have hcr := congrArg (crossV p) h0
    simp only [crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add, crossV_zero_right] at hcr
    exact (crossV_ne_zero_iff_not_collinear3.mpr hnc_pq) ((smul_eq_zero.mp hcr).resolve_left ht1.1.ne')
  obtain ⟨d0, hd0, hcd0, _⟩ := exists_dart_of_mem_closure_xfan hfan hcard h80 hU hz1_cl hz1_xf hz1_ne0
  have hU_in : U ⊆ ⋂ d ∈ FU, halfSpace d := fun x hxU =>
    Set.mem_iInter₂.mpr fun d ⟨hd1, hcd⟩ => component_subset_halfSpace hfan hcard h80 hd1 (hcd.symm ▸ hxU)
  refine ⟨⟨d0, hd0, hcd0⟩, Set.Subset.antisymm hU_in fun y hy_int => ?_⟩
  by_contra hy_notU
  obtain ⟨t, ht, hz_cl, hz_xf⟩ := exists_exit_point_of_not_mem hfan hU hpU hy_notU
  have hz_int : (1 - t) • p + t • y ∈ ⋂ d ∈ FU, halfSpace d :=
    (convex_faceCone FU) (hU_in hpU) hy_int (by linarith [ht.2]) ht.1.le (by ring)
  have hz_ne0 : (1 - t) • p + t • y ≠ 0 := fun h0 => by
    have hd0_z : 0 < dotV (crossV d0.1 d0.2) ((1 - t) • p + t • y) := Set.mem_iInter₂.mp hz_int d0 ⟨hd0, hcd0⟩
    rw [h0, dotV_zero_right] at hd0_z; exact lt_irrefl 0 hd0_z
  obtain ⟨d, hd1, hcd, hdot0⟩ := exists_dart_of_mem_closure_xfan hfan hcard h80 hU hz_cl hz_xf hz_ne0
  exact (Set.mem_iInter₂.mp hz_int d ⟨hd1, hcd⟩).ne' hdot0

end Kepler.Text.Fan.GaussBonnet
