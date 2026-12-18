/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Production bridge from `Kepler.Text.Fan.GaussBonnet.DiscreteGaussBonnet` to the
legacy `Conforming*` / `PlanarityComponent` / `PlanarityAuto12..14` contracts
for arbitrary base point `x : V3`.
-/
module

public import Kepler.Text.Fan.GaussBonnet.DiscreteGaussBonnet
public import Kepler.Text.Fan.GaussBonnet.PolyCutHelpers
public import Kepler.Text.Fan.TopologyFan

@[expose] public section

set_option autoImplicit false

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Kepler.Text.Fan.GaussBonnet MeasureTheory Classical
open scoped Topology BigOperators

/-! ## 1. Canonical Conforming Definitions (exact signatures from `ConformingDefs`) -/

/-- Next dart along a face in the pair-dart encoding (`(v, w) ↦ (w, σ⁻¹_w v)`). -/
noncomputable def f1Fan (x : V3) (V : Set V3) (E : Set (Set V3))
    (d : V3 × V3) : V3 × V3 :=
  (d.2, inverse1SigmaFan x V E d.2 d.1)

/-- The connected component of `yfan x V E` that every dart in `ds` leads into. -/
noncomputable def dartsetLeadsIntoFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (ds : Set (V3 × V3)) : Set V3 :=
  Classical.epsilon (fun s => ∀ y ∈ ds, s = dartLeadsInto x V E y.1 y.2)

/-- Bijection between `topologicalComponentYfan` and `(hypermapOfFan).faceSet`. -/
def conformingBijectionFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ s ∈ topologicalComponentYfan x V E,
    ∃! f, f ∈ (hypermapOfFan x V E hfan).faceSet ∧
      s = dartsetLeadsIntoFan x V E f

/-- Half-space intersection characterization of each face component. -/
def conformingHalfSpaceFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ f ∈ (hypermapOfFan x V E hfan).faceSet,
    dartsetLeadsIntoFan x V E f =
      ⋂ y ∈ f, affGt ({x, y.1, y.2} : Set V3) {(f1Fan x V E y).2}

/-- Girard solid-angle formula for each face component. -/
def conformingSolidAngleFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ f ∈ (hypermapOfFan x V E hfan).faceSet,
    let U := dartsetLeadsIntoFan x V E f
    (∀ r : ℝ, MeasurableSet (Metric.ball x r ∩ U)) ∧
      EventuallyRadial x U ∧
      sol x U = 2 * Real.pi +
        ∑ᶠ y ∈ f, (azimFan x V E y.1 y.2 - Real.pi)

/-- Convexity of diagonals inside each face component. -/
def conformingDiagonalFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ f ∈ (hypermapOfFan x V E hfan).faceSet, ∀ y ∈ f, ∀ z ∈ f, y ≠ z →
    ¬ Collinear3 x y.1 z.1 ∧
      (y = f1Fan x V E z ∨ z = f1Fan x V E y ∨
        affGt ({x} : Set V3) {y.1, z.1} ⊆ dartsetLeadsIntoFan x V E f)

/-- Full conforming-fan predicate (`Conforming.hl:43`). -/
def conformingFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  (∀ v ∈ V, 1 < (setOfEdge v V E).ncard) ∧
    fan80 x V E ∧
    conformingBijectionFan x V E hfan ∧
    conformingHalfSpaceFan x V E hfan ∧
    conformingSolidAngleFan x V E hfan ∧
    conformingDiagonalFan x V E hfan

/-- Non-triangular face excess counter `N_FAN`. -/
noncomputable def nFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : ℕ :=
  ∑ᶠ f ∈ (hypermapOfFan x V E hfan).faceSet, (f.ncard - 3)

/-! ## 2. Origin (`x = 0`) Bridge from `DiscreteGaussBonnet` -/

private lemma finsum_mem_image_inj {α β : Type*} {s : Set α} (hs : s.Finite)
    {e : α → β} (hinj : Set.InjOn e s) (g : β → ℝ) :
    (∑ᶠ y ∈ e '' s, g y) = ∑ᶠ x ∈ s, g (e x) := by
  have hfe := hs.image e
  rw [finsum_mem_eq_finite_toFinset_sum _ hfe, finsum_mem_eq_finite_toFinset_sum _ hs,
    show hfe.toFinset = hs.toFinset.image e by ext z; simp,
    Finset.sum_image (fun a ha b hb => hinj (hs.mem_toFinset.mp ha) (hs.mem_toFinset.mp hb))]

section PrivateHelpers
variable {x : V3} {V : Set V3} {E : Set (Set V3)}

private lemma hypermapOfFan_edgeMap_eq (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan x V E hfan).edgeMap d = eFanPair V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)
private lemma hypermapOfFan_nodeMap_eq (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan x V E hfan).nodeMap d = nFanPair x V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)
private lemma hypermapOfFan_faceMap_eq (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan x V E hfan).faceMap d = fFanPair x V E d := by
  unfold hypermapOfFan; dsimp only; exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)
private lemma f1Fan_eq_faceMap (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    f1Fan x V E d = (hypermapOfFan x V E hfan).faceMap d := by
  rw [hypermapOfFan_faceMap_eq hfan ((finite_dart1_fan hfan).mem_toFinset.mpr hd)]
  exact Prod.ext rfl (inverse_sigma_fan_eq_inverse1 hfan (Set.pair_comm d.1 d.2 ▸ hd))
private lemma dart1_of_mem_face (hfan : FAN x V E) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFan x V E hfan).faceSet) {d : V3 × V3} (hd : d ∈ f) : d ∈ dart1OfFan V E := by
  obtain ⟨d0, hd0, rfl⟩ := hf; obtain ⟨n, rfl⟩ := hd
  exact (finite_dart1_fan hfan).mem_toFinset.mp ((hypermapOfFan x V E hfan).faceMap_permutes.pow_apply_mem n hd0)
private lemma face_nonempty (hfan : FAN x V E) {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan x V E hfan).faceSet) : f.Nonempty :=
  let ⟨d0, _, h⟩ := hf; h ▸ ⟨d0, 0, by simp⟩
private lemma face_finite (hfan : FAN x V E) {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan x V E hfan).faceSet) : f.Finite :=
  let ⟨d0, _, h⟩ := hf; h ▸ Hypermap.face_finite (hypermapOfFan x V E hfan) d0

private lemma dartLeadsInto_zero_eq_compOfDart (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    (h80 : fan80 0 V E) {v u : V3} (hvu : {v, u} ∈ E) : dartLeadsInto 0 V E v u = compOfDart hfan (v, u) := by
  have hvV := (fan_mem_of_edge hfan hvu).1; have hcv := hcard v hvV; set z := sigmaFan 0 V E v u
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h => hfan.2.2.2.1 (h ▸ hvV)
  have hvz : {v, z} ∈ E := (properties_of_setOfEdge_fan 0 V E v z hfan).mpr
    (SIGMA_FAN (fun he => by rw [he, Set.ncard_singleton] at hcv; omega) hfan ((properties_of_setOfEdge_fan 0 V E v u hfan).mp hvu)).1
  have hnc_vu := hfan.2.2.2.2.1 _ hvu; have hnc_vz := hfan.2.2.2.2.1 _ hvz; obtain ⟨h0_az, hpi_az⟩ := h80 v u hvu
  obtain ⟨r, hr0, hball, _⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hvu
  obtain ⟨h, hh0, hspec⟩ := dartLeadsInto_spec hfan hvu
  have hcos_tend : Filter.Tendsto (fun s : ℝ => 2 * ‖v‖ ^ 2 * (1 - Real.cos s)) (nhds 0) (nhds 0) := by
    simpa [Real.cos_zero] using (tendsto_const_nhds (x := (1 : ℝ)).sub (Real.continuous_cos.tendsto 0)).const_mul (2 * ‖v‖ ^ 2)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp (hcos_tend.eventually (gt_mem_nhds (sq_pos_of_pos hr0)))
  set s := min (min (h / 2) (Real.pi / 3)) (δ / 2)
  have hs0 : 0 < s := lt_min (lt_min (half_pos hh0) (by positivity)) (half_pos hδ0)
  have hsδ : 2 * ‖v‖ ^ 2 * (1 - Real.cos s) < r ^ 2 :=
    hδ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ0))
  obtain ⟨y, hy⟩ := (jgiydle hfan hvu).1 s hs0 (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith [Real.pi_pos]))
  have hy_w : y ∈ wedge 0 v u z := by have hw := hy.1; unfold wDartFan at hw; simpa [hcv] using hw
  have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun hyeq => hy_w.1 (hyeq ▸ collinear3_pair_left rfl)
  set c := ‖v‖ / ‖y‖; have hc_pos : 0 < c := div_pos hvn_pos hyn_pos; set y' := c • y
  have hy'_norm : ‖y'‖ = ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, div_mul_cancel₀ _ hyn_pos.ne']
  have hy'_hs : y' ∈ halfSpace (v, u) ∩ halfSpace (z, v) := by
    rw [wedge_eq_inter_halfSpaces hnc_vu hnc_vz h0_az hpi_az] at hy_w
    exact ⟨by change 0 < dotV _ _; rw [dotV_smul_right]; exact mul_pos hc_pos hy_w.1,
      by change 0 < dotV _ _; rw [dotV_smul_right]; exact mul_pos hc_pos hy_w.2⟩
  have hdot_gt : dotV y' v > ‖v‖ * ‖v‖ * Real.cos s := by
    have hrc : dotV y v > ‖y‖ * ‖v‖ * Real.cos s := by
      have h1 := hy.2; change ((y - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v - 0 : V3) : Fin 3 → ℝ) > dist y 0 * dist v 0 * Real.cos s at h1
      simpa only [sub_zero, dist_zero_right, ← dotV_eq_dotProduct] using h1
    rw [dotV_smul_left]; have := mul_lt_mul_of_pos_left hrc hc_pos
    have hc_eq : c * (‖y‖ * ‖v‖ * Real.cos s) = ‖v‖ * ‖v‖ * Real.cos s := by simp only [c]; field_simp [hyn_pos.ne']
    linarith
  have hy'_rw : y' ∈ rwDartFan 0 V E (0, v, u, z) (Real.cos s) :=
    ⟨by unfold wDartFan; simp only [gt_iff_lt, hcv, ↓reduceIte]; rw [wedge_eq_inter_halfSpaces hnc_vu hnc_vz h0_az hpi_az]; exact hy'_hs,
     by change ((y' - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v - 0 : V3) : Fin 3 → ℝ) > dist y' 0 * dist v 0 * Real.cos s
        simpa only [sub_zero, dist_zero_right, ← dotV_eq_dotProduct, hy'_norm] using hdot_gt⟩
  have hy'_ball : y' ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hexp : ‖y' - v‖ ^ 2 = 2 * ‖v‖ ^ 2 - 2 * dotV y' v := by
      rw [← dotV_self_eq_norm_sq, dotV_sub_left, dotV_sub_right, dotV_sub_right,
        dotV_self_eq_norm_sq, dotV_self_eq_norm_sq, hy'_norm, dotV_comm v y']; ring
    nlinarith [norm_nonneg (y' - v)]
  obtain ⟨b0, _, hb0⟩ := compOfDart_mem_components hfan (d := (v, u)) hvu
  rw [← (hspec s y' hs0 (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hh0)) hy'_rw).2, ← hb0]
  exact (connectedComponentIn_eq (hb0 ▸ hball ⟨hy'_ball, hy'_hs⟩)).symm

private lemma dartsetLeadsIntoFan_zero_eq_faceCone (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    (h80 : fan80 0 V E) {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet) :
    dartsetLeadsIntoFan 0 V E f = faceCone f ∧ ∀ y ∈ f, dartsetLeadsIntoFan 0 V E f = dartLeadsInto 0 V E y.1 y.2 := by
  have hbij := (faceCone_bijection_components hfan hcard h80).1 f hf
  have hex : ∃ s : Set V3, ∀ y ∈ f, s = dartLeadsInto 0 V E y.1 y.2 :=
    ⟨faceCone f, fun y hy => by rw [dartLeadsInto_zero_eq_compOfDart hfan hcard h80 (dart1_of_mem_face hfan hf hy), hbij.2 y hy]⟩
  have hspec : ∀ y ∈ f, dartsetLeadsIntoFan 0 V E f = dartLeadsInto 0 V E y.1 y.2 := Classical.epsilon_spec hex
  obtain ⟨y0, hy0⟩ := face_nonempty hfan hf
  exact ⟨by rw [hspec y0 hy0, dartLeadsInto_zero_eq_compOfDart hfan hcard h80 (dart1_of_mem_face hfan hf hy0), hbij.2 y0 hy0], hspec⟩

private lemma halfSpace_eq_affGt_f1Fan_zero (hfan : FAN 0 V E) (h80 : fan80 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    affGt ({(0 : V3), d.1, d.2} : Set V3) {(f1Fan 0 V E d).2} = halfSpace d := by
  set v := d.1; set w := d.2; set z := inverse1SigmaFan 0 V E w v; have hwv : {w, v} ∈ E := Set.pair_comm v w ▸ hd
  have hwz := (INVERSE1_SIGMA_FAN hfan).1 v hwv; obtain ⟨h0, hpi⟩ := h80 w z hwz
  rw [(INVERSE1_SIGMA_FAN hfan).2.1 v hwv] at h0 hpi
  have hdot_z : 0 < dotV (crossV v w) z := by
    rw [crossV_dot_cycle v w z]; exact (crossV_dot_pos_iff_azim (hfan.2.2.2.2.1 _ hwz) (hfan.2.2.2.2.1 _ hwv)).mpr ⟨h0, hpi⟩
  have hdis : Disjoint ({(0 : V3), v, w} : Set V3) {z} := Set.disjoint_singleton_right.mpr <| by
    rintro (h | h | h)
    · rw [h, dotV_zero_right] at hdot_z; linarith
    · rw [h, crossV_dot_self_left] at hdot_z; linarith
    · rw [h, crossV_dot_self_right] at hdot_z; linarith
  change affGt ({(0 : V3), v, w} : Set V3) {z} = halfSpace d
  rw [AFF_GT_3_1 0 v w z hdis]; ext p; simp only [halfSpace, smul_zero, zero_add]; constructor
  · rintro ⟨_, t2, t3, t4, ht4, _, rfl⟩
    change 0 < dotV (crossV v w) (t2 • v + t3 • w + t4 • z)
    simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right, mul_zero, zero_add]
    exact mul_pos ht4 hdot_z
  · intro hp; set t4 := dotV (crossV v w) p / dotV (crossV v w) z
    have hexp := expand_in_plane (x := p - t4 • z) (crossV_ne_zero_iff_not_collinear3.mpr (hfan.2.2.2.2.1 _ hd))
      (by rw [dotV_sub_right, dotV_smul_right, div_mul_cancel₀ _ hdot_z.ne', sub_self])
    set t2 := dotV (crossV (p - t4 • z) w) (crossV v w) / dotV (crossV v w) (crossV v w)
    set t3 := dotV (crossV v (p - t4 • z)) (crossV v w) / dotV (crossV v w) (crossV v w)
    exact ⟨1 - t2 - t3 - t4, t2, t3, t4, div_pos hp hdot_z, by ring, by rw [← hexp, sub_add_cancel]⟩

private lemma conformingFan_zero_of_fan80 (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    conformingFan 0 V E hfan := by
  set H := hypermapOfFan 0 V E hfan; refine ⟨hcard, h80, ?_, ?_, ?_, ?_⟩
  · intro s hs; obtain ⟨f, ⟨hf, rfl⟩, huniq⟩ := (faceCone_bijection_components hfan hcard h80).2 s hs
    exact ⟨f, ⟨hf, (dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1.symm⟩,
      fun f' ⟨hf', hfeq⟩ => huniq f' ⟨hf', by rwa [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf').1] at hfeq⟩⟩
  · intro f hf; rw [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1]; unfold faceCone
    ext p; simp only [Set.mem_iInter]
    exact forall₂_congr fun y hy => by rw [halfSpace_eq_affGt_f1Fan_zero hfan h80 (dart1_of_mem_face hfan hf hy)]
  · intro f hf; dsimp only; rw [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1]
    have hopen := isOpen_faceCone (face_finite hfan hf)
    refine ⟨fun r => (Metric.isOpen_ball.inter hopen).measurableSet,
      ⟨1, one_pos, Set.inter_subset_right, fun u hu t ht htn => by
        simp only [zero_add] at hu ⊢
        exact ⟨smul_mem_faceCone hu.1 ht, by rwa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]⟩⟩,
      sol_faceCone_eq_girard hfan hcard h80 hf⟩
  · intro f hf y hy z hz hyz; rw [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1]
    have hy1 := dart1_of_mem_face hfan hf hy; have hz1 := dart1_of_mem_face hfan hf hz
    have hsimp := simple_hypermapOfFan hfan hcard h80
    have huniq_v : ∀ a ∈ f, ∀ b ∈ f, a.1 = b.1 → a = b := fun a ha b hb heq => by
      have ⟨d0, _, hf_eq⟩ := hf
      have haH := (finite_dart1_fan hfan).mem_toFinset.mpr (dart1_of_mem_face hfan hf ha)
      have hb_node : b ∈ H.node a := by
        rw [(node_orbit_full_and_sum_azim_two_pi hfan hcard haH).1]
        exact ⟨heq.symm, (properties_of_setOfEdge_fan 0 V E a.1 b.2 hfan).mp (heq ▸ dart1_of_mem_face hfan hf hb)⟩
      have hb_face : b ∈ H.face a := by
        have ha_f : a ∈ H.face d0 := by change a ∈ orbitMap H.faceMap d0; rwa [hf_eq]
        have hb_f : b ∈ H.face d0 := by change b ∈ orbitMap H.faceMap d0; rwa [hf_eq]
        rwa [← Hypermap.face_eq_of_mem H ha_f]
      exact (Set.mem_singleton_iff.mp (hsimp a haH ▸ ⟨hb_node, hb_face⟩)).symm
    have hyz_fst : y.1 ≠ z.1 := fun h => hyz (huniq_v y hy z hz h)
    have hnc : ¬ Collinear3 0 y.1 z.1 := by
      by_cases hadj : z.1 = y.2
      · exact hadj ▸ hfan.2.2.2.2.1 _ hy1
      · have hpos := face_vertex_strict_pos hfan hcard h80 hf hy hz hyz_fst.symm hadj
        intro hcol; have hy0 : y.1 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ (fan_mem_of_edge hfan hy1).1)
        obtain ⟨t, ht⟩ := (collinear3_iff_smul hy0).mp hcol
        simp only [sub_zero] at ht; rw [ht, dotV_smul_right, crossV_dot_self_left, mul_zero] at hpos; linarith
    refine ⟨hnc, ?_⟩
    by_cases h1 : y = f1Fan 0 V E z; · exact Or.inl h1
    by_cases h2 : z = f1Fan 0 V E y; · exact Or.inr (Or.inl h2)
    right; right
    have hdis : Disjoint ({(0 : V3)} : Set V3) {y.1, z.1} := Set.disjoint_singleton_left.mpr fun h =>
      h.elim (fun h => hfan.2.2.2.1 (h.symm ▸ (fan_mem_of_edge hfan hy1).1))
             (fun h => hfan.2.2.2.1 (h.symm ▸ (fan_mem_of_edge hfan hz1).1))
    intro p hp; rw [aff_gt_1_2 hdis] at hp; obtain ⟨_, t2, t3, ht2, ht3, _, rfl⟩ := hp
    simp only [smul_zero, zero_add, faceCone, Set.mem_iInter]; intro d hd
    change 0 < dotV (crossV d.1 d.2) (t2 • y.1 + t3 • z.1); rw [dotV_add_right, dotV_smul_right, dotV_smul_right]
    have hge : ∀ w ∈ f, 0 ≤ dotV (crossV d.1 d.2) w.1 := fun w hw => by
      by_cases hw1 : w.1 = d.1; · rw [hw1, crossV_dot_self_left]
      by_cases hw2 : w.1 = d.2; · rw [hw2, crossV_dot_self_right]
      exact (face_vertex_strict_pos hfan hcard h80 hf hd hw hw1 hw2).le
    have hge_y := hge y hy; have hge_z := hge z hz
    have hfd_mem : f1Fan 0 V E d ∈ f := by
      rw [f1Fan_eq_faceMap hfan (dart1_of_mem_face hfan hf hd)]
      obtain ⟨d0, _, rfl⟩ := hf; obtain ⟨n, rfl⟩ := hd; exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    have hnotboth : ¬ ((y.1 = d.1 ∨ y.1 = d.2) ∧ (z.1 = d.1 ∨ z.1 = d.2)) := by
      rintro ⟨hy_d, hz_d⟩; rcases hy_d with h | h <;> rcases hz_d with h' | h'
      · exact hyz_fst (h.trans h'.symm)
      · exact h2 (huniq_v y hy d hd h ▸ huniq_v z hz _ hfd_mem h')
      · exact h1 (huniq_v z hz d hd h' ▸ huniq_v y hy _ hfd_mem h)
      · exact hyz_fst (h.trans h'.symm)
    by_cases hy_in : y.1 = d.1 ∨ y.1 = d.2
    · nlinarith [face_vertex_strict_pos hfan hcard h80 hf hd hz (fun h => hnotboth ⟨hy_in, Or.inl h⟩) (fun h => hnotboth ⟨hy_in, Or.inr h⟩)]
    · push Not at hy_in; nlinarith [face_vertex_strict_pos hfan hcard h80 hf hd hy hy_in.1 hy_in.2]

/-! ## 3. Translation Functor (`x : V3` ↔ `0 : V3`) -/

private def shiftPt (x : V3) : V3 ≃ V3 := Equiv.subRight x
private def shiftPair (x : V3) : (V3 × V3) ≃ (V3 × V3) := Equiv.prodCongr (shiftPt x) (shiftPt x)
private def shiftV (x : V3) (V : Set V3) : Set V3 := (· - x) '' V
private def shiftE (x : V3) (E : Set (Set V3)) : Set (Set V3) := (fun e => (· - x) '' e) '' E

private lemma shift_image_eq_preimage (x : V3) (S : Set V3) : (· - x) '' S = (· + x) ⁻¹' S := by
  ext z; simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨w, hw, h⟩ => by rwa [show z + x = w by rw [← h, sub_add_cancel]], fun hz => ⟨z + x, hz, add_sub_cancel_right z x⟩⟩

private lemma pair_mem_shiftE {v w : V3} : ({v - x, w - x} : Set V3) ∈ shiftE x E ↔ {v, w} ∈ E := by
  rw [show ({v - x, w - x} : Set V3) = (· - x) '' {v, w} by ext z; simp]
  exact (Set.image_injective.mpr (shiftPt x).injective).mem_set_image

private lemma collinear3_shift_iff {v w : V3} : Collinear3 0 (v - x) (w - x) ↔ Collinear3 x v w := by
  by_cases hvx : v = x
  · subst hvx; rw [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul (sub_ne_zero.mpr hvx), collinear3_iff_smul hvx]; simp only [sub_zero]

private lemma affSign_shift {sgn : ℝ → Prop} {s t : Set V3} {y : V3} :
    Affsign sgn ((· - x) '' s) ((· - x) '' t) (y - x) ↔ Affsign sgn s t y := by
  have hinj : Function.Injective (fun p : V3 => p - x) := (shiftPt x).injective
  have himg_eq : ∀ (h1 : ((· - x) '' s ∪ (· - x) '' t).Finite) (h2 : (s ∪ t).Finite), h1.toFinset = h2.toFinset.image (· - x) :=
    fun h1 h2 => by
      ext z; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_union, Set.mem_image]
      exact ⟨fun h => h.elim (fun ⟨a, ha, hz⟩ => ⟨a, Or.inl ha, hz⟩) (fun ⟨a, ha, hz⟩ => ⟨a, Or.inr ha, hz⟩),
        fun ⟨a, ha, hz⟩ => ha.elim (fun h => Or.inl ⟨a, h, hz⟩) (fun h => Or.inr ⟨a, h, hz⟩)⟩
  constructor
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hfin' : (s ∪ t).Finite := (by rwa [Set.image_union] : ((· - x) '' (s ∪ t)).Finite).of_finite_image hinj.injOn
    rw [himg_eq hfin hfin', Finset.sum_image (fun _ _ _ _ h => hinj h)] at hsum hone
    refine ⟨fun z => f (z - x), hfin', ?_, fun z hz => hsgn (z - x) ⟨z, hz, rfl⟩, hone⟩
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hone, one_smul] at hsum
    simpa only [sub_add_cancel] using congrArg (· + x) hsum
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hfin' : ((· - x) '' s ∪ (· - x) '' t).Finite := by rw [← Set.image_union]; exact hfin.image _
    refine ⟨fun z => f (z + x), hfin', ?_, fun _ ⟨z, hz, hz'⟩ => by simpa [← hz', sub_add_cancel] using hsgn z hz, ?_⟩
    · rw [himg_eq hfin' hfin, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simp only [sub_add_cancel, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hone, one_smul, ← hsum]
    · rw [himg_eq hfin' hfin, Finset.sum_image (fun _ _ _ _ h => hinj h)]; simpa [sub_add_cancel] using hone

private lemma affSign_shift_image {sgn : ℝ → Prop} {s t : Set V3} :
    {y | Affsign sgn ((· - x) '' s) ((· - x) '' t) y} = (· - x) '' {y | Affsign sgn s t y} := by
  ext y; rw [shift_image_eq_preimage (S := {y | Affsign sgn s t y})]
  change Affsign sgn _ _ y ↔ Affsign sgn s t (y + x)
  simpa only [add_sub_cancel_right] using affSign_shift (sgn := sgn) (x := x) (s := s) (t := t) (y := y + x)
private lemma affGe_shift_image {s t : Set V3} : affGe ((· - x) '' s) ((· - x) '' t) = (· - x) '' affGe s t := affSign_shift_image
private lemma affGt_shift_image {s t : Set V3} : affGt ((· - x) '' s) ((· - x) '' t) = (· - x) '' affGt s t := affSign_shift_image

private lemma FAN_shift (hfan : FAN x V E) : FAN 0 (shiftV x V) (shiftE x E) := by
  have hinj : Function.Injective (fun p : V3 => p - x) := (shiftPt x).injective
  obtain ⟨hsub, hgraph, ⟨hVfin, hVne⟩, hfan2, hfan6, hfan7⟩ := hfan
  refine ⟨?_, ?_, ⟨hVfin.image _, fun hempty => hVne (by rw [shiftV, Set.image_eq_empty] at hempty; exact hempty)⟩,
    fun ⟨v, hv, hvx⟩ => hfan2 (sub_eq_zero.mp hvx ▸ hv), ?_, ?_⟩
  · rintro _ ⟨_, ⟨e, he, rfl⟩, ⟨v, hv, rfl⟩⟩; exact ⟨v, hsub (Set.mem_sUnion.mpr ⟨e, he, hv⟩), rfl⟩
  · rintro _ ⟨e, he, rfl⟩; obtain ⟨hfin, hcard⟩ := hgraph e he
    exact ⟨hfin.image _, by rw [show (hfin.image (· - x)).toFinset = hfin.toFinset.image (· - x) by ext z; simp,
      Finset.card_image_of_injective _ hinj, hcard]⟩
  · rintro _ ⟨e, he, rfl⟩ hcol; apply hfan6 e he
    have heq : insert (0 : V3) ((· - x) '' e) = (· - x) '' insert x e := by rw [Set.image_insert_eq, sub_self]
    rw [collinear_iff_of_mem (Set.mem_insert (0 : V3) _)] at hcol; obtain ⟨v0, hv0⟩ := hcol
    rw [collinear_iff_of_mem (Set.mem_insert x e)]
    exact ⟨v0, fun z hz => let ⟨r, hr⟩ := hv0 (z - x) (heq ▸ ⟨z, hz, rfl⟩); ⟨r, by simpa [vadd_eq_add, sub_eq_add_neg] using congrArg (· + x) hr⟩⟩
  · intro e1' he1' e2' he2'
    have hmem : ∀ s' ∈ shiftE x E ∪ {s | ∃ v ∈ shiftV x V, s = {v}}, ∃ s ∈ E ∪ {s | ∃ v ∈ V, s = {v}}, s' = (· - x) '' s := by
      rintro _ (⟨e, he, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩); · exact ⟨e, Or.inl he, rfl⟩
      exact ⟨{v}, Or.inr ⟨v, hv, rfl⟩, by simp⟩
    obtain ⟨e1, he1, rfl⟩ := hmem e1' he1'; obtain ⟨e2, he2, rfl⟩ := hmem e2' he2'
    rw [show ({(0 : V3)} : Set V3) = (· - x) '' {x} by simp, affGe_shift_image, affGe_shift_image,
      ← Set.image_inter hinj, hfan7 e1 he1 e2 he2, ← Set.image_inter hinj, affGe_shift_image]

private lemma setOfEdge_shift {v : V3} : setOfEdge (v - x) (shiftV x V) (shiftE x E) = (· - x) '' setOfEdge v V E := by
  ext z; exact ⟨fun ⟨he, ⟨w, hwV, h⟩⟩ => ⟨w, ⟨pair_mem_shiftE.mp (h ▸ he), hwV⟩, h⟩,
    fun ⟨w, ⟨he, hwV⟩, h⟩ => ⟨h ▸ pair_mem_shiftE.mpr he, ⟨w, hwV, h⟩⟩⟩

private lemma ncard_setOfEdge_shift {v : V3} : (setOfEdge (v - x) (shiftV x V) (shiftE x E)).ncard = (setOfEdge v V E).ncard := by
  have hinj : Function.Injective (fun p : V3 => p - x) := (shiftPt x).injective
  rw [setOfEdge_shift, Set.ncard_image_of_injective _ hinj]

private lemma card_shift (x : V3) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
  rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hcard v hv

private lemma sigmaFan_shift (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E) :
    sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x) = sigmaFan x V E v u - x := by
  have huS := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hsing_iff : setOfEdge (v - x) (shiftV x V) (shiftE x E) = {u - x} ↔ setOfEdge v V E = {u} := by
    rw [setOfEdge_shift, show ({u - x} : Set V3) = (· - x) '' {u} by simp]
    exact (Set.image_injective.mpr (shiftPt x).injective).eq_iff
  by_cases hsing : setOfEdge v V E = {u}
  · simp only [sigmaFan, hsing_iff.mpr hsing, hsing, ↓reduceIte]
  · obtain ⟨hσmem, hσne, hσmin⟩ := SIGMA_FAN hsing hfan huS
    refine UNIQUE_SIGMA_FAN (mt hsing_iff.mp hsing) (FAN_shift hfan)
      (setOfEdge_shift ▸ ⟨u, huS, rfl⟩) (setOfEdge_shift ▸ ⟨_, hσmem, rfl⟩)
      (fun h => hσne ((shiftPt x).injective h)) fun w1 hw1 hne1 => ?_
    rw [setOfEdge_shift] at hw1; obtain ⟨w, hwS, rfl⟩ := hw1
    change azim 0 (v - x) (u - x) (sigmaFan x V E v u - x) ≤ azim 0 (v - x) (u - x) (w - x)
    rw [← azim_sub_self, ← azim_sub_self]; exact hσmin w hwS (fun h => hne1 (congrArg (· - x) h))

private lemma inverse1SigmaFan_shift (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E) :
    inverse1SigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x) = inverse1SigmaFan x V E v u - x := by
  set w := inverse1SigmaFan x V E v u; have hvw := (INVERSE1_SIGMA_FAN hfan).1 u hvu
  have hσw0 : sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (w - x) = u - x := by
    rw [sigmaFan_shift hfan hvw, (INVERSE1_SIGMA_FAN hfan).2.1 u hvu]
  rw [← hσw0]; exact (INVERSE1_SIGMA_FAN (FAN_shift hfan)).2.2 (w - x) (pair_mem_shiftE.mpr hvw)

private lemma azimFan_shift (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E) :
    azimFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x) = azimFan x V E v u := by
  unfold azimFan; rw [ncard_setOfEdge_shift]; split_ifs
  · rw [sigmaFan_shift hfan hvu, ← azim_sub_self]
  · rfl

private lemma fan80_shift (hfan : FAN x V E) (h80 : fan80 x V E) : fan80 0 (shiftV x V) (shiftE x E) := by
  intro v' u' ⟨e, he, himg⟩; obtain ⟨v, w, hvw, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hpair : ({v - x, w - x} : Set V3) = {v', u'} := by simpa [Set.image_pair] using himg
  have h1 : v' ∈ ({v - x, w - x} : Set V3) := hpair ▸ Set.mem_insert v' {u'}
  have h2 : u' ∈ ({v - x, w - x} : Set V3) := hpair ▸ Set.mem_insert_of_mem v' rfl
  have hne : v' ≠ u' := fun h => by
    have hc : ({v - x, w - x} : Set V3).ncard = 2 := Set.ncard_pair (fun heq => hvw ((shiftPt x).injective heq))
    rw [hpair, h, Set.pair_eq_singleton, Set.ncard_singleton] at hc; omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · rw [sigmaFan_shift hfan he, ← azim_sub_self]; exact h80 v w he
  · have he_sw : {w, v} ∈ E := Set.pair_comm v w ▸ he; rw [sigmaFan_shift hfan he_sw, ← azim_sub_self]; exact h80 w v he_sw
  · exact absurd rfl hne

private lemma xfan_shift : xfan 0 (shiftV x V) (shiftE x E) = (· - x) '' xfan x V E := by
  ext y; simp only [xfan, Set.mem_image]; constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hy⟩; rw [show ({(0 : V3)} : Set V3) = (· - x) '' {x} by simp, affGe_shift_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy; exact ⟨z, ⟨e, he, hz⟩, rfl⟩
  · rintro ⟨z, ⟨e, he, hz⟩, rfl⟩
    exact ⟨(· - x) '' e, ⟨e, he, rfl⟩, by rw [show ({(0 : V3)} : Set V3) = (· - x) '' {x} by simp, affGe_shift_image]; exact ⟨z, hz, rfl⟩⟩

private lemma yfan_shift : yfan 0 (shiftV x V) (shiftE x E) = (· - x) '' yfan x V E := by
  ext y; simp [yfan, xfan_shift, shift_image_eq_preimage]

private lemma connectedComponentIn_shift {S : Set V3} {b : V3} :
    connectedComponentIn ((· - x) '' S) (b - x) = (· - x) '' connectedComponentIn S b := by
  have hsub : ∀ {A : Set V3} {a y t : V3}, y ∈ connectedComponentIn A a → y - t ∈ connectedComponentIn ((· - t) '' A) (a - t) :=
    fun {A a y t} hy => by
      by_cases ha : a ∈ A
      · exact (isPreconnected_connectedComponentIn.image (· - t) (continuous_id.sub continuous_const).continuousOn).subset_connectedComponentIn
          ⟨a, mem_connectedComponentIn ha, rfl⟩ (Set.image_mono (connectedComponentIn_subset A a)) ⟨y, hy, rfl⟩
      · rw [connectedComponentIn_eq_empty ha] at hy; exact False.elim hy
  ext y; rw [shift_image_eq_preimage (S := connectedComponentIn S b), Set.mem_preimage]
  exact ⟨fun hy => by simpa only [sub_neg_eq_add, Set.image_image, sub_add_cancel, Set.image_id'] using hsub (t := -x) hy,
    fun hy => by simpa only [add_sub_cancel_right] using hsub (t := x) hy⟩

private lemma topologicalComponentYfan_shift :
    topologicalComponentYfan 0 (shiftV x V) (shiftE x E) = (fun U => (· - x) '' U) '' topologicalComponentYfan x V E := by
  ext U; simp only [topologicalComponentYfan, yfan_shift, Set.mem_image]
  exact ⟨fun ⟨_, ⟨b, hb, h1⟩, h2⟩ => ⟨connectedComponentIn (yfan x V E) b, ⟨b, hb, rfl⟩, h2 ▸ h1 ▸ connectedComponentIn_shift.symm⟩,
    fun ⟨_, ⟨b, hb, h1⟩, h2⟩ => ⟨b - x, ⟨b, hb, rfl⟩, h2 ▸ h1 ▸ connectedComponentIn_shift⟩⟩

private lemma dartLeadsInto_shift (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E) :
    dartLeadsInto 0 (shiftV x V) (shiftE x E) (v - x) (u - x) = (· - x) '' dartLeadsInto x V E v u := by
  obtain ⟨h, hh0, hspec⟩ := dartLeadsInto_spec hfan hvu
  refine unique_dart_leads_into (FAN_shift hfan) (pair_mem_shiftE.mpr hvu) _ ⟨h, hh0, fun s y hs0 hsh hy => ?_⟩
  have hrw_eq : rwDartFan 0 (shiftV x V) (shiftE x E)
      (0, v - x, u - x, sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x)) (Real.cos s) =
      (· - x) '' rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) := by
    ext p; rw [shift_image_eq_preimage, Set.mem_preimage]
    suffices ∀ q : V3, q - x ∈ rwDartFan 0 (shiftV x V) (shiftE x E)
        (0, v - x, u - x, sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x)) (Real.cos s) ↔
        q ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) by simpa only [add_sub_cancel_right] using this (p + x)
    intro q; simp only [rwDartFan, Set.mem_inter_iff, rconeFan, sub_zero, dist_eq_norm]
    refine and_congr ?_ (by simp only [WithLp.ofLp_zero, sub_zero]; rfl)
    unfold wDartFan; rw [ncard_setOfEdge_shift, sigmaFan_shift hfan hvu]
    by_cases h1 : 1 < (setOfEdge v V E).ncard
    · simp only [gt_iff_lt, h1, ↓reduceIte, wedge]
      change (¬ Collinear3 0 (v - x) (q - x) ∧ 0 < azim 0 (v - x) (u - x) (q - x) ∧
        azim 0 (v - x) (u - x) (q - x) < azim 0 (v - x) (u - x) (sigmaFan x V E v u - x)) ↔
        (¬ Collinear3 x v q ∧ 0 < azim x v u q ∧ azim x v u q < azim x v u (sigmaFan x V E v u))
      rw [← azim_sub_self x v u q, ← azim_sub_self x v u (sigmaFan x V E v u)]
      exact and_congr (not_congr collinear3_shift_iff) Iff.rfl
    · simp only [gt_iff_lt, h1, ↓reduceIte]
      have hsing : setOfEdge (v - x) (shiftV x V) (shiftE x E) = {u - x} ↔ setOfEdge v V E = {u} := by
        rw [setOfEdge_shift, show ({u - x} : Set V3) = (· - x) '' {u} by simp]
        exact (Set.image_injective.mpr (shiftPt x).injective).eq_iff
      by_cases h2 : setOfEdge v V E = {u}
      · simp only [hsing.mpr h2, h2, ↓reduceIte, Set.mem_sdiff, Set.mem_univ, true_and, not_iff_not]
        rw [show ({(0 : V3), v - x} : Set V3) = (· - x) '' {x, v} by ext z; simp,
          show ({u - x} : Set V3) = (· - x) '' {u} by simp, affGe_shift_image]
        exact (shiftPt x).injective.mem_set_image
      · have h3 : setOfEdge v V E ≠ ∅ := fun h => by have := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu; rw [h] at this; exact this
        have h3' : setOfEdge (v - x) (shiftV x V) (shiftE x E) ≠ ∅ := fun h => h3 (by rwa [setOfEdge_shift, Set.image_eq_empty] at h)
        simp only [mt hsing.mp h2, h2, h3', h3, ↓reduceIte]; rfl
  rw [hrw_eq] at hy ⊢; obtain ⟨q, hq, rfl⟩ := hy; obtain ⟨hsub, hcomp⟩ := hspec s q hs0 hsh hq
  exact ⟨Set.image_mono hsub, by rw [yfan_shift, connectedComponentIn_shift, hcomp]⟩

/-! ### Hypermap isomorphism under translation `shiftPair x` -/

private lemma hypermap_shift_darts (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).darts =
      (hypermapOfFan x V E hfan).darts.image (shiftPair x) := by
  ext d; simp only [hypermapOfFan, Set.Finite.mem_toFinset, Finset.mem_image, dart1OfFan]
  exact ⟨fun hd => ⟨(d.1 + x, d.2 + x), (pair_mem_shiftE (x := x)).mp (by simpa [add_sub_cancel_right] using hd),
      by ext <;> simp [shiftPair, shiftPt]⟩,
    fun ⟨_, hd0, h⟩ => h ▸ pair_mem_shiftE.mpr hd0⟩

private lemma hypermap_shift_edgeMap (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).edgeMap (shiftPair x d) = shiftPair x ((hypermapOfFan x V E hfan).edgeMap d) := by
  rw [hypermapOfFan_edgeMap_eq (FAN_shift hfan) (by rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd), hypermapOfFan_edgeMap_eq hfan hd]; rfl
private lemma hypermap_shift_nodeMap (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).nodeMap (shiftPair x d) = shiftPair x ((hypermapOfFan x V E hfan).nodeMap d) := by
  rw [hypermapOfFan_nodeMap_eq (FAN_shift hfan) (by rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd), hypermapOfFan_nodeMap_eq hfan hd]
  exact Prod.ext rfl (sigmaFan_shift hfan ((finite_dart1_fan hfan).mem_toFinset.mp hd))
private lemma hypermap_shift_faceMap (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).faceMap (shiftPair x d) = shiftPair x ((hypermapOfFan x V E hfan).faceMap d) := by
  have h21 : {d.2, d.1} ∈ E := Set.pair_comm d.1 d.2 ▸ (finite_dart1_fan hfan).mem_toFinset.mp hd
  rw [hypermapOfFan_faceMap_eq (FAN_shift hfan) (by rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd), hypermapOfFan_faceMap_eq hfan hd]
  simp only [fFanPair, shiftPair, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd, shiftPt, Equiv.subRight_apply]
  congr 1; rw [← inverse_sigma_fan_eq_inverse1 (FAN_shift hfan) (pair_mem_shiftE.mpr h21), ← inverse_sigma_fan_eq_inverse1 hfan h21]
  exact inverse1SigmaFan_shift hfan h21
private lemma orbitMap_conj {α : Type*} {D : Finset α} {f g : Equiv.Perm α}
    (hf : PermutesOn f D) (e : α ≃ α) (hconj : ∀ a ∈ D, g (e a) = e (f a)) {a : α} (ha : a ∈ D) :
    orbitMap g (e a) = e '' orbitMap f a := by
  have hpow : ∀ n : ℕ, (g ^ n) (e a) = e ((f ^ n) a) := fun n => by
    induction n with | zero => simp | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; exact hconj _ (hf.pow_apply_mem k ha)
  ext y; exact ⟨fun ⟨n, h⟩ => ⟨(f ^ n) a, ⟨n, rfl⟩, h ▸ (hpow n).symm⟩, fun ⟨_, ⟨n, h1⟩, h2⟩ => ⟨n, h2 ▸ h1 ▸ hpow n⟩⟩
private lemma setOfOrbits_conj {α : Type*} [DecidableEq α] {D D' : Finset α}
    {f g : Equiv.Perm α} (hf : PermutesOn f D) (e : α ≃ α) (hD : D' = D.image e) (hconj : ∀ a ∈ D, g (e a) = e (f a)) :
    setOfOrbits D' g = (fun s => e '' s) '' setOfOrbits D f := by
  ext s; simp only [setOfOrbits, Set.mem_image, hD, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, h1⟩, h2⟩ => ⟨orbitMap f a, ⟨a, ha, rfl⟩, h2 ▸ h1 ▸ (orbitMap_conj hf e hconj ha).symm⟩,
    fun ⟨_, ⟨a, ha, h1⟩, h2⟩ => ⟨e a, ⟨a, ha, rfl⟩, h2 ▸ h1 ▸ orbitMap_conj hf e hconj ha⟩⟩
private lemma hypermap_shift_faceSet (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).faceSet = (fun f => (shiftPair x) '' f) '' (hypermapOfFan x V E hfan).faceSet :=
  setOfOrbits_conj (hypermapOfFan x V E hfan).faceMap_permutes (shiftPair x) (hypermap_shift_darts hfan) (fun _ hd => hypermap_shift_faceMap hfan hd)
private lemma hypermap_shift_nodeSet (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).nodeSet = (fun f => (shiftPair x) '' f) '' (hypermapOfFan x V E hfan).nodeSet :=
  setOfOrbits_conj (hypermapOfFan x V E hfan).nodeMap_permutes (shiftPair x) (hypermap_shift_darts hfan) (fun _ hd => hypermap_shift_nodeMap hfan hd)
private lemma hypermap_shift_edgeSet (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).edgeSet = (fun f => (shiftPair x) '' f) '' (hypermapOfFan x V E hfan).edgeSet :=
  setOfOrbits_conj (hypermapOfFan x V E hfan).edgeMap_permutes (shiftPair x) (hypermap_shift_darts hfan) (fun _ hd => hypermap_shift_edgeMap hfan hd)
private lemma faceSet_shift_mem (hfan : FAN x V E) {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan x V E hfan).faceSet) :
    (shiftPair x) '' f ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).faceSet := by
  rw [hypermap_shift_faceSet hfan]; exact ⟨f, hf, rfl⟩

private lemma hypermap_shift_setOfComponents (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).setOfComponents =
      (fun s => (shiftPair x) '' s) '' (hypermapOfFan x V E hfan).setOfComponents := by
  set H := hypermapOfFan x V E hfan; set H0 := hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)
  have hpush : ∀ {H1 H2 : Hypermap (V3 × V3)} (e : V3 × V3 → V3 × V3),
      (∀ u ∈ H1.darts, ∀ v, H1.goOneStep u v → v ∈ H1.darts ∧ H2.goOneStep (e u) (e v)) →
      ∀ a ∈ H1.darts, e '' H1.combComponent a ⊆ H2.combComponent (e a) := by
    rintro H1 H2 e he a ha _ ⟨y, ⟨p, n, hp0, hpn, hpath⟩, rfl⟩
    have hfwd : ∀ k ≤ n, p k ∈ H1.darts ∧ H2.isPath (fun i => e (p i)) k := fun k hk => by
      induction k with
      | zero => exact ⟨hp0.symm ▸ ha, True.intro⟩
      | succ m ih =>
        obtain ⟨hpm, hpm_p⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨hpm1, hst⟩ := he (p m) hpm (p (m + 1)) (H1.goOneStep_of_isPath hpath hk)
        exact ⟨hpm1, (H2.isPath_succ _ m).mpr ⟨hpm_p, hst⟩⟩
    exact ⟨fun i => e (p i), n, congrArg e hp0, congrArg e hpn, (hfwd n le_rfl).2⟩
  have hgo : ∀ u ∈ H.darts, ∀ v, H.goOneStep u v → v ∈ H.darts ∧ H0.goOneStep (shiftPair x u) (shiftPair x v) := by
    intro u hu v hstep; rcases hstep with rfl | rfl | rfl
    · exact ⟨H.edgeMap_permutes.apply_mem hu, Or.inl (hypermap_shift_edgeMap hfan hu).symm⟩
    · exact ⟨H.nodeMap_permutes.apply_mem hu, Or.inr (Or.inl (hypermap_shift_nodeMap hfan hu).symm)⟩
    · exact ⟨H.faceMap_permutes.apply_mem hu, Or.inr (Or.inr (hypermap_shift_faceMap hfan hu).symm)⟩
  have hgo_inv : ∀ u' ∈ H0.darts, ∀ v', H0.goOneStep u' v' → v' ∈ H0.darts ∧ H.goOneStep ((shiftPair x).symm u') ((shiftPair x).symm v') := by
    intro u' hu' v' hstep
    have hd_img : ∀ {w}, w ∈ H.darts → shiftPair x w ∈ H0.darts := fun hw => by
      rw [show H0.darts = H.darts.image (shiftPair x) from hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hw
    rw [show H0.darts = H.darts.image (shiftPair x) from hypermap_shift_darts hfan, Finset.mem_image] at hu'
    obtain ⟨u, hu, rfl⟩ := hu'; rw [Equiv.symm_apply_apply]
    rcases hstep with rfl | rfl | rfl
    · rw [hypermap_shift_edgeMap hfan hu, Equiv.symm_apply_apply]; exact ⟨hd_img (H.edgeMap_permutes.apply_mem hu), Or.inl rfl⟩
    · rw [hypermap_shift_nodeMap hfan hu, Equiv.symm_apply_apply]; exact ⟨hd_img (H.nodeMap_permutes.apply_mem hu), Or.inr (Or.inl rfl)⟩
    · rw [hypermap_shift_faceMap hfan hu, Equiv.symm_apply_apply]; exact ⟨hd_img (H.faceMap_permutes.apply_mem hu), Or.inr (Or.inr rfl)⟩
  have hrel : ∀ a ∈ H.darts, H0.combComponent (shiftPair x a) = (shiftPair x) '' H.combComponent a := fun a ha => by
    have ha0 : shiftPair x a ∈ H0.darts := by rw [show H0.darts = _ from hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ ha
    refine Set.Subset.antisymm (fun y hy => ?_) (hpush (shiftPair x) hgo a ha)
    have hmem := hpush (shiftPair x).symm hgo_inv (shiftPair x a) ha0 ⟨y, hy, rfl⟩
    rw [Equiv.symm_apply_apply] at hmem; exact ⟨(shiftPair x).symm y, hmem, Equiv.apply_symm_apply _ _⟩
  ext s; simp only [Hypermap.setOfComponents, Hypermap.setPartComponents, Set.mem_image]; constructor
  · rintro ⟨a0, ha0, rfl⟩
    rw [show H0.darts = H.darts.image (shiftPair x) from hypermap_shift_darts hfan, Finset.mem_image] at ha0
    obtain ⟨a, ha, rfl⟩ := ha0; exact ⟨H.combComponent a, ⟨a, ha, rfl⟩, (hrel a ha).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨shiftPair x a, by rw [show H0.darts = H.darts.image (shiftPair x) from hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ ha, hrel a ha⟩

private lemma sol_shift {U : Set V3} : sol 0 ((· - x) '' U) = sol x U := by
  have hball : ∀ r : ℝ, ((· - x) '' U) ∩ Metric.ball (0 : V3) r = (· - x) '' (U ∩ Metric.ball x r) := fun r => by
    ext y; simp only [Set.mem_inter_iff, shift_image_eq_preimage, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right]
  have hrad : ∀ r : ℝ, radialNorm r 0 (((· - x) '' U) ∩ Metric.ball 0 r) ↔ radialNorm r x (U ∩ Metric.ball x r) := fun r => by
    rw [hball r, shift_image_eq_preimage]; unfold radialNorm
    exact ⟨fun ⟨_, hcl⟩ => ⟨Set.inter_subset_right, fun u hu t ht htn => by simpa [zero_add, add_comm] using hcl u (by simpa [zero_add, add_comm] using hu) t ht htn⟩,
      fun ⟨_, hcl⟩ => ⟨fun _ hz => by simpa [Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right] using hz.2,
        fun u hu t ht htn => by simpa [zero_add, add_comm] using hcl u (by simpa [zero_add, add_comm] using hu) t ht htn⟩⟩
  have hmeas : ∀ r : ℝ, MeasurableSet (((· - x) '' U) ∩ Metric.ball 0 r) ↔ MeasurableSet (U ∩ Metric.ball x r) := fun r => by
    rw [hball r, shift_image_eq_preimage]
    exact ⟨fun h => by
        have h' := (measurable_id.sub (measurable_const (a := x))) h
        rwa [show ((id : V3 → V3) - fun _ => x) ⁻¹' ((· + x) ⁻¹' (U ∩ Metric.ball x r)) = U ∩ Metric.ball x r by ext z; simp [Metric.mem_ball, dist_eq_norm]] at h',
      fun h => (measurable_id.add (measurable_const (a := x))) h⟩
  have hvol : ∀ r : ℝ, volume.real (((· - x) '' U) ∩ Metric.ball 0 r) = volume.real (U ∩ Metric.ball x r) := fun r => by
    rw [hball r, show (· - x) '' (U ∩ Metric.ball x r) = (fun z : V3 => (-x) + z) '' (U ∩ Metric.ball x r) by ext z; simp [sub_eq_add_neg, add_comm], volume_real_add_left]
  unfold sol
  have hex := exists_congr fun r => and_congr_right fun (_ : 0 < r) => and_congr (hmeas r) (hrad r)
  by_cases h1 : ∃ r, 0 < r ∧ MeasurableSet (U ∩ Metric.ball x r) ∧ radialNorm r x (U ∩ Metric.ball x r)
  · have h0 := hex.mpr h1; simp only [h0, h1, ↓reduceDIte]
    set r0 := Classical.choose h0; obtain ⟨hr0, hm0, hrad0⟩ := Classical.choose_spec h0
    set r1 := Classical.choose h1; obtain ⟨hr1, hm1, hrad1⟩ := Classical.choose_spec h1
    have heq1 := sol_spec (x := x) (C := U) (r := r0) hr0 ((hmeas r0).mp hm0) ((hrad r0).mp hrad0)
    have heq2 := sol_spec (x := x) (C := U) (r := r1) hr1 hm1 hrad1
    unfold sol at heq1 heq2; simp only [h1, ↓reduceDIte] at heq1 heq2; rw [hvol r0]; linarith
  · simp only [mt hex.mp h1, h1, ↓reduceDIte]

end PrivateHelpers

/-! ## 4. General `x : V3` Exported Theorems (Exact Legacy Signatures) -/

/-- `DARTSET_LEADS_INTO_FAN` (`PlanarityComponent.lean:381`). -/
theorem DARTSET_LEADS_INTO_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    {ds : Set (V3 × V3)} (hfan : FAN x V E)
    (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard) (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    ∀ y ∈ ds, dartsetLeadsIntoFan x V E ds = dartLeadsInto x V E y.1 y.2 := by
  have hspec0 := (dartsetLeadsIntoFan_zero_eq_faceCone (FAN_shift hfan) (card_shift x hcard)
    (fan80_shift hfan hfan80) (faceSet_shift_mem hfan hds)).2
  have hex : ∃ s : Set V3, ∀ y ∈ ds, s = dartLeadsInto x V E y.1 y.2 :=
    ⟨(· + x) '' dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds), fun y hy => by
      have h1 : dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds) =
          dartLeadsInto 0 (shiftV x V) (shiftE x E) (y.1 - x) (y.2 - x) := hspec0 (shiftPair x y) ⟨y, hy, rfl⟩
      rw [h1, dartLeadsInto_shift hfan (dart1_of_mem_face hfan hds hy)]; ext z; simp [Set.image_image]⟩
  exact Classical.epsilon_spec hex

private lemma dartsetLeadsIntoFan_shift {x : V3} {V : Set V3} {E : Set (Set V3)} {ds : Set (V3 × V3)}
    (hfan : FAN x V E) (hcard : ∀ z ∈ V, 1 < (setOfEdge z V E).ncard) (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds) = (· - x) '' dartsetLeadsIntoFan x V E ds := by
  obtain ⟨y0, hy0⟩ := face_nonempty hfan hds
  rw [DARTSET_LEADS_INTO_FAN hfan hcard hfan80 hds y0 hy0,
    (dartsetLeadsIntoFan_zero_eq_faceCone (FAN_shift hfan) (card_shift x hcard)
      (fan80_shift hfan hfan80) (faceSet_shift_mem hfan hds)).2 (shiftPair x y0) ⟨y0, hy0, rfl⟩]
  exact dartLeadsInto_shift hfan (dart1_of_mem_face hfan hds hy0)

/-- `dartset_leads_into_is_topological_component_yfan` (`PlanarityComponent.lean`). -/
theorem dartset_leads_into_is_topological_component_yfan {x : V3} {V : Set V3} {E : Set (Set V3)}
    {ds : Set (V3 × V3)} (hfan : FAN x V E)
    (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard) (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    dartsetLeadsIntoFan x V E ds ∈ topologicalComponentYfan x V E := by
  have hds0 := faceSet_shift_mem hfan hds
  have hmem0 : dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds) ∈
      topologicalComponentYfan 0 (shiftV x V) (shiftE x E) := by
    rw [(dartsetLeadsIntoFan_zero_eq_faceCone (FAN_shift hfan) (card_shift x hcard) (fan80_shift hfan hfan80) hds0).1]
    exact ((faceCone_bijection_components (FAN_shift hfan) (card_shift x hcard) (fan80_shift hfan hfan80)).1 _ hds0).1
  rw [dartsetLeadsIntoFan_shift hfan hcard hfan80 hds, topologicalComponentYfan_shift] at hmem0
  exact (Set.image_injective.mpr (shiftPt x).injective).mem_set_image.mp hmem0

/-- `dartset_leads_into_subset_yfan` (`PlanarityComponent.lean`). -/
theorem dartset_leads_into_subset_yfan {x : V3} {V : Set V3} {E : Set (Set V3)} {ds : Set (V3 × V3)}
    (hfan : FAN x V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard) (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    dartsetLeadsIntoFan x V E ds ⊆ yfan x V E :=
  topological_component_subset_yfan (dartset_leads_into_is_topological_component_yfan hfan hcard hfan80 hds)

/-- `PIIJBJK` (`ConformingAuto21.lean:828`): `FAN ∧ deg > 1 ∧ fan80 → conformingFan`. -/
theorem PIIJBJK (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E) :
    FAN x V E ∧ (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧ fan80 x V E →
      conformingFan x V E hfan := by
  rintro ⟨_, hcard, h80⟩
  obtain ⟨_, _, hbij0, hhs0, hsol0, hdiag0⟩ :=
    conformingFan_zero_of_fan80 (FAN_shift hfan) (card_shift x hcard) (fan80_shift hfan h80)
  have hinj_set : Function.Injective (fun s : Set V3 => (· - x) '' s) := Set.image_injective.mpr (shiftPt x).injective
  have hinj_pairset : Function.Injective (fun f : Set (V3 × V3) => (shiftPair x) '' f) := Set.image_injective.mpr (shiftPair x).injective
  have hf1_eq : ∀ d ∈ dart1OfFan V E, f1Fan 0 (shiftV x V) (shiftE x E) (shiftPair x d) = shiftPair x (f1Fan x V E d) := fun d hd =>
    Prod.ext rfl (inverse1SigmaFan_shift hfan (Set.pair_comm d.1 d.2 ▸ hd))
  refine ⟨hcard, h80, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs0 : (· - x) '' s ∈ topologicalComponentYfan 0 (shiftV x V) (shiftE x E) := by rw [topologicalComponentYfan_shift]; exact ⟨s, hs, rfl⟩
    obtain ⟨f0, ⟨hf0, hseq0⟩, huniq0⟩ := hbij0 _ hs0
    rw [hypermap_shift_faceSet hfan] at hf0; obtain ⟨f, hf, rfl⟩ := hf0
    exact ⟨f, ⟨hf, hinj_set (hseq0.trans (dartsetLeadsIntoFan_shift hfan hcard h80 hf))⟩,
      fun f' ⟨hf', hs'⟩ => hinj_pairset <| huniq0 _ ⟨faceSet_shift_mem hfan hf', by rw [dartsetLeadsIntoFan_shift hfan hcard h80 hf', hs']⟩⟩
  · intro f hf; apply hinj_set; dsimp only
    rw [← dartsetLeadsIntoFan_shift hfan hcard h80 hf, hhs0 _ (faceSet_shift_mem hfan hf), shift_image_eq_preimage]
    have haff : ∀ y ∈ f, affGt ({(0 : V3), (shiftPair x y).1, (shiftPair x y).2} : Set V3)
        {(f1Fan 0 (shiftV x V) (shiftE x E) (shiftPair x y)).2} = (· + x) ⁻¹' affGt ({x, y.1, y.2} : Set V3) {(f1Fan x V E y).2} :=
      fun y hy => by
        rw [show ({(0 : V3), (shiftPair x y).1, (shiftPair x y).2} : Set V3) = (· - x) '' {x, y.1, y.2} by ext z; simp [shiftPair, shiftPt],
          show ({(f1Fan 0 (shiftV x V) (shiftE x E) (shiftPair x y)).2} : Set V3) = (· - x) '' {(f1Fan x V E y).2} by
            rw [hf1_eq y (dart1_of_mem_face hfan hf hy)]; simp [shiftPair, shiftPt],
          affGt_shift_image, shift_image_eq_preimage]
    ext p; simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun hp y hy => by have h := hp (shiftPair x y) ⟨y, hy, rfl⟩; rwa [haff y hy] at h,
      fun hp _ ⟨y, hy, h⟩ => h ▸ by rw [haff y hy]; exact hp y hy⟩
  · intro f hf; dsimp only
    obtain ⟨hmeas0, hrad0, hsol_eq0⟩ := hsol0 _ (faceSet_shift_mem hfan hf)
    rw [dartsetLeadsIntoFan_shift hfan hcard h80 hf] at hmeas0 hrad0 hsol_eq0
    refine ⟨fun r => by
        have hball : Metric.ball x r ∩ dartsetLeadsIntoFan x V E f =
            (· - x) ⁻¹' (Metric.ball (0 : V3) r ∩ ((· - x) '' dartsetLeadsIntoFan x V E f)) := by
          ext z; simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero, shift_image_eq_preimage, sub_add_cancel]
        rw [hball]; exact (measurable_id.sub (measurable_const (a := x))) (hmeas0 r),
      ?_, ?_⟩
    · obtain ⟨r, hr, _, hcl⟩ := hrad0
      refine ⟨r, hr, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
      obtain ⟨hz, hzb⟩ := hcl u ⟨⟨x + u, hu.1, by simp⟩, by simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hu.2⟩ t ht htn
      rw [shift_image_eq_preimage] at hz
      exact ⟨by simpa [zero_add, add_comm] using hz, by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa [Metric.mem_ball, dist_eq_norm] using hzb⟩
    · rw [← sol_shift, hsol_eq0]; congr 1
      rw [finsum_mem_image_inj (face_finite hfan hf) (shiftPair x).injective.injOn]
      exact finsum_mem_congr rfl fun y hy => by
        change azimFan 0 (shiftV x V) (shiftE x E) (y.1 - x) (y.2 - x) - Real.pi = azimFan x V E y.1 y.2 - Real.pi
        rw [azimFan_shift hfan (dart1_of_mem_face hfan hf hy)]
  · intro f hf y hy z hz hyz
    obtain ⟨hnc0, hcase0⟩ := hdiag0 _ (faceSet_shift_mem hfan hf) (shiftPair x y) ⟨y, hy, rfl⟩
      (shiftPair x z) ⟨z, hz, rfl⟩ (fun h => hyz ((shiftPair x).injective h))
    refine ⟨fun h => hnc0 (collinear3_shift_iff.mpr h), ?_⟩
    rcases hcase0 with h1 | h2 | h3
    · rw [hf1_eq z (dart1_of_mem_face hfan hf hz)] at h1; exact Or.inl ((shiftPair x).injective h1)
    · rw [hf1_eq y (dart1_of_mem_face hfan hf hy)] at h2; exact Or.inr (Or.inl ((shiftPair x).injective h2))
    · right; right; rw [dartsetLeadsIntoFan_shift hfan hcard h80 hf] at h3
      intro p hp
      rw [show ({(0 : V3)} : Set V3) = (· - x) '' {x} by simp,
        show ({(shiftPair x y).1, (shiftPair x z).1} : Set V3) = (· - x) '' {y.1, z.1} by ext q; simp [shiftPair, shiftPt],
        affGt_shift_image] at h3
      exact (shiftPt x).injective.mem_set_image.mp (h3 ⟨p, hp, rfl⟩)

/-- `SRPRNPL` (`ConformingAuto1.lean:504`): conforming fan hypermap is simple. -/
theorem SRPRNPL {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) :
    (hypermapOfFan x V E hfan).Simple := by
  have hsimp0 := simple_hypermapOfFan (FAN_shift hfan) (card_shift x hconf.1) (fan80_shift hfan hconf.2.1)
  intro d hd
  have h0 := hsimp0 (shiftPair x d) (by rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd)
  have hnode0 : (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).node (shiftPair x d) =
      (shiftPair x) '' (hypermapOfFan x V E hfan).node d :=
    orbitMap_conj (hypermapOfFan x V E hfan).nodeMap_permutes (shiftPair x) (fun _ ha => hypermap_shift_nodeMap hfan ha) hd
  have hface0 : (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).face (shiftPair x d) =
      (shiftPair x) '' (hypermapOfFan x V E hfan).face d :=
    orbitMap_conj (hypermapOfFan x V E hfan).faceMap_permutes (shiftPair x) (fun _ ha => hypermap_shift_faceMap hfan ha) hd
  rw [hnode0, hface0, ← Set.image_inter (shiftPair x).injective, show ({shiftPair x d} : Set (V3 × V3)) = (shiftPair x) '' {d} by simp] at h0
  exact Set.image_injective.mpr (shiftPair x).injective h0

/-- `WGVWSKE` (`ConformingAuto23.lean:1628`): conforming fan hypermap is connected. -/
theorem WGVWSKE (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E)
    (hconf : conformingFan x V E hfan) : (hypermapOfFan x V E hfan).Connected := by
  have hconn0 := numberOfComponents_hypermapOfFan_eq_one (FAN_shift hfan) (card_shift x hconf.1) (fan80_shift hfan hconf.2.1)
  unfold Hypermap.Connected Hypermap.numberOfComponents at hconn0 ⊢
  rwa [hypermap_shift_setOfComponents hfan, Set.ncard_image_of_injective _ (Set.image_injective.mpr (shiftPair x).injective)] at hconn0

/-- `GGRLKHP` (`ConformingAuto23.lean:1796`): conforming fan hypermap is planar. -/
theorem GGRLKHP (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E)
    (hconf : conformingFan x V E hfan) : (hypermapOfFan x V E hfan).Planar := by
  have heul0 := euler_comb_hypermapOfFan (FAN_shift hfan) (card_shift x hconf.1) (fan80_shift hfan hconf.2.1)
  have hinj := Set.image_injective.mpr (shiftPair x).injective
  unfold Hypermap.Planar; rw [WGVWSKE x V E hfan hconf, mul_one]
  dsimp only [Hypermap.numberOfNodes, Hypermap.numberOfEdges, Hypermap.numberOfFaces] at heul0 ⊢
  rwa [hypermap_shift_nodeSet hfan, hypermap_shift_edgeSet hfan, hypermap_shift_faceSet hfan, hypermap_shift_darts hfan,
    Set.ncard_image_of_injective _ hinj, Set.ncard_image_of_injective _ hinj, Set.ncard_image_of_injective _ hinj,
    Finset.card_image_of_injective _ (shiftPair x).injective] at heul0

/-- `SUM_SOL_IN_FACE_SET_EQ_4PI` (`ConformingAuto6.lean:663`). -/
theorem SUM_SOL_IN_FACE_SET_EQ_4PI {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) :
    (∑ᶠ f ∈ (hypermapOfFan x V E hfan).faceSet, sol x (dartsetLeadsIntoFan x V E f)) = 4 * Real.pi := by
  have hsum0 := sum_sol_faceCone_eq_four_pi (FAN_shift hfan) (card_shift x hconf.1) (fan80_shift hfan hconf.2.1)
  rw [hypermap_shift_faceSet hfan, finsum_mem_image_inj (hypermapOfFan x V E hfan).faceSet_finite
    (Set.image_injective.mpr (shiftPair x).injective).injOn] at hsum0
  rw [← hsum0]
  exact finsum_mem_congr rfl fun f hf => by
    rw [← sol_shift, ← dartsetLeadsIntoFan_shift hfan hconf.1 hconf.2.1 hf,
      (dartsetLeadsIntoFan_zero_eq_faceCone (FAN_shift hfan) (card_shift x hconf.1)
        (fan80_shift hfan hconf.2.1) (faceSet_shift_mem hfan hf)).1]

/-- `SUM_SOL_IN_TOPOLOGICAL_COMPONENET_EQ_IN_FACE_SET` (`ConformingAuto5.lean:54`). -/
theorem SUM_SOL_IN_TOPOLOGICAL_COMPONENET_EQ_IN_FACE_SET {x : V3} {V : Set V3}
    {E : Set (Set V3)} (hfan : FAN x V E) (hconf : conformingFan x V E hfan) :
    (∑ᶠ f ∈ topologicalComponentYfan x V E, sol x f) =
      ∑ᶠ f ∈ (hypermapOfFan x V E hfan).faceSet, sol x (dartsetLeadsIntoFan x V E f) := by
  have himg : topologicalComponentYfan x V E = (fun f => dartsetLeadsIntoFan x V E f) '' (hypermapOfFan x V E hfan).faceSet := by
    ext s; exact ⟨fun hs => let ⟨f, ⟨hf, h⟩, _⟩ := hconf.2.2.1 s hs; ⟨f, hf, h.symm⟩,
      fun ⟨f, hf, h⟩ => h ▸ dartset_leads_into_is_topological_component_yfan hfan hconf.1 hconf.2.1 hf⟩
  have hinj : Set.InjOn (fun f => dartsetLeadsIntoFan x V E f) (hypermapOfFan x V E hfan).faceSet := fun f1 hf1 f2 hf2 heq => by
    obtain ⟨_, _, huniq⟩ := hconf.2.2.1 _ (dartset_leads_into_is_topological_component_yfan hfan hconf.1 hconf.2.1 hf1)
    exact (huniq f1 ⟨hf1, rfl⟩).trans (huniq f2 ⟨hf2, heq⟩).symm
  rw [himg, finsum_mem_image_inj (hypermapOfFan x V E hfan).faceSet_finite hinj]

/-- `SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN` (`ConformingAuto7.lean:409`). -/
theorem SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN {x : V3} {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan : FAN x V E) (hf : f ∈ (hypermapOfFan x V E hfan).nodeSet)
    (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    (∑ᶠ y ∈ f, azimFan x V E y.1 y.2) = 2 * Real.pi := by
  obtain ⟨d0, hd0, rfl⟩ := hf
  have hsum0 := (node_orbit_full_and_sum_azim_two_pi (FAN_shift hfan) (card_shift x hcard)
    (by rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd0)).2
  rw [show (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).node (shiftPair x d0) =
      (shiftPair x) '' (hypermapOfFan x V E hfan).node d0 from
        orbitMap_conj (hypermapOfFan x V E hfan).nodeMap_permutes (shiftPair x) (fun _ ha => hypermap_shift_nodeMap hfan ha) hd0,
    finsum_mem_image_inj (Hypermap.node_finite (hypermapOfFan x V E hfan) d0) (shiftPair x).injective.injOn] at hsum0
  rw [← hsum0]
  exact finsum_mem_congr rfl fun _ ⟨n, hy⟩ => hy ▸
    (azimFan_shift hfan ((finite_dart1_fan hfan).mem_toFinset.mp ((hypermapOfFan x V E hfan).nodeMap_permutes.pow_apply_mem n hd0))).symm

/-- `DARTSET_LEADS_INTO_SUBSET_WDART_FAN` (`ConformingAuto1.lean:299`). -/
theorem DARTSET_LEADS_INTO_SUBSET_WDART_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    {ds : Set (V3 × V3)} {y : V3 × V3} (hfan : FAN x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) (hy : y ∈ ds) (hconf : conformingFan x V E hfan) :
    dartsetLeadsIntoFan x V E ds ⊆ wDartFan x V E (x, y.1, y.2, sigmaFan x V E y.1 y.2) := by
  have hfan0 := FAN_shift hfan; have hcard0 := card_shift x hconf.1; have h80_0 := fan80_shift hfan hconf.2.1
  have hds0 := faceSet_shift_mem hfan hds; have hy1 := dart1_of_mem_face hfan hds hy
  have hcv := hconf.1 y.1 (fan_mem_of_edge hfan hy1).1
  set v0 := y.1 - x; set w0 := y.2 - x; set z0 := sigmaFan 0 (shiftV x V) (shiftE x E) v0 w0
  have hv0w0 : {v0, w0} ∈ shiftE x E := pair_mem_shiftE.mpr hy1
  have hcv0 : 1 < (setOfEdge v0 (shiftV x V) (shiftE x E)).ncard := by rw [ncard_setOfEdge_shift]; exact hcv
  have hv0z0 : {v0, z0} ∈ shiftE x E := (properties_of_setOfEdge_fan 0 (shiftV x V) (shiftE x E) v0 z0 hfan0).mpr
    (SIGMA_FAN (fun he => by rw [he, Set.ncard_singleton] at hcv0; omega) hfan0
      ((properties_of_setOfEdge_fan 0 (shiftV x V) (shiftE x E) v0 w0 hfan0).mp hv0w0)).1
  have hprev_mem : (z0, v0) ∈ (shiftPair x) '' ds := by
    have hz0v0 : {z0, v0} ∈ shiftE x E := Set.pair_comm v0 z0 ▸ hv0z0
    set H0 := hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0
    have hfmap : H0.faceMap (z0, v0) = (v0, w0) := by
      rw [hypermapOfFan_faceMap_apply hfan0 ((finite_dart1_fan hfan0).mem_toFinset.mpr hz0v0)]
      exact Prod.ext rfl (by dsimp only [fFanPair]; rw [← inverse_sigma_fan_eq_inverse1 hfan0 hv0z0]; exact (INVERSE1_SIGMA_FAN hfan0).2.2 w0 hv0w0)
    obtain ⟨d0, _, hds0_eq⟩ := hds0
    have hvw_f0 : (v0, w0) ∈ H0.face d0 := by change (v0, w0) ∈ orbitMap H0.faceMap d0; rw [hds0_eq]; exact ⟨y, hy, rfl⟩
    have heq : H0.face d0 = H0.face (z0, v0) :=
      (Hypermap.face_eq_of_mem H0 hvw_f0).trans (Hypermap.face_eq_of_mem H0 ⟨1, by simpa using hfmap⟩).symm
    rw [← hds0_eq]; change (z0, v0) ∈ H0.face d0; rw [heq]; exact ⟨0, by simp⟩
  intro p hp
  have hp0 : p - x ∈ faceCone ((shiftPair x) '' ds) := by
    rw [← (dartsetLeadsIntoFan_zero_eq_faceCone hfan0 hcard0 h80_0 hds0).1, dartsetLeadsIntoFan_shift hfan hconf.1 hconf.2.1 hds]
    exact ⟨p, hp, rfl⟩
  simp only [faceCone, Set.mem_iInter] at hp0
  have hp_w0 : p - x ∈ wedge 0 v0 w0 z0 := by
    rw [wedge_eq_inter_halfSpaces (hfan0.2.2.2.2.1 _ hv0w0) (hfan0.2.2.2.2.1 _ hv0z0) (h80_0 v0 w0 hv0w0).1 (h80_0 v0 w0 hv0w0).2]
    exact ⟨hp0 (v0, w0) ⟨y, hy, rfl⟩, hp0 (z0, v0) hprev_mem⟩
  unfold wDartFan; simp only [gt_iff_lt, hcv, ↓reduceIte, wedge]
  exact ⟨fun hcol => hp_w0.1 (collinear3_shift_iff.mpr hcol),
    by rw [azim_sub_self x y.1 y.2 p]; exact hp_w0.2.1,
    by rw [azim_sub_self x y.1 y.2 p, azim_sub_self x y.1 y.2 (sigmaFan x V E y.1 y.2), ← sigmaFan_shift hfan hy1]; exact hp_w0.2.2⟩

/-- `aff_gt_1_3_subset_dart_leads_into_fan` (`PlanarityAuto12.lean:270`). -/
theorem aff_gt_1_3_subset_dart_leads_into_fan (x : V3) (V : Set V3) (E : Set (Set V3))
    (v u w : V3) (hfan : FAN x V E) (hvu : {v, u} ∈ E) (huw : {u, w} ∈ E)
    (hsigma : sigmaFan x V E u w = v) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E) :
    affGt ({x} : Set V3) ({v, u, w} : Set V3) ⊆ dartLeadsInto x V E u w := by
  have hfan0 := FAN_shift hfan; have hcard0 := card_shift x hcard; have h80_0 := fan80_shift hfan hfan80
  set v0 := v - x; set u0 := u - x; set w0 := w - x
  have hv0u0 : {v0, u0} ∈ shiftE x E := pair_mem_shiftE.mpr hvu; have hu0w0 : {u0, w0} ∈ shiftE x E := pair_mem_shiftE.mpr huw
  have hσ0 : sigmaFan 0 (shiftV x V) (shiftE x E) u0 w0 = v0 := by rw [sigmaFan_shift hfan huw, hsigma]
  set H0 := hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0
  have hd1H : (v0, u0) ∈ H0.darts := (finite_dart1_fan hfan0).mem_toFinset.mpr hv0u0
  set f := H0.face (v0, u0); have hf : f ∈ H0.faceSet := ⟨(v0, u0), hd1H, rfl⟩
  have hvu_mem : (v0, u0) ∈ f := ⟨0, by simp⟩
  have huw_mem : (u0, w0) ∈ f := ⟨1, by
    rw [pow_one, hypermapOfFan_faceMap_eq hfan0 hd1H]
    exact Prod.ext rfl (by dsimp only [fFanPair]; rw [← inverse_sigma_fan_eq_inverse1 hfan0 (Set.pair_comm v0 u0 ▸ hv0u0), ← hσ0]; exact (INVERSE1_SIGMA_FAN hfan0).2.2 w0 hu0w0)⟩
  have hw_mem : (w0, inverse1SigmaFan 0 (shiftV x V) (shiftE x E) w0 u0) ∈ f := by
    obtain ⟨n, hn⟩ := huw_mem; exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hn, ← f1Fan_eq_faceMap hfan0 (d := (u0, w0)) hu0w0]; rfl⟩
  have hvw_ne : v0 ≠ w0 := fun heq => by have h0 := (h80_0 u0 w0 hu0w0).1; rw [hσ0, heq, azim_self] at h0; linarith
  have hvu_ne := edge_ne_of_fan hfan0 hv0u0; have huw_ne := edge_ne_of_fan hfan0 hu0w0
  intro p hp
  have hp0 : p - x ∈ affGt ({(0 : V3)} : Set V3) {v0, u0, w0} := by
    rw [show ({(0 : V3)} : Set V3) = (· - x) '' {x} by simp, show ({v0, u0, w0} : Set V3) = (· - x) '' {v, u, w} by ext z; simp [v0, u0, w0],
      affGt_shift_image]; exact ⟨p, hp, rfl⟩
  have hdis0 : Disjoint ({(0 : V3)} : Set V3) {v0, u0, w0} := Set.disjoint_singleton_left.mpr <| by
    rintro (h | h | h)
    · exact hfan0.2.2.2.1 (h.symm ▸ (fan_mem_of_edge hfan0 hv0u0).1)
    · exact hfan0.2.2.2.1 (h.symm ▸ (fan_mem_of_edge hfan0 hu0w0).1)
    · exact hfan0.2.2.2.1 (h.symm ▸ (fan_mem_of_edge hfan0 hu0w0).2)
  rw [AFF_GT_1_3 0 v0 u0 w0 hdis0] at hp0; obtain ⟨_, t2, t3, t4, ht2, ht3, ht4, _, hpeq⟩ := hp0; simp only [smul_zero, zero_add] at hpeq
  have hp_cone : p - x ∈ faceCone f := by
    simp only [faceCone, Set.mem_iInter]; intro d hd
    change 0 < dotV (crossV d.1 d.2) (p - x); rw [hpeq, dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_smul_right]
    have hge : ∀ q ∈ f, 0 ≤ dotV (crossV d.1 d.2) q.1 := fun q hq => by
      by_cases h1 : q.1 = d.1; · rw [h1, crossV_dot_self_left]
      by_cases h2 : q.1 = d.2; · rw [h2, crossV_dot_self_right]
      exact (face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd hq h1 h2).le
    have hge_v := hge _ hvu_mem; have hge_u := hge _ huw_mem; have hge_w := hge _ hw_mem
    by_cases hv_out : v0 ≠ d.1 ∧ v0 ≠ d.2
    · nlinarith [face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd hvu_mem hv_out.1 hv_out.2]
    by_cases hu_out : u0 ≠ d.1 ∧ u0 ≠ d.2
    · nlinarith [face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd huw_mem hu_out.1 hu_out.2]
    have hw_out : w0 ≠ d.1 ∧ w0 ≠ d.2 := by
      push Not at hv_out hu_out; by_cases hvd1 : v0 = d.1
      · have hud2 := hu_out (hvd1 ▸ hvu_ne.symm); exact ⟨fun h => hvw_ne (hvd1.trans h.symm), fun h => huw_ne (hud2.trans h.symm)⟩
      · have hvd2 := hv_out hvd1
        have hud1 : u0 = d.1 := by by_contra h; exact hvu_ne (hvd2.trans (hu_out h).symm)
        exact ⟨fun h => huw_ne (hud1.trans h.symm), fun h => hvw_ne (hvd2.trans h.symm)⟩
    nlinarith [face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd hw_mem hw_out.1 hw_out.2]
  rw [← ((faceCone_bijection_components hfan0 hcard0 h80_0).1 f hf).2 (u0, w0) huw_mem,
    ← dartLeadsInto_zero_eq_compOfDart hfan0 hcard0 h80_0 hu0w0, dartLeadsInto_shift hfan huw] at hp_cone
  exact (shiftPt x).injective.mem_set_image.mp hp_cone

/-- `PROPERTIES_TRIANGLE_FAN` (`PlanarityAuto14.lean:368`). -/
theorem PROPERTIES_TRIANGLE_FAN {x v u w : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hvu : {v, u} ∈ E) (huw : {u, w} ∈ E)
    (hwv : {w, v} ∈ E) (hsigma : sigmaFan x V E u w = v)
    (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard) (hfan80 : fan80 x V E) :
    sigmaFan x V E v u = w ∧ sigmaFan x V E w v = u := by
  have hconf := PIIJBJK x V E hfan ⟨hfan, hcard, hfan80⟩; set H := hypermapOfFan x V E hfan
  set f := H.face (v, u); have hf : f ∈ H.faceSet := ⟨(v, u), (finite_dart1_fan hfan).mem_toFinset.mpr hvu, rfl⟩
  have hf1_vu : f1Fan x V E (v, u) = (u, w) := Prod.ext rfl (by rw [← hsigma]; exact (INVERSE1_SIGMA_FAN hfan).2.2 w huw)
  have huw_mem : (u, w) ∈ f := ⟨1, by rw [pow_one, ← f1Fan_eq_faceMap hfan hvu, hf1_vu]⟩
  set z := f1Fan x V E (u, w)
  have hz_mem : z ∈ f := by obtain ⟨n, hn⟩ := huw_mem; exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hn, ← f1Fan_eq_faceMap hfan huw]⟩
  have hvw_ne := edge_ne_of_fan hfan (Set.pair_comm w v ▸ hwv)
  obtain ⟨hnc, hdiag⟩ := hconf.2.2.2.2.2 f hf (v, u) ⟨0, by simp⟩ z hz_mem (fun h => hvw_ne (congrArg Prod.fst h))
  rcases hdiag with h1 | h2 | h3
  · have hz2 : inverse1SigmaFan x V E w u = v := (congrArg Prod.fst h1).symm
    have hinv_vw : inverse1SigmaFan x V E v w = u := by simpa [f1Fan, z, hz2] using (congrArg Prod.snd h1).symm
    exact ⟨hinv_vw ▸ (INVERSE1_SIGMA_FAN hfan).2.1 w (Set.pair_comm w v ▸ hwv),
      hz2 ▸ (INVERSE1_SIGMA_FAN hfan).2.1 u (Set.pair_comm u w ▸ huw)⟩
  · rw [hf1_vu] at h2; exact absurd (congrArg Prod.fst h2).symm (edge_ne_of_fan hfan huw)
  · obtain ⟨m, hm⟩ := exists_in_aff_gt hnc
    have hdis : Disjoint ({x} : Set V3) {v, w} := Set.disjoint_singleton_left.mpr fun h =>
      h.elim (fun h => hnc (h ▸ collinear3_of_eq rfl)) (fun h => hnc (h ▸ collinear3_pair_left rfl))
    exact False.elim ((dartset_leads_into_subset_yfan hfan hcard hfan80 hf (h3 hm)).2
      (AFF_GE_SUBSET_XFAN x V E w v hwv (Set.pair_comm v w ▸ aff_gt_subset_aff_ge hdis hm)))

end Kepler.Text
