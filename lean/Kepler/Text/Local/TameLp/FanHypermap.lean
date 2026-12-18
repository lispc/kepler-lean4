module

public import Kepler.Graphs.StaticPeel.HypermapExt
public import Kepler.Text.Fan.Fan
public import Kepler.Graphs.GoodList.GoodListDefs
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Local.LocalFan.Localization
public import Kepler.Text.Fan.AzimBridge
public import Kepler.Text.Local.LpMainEstimate
public import Kepler.Geom.AzimLemmas
public import Kepler.Text.Fan.GaussBonnet.ConformingBridge
public import Kepler.Text.Fan.ContraFan
public import Kepler.Geom.LuneVolume
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Tame Fan Hypermap Primitives, Dart Layer, and `sum_tauVEF_upper_bound`

Foundational bridge between geometric fans and tame hypermap predicates ported
from Flyspeck `tame_defs.hl`, `fan/hypermap_and_fan.hl`, and `formal_lp/hypermap`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan Classical

/-- HOL `hypermap_of_fan (vec 0, V, E)`, specialized at origin `0`. -/
noncomputable def hypermapOfFanTl (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) :
    @Hypermap (V3 × V3) dartDecEq2 :=
  hypermapOfFan 0 V E hfan

section RelabelCongr
variable {V : Set V3} {E : Set (Set V3)} {hfan : FAN 0 V E}
theorem dartsTl_eq : (hypermapOfFanTl V E hfan).darts = (hypermapOfFan 0 V E hfan).darts := rfl
theorem edgeMapTl_eq : (hypermapOfFanTl V E hfan).edgeMap = (hypermapOfFan 0 V E hfan).edgeMap := rfl
theorem nodeMapTl_eq : (hypermapOfFanTl V E hfan).nodeMap = (hypermapOfFan 0 V E hfan).nodeMap := rfl
theorem faceMapTl_eq : (hypermapOfFanTl V E hfan).faceMap = (hypermapOfFan 0 V E hfan).faceMap := rfl
end RelabelCongr

section InstCongr
variable {α : Type*} {i1 i2 : DecidableEq α} {A : @Hypermap α i1} {B : @Hypermap α i2}

theorem isPath_congr_inst (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) (p : ℕ → α) (n : ℕ) :
    @Hypermap.isPath α i1 A p n ↔ @Hypermap.isPath α i2 B p n := by
  induction n with
  | zero => rfl
  | succ k ih => exact and_congr ih (by simp only [Hypermap.goOneStep, he, hn, hf])

theorem combComponent_congr_inst (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) (x : α) :
    @Hypermap.combComponent α i1 A x = @Hypermap.combComponent α i2 B x := by
  ext y; simp only [Hypermap.combComponent, Hypermap.isInComponent, Set.mem_ofPred_eq,
    isPath_congr_inst he hn hf]

theorem setOfComponents_congr_inst (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.setOfComponents α i1 A = @Hypermap.setOfComponents α i2 B := by
  ext S; simp only [Hypermap.setOfComponents, Hypermap.setPartComponents, Set.mem_ofPred_eq,
    hd, combComponent_congr_inst he hn hf]

theorem numberOfNodes_congr_inst (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B) :
    @Hypermap.numberOfNodes α i1 A = @Hypermap.numberOfNodes α i2 B := by
  simp only [Hypermap.numberOfNodes, Hypermap.nodeSet, hd, hn]

theorem numberOfEdges_congr_inst (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B) :
    @Hypermap.numberOfEdges α i1 A = @Hypermap.numberOfEdges α i2 B := by
  simp only [Hypermap.numberOfEdges, Hypermap.edgeSet, hd, he]

theorem numberOfFaces_congr_inst (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.numberOfFaces α i1 A = @Hypermap.numberOfFaces α i2 B := by
  simp only [Hypermap.numberOfFaces, Hypermap.faceSet, hd, hf]

theorem numberOfComponents_congr_inst (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.numberOfComponents α i1 A = @Hypermap.numberOfComponents α i2 B := by
  simp only [Hypermap.numberOfComponents, setOfComponents_congr_inst hd he hn hf]

theorem Planar_congr_inst (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.Planar α i1 A ↔ @Hypermap.Planar α i2 B := by
  simp only [Hypermap.Planar, numberOfNodes_congr_inst hd hn, numberOfEdges_congr_inst hd he,
    numberOfFaces_congr_inst hd hf, hd, numberOfComponents_congr_inst hd he hn hf]

theorem Connected_congr_inst (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.Connected α i1 A ↔ @Hypermap.Connected α i2 B := by
  simp only [Hypermap.Connected, numberOfComponents_congr_inst hd he hn hf]

theorem Simple_congr_inst (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.Simple α i1 A ↔ @Hypermap.Simple α i2 B := by
  have _ := he; simp only [Hypermap.Simple, Hypermap.node, Hypermap.face, hd, hn, hf]

end InstCongr

theorem SimpleTl {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (h : (hypermapOfFan 0 V E hfan).Simple) : (hypermapOfFanTl V E hfan).Simple := h
theorem PlanarTl {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (h : (hypermapOfFan 0 V E hfan).Planar) : (hypermapOfFanTl V E hfan).Planar := h
theorem ConnectedTl {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (h : (hypermapOfFan 0 V E hfan).Connected) : (hypermapOfFanTl V E hfan).Connected := h

/-- HOL `SIMPLE_HYPERMAP_IMP_FACE_INJ`. -/
theorem faceInjOn_of_node {α : Type*} [DecidableEq α] {H : Hypermap α}
    (hsimple : H.Simple) (x : α) (hx : x ∈ H.darts) :
    Set.InjOn (fun y => H.face y) (H.node x) := by
  intro a ha b hb hface
  have hab : a ∈ H.node b := by
    change a ∈ orbitMap H.nodeMap b
    rw [orbitMap_eq_of_mem H.nodeMap_permutes hb, ← orbitMap_eq_of_mem H.nodeMap_permutes ha]
    exact H.mem_node_self a
  have hface' : H.face a = H.face b := hface
  have hmem : a ∈ H.node b ∩ H.face b := ⟨hab, hface' ▸ H.mem_face_self a⟩
  rw [hsimple b (H.node_subset_darts hx hb)] at hmem
  exact Set.mem_singleton_iff.mp hmem

/-! ## 1. Primitive Tame Definitions (`tame_defs.hl`) -/

def ESTD (V : Set V3) : Set (Set V3) :=
  {e | ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w ≤ 2 * h0}
def ECTC (V : Set V3) : Set (Set V3) :=
  {e | ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w = 2}
noncomputable def scriptL (V : Set V3) : ℝ :=
  if h : V.Finite then Finset.sum h.toFinset (fun v => lmfun (‖v‖ / 2)) else 0
def Contravening (V : Set V3) : Prop :=
  Packing V ∧ V ⊆ ballAnnulus ∧ scriptL V > 12 ∧
    (∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V) ∧
    (V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15) ∧
    (∀ v ∈ V, surroundedNode V (ESTD V) v) ∧
    (∀ v ∈ V, surroundedNode V (ECTC V) v ∨ ‖v‖ = 2)
def FullySurrounded (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ x ∈ dartOfFan V E, azimDart V E x < Real.pi
def LpFan (V : Set V3) (E : Set (Set V3)) : Prop :=
  FAN 0 V E ∧ FullySurrounded V E ∧
    (∀ v w : V3, v ∈ V → w ∈ V → v ≠ w → {v, w} ∉ E → 2.52 ≤ dist v w) ∧
    V ⊆ ballAnnulus ∧ Packing V
noncomputable def faceSetOfFan (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) :
    Set (Set (V3 × V3)) := (hypermapOfFanTl V E hfan).faceSet
def PerimeterBound (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) : Prop :=
  ∀ f ∈ faceSetOfFan V E hfan, setSum f (fun d => arcV 0 d.1 d.2) ≤ 2 * Real.pi
def dartsK {α : Type*} [DecidableEq α] (k : ℕ) (H : Hypermap α) : Set α :=
  {d | d ∈ H.darts ∧ (H.face d).ncard = k}
def NoLoops {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  ∀ x y, x ∈ H.edge y → x ∈ H.node y → x = y
def ExceptionalFace {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Prop :=
  5 ≤ (H.face x).ncard
def setOfTrianglesMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  {F | ∃ y ∈ H.darts, F = H.face y ∧ (H.face y).ncard = 3 ∧ y ∈ H.node x}
def setOfQuadrilateralsMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  {F | ∃ y ∈ H.darts, F = H.face y ∧ (H.face y).ncard = 4 ∧ y ∈ H.node x}
def setOfExceptionalMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  {F | ∃ y ∈ H.darts, F = H.face y ∧ 5 ≤ (H.face y).ncard ∧ y ∈ H.node x}
def setOfFaceMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Set (Set α) :=
  {F | ∃ y ∈ H.darts, F = H.face y ∧ y ∈ H.node x}
noncomputable def typeOfNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : ℕ × ℕ × ℕ :=
  ((setOfTrianglesMeetingNode H x).ncard, (setOfQuadrilateralsMeetingNode H x).ncard,
    (setOfExceptionalMeetingNode H x).ncard)
def Adm1 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ) : Prop :=
  ∀ x ∈ H.darts, dTame (H.face x).ncard ≤ w (H.face x)
def Tame4 {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop := NoLoops H
def Tame5a {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop := H.IsNoDoubleJoins
def Tame8 {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop := 3 ≤ H.numberOfFaces
def Tame9a {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  ∀ x ∈ H.darts, 3 ≤ (H.face x).ncard ∧ (H.face x).ncard ≤ 6
def Tame10 {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  H.numberOfNodes = 13 ∨ H.numberOfNodes = 14 ∨ H.numberOfNodes = 15
def Tame11a {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  ∀ x ∈ H.darts, 3 ≤ (H.node x).ncard

/-! ## 2. Dart-Layer Expansion of `hypermap_of_fan` -/

theorem COMPONENTS_HYPERMAP_OF_FAN (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) :
    (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E ∧
      ∀ d ∈ dart1OfFan V E,
        (hypermapOfFanTl V E hfan).edgeMap d = eFanPair V E d ∧
        (hypermapOfFanTl V E hfan).nodeMap d = nFanPair 0 V E d ∧
        (hypermapOfFanTl V E hfan).faceMap d = fFanPair 0 V E d := by
  refine ⟨(finite_dart1_fan hfan).coe_toFinset, fun d hd => ?_⟩
  have hmem : d ∈ (finite_dart1_fan hfan).toFinset := (finite_dart1_fan hfan).mem_toFinset.mpr hd
  simp only [hypermapOfFanTl, hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Fan.res,
    Finset.mem_coe, hmem, ite_true, and_self]

section DartLayer
variable {V : Set V3} {E : Set (Set V3)} {hfan : FAN 0 V E}

theorem dartsTl_coe : (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E :=
  (COMPONENTS_HYPERMAP_OF_FAN V E hfan).1
theorem mem_dartsTl {d : V3 × V3} (hd : d ∈ dart1OfFan V E) : d ∈ (hypermapOfFanTl V E hfan).darts :=
  (finite_dart1_fan hfan).mem_toFinset.mpr hd
theorem dartsTl_mem {d : V3 × V3} (hd : d ∈ (hypermapOfFanTl V E hfan).darts) : d ∈ dart1OfFan V E :=
  dartsTl_coe ▸ Finset.mem_coe.mpr hd
theorem edgeMapTl_apply {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).edgeMap d = eFanPair V E d := ((COMPONENTS_HYPERMAP_OF_FAN V E hfan).2 d hd).1
theorem nodeMapTl_apply {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).nodeMap d = nFanPair 0 V E d := ((COMPONENTS_HYPERMAP_OF_FAN V E hfan).2 d hd).2.1
theorem faceMapTl_apply {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).faceMap d = fFanPair 0 V E d := ((COMPONENTS_HYPERMAP_OF_FAN V E hfan).2 d hd).2.2
theorem edgeMapTl_of_notMem {d : V3 × V3} (hd : d ∉ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).edgeMap d = d := by
  have hnm : d ∉ (finite_dart1_fan hfan).toFinset := fun h => hd ((finite_dart1_fan hfan).mem_toFinset.mp h)
  simp only [hypermapOfFanTl, hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Fan.res,
    Finset.mem_coe, hnm, ite_false]

theorem edgeMapTl_iterate (d : V3 × V3) (hd : d ∈ dart1OfFan V E) (k : ℕ) :
    (hypermapOfFanTl V E hfan).edgeMap^[k] d = d ∨
      (hypermapOfFanTl V E hfan).edgeMap^[k] d = eFanPair V E d := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with h | h
    · exact Or.inr (by rw [Function.iterate_succ_apply', h, edgeMapTl_apply hd])
    · exact Or.inl (by
        rw [Function.iterate_succ_apply', h, edgeMapTl_apply (eFanPair_mem_dart1 hd),
          eFanPair_sq d hd])

theorem nodeIterateTl_mem {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (k : ℕ) :
    (d.1, (sigmaFan 0 V E d.1)^[k] d.2) ∈ dart1OfFan V E :=
  (properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr
    (image_power_map_points (x := 0) hfan hd k)

theorem nodeMapTl_iterate {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (k : ℕ) :
    (hypermapOfFanTl V E hfan).nodeMap^[k] d =
      (d.1, (sigmaFan 0 V E d.1)^[k] d.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nodeMapTl_apply (nodeIterateTl_mem hfan hd k),
      nFanPair, Function.iterate_succ_apply']

theorem iterate_of_notMemTl {d : V3 × V3} (hd : d ∉ dart1OfFan V E) (k : ℕ)
    (f : (V3 × V3) → (V3 × V3)) (hf : ∀ z, z ∉ dart1OfFan V E → f z = z) :
    (f^[k]) d = d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hf d hd]

end DartLayer

section SurroundedCount
variable {V : Set V3} {E : Set (Set V3)}

theorem DART_EXISTS_TL (hfan : FAN 0 V E) (v : V3) (hv : v ∈ V) :
    ∃ w : V3, (v, w) ∈ dartOfFan V E := by
  by_cases hsoe : setOfEdge v V E = ∅
  · exact ⟨v, Set.mem_union_left _ ⟨rfl, hv, hsoe⟩⟩
  · obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp hsoe
    exact ⟨w, Set.mem_union_right _ ((properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw)⟩

theorem dartOfFan_fst_mem (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dartOfFan V E) :
    d.1 ∈ V := by
  rcases (Set.mem_union d _ _).mp hd with h | h
  · exact h.2.1
  · exact (FAN_in_setOfEdge 0 V E d.1 d.2 hfan h).1

private theorem azimDart_eq_azim_of_card_gt_one {v u : V3} (hne : v ≠ u)
    (hgt : (setOfEdge v V E).ncard > 1) :
    azimDart V E (v, u) = azim 0 v u (sigmaFan 0 V E v u) := by
  simp only [azimDart, Fan.azimFan, hne, hgt, ite_false, ite_true]

theorem SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL (hfan : FAN 0 V E) {v : V3}
    (hv : v ∈ V) (hsurr : surroundedNode V E v) :
    3 ≤ (setOfEdge v V E).ncard := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw⟩ := DART_EXISTS_TL hfan v hv
  have hs : azimDart V E (v, w) < Real.pi := hsurr (v, w) hw rfl
  have hvw : v ≠ w := by
    rintro rfl; simp only [azimDart, ite_true] at hs; linarith [Real.pi_pos]
  have hwE : {v, w} ∈ E := by
    rcases (Set.mem_union _ _ _).mp hw with h | h
    · exact absurd h.out.1 hvw
    · exact h
  have hw_soe : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hwE
  by_cases hsingle : setOfEdge v V E = {w}
  · have hnc : (setOfEdge v V E).ncard = 1 := by rw [hsingle, Set.ncard_singleton]
    have h2pi : azimDart V E (v, w) = 2 * Real.pi := by
      simp only [azimDart, Fan.azimFan, hvw, show ¬((setOfEdge v V E).ncard > 1) by omega,
        ite_false]
    linarith [Real.pi_pos]
  · have h2 : (setOfEdge v V E).ncard = 2 := by
      have := two_le_ncard_of_ne hfan hwE hsingle; omega
    have hsum := sum_azims_eq_2pi (x := 0) hfan hwE hsingle
    rw [h2, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have hu1 : (sigmaFan 0 V E v)^[1] w ∈ setOfEdge v V E :=
      iterates_mem_setOfEdge hfan v w hw_soe 1
    have hmem1 : (v, (sigmaFan 0 V E v)^[1] w) ∈ dart1OfFan V E :=
      (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hu1
    have hvne1 : v ≠ (sigmaFan 0 V E v)^[1] w := edge_ne_of_fan hfan hmem1
    have hlt1 : azimDart V E (v, (sigmaFan 0 V E v)^[1] w) < Real.pi :=
      hsurr _ (Set.mem_union_right _ hmem1) rfl
    have hgt : (setOfEdge v V E).ncard > 1 := by omega
    have e0 : azimIfan 0 V E v w 0 = azimDart V E (v, w) :=
      (azimDart_eq_azim_of_card_gt_one hvw hgt).symm
    have e1 : azimIfan 0 V E v w 1 = azimDart V E (v, (sigmaFan 0 V E v)^[1] w) :=
      (azimDart_eq_azim_of_card_gt_one hvne1 hgt).symm
    linarith

theorem nodeTl_eq_image (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).node d = (fun y => (d.1, y)) '' setOfEdge d.1 V E := by
  ext y; constructor
  · rintro ⟨k, rfl⟩
    rw [Equiv.Perm.coe_pow, nodeMapTl_iterate hd]
    exact ⟨_, image_power_map_points (x := 0) hfan hd k, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk⟩ := (orbit_eq_setOfEdge hfan hd).symm ▸ hz
    exact ⟨k, by rw [Equiv.Perm.coe_pow, nodeMapTl_iterate hd, ← hk]⟩

theorem SURROUNDED_IMP_CARD_NODE_GE_3_TL (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) (hsurr : surroundedNode V E d.1) :
    3 ≤ ((hypermapOfFanTl V E hfan).node d).ncard := by
  rw [nodeTl_eq_image hfan hd,
    Set.InjOn.ncard_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  exact SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan
    (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).1 hsurr

end SurroundedCount

/-! ## 3. `lp_fan` Support, `PerimeterBound` Kit, and `sum_tauVEF_upper_bound` -/

theorem contravening_lp_fan_of_fan (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) : LpFan V (ESTD V) := by
  refine ⟨hfan, fun d hd => hc.2.2.2.2.2.1 d.1 (dartOfFan_fst_mem hfan hd) d hd rfl,
    ?_, hc.2.1, hc.1⟩
  intro v w hv hw hvw hne
  by_contra hcon; push Not at hcon
  have h20 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  exact hne ⟨v, w, rfl, hv, hw, hvw, by linarith⟩

private theorem setSum_image_injOn_aux {α β : Type*} [DecidableEq β] {s : Set α}
    (hs : s.Finite) {φ : α → β} (hφ : Set.InjOn φ s) (g : β → ℝ) :
    setSum (φ '' s) g = setSum s (fun x => g (φ x)) := by
  have hfin : (φ '' s).Finite := hs.image φ
  simp only [setSum, hfin, hs, dite_true]
  refine (Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro x hx; exact hfin.mem_toFinset.mpr ⟨x, hs.mem_toFinset.mp hx, rfl⟩
  · intro x hx y hy h; exact hφ (hs.mem_toFinset.mp hx) (hs.mem_toFinset.mp hy) h
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.mp hy
    exact ⟨x, hs.mem_toFinset.mpr hx, rfl⟩

theorem perimFaceEqImageRhoNode1 (V : Set V3) (E : Set (Set V3))
    (f : Set (V3 × V3))
    (hloc : LocalFan (vPrime_p2 V f) (ePrime_p2 E f) f)
    (hhedge : ∀ v ∈ vPrime_p2 V f, ∃ w, {v, w} ∈ ePrime_p2 E f) :
    f = (fun v : V3 => (v, rhoNode1 f v)) '' vPrime_p2 V f := by
  obtain ⟨hmapsto, hinj, -⟩ := WRGCVDR_BIJ (localFan_p2.of_LocalFan_noIso hloc hhedge)
  ext ⟨v, w⟩; constructor
  · intro hw
    have hmem : (v, rhoNode1 f v) ∈ f :=
      Classical.epsilon_spec (p := fun x : V3 => (v, x) ∈ f) ⟨w, hw⟩
    exact ⟨v, hmapsto hw, Prod.ext rfl (congrArg Prod.snd (hinj hw hmem rfl)).symm⟩
  · rintro ⟨x, hx, heq⟩
    have hmem : (x, rhoNode1 f x) ∈ f :=
      Classical.epsilon_spec (p := fun y : V3 => (x, y) ∈ f) hx.2
    exact heq ▸ hmem

theorem perimSumFaceArc (V : Set V3) (E : Set (Set V3))
    (f : Set (V3 × V3))
    (hloc : LocalFan (vPrime_p2 V f) (ePrime_p2 E f) f)
    (hhedge : ∀ v ∈ vPrime_p2 V f, ∃ w, {v, w} ∈ ePrime_p2 E f)
    (hfin : f.Finite) :
    setSum f (fun d => arcV 0 d.1 d.2)
      = setSum (vPrime_p2 V f) (fun v => arcV 0 v (rhoNode1 f v)) := by
  have hfinV : (vPrime_p2 V f).Finite :=
    (hfin.image Prod.fst).subset fun v hv => by obtain ⟨w, hw⟩ := hv.2; exact ⟨(v, w), hw, rfl⟩
  conv_lhs => rw [perimFaceEqImageRhoNode1 V E f hloc hhedge]
  exact setSum_image_injOn_aux hfinV (fun _ _ _ _ h => congrArg Prod.fst h) _

private theorem p6g_orbit_partition {α : Type*} [DecidableEq α] (D : Finset α)
    (f : Equiv.Perm α) (hf : PermutesOn f D) (g : α → ℝ) :
    setSum (setOfOrbits D f) (fun o => setSum o g) = setSum (↑D : Set α) g := by
  have hFO : (setOfOrbits D f).Finite := setOfOrbits_finite D f
  set S := hFO.toFinset
  let toF : Set α → Finset α := fun o => if h : o.Finite then h.toFinset else ∅
  have hmemS : ∀ o ∈ S, o ∈ setOfOrbits D f := fun o ho => hFO.mem_toFinset.mp ho
  have hdisj : (↑S : Set (Set α)).PairwiseDisjoint toF := by
    intro o₁ h₁ o₂ h₂ hne
    obtain ⟨x, _, rfl⟩ := hmemS o₁ h₁
    obtain ⟨y, _, rfl⟩ := hmemS o₂ h₂
    rcases orbitMap_disjoint_or_eq hf x y with hd | he
    · refine Finset.disjoint_left.mpr fun a ha hab => ?_
      simp only [toF, orbitMap_finite hf _, dite_true, Set.Finite.mem_toFinset] at ha hab
      exact absurd (show a ∈ orbitMap f x ∩ orbitMap f y from ⟨ha, hab⟩) (by rw [hd]; simp)
    · exact absurd he hne
  have huni : S.biUnion toF = D := by
    ext y; simp only [Finset.mem_biUnion]; constructor
    · rintro ⟨o, ho, hyo⟩
      obtain ⟨x, hx, rfl⟩ := hmemS o ho
      simp only [toF, orbitMap_finite hf x, dite_true, Set.Finite.mem_toFinset] at hyo
      exact orbitMap_subset_of_permutesOn hf hx hyo
    · intro hy
      refine ⟨orbitMap f y, hFO.mem_toFinset.mpr ⟨y, hy, rfl⟩, ?_⟩
      simp only [toF, orbitMap_finite hf y, dite_true, Set.Finite.mem_toFinset]
      exact pow_apply_mem_orbitMap f 0 y
  simp only [setSum, hFO, D.finite_toSet, dite_true, show D.finite_toSet.toFinset = D by ext; simp]
  conv_rhs => rw [← huni, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun o ho => ?_
  obtain ⟨x, _, rfl⟩ := hmemS o ho
  simp only [toF, orbitMap_finite hf x, dite_true]

private theorem p6g_node_sum_azim {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    setSum ((hypermapOfFanTl V E hfan).node d) (fun y => azimDart V E y) = 2 * Real.pi := by
  set H := hypermapOfFanTl V E hfan
  rcases Nat.lt_or_ge (setOfEdge d.1 V E).ncard 2 with h1 | h2
  · have hdm : d.2 ∈ setOfEdge d.1 V E := (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.2.1
    have hpos : 0 < (setOfEdge d.1 V E).ncard :=
      (Set.ncard_pos (remark_finite_fan1 d.1 V E hfan.2.2.1.1)).mpr ⟨d.2, hdm⟩
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (by omega : (setOfEdge d.1 V E).ncard = 1)
    have hsoe : setOfEdge d.1 V E = {d.2} := by
      have : d.2 = x := Set.mem_singleton_iff.mp (hx ▸ hdm); rwa [this]
    have hnode : H.node d = {d} := by rw [nodeTl_eq_image hfan hd, hsoe, Set.image_singleton]
    simp only [hnode, setSum, Set.finite_singleton d, dite_true, Set.Finite.toFinset_singleton,
      Finset.sum_singleton, azimDart, Fan.azimFan, edge_ne_of_fan hfan hd,
      show ¬((setOfEdge d.1 V E).ncard > 1) by omega, ite_false]
  · have hne_u : setOfEdge d.1 V E ≠ {d.2} := fun he => by
      rw [he, Set.ncard_singleton] at h2; omega
    have hfin : (H.node d).Finite := orbitMap_finite H.nodeMap_permutes d
    simp only [setSum, hfin, dite_true]
    rw [← sum_azims_eq_2pi hfan hd hne_u]
    refine (Finset.sum_bij (fun i _ => (d.1, (sigmaFan 0 V E d.1)^[i] d.2)) ?_ ?_ ?_ ?_).symm
    · intro i _
      refine hfin.mem_toFinset.mpr ?_
      rw [← nodeMapTl_iterate (hfan := hfan) hd i]
      exact pow_apply_mem_orbitMap H.nodeMap i d
    · intro i hi j hj heq
      simp only [Prod.mk.injEq] at heq
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd heq.2.symm
          (cyclic_power_sigmaFan 0 V E hfan hd j i (Finset.mem_range.mp hj) hlt)
      · rfl
      · exact absurd heq.2
          (cyclic_power_sigmaFan 0 V E hfan hd i j (Finset.mem_range.mp hi) hgt)
    · intro y hy
      obtain ⟨n, hn⟩ := hfin.mem_toFinset.mp hy
      rw [Equiv.Perm.coe_pow, nodeMapTl_iterate hd n] at hn
      have hsoe := iterates_mem_setOfEdge hfan d.1 d.2
        ((properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd) n
      obtain ⟨j, hj, hj_eq⟩ := iterates_mem_sigmaFan hfan hd hsoe
      exact ⟨j, Finset.mem_range.mpr hj, hj_eq ▸ hn⟩
    · intro i _
      have he : {d.1, (sigmaFan 0 V E d.1)^[i] d.2} ∈ E := nodeIterateTl_mem hfan hd i
      rw [azimDart_eq_azim_of_card_gt_one (edge_ne_of_fan hfan he) (by omega)]
      simp only [azimIfan, Function.iterate_succ_apply']

private theorem p6g_node_sum_azim_lmfun {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    setSum ((hypermapOfFanTl V E hfan).node d)
        (fun y => azimDart V E y * lmfun (hDart_p2 y))
      = 2 * Real.pi * lmfun (hDart_p2 d) := by
  have hfin : ((hypermapOfFanTl V E hfan).node d).Finite :=
    orbitMap_finite (hypermapOfFanTl V E hfan).nodeMap_permutes d
  rw [← p6g_node_sum_azim hfan hd]
  simp only [setSum, hfin, dite_true]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨_, _, rfl⟩ := (nodeTl_eq_image hfan hd) ▸ hfin.mem_toFinset.mp hy
  rfl

private theorem p6g_hrxefdm (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (hns : ∀ v ∈ V, (setOfEdge v V E).Nonempty) :
    setSum (hypermapOfFanTl V E hfan).faceSet
        (fun o => setSum o (fun x => azimDart V E x * lmfun (hDart_p2 x)))
      = 2 * Real.pi * scriptL V := by
  set H := hypermapOfFanTl V E hfan
  have hVfin : V.Finite := hfan.2.2.1.1
  have hex : ∀ v ∈ V, ∃ w, (v, w) ∈ dart1OfFan V E := fun v hv => by
    obtain ⟨w, hw⟩ := hns v hv
    exact ⟨w, (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw⟩
  let dd : V3 → V3 × V3 := fun v => if h : v ∈ V then (v, Classical.choose (hex v h)) else (v, v)
  have hdd : ∀ v ∈ V, dd v ∈ dart1OfFan V E := fun v hv => by
    simp only [dd, hv, dite_true]; exact Classical.choose_spec (hex v hv)
  have hddfst : ∀ v ∈ V, (dd v).1 = v := fun v hv => by simp only [dd, hv, dite_true]
  have himg : H.nodeSet = (fun v : V3 => H.node (dd v)) '' V := by
    ext S; constructor
    · rintro ⟨d, hd, rfl⟩
      have hvV : d.1 ∈ V := (FAN_in_setOfEdge 0 V E d.1 d.2 hfan (dartsTl_mem hd)).1
      exact ⟨d.1, hvV, by
        show H.node (dd d.1) = H.node d
        rw [nodeTl_eq_image hfan (dartsTl_mem hd), nodeTl_eq_image hfan (hdd d.1 hvV),
          hddfst d.1 hvV]⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨dd v, mem_dartsTl (hdd v hv), rfl⟩
  have hinj : Set.InjOn (fun v : V3 => H.node (dd v)) V := by
    intro v hv w hw heq
    have heq' : H.node (dd v) = H.node (dd w) := heq
    have hmem : dd v ∈ H.node (dd w) := heq' ▸ mem_orbitMap_self H.nodeMap (dd v)
    rw [nodeTl_eq_image hfan (hdd w hw)] at hmem
    obtain ⟨_, _, hprod⟩ := hmem
    exact (hddfst v hv).symm.trans ((congrArg Prod.fst hprod).symm.trans (hddfst w hw))
  calc setSum H.faceSet (fun o => setSum o (fun x => azimDart V E x * lmfun (hDart_p2 x)))
      = setSum (↑H.darts : Set (V3 × V3)) (fun x => azimDart V E x * lmfun (hDart_p2 x)) :=
        p6g_orbit_partition H.darts H.faceMap H.faceMap_permutes _
    _ = setSum H.nodeSet (fun o => setSum o (fun x => azimDart V E x * lmfun (hDart_p2 x))) :=
        (p6g_orbit_partition H.darts H.nodeMap H.nodeMap_permutes _).symm
    _ = setSum V (fun v => setSum (H.node (dd v))
          (fun x => azimDart V E x * lmfun (hDart_p2 x))) := by
        rw [himg, setSum_image_injOn_aux hVfin hinj]
    _ = 2 * Real.pi * scriptL V := by
        rw [scriptL, setSum]
        simp only [hVfin, dite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvV := hVfin.mem_toFinset.mp hv
        rw [p6g_node_sum_azim_lmfun hfan (hdd v hvV)]
        show 2 * Real.pi * lmfun (‖(dd v).1‖ / 2) = 2 * Real.pi * lmfun (‖v‖ / 2)
        rw [hddfst v hvV]

private theorem p6g_sol0_pos : (0 : ℝ) < sol0 := by
  have h3 : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h4 : Real.arccos (1 / 2) < Real.arccos (1 / 3) :=
    Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  change 0 < 3 * Real.arccos (1 / 3) - Real.pi
  linarith

theorem p6g_fullySurrounded_conforming (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (hsurr : FullySurrounded V E) :
    conformingFan 0 V E hfan := by
  have hcard3 : ∀ v ∈ V, 3 ≤ (setOfEdge v V E).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (fun d hd _ => hsurr d hd)
  refine PIIJBJK 0 V E hfan ⟨hfan, fun v hv => by have := hcard3 v hv; omega, fun v u he => ?_⟩
  have hvV : v ∈ V := (FAN_in_setOfEdge 0 V E v u hfan he).1
  have hlt : azimDart V E (v, u) < Real.pi := hsurr (v, u) (Set.mem_union_right _ he)
  have hgt : (setOfEdge v V E).ncard > 1 := by have := hcard3 v hvV; omega
  rw [azimDart_eq_azim_of_card_gt_one (edge_ne_of_fan hfan he) hgt] at hlt
  refine ⟨lt_of_le_of_ne (azim_nonneg 0 v u _) fun h0 => ?_, hlt⟩
  have hsoene : setOfEdge v V E ≠ {u} := fun h1 => by
    have := hcard3 v hvV; rw [h1, Set.ncard_singleton] at this; omega
  have hsig := SIGMA_FAN hsoene hfan ((properties_of_setOfEdge_fan 0 V E v u hfan).mp he)
  exact hsig.2.1 (unique_azim0_point_fan hfan he
    ((properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hsig.1) h0.symm).symm

private theorem p6g_face_tauVEF (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (hsurr : FullySurrounded V E) (hconf : conformingFan 0 V E hfan)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet) :
    tauVEF_p2 V E f =
      (1 + sol0 / Real.pi) * sol 0 (dartsetLeadsIntoFan 0 V E f)
        - sol0 / Real.pi * setSum f (fun x => azimDart V E x * lmfun (hDart_p2 x)) := by
  set H := hypermapOfFanTl V E hfan
  obtain ⟨d, hd, hfd⟩ := hf
  have hfin : f.Finite := hfd ▸ H.face_finite d
  have hA : ∀ y ∈ f, azimDart V E y = azimFan 0 V E y.1 y.2 := fun y hy => by
    have hyf : y ∈ H.face d := by show y ∈ orbitMap H.faceMap d; rwa [hfd]
    have hy' : y ∈ dartOfFan V E := Set.mem_union_right _ (dartsTl_coe ▸ H.face_subset_darts hd hyf)
    have hlt : azimDart V E y < Real.pi := hsurr y hy'
    have hyne : y.1 ≠ y.2 := fun heq => by
      simp only [azimDart, heq, ite_true] at hlt; linarith [Real.pi_pos]
    simp only [azimDart, hyne, ite_false]; rfl
  have hsol : sol 0 (dartsetLeadsIntoFan 0 V E f) =
      2 * Real.pi + ((∑ x ∈ hfin.toFinset, azimDart V E x) - (f.ncard : ℝ) * Real.pi) := by
    have h6 := (hconf.2.2.2.2.1 f ⟨d, hd, hfd⟩).2.2
    have hfs : ∑ᶠ y ∈ f, (azimFan 0 V E y.1 y.2 - Real.pi) =
        ∑ x ∈ hfin.toFinset, (azimFan 0 V E x.1 x.2 - Real.pi) := by
      conv_lhs => rw [← hfin.coe_toFinset, finsum_mem_coe_finset]
    rw [hfs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfin,
      Finset.sum_congr rfl fun x hx => (hA x (hfin.mem_toFinset.mp hx)).symm] at h6
    exact h6
  have hsplit : setSum f
        (fun x => azimDart V E x * (1 + sol0 / Real.pi * (1 - lmfun (hDart_p2 x)))) =
      (∑ x ∈ hfin.toFinset, azimDart V E x) + sol0 / Real.pi *
        ((∑ x ∈ hfin.toFinset, azimDart V E x) -
          ∑ x ∈ hfin.toFinset, azimDart V E x * lmfun (hDart_p2 x)) := by
    simp only [setSum, hfin, dite_true]
    rw [Finset.sum_congr rfl (fun x _ => show
        azimDart V E x * (1 + sol0 / Real.pi * (1 - lmfun (hDart_p2 x))) =
          azimDart V E x + sol0 / Real.pi * (azimDart V E x - azimDart V E x * lmfun (hDart_p2 x))
        by ring),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
  change setSum f _ + (Real.pi + sol0) * (2 - (f.ncard : ℝ)) = _
  rw [hsplit, hsol]
  simp only [setSum, hfin, dite_true]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

theorem sum_tauVEF_upper_bound (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (hsurr : FullySurrounded V E)
    (hscript : 12 ≤ scriptL V) :
    setSum (hypermapOfFanTl V E hfan).faceSet (fun f => tauVEF_p2 V E f)
      ≤ 4 * Real.pi - 20 * sol0 := by
  set H := hypermapOfFanTl V E hfan
  have hconf := p6g_fullySurrounded_conforming V E hfan hsurr
  have hfinFS : H.faceSet.Finite := H.faceSet_finite
  have hns : ∀ v ∈ V, (setOfEdge v V E).Nonempty := fun v hv => by
    have h3 := SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (fun d hd _ => hsurr d hd)
    exact (Set.ncard_pos (remark_finite_fan1 v V E hfan.2.2.1.1)).mp (by omega)
  have key : setSum H.faceSet (fun f => tauVEF_p2 V E f) =
      (1 + sol0 / Real.pi) * setSum H.faceSet (fun f => sol 0 (dartsetLeadsIntoFan 0 V E f))
        - sol0 / Real.pi * setSum H.faceSet
            (fun f => setSum f (fun x => azimDart V E x * lmfun (hDart_p2 x))) := by
    simp only [setSum, hfinFS, dite_true, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f hf =>
      p6g_face_tauVEF V E hfan hsurr hconf (hfinFS.mem_toFinset.mp hf)
  have h4pi : setSum H.faceSet (fun f => sol 0 (dartsetLeadsIntoFan 0 V E f)) = 4 * Real.pi := by
    simp only [setSum, hfinFS, dite_true]
    rw [← finsum_mem_coe_finset, hfinFS.coe_toFinset]
    exact SUM_SOL_IN_FACE_SET_EQ_4PI hfan hconf
  rw [key, h4pi, p6g_hrxefdm V E hfan hns]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have e2 : (1 + sol0 / Real.pi) * (4 * Real.pi)
        - sol0 / Real.pi * (2 * Real.pi * scriptL V) =
      4 * Real.pi + 4 * sol0 - 2 * (scriptL V * sol0) := by
    field_simp
  rw [e2]
  have hU : (12 : ℝ) * sol0 ≤ scriptL V * sol0 := mul_le_mul_of_nonneg_right hscript p6g_sol0_pos.le
  linarith

end Kepler.Text.TameLp
