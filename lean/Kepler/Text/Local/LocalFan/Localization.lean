module

public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.CellCluster.PeriodicModel
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Tskajxy.SolidTriangle

@[expose] public section

/-!
# Local Fan Localization (`localization.hl`, `LDURDPN.hl`, `LFJCIXP.hl`)

Port of Flyspeck `local/localization.hl`, `local/LDURDPN.hl`, and `local/LFJCIXP.hl`.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-! ## Definitions (`localization.hl`, `LDURDPN.hl`) -/

noncomputable instance (priority := 0) dartDecEq2 : DecidableEq (V3 × V3) :=
  fun a b => instDecidableEqProd a b

def orbitF_p2 {α : Type*} (f : α → α) (x : α) : Set α := {y | ∃ n : ℕ, f^[n] x = y}

noncomputable def azimCycle_p2 (W : Set V3) (v w p : V3) : V3 :=
  if W ⊆ {p} then p
  else
    Classical.epsilon fun u : V3 => u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖

def hasOrders_p2 {α : Type*} (f : α → α) (k : ℕ) : Prop :=
  (∀ i, 0 < i → i < k → ¬(f^[i] = id)) ∧ f^[k] = id

noncomputable def order_p2 {α : Type*} (f : α → α) (x y : α) : ℕ :=
  Classical.epsilon fun n => f^[n] x = y ∧ ∀ i, 0 < i → i < n → ¬(f^[i] x = y)

def cyclicOn_p2 {α : Type*} (f : α → α) (S : Set α) : Prop :=
  ∀ x ∈ S, S = {z | ∃ n : ℕ, z = f^[n] x}

def dih2k_p2 {α : Type*} [DecidableEq α] (H : Hypermap α) (k : ℕ) : Prop :=
  H.darts.card = 2 * k ∧
    (∀ x ∈ H.darts, (↑H.darts : Set α) = H.face x ∪ (H.nodeMap : α → α) '' H.face x) ∧
    hasOrders_p2 (H.faceMap : α → α) k ∧
    hasOrders_p2 (H.edgeMap : α → α) 2 ∧
    hasOrders_p2 (H.nodeMap : α → α) 2

def EE_p2 {α : Type*} (v : α) (S : Set (Set α)) : Set α := {w | {v, w} ∈ S}

def ordPairs_p2 {α : Type*} (E : Set (Set α)) : Set (α × α) := {p | {p.1, p.2} ∈ E}

def selfPairs_p2 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  {p | p.1 = p.2 ∧ p.1 ∈ V ∧ EE_p2 p.1 E = ∅}

def dartsOfHyp_p2 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  ordPairs_p2 E ∪ selfPairs_p2 E V

noncomputable def eeOfHyp_p2 (_x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p2 E V then (d.2, d.1) else d

noncomputable def nnOfHyp_p2 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p2 E V then (d.1, azimCycle_p2 (EE_p2 d.1 E) x d.1 d.2) else d

noncomputable def ivsAzimCycle_p2 (W : Set V3) (v0 v w : V3) : V3 :=
  if W = ∅ then w else Classical.epsilon fun x => x ∈ W ∧ azimCycle_p2 W v0 v x = w

noncomputable def ffOfHyp_p2 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p2 E V then (d.2, ivsAzimCycle_p2 (EE_p2 d.2 E) x d.2 d.1) else d

noncomputable def HYP_p2 (x : V3) (V : Set V3) (E : Set (Set V3)) :
    Set (V3 × V3) × ((V3 × V3 → V3 × V3) × ((V3 × V3 → V3 × V3) × (V3 × V3 → V3 × V3))) :=
  (dartsOfHyp_p2 E V, (eeOfHyp_p2 x V E, (nnOfHyp_p2 x V E, ffOfHyp_p2 x V E)))

def IsHyp_p2 (x : V3) (V : Set V3) (E : Set (Set V3)) (HS : Hypermap (V3 × V3)) : Prop :=
  (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p2 E V ∧
    (HS.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p2 x V E ∧
    (HS.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p2 x V E ∧
    (HS.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p2 x V E

def localFan_p2 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  ∃ HS : Hypermap (V3 × V3),
    (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p2 E V ∧
    (HS.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p2 0 V E ∧
    (HS.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p2 0 V E ∧
    (HS.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p2 0 V E ∧
    FAN 0 V E ∧
    (∃ x ∈ HS.darts, FF = HS.face x) ∧
    dih2k_p2 HS FF.ncard

noncomputable def rhoNode1_p2 (FF : Set (V3 × V3)) (v : V3) : V3 :=
  Classical.epsilon fun w => (v, w) ∈ FF

noncomputable def ivsRhoNode1_p2 (FF : Set (V3 × V3)) (v : V3) : V3 :=
  Classical.epsilon fun a => (a, v) ∈ FF

noncomputable def interiorAngle1_p2 (x : V3) (FF : Set (V3 × V3)) (v : V3) : ℝ :=
  azim x v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v)

noncomputable def azimInFan_p2 (d : V3 × V3) (E : Set (Set V3)) : ℝ :=
  if 1 < (EE_p2 d.1 E).ncard then azim 0 d.1 d.2 (azimCycle_p2 (EE_p2 d.1 E) 0 d.1 d.2)
  else 2 * Real.pi

noncomputable def wedgeInFanGt_p2 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p2 d.1 E).ncard then
    wedge 0 d.1 d.2 (azimCycle_p2 (EE_p2 d.1 E) 0 d.1 d.2)
  else if EE_p2 d.1 E = {d.2} then
    {x | x ∉ affGe ({0, d.1} : Set V3) {d.2}}
  else
    {x | x ∉ affineSpan ℝ ({0, d.1} : Set V3)}

def wedgeGe_p2 (v0 v1 w1 w2 : V3) : Set V3 :=
  {z | 0 ≤ azim v0 v1 w1 z ∧ azim v0 v1 w1 z ≤ azim v0 v1 w1 w2}

noncomputable def wedgeInFanGe_p2 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p2 d.1 E).ncard then
    wedgeGe_p2 0 d.1 d.2 (azimCycle_p2 (EE_p2 d.1 E) 0 d.1 d.2)
  else Set.univ

def convexLocalFan_p2 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  localFan_p2 V E FF ∧
    ∀ x ∈ FF, azimInFan_p2 x E ≤ Real.pi ∧ V ⊆ wedgeInFanGe_p2 x E

def vPrime_p2 (V : Set V3) (FF : Set (V3 × V3)) : Set V3 :=
  {v | v ∈ V ∧ ∃ w, (v, w) ∈ FF}

def ePrime_p2 (E : Set (Set V3)) (FF : Set (V3 × V3)) : Set (Set V3) :=
  {e | ∃ v w, e = {v, w} ∧ {v, w} ∈ E ∧ (v, w) ∈ FF}

def generic_p2 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v w u : V3, {v, w} ∈ E → u ∈ V → affGe ({0} : Set V3) {v, w} ∩ affLt ({0} : Set V3) {u} = ∅

def circular_p2 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∃ v w u : V3, {v, w} ∈ E ∧ u ∈ V ∧ ¬(affGt ({0} : Set V3) {v, w} ∩ affLt ({0} : Set V3) {u} = ∅)

def lunar_p2 (v w : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ¬circular_p2 V E ∧ {v, w} ⊆ V ∧ v ≠ w ∧ Collinear ℝ ({0, v, w} : Set V3)

noncomputable def solLocal_p2 (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  2 * Real.pi + setSum f (fun e => azimInFan_p2 e E - Real.pi)

noncomputable def rhoFun_p2 (y : ℝ) : ℝ :=
  1 + (1 / (2 * h0 - 2)) * (1 / Real.pi) * sol0 * (y - 2)

set_option linter.unusedVariables false in
noncomputable def tauFun_p2 (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  setSum f (fun e => rhoFun_p2 ‖e.1‖ * azimInFan_p2 e E) -
    (Real.pi + sol0) * ((f.ncard - 2 : ℕ) : ℝ)

def deformation_p2 (ff : V3 → ℝ → V3) (V : Set V3) (a b : ℝ) : Prop :=
  (0 : ℝ) ∈ Set.Ioo a b ∧
    (∀ v : V3, v ∈ V → ∀ r : ℝ, r ∈ Set.Ioo a b → ContinuousAt (ff v) r) ∧
    ∀ v ∈ V, ff v 0 = v

def localization_p2 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) :
    Set V3 × Set (Set V3) :=
  (vPrime_p2 V FF, ePrime_p2 E FF)

noncomputable def cstab_p2 : ℝ := 3.01

noncomputable def aEar0_p2 (J : Set (Set ℕ)) (i j : ℕ) : ℝ :=
  if i % 3 = j % 3 then 0 else if ({i % 3, j % 3} : Set ℕ) ∈ J then Real.sqrt 8 else 2

noncomputable def bEar0_p2 (J : Set (Set ℕ)) (i j : ℕ) : ℝ :=
  if i % 3 = j % 3 then 0 else if ({i % 3, j % 3} : Set ℕ) ∈ J then cstab_p2 else 2 * h0

noncomputable def polarFan_p2 (V : Set V3) (FF : Set (V3 × V3)) :
    Set V3 × Set (Set V3) × Set (V3 × V3) :=
  let r := rhoNode1_p2 FF
  let prime : V3 → V3 := fun v =>
    WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ) ((r v : V3) : Fin 3 → ℝ))
  (prime '' V, (fun v => {prime v, prime (r v)}) '' V,
    (fun v => (prime v, prime (r v))) '' V)

set_option linter.unusedVariables false in
def slicev_p2 (E : Set (Set V3)) (FF : Set (V3 × V3)) (v w : V3) : Set V3 :=
  {u | ∃ n : ℕ, n ≤ order_p2 (rhoNode1_p2 FF) v w ∧ u = (rhoNode1_p2 FF)^[n] v}

def slicee_p2 (E : Set (Set V3)) (FF : Set (V3 × V3)) (v w : V3) : Set (Set V3) :=
  {e | ∃ u, u ∈ slicev_p2 E FF v w ∧ u ≠ w ∧ e = {u, rhoNode1_p2 FF u}} ∪ {{w, v}}

def slicef_p2 (E : Set (Set V3)) (FF : Set (V3 × V3)) (v w : V3) : Set (V3 × V3) :=
  {f | ∃ u, u ∈ slicev_p2 E FF v w ∧ u ≠ w ∧ f = (u, rhoNode1_p2 FF u)} ∪ {(w, v)}

noncomputable def interp_p2 (x1 y1 x2 y2 x : ℝ) : ℝ :=
  y1 + (x - x1) * (y2 - y1) / (x2 - x1)

noncomputable def ly_p2 (y : ℝ) : ℝ := interp_p2 2 1 2.52 0 y

noncomputable def rho_p2 (y : ℝ) : ℝ := 1 + const1 - const1 * ly_p2 y

noncomputable def hDart_p2 (x : V3 × V3) : ℝ := ‖x.1‖ / 2

noncomputable def tauVEF_p2 (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  setSum f (fun x => azimDart V E x * (1 + (sol0 / Real.pi) * (1 - lmfun (hDart_p2 x)))) +
    (Real.pi + sol0) * (2 - (f.ncard : ℝ))

def conv0_p2 (S : Set V3) : Set V3 := {v | Affsign (fun x : ℝ => 0 < x) ∅ S v}

def plane_p2 (A : Set V3) : Prop :=
  ∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧ A = affineSpan ℝ ({u, v, w} : Set V3)

/-! ## Basic fan, dart, and affine lemmas -/

private theorem p2_EE_eq_setOfEdge {E : Set (Set V3)} {V : Set V3}
    (h : ⋃₀ E ⊆ V) (v : V3) : EE_p2 v E = setOfEdge v V E :=
  Set.ext fun w => ⟨fun hw => ⟨hw, h ⟨{v, w}, hw, by simp⟩⟩, fun hw => hw.1⟩

private theorem p2_finite_EE {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (v : V3) : (EE_p2 v E).Finite :=
  hfan.2.2.1.1.subset fun _ hw => hfan.1 ⟨_, hw, by simp⟩

theorem FAN_EDGE_SUBSET_V (hfan : FAN 0 V E) {e : Set V3} (he : e ∈ E) : e ⊆ V :=
  (Set.subset_sUnion_of_mem he).trans hfan.1

theorem FAN_EDGE_EL_V (hfan : FAN 0 V E) {u v : V3} (he : {u, v} ∈ E) : v ∈ V :=
  FAN_EDGE_SUBSET_V hfan he (by simp)

theorem EE_elim (hfan : FAN 0 V E) (v : V3) : EE_p2 v E = setOfEdge v V E :=
  p2_EE_eq_setOfEdge hfan.1 v

theorem dart_of_fan_eq (V : Set V3) (E : Set (Set V3)) :
    dartOfFan V E =
      dart1OfFan V E ∪ {d | d.1 = d.2 ∧ d.1 ∈ V ∧ setOfEdge d.1 V E = ∅} :=
  Set.union_comm _ _

theorem darts_of_hyp_elim (hfan : FAN 0 V E) : dartsOfHyp_p2 E V = dartOfFan V E := by
  ext d
  simp only [dartsOfHyp_p2, ordPairs_p2, selfPairs_p2, dartOfFan, dart1OfFan,
    Set.mem_union, Set.mem_ofPred, EE_elim hfan]
  tauto

theorem ee_of_hyp_elim (hfan : FAN 0 V E) :
    eeOfHyp_p2 0 V E = eFanPairExt V E := by
  funext ⟨a, b⟩
  simp only [eeOfHyp_p2, eFanPairExt, darts_of_hyp_elim hfan, dartOfFan, Set.mem_union]
  split_ifs with h1 h2 h3
  · rfl
  · rcases h1 with ⟨hab, -⟩ | h
    · exact Prod.ext hab.symm hab
    · exact absurd h h2
  · exact absurd (Or.inr h3) h1
  · rfl

theorem V_PRIME_SUBSET_V (V : Set V3) (f : Set (V3 × V3)) : vPrime_p2 V f ⊆ V :=
  fun _ hv => hv.1

theorem WEDGE_VV (a b c d : V3) : b ∉ wedge a b c d := fun hb =>
  hb.1 (by simpa [Collinear3] using collinear_pair ℝ a b)

theorem SUBSET_P_HULL_p2 (S : Set V3) : S ⊆ convexHull ℝ S := subset_convexHull ℝ S

theorem IN_HULL_INSERT_p2 (x : V3) (S : Set V3) : x ∈ convexHull ℝ (insert x S) :=
  subset_convexHull ℝ _ (Set.mem_insert _ _)

theorem VECTOR_SCALE_CHANGE {a : ℝ} {x y : V3} (ha : a ≠ 0) : a • x = y ↔ x = (1 / a) • y := by
  constructor <;> rintro rfl <;> simp [smul_smul, ha]

theorem ly_EQ_lmfun (x : V3 × V3) (hx : ‖x.1‖ ≤ 2 * h0) :
    lmfun (hDart_p2 x) = ly_p2 ‖x.1‖ := by
  have h2 : ‖x.1‖ / 2 ≤ h0 := by linarith
  rw [hDart_p2, lmfun, ite_eq_left_iff.mpr fun h => absurd h2 h, ly_p2, interp_p2,
    show h0 = 1.26 from rfl]
  field_simp; ring

theorem aff_ge_INTER_aff_lt {y : V3} (hy : y ≠ 0) :
    affGe ({0} : Set V3) {y} ∩ affLt ({0} : Set V3) {y} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨f, ffin, hfz, hfpos, _⟩, ⟨g, gfin, hgz, hgneg, _⟩⟩ => ?_
  have sumEq : ∀ (hfin : (({0} : Set V3) ∪ {y}).Finite) (c : V3 → ℝ),
      ∑ w ∈ hfin.toFinset, c w • w = c y • y := fun hfin c =>
    Finset.sum_eq_single_of_mem y (hfin.mem_toFinset.mpr (by simp)) fun b hb hne => by
      rcases hfin.mem_toFinset.mp hb with rfl | rfl
      · simp
      · exact absurd rfl hne
  have hsub : (f y - g y) • y = 0 := by
    rw [sub_smul, ← sumEq ffin f, ← sumEq gfin g, ← hfz, ← hgz, sub_self]
  rcases smul_eq_zero.mp hsub with h | h
  · linarith [hfpos y rfl, hgneg y rfl]
  · exact hy h

/-! ## `azimCycle_p2` properties and `IDENTIFY_AZIM_CYCLE_p2` -/

theorem AZIM_CYCLE_PROPERTIES_p2 {W : Set V3} {p : V3} (hsub : ¬(W ⊆ {p}))
    (hfin : W.Finite) (v w : V3) :
    azimCycle_p2 W v w p ≠ p ∧ azimCycle_p2 W v w p ∈ W ∧
      ∀ q ∈ W, q ≠ p →
        azim v w p (azimCycle_p2 W v w p) < azim v w p q ∨
          azim v w p (azimCycle_p2 W v w p) = azim v w p q ∧
            ‖projection (azimCycle_p2 W v w p - v) (w - v)‖ ≤
              ‖projection (q - v) (w - v)‖ := by
  have hne : {u : V3 | u ∈ W ∧ u ≠ p}.Nonempty := by
    by_contra hc; exact hsub fun x hx => by by_contra hxp; exact hc ⟨x, hx, hxp⟩
  obtain ⟨q, hqin, hqmin⟩ := Set.exists_min_image {u : V3 | u ∈ W ∧ u ≠ p}
    (fun x => toLex (azim v w p x, ‖projection (x - v) (w - v)‖))
    (hfin.subset fun _ h => h.1) hne
  rw [azimCycle_p2, ite_eq_right_iff.mpr fun h => absurd h hsub]
  have hex : ∃ u : V3, u ≠ p ∧ u ∈ W ∧ ∀ r ∈ W, r ≠ p →
      azim v w p u < azim v w p r ∨
        azim v w p u = azim v w p r ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (r - v) (w - v)‖ :=
    ⟨q, hqin.2, hqin.1, fun r hr hpr => Prod.Lex.toLex_le_toLex.mp (hqmin r ⟨hr, hpr⟩)⟩
  exact Classical.epsilon_spec hex

private theorem p2_collinear_triple_mem {x y z : V3}
    (hcol : Collinear ℝ ({x, y, z} : Set V3)) :
    z ∈ affineSpan ℝ ({x, y} : Set V3) ∨ x = y := by
  obtain ⟨p₀, r, hr⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨a, ha⟩ := hr x (by simp)
  obtain ⟨b, hb⟩ := hr y (by simp)
  obtain ⟨c, hc⟩ := hr z (by simp)
  simp only [vadd_eq_add] at ha hb hc
  rcases eq_or_ne x y with rfl | hxy
  · exact Or.inr rfl
  · have hba : b - a ≠ 0 := fun h0 => hxy (by rw [ha, hb, sub_eq_zero.mp h0])
    refine Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(c - a) / (b - a), ?_⟩)
    have hsub : y - x = (b - a) • r := by rw [hb, ha]; module
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hsub, smul_smul,
      div_mul_cancel₀ _ hba, ha, hc]
    module

private theorem p2_projection_add {d x y : V3} :
    projection (x + y) d = projection x d + projection y d := by
  simp only [projection, WithLp.ofLp_add, add_dotProduct, add_div, add_smul]; module

private theorem p2_projection_smul (t : ℝ) (x d : V3) :
    projection (t • x) d = t • projection x d := by
  simp only [projection, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]; module

theorem IDENTIFY_AZIM_CYCLE_p2 {W : Set V3} {v w p u : V3}
    (hvw : v ≠ w) (hWfin : W.Finite)
    (hline : ∀ a ∈ W, ∀ b ∈ W, ∀ h : ℝ, a - b = h • (v - w) → a = b)
    (hinter : W ∩ affineSpan ℝ ({v, w} : Set V3) = ∅)
    (hsub : ¬(W ⊆ {p})) (hcoll : ¬ Collinear ℝ ({p, v, w} : Set V3))
    (hu : u ≠ p) (huW : u ∈ W)
    (hmin : ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖) :
    azimCycle_p2 W v w p = u := by
  obtain ⟨huu1, huu2, huu3⟩ := AZIM_CYCLE_PROPERTIES_p2 hsub hWfin v w
  set z := azimCycle_p2 W v w p
  have hkey : azim v w p u = azim v w p z ∧
      ‖projection (u - v) (w - v)‖ = ‖projection (z - v) (w - v)‖ := by
    rcases hmin z huu2 huu1 with h1 | ⟨h1, h1'⟩ <;> rcases huu3 u huW hu with h2 | ⟨h2, h2'⟩
    · linarith
    · exact absurd h2.symm h1.ne
    · exact absurd h1.symm h2.ne
    · exact ⟨h1, le_antisymm h1' h2'⟩
  have hmemAFF : ∀ q ∈ W, q ∉ affineSpan ℝ ({v, w} : Set V3) :=
    fun q hq hq2 => Set.eq_empty_iff_forall_notMem.mp hinter q ⟨hq, hq2⟩
  have hcoll2 : ¬ Collinear ℝ ({v, w, p} : Set V3) := fun hc =>
    hcoll (hc.subset (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
  have hnotCol : ∀ q ∈ W, ¬ Collinear ℝ ({v, w, q} : Set V3) := fun q hq hc =>
    (p2_collinear_triple_mem hc).elim (hmemAFF q hq) hvw
  have huv : u ≠ v := fun he => hmemAFF u huW (he ▸ mem_affineSpan ℝ (by simp))
  have huw : u ≠ w := fun he => hmemAFF u huW (he ▸ mem_affineSpan ℝ (by simp))
  have haffgt : z ∈ affGt ({v, w} : Set V3) ({u} : Set V3) :=
    (azim_eq_azim_iff hcoll2 (hnotCol u huW) (hnotCol z huu2)).mp hkey.1
  obtain ⟨c, hc, h, hray⟩ := (affGt_pair_iff hvw huv huw).mp haffgt
  have hse2 : ((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ) ≠ 0 := fun hz =>
    hvw (sub_eq_zero.mp (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp hz))).symm
  have hproj0 : projection (w - v) (w - v) = 0 := by rw [projection, div_self hse2, one_smul, sub_self]
  have hprojray : projection (z - v) (w - v) = c • projection (u - v) (w - v) := by
    rw [hray, p2_projection_add, p2_projection_smul, p2_projection_smul, hproj0, smul_zero, add_zero]
  have hnormeq : ‖projection (z - v) (w - v)‖ = c * ‖projection (u - v) (w - v)‖ := by
    rw [hprojray, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hprod : ‖projection (u - v) (w - v)‖ * (c - 1) = 0 := by linarith [hkey.2, hnormeq]
  rcases mul_eq_zero.mp hprod with hA0 | hc1
  · exfalso
    apply hmemAFF u huW
    have hp0 : projection (u - v) (w - v) = 0 := norm_eq_zero.mp hA0
    rw [projection] at hp0
    set t : ℝ := ((u - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ) /
      (((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ))
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← sub_eq_zero.mp hp0]
    abel
  · rw [sub_eq_zero.mp hc1, one_smul] at hray
    refine (hline u huW z huu2 h ?_).symm
    have hsplit : u - z = (u - v) - (z - v) := by abel
    rw [hsplit, hray]; module

/-! ## `WRGCVDR_BIJ` and `WRGCVDR_ORBIT` -/

private theorem p2_in_darts_fst_snd {E : Set (Set V3)} {V : Set V3}
    (hsub : ⋃₀ E ⊆ V) {y : V3 × V3} (hy : y ∈ dartsOfHyp_p2 E V) : y.1 ∈ V ∧ y.2 ∈ V := by
  rcases hy with h | ⟨h1, h2, -⟩
  · exact ⟨hsub ⟨{y.1, y.2}, h, by simp⟩, hsub ⟨{y.1, y.2}, h, by simp⟩⟩
  · exact ⟨h2, h1 ▸ h2⟩

private theorem p2_orbit_first_row {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p2 f k) (hk : k ≠ 0) (x : α) :
    orbitF_p2 f x = {y | ∃ n < k, f^[n] x = y} := by
  have key : ∀ n : ℕ, f^[n] x = f^[n % k] x := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n k]
    rw [Function.iterate_add, Function.iterate_mul, hf.2]; simp
  ext y
  exact ⟨fun ⟨n, hn⟩ => ⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk), (key n).symm.trans hn⟩,
    fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩

private theorem p2_azimCycle_eq_sigmaFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    azimCycle_p2 (EE_p2 v E) x v u = sigmaFan x V E v u := by
  have hEE : EE_p2 v E = setOfEdge v V E := p2_EE_eq_setOfEdge hfan.1 v
  by_cases hne : setOfEdge v V E = {u}
  · simp [azimCycle_p2, sigmaFan, hEE, hne]
  · have hneE : ¬(EE_p2 v E ⊆ {u}) := fun hc =>
      hne (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun w hw => hc (hEE.symm ▸ hw)⟩)
    obtain ⟨hz1, hz2, hz3⟩ := AZIM_CYCLE_PROPERTIES_p2 hneE (p2_finite_EE hfan v) x v
    obtain ⟨hs1, hs2, hs3⟩ := SIGMA_FAN hne hfan hu
    have hminz : azim x v u (azimCycle_p2 (EE_p2 v E) x v u) ≤ azim x v u (sigmaFan x V E v u) :=
      (hz3 _ (hEE ▸ hs1) hs2).elim le_of_lt (fun h => le_of_eq h.1)
    exact unique_azim_point_fan hfan
      ((properties_of_setOfEdge_fan x V E v u hfan).mpr hu)
      ((properties_of_setOfEdge_fan x V E v _ hfan).mpr (hEE ▸ hz2))
      ((properties_of_setOfEdge_fan x V E v _ hfan).mpr hs1)
      (le_antisymm hminz (hs3 _ (hEE ▸ hz2) hz1))

theorem AZIM_CYCLE_EQ_SIGMA_FAN_ALT (hfan : FAN 0 V E) {u v : V3}
    (hu : u ∈ setOfEdge v V E) :
    azimCycle_p2 (setOfEdge v V E) 0 v u = sigmaFan 0 V E v u := by
  rw [← EE_elim hfan v]; exact p2_azimCycle_eq_sigmaFan hfan hu

private theorem p2_iter_nnOfHyp {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {u v : V3} (huv : (u, v) ∈ dartsOfHyp_p2 E V) (n : ℕ) :
    (nnOfHyp_p2 x V E)^[n] (u, v) = (u, (azimCycle_p2 (EE_p2 u E) x u)^[n] v) := by
  have hstep : ∀ {z : V3}, (u, z) ∈ dartsOfHyp_p2 E V →
      (u, azimCycle_p2 (EE_p2 u E) x u z) ∈ dartsOfHyp_p2 E V := by
    intro z hz
    rcases hz with h1 | ⟨huz, huV, hE⟩
    · by_cases hsub : EE_p2 u E ⊆ {z}
      · rw [azimCycle_p2, ite_eq_left_iff.mpr fun h => absurd hsub h]; exact Or.inl h1
      · exact Or.inl (AZIM_CYCLE_PROPERTIES_p2 hsub (p2_finite_EE hfan u) x u).2.1
    · simp only at huz huV hE
      rw [← huz, azimCycle_p2, ite_eq_left_iff.mpr fun h => absurd (by simp [hE]) h]
      exact Or.inr ⟨rfl, huV, hE⟩
  have hmem : ∀ m : ℕ, (u, (azimCycle_p2 (EE_p2 u E) x u)^[m] v) ∈ dartsOfHyp_p2 E V := by
    intro m; induction m with
    | zero => exact huv
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep ih
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [nnOfHyp_p2, hmem k]

private theorem p2_same_fst_node {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d1 d2 : V3 × V3} (hd1 : d1 ∈ dartsOfHyp_p2 E V)
    (hd2 : d2 ∈ dartsOfHyp_p2 E V) (h12 : d1.1 = d2.1) :
    d2 ∈ orbitF_p2 (nnOfHyp_p2 x V E) d1 := by
  rcases hd1 with ho1 | ⟨hs11, _, hs1E⟩ <;> rcases hd2 with ho2 | ⟨hs21, _, hs2E⟩
  · have hEE : EE_p2 d1.1 E = setOfEdge d1.1 V E := p2_EE_eq_setOfEdge hfan.1 d1.1
    have hmem : ∀ m : ℕ, (sigmaFan x V E d1.1)^[m] d1.2 ∈ setOfEdge d1.1 V E := by
      intro m; induction m with
      | zero => exact hEE ▸ ho1
      | succ k ih => rw [Function.iterate_succ_apply']; exact sigma_fan_in_setOfEdge hfan ih
    have hiter : ∀ m : ℕ, (azimCycle_p2 (EE_p2 d1.1 E) x d1.1)^[m] d1.2 =
        (sigmaFan x V E d1.1)^[m] d1.2 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact p2_azimCycle_eq_sigmaFan hfan (hmem k)
    have h2in : d2.2 ∈ setOfOrbitsPointsFan x V E d1.1 d1.2 := by
      rw [orbit_eq_setOfEdge hfan ho1, ← hEE, h12]; exact ho2
    obtain ⟨m, hm⟩ := h2in
    exact ⟨m, by rw [p2_iter_nnOfHyp hfan (Or.inl ho1) m, hiter m]; exact Prod.ext h12 hm⟩
  · exact absurd (show d1.2 ∈ EE_p2 d1.1 E from ho1) (by rw [h12, hs2E]; exact Set.notMem_empty _)
  · exact absurd (show d2.2 ∈ EE_p2 d1.1 E from h12.symm ▸ ho2) (by rw [hs1E]; exact Set.notMem_empty _)
  · exact ⟨0, Prod.ext h12 (hs11.symm.trans (h12.trans hs21))⟩

private theorem p2_faceEqOrbit {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    H.face d = orbitF_p2 (H.faceMap : α → α) d := by
  ext y; simp [Hypermap.face, orbitMap, orbitF_p2, Equiv.Perm.coe_pow]

private theorem p2_simple {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p2 H k) (hk : k ≠ 0) : H.Simple := by
  intro z hz
  have hfinS : (H.face z).Finite := H.darts.finite_toSet.subset (H.face_subset_darts hz)
  have hSle : (H.face z).ncard ≤ k := by
    rw [p2_faceEqOrbit, p2_orbit_first_row hd.2.2.1 hk z]
    have hEq : {y : α | ∃ n < k, (H.faceMap : α → α)^[n] z = y} =
        (fun n => (H.faceMap : α → α)^[n] z) '' (Finset.range k : Set ℕ) := by
      ext y; simp
    rw [hEq]
    exact Nat.le_trans Set.ncard_image_le (by rw [Set.ncard_coe_finset, Finset.card_range])
  have hpre : (H.nodeMap : α → α) z ∉ H.face z := fun hmem => by
    have hlt := Set.ncard_union_lt hfinS (hfinS.image (H.nodeMap : α → α)) fun hdj =>
      Set.disjoint_left.mp hdj hmem ⟨z, H.mem_face_self z, rfl⟩
    rw [← hd.2.1 z hz, Set.ncard_coe_finset, hd.1] at hlt
    have himg : ((H.nodeMap : α → α) '' H.face z).ncard ≤ (H.face z).ncard :=
      Set.ncard_image_le (hs := hfinS)
    omega
  have hnode : H.node z = {z, (H.nodeMap : α → α) z} := by
    have hno : H.node z = orbitF_p2 (H.nodeMap : α → α) z := by
      ext y; simp [Hypermap.node, orbitMap, orbitF_p2, Equiv.Perm.coe_pow]
    rw [hno, p2_orbit_first_row hd.2.2.2.2 two_ne_zero z]
    ext y
    constructor
    · rintro ⟨n, hn, rfl⟩
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, by simp⟩
  ext w
  constructor
  · rintro ⟨hn', hf'⟩
    rw [hnode] at hn'
    rcases hn' with rfl | rfl
    · rfl
    · exact absurd hf' hpre
  · rintro rfl; exact ⟨H.mem_node_self w, H.mem_face_self w⟩

private theorem p2_everyNode {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p2 H k) {a b : α} (ha : a ∈ H.darts) (hb : b ∈ H.darts) :
    ∃ d, d ∈ H.node a ∧ d ∈ H.face b := by
  have hinv : ∀ z : α, (H.nodeMap : α → α) ((H.nodeMap : α → α) z) = z := fun z => by
    have h2 : (H.nodeMap : α → α)^[2] z = z := by rw [hd.2.2.2.2.2]; rfl
    simpa [Function.iterate_succ_apply'] using h2
  rcases (hd.2.1 b hb ▸ ha : a ∈ H.face b ∪ (H.nodeMap : α → α) '' H.face b) with h1 | ⟨z, hzF, hza⟩
  · exact ⟨a, H.mem_node_self a, h1⟩
  · exact ⟨z, ⟨1, by simpa [Equiv.Perm.coe_pow, ← hza] using hinv z⟩, hzF⟩

theorem WRGCVDR_BIJ (h : localFan_p2 V E FF) : Set.BijOn Prod.fst FF V := by
  obtain ⟨H, hd, -, hn, -, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := h
  have hdartOf : ∀ d ∈ FF, d ∈ dartsOfHyp_p2 E V := fun d hdF =>
    hd ▸ H.face_subset_darts hzd (hFF ▸ hdF)
  have hfinFF : FF.Finite := H.darts.finite_toSet.subset fun d hdF => hd ▸ hdartOf d hdF
  have hk : FF.ncard ≠ 0 := fun h0 => by
    have hFE : FF = ∅ := (Set.ncard_eq_zero hfinFF).mp h0
    exact Set.notMem_empty z (hFE ▸ hFF ▸ H.mem_face_self z)
  have hnodeIff : ∀ d w, w ∈ H.node d ↔ ∃ n : ℕ, (nnOfHyp_p2 0 V E)^[n] d = w := fun d w => by
    simp [Hypermap.node, orbitMap, Equiv.Perm.coe_pow, hn]
  refine ⟨fun d hdF => (p2_in_darts_fst_snd hfan.1 (hdartOf d hdF)).1, ?_, ?_⟩
  · intro d1 hd1 d2 hd2 h12
    have hnode2 : d2 ∈ H.node d1 := (hnodeIff d1 d2).mpr
      (p2_same_fst_node hfan (hdartOf d1 hd1) (hdartOf d2 hd2) h12)
    have hd1' : d1 ∈ H.face z := hFF ▸ hd1
    have hface1 : H.face d1 = FF :=
      (orbitMap_eq_of_mem H.faceMap_permutes hd1').trans hFF.symm
    have hboth : d2 ∈ H.node d1 ∩ H.face d1 := ⟨hnode2, hface1.symm ▸ hd2⟩
    rw [p2_simple hdih hk d1 (H.face_subset_darts hzd (hFF ▸ hd1))] at hboth
    exact hboth.symm
  · intro v hv
    have hexDart : ∃ w, (v, w) ∈ dartsOfHyp_p2 E V := by
      by_cases hex : ∃ w, {v, w} ∈ E
      · obtain ⟨w, hw⟩ := hex; exact ⟨w, Or.inl hw⟩
      · exact ⟨v, Or.inr ⟨rfl, hv, Set.eq_empty_iff_forall_notMem.mpr fun w hw => hex ⟨w, hw⟩⟩⟩
    obtain ⟨w, hwD⟩ := hexDart
    obtain ⟨d, hdN, hdF⟩ := p2_everyNode hdih (Finset.mem_coe.mp (hd.symm ▸ hwD)) hzd
    obtain ⟨n, rfl⟩ := (hnodeIff (v, w) d).mp hdN
    exact ⟨_, hFF ▸ hdF, by rw [p2_iter_nnOfHyp hfan hwD n]⟩

theorem WRGCVDR_ORBIT (h : localFan_p2 V E FF) :
    ∀ v ∈ V, orbitF_p2 (rhoNode1_p2 FF) v = V := by
  intro v hv
  obtain ⟨hmap, hinj, hsurj⟩ := WRGCVDR_BIJ h
  obtain ⟨H, hd, -, -, hface, hfan, ⟨z, hzd, hFF⟩, -⟩ := h
  have hdartOf : ∀ d ∈ FF, d ∈ dartsOfHyp_p2 E V := fun d hdF =>
    hd ▸ H.face_subset_darts hzd (hFF ▸ hdF)
  have hleft : ∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF := fun x hx => by
    obtain ⟨d, hdF, rfl⟩ := hsurj hx
    exact Classical.epsilon_spec (p := fun w => (d.1, w) ∈ FF) ⟨d.2, hdF⟩
  have hdet : ∀ d ∈ FF, d = (d.1, rhoNode1_p2 FF d.1) := fun d hdF =>
    (hinj (hleft d.1 (hmap hdF)) hdF rfl).symm
  set d0 : V3 × V3 := (v, rhoNode1_p2 FF v)
  have hd0F : d0 ∈ H.face z := hFF ▸ hleft v hv
  have hfaceV : FF = H.face d0 :=
    hFF.trans (orbitMap_eq_of_mem H.faceMap_permutes hd0F).symm
  have hmemIter : ∀ n : ℕ, (H.faceMap : V3 × V3 → V3 × V3)^[n] d0 ∈ FF := fun n => by
    rw [hfaceV, p2_faceEqOrbit]; exact ⟨n, rfl⟩
  have hstep : ∀ a b : V3, (a, b) ∈ FF →
      (H.faceMap : V3 × V3 → V3 × V3) (a, b) = (b, rhoNode1_p2 FF b) := fun a b hab => by
    have hres : (H.faceMap : V3 × V3 → V3 × V3) (a, b) ∈ FF := by
      have h1 : (H.faceMap : V3 × V3 → V3 × V3) (a, b) ∈ H.face (a, b) := by
        rw [p2_faceEqOrbit]; exact ⟨1, by simp⟩
      have hab' : (a, b) ∈ H.face d0 := hfaceV ▸ hab
      have h2 : H.face (a, b) = H.face d0 := orbitMap_eq_of_mem H.faceMap_permutes hab'
      rwa [h2, ← hfaceV] at h1
    have hproj : ((H.faceMap : V3 × V3 → V3 × V3) (a, b)).1 = b := by
      rw [hface]; simp [ffOfHyp_p2, hdartOf (a, b) hab]
    rw [hdet _ hres, hproj]
  have hkey : ∀ n : ℕ, (H.faceMap : V3 × V3 → V3 × V3)^[n] d0 =
      ((rhoNode1_p2 FF)^[n] v, (rhoNode1_p2 FF)^[n + 1] v) := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hstep _ _ (ih ▸ hmemIter k),
        ← Function.iterate_succ_apply' (rhoNode1_p2 FF) (k + 1) v]
  ext w
  constructor
  · rintro ⟨n, rfl⟩
    exact (p2_in_darts_fst_snd hfan.1 (hdartOf _ (hkey n ▸ hmemIter n))).1
  · intro hw
    obtain ⟨d, hdF, hfd⟩ := hsurj hw
    have hd' : d ∈ H.face d0 := hfaceV ▸ hdF
    rw [p2_faceEqOrbit] at hd'
    obtain ⟨m, hm⟩ := hd'
    rw [hkey m] at hm
    exact ⟨m, by rw [← hfd, ← hm]⟩

/-! ## `LDURDPN.hl` and `LFJCIXP.hl` -/

private theorem p2_not_collinear_ne {u v : V3} (hcol : ¬ Collinear ℝ ({0, u, v} : Set V3)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v :=
  ⟨fun h => hcol (by rw [h]; simpa [Collinear3, Set.pair_comm] using collinear_pair ℝ (0:V3) v),
   fun h => hcol (by rw [h]; simpa [Collinear3, Set.pair_comm] using collinear_pair ℝ (0:V3) u),
   fun h => hcol (by rw [h]; simpa [Collinear3, Set.pair_comm] using collinear_pair ℝ (0:V3) v)⟩

private theorem p2_affLt_iff {u v w : V3} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) :
    w ∈ affLt ({0, u} : Set V3) ({v} : Set V3) ↔
      ∃ t2 t3 : ℝ, t3 < 0 ∧ w = t2 • u + t3 • v := by
  have htf : ∀ (hfin : (({0, u} : Set V3) ∪ {v}).Finite), hfin.toFinset = {0, u, v} := fun hfin => by
    ext q; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]; tauto
  constructor
  · rintro ⟨f, hfin, hsum, hneg, -⟩
    rw [htf hfin, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
      Finset.sum_insert (by simp [huv]), Finset.sum_singleton, smul_zero, zero_add] at hsum
    exact ⟨f u, f v, hneg v rfl, hsum⟩
  · rintro ⟨t2, t3, ht3, hrep⟩
    have hfin : (({0, u} : Set V3) ∪ {v}).Finite := by simp
    refine ⟨fun q => if q = v then t3 else if q = u then t2 else 1 - t2 - t3, hfin, ?_, ?_, ?_⟩
    · rw [htf hfin, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
        Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
      simp [hu0.symm, hv0.symm, huv, hrep]
    · rintro q rfl; simpa using ht3
    · rw [htf hfin, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
        Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
      simp [hu0.symm, hv0.symm, huv]

theorem AFF_CONV0_IN_AFF_LT {u v w : V3} (hcol : ¬ Collinear ℝ ({0, u, v} : Set V3))
    (hint : ((affineSpan ℝ ({0, u} : Set V3) ∩ conv0_p2 {v, w} : Set V3)) ≠ ∅) :
    w ∈ affLt ({0, u} : Set V3) ({v} : Set V3) := by
  obtain ⟨z, hz1, ff, ffin, hfz, hfpos, hfsum⟩ := Set.ne_empty_iff_nonempty.mp hint
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz1
  have hr' : r • u = z := by simpa [AffineMap.lineMap_apply] using hr
  obtain ⟨hu0, hv0, huv⟩ := p2_not_collinear_ne hcol
  rcases eq_or_ne v w with rfl | hvw
  · exfalso
    have h1 : ffin.toFinset = {v} := by ext x; simp
    rw [h1, Finset.sum_singleton] at hfz hfsum
    have hvin : v ∈ affineSpan ℝ ({0, u} : Set V3) :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r, by simpa [AffineMap.lineMap_apply, hfsum] using hr'.trans hfz⟩
    have hc := collinear_insert_of_mem_affineSpan_pair (p₁ := v) (p₂ := 0) (p₃ := u) hvin
    exact hcol (hc.subset (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
  · have hapos : 0 < ff v := hfpos v (by simp)
    have hbpos : 0 < ff w := hfpos w (by simp)
    have h1 : ffin.toFinset = {v, w} := by ext x; simp
    rw [h1, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton] at hfz
    refine (p2_affLt_iff hu0 hv0 huv).mpr ⟨(ff w)⁻¹ * r, -((ff w)⁻¹ * ff v),
      neg_lt_zero.mpr (mul_pos (inv_pos.mpr hbpos) hapos), ?_⟩
    have hbw : ff w • w = r • u - ff v • v := by rw [hr', hfz, add_sub_cancel_left]
    have h2 := congrArg ((ff w)⁻¹ • ·) hbw
    rw [smul_smul, inv_mul_cancel₀ hbpos.ne', one_smul, smul_sub, smul_smul, smul_smul,
      sub_eq_add_neg, ← neg_smul] at h2
    exact h2

private theorem p2_azim_pi_iff_affLt {u v w : V3}
    (huv : ¬ Collinear3 0 u v) (huw : ¬ Collinear3 0 u w) :
    azim 0 u v w = Real.pi ↔ w ∈ affLt ({0, u} : Set V3) ({v} : Set V3) := by
  obtain ⟨hu0, hv0, huvne⟩ := p2_not_collinear_ne huv
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (u - 0) (sub_ne_zero.mpr hu0)
  have hax : (u - 0 : V3) = dist u 0 • e3 := by rw [dist_eq_norm]; exact halign
  rw [p2_affLt_iff hu0 hv0 huvne]
  constructor
  · intro hpi
    obtain ⟨h1, h2, hframes⟩ := (azim_master (0 : V3) u v w).2.2
    obtain ⟨ψ, r1, r2, repv, repw, hr1, hr2⟩ := hframes e1 e2 e3 hon hax hu0
    have hr1' : 0 < r1 := hr1 huv
    have hr2' : 0 < r2 := hr2 huw
    rw [hpi, Real.cos_add_pi, Real.sin_add_pi] at repw
    refine ⟨h2 + (r2 / r1) * h1, -(r2 / r1), neg_lt_zero.mpr (div_pos hr2' hr1'), ?_⟩
    have hkey : w - 0 = (-(r2 / r1)) • (v - 0) + (h2 + (r2 / r1) * h1) • (u - 0) := by
      rw [repv, repw]; simp only [smul_add, smul_smul]
      have hc1 : -(r2 / r1) * (r1 * Real.cos ψ) = -(r2 * Real.cos ψ) := by
        rw [neg_mul, ← mul_assoc, div_mul_cancel₀ _ hr1'.ne']
      have hc2 : -(r2 / r1) * (r1 * Real.sin ψ) = -(r2 * Real.sin ψ) := by
        rw [neg_mul, ← mul_assoc, div_mul_cancel₀ _ hr1'.ne']
      have hc3 : -(r2 / r1) * h1 + (h2 + (r2 / r1) * h1) = h2 := by ring
      rw [hc1, hc2, ← hc3]; module
    simpa [add_comm] using hkey
  · rintro ⟨t2, t3, ht3, hrep⟩
    obtain ⟨ψ, r1, r2, hr1', hr2', hzv, hzw⟩ :=
      azim_frame_spec (v := (0 : V3)) (w := u) (w1 := v) (w2 := w) huv huw hon hax hu0
    have hzu : zOf e1 e2 u = 0 := by simpa using zOf_axis (v := (0 : V3)) (w := u) hax hon
    have hzlin : zOf e1 e2 (w - 0) = ((t3 : ℝ) : ℂ) * zOf e1 e2 (v - 0) := by
      rw [sub_zero, hrep, zOf_add, zOf_smul, zOf_smul, hzu]; simp
    rw [hzv, hzw, show (((ψ + azim 0 u v w : ℝ) : ℂ) * Complex.I) =
      ((ψ : ℂ) * Complex.I) + ((azim 0 u v w : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add] at hzlin
    have hkey : ((r2 : ℝ) : ℂ) * Complex.exp ((azim 0 u v w : ℂ) * Complex.I) =
        ((t3 * r1 : ℝ) : ℂ) :=
      mul_right_cancel₀ (Complex.exp_ne_zero ((ψ : ℂ) * Complex.I))
        (by push_cast; linear_combination hzlin)
    have hsin : Real.sin (azim 0 u v w) = 0 := by
      have hi := congrArg Complex.im hkey
      simp [Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re] at hi
      exact hi.resolve_left hr2'.ne'
    have hcos : Real.cos (azim 0 u v w) < 0 := by
      have hr := congrArg Complex.re hkey
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_mul_I,
        Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero,
        mul_one, sub_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_im] at hr
      by_contra hc
      exact (mul_neg_of_neg_of_pos ht3 hr1').not_ge (hr ▸ mul_nonneg hr2'.le (not_lt.mp hc))
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hpi0 := Real.pi_pos
    have hθ0 := azim_nonneg 0 u v w
    have hθπ := azim_lt_two_pi 0 u v w
    have hn0 : 0 ≤ n := by
      by_contra hc; have : ((n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith
    have hn1 : n ≤ 1 := by
      by_contra hc; have : (2 : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith
    interval_cases n
    · rw [← hn] at hcos; norm_num at hcos
    · rw [← hn]; simp

theorem LDURDPN {u v w : V3} (huv : ¬ Collinear ℝ ({0, u, v} : Set V3))
    (huw : ¬ Collinear ℝ ({0, u, w} : Set V3)) :
    (azim 0 u v w = Real.pi ↔
      (∃ A : Set V3, plane_p2 A ∧ ({0, u, v, w} : Set V3) ⊆ A) ∧
        ¬((affineSpan ℝ ({0, u} : Set V3) ∩ conv0_p2 {v, w} : Set V3) = ∅)) := by
  obtain ⟨hu0, hv0, huvne⟩ := p2_not_collinear_ne huv
  have hmem := p2_azim_pi_iff_affLt (u := u) (v := v) (w := w) huv huw
  constructor
  · intro hpi
    obtain ⟨t2, t3, ht3, hwrep⟩ := (p2_affLt_iff hu0 hv0 huvne).mp (hmem.mp hpi)
    have hvw : v ≠ w := fun he => Real.pi_pos.ne' (by rw [he, azim_self] at hpi; exact hpi.symm)
    have h0S : ∀ S : Set V3, (0 : V3) ∈ S → (0 : V3) ∈ affineSpan ℝ S := fun _ h => mem_affineSpan ℝ h
    have hmemLin : ∀ (S : Set V3), (0 : V3) ∈ S → ∀ x ∈ S, ∀ c : ℝ,
        c • x ∈ (affineSpan ℝ S).direction := fun S h0 x hx c => by
      simpa using Submodule.smul_mem _ c (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hx) (h0S S h0))
    refine ⟨⟨affineSpan ℝ ({0, u, v} : Set V3), ⟨0, u, v, huv, rfl⟩, ?_⟩, ?_⟩
    · intro q hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
      · have hd := Submodule.add_mem _ (hmemLin {0, u, v} (by simp) u (by simp) t2)
          (hmemLin {0, u, v} (by simp) v (by simp) t3)
        simpa [hwrep] using AffineSubspace.vadd_mem_of_mem_direction hd (h0S {0, u, v} (by simp))
    · intro hcon
      have h1t3 : (0 : ℝ) < 1 - t3 := by linarith
      set z := (1 / (1 - t3)) • (w - t3 • v)
      have hzmem : z ∈ affineSpan ℝ ({0, u} : Set V3) := by
        have hval : z = (t2 / (1 - t3)) • u +ᵥ (0 : V3) := by
          simp only [z, hwrep, add_sub_cancel_right, smul_smul, vadd_eq_add, add_zero]
          congr 1; ring
        rw [hval]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (hmemLin {0, u} (by simp) u (by simp) _) (h0S {0, u} (by simp))
      have hzconv : z ∈ conv0_p2 ({v, w} : Set V3) := by
        have hfin : ((∅ : Set V3) ∪ {v, w}).Finite := by simp
        have hEq : hfin.toFinset = {v, w} := by ext q; simp
        refine ⟨fun q => if q = v then -t3 / (1 - t3) else 1 / (1 - t3), hfin, ?_, ?_, ?_⟩
        · rw [hEq, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
          simp only [↓reduceIte, Ne.symm hvw, z, smul_sub, smul_smul]
          have hc : -t3 / (1 - t3) = -(1 / (1 - t3) * t3) := by ring
          rw [hc, neg_smul]; abel
        · rintro q (rfl | rfl)
          · simp only [↓reduceIte]; exact div_pos (by linarith) h1t3
          · simp only [Ne.symm hvw, ↓reduceIte]; exact div_pos one_pos h1t3
        · rw [hEq, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
          simp only [↓reduceIte, Ne.symm hvw]
          rw [← add_div, show -t3 + 1 = 1 - t3 by ring, div_self h1t3.ne']
      exact Set.notMem_empty z (hcon ▸ ⟨hzmem, hzconv⟩)
  · rintro ⟨-, hint⟩
    exact hmem.mpr (AFF_CONV0_IN_AFF_LT huv hint)

end Kepler.Text
