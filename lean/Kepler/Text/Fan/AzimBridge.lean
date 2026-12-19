module

public import Kepler.Text.Local.Scs.Defs
public import Kepler.Text.Local.LocalFan.Localization
public import Kepler.Text.Local.LocalFan.WrgcvdrCizmrrh
public import Kepler.Text.Local.LocalFan.BallAnnulusCompact
public import Kepler.Text.Trig.SphereKit

@[expose] public section

/-!
# Fan-Level Bridge Between `azimCycle` and `sigmaFan` Local-Fan Encodings

Bridges the `azimCycle`-based HYP layer (`_p2`, `_p3`, `_p4`) and the `sigmaFan`-based
hypermap fan kit (`hypermapOfFan`, `LocalFan`), including pointwise map equalities,
orbit/iterate transports, `azimInFan`/`wedgeInFanGe` bridges, HYP hypermap construction,
2-regularity (`localFanLA3TwoNbr_p35`), and `LocalFan ↔ localFan_p3` equivalence.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-- Identity transport on `Hypermap (V3 × V3)`. -/
noncomputable def hypermap_toDart (H : Hypermap (V3 × V3)) : Hypermap (V3 × V3) := H

/-- Shorthand for `hypermapOfFan x V E hfan`. -/
noncomputable def fanHyp {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    Hypermap (V3 × V3) :=
  hypermap_toDart (hypermapOfFan x V E hfan)

theorem toDart_darts (H : Hypermap (V3 × V3)) : (hypermap_toDart H).darts = H.darts := rfl

theorem orbitMap_congr {f g : Equiv.Perm (V3 × V3)}
    (h : (f : V3 × V3 → V3 × V3) = (g : V3 × V3 → V3 × V3)) (d : V3 × V3) :
    orbitMap f d = orbitMap g d := by
  ext y; exact exists_congr fun n => by rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, h]

theorem Dih2k_toDart (H : Hypermap (V3 × V3)) {k : ℕ} (h : Dih2k H k) :
    Dih2k (hypermap_toDart H) k := h

/-! ## §0 Helpers -/

private theorem permutesF_bijOn {α : Type*} {g : α → α} {D : Set α}
    (hp : permutesF_p3 g D) (hfin : D.Finite) : Set.BijOn g D D := by
  have himg : g '' D ⊆ D := by rintro _ ⟨x, hx, rfl⟩; exact hp.1 x hx
  have heq : g '' D = D := Set.eq_of_subset_of_ncard_le himg (Set.InjOn.ncard_image hp.2.2).ge hfin
  exact ⟨hp.1, hp.2.2, fun y hy => heq.symm ▸ hy⟩

private theorem finite_dartsOfHyp_of_fan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) : (dartsOfHyp_p3 E V).Finite :=
  (finite_dart1_fan hfan).union
    ((hfan.2.2.1.1.image fun v : V3 => (v, v)).subset fun p hp => ⟨p.1, hp.2.1, Prod.ext rfl hp.1⟩)

theorem hasOrders_iff_hasOrders_p4 {α : Type*} [DecidableEq α]
    (f : Equiv.Perm α) (k : ℕ) : HasOrders f k ↔ hasOrders_p4 (f : α → α) k := by
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨fun i hi1 hi2 hc => h1 i hi1 hi2 (Equiv.Perm.ext fun a => by rw [Equiv.Perm.coe_pow, hc]; rfl),
      by simpa [Equiv.Perm.coe_pow] using congrArg (fun g : Equiv.Perm α => (g : α → α)) h2⟩
  · exact ⟨fun i hi1 hi2 hc => h1 i hi1 hi2 (by simpa [Equiv.Perm.coe_pow] using congrArg (fun g : Equiv.Perm α => (g : α → α)) hc),
      Equiv.Perm.ext fun a => by rw [Equiv.Perm.coe_pow, h2]; rfl⟩

theorem dartsLA1 (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E) :
    ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) = dart1OfFan V E :=
  (finite_dart1_fan hfan).coe_toFinset

theorem coe_darts_hypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ((fanHyp hfan).darts : Set (V3 × V3)) = dart1OfFan V E :=
  dartsLA1 x V E hfan

theorem mem_darts_hypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    d ∈ (fanHyp hfan).darts ↔ d ∈ dart1OfFan V E := by
  rw [← Finset.mem_coe, coe_darts_hypermapOfFan hfan]

private theorem apply_nodeMap_hypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    (fanHyp hfan).nodeMap d = if d ∈ dart1OfFan V E then nFanPair x V E d else d := by
  show (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan x V E hfan)) d = _
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

private theorem apply_faceMap_hypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    (fanHyp hfan).faceMap d = if d ∈ dart1OfFan V E then fFanPair x V E d else d := by
  show (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan x V E hfan)) d = _
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

private theorem apply_edgeMap_hypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    (fanHyp hfan).edgeMap d = if d ∈ dart1OfFan V E then eFanPair V E d else d := by
  show (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan x V E hfan)) d = _
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

/-! ## §1 Definitional twins -/

theorem azimCycle_eq_azimCycle_p3 (W : Set V3) (v w p : V3) :
    azimCycle W v w p = azimCycle_p3 W v w p := rfl

theorem EE_eq_EE_p3 {α : Type*} (v : α) (S : Set (Set α)) : EE v S = EE_p3 v S := rfl

theorem azimCycle_p4_eq_azimCycle_p3 (W : Set V3) (v u w : V3) :
    azimCycle_p4 W v u w = azimCycle_p3 W v u w := rfl

theorem EE_p4_eq_EE_p3 (v : V3) (S : Set (Set V3)) : EE_p4 v S = EE_p3 v S := rfl

theorem ordPairs_p4_eq_ordPairs_p3 (E : Set (Set V3)) : ordPairs_p4 E = ordPairs_p3 E := rfl

theorem selfPairs_p4_eq_selfPairs_p3 (E : Set (Set V3)) (V : Set V3) :
    selfPairs_p4 E V = selfPairs_p3 E V := rfl

theorem dartsOfHyp_p4_eq_dartsOfHyp_p3 (E : Set (Set V3)) (V : Set V3) :
    dartsOfHyp_p4 E V = dartsOfHyp_p3 E V := rfl

theorem eeOfHyp_p4_eq_eeOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (p : V3 × V3) :
    eeOfHyp_p4 x V E p = eeOfHyp_p3 x V E p := rfl

theorem nnOfHyp_p4_eq_nnOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (p : V3 × V3) :
    nnOfHyp_p4 x V E p = nnOfHyp_p3 x V E p := rfl

/-! ## §2 Function-level master bridge: HYP maps = hypermapOfFan maps -/

theorem eeOfHyp_p3_eq_edgeMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    eeOfHyp_p3 x V E d = (fanHyp hfan).edgeMap d := by
  rw [apply_edgeMap_hypermapOfFan hfan d]; unfold eeOfHyp_p3
  by_cases hd : d ∈ dart1OfFan V E
  · have hD : d ∈ dartsOfHyp_p3 E V := Set.mem_union_left _ hd
    simp only [hd, hD, ↓reduceIte]; rfl
  · simp only [hd, ↓reduceIte]
    split_ifs with hD
    · rcases hD with hord | hself
      · exact absurd (hord : d ∈ dart1OfFan V E) hd
      · exact Prod.ext hself.1.symm hself.1
    · rfl

theorem nnOfHyp_p3_eq_nodeMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    nnOfHyp_p3 x V E d = (fanHyp hfan).nodeMap d := by
  rw [apply_nodeMap_hypermapOfFan hfan d]; unfold nnOfHyp_p3
  by_cases hd : d ∈ dart1OfFan V E
  · have hD : d ∈ dartsOfHyp_p3 E V := Set.mem_union_left _ hd
    simp only [hd, hD, ↓reduceIte,
      AZIM_CYCLE_EQ_SIGMA_FAN hfan ((properties_of_setOfEdge_fan x V E d.1 d.2 hfan).mp hd)]
    rfl
  · simp only [hd, ↓reduceIte]
    split_ifs with hD
    · rcases hD with hord | hself
      · exact absurd (hord : d ∈ dart1OfFan V E) hd
      · rw [W_SUBSET_SINGLETON_IMP_IDE (W := EE_p3 d.1 E) (p := d.2) (v := x) (w := d.1)
          (fun w hw => by rw [hself.2.2] at hw; exact False.elim hw), Prod.mk.eta]
    · rfl

theorem ffOfHyp_p3_eq_faceMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    ffOfHyp_p3 x V E d = (fanHyp hfan).faceMap d := by
  rw [apply_faceMap_hypermapOfFan hfan d]; unfold ffOfHyp_p3
  by_cases hd : d ∈ dart1OfFan V E
  · have hD : d ∈ dartsOfHyp_p3 E V := Set.mem_union_left _ hd
    have hw : {d.2, d.1} ∈ E := Set.pair_comm d.1 d.2 ▸ hd
    simp only [hd, hD, ↓reduceIte,
      IVS_AZIM_EQ_INVERSE_SIGMA_FAN hfan hw, inverse_sigma_fan_eq_inverse1 hfan hw]
    rfl
  · simp only [hd, ↓reduceIte]
    split_ifs with hD
    · rcases hD with hord | hself
      · exact absurd (hord : d ∈ dart1OfFan V E) hd
      · rw [show EE_p3 d.2 E = ∅ by rw [← hself.1]; exact hself.2.2, IVS_AZIM_EMPTY_IDE]
        exact Prod.ext hself.1.symm hself.1
    · rfl

theorem ffOfHyp_p3_eq_faceMap_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ffOfHyp_p3 x V E = ((fanHyp hfan).faceMap : V3 × V3 → V3 × V3) :=
  funext (ffOfHyp_p3_eq_faceMap hfan)

theorem ffOfHyp_p3_eq_faceMapLA1_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ffOfHyp_p3 x V E = ⇑(@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) :=
  ffOfHyp_p3_eq_faceMap_fun hfan

theorem nnOfHyp_p3_eq_nodeMap_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    nnOfHyp_p3 x V E = ((fanHyp hfan).nodeMap : V3 × V3 → V3 × V3) :=
  funext (nnOfHyp_p3_eq_nodeMap hfan)

theorem eeOfHyp_p3_eq_edgeMap_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    eeOfHyp_p3 x V E = ((fanHyp hfan).edgeMap : V3 × V3 → V3 × V3) :=
  funext (eeOfHyp_p3_eq_edgeMap hfan)

theorem eeOfHyp_p3_eq_edgeMapLA1_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    eeOfHyp_p3 x V E = ⇑(@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) :=
  eeOfHyp_p3_eq_edgeMap_fun hfan

theorem nnOfHyp_p3_eq_nodeMapLA1_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    nnOfHyp_p3 x V E = ⇑(@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) :=
  nnOfHyp_p3_eq_nodeMap_fun hfan

/-! ## §3 Iterate and orbit transports -/

theorem iter_faceMap_eq_iter_ffOfHyp {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (k : ℕ) (d : V3 × V3) :
    ((fanHyp hfan).faceMap : V3 × V3 → V3 × V3)^[k] d = (ffOfHyp_p3 x V E)^[k] d := by
  rw [ffOfHyp_p3_eq_faceMap_fun hfan]

theorem iter_nodeMap_eq_iter_nnOfHyp {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (k : ℕ) (d : V3 × V3) :
    ((fanHyp hfan).nodeMap : V3 × V3 → V3 × V3)^[k] d = (nnOfHyp_p3 x V E)^[k] d := by
  rw [nnOfHyp_p3_eq_nodeMap_fun hfan]

theorem orbitMap_faceMap_eq_orbitF {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    orbitMap (fanHyp hfan).faceMap d = orbitF_p3 (ffOfHyp_p3 x V E) d := by
  ext y; simp only [orbitMap, orbitF_p3, Equiv.Perm.coe_pow, iter_faceMap_eq_iter_ffOfHyp hfan]

theorem orbitMap_LA1faceMap_eq_orbitF {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d = orbitF_p3 (ffOfHyp_p3 x V E) d :=
  orbitMap_faceMap_eq_orbitF hfan d

theorem N_HYP_TO_AZIM_CYCLE {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {u v : V3} (huv : (u, v) ∈ dartsOfHyp_p3 E V) (n : ℕ) :
    (nnOfHyp_p3 x V E)^[n] (u, v) = (u, (azimCycle (EE u E) x u)^[n] v) :=
  N_HYP_TO_AZIM_CYCLE_LEM hfan huv n

theorem ITER_AZIM_CYCLE_EQ_ITER_SIGMA' {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hv : {v, u} ∈ E) (a : V3) (ha : a ∈ EE v E) (n : ℕ) :
    (azimCycle (EE v E) x v)^[n] a = (sigmaFan x V E v)^[n] a :=
  ITER_AZIM_CYCLE_EQ_ITER_SIGMA (x := x) (V := V) (E := E) (v := v) (u := u)
    hfan hv (a := a) ha n

theorem iter_ffOfHyp_eq_iter_fFanPair {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (k : ℕ) :
    (ffOfHyp_p3 x V E)^[k] d = (fFanPair x V E)^[k] d := by
  have hmem : ∀ i : ℕ, (fFanPair x V E)^[i] d ∈ dart1OfFan V E := by
    intro i; induction i with
    | zero => exact hd
    | succ j ih => rw [Function.iterate_succ_apply']; exact fFanPair_mem_dart1 hfan ih
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ffOfHyp_p3_eq_faceMap hfan, apply_faceMap_hypermapOfFan hfan, ih]
    simp only [hmem j, ↓reduceIte]

/-! ## §4 `azimInFan` and `wedgeInFanGe` rendering bridges -/

theorem sigmaFan_univ_eq {V : Set V3} {E : Set (Set V3)} (hsub : ⋃₀ E ⊆ V) (v u : V3) :
    sigmaFan 0 Set.univ E v u = sigmaFan 0 V E v u := by
  have h2 : setOfEdge v Set.univ E = setOfEdge v V E := by
    ext w; simp only [setOfEdge, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    exact ⟨fun hw => ⟨hw, hsub (Set.mem_sUnion.mpr ⟨{v, w}, hw, by simp⟩)⟩, fun hw => hw.1⟩
  simp only [sigmaFan, h2]

theorem azimInFan_eq_azimInFan_p3 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    azimInFan d E = azimInFan_p3 d E := by
  have hu := (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd
  unfold azimInFan azimInFan_p3
  rw [show ee d.1 E = EE_p3 d.1 E from rfl, AZIM_CYCLE_EQ_SIGMA_FAN hfan hu,
    sigmaFan_univ_eq hfan.1]

theorem wedgeInFanGe_eq_wedgeInFanGe_p3 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    wedgeInFanGe d E = wedgeInFanGe_p3 d E := by
  have hu := (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd
  unfold wedgeInFanGe wedgeInFanGe_p3
  rw [show ee d.1 E = EE_p3 d.1 E from rfl, AZIM_CYCLE_EQ_SIGMA_FAN hfan hu,
    sigmaFan_univ_eq hfan.1]
  rfl

/-! ## §5 The HYP hypermap of a fan -/

theorem comp_of_hyp_eq_id {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    eeOfHyp_p3 x V E (nnOfHyp_p3 x V E (ffOfHyp_p3 x V E d)) = d := by
  rw [eeOfHyp_p3_eq_edgeMap hfan, nnOfHyp_p3_eq_nodeMap hfan, ffOfHyp_p3_eq_faceMap hfan]
  simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun (fanHyp hfan).comp_eq_one d

theorem exists_hypHyp_of_fan {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := by
  have hfin := finite_dartsOfHyp_of_fan hfan
  have hcoe : (↑hfin.toFinset : Set (V3 × V3)) = dartsOfHyp_p3 E V := hfin.coe_toFinset
  have hBre := bijOn_res hcoe (permutesF_bijOn (EE_OF_HYP_PERMUTES_DARTS x V E) hfin)
  have hBrn := bijOn_res hcoe (permutesF_bijOn (FAN_IMP_NN_OF_HYP_PERMUTES_DARTS hfan) hfin)
  have hBrf := bijOn_res hcoe (permutesF_bijOn (FAN_IMP_FACE_MAP_PERMUTES_DARTS hfan) hfin)
  have ext_eq : ∀ {g : V3 × V3 → V3 × V3} (hB : Set.BijOn (Kepler.Text.Fan.res g hfin.toFinset) _ _)
      (hoff : ∀ d, d ∉ dartsOfHyp_p3 E V → g d = d),
      (extendPerm hfin.toFinset g hB : V3 × V3 → V3 × V3) = g := fun hB hoff => by
    funext d; simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    split_ifs with hd
    · rfl
    · exact (hoff d hd).symm
  have hHe := ext_eq hBre fun d hd => by simp [eeOfHyp_p3, hd]
  have hHn := ext_eq hBrn fun d hd => by simp [nnOfHyp_p3, hd]
  have hHf := ext_eq hBrf fun d hd => by simp [ffOfHyp_p3, hd]
  exact ⟨
    { darts := hfin.toFinset
      edgeMap := extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre
      nodeMap := extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn
      faceMap := extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf
      edgeMap_permutes := extendPerm_permutes
      nodeMap_permutes := extendPerm_permutes
      faceMap_permutes := extendPerm_permutes
      comp_eq_one := Equiv.Perm.ext fun d => by
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hHe, hHn, hHf]
        exact comp_of_hyp_eq_id hfan d },
    hcoe, hHe, hHn, hHf⟩

/-! ## §5.5 W1 core: `localFan_p3` ⇒ 2-regular -/

section W1Core

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

theorem w1_nnFst (z : V3 × V3) : (nnOfHyp_p3 0 V E z).1 = z.1 := by
  unfold nnOfHyp_p3; split <;> rfl

theorem w1_nn_apply (V : Set V3) {E : Set (Set V3)} {a b : V3} (hab : {a, b} ∈ E) :
    nnOfHyp_p3 0 V E (a, b) = (a, azimCycle_p3 (EE_p3 a E) 0 a b) := by
  simp only [nnOfHyp_p3, IN_E_IMP_IMP_IN_DARTS (V := V) hab, ↓reduceIte]

theorem w1NoIso_p35 (h : localFan_p3 V E FF) : ∀ u ∈ V, EE_p3 u E ≠ ∅ := by
  obtain ⟨H, hdarts, _, hnode, hface, _, ⟨x, hx, _⟩, hdih⟩ := h
  have hcard := hdih.1; have horb := hdih.2.1
  have hcardPos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
  intro u hu hEu
  have hselfD : (u, u) ∈ dartsOfHyp_p3 E V := Set.mem_union_right _ ⟨rfl, hu, hEu⟩
  have hselfF : (u, u) ∈ H.darts := Finset.mem_coe.mp (hdarts ▸ hselfD)
  have hfixF : (H.faceMap : V3 × V3 → V3 × V3) (u, u) = (u, u) := by
    simp only [hface, ffOfHyp_p3, hselfD, ↓reduceIte, ivsAzimCycle_p3, hEu]
  have hfixN : (H.nodeMap : V3 × V3 → V3 × V3) (u, u) = (u, u) := by
    simp only [hnode, nnOfHyp_p3, hselfD, ↓reduceIte]
    rw [W_SUBSET_SINGLETON_IMP_IDE (by rw [hEu]; exact Set.empty_subset _) 0 _]
  have h2 := horb (u, u) hselfF
  rw [show H.face (u, u) = {(u, u)} from orbitMap_eq_singleton (f := H.faceMap) hfixF,
    Set.image_singleton, hfixN, Set.union_singleton] at h2
  have hcard1 : H.darts.card = 1 := by
    have hnc := Set.ncard_coe_finset H.darts; rw [h2] at hnc; simpa using hnc.symm
  omega

theorem w1_azim3 (hfan : Fan.FAN 0 V E) {v u0 s q : V3}
    (hu0E : {v, u0} ∈ E) (hsE : {v, s} ∈ E) (hqE : {v, q} ∈ E)
    (hmin1 : azim 0 v u0 s ≤ azim 0 v u0 q)
    (hmin2 : azim 0 v s u0 ≤ azim 0 v s q)
    (hsne : s ≠ u0) : False := by
  have hadd := Fan.sum2_azim_fan hfan hu0E hsE hqE hmin1
  have hzero : azim 0 v u0 s ≠ 0 := fun hzz =>
    hsne (Fan.unique_azim0_point_fan hfan hu0E hsE hzz).symm
  have hcomp : azim 0 v s u0 = 2 * Real.pi - azim 0 v u0 s := by
    simp only [azim_compl (Fan.fan_not_collinear hfan hu0E) (Fan.fan_not_collinear hfan hsE),
      hzero, ↓reduceIte]
  have hlt := azim_lt_two_pi (v := 0) (w := v) (w1 := u0) (w2 := q)
  linarith

theorem w1SigmaBnd_p35 (h : localFan_p3 V E FF) : ∀ u ∈ V, (EE_p3 u E).ncard ≤ 2 := by
  obtain ⟨H, _, _, hnode, _, hfan, _, hdih⟩ := id h
  have hnnSq : ∀ d : V3 × V3, (⇑H.nodeMap) ((⇑H.nodeMap) d) = d := fun d => by
    simpa [Function.iterate_succ] using congrFun hdih.2.2.2.2.2 d
  intro v hv
  have hEEsoe : EE_p3 v E = Fan.setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  obtain ⟨u0, hu0⟩ := Set.ne_empty_iff_nonempty.mp (w1NoIso_p35 h v hv)
  have hu0soe : u0 ∈ Fan.setOfEdge v V E := hEEsoe ▸ hu0
  by_cases hcA : EE_p3 v E ⊆ {u0}
  · exact (Set.ncard_le_ncard hcA (Set.finite_singleton u0)).trans (by simp)
  · have hneU : Fan.setOfEdge v V E ≠ {u0} := fun he => hcA fun q hq => by
      simpa [he] using (hEEsoe ▸ hq : q ∈ Fan.setOfEdge v V E)
    obtain ⟨hsm, hsne, hsmin⟩ := Fan.SIGMA_FAN hneU hfan hu0soe
    set s : V3 := Fan.sigmaFan 0 V E v u0
    have hstep1 : (⇑H.nodeMap) (v, u0) = (v, s) := by
      rw [hnode, w1_nn_apply V hu0, AZIM_CYCLE_EQ_SIGMA_FAN hfan hu0soe]
    have key := hnnSq (v, u0)
    rw [hstep1, hnode, w1_nn_apply V hsm.1] at key
    have hsf2 : Fan.sigmaFan 0 V E v s = u0 :=
      (AZIM_CYCLE_EQ_SIGMA_FAN hfan hsm).symm.trans (congrArg Prod.snd key)
    have hneS : Fan.setOfEdge v V E ≠ {s} := fun he =>
      hsne (show u0 = s by simpa [he] using hu0soe).symm
    obtain ⟨-, -, hsmin2⟩ := Fan.SIGMA_FAN hneS hfan hsm
    rw [hsf2] at hsmin2
    have hsub2 : EE_p3 v E ⊆ {u0, s} := fun q hq => by
      by_cases hqu : q = u0
      · exact hqu ▸ Set.mem_insert u0 {s}
      · by_cases hqs : q = s
        · exact hqs ▸ Set.mem_insert_of_mem u0 rfl
        · exact False.elim (w1_azim3 hfan hu0 hsm.1 hq
            (hsmin q (hEEsoe ▸ hq) hqu) (hsmin2 q (hEEsoe ▸ hq) hqs) hsne)
    exact (Set.ncard_le_ncard hsub2 (Set.toFinite _)).trans (by
      rw [Set.ncard_insert_of_notMem (by simpa using hsne.symm) (Set.finite_singleton s),
        Set.ncard_singleton])

theorem w1TwoLe_p35 (h : localFan_p3 V E FF) : ∀ u ∈ V, 2 ≤ (EE_p3 u E).ncard := by
  have hnoIso := w1NoIso_p35 h
  obtain ⟨H, hdarts, _, hnode, _, _, ⟨x, hx, hFF⟩, hdih⟩ := h
  have hcard := hdih.1; have horb := hdih.2.1
  have hfinFF : FF.Finite := H.darts.finite_toSet.subset (hFF ▸ H.face_subset_darts hx)
  have hbelt : (↑H.darts : Set (V3 × V3)) = FF ∪ ((⇑H.nodeMap) '' FF) := by
    have := horb x hx; rwa [← hFF] at this
  have hninj : Function.Injective (⇑H.nodeMap) := Equiv.injective _
  have hdisj : FF ∩ ((⇑H.nodeMap) '' FF) = ∅ := by
    have hun := Set.ncard_union_add_ncard_inter FF ((⇑H.nodeMap) '' FF) hfinFF
      (hfinFF.image (⇑H.nodeMap))
    rw [← hbelt, Set.ncard_coe_finset, hninj.injOn.ncard_image] at hun
    exact (Set.ncard_eq_zero (hfinFF.subset Set.inter_subset_left)).mp (by omega)
  intro v hv
  obtain ⟨u0, hu0⟩ := Set.ne_empty_iff_nonempty.mp (hnoIso v hv)
  set Sv := {d : V3 × V3 | d ∈ (↑H.darts : Set (V3 × V3)) ∧ d.1 = v}
  set Tv := {d : V3 × V3 | d ∈ FF ∧ d.1 = v}
  have hcardSv : Sv.ncard = (EE_p3 v E).ncard := by
    have hSvimg : Sv = (fun w : V3 => (v, w)) '' EE_p3 v E := by
      ext ⟨dv, dw⟩; simp only [Sv, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hd, rfl⟩
        rcases (hdarts ▸ hd : (dv, dw) ∈ dartsOfHyp_p3 E V) with hord | hself
        · exact ⟨dw, hord, rfl⟩
        · exact absurd hself.2.2 (hnoIso dv hv)
      · rintro ⟨w, hw, h⟩; injection h with h1 h2; subst h1 h2
        exact ⟨hdarts ▸ Set.mem_union_left _ hw, rfl⟩
    rw [hSvimg]; exact Set.InjOn.ncard_image fun _ _ _ _ h => by simpa using h
  have hsplit : Sv = Tv ∪ ((⇑H.nodeMap) '' Tv) := by
    ext d; simp only [Sv, Tv, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hd, hd1⟩
      rcases (hbelt ▸ hd : d ∈ FF ∪ (⇑H.nodeMap) '' FF) with hF | ⟨z, hzF, rfl⟩
      · exact Or.inl ⟨hF, hd1⟩
      · exact Or.inr ⟨z, ⟨hzF, by rw [hnode, w1_nnFst] at hd1; exact hd1⟩, rfl⟩
    · rintro (⟨hF, hd1⟩ | ⟨z, ⟨hzF, hz1⟩, rfl⟩)
      · exact ⟨hbelt ▸ Or.inl hF, hd1⟩
      · exact ⟨hbelt ▸ Or.inr ⟨z, hzF, rfl⟩, by rw [hnode, w1_nnFst]; exact hz1⟩
  have hdisjT : Tv ∩ ((⇑H.nodeMap) '' Tv) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun d ⟨hdT, z, hzT, hzd⟩ => by
      have hm : d ∈ FF ∩ (⇑H.nodeMap) '' FF := ⟨hdT.1, z, hzT.1, hzd⟩
      rw [hdisj] at hm; exact hm
  have hTvfin : Tv.Finite := hfinFF.subset fun _ hd => hd.1
  have hunT := Set.ncard_union_add_ncard_inter Tv ((⇑H.nodeMap) '' Tv) hTvfin
    (hTvfin.image (⇑H.nodeMap))
  rw [← hsplit, hcardSv, hdisjT, Set.ncard_empty, hninj.injOn.ncard_image] at hunT
  have hTvne : Tv.Nonempty := by
    have hin : (v, u0) ∈ Tv ∪ ((⇑H.nodeMap) '' Tv) :=
      hsplit ▸ ⟨hdarts ▸ Set.mem_union_left _ hu0, rfl⟩
    rcases hin with hT | ⟨z, hzT, _⟩
    · exact ⟨(v, u0), hT⟩
    · exact ⟨z, hzT⟩
  have hTv1 : 1 ≤ Tv.ncard := (Set.ncard_pos hTvfin).mpr hTvne
  omega

theorem localFanLA3TwoNbr_p35 (h : localFan_p3 V E FF) : ∀ u ∈ V, (EE_p3 u E).ncard = 2 :=
  fun v hv => le_antisymm (w1SigmaBnd_p35 h v hv) (w1TwoLe_p35 h v hv)

end W1Core

/-! ## §6 Master face-data extraction and converses -/

theorem localFan_data {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) :
    FAN 0 V E ∧
    ∃ d ∈ dart1OfFan V E,
      FF = orbitF_p3 (ffOfHyp_p3 0 V E) d ∧
      FF = orbitMap (fanHyp h.1).faceMap d ∧
      FF ⊆ dart1OfFan V E ∧
      FF.Finite ∧
      (dart1OfFan V E).ncard = 2 * FF.ncard ∧
      hasOrders_p4 (ffOfHyp_p3 0 V E) FF.ncard ∧
      hasOrders_p4 (eeOfHyp_p3 0 V E) 2 ∧
      hasOrders_p4 (nnOfHyp_p3 0 V E) 2 ∧
      ∀ y ∈ dart1OfFan V E,
        orbitF_p3 (ffOfHyp_p3 0 V E) y ∪
          (nnOfHyp_p3 0 V E) '' orbitF_p3 (ffOfHyp_p3 0 V E) y = dart1OfFan V E := by
  obtain ⟨hfan, x, hx, hFF, ⟨hcard, horb, hof, hoe, hon⟩, -⟩ := h
  have hsub : FF ⊆ dart1OfFan V E := hFF ▸
    (orbitMap_subset_of_permutesOn (hypermapOfFan 0 V E hfan).faceMap_permutes hx).trans
      (dartsLA1 0 V E hfan).subset
  refine ⟨hfan, x, (mem_darts_hypermapOfFan hfan x).mp hx,
    by rw [hFF, orbitMap_LA1faceMap_eq_orbitF hfan x], hFF, hsub, (finite_dart1_fan hfan).subset hsub,
    by rw [← dartsLA1 0 V E hfan, Set.ncard_coe_finset]; exact hcard,
    by rw [ffOfHyp_p3_eq_faceMapLA1_fun hfan]; exact (hasOrders_iff_hasOrders_p4 _ _).mp hof,
    by rw [eeOfHyp_p3_eq_edgeMapLA1_fun hfan]; exact (hasOrders_iff_hasOrders_p4 _ _).mp hoe,
    by rw [nnOfHyp_p3_eq_nodeMapLA1_fun hfan]; exact (hasOrders_iff_hasOrders_p4 _ _).mp hon,
    fun y hy => by
      rw [← orbitMap_LA1faceMap_eq_orbitF hfan y, nnOfHyp_p3_eq_nodeMapLA1_fun hfan,
        ← dartsLA1 0 V E hfan]
      exact horb y ((mem_darts_hypermapOfFan hfan y).mpr hy)⟩

theorem Dih2k_of_dih2k_p3 {k : ℕ} {H H2 : Hypermap (V3 × V3)}
    (hdart : H.darts = H2.darts)
    (hface : ((H2.faceMap : V3 × V3 → V3 × V3)) = ⇑H.faceMap)
    (hnode : ((H2.nodeMap : V3 × V3 → V3 × V3)) = ⇑H.nodeMap)
    (hedge : ((H2.edgeMap : V3 × V3 → V3 × V3)) = ⇑H.edgeMap)
    (h : Dih2k H k) : Dih2k H2 k := by
  obtain ⟨hcard, horb, hof, hoe, hon⟩ := h
  refine ⟨hdart ▸ hcard, fun d hd => ?_,
    Equiv.Perm.ext (congrFun hface) ▸ hof,
    Equiv.Perm.ext (congrFun hedge) ▸ hoe,
    Equiv.Perm.ext (congrFun hnode) ▸ hon⟩
  have hb := horb d (hdart ▸ hd)
  rw [hdart, ← orbitMap_congr hface d, hnode.symm] at hb
  exact hb

theorem dih2k_p3_of_Dih2k {H H' : Hypermap (V3 × V3)} {k : ℕ}
    (hdart : H.darts = H'.darts)
    (hface : ((H.faceMap : V3 × V3 → V3 × V3)) = ⇑H'.faceMap)
    (hnode : ((H.nodeMap : V3 × V3 → V3 × V3)) = ⇑H'.nodeMap)
    (hedge : ((H.edgeMap : V3 × V3 → V3 × V3)) = ⇑H'.edgeMap)
    (h : Dih2k H k) : dih2k_p3 H' k := by
  obtain ⟨hcard, horb, hof, hoe, hon⟩ := h
  refine ⟨hdart ▸ hcard, fun d hd => ?_,
    hface ▸ (hasOrders_iff_hasOrders_p4 _ _).mp hof,
    hedge ▸ (hasOrders_iff_hasOrders_p4 _ _).mp hoe,
    hnode ▸ (hasOrders_iff_hasOrders_p4 _ _).mp hon⟩
  rw [← hdart, show H'.face d = orbitMap H'.faceMap d from rfl, ← orbitMap_congr hface d, ← hnode]
  exact (horb d (hdart ▸ hd)).symm

theorem LocalFan.of_localFan_p3 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) (hno : dartsOfHyp_p3 E V = dart1OfFan V E) :
    LocalFan V E FF := by
  have hkeep := h
  obtain ⟨H, hdarts, hedge, hnode, hface, hfan, ⟨x, hx, hFF⟩, hdih⟩ := h
  have hcoF := hface.trans (ffOfHyp_p3_eq_faceMapLA1_fun hfan)
  have hcoN := hnode.trans (nnOfHyp_p3_eq_nodeMapLA1_fun hfan)
  have hcoE := hedge.trans (eeOfHyp_p3_eq_edgeMapLA1_fun hfan)
  have hDartF : @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) = H.darts :=
    Finset.coe_injective ((dartsLA1 0 V E hfan).trans (hno.symm.trans hdarts.symm))
  refine ⟨hfan, x, hDartF ▸ hx, hFF ▸ orbitMap_congr hcoF x,
    ⟨hDartF ▸ hdih.1, fun d hd => by
      rw [hDartF, ← hcoN, ← orbitMap_congr hcoF d]; exact (hdih.2.1 d (hDartF ▸ hd)).symm,
      (hasOrders_iff_hasOrders_p4 _ _).mpr (hcoF ▸ hdih.2.2.1),
      (hasOrders_iff_hasOrders_p4 _ _).mpr (hcoE ▸ hdih.2.2.2.1),
      (hasOrders_iff_hasOrders_p4 _ _).mpr (hcoN ▸ hdih.2.2.2.2)⟩,
    fun u hu => localFanLA3TwoNbr_p35 hkeep u hu⟩

/-! ## §8 `_p2`↔`_p3` vocabulary bridges and `localFan_p3.of_LocalFan` -/

theorem azimCycle_p2_eq_azimCycle_p3 (W : Set V3) (v w p : V3) :
    azimCycle_p2 W v w p = azimCycle_p3 W v w p := rfl

theorem ivsAzimCycle_p2_eq_ivsAzimCycle_p3 (W : Set V3) (v0 v w : V3) :
    ivsAzimCycle_p2 W v0 v w = ivsAzimCycle_p3 W v0 v w := rfl

theorem EE_p2_eq_EE_p3 {α : Type*} (v : α) (S : Set (Set α)) : EE_p2 v S = EE_p3 v S := rfl

theorem ordPairs_p2_eq_ordPairs_p3 {α : Type*} (E : Set (Set α)) :
    ordPairs_p2 E = ordPairs_p3 E := rfl

theorem selfPairs_p2_eq_selfPairs_p3 {α : Type*} (E : Set (Set α)) (V : Set α) :
    selfPairs_p2 E V = selfPairs_p3 E V := rfl

theorem dartsOfHyp_p2_eq_dartsOfHyp_p3 {α : Type*} (E : Set (Set α)) (V : Set α) :
    dartsOfHyp_p2 E V = dartsOfHyp_p3 E V := rfl

theorem eeOfHyp_p2_eq_eeOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    eeOfHyp_p2 x V E d = eeOfHyp_p3 x V E d := rfl

theorem nnOfHyp_p2_eq_nnOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    nnOfHyp_p2 x V E d = nnOfHyp_p3 x V E d := rfl

theorem ffOfHyp_p2_eq_ffOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    ffOfHyp_p2 x V E d = ffOfHyp_p3 x V E d := rfl

theorem hasOrders_p2_iff_hasOrders_p3 {α : Type*} (f : α → α) (k : ℕ) :
    hasOrders_p2 f k ↔ hasOrders_p3 f k := Iff.rfl

theorem dih2k_p2_iff_dih2k_p3 {α : Type*} [DecidableEq α] (H : Hypermap α) (k : ℕ) :
    dih2k_p2 H k ↔ dih2k_p3 H k := Iff.rfl

theorem hno_of_no_isolated {V : Set V3} {E : Set (Set V3)}
    (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : dartsOfHyp_p3 E V = dart1OfFan V E := by
  ext d; simp only [dartsOfHyp_p3, ordPairs_p3, selfPairs_p3, dart1OfFan, Set.mem_union,
    Set.mem_ofPred_eq]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨_, hd1V, hE⟩)
  · exact h
  · obtain ⟨w, hw⟩ := hedge d.1 hd1V
    have hw' : w ∈ EE_p3 d.1 E := hw
    rw [hE] at hw'; exact False.elim hw'

theorem hno_p2_of_no_isolated {V : Set V3} {E : Set (Set V3)}
    (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : dartsOfHyp_p2 E V = dart1OfFan V E :=
  hno_of_no_isolated hedge

theorem localFan_p3.of_LocalFan {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hno : dartsOfHyp_p3 E V = dart1OfFan V E) :
    localFan_p3 V E FF := by
  obtain ⟨_, d, hd1, hFFo, _, _, _, _, hoff, hofe, honn, horb⟩ := localFan_data h
  obtain ⟨hfan, _, _, _, hD, _⟩ := h
  obtain ⟨H, hdarts, hedge, hnode, hface⟩ := exists_hypHyp_of_fan hfan
  have hcoe : (↑H.darts : Set (V3 × V3)) = dart1OfFan V E := hdarts.trans hno
  have hfaceOrb : ∀ y : V3 × V3, H.face y = orbitF_p3 (ffOfHyp_p3 0 V E) y := fun y => by
    ext z; simp only [Hypermap.face, orbitMap, orbitF_p3, Equiv.Perm.coe_pow, hface]
  refine ⟨H, hdarts, hedge, hnode, hface, hfan,
    ⟨d, Finset.mem_coe.mp (hdarts ▸ Set.mem_union_left _ hd1), by rw [hfaceOrb d, hFFo]⟩,
    ⟨?_, fun y hy => ?_, hface ▸ hoff, hedge ▸ hofe, hnode ▸ honn⟩⟩
  · have hHeq : H.darts = @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan 0 V E hfan) :=
      Finset.coe_injective (hcoe.trans (dartsLA1 0 V E hfan).symm)
    exact hHeq ▸ hD.1
  · rw [hcoe, hnode, hfaceOrb y]; exact (horb y (hcoe ▸ hy)).symm

theorem localFan_p2_iff_localFan_p3 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} :
    localFan_p2 V E FF ↔ localFan_p3 V E FF := Iff.rfl

theorem localFan_p2.of_localFan_p3 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) : localFan_p2 V E FF := h

theorem localFan_p3.of_localFan_p2 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) : localFan_p3 V E FF := h

theorem localFan_p2.of_LocalFan {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hno : dartsOfHyp_p3 E V = dart1OfFan V E) :
    localFan_p2 V E FF :=
  localFan_p3.of_LocalFan h hno

theorem localFan_p3.of_LocalFan_noIso {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : localFan_p3 V E FF :=
  localFan_p3.of_LocalFan h (hno_of_no_isolated hedge)

theorem localFan_p2.of_LocalFan_noIso {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : localFan_p2 V E FF :=
  localFan_p2.of_LocalFan h (hno_of_no_isolated hedge)

theorem localFanEquiv_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} :
    LocalFan V E FF ↔ localFan_p3 V E FF := by
  constructor
  · rintro ⟨hfan, x0, hx0, hFF0, hD0, h2reg⟩
    refine localFan_p3.of_LocalFan ⟨hfan, x0, hx0, hFF0, hD0, h2reg⟩ (hno_of_no_isolated fun u hu => ?_)
    have h2 := h2reg u hu
    exact Set.ne_empty_iff_nonempty.mp fun hE : ee u E = ∅ => by rw [hE, Set.ncard_empty] at h2; omega
  · intro h3
    refine LocalFan.of_localFan_p3 h3 (hno_of_no_isolated fun u hu => ?_)
    have h2 := localFanLA3TwoNbr_p35 h3 u hu
    exact Set.ne_empty_iff_nonempty.mp fun hE : EE_p3 u E = ∅ => by rw [hE, Set.ncard_empty] at h2; omega

/-! ## §9 `_p4`-consumer corollaries -/

theorem face_p4_eq_orbitMap
    (H : @Hypermap (V3 × V3) (fun a b => instDecidableEqProd a b))
    (p : V3 × V3)
    (hp : p ∈ (@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b) H :
      Finset (V3 × V3))) :
    face_p4 H p =
      orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b) H) p := by
  ext y; refine ⟨fun ⟨_, n, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ => ⟨?_, n, hn⟩⟩
  rw [← hn]
  exact Finset.mem_coe.mp
    ((@Hypermap.faceMap_permutes (V3 × V3) (fun a b => instDecidableEqProd a b) H).pow_apply_mem n hp)

theorem dih2k_p4_iff_Dih2k
    (H : @Hypermap (V3 × V3) (fun a b => instDecidableEqProd a b)) (k : ℕ) :
    dih2k_p4 H k ↔ @Dih2k (V3 × V3) (fun a b => instDecidableEqProd a b) H k := by
  constructor <;> rintro ⟨hcard, horb, hof, hoe, hon⟩
  · exact ⟨hcard, fun d hd => by rw [← face_p4_eq_orbitMap H d hd]; exact (horb d hd).symm,
      (hasOrders_iff_hasOrders_p4 _ _).mpr hof, (hasOrders_iff_hasOrders_p4 _ _).mpr hoe,
      (hasOrders_iff_hasOrders_p4 _ _).mpr hon⟩
  · exact ⟨hcard, fun p hp => by rw [face_p4_eq_orbitMap H p hp]; exact (horb p hp).symm,
      (hasOrders_iff_hasOrders_p4 _ _).mp hof, (hasOrders_iff_hasOrders_p4 _ _).mp hoe,
      (hasOrders_iff_hasOrders_p4 _ _).mp hon⟩

theorem hyp_p4_of_fan {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    hyp_p4 x V E = Fan.hypermapOfFan x V E hfan := by
  simp [hyp_p4, hfan]

theorem localFan_p4_of_LocalFan {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) : localFan_p4 V E FF := by
  obtain ⟨hfan, x, hx, hFF, hD, _⟩ := h
  rw [localFan_p4]; refine ⟨hfan, ⟨x, ?_, ?_⟩, ?_⟩
  · rw [hyp_p4_of_fan hfan]; exact hx
  · rw [hyp_p4_of_fan hfan, hFF]
    exact (face_p4_eq_orbitMap (Fan.hypermapOfFan 0 V E hfan) x hx).symm
  · rw [hyp_p4_of_fan hfan]
    exact (dih2k_p4_iff_Dih2k (Fan.hypermapOfFan 0 V E hfan) FF.ncard).mpr hD

end Kepler.Text
