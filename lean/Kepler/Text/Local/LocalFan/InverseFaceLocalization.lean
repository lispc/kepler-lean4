module

public import Kepler.Text.Local.LocalFan.WrgcvdrCizmrrh
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.Fan

@[expose] public section

/-!
# Inverse Face Localization (`LVDUCXU.hl`)

Port of Flyspeck `local/LVDUCXU.hl` (module `Lvducxu`).
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-! ## Definitions (`IsHypOn_p10`, `BIJ_p10`) -/

def IsHypOn_p10 (x : V3) (V : Set V3) (E : Set (Set V3)) (HS : Hypermap (V3 × V3)) :
    Prop :=
  (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
    (HS.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
    (HS.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
    (HS.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E

def BIJ_p10 {α β : Type*} (f : α → β) (s : Set α) (t : Set β) : Prop :=
  Set.InjOn f s ∧ ∀ y ∈ t, ∃ x ∈ s, f x = y

/-! ## Private helper kit -/

private theorem lvd_mem_darts {x : V3} {E : Set (Set V3)} {V : Set V3}
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E V) : d ∈ HS.darts :=
  Finset.mem_coe.mp (hHS.1.symm ▸ hd)

private theorem lvd_hypCarrier {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3), IsHypOn_p10 x V E H := by
  obtain ⟨H, hH⟩ := ELMS_OF_HYPERMAP_HYP hfan
  exact ⟨H, (congrArg Prod.fst hH).symm, (congrArg (fun p => p.2.1) hH).symm,
    (congrArg (fun p => p.2.2.1) hH).symm, (congrArg (fun p => p.2.2.2) hH).symm⟩

private theorem lvd_fan_vPrime_ePrime {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {FF : Set (V3 × V3)} {HS : Hypermap (V3 × V3)}
    (hHS : IsHypOn_p10 x V E HS) {v : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) :
    FAN x (vPrime_p3 V FF) (ePrime_p3 E FF) :=
  IMP_FAN_V_PRIME_E_PRIME hfan
    ⟨HS, hHS.1, hHS.2.1, hHS.2.2.1, hHS.2.2.2, v, lvd_mem_darts hHS hv, hFF⟩

private theorem lvd_edgeMap_sq {x : V3} {V : Set V3} {E : Set (Set V3)}
    {H : Hypermap (V3 × V3)} (hH : IsHypOn_p10 x V E H) :
    (H.edgeMap * H.edgeMap : Equiv.Perm (V3 × V3)) = 1 := by
  refine Equiv.ext fun d => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hH.2.1]
  by_cases hd : d ∈ dartsOfHyp_p3 E V
  · have hsw : (d.2, d.1) ∈ dartsOfHyp_p3 E V := by
      have h1 := (EE_OF_HYP_PERMUTES_DARTS x V E).1 d hd
      simpa [eeOfHyp_p3, hd] using h1
    simp [eeOfHyp_p3, hd, hsw]
  · simp [eeOfHyp_p3, hd]

private theorem lvd_faceMap_symm_eq {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {H : Hypermap (V3 × V3)} (hH : IsHypOn_p10 x V E H)
    {y : V3 × V3} (hy : y ∈ dartsOfHyp_p3 E V) :
    (H.faceMap.symm : V3 × V3 → V3 × V3) y =
      (azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2, y.1) := by
  have hnn : (H.nodeMap : V3 × V3 → V3 × V3) y = (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) := by
    rw [hH.2.2.1]; simp [nnOfHyp_p3, hy]
  have hnd : (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) ∈ dartsOfHyp_p3 E V := by
    rw [← hnn, hH.2.2.1]; exact (IN_DARTS_IFF_NN_OF_HYP_TOO hfan y).mp hy
  have hinv : (H.faceMap.symm : V3 × V3 → V3 × V3) y =
      (H.edgeMap : V3 × V3 → V3 × V3) ((H.nodeMap : V3 × V3 → V3 × V3) y) := by
    change (H.faceMap⁻¹ : Equiv.Perm _) y = _
    rw [← H.edgeMap_mul_nodeMap, Equiv.Perm.mul_apply]
  rw [hinv, hnn, hH.2.1]
  simp [eeOfHyp_p3, hnd]

private theorem lvd_sigma_agree {x : V3} {V V' : Set V3} {E E' : Set (Set V3)} {w u : V3}
    (hfan : FAN x V E) (hfan' : FAN x V' E')
    (hsub : ∀ p : V3, p ∈ setOfEdge w V' E' → p ∈ setOfEdge w V E)
    (hu' : u ∈ setOfEdge w V' E') (hu : u ∈ setOfEdge w V E)
    (hσ : sigmaFan x V E w u ∈ setOfEdge w V' E') :
    sigmaFan x V E w u = sigmaFan x V' E' w u := by
  by_cases hSfull : setOfEdge w V E = {u}
  · have hSrst : setOfEdge w V' E' = {u} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hu', fun a ha => Set.mem_singleton_iff.mp (hSfull ▸ hsub a ha)⟩
    simp [sigmaFan, hSfull, hSrst]
  · obtain ⟨hσS, hσne, hσmin⟩ := SIGMA_FAN hSfull hfan hu
    by_cases hSrst : setOfEdge w V' E' = {u}
    · exact absurd (Set.mem_singleton_iff.mp (hSrst ▸ hσ)) hσne
    · obtain ⟨hσS', hσne', hσmin'⟩ := SIGMA_FAN hSrst hfan' hu'
      exact unique_azim_point_fan hfan
        ((properties_of_setOfEdge_fan x V E w u hfan).mpr hu)
        ((properties_of_setOfEdge_fan x V E w _ hfan).mpr hσS)
        ((properties_of_setOfEdge_fan x V E w _ hfan).mpr (hsub _ hσS'))
        (le_antisymm (hσmin _ (hsub _ hσS') hσne') (hσmin' _ hσ hσne))

/-! ## Set-composition, darts, and `azim_cycle` cyclicity -/

theorem W_EQ_ITS_ORBIT_IMP_EQ_ITS_IMAGE {α : Type*} {f : α → α} {W : Set α}
    (h : ∀ x ∈ W, W = orbitF_p3 f x) : W = f '' W := by
  ext y
  refine ⟨fun hy => ?_, fun ⟨x, hx, hxy⟩ => ?_⟩
  · obtain ⟨x, hx, hyx⟩ := CYCLIC_MAP_IMP_CIRCLE_ITSELF h hy
    exact ⟨x, hx, hyx.symm⟩
  · rw [← hxy, h x hx]; exact IN_ORBIT_MAP_IMP_F_Y (X_IN_ITS_ORBIT f x)

theorem FINITE_AND_LOOP_IMP_BIJ_S_IM_S {α : Type*} {f : α → α} {S : Set α}
    (hfin : S.Finite) (h : ∀ x ∈ S, S = orbitF_p3 f x) :
    BIJ_p10 f S (f '' S) := by
  refine ⟨?_, fun _ ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩⟩
  have heq : hfin.toFinset.image f = hfin.toFinset := Finset.coe_injective (by
    rw [Finset.coe_image, Set.Finite.coe_toFinset, ← W_EQ_ITS_ORBIT_IMP_EQ_ITS_IMAGE h])
  have hc := Finset.card_image_iff.mp (congrArg Finset.card heq)
  exact fun a ha b hb hab => hc (by simpa using ha) (by simpa using hb) hab

theorem FIN_LOOP_IMP_BIJ_ITSELF {α : Type*} {f : α → α} {S : Set α}
    (hfin : S.Finite) (h : ∀ x ∈ S, S = orbitF_p3 f x) : BIJ_p10 f S S :=
  ⟨(FINITE_AND_LOOP_IMP_BIJ_S_IM_S hfin h).1, fun _ hy =>
    let ⟨x, hx, hxy⟩ := CYCLIC_MAP_IMP_CIRCLE_ITSELF h hy; ⟨x, hx, hxy.symm⟩⟩

theorem FX_IN_S_IMP_F_POWER_TOO {α : Type*} {f : α → α} {S : Set α}
    (h : ∀ x ∈ S, f x ∈ S) {x : α} (hx : x ∈ S) :
    ∀ n : ℕ, f^[n] x ∈ S := fun n => by
  induction n with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih

theorem FX_IN_S_IMP_ORBIT_SUBSET {α : Type*} {f : α → α} {S : Set α}
    (h : ∀ x ∈ S, f x ∈ S) {x : α} (hx : x ∈ S) : orbitF_p3 f x ⊆ S :=
  fun _ ⟨n, hn⟩ => hn ▸ FX_IN_S_IMP_F_POWER_TOO h hx n

theorem IDE_ON_S_IMP_SAME_IMAGE {α β : Type*} {f g : α → β} {S : Set α}
    (h : ∀ x ∈ S, f x = g x) : f '' S = g '' S :=
  Set.image_congr h

theorem IN_FF_IMP_FST_SND_IN_V {E : Set (Set V3)} {V : Set V3} (hsub : ⋃₀ E ⊆ V)
    {FF : Set (V3 × V3)} (hFF : FF ⊆ dartsOfHyp_p3 E V) {x : V3 × V3} (hx : x ∈ FF) :
    x.1 ∈ V ∧ x.2 ∈ V :=
  IN_DARTS_HYP_IMP_FST_SND_IN_V hsub (hFF hx)

theorem IN_EE_IFF_IN_E {α : Type*} {E : Set (Set α)} (v x : α) :
    x ∈ EE_p3 v E ↔ {v, x} ∈ E := Iff.rfl

theorem IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME {E : Set (Set V3)} {V : Set V3}
    {FF : Set (V3 × V3)} {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hxFF : x ∈ FF) :
    x ∈ dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) := by
  rcases hx with h | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨x.1, x.2, rfl, h, hxFF⟩
  · refine Or.inr ⟨h1, ⟨h2, x.1, by rwa [show (x.1, x.1) = x from Prod.ext rfl h1]⟩,
      Set.eq_empty_iff_forall_notMem.mpr fun w ⟨_, _, hab, hE, _⟩ => ?_⟩
    exact Set.notMem_empty w (h3 ▸ show {x.1, w} ∈ E from hab.symm ▸ hE)

theorem IN_DARTS_IMP_NN_OF_HYP_TOO {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (y : V3 × V3) (hy : y ∈ dartsOfHyp_p3 E V) :
    nnOfHyp_p3 x V E y ∈ dartsOfHyp_p3 E V :=
  (IN_DARTS_IFF_NN_OF_HYP_TOO hfan y).mp hy

theorem PROPERTIES_OF_IVS_AZIM_CYCLE2 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v w : V3} (hw : w ∈ EE_p3 v E) :
    ivsAzimCycle_p3 (EE_p3 v E) x v w ∈ EE_p3 v E ∧
      azimCycle_p3 (EE_p3 v E) x v (ivsAzimCycle_p3 (EE_p3 v E) x v w) = w := by
  have hE : EE_p3 v E = setOfEdge v V E := FAN_IMP_EE_EQ_SET_OF_EDGE hfan v
  obtain ⟨h1, h2⟩ := IVS_AZIM_PROPERTIES hfan (hE ▸ hw)
  have h1' : ivsAzimCycle_p3 (EE_p3 v E) x v w ∈ setOfEdge v V E := by rwa [hE]
  exact ⟨hE.symm ▸ h1', (AZIM_CYCLE_EQ_SIGMA_FAN hfan h1').trans (by simpa [hE] using h2)⟩

theorem CYCLIC_SET_IMP_SELF_LOPP2 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (he : {v, u} ∈ E) (a : V3) (ha : a ∈ EE_p3 v E) :
    EE_p3 v E = orbitF_p3 (azimCycle_p3 (EE_p3 v E) x v) a :=
  (CYCLIC_SET_IMP_STABLE_SET2 hfan he a ha).trans <|
    Set.ext fun _ => ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩

theorem CYCLIC_SET_IMP_SELF_LOPP3 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (v : V3) (a : V3) (ha : a ∈ EE_p3 v E) :
    EE_p3 v E = orbitF_p3 (azimCycle_p3 (EE_p3 v E) x v) a :=
  CYCLIC_SET_IMP_SELF_LOPP2 hfan ha a ha

theorem BIJ_AZIM_CYCLE_EE {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (v : V3) :
    BIJ_p10 (azimCycle_p3 (EE_p3 v E) x v) (EE_p3 v E) (EE_p3 v E) :=
  FIN_LOOP_IMP_BIJ_ITSELF (FAN_IMP_FINITE_EE hfan v) (CYCLIC_SET_IMP_SELF_LOPP3 hfan v)

/-! ## Generic hypermap-permutation lemmas -/

theorem ED_MA_O_NO_MA_EQ_INV_FA {α : Type*} [DecidableEq α] (H : Hypermap α) :
    (H.edgeMap * H.nodeMap : Equiv.Perm α) = H.faceMap⁻¹ :=
  H.edgeMap_mul_nodeMap

theorem FACE_NODE_EDGE_ORBIT_INVERSE {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    H.face x = orbitMap (H.faceMap.symm) x ∧
      H.node x = orbitMap (H.nodeMap.symm) x ∧
      H.edge x = orbitMap (H.edgeMap.symm) x :=
  ⟨(H.faceMap_permutes.orbitMap_symm x).symm,
    (H.nodeMap_permutes.orbitMap_symm x).symm,
    (H.edgeMap_permutes.orbitMap_symm x).symm⟩

theorem FIRST_AAUHTVE2 {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ∃ HS : Hypermap (V3 × V3),
      (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (HS.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (HS.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (HS.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
      PermutesOn HS.edgeMap HS.darts ∧ PermutesOn HS.nodeMap HS.darts ∧
        PermutesOn HS.faceMap HS.darts ∧
        (HS.edgeMap * HS.nodeMap * HS.faceMap : Equiv.Perm (V3 × V3)) = 1 ∧
        (HS.edgeMap * HS.edgeMap : Equiv.Perm (V3 × V3)) = 1 := by
  obtain ⟨HS, hd, he, hn, hf, hee⟩ := FIRST_AAUHTVE hfan
  exact ⟨HS, hd, he, hn, hf, HS.edgeMap_permutes, HS.nodeMap_permutes, HS.faceMap_permutes,
    HS.comp_eq_one, Equiv.ext fun d => by simpa [Equiv.Perm.mul_apply] using congrFun hee d⟩

theorem NOT_IN_DART_IMP_IDE {α : Type*} [DecidableEq α] (H : Hypermap α) {x : α}
    (hx : x ∉ H.darts) :
    H.edgeMap x = x ∧ H.nodeMap x = x ∧ H.faceMap x = x :=
  ⟨H.edgeMap_permutes x hx, H.nodeMap_permutes x hx, H.faceMap_permutes x hx⟩

theorem HYP_MAPS_INJ {α : Type*} [DecidableEq α] (H : Hypermap α) :
    (∀ x y : α, H.edgeMap x = H.edgeMap y ↔ x = y) ∧
      (∀ x y : α, H.nodeMap x = H.nodeMap y ↔ x = y) ∧
      (∀ x y : α, H.faceMap x = H.faceMap y ↔ x = y) :=
  ⟨fun _ _ => H.edgeMap.injective.eq_iff, fun _ _ => H.nodeMap.injective.eq_iff,
    fun _ _ => H.faceMap.injective.eq_iff⟩

theorem ITER12 {α : Type*} (f : α → α) (x : α) :
    f^[1] x = f x ∧ f^[2] x = f (f x) := by simp

theorem EDGE_MAP_RESO_INVERSE {α : Type*} [DecidableEq α] (H : Hypermap α) :
    ((H.edgeMap * H.edgeMap : Equiv.Perm α) = 1 ↔ H.edgeMap.symm = H.edgeMap) ∧
      ((H.nodeMap * H.nodeMap : Equiv.Perm α) = 1 ↔ H.nodeMap.symm = H.nodeMap) := by
  have key : ∀ p : Equiv.Perm α, p * p = 1 ↔ p.symm = p := fun p =>
    ⟨fun h => (eq_inv_of_mul_eq_one_left h).symm, fun h => by
      have hi := inv_mul_cancel p; rwa [show p⁻¹ = p from h] at hi⟩
  exact ⟨key H.edgeMap, key H.nodeMap⟩

theorem HAS_ORD2_INTERPRET {α : Type*} (f : α → α) :
    hasOrders_p3 f 2 ↔ f ∘ f = id ∧ ¬(f = id) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h2, fun hc => h1 1 (by omega) (by omega) hc⟩,
   fun ⟨h1, h2⟩ => ⟨fun i hi1 hi2 hc => h2 (by rwa [show i = 1 from by omega] at hc), h1⟩⟩

theorem HYP_MAPS_INVS {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    H.edgeMap (H.edgeMap.symm x) = x ∧ H.edgeMap.symm (H.edgeMap x) = x ∧
      H.faceMap (H.faceMap.symm x) = x ∧ H.faceMap.symm (H.faceMap x) = x ∧
      H.nodeMap (H.nodeMap.symm x) = x ∧ H.nodeMap.symm (H.nodeMap x) = x :=
  ⟨H.edgeMap.apply_symm_apply x, H.edgeMap.symm_apply_apply x,
    H.faceMap.apply_symm_apply x, H.faceMap.symm_apply_apply x,
    H.nodeMap.apply_symm_apply x, H.nodeMap.symm_apply_apply x⟩

theorem ITER_CYCLIC_ORBIT {α : Type*} (f : Equiv.Perm α) {x : α} {i : ℕ} (hi : 0 < i)
    (h : (f ^ i) x = x) :
    orbitMap f x = (fun n => (f ^ n) x) '' {n : ℕ | n < i} := by
  rw [orbit_cyclic f hi.ne' h, show (↑(Finset.range i) : Set ℕ) = {n : ℕ | n < i} from
    Set.ext fun _ => Finset.mem_range]

theorem FACE_CYCLE_CARD {α : Type*} [DecidableEq α] (H : Hypermap α) {x y : α}
    (hy : y ∈ H.face x) : (H.faceMap ^ (H.face x).ncard) y = y := by
  rw [H.face_eq_of_mem hy]; exact H.pow_card_face_apply_self y

theorem INVERSE_FACE_CYCLE {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    (H.faceMap.symm ^ (H.face x).ncard) x = x := by
  have h : (H.faceMap.symm ^ (H.face x).ncard * H.faceMap ^ (H.face x).ncard) x = x := by
    rw [show H.faceMap.symm = H.faceMap⁻¹ from rfl, inv_pow, inv_mul_cancel]; rfl
  rwa [Equiv.Perm.mul_apply, H.pow_card_face_apply_self x] at h

theorem INVERSE_FACE_CYCLE_ALL {α : Type*} [DecidableEq α] (H : Hypermap α) {x y : α}
    (hy : y ∈ H.face x) : (H.faceMap.symm ^ (H.face x).ncard) y = y := by
  rw [H.face_eq_of_mem hy]; exact INVERSE_FACE_CYCLE H y

theorem EE_OF_HYP_IDE_FST_SND_EQ (x : V3) (V : Set V3) (E : Set (Set V3))
    {z : V3 × V3} (hz : z ∈ dartsOfHyp_p3 E V) :
    eeOfHyp_p3 x V E z = z ↔ z.1 = z.2 := by
  simp only [eeOfHyp_p3, hz, ↓reduceIte, Prod.ext_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩

theorem ENF_IMAGE_ITSELF {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    H.edge x = (H.edgeMap : α → α) '' H.edge x ∧
      H.node x = (H.nodeMap : α → α) '' H.node x ∧
      H.face x = (H.faceMap : α → α) '' H.face x := by
  have key : ∀ (p : Equiv.Perm α) (hp : PermutesOn p H.darts),
      orbitMap p x = (p : α → α) '' orbitMap p x := fun p hp =>
    W_EQ_ITS_ORBIT_IMP_EQ_ITS_IMAGE fun y hy => by
      rw [← orbitMap_eq_of_mem hp hy]
      ext z; simp [orbitMap, orbitF_p3, Equiv.Perm.coe_pow]
  exact ⟨key _ H.edgeMap_permutes, key _ H.nodeMap_permutes, key _ H.faceMap_permutes⟩

/-! ## Dart sets and face preservation under localization -/

theorem FAN_DART_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E)
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS) :
    (↑HS.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V := hHS.1

theorem FACE_SUBSET_DARTS {v : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN v V E)
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 v V E HS) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) : HS.face x ⊆ dartsOfHyp_p3 E V :=
  fun _ hy => hHS.1 ▸ HS.face_subset_darts (lvd_mem_darts hHS hx) hy

theorem FAN_DARTS_OF_IN_D {v : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN v V E)
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 v V E HS) {x x' : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = HS.face x) (hx' : x' ∈ FF) :
    x' ∈ dartsOfHyp_p3 E V :=
  FACE_SUBSET_DARTS _hfan hHS hx (hFF ▸ hx')

theorem FAN_FACE_IMP_IVS_F_IN_F {x : V3} {V : Set V3} {E : Set (Set V3)}
    {HS : Hypermap (V3 × V3)} (_hHS : IsHypOn_p10 x V E HS) {FF : Set (V3 × V3)}
    {xx y : V3 × V3} (hFF : FF = HS.face xx) (hy : y ∈ FF) :
    (HS.faceMap.symm : V3 × V3 → V3 × V3) y ∈ FF ∧
      (HS.faceMap : V3 × V3 → V3 × V3) ∘ (HS.faceMap.symm : V3 × V3 → V3 × V3) = id ∧
      (HS.faceMap.symm : V3 × V3 → V3 × V3) ∘ (HS.faceMap : V3 × V3 → V3 × V3) = id :=
  ⟨hFF.symm ▸ Hypermap.faceMap_symm_mem_face HS (hFF ▸ hy),
    funext HS.faceMap.apply_symm_apply, funext HS.faceMap.symm_apply_apply⟩

theorem FAN_FACE_IMP_IVS_F_IN_F_DART {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS)
    {FF : Set (V3 × V3)} {xx y : V3 × V3} (_hxx : xx ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face xx) (hy : y ∈ FF) :
    (HS.faceMap.symm : V3 × V3 → V3 × V3) y ∈ FF ∧
      (HS.faceMap : V3 × V3 → V3 × V3) ∘ (HS.faceMap.symm : V3 × V3 → V3 × V3) = id ∧
      (HS.faceMap.symm : V3 × V3 → V3 × V3) ∘ (HS.faceMap : V3 × V3 → V3 × V3) = id :=
  FAN_FACE_IMP_IVS_F_IN_F hHS hFF hy

theorem IN_FF_FACE_MAP_IDE {v : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN v V E)
    {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hx : ∃ x ∈ dartsOfHyp_p3 E V, FF = H1.face x) {x' : V3 × V3} (hx' : x' ∈ FF) :
    (H1.faceMap : V3 × V3 → V3 × V3) x' = (H2.faceMap : V3 × V3 → V3 × V3) x' := by
  obtain ⟨x, hxd, hxFF⟩ := hx
  obtain ⟨a, c⟩ := x'
  have hFFsub : ∀ y ∈ FF, y ∈ dartsOfHyp_p3 E V := fun y hy => FACE_SUBSET_DARTS _hfan h1 hxd (hxFF ▸ hy)
  have hx'd : (a, c) ∈ dartsOfHyp_p3 E V := hFFsub (a, c) hx'
  have hx'd' : (a, c) ∈ dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) :=
    IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hx'd hx'
  have hL : (H1.faceMap : V3 × V3 → V3 × V3) (a, c) = (c, ivsAzimCycle_p3 (EE_p3 c E) v c a) := by
    rw [h1.2.2.2]; simp [ffOfHyp_p3, hx'd]
  have hR : (H2.faceMap : V3 × V3 → V3 × V3) (a, c) =
      (c, ivsAzimCycle_p3 (EE_p3 c (ePrime_p3 E FF)) v c a) := by
    rw [h2.2.2.2]; simp [ffOfHyp_p3, hx'd']
  rw [hL, hR]; congr 1
  rcases hx'd with hacE | ⟨hac, -, hEE⟩
  · have hcaE : ({c, a} : Set V3) ∈ E := Set.pair_comm a c ▸ hacE
    have hcaE' : ({c, a} : Set V3) ∈ ePrime_p3 E FF := Set.pair_comm a c ▸ ⟨a, c, rfl, hacE, hx'⟩
    have hfan' : FAN v (vPrime_p3 V FF) (ePrime_p3 E FF) := lvd_fan_vPrime_ePrime _hfan h1 hxd hxFF
    rw [IVS_AZIM_EQ_INVERSE_SIGMA_FAN _hfan hcaE, IVS_AZIM_EQ_INVERSE_SIGMA_FAN hfan' hcaE']
    set t := inverse1SigmaFan v V E c a
    have htσ : sigmaFan v V E c t = a := (INVERSE1_SIGMA_FAN _hfan).2.1 a hcaE
    have hctE : ({c, t} : Set V3) ∈ E := (INVERSE1_SIGMA_FAN _hfan).1 a hcaE
    have htV : t ∈ V := ((properties_of_setOfEdge_fan v V E c t _hfan).mp hctE).2
    have hfaceStep : ∀ d ∈ FF, (H1.faceMap : V3 × V3 → V3 × V3) d ∈ FF := fun d hd => by
      have hm : (H1.faceMap : V3 × V3 → V3 × V3) d ∈ H1.face d := by
        simpa using H1.pow_faceMap_mem_face d 1
      rwa [← H1.face_eq_of_mem (hxFF ▸ hd), ← hxFF] at hm
    have hctFF : (c, t) ∈ FF := by
      have hm := hfaceStep (a, c) hx'
      rwa [hL, IVS_AZIM_EQ_INVERSE_SIGMA_FAN _hfan hcaE] at hm
    have htw : ∃ w : V3, (t, w) ∈ FF := by
      have hm := hfaceStep (c, t) hctFF
      rw [h1.2.2.2] at hm; simp only [ffOfHyp_p3, hFFsub (c, t) hctFF, ↓reduceIte] at hm
      exact ⟨_, hm⟩
    obtain ⟨w, htw⟩ := htw
    have htSrst : t ∈ setOfEdge c (vPrime_p3 V FF) (ePrime_p3 E FF) :=
      ⟨⟨c, t, rfl, hctE, hctFF⟩, htV, w, htw⟩
    have haSrst : a ∈ setOfEdge c (vPrime_p3 V FF) (ePrime_p3 E FF) :=
      ⟨hcaE', (PAIRS_IN_UNIONS hacE _hfan.1).1, c, hx'⟩
    have hσagree := lvd_sigma_agree _hfan hfan'
      (fun _ hp => ⟨E_PRIME_SUBSET_E E FF hp.1, hp.2.1⟩) htSrst ⟨hctE, htV⟩ (htσ ▸ haSrst)
    exact mono_sigma_fan hfan' htSrst
      ((properties_of_setOfEdge_fan v _ _ c _ hfan').mp ((INVERSE1_SIGMA_FAN hfan').1 a hcaE'))
      (hσagree.symm.trans (htσ.trans ((INVERSE1_SIGMA_FAN hfan').2.1 a hcaE').symm))
  · have hEE' : EE_p3 a (ePrime_p3 E FF) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun w hw => Set.notMem_empty w (hEE ▸ SUBSET_IMP_SO_DO_EE (E_PRIME_SUBSET_E E FF) a hw)
    rw [show c = a from hac.symm, hEE, hEE', IVS_AZIM_EMPTY_IDE]

theorem LOCALIZE_PRESERVE_FACE {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) :
    FF = H2.face x := by
  have hagree : ∀ d ∈ FF, (H2.faceMap : V3 × V3 → V3 × V3) d = (H1.faceMap : V3 × V3 → V3 × V3) d :=
    fun d hd => (IN_FF_FACE_MAP_IDE _hfan h1 h2 ⟨x, hx, hFF⟩ hd).symm
  have hpow : ∀ n : ℕ, (H2.faceMap ^ n) x = (H1.faceMap ^ n) x := fun n => by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact hagree _ (hFF.symm ▸ pow_apply_mem_orbitMap H1.faceMap m x)
  ext y
  rw [hFF, Hypermap.face, Hypermap.face]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, (hpow n).trans hn⟩, fun ⟨n, hn⟩ => ⟨n, (hpow n).symm.trans hn⟩⟩

theorem INVERSE_FACE_EQ_INV_FACE_LOCALLIZED {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) :
    ∀ x ∈ FF, (H1.faceMap.symm : V3 × V3 → V3 × V3) x =
      (H2.faceMap.symm : V3 × V3 → V3 × V3) x := fun y hy => by
  have hz : (H1.faceMap.symm : V3 × V3 → V3 × V3) y ∈ FF :=
    hFF.symm ▸ Hypermap.faceMap_symm_mem_face H1 (hFF ▸ hy)
  have h2y : (H2.faceMap : V3 × V3 → V3 × V3) ((H1.faceMap.symm : V3 × V3 → V3 × V3) y) = y := by
    rw [← IN_FF_FACE_MAP_IDE _hfan h1 h2 ⟨x, hx, hFF⟩ hz, H1.faceMap.apply_symm_apply]
  exact (H2.faceMap.symm_apply_apply _).symm.trans (congrArg H2.faceMap.symm h2y)

theorem IN_FF_IMP_AZIM_CYCLE_EQ {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) :
    ∀ x ∈ FF, (azimCycle_p3 (EE_p3 x.1 E) v x.1 x.2, x.1) =
      (azimCycle_p3 (EE_p3 x.1 (ePrime_p3 E FF)) v x.1 x.2, x.1) := fun y hy => by
  have hyd : y ∈ dartsOfHyp_p3 E V := FACE_SUBSET_DARTS _hfan h1 hx (hFF ▸ hy)
  have hfan' := lvd_fan_vPrime_ePrime _hfan h1 hx hFF
  rw [← lvd_faceMap_symm_eq _hfan h1 hyd,
    ← lvd_faceMap_symm_eq hfan' h2 (IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hyd hy)]
  exact INVERSE_FACE_EQ_INV_FACE_LOCALLIZED _hfan h1 h2 hx hFF y hy

private theorem lvd_azimCycle_fst {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS)
    {FF : Set (V3 × V3)} {v y : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) (hy : y ∈ FF) :
    azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2 =
      azimCycle_p3 (EE_p3 y.1 (ePrime_p3 E FF)) x y.1 y.2 := by
  obtain ⟨H2, h2⟩ := lvd_hypCarrier (lvd_fan_vPrime_ePrime hfan hHS hv hFF)
  exact congrArg Prod.fst (IN_FF_IMP_AZIM_CYCLE_EQ hfan hHS h2 hv hFF y hy)

theorem AZIM_CY_FST_Y_IN_FF {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS)
    {FF : Set (V3 × V3)} {xx y : V3 × V3} (hxx : xx ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face xx) (hy : y ∈ FF) :
    (azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2, y.1) ∈ FF ∧
      (HS.faceMap.symm : V3 × V3 → V3 × V3) y =
        (azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2, y.1) := by
  have hinv := lvd_faceMap_symm_eq hfan hHS (FACE_SUBSET_DARTS hfan hHS hxx (hFF ▸ hy))
  exact ⟨hinv ▸ hFF.symm ▸ Hypermap.faceMap_symm_mem_face HS (hFF ▸ hy), hinv⟩

/-! ## Fan quantities after localization -/

theorem CARD_E_GT1_EQ_CARD_E_PRIME {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS)
    {FF : Set (V3 × V3)} {v y : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) (hy : y ∈ FF) :
    (1 < Set.ncard (EE_p3 y.1 E)) ↔ (1 < Set.ncard (EE_p3 y.1 (ePrime_p3 E FF))) := by
  obtain ⟨a, b⟩ := y; dsimp only
  have hyd := FACE_SUBSET_DARTS _hfan hHS hv (hFF ▸ hy)
  have hfan' := lvd_fan_vPrime_ePrime _hfan hHS hv hFF
  have hfin := FAN_IMP_FINITE_EE _hfan a
  have hfin' := FAN_IMP_FINITE_EE hfan' a
  have hsub := SUBSET_IMP_SO_DO_EE (E_PRIME_SUBSET_E E FF) a
  refine ⟨fun hgt => ?_, fun hgt' => lt_of_lt_of_le hgt' (Set.ncard_le_ncard hsub hfin)⟩
  have hnotsub : ¬(EE_p3 a E ⊆ {b}) := fun hc => by
    have := (Set.ncard_le_ncard hc (Set.finite_singleton b)).trans_eq (Set.ncard_singleton b)
    omega
  obtain ⟨hne, -, -⟩ := AZIM_CYCLE_PROPERTIES (W := EE_p3 a E) (p := b) hnotsub hfin x a
  have hfirst := lvd_azimCycle_fst _hfan hHS hv hFF (y := (a, b)) hy
  have hEab : ({a, b} : Set V3) ∈ E := hyd.resolve_right fun ⟨_, _, hEE⟩ => by
    rw [hEE, Set.ncard_empty] at hgt; omega
  have hbE' : b ∈ EE_p3 a (ePrime_p3 E FF) := ⟨a, b, rfl, hEab, hy⟩
  have hsub' : ¬(EE_p3 a (ePrime_p3 E FF) ⊆ {b}) := fun hs =>
    hne (hfirst.trans (W_SUBSET_SINGLETON_IMP_IDE hs x a))
  obtain ⟨hne', hmem', -⟩ := AZIM_CYCLE_PROPERTIES (W := EE_p3 a (ePrime_p3 E FF)) (p := b) hsub' hfin' x a
  have h2le : Set.ncard ({b, azimCycle_p3 (EE_p3 a (ePrime_p3 E FF)) x a b} : Set V3) ≤
      Set.ncard (EE_p3 a (ePrime_p3 E FF)) :=
    Set.ncard_le_ncard (Set.pair_subset hbE' hmem') hfin'
  rw [Set.ncard_pair hne'.symm] at h2le
  omega

theorem AZIM_IN_FAN_EQ_IZIM_E_PRIME {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN 0 V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 0 V E HS)
    {FF : Set (V3 × V3)} {v y : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) (hy : y ∈ FF) :
    azimInFan_p3 y E = azimInFan_p3 y (ePrime_p3 E FF) := by
  simp only [azimInFan_p3, CARD_E_GT1_EQ_CARD_E_PRIME _hfan hHS hv hFF hy,
    lvd_azimCycle_fst _hfan hHS hv hFF hy]

theorem EE_FST_Y_EQ_SET_SET_SNDY {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS)
    {FF : Set (V3 × V3)} {v y : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) (hy : y ∈ FF) :
    EE_p3 y.1 E = {y.2} ↔ EE_p3 y.1 (ePrime_p3 E FF) = {y.2} := by
  obtain ⟨a, b⟩ := y; dsimp only
  have hsub := SUBSET_IMP_SO_DO_EE (E_PRIME_SUBSET_E E FF) a
  rcases FACE_SUBSET_DARTS _hfan hHS hv (hFF ▸ hy) with hEab | ⟨-, -, hEE⟩
  · constructor
    · intro hEE
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨a, b, rfl, hEab, hy⟩, fun _ hz => Set.mem_singleton_iff.mp (hEE ▸ hsub hz)⟩
    · intro hEE'
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hEab, fun z hz => ?_⟩
      by_contra hzb
      have hnotsub : ¬(EE_p3 a E ⊆ {b}) := fun hc => hzb (hc hz)
      obtain ⟨hne, -, -⟩ := AZIM_CYCLE_PROPERTIES (W := EE_p3 a E) (p := b) hnotsub
        (FAN_IMP_FINITE_EE _hfan a) x a
      exact hne ((lvd_azimCycle_fst _hfan hHS hv hFF (y := (a, b)) hy).trans
        (W_SUBSET_SINGLETON_IMP_IDE (by rw [hEE']) x a))
  · have hEE' : EE_p3 a (ePrime_p3 E FF) = ∅ :=
      Set.subset_empty_iff.mp (hEE ▸ hsub)
    rw [hEE, hEE']

theorem WEDGE_IN_FAN_EQ_WITH_E_PRIME {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN 0 V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 0 V E HS)
    {FF : Set (V3 × V3)} {v y : V3 × V3} (hv : v ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face v) (hy : y ∈ FF) :
    wedgeInFanGe_p3 y E = wedgeInFanGe_p3 y (ePrime_p3 E FF) ∧
      wedgeInFanGt_p3 y E = wedgeInFanGt_p3 y (ePrime_p3 E FF) := by
  simp only [wedgeInFanGe_p3, wedgeInFanGt_p3, CARD_E_GT1_EQ_CARD_E_PRIME _hfan hHS hv hFF hy,
    lvd_azimCycle_fst _hfan hHS hv hFF hy, EE_FST_Y_EQ_SET_SET_SNDY _hfan hHS hv hFF hy, and_self]

/-! ## Dart set and `dih2k` of the localized hypermap -/

theorem DARTS_E_PRIME_EQ_FF_UNION_SWITCH {E : Set (Set V3)} {V : Set V3}
    {FF : Set (V3 × V3)} (h : ∀ x ∈ FF, {x.1, x.2} ∈ E) :
    dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) =
      FF ∪ {p : V3 × V3 | (p.2, p.1) ∈ FF} := by
  ext ⟨a, b⟩
  constructor
  · rintro (⟨u, v, hab, -, hFF⟩ | ⟨-, ⟨-, w, hwFF⟩, hEE⟩)
    · rcases Set.pair_eq_pair_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hFF
      · exact Or.inr hFF
    · dsimp only at hEE
      have hm : w ∈ EE_p3 a (ePrime_p3 E FF) := ⟨a, w, rfl, h (a, w) hwFF, hwFF⟩
      rw [hEE] at hm; exact hm.elim
  · rintro (h' | h')
    · exact Or.inl ⟨a, b, rfl, h (a, b) h', h'⟩
    · exact Or.inl ⟨b, a, Set.pair_comm a b, h (b, a) h', h'⟩

theorem CARD_FF_GT1_FF_SUBSET {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 v V E HS)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hFF : FF = HS.face x)
    (hcard : 1 < Set.ncard FF) :
    ∀ y ∈ FF, {y.1, y.2} ∈ E := by
  have hxmem : x ∈ HS.darts := by
    by_contra hx
    rw [hFF, Hypermap.face, orbitMap_eq_singleton (HS.faceMap_permutes x hx), Set.ncard_singleton] at hcard
    omega
  intro y hy
  have hyface : y ∈ HS.face x := hFF ▸ hy
  have hyd : y ∈ dartsOfHyp_p3 E V := hHS.1 ▸ HS.face_subset_darts hxmem hyface
  refine hyd.resolve_right fun ⟨h12, _, hEE⟩ => ?_
  have hfix : HS.faceMap y = y := by
    rw [hHS.2.2.2]
    have hEE' : EE_p3 y.2 E = ∅ := h12 ▸ hEE
    simpa [ffOfHyp_p3, ivsAzimCycle_p3, hyd, hEE', Prod.ext_iff] using ⟨h12.symm, h12⟩
  rw [hFF, HS.face_eq_of_mem hyface, Hypermap.face, orbitMap_eq_singleton hfix, Set.ncard_singleton] at hcard
  omega

theorem DARTS_E_PRIME_GT1_SWITCH {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 v V E HS)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hFF : FF = HS.face x)
    (hcard : 1 < Set.ncard FF) :
    dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) =
      FF ∪ {p : V3 × V3 | (p.2, p.1) ∈ FF} :=
  DARTS_E_PRIME_EQ_FF_UNION_SWITCH (CARD_FF_GT1_FF_SUBSET _hfan hHS hFF hcard)

theorem FAN_FACE_GT1_IMAGE_EE_OF_HYP {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 v V E HS)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V)
    (hFF : FF = HS.face x) (hcard : 1 < Set.ncard FF) :
    dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) =
      FF ∪ (eeOfHyp_p3 v V E) '' FF := by
  rw [DARTS_E_PRIME_GT1_SWITCH _hfan hHS hFF hcard]
  congr 1
  have hFFsub : FF ⊆ dartsOfHyp_p3 E V := fun _ hz => FACE_SUBSET_DARTS _hfan hHS hx (hFF ▸ hz)
  ext ⟨a, b⟩
  refine ⟨fun hp => ⟨(b, a), hp, by simp [eeOfHyp_p3, hFFsub hp]⟩, fun ⟨q, hq, hqe⟩ => ?_⟩
  simp only [eeOfHyp_p3, hFFsub hq, ↓reduceIte] at hqe
  simpa [← hqe] using hq

set_option linter.unusedVariables false in
theorem CARD_GT1_EE_OF_HYP_E_PRIME_EQ {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) (hcard : 1 < Set.ncard FF) :
    ∀ x ∈ FF, eeOfHyp_p3 v V E x = eeOfHyp_p3 v (vPrime_p3 V FF) (ePrime_p3 E FF) x := fun y hy => by
  have hyd := FACE_SUBSET_DARTS _hfan h1 hx (hFF ▸ hy)
  simp [eeOfHyp_p3, hyd, IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hyd hy]

theorem FF_DISJOINT_ITS_IMAGE_CARD_EQ {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) (hsimp : H2.Simple)
    (hcard : 2 < Set.ncard FF) :
    FF ∩ ((H2.nodeMap : V3 × V3 → V3 × V3) '' FF) = ∅ ∧
      Set.ncard FF = Set.ncard ((H2.nodeMap : V3 × V3 → V3 × V3) '' FF) := by
  have hface2 : FF = H2.face x := LOCALIZE_PRESERVE_FACE _hfan h1 h2 hx hFF
  have hx_d2 : x ∈ H2.darts := lvd_mem_darts h2 (IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hx (hFF.symm ▸ H1.mem_face_self x))
  have hno : ∀ z ∈ FF, (H2.nodeMap : V3 × V3 → V3 × V3) z ≠ z := fun z hz hfix => by
    have hz_d2 : z ∈ H2.darts := H2.face_subset_darts hx_d2 (hface2 ▸ hz)
    have hface_z : H2.face z = FF := (H2.face_eq_of_mem (hface2 ▸ hz)).symm.trans hface2.symm
    have hinv_e : H2.edgeMap.symm = H2.edgeMap := (EDGE_MAP_RESO_INVERSE H2).1.mp (lvd_edgeMap_sq h2)
    have h_inv2 : ∀ d, H2.nodeMap d = H2.edgeMap (H2.faceMap.symm d) := fun d => by
      have h := congrFun (congrArg DFunLike.coe H2.inverse2_hypermap_maps.2.1) d
      simpa [Equiv.Perm.mul_apply, hinv_e] using h
    have hf_inv : H2.faceMap.symm z = H2.edgeMap z := by
      have h := congrArg H2.edgeMap.symm ((h_inv2 z).symm.trans hfix)
      rwa [Equiv.symm_apply_apply, hinv_e] at h
    have hfe : H2.faceMap (H2.edgeMap z) = z := by
      rw [← hf_inv, Equiv.apply_symm_apply]
    have hy_face : H2.face (H2.faceMap z) = FF :=
      (H2.face_eq_of_mem (by simpa using H2.pow_faceMap_mem_face z 1)).symm.trans hface_z
    have hny : H2.nodeMap (H2.faceMap z) = H2.edgeMap z := by
      rw [h_inv2, Equiv.symm_apply_apply]
    have he_inter : H2.edgeMap z ∈ H2.node (H2.faceMap z) ∩ H2.face (H2.faceMap z) :=
      ⟨hny ▸ apply_mem_orbitMap H2.nodeMap _,
        hy_face.symm ▸ hf_inv ▸ hface_z ▸ Hypermap.faceMap_symm_mem_face H2 (H2.mem_face_self z)⟩
    have hey : H2.edgeMap z = H2.faceMap z :=
      Set.mem_singleton_iff.mp (hsimp _ (H2.faceMap_apply_mem hz_d2) ▸ he_inter)
    have hf2 : (H2.faceMap ^ 2) z = z := by rw [pow_two, Equiv.Perm.mul_apply, ← hey]; exact hfe
    have hle : Set.ncard FF ≤ 2 := by
      rw [← hface_z]; simpa [Hypermap.face] using card_orbit_le H2.faceMap two_ne_zero hf2
    omega
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyFF, z, hzFF, hzy⟩ => ?_,
    (Set.ncard_image_of_injective FF H2.nodeMap.injective).symm⟩
  have hface_z : H2.face z = FF := (H2.face_eq_of_mem (hface2 ▸ hzFF)).symm.trans hface2.symm
  have hy_inter : y ∈ H2.node z ∩ H2.face z :=
    ⟨hzy ▸ apply_mem_orbitMap H2.nodeMap z, hface_z.symm ▸ hyFF⟩
  exact hno z hzFF (hzy.trans (Set.mem_singleton_iff.mp
    (hsimp z (H2.face_subset_darts hx_d2 (hface2 ▸ hzFF)) ▸ hy_inter)))

theorem SIMPLE_FACE_DISJOINT_NODE_MAP_2 {α : Type*} [DecidableEq α] {H : Hypermap α}
    {x : α} (hx : x ∈ H.darts) (hsimple : H.Simple)
    (hdisj : H.face x ∩ ((H.nodeMap : α → α) '' H.face x) = ∅)
    (hcover : (↑H.darts : Set α) = H.face x ∪ ((H.nodeMap : α → α) '' H.face x)) :
    ∀ x ∈ H.darts, (H.nodeMap : α → α) x ≠ x ∧
      (H.nodeMap : α → α) ((H.nodeMap : α → α) x) = x := by
  have hdj := Set.disjoint_iff_inter_eq_empty.mpr hdisj
  have hkey : ∀ z ∈ H.face x, (H.nodeMap : α → α) ((H.nodeMap : α → α) z) = z := fun z hzf => by
    have hzd : z ∈ H.darts := H.face_subset_darts hx hzf
    have hnn_d : (H.nodeMap : α → α) ((H.nodeMap : α → α) z) ∈ (↑H.darts : Set α) :=
      H.nodeMap_apply_mem (H.nodeMap_apply_mem hzd)
    have hnn_f : (H.nodeMap : α → α) ((H.nodeMap : α → α) z) ∈ H.face x :=
      (hcover ▸ hnn_d).resolve_right fun ⟨w, hwf, hwz⟩ =>
        Set.disjoint_left.mp hdj (H.nodeMap.injective hwz ▸ hwf) ⟨z, hzf, rfl⟩
    have hmem : (H.nodeMap : α → α) ((H.nodeMap : α → α) z) ∈ H.node z ∩ H.face z :=
      ⟨by simpa [Hypermap.node, pow_two] using pow_apply_mem_orbitMap H.nodeMap 2 z,
        (H.face_eq_of_mem hzf).symm ▸ hnn_f⟩
    exact Set.mem_singleton_iff.mp (hsimple z hzd ▸ hmem)
  intro y hy
  rcases (hcover ▸ hy : y ∈ H.face x ∪ (H.nodeMap : α → α) '' H.face x) with hyf | ⟨z, hzf, rfl⟩
  · exact ⟨fun hny => Set.disjoint_left.mp hdj hyf ⟨y, hyf, hny⟩, hkey y hyf⟩
  · exact ⟨fun hny => Set.disjoint_left.mp hdj ((H.nodeMap.injective hny).symm ▸ hzf) ⟨z, hzf, rfl⟩,
      congrArg H.nodeMap (hkey z hzf)⟩

theorem DIH2K_IMP_SIMPLE_HYPERMAP2 {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) (hk : k ≠ 0) : H.Simple :=
  DIH2K_IMP_SIMPLE_HYPERMAP hd hk

theorem DIH2K_FACE_SIMPLIZED {α : Type*} [DecidableEq α] {H : Hypermap α} {x : α} :
    hasOrders_p3 (H.edgeMap : α → α) 2 ∧ x ∈ H.darts ∧ H.Simple ∧
      H.face x ∩ ((H.nodeMap : α → α) '' H.face x) = ∅ ∧
      (↑H.darts : Set α) = H.face x ∪ ((H.nodeMap : α → α) '' H.face x) ↔
      dih2k_p3 H (H.face x).ncard ∧ x ∈ H.darts := by
  have hAfin := H.face_finite x
  have hBfin := hAfin.image (H.nodeMap : α → α)
  have hBcard : ((H.nodeMap : α → α) '' H.face x).ncard = (H.face x).ncard :=
    Set.ncard_image_of_injective _ H.nodeMap.injective
  constructor
  · rintro ⟨hedge2, hx, hsimple, hdisj, hcover⟩
    have hedge_sq : (H.edgeMap * H.edgeMap : Equiv.Perm α) = 1 :=
      Equiv.ext fun y => by simpa [Equiv.Perm.mul_apply] using congrFun hedge2.2 y
    have hkey := SIMPLE_FACE_DISJOINT_NODE_MAP_2 hx hsimple hdisj hcover
    have hnode_sq : (H.nodeMap * H.nodeMap : Equiv.Perm α) = 1 := Equiv.ext fun y => by
      by_cases hy : y ∈ H.darts
      · simpa [Equiv.Perm.mul_apply] using (hkey y hy).2
      · simp [Equiv.Perm.mul_apply, H.nodeMap_permutes y hy]
    have hcommP : (H.faceMap * H.nodeMap : Equiv.Perm α) = H.nodeMap * H.faceMap.symm := by
      have hfe : H.faceMap = H.nodeMap * H.edgeMap := by
        rw [H.faceMap_eq_inv, mul_inv_rev,
          inv_eq_of_mul_eq_one_left hedge_sq, inv_eq_of_mul_eq_one_left hnode_sq]
      conv_lhs => rw [hfe]
      rw [mul_assoc, show H.edgeMap * H.nodeMap = H.faceMap.symm from H.edgeMap_mul_nodeMap]
    have hiterP : ∀ n : ℕ, (H.faceMap ^ n * H.nodeMap : Equiv.Perm α) = H.nodeMap * H.faceMap.symm ^ n :=
      fun n => by
        induction n with
        | zero => simp
        | succ m ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hcommP, mul_assoc, ← pow_succ']
    have horbit : ∀ z ∈ H.face x, H.face (H.nodeMap z) = (H.nodeMap : α → α) '' H.face x := fun z hz => by
      have hzorb : orbitMap H.faceMap.symm z = H.face x :=
        (FACE_NODE_EDGE_ORBIT_INVERSE H z).1.symm.trans (H.face_eq_of_mem hz).symm
      ext u
      refine ⟨fun ⟨n, hn⟩ => ⟨(H.faceMap.symm ^ n) z, hzorb ▸ pow_apply_mem_orbitMap _ n z, ?_⟩,
        fun ⟨w, hw, hwu⟩ => ?_⟩
      · have h := congrFun (congrArg DFunLike.coe (hiterP n)) z
        simpa [Equiv.Perm.mul_apply, hn] using h.symm
      · obtain ⟨n, hn⟩ := hzorb.symm ▸ hw
        have h := congrFun (congrArg DFunLike.coe (hiterP n)) z
        exact ⟨n, by simpa [Equiv.Perm.mul_apply, hn, hwu] using h⟩
    have himg_nn : (H.nodeMap : α → α) '' ((H.nodeMap : α → α) '' H.face x) = H.face x := by
      rw [← Set.image_comp, show ((H.nodeMap : α → α) ∘ H.nodeMap) = id from
        funext fun w => by simpa [Equiv.Perm.mul_apply] using congrFun (congrArg DFunLike.coe hnode_sq) w,
        Set.image_id]
    refine ⟨⟨?_, ?_, ⟨?_, ?_⟩, hedge2, ⟨?_, ?_⟩⟩, hx⟩
    · have h1 : (↑H.darts : Set α).ncard = (H.face x).ncard + ((H.nodeMap : α → α) '' H.face x).ncard := by
        rw [hcover, Set.ncard_union_eq (Set.disjoint_iff_inter_eq_empty.mpr hdisj) hAfin hBfin]
      rw [← Set.ncard_coe_finset H.darts, h1, hBcard]; ring
    · intro y hy
      rcases (hcover ▸ hy : y ∈ H.face x ∪ (H.nodeMap : α → α) '' H.face x) with hyA | ⟨z, hzA, rfl⟩
      · rw [(H.face_eq_of_mem hyA).symm, hcover]
      · rw [horbit z hzA, himg_nn, Set.union_comm, hcover]
    · intro i hi0 hik hid
      have hxi : (H.faceMap ^ i) x = x := by simpa [Equiv.Perm.coe_pow] using congrFun hid x
      have hle : (H.face x).ncard ≤ ({n : ℕ | n < i}).ncard := by
        rw [Hypermap.face, ITER_CYCLIC_ORBIT H.faceMap hi0 hxi]
        exact Set.ncard_image_le (Set.finite_lt_nat i)
      have h3 : ({n : ℕ | n < i}).ncard = i := by
        rw [show {n : ℕ | n < i} = (↑(Finset.range i) : Set ℕ) from Set.ext fun _ => Finset.mem_range.symm,
          Set.ncard_coe_finset, Finset.card_range]
      omega
    · funext y
      by_cases hy : y ∈ H.darts
      · rcases (hcover ▸ hy : y ∈ H.face x ∪ (H.nodeMap : α → α) '' H.face x) with hyA | ⟨z, hzA, rfl⟩
        · simpa [Equiv.Perm.coe_pow] using FACE_CYCLE_CARD H hyA
        · have hnk : (H.face (H.nodeMap z)).ncard = (H.face x).ncard := by rw [horbit z hzA, hBcard]
          simpa [hnk, Equiv.Perm.coe_pow] using FACE_CYCLE_CARD H (H.mem_face_self (H.nodeMap z))
      · exact Function.iterate_fixed (H.faceMap_permutes y hy) _
    · intro i hi0 hi2 hid
      rw [show i = 1 from by omega, Function.iterate_one] at hid
      exact (hkey x hx).1 (congrFun hid x)
    · funext y
      simpa [Function.iterate_succ_apply', Equiv.Perm.mul_apply] using
        congrFun (congrArg DFunLike.coe hnode_sq) y
  · rintro ⟨hd, hx⟩
    have hk_pos : (H.face x).ncard ≠ 0 :=
      ((Set.ncard_pos hAfin).mpr ⟨x, H.mem_face_self x⟩).ne'
    have hsimple := DIH2K_IMP_SIMPLE_HYPERMAP hd hk_pos
    obtain ⟨hcard, hcover_all, _, hedgeOrd, _⟩ := hd
    have hcover := hcover_all x hx
    have h := Set.ncard_union_add_ncard_inter (H.face x) ((H.nodeMap : α → α) '' H.face x) hAfin hBfin
    rw [← hcover, Set.ncard_coe_finset, hcard, hBcard] at h
    have hdisj : H.face x ∩ ((H.nodeMap : α → α) '' H.face x) = ∅ :=
      (Set.ncard_eq_zero (hAfin.subset Set.inter_subset_left)).mp (by omega)
    exact ⟨hedgeOrd, hx, hsimple, hdisj, hcover⟩

theorem DIH_K_HYP_E_PRIME {v : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN v V E) {H1 H2 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 v V E H1)
    (h2 : IsHypOn_p10 v (vPrime_p3 V FF) (ePrime_p3 E FF) H2) {x : V3 × V3}
    (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x) (hsimp : H2.Simple)
    (hcard : 2 < Set.ncard FF) :
    dih2k_p3 H2 (Set.ncard FF) := by
  have hface2 : FF = H2.face x := LOCALIZE_PRESERVE_FACE _hfan h1 h2 hx hFF
  have hx_d2 : x ∈ H2.darts := lvd_mem_darts h2
    (IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hx (hFF.symm ▸ H1.mem_face_self x))
  have hedge_sq := lvd_edgeMap_sq h2
  have hedge2 : hasOrders_p3 (H2.edgeMap : V3 × V3 → V3 × V3) 2 := by
    rw [HAS_ORD2_INTERPRET]
    refine ⟨funext fun d => by simpa [Equiv.Perm.mul_apply] using congrFun (congrArg DFunLike.coe hedge_sq) d,
      fun hid => ?_⟩
    have hid' : H2.edgeMap = 1 := Equiv.ext fun d => congrFun hid d
    have hn : H2.nodeMap = H2.faceMap.symm :=
      eq_inv_of_mul_eq_one_left (by simpa [hid'] using H2.hypermap_cyclic.1)
    have hsimple := hsimp x hx_d2
    rw [Hypermap.node, hn, H2.faceMap_permutes.orbitMap_symm x, ← Hypermap.face, Set.inter_self, ← hface2] at hsimple
    rw [hsimple, Set.ncard_singleton] at hcard
    omega
  have hdisj : H2.face x ∩ ((H2.nodeMap : V3 × V3 → V3 × V3) '' H2.face x) = ∅ :=
    hface2 ▸ (FF_DISJOINT_ITS_IMAGE_CARD_EQ _hfan h1 h2 hx hFF hsimp hcard).1
  have hcover : (↑H2.darts : Set (V3 × V3)) =
      H2.face x ∪ ((H2.nodeMap : V3 × V3 → V3 × V3) '' H2.face x) := by
    have hgt1 : 1 < Set.ncard FF := by omega
    have hdarts : (↑H2.darts : Set (V3 × V3)) = FF ∪ (eeOfHyp_p3 v V E) '' FF :=
      h2.1.trans (FAN_FACE_GT1_IMAGE_EE_OF_HYP _hfan h1 hx hFF hgt1)
    have himg_e : (eeOfHyp_p3 v V E) '' FF = (H2.edgeMap : V3 × V3 → V3 × V3) '' FF :=
      Set.image_congr fun y hy => by rw [h2.2.1]; exact CARD_GT1_EE_OF_HYP_E_PRIME_EQ _hfan h1 h2 hx hFF hgt1 y hy
    have hmul : H2.nodeMap * H2.faceMap = H2.edgeMap :=
      (eq_inv_of_mul_eq_one_left H2.hypermap_cyclic.1).trans (inv_eq_of_mul_eq_one_left hedge_sq)
    have hcomp : (H2.edgeMap : V3 × V3 → V3 × V3) = (H2.nodeMap : V3 × V3 → V3 × V3) ∘ H2.faceMap :=
      funext fun d => by simpa [Equiv.Perm.mul_apply] using (congrFun (congrArg DFunLike.coe hmul) d).symm
    rw [hdarts, himg_e, hcomp, Set.image_comp, hface2, ← (ENF_IMAGE_ITSELF H2 x).2.2]
  have hres := (DIH2K_FACE_SIMPLIZED (H := H2) (x := x)).mp ⟨hedge2, hx_d2, hsimp, hdisj, hcover⟩
  exact hface2.symm ▸ hres.1

/-! ## The main theorem `LVDUCXU` -/

theorem LVDUCXU {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V)
    (hFF : FF = H1.face x) {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2) :
    FF = H2.face x ∧
      (∀ y ∈ FF, azimInFan_p3 y E = azimInFan_p3 y (ePrime_p3 E FF) ∧
        wedgeInFanGe_p3 y E = wedgeInFanGe_p3 y (ePrime_p3 E FF) ∧
        wedgeInFanGt_p3 y E = wedgeInFanGt_p3 y (ePrime_p3 E FF)) ∧
      (2 < Set.ncard FF ∧ H2.Simple →
        localFan_p3 (vPrime_p3 V FF) (ePrime_p3 E FF) FF) := by
  have hface2 := LOCALIZE_PRESERVE_FACE _hfan h1 h2 hx hFF
  exact ⟨hface2, fun y hy => ⟨AZIM_IN_FAN_EQ_IZIM_E_PRIME _hfan h1 hx hFF hy,
      WEDGE_IN_FAN_EQ_WITH_E_PRIME _hfan h1 hx hFF hy⟩,
    fun ⟨hcard, hsimp⟩ => ⟨H2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
      lvd_fan_vPrime_ePrime _hfan h1 hx hFF,
      ⟨x, lvd_mem_darts h2 (IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hx (hFF.symm ▸ H1.mem_face_self x)), hface2⟩,
      DIH_K_HYP_E_PRIME _hfan h1 h2 hx hFF hsimp hcard⟩⟩

end Kepler.Text
