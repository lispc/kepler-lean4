/-
Kepler/Text/Local/FullySurroundedSlice.lean — Consolidated `FullySurrounded → ConvexLocalFan`
face-slice localization module (Tier-1 Boundary Redesign B4a).

Provides:
* `p21_hL_of_fullySurrounded`: every face of a fully-surrounded fan is a `ConvexLocalFan`
* `p20_face_representation`: face-set orbit witness (`u ∈ H.faceSet → ∃ x ∈ H.darts, u = H.face x`)
* `p22a_*`, `p22b_*`, `p22c_*`, `p22c2_*`, `p22dK_*` helpers consumed by `LpGeoSplitFan` and `LpSplitTauPent`.
-/
module

public import Kepler.Text.Fan.AzimBridge
public import Kepler.Text.Fan.GaussBonnet.ConformingBridge
public import Kepler.Text.Local.LocalFan.InverseFaceLocalization
public import Kepler.Text.Local.LocalFan.LunarAngleMono
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Local.TameLp.Root

/-!
# Kepler.Text.Local.FullySurroundedSlice

Consolidated `FullySurrounded → ConvexLocalFan` face-slice localization module,
providing `p21_hL_of_fullySurrounded`, `p20_face_representation`, and
face-orbit / angle helpers for LP split-fan estimates.
-/

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical Kepler.Text.TameLp

theorem p20_face_representation {α : Type*} [DecidableEq α] (H : Hypermap α)
    {u : Set α} (hu : u ∈ H.faceSet) :
    ∃ x, x ∈ H.darts ∧ u = H.face x :=
  let ⟨x, hx, hxu⟩ := hu; ⟨x, hx, hxu.symm⟩

/-! ## 1. Face Size ≥ 3 and Fully-Surrounded Degree / `fan80` / Conforming -/

theorem p22c3_cardFaceGe3_of_degGt1 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E)
    (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    3 ≤ ((hypermapOfFanTl V E hfan).face d).ncard := by
  set H := hypermapOfFanTl V E hfan
  have hdarts : d ∈ H.darts := mem_dartsTl hd
  have hf_d_eq : H.faceMap d = (d.2, inverseSigmaFan 0 V E d.2 d.1) := by
    rw [faceMapTl_apply hd]; rfl
  have hne : H.faceMap d ≠ d := fun he =>
    edge_ne_of_fan hfan hd (by rw [hf_d_eq, Prod.mk.injEq] at he; exact he.1.symm)
  have hfd1 : H.faceMap d ∈ dart1OfFan V E := dartsTl_coe ▸ H.faceMap_permutes.apply_mem hdarts
  have hfin : (H.face d).Finite := orbitMap_finite H.faceMap_permutes d
  have hpair : ({d, H.faceMap d} : Set (V3 × V3)) ⊆ H.face d := fun _ hz => by
    rcases hz with h | h
    · exact h ▸ H.mem_face_self d
    · exact h ▸ apply_mem_orbitMap H.faceMap d
  have h2 : 2 ≤ (H.face d).ncard :=
    Set.ncard_pair hne.symm ▸ Set.ncard_le_ncard hpair hfin
  by_contra hcon
  have hsub_eq : ({d, H.faceMap d} : Set (V3 × V3)) = H.face d :=
    Set.eq_of_subset_of_ncard_le hpair (by rw [Set.ncard_pair hne.symm]; omega) hfin
  have hf2 : H.faceMap (H.faceMap d) ∈ ({d, H.faceMap d} : Set (V3 × V3)) := by
    rw [hsub_eq]
    have h := pow_apply_mem_orbitMap H.faceMap 2 d
    rwa [pow_two, Equiv.Perm.mul_apply] at h
  rcases hf2 with h22 | h22
  · have hι : inverseSigmaFan 0 V E d.2 d.1 = d.1 := by
      have h : H.faceMap (H.faceMap d) = (d.1, d.2) := h22
      rw [faceMapTl_apply hfd1, hf_d_eq] at h
      exact (Prod.mk.injEq .. ▸ h).1
    have hfan21 := FAN_in_setOfEdge 0 V E d.2 d.1 hfan (Set.pair_comm d.2 d.1 ▸ hd)
    obtain ⟨hmem, hsig⟩ := inverseSigmaFan_eq hfan hfan21.2.2.1 hι
    have hne1 : setOfEdge d.2 V E ≠ {d.1} := fun he => by
      have := hcard d.2 hfan21.1; rw [he, Set.ncard_singleton] at this; omega
    exact (SIGMA_FAN hne1 hfan hmem).2.1 hsig
  · exact hne (H.faceMap.injective h22)

theorem p22c3_cardSetOfEdgeGt1ImpCardFaceGe3 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    {x : V3 × V3} (hx : x ∈ dartOfFan V E) :
    3 ≤ ((hypermapOfFanTl V E hfan).face x).ncard := by
  rcases hx with ⟨-, h1V, hiso⟩ | h
  · have := hcard x.1 h1V; simp [hiso] at this
  · exact p22c3_cardFaceGe3_of_degGt1 (d := x) hfan h hcard

theorem p22a_fs_has_edge {V : Set V3} {E : Set (Set V3)} (hfs : FullySurrounded V E) :
    ∀ v ∈ V, ∃ w, {v, w} ∈ E := fun v hv => by
  by_contra hcon
  have hiso : setOfEdge v V E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => hcon ⟨w, hw.1⟩
  have hπ := hfs (v, v) (Or.inl ⟨rfl, hv, hiso⟩)
  unfold azimDart at hπ; simp only [↓reduceIte] at hπ; linarith [Real.pi_pos]

theorem p22a_fs_ncard_gt1 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard := fun v hv =>
  let ⟨w, hw⟩ := p22a_fs_has_edge hfs v hv
  yk6_fs_ncard_gt1 hfan hfs (show (v, w) ∈ dart1OfFan V E from hw)

theorem p22a_fully_surrounded_imp_conforming {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (h80 : fan80 0 V E) :
    conformingFan 0 V E hfan :=
  PIIJBJK 0 V E hfan ⟨hfan, p22a_fs_ncard_gt1 hfan hfs, h80⟩

theorem p22b_inE_imp_in_dart {V : Set V3} {E : Set (Set V3)} {v u : V3}
    (h : {v, u} ∈ E) : (v, u) ∈ dartOfFan V E :=
  Or.inr h

theorem p22b_azimDart_dart1 {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hfan : FAN 0 V E) (hd : d ∈ dart1OfFan V E)
    (hcard : 1 < (setOfEdge d.1 V E).ncard) :
    azimDart V E d = azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) := by
  unfold Fan.azimDart Fan.azimFan
  simp [edge_ne_of_fan hfan hd, hcard]

theorem p22b_fs_dartOfFan_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) :
    dartOfFan V E = dart1OfFan V E := by
  have hempty : {d : V3 × V3 | d.1 = d.2 ∧ d.1 ∈ V ∧ setOfEdge d.1 V E = ∅} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun d ⟨_, h1V, hiso⟩ => by
      obtain ⟨w, hw⟩ := p22a_fs_has_edge hfs d.1 h1V
      have hmem : w ∈ setOfEdge d.1 V E := (properties_of_setOfEdge_fan 0 V E d.1 w hfan).mp hw
      exact (hiso ▸ hmem).elim
  unfold dartOfFan; rw [hempty, Set.empty_union]

theorem p22b_fs_azimDart_eq {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hd : d ∈ dartOfFan V E) :
    azimDart V E d = azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) := by
  have hd1 : d ∈ dart1OfFan V E := p22b_fs_dartOfFan_eq hfan hfs ▸ hd
  exact p22b_azimDart_dart1 hfan hd1
    (p22a_fs_ncard_gt1 hfan hfs d.1 (hfan.1 (Set.mem_sUnion_of_mem (by simp) hd1)))

theorem p22b_azimDart_pos {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    ∀ d ∈ dartOfFan V E, 0 < azimDart V E d := by
  intro d hd
  unfold Fan.azimDart Fan.azimFan
  by_cases heq : d.1 = d.2
  · simp [heq, Real.pi_pos]
  · simp only [heq, ↓reduceIte]
    by_cases hcard : 1 < (setOfEdge d.1 V E).ncard
    · simp only [hcard, ↓reduceIte]
      have hd1 : d ∈ dart1OfFan V E := hd.resolve_left fun h => heq h.1
      have hmem : d.2 ∈ setOfEdge d.1 V E := (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd1
      have hne : setOfEdge d.1 V E ≠ {d.2} := fun h => by
        rw [h, Set.ncard_singleton] at hcard; omega
      obtain ⟨hσmem, hσne, -⟩ := SIGMA_FAN hne hfan hmem
      refine lt_of_le_of_ne (azim_nonneg _ _ _ _) fun h0 => hσne.symm <|
        unique_azim0_point_fan hfan hd1 ((properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr hσmem) h0.symm
    · simp [hcard, Real.pi_pos]

theorem p22b_fully_surrounded_imp_fan80 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) : fan80 0 V E := fun v u hvu => by
  have hd : (v, u) ∈ dartOfFan V E := Or.inr hvu
  rw [← p22b_fs_azimDart_eq hfan hfs hd]
  exact ⟨p22b_azimDart_pos hfan (v, u) hd, hfs (v, u) hd⟩

/-! ## 2. `azimDart` ↔ `azimInFan_p3` and Localization Conditionals -/

theorem p22c_azimDart_eq_azimInFan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {x : V3 × V3} (hx : {x.1, x.2} ∈ E) :
    azimDart V E x = azimInFan_p3 x E := by
  have hEE : EE_p3 x.1 E = setOfEdge x.1 V E := Set.ext fun w =>
    ⟨fun h => ⟨h, hfan.1 (Set.mem_sUnion_of_mem (by simp) h)⟩, fun h => h.1⟩
  have hmem : x.2 ∈ setOfEdge x.1 V E := ⟨hx, hfan.1 (Set.mem_sUnion_of_mem (by simp) hx)⟩
  unfold Fan.azimDart Fan.azimFan azimInFan_p3
  rw [ite_eq_right_iff.mpr fun h => absurd h (edge_ne_of_fan hfan hx), hEE]
  by_cases hc : 1 < (setOfEdge x.1 V E).ncard
  · simp only [hc, ↓reduceIte]
    rw [show azimCycle_p3 (setOfEdge x.1 V E) 0 x.1 x.2 = sigmaFan 0 V E x.1 x.2 from
      AZIM_CYCLE_EQ_SIGMA_FAN_ALT hfan hmem]
  · simp [hc]

theorem p22c2_face_subset_darts {α : Type*} [DecidableEq α] (H : Hypermap α)
    {x : α} (hx : x ∈ H.darts) :
    H.face x ⊆ ↑H.darts :=
  orbitMap_subset_of_permutesOn H.faceMap_permutes hx

theorem p22c2_dartsOfHyp_subset {V : Set V3} {E : Set (Set V3)} (hfs : FullySurrounded V E) :
    dartsOfHyp_p3 E V ⊆ {d : V3 × V3 | {d.1, d.2} ∈ E} := by
  rintro d (hord | hself)
  · exact hord
  · obtain ⟨w, hw⟩ := p22a_fs_has_edge hfs d.1 hself.2.1
    exact (hself.2.2 ▸ (show w ∈ EE_p3 d.1 E from hw)).elim

theorem p22c2_f_surr_localization_cond {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hcard : 2 < FF.ncard) (hsimple : H2.Simple)
    (hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF)) :
    LocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF ∧
    FF = H2.face x ∧
    (∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y) ∧
    (∀ y ∈ FF, wedgeInFanGt_p2 y E = wedgeInFanGt_p2 y (ePrime_p3 E FF)) ∧
    (∀ y ∈ FF, wedgeInFanGe_p2 y E = wedgeInFanGe_p2 y (ePrime_p3 E FF)) := by
  obtain ⟨hface2, hazimWedge, hlocal⟩ := LVDUCXU hfan h1 hx hFF h2
  have hxH1 : x ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1 hxH1
  have hfan' : FAN 0 (vPrime_p3 V FF) (ePrime_p3 E FF) :=
    IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, hxH1, hFF⟩
  refine ⟨LocalFan.of_localFan_p3 (hlocal ⟨hcard, hsimple⟩) hno, hface2, fun y hy => ?_,
    fun y hy => (hazimWedge y hy).2.2, fun y hy => (hazimWedge y hy).2.1⟩
  have hyE : {y.1, y.2} ∈ E := p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hy)
  calc azimDart V E y = azimInFan_p3 y E := p22c_azimDart_eq_azimInFan hfan hyE
    _ = azimInFan_p3 y (ePrime_p3 E FF) := (hazimWedge y hy).1
    _ = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y :=
        (p22c_azimDart_eq_azimInFan hfan' ⟨y.1, y.2, rfl, hyE, hy⟩).symm

theorem p22c3_fullySurrounded_cardFaceGe3 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {x : V3 × V3} (hx : x ∈ dartOfFan V E) :
    3 ≤ ((hypermapOfFanTl V E hfan).face x).ncard :=
  p22c3_cardSetOfEdgeGt1ImpCardFaceGe3 hfan (p22a_fs_ncard_gt1 hfan hfs) hx

theorem p22c3_hcard_bridge {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V)
    {FF : Set (V3 × V3)} (hFF : FF = H1.face x) (hfs : FullySurrounded V E) :
    2 < FF.ncard := by
  have h3 := p22c3_fullySurrounded_cardFaceGe3 hfan hfs (Or.inr (p22c2_dartsOfHyp_subset hfs hx))
  have hperm : H1.faceMap = (hypermapOfFanTl V E hfan).faceMap := Equiv.ext fun d => by
    rw [congrFun h1.2.2.2 d, ffOfHyp_p3_eq_faceMap hfan d]; rfl
  have hface : H1.face x = (hypermapOfFanTl V E hfan).face x := by
    show orbitMap H1.faceMap x = orbitMap (hypermapOfFanTl V E hfan).faceMap x; rw [hperm]
  rw [hFF, hface]; omega

theorem p22c2_f_surr_localization_cond_noHcard {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hsimple : H2.Simple)
    (hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF)) :
    LocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF ∧
    FF = H2.face x ∧
    (∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y) ∧
    (∀ y ∈ FF, wedgeInFanGt_p2 y E = wedgeInFanGt_p2 y (ePrime_p3 E FF)) ∧
    (∀ y ∈ FF, wedgeInFanGe_p2 y E = wedgeInFanGe_p2 y (ePrime_p3 E FF)) :=
  p22c2_f_surr_localization_cond hfan h1 hx hFF h2 hfs
    (p22c3_hcard_bridge hfan h1 hx hFF hfs) hsimple hno

theorem p22c2_vPrime_subset_sUnion {V : Set V3} {E : Set (Set V3)}
    {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    (hfs : FullySurrounded V E) :
    vPrime_p3 V FF ⊆ ⋃₀ ePrime_p3 E FF := by
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1 (Finset.mem_coe.mp (h1.1.symm ▸ hx))
  rintro y ⟨-, w, hyw⟩
  exact Set.mem_sUnion.mpr
    ⟨{y, w}, ⟨y, w, rfl, p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hyw), hyw⟩, by simp⟩

private theorem noIsolated_of_hsub_slice {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN 0 V E) (hsub : V ⊆ ⋃₀ E) : ∀ v ∈ V, ∃ w, {v, w} ∈ E := by
  intro v hv
  obtain ⟨e, heE, hev⟩ := Set.mem_sUnion.mp (hsub hv)
  obtain ⟨hfin, h2⟩ := hfan.2.1 e heE
  have ⟨w, hws, hwv⟩ : ∃ w ∈ hfin.toFinset, w ≠ v := by
    by_contra hcon; push Not at hcon
    have hle := (Finset.card_le_card fun x hx => Finset.mem_singleton.mpr (hcon x hx)).trans
      (Finset.card_singleton v).le
    omega
  have hsubVW : ({v, w} : Set V3) ⊆ e := by
    rintro _ (rfl | rfl); exacts [hev, hfin.mem_toFinset.mp hws]
  have hEq : ({v, w} : Set V3) = e := Set.eq_of_subset_of_ncard_le hsubVW (by
    rw [Set.ncard_pair hwv.symm, ← hfin.coe_toFinset, Set.ncard_coe_finset]; omega) hfin
  exact ⟨w, hEq ▸ heE⟩

theorem p22c2_noSlot_slice {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    (hfs : FullySurrounded V E) :
    dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF) :=
  hno_of_no_isolated <| noIsolated_of_hsub_slice
    (IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, Finset.mem_coe.mp (h1.1.symm ▸ hx), hFF⟩)
    (p22c2_vPrime_subset_sUnion h1 hx hFF hfs)

/-! ## 3. Non-Collinearity, Hypermap Equality, `Simple`, and `locSimple` -/

theorem p22d_dart1NotCollinear2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hvw : (v, w) ∈ dart1OfFan V E) :
    ¬ Collinear3 (0 : V3) v w ∧ ¬ Collinear3 (0 : V3) v (sigmaFan 0 V E v w) := by
  have hw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hvw
  have hσ : sigmaFan 0 V E v w ∈ setOfEdge v V E := by
    by_cases hne : setOfEdge v V E = {w}
    · unfold sigmaFan; simp [hne]
    · exact (SIGMA_FAN hne hfan hw).1
  exact ⟨hfan.2.2.2.2.1 {v, w} hvw,
    hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} ((properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hσ)⟩

theorem p22d_isHypOn_maps_eq {V : Set V3} {E : Set (Set V3)}
    {H1 H2 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) (h2 : IsHypOn_p10 0 V E H2) :
    H1.darts = H2.darts ∧ (H1.edgeMap : V3 × V3 → V3 × V3) = H2.edgeMap ∧
      (H1.nodeMap : V3 × V3 → V3 × V3) = H2.nodeMap ∧
      (H1.faceMap : V3 × V3 → V3 × V3) = H2.faceMap :=
  ⟨Finset.coe_injective (h1.1.trans h2.1.symm), h1.2.1.trans h2.2.1.symm,
    h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩

theorem p22d_simple_congr {α : Type*} [DecidableEq α] {H1 H2 : Hypermap α}
    (hn : H1.nodeMap = H2.nodeMap) (hf : H1.faceMap = H2.faceMap)
    (hd : H1.darts = H2.darts) (hs : H1.Simple) : H2.Simple := fun x hx => by
  have h := hs x (hd ▸ hx); rwa [Hypermap.node, Hypermap.face, hn, hf] at h

theorem p22d_simple_of_isHypOn {V : Set V3} {E : Set (Set V3)}
    {H1 H2 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) (h2 : IsHypOn_p10 0 V E H2)
    (hs : H1.Simple) : H2.Simple :=
  let ⟨hd, _, hn, hf⟩ := p22d_isHypOn_maps_eq h1 h2
  p22d_simple_congr (Equiv.ext (congrFun hn)) (Equiv.ext (congrFun hf)) hd hs

theorem p22d_slice_azimDart_lt_pi {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hcard : 2 < FF.ncard) (hsimple : H2.Simple)
    (hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF))
    {y : V3 × V3} (hy : y ∈ FF) :
    azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y < Real.pi := by
  rw [← (p22c2_f_surr_localization_cond hfan h1 hx hFF h2 hfs hcard hsimple hno).2.2.1 y hy]
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1 (Finset.mem_coe.mp (h1.1.symm ▸ hx))
  exact hfs y (Or.inr (p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hy)))

theorem p22d_simple_expand {α : Type*} [DecidableEq α] (H : Hypermap α) :
    H.Simple ↔ ∀ x ∈ H.darts,
      orbitMap H.nodeMap x ∩ orbitMap H.faceMap x = ({x} : Set α) := by
  simp only [Hypermap.Simple, Hypermap.node, Hypermap.face]

private theorem p22dG_mem_darts {x : V3} {V : Set V3} {E : Set (Set V3)}
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E V) : d ∈ HS.darts :=
  Finset.mem_coe.mp (hHS.1.symm ▸ hd)

private theorem p22dG_nn_fst_iter (x : V3) (V : Set V3) (E : Set (Set V3)) :
    ∀ (n : ℕ) (d : V3 × V3), ((nnOfHyp_p3 x V E)^[n] d).1 = d.1
  | 0, _ => rfl
  | k + 1, d => by
    rw [Function.iterate_succ_apply']
    have h1 : (nnOfHyp_p3 x V E ((nnOfHyp_p3 x V E)^[k] d)).1 = ((nnOfHyp_p3 x V E)^[k] d).1 := by
      unfold nnOfHyp_p3; split_ifs <;> rfl
    exact h1.trans (p22dG_nn_fst_iter x V E k d)

private theorem p22dG_node_iter {α : Type*} [DecidableEq α] {H : Hypermap α}
    {f : α → α} (hn : (H.nodeMap : α → α) = f) (d y : α) :
    y ∈ H.node d ↔ ∃ n : ℕ, f^[n] d = y := by
  rw [Hypermap.mem_node_iff]
  exact ⟨fun ⟨n, h⟩ => ⟨n, hn ▸ (congrFun (Equiv.Perm.coe_pow H.nodeMap n) d).symm.trans h.symm⟩,
    fun ⟨n, h⟩ => ⟨n, h.symm.trans (by rw [← hn]; exact (congrFun (Equiv.Perm.coe_pow H.nodeMap n) d).symm)⟩⟩

private theorem p22dG_face_start_unique {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x z : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    (hz : z ∈ FF) {y : V3 × V3} (hy : y ∈ FF) (hy1 : y.1 = z.1) : y = z := by
  have hdarts : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := fun d hd =>
    h1.1 ▸ H1.face_subset_darts (p22dG_mem_darts h1 hx) (hFF ▸ hd)
  have hzface : H1.face z = FF := hFF ▸ (H1.face_eq_of_mem (hFF ▸ hz)).symm
  have hedge := CARD_FF_GT1_FF_SUBSET hfan h1 hFF hcard
  have hzEE : z.2 ∈ EE_p3 z.1 E := (IN_EE_IFF_IN_E z.1 z.2).mpr (hedge z hz)
  have hyEE : y.2 ∈ EE_p3 z.1 E := hy1 ▸ (IN_EE_IFF_IN_E y.1 y.2).mpr (hedge y hy)
  have hst := CYCLIC_SET_IMP_STABLE_SET2 hfan (hedge z hz) z.2 hzEE
  rw [hst] at hyEE
  obtain ⟨n, hn⟩ := hyEE
  have hnn : (nnOfHyp_p3 0 V E)^[n] z = y := by
    have hN := N_HYP_TO_AZIM_CYCLE_LEM hfan (u := z.1) (v := z.2) (hdarts z hz) n
    simpa [hn, Prod.ext_iff, hy1] using hN
  have hnode : y ∈ H1.node z := (p22dG_node_iter h1.2.2.1 z y).mpr ⟨n, hnn⟩
  have hmem : y ∈ H1.node z ∩ H1.face z := ⟨hnode, hzface ▸ hy⟩
  rw [hsimp z (p22dG_mem_darts h1 (hdarts z hz))] at hmem
  exact Set.mem_singleton_iff.mp hmem

private theorem p22dG_face_end_unique {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    {u w : V3} (huw : (u, w) ∈ FF) {y : V3 × V3} (hy : y ∈ FF) (hy2 : y.2 = w) :
    y = (u, w) := by
  have hdarts : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := fun d hd =>
    h1.1 ▸ H1.face_subset_darts (p22dG_mem_darts h1 hx) (hFF ▸ hd)
  have hstep : ∀ d ∈ FF, (H1.faceMap : V3 × V3 → V3 × V3) d ∈ FF ∧
      ((H1.faceMap : V3 × V3 → V3 × V3) d).1 = d.2 := fun d hd => by
    refine ⟨?_, ?_⟩
    · have hm : H1.faceMap d ∈ H1.face d := by simpa using H1.pow_faceMap_mem_face d 1
      have hfd : H1.face d = FF := hFF ▸ (H1.face_eq_of_mem (hFF ▸ hd)).symm
      rwa [hfd] at hm
    · rw [h1.2.2.2]; unfold ffOfHyp_p3; simp [hdarts d hd]
  exact H1.faceMap.injective <| p22dG_face_start_unique hfan h1 hFF hx hcard hsimp
    (hstep _ huw).1 (hstep y hy).1 ((hstep y hy).2.trans (hy2.trans (hstep _ huw).2.symm))

private theorem p22dG_rev_step {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    {u w : V3} (huw : (u, w) ∈ FF) :
    (ivsAzimCycle_p3 (EE_p3 u (ePrime_p3 E FF)) 0 u w, u) ∈ FF := by
  have hfan' : FAN 0 (vPrime_p3 V FF) (ePrime_p3 E FF) :=
    IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, p22dG_mem_darts h1 hx, hFF⟩
  have hedge := CARD_FF_GT1_FF_SUBSET hfan h1 hFF hcard
  have hξFF : (azimCycle_p3 (EE_p3 u E) 0 u w, u) ∈ FF := (AZIM_CY_FST_Y_IN_FF hfan h1 hx hFF huw).1
  have hwE' : w ∈ EE_p3 u (ePrime_p3 E FF) := (IN_EE_IFF_IN_E u w).mpr ⟨u, w, rfl, hedge _ huw, huw⟩
  have hξE' : azimCycle_p3 (EE_p3 u E) 0 u w ∈ EE_p3 u (ePrime_p3 E FF) :=
    (IN_EE_IFF_IN_E u _).mpr ⟨_, u, Set.pair_comm u _, hedge _ hξFF, hξFF⟩
  have hEEeq : EE_p3 u (ePrime_p3 E FF) = ({w, azimCycle_p3 (EE_p3 u E) 0 u w} : Set V3) := by
    refine Set.Subset.antisymm (fun a ha => ?_) (by rintro _ (rfl | rfl); exacts [hwE', hξE'])
    obtain ⟨p, q, hpq, -, hpqFF⟩ := (IN_EE_IFF_IN_E u a).mp ha
    rcases Set.pair_eq_pair_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (congrArg Prod.snd (p22dG_face_start_unique hfan h1 hFF hx hcard hsimp huw hpqFF rfl))
    · exact Or.inr (congrArg Prod.fst (p22dG_face_end_unique hfan h1 hFF hx hcard hsimp hξFF hpqFF rfl))
  have hξcycle : azimCycle_p3 (EE_p3 u (ePrime_p3 E FF)) 0 u (azimCycle_p3 (EE_p3 u E) 0 u w) = w := by
    by_cases hsub : EE_p3 u (ePrime_p3 E FF) ⊆ {azimCycle_p3 (EE_p3 u E) 0 u w}
    · rw [W_SUBSET_SINGLETON_IMP_IDE hsub]; exact (Set.mem_singleton_iff.mp (hsub hwE')).symm
    · have hp := AZIM_CYCLE_PROPERTIES hsub (by rw [hEEeq]; exact (Set.finite_singleton _).insert _) 0 u
      rw [hEEeq] at hp ⊢
      exact hp.2.1.resolve_right fun h => hp.1 (Set.mem_singleton_iff.mp h)
  have hprop := PROPERTIES_OF_IVS_AZIM_CYCLE2 hfan' hwE'
  have hivs := (BIJ_AZIM_CYCLE_EE hfan' u).1 hprop.1 hξE' (hprop.2.trans hξcycle.symm)
  rwa [hivs]

private theorem p22dG_rev_face_iter {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    {z : V3 × V3} (hzrev : (z.2, z.1) ∈ FF) :
    ∀ n : ℕ, (((H2.faceMap ^ n) z).2, ((H2.faceMap ^ n) z).1) ∈ FF
  | 0 => hzrev
  | k + 1 => by
    have ih := p22dG_rev_face_iter hfan h1 hFF hx hcard hsimp h2 hzrev k
    rw [pow_succ', Equiv.Perm.mul_apply, h2.2.2.2]
    unfold ffOfHyp_p3
    split_ifs
    · exact p22dG_rev_step hfan h1 hFF hx hcard hsimp ih
    · exact ih

theorem p22d_locSimple_hypermap {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) {FF : Set (V3 × V3)}
    (hFF : FF = H1.face x) {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hcard : 2 ≤ FF.ncard) (hsimp : H1.Simple) : H2.Simple := by
  have hgt1 : 1 < FF.ncard := by omega
  have hffx : FF = H2.face x := (LVDUCXU hfan h1 hx hFF h2).1
  have hdarts' := DARTS_E_PRIME_GT1_SWITCH hfan h1 hFF hgt1
  intro z hz
  have hzS : z ∈ FF ∪ {p : V3 × V3 | (p.2, p.1) ∈ FF} := hdarts' ▸ h2.1 ▸ (hz : z ∈ (↑H2.darts : Set (V3 × V3)))
  ext y; constructor
  · rintro ⟨hyn, hyf⟩
    obtain ⟨n, hn⟩ := (p22dG_node_iter h2.2.2.1 z y).mp hyn
    have hy1 : y.1 = z.1 := hn ▸ p22dG_nn_fst_iter 0 _ _ n z
    rcases hzS with hzFF | hzT
    · have hfacez : H2.face z = FF := hffx ▸ (H2.face_eq_of_mem (hffx ▸ hzFF)).symm
      exact Set.mem_singleton_iff.mpr
        (p22dG_face_start_unique hfan h1 hFF hx hgt1 hsimp hzFF (hfacez ▸ hyf) hy1)
    · obtain ⟨m, hm⟩ := hyf
      have hyrev : (y.2, y.1) ∈ FF := hm ▸ p22dG_rev_face_iter hfan h1 hFF hx hgt1 hsimp h2 hzT m
      have hp := p22dG_face_end_unique hfan h1 hFF hx hgt1 hsimp hzT hyrev hy1
      exact Set.mem_singleton_iff.mpr (Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp))
  · intro hy; rw [Set.mem_singleton_iff.mp hy]; exact ⟨H2.mem_node_self z, H2.mem_face_self z⟩

/-! ## 4. Closed Wedge (`CLOSED_WEDGE`) and `wedgeInFanGt = wDartFan` -/

private theorem wedgeGeSplit (u0 u1 u2 u3 w : V3)
    (h2 : ¬ Collinear3 u0 u1 u2) (h3 : ¬ Collinear3 u0 u1 u3)
    (hw : w ∈ Kepler.Geom.wedge u0 u1 u2 u3) :
    ¬ Collinear3 u0 u1 w ∧
      wedgeGe u0 u1 u2 u3 = wedgeGe u0 u1 u2 w ∪ wedgeGe u0 u1 w u3 := by
  refine ⟨hw.1, Set.ext fun x => ?_⟩
  have hyx : u1 ≠ u0 := fun he => h2 (collinear3_of_eq he)
  by_cases hcol : Collinear3 u0 u1 x
  · have hx0 : azim u0 u1 u2 x = 0 := by simp [azim, hcol]
    simp only [Set.mem_union, wedgeGe, Set.mem_ofPred_eq, hx0]
    exact ⟨fun _ => Or.inl ⟨le_rfl, hw.2.1.le⟩, fun _ => ⟨le_rfl, azim_nonneg _ _ _ _⟩⟩
  · rcases le_or_gt (azim u0 u1 u2 x) (azim u0 u1 u2 w) with hle | hgt
    · simp only [Set.mem_union, wedgeGe, Set.mem_ofPred_eq]
      exact ⟨fun _ => Or.inl ⟨azim_nonneg _ _ _ _, hle⟩, fun _ => ⟨azim_nonneg _ _ _ _, hle.trans hw.2.2.le⟩⟩
    · have e1 := sum4_azim_fan hyx h2 hw.1 h3 hw.2.2.le
      have e2 := sum4_azim_fan hyx h2 hw.1 hcol hgt.le
      simp only [Set.mem_union, wedgeGe, Set.mem_ofPred_eq]
      exact ⟨fun hx => Or.inr ⟨azim_nonneg _ _ _ _, by linarith [hx.2]⟩,
        fun hx => ⟨azim_nonneg _ _ _ _, hx.elim (fun h => h.2.trans hw.2.2.le) (fun h => by linarith [h.2])⟩⟩

private theorem closedWedgeLtPi {u0 u1 u2 u3 : V3}
    (h2 : ¬ Collinear3 u0 u1 u2) (h3 : ¬ Collinear3 u0 u1 u3)
    (hlt : azim u0 u1 u2 u3 < Real.pi) :
    IsClosed (wedgeGe u0 u1 u2 u3) := by
  change IsClosed (Kepler.Text.wedgeGe_p2 u0 u1 u2 u3)
  rw [WEDGE_GE_EQ_AFF_GE hlt h2 h3]
  by_cases h23 : u2 = u3
  · rw [← h23, Set.pair_eq_singleton]; exact closed_aff_ge_2_1 h2
  · exact Kepler.Text.TameLp.yk10_isClosed_affGe22
      (fun he => h2 (collinear3_of_eq he.symm))
      (fun he => h2 (collinear3_pair_left he)) (fun he => h3 (collinear3_pair_left he))
      (fun he => h2 (collinear3_pair_right he)) (fun he => h3 (collinear3_pair_right he)) h23

private theorem closedWedgeEqPi {u0 u1 u2 u3 : V3} (h : azim u0 u1 u2 u3 = Real.pi) :
    IsClosed (wedgeGe u0 u1 u2 u3) := by
  change IsClosed (Kepler.Text.wedgeGe_p2 u0 u1 u2 u3)
  rw [AZIM_PI_WEDGE_GE_CROSS_DOT h]
  have hc : Continuous fun x : V3 => inner ℝ
      (WithLp.toLp 2 (crossProduct ((u1 - u0 : V3) : Fin 3 → ℝ)
        ((u2 - u0 : V3) : Fin 3 → ℝ)) : V3) (x - u0) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  exact isClosed_Ici.preimage (by simpa only [inner_eq_dot, WithLp.ofLp_sub] using hc)

theorem p22d_closedWedge (u0 u1 u2 u3 : V3) (h2 : ¬ Collinear3 u0 u1 u2)
    (h3 : ¬ Collinear3 u0 u1 u3) : IsClosed (wedgeGe u0 u1 u2 u3) := by
  rcases lt_trichotomy (azim u0 u1 u2 u3) Real.pi with hlt | heq | hgt
  · exact closedWedgeLtPi h2 h3 hlt
  · exact closedWedgeEqPi heq
  · set w : V3 := (2 : ℝ) • u0 - u2
    have hmid0 : u0 ∈ conv0_p2 ({u2, w} : Set V3) := by
      have hm := IN_CONV0 (x := u2) (y := w) (a := (1 : ℝ)) (b := 1) one_pos one_pos
      have heq : (1 / (1 + 1 : ℝ)) • ((1 : ℝ) • u2 + (1 : ℝ) • w) = u0 := by
        rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, one_smul, one_smul]; dsimp only [w]; module
      rwa [heq] at hm
    have hcol : ¬ Collinear ℝ ({u0, u2, u1} : Set V3) := fun hc =>
      h2 (show Collinear ℝ ({u0, u1, u2} : Set V3) from
        (show ({u0, u2, u1} : Set V3) = {u0, u1, u2} by ext; simp; tauto) ▸ hc)
    have hazim : azim u0 u1 u2 w = Real.pi := IN_CONV0_IMP_AZIM_PI hcol hmid0
    have hwcol : ¬ Collinear3 u0 u1 w := fun hc => Real.pi_ne_zero (hazim ▸ by simp [azim, hc])
    have hsum := sum4_azim_fan (fun (he : u1 = u0) => h2 (he ▸ collinear3_of_eq rfl)) h2 hwcol h3 (hazim ▸ hgt.le)
    have hlt2 : azim u0 u1 w u3 < Real.pi := by linarith [(AZIM_RANGE u0 u1 u2 u3).2]
    obtain ⟨-, hsplit⟩ := wedgeGeSplit u0 u1 u2 u3 w h2 h3 ⟨hwcol, hazim ▸ Real.pi_pos, hazim ▸ hgt⟩
    rw [hsplit]
    exact (closedWedgeEqPi hazim).union (closedWedgeLtPi hwcol h3 hlt2)

theorem p22d_wedgeInFanGt_eq_wDartFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    wedgeInFanGt_p2 d E = wDartFan 0 V E (0, d.1, d.2, extensionSigmaFan 0 V E d.1 d.2) := by
  have hdm : d.2 ∈ setOfEdge d.1 V E := (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.2.1
  have hfin : (setOfEdge d.1 V E).Finite := remark_finite_fan1 d.1 V E hfan.2.2.1.1
  simp only [wedgeInFanGt_p2, wDartFan, gt_iff_lt, EE_elim hfan d.1]
  by_cases hgt : 1 < (setOfEdge d.1 V E).ncard
  · simp only [hgt, ↓reduceIte]; rw [AZIM_CYCLE_EQ_SIGMA_FAN_ALT hfan hdm]; rfl
  · have hpos : 0 < (setOfEdge d.1 V E).ncard := (Set.ncard_pos hfin).mpr ⟨d.2, hdm⟩
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (by omega : (setOfEdge d.1 V E).ncard = 1)
    have hsoe : setOfEdge d.1 V E = {d.2} := by
      have : d.2 = x := Set.mem_singleton_iff.mp (hx ▸ hdm)
      rw [hx, this]
    simp only [hsoe, ↓reduceIte]; ext y; simp [Set.mem_sdiff]

/-! ## 5. `ConvexLocalFan` Assembly and `p21_hL_of_fullySurrounded` -/

theorem p22dJ_vPrime_subset_wedgeInFanGe {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x0 : V3 × V3} (hx : x0 ∈ dartsOfHyp_p3 E V)
    (hFF : FF = H1.face x0) (hfs : FullySurrounded V E)
    (hclosed : ∀ u0 u1 u2 u3 : V3, ¬ Collinear3 u0 u1 u2 → ¬ Collinear3 u0 u1 u3 →
      IsClosed (wedgeGe u0 u1 u2 u3))
    (hazimDart : ∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y)
    {x : V3 × V3} (hxF : x ∈ FF) :
    vPrime_p3 V FF ⊆ wedgeInFanGe x (ePrime_p3 E FF) := by
  have hxH1 : x0 ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1 hxH1
  have hFFdart1 : ∀ d ∈ FF, d ∈ dart1OfFan V E := fun d hd => p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hd)
  have hx1 : x ∈ dart1OfFan V E := hFFdart1 x hxF
  have hxE2 : ({x.1, x.2} : Set V3) ∈ ePrime_p3 E FF := ⟨x.1, x.2, rfl, hx1, hxF⟩
  have hncard1 : 1 < (setOfEdge x.1 V E).ncard :=
    p22a_fs_ncard_gt1 hfan hfs x.1 (FAN_in_setOfEdge 0 V E x.1 x.2 hfan hx1).1
  have hfan' := IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x0, hxH1, hFF⟩
  have hfan80 := p22b_fully_surrounded_imp_fan80 hfan hfs
  have hconf := p22a_fully_surrounded_imp_conforming hfan hfs hfan80
  have hfaceOrb : H1.face x0 = orbitF_p3 (ffOfHyp_p3 0 V E) x0 := by
    show orbitMap H1.faceMap x0 = orbitF_p3 (ffOfHyp_p3 0 V E) x0
    ext; simp only [orbitMap, orbitF_p3, Equiv.Perm.coe_pow, h1.2.2.2]
  have hFFface : FF = @Hypermap.face (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) x0 := by
    show FF = orbitMap _ x0; rw [hFF, hfaceOrb, orbitMap_LA1faceMap_eq_orbitF hfan x0]
  have hx1' : x0 ∈ (@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan)) := by
    rw [← Finset.mem_coe, dartsLA1 0 V E hfan]; exact hFFdart1 x0 (hFF ▸ H1.mem_face_self x0)
  have hFFmem : FF ∈ (@Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan)) := by
    rw [hFFface]
    exact (@Hypermap.mem_darts_iff_face_mem (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) x0).mp hx1'
  have hwd : wDartFan 0 V E (0, x.1, x.2, sigmaFan 0 V E x.1 x.2) =
      Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) := by
    simp only [wDartFan, hncard1, ↓reduceIte]
  have hcl : closure (Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2)) ⊆
      wedgeGe 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) :=
    closure_minimal (fun _ hy => ⟨hy.2.1.le, hy.2.2.le⟩)
      (hclosed 0 x.1 x.2 _ (p22d_dart1NotCollinear2 hfan hx1).1 (p22d_dart1NotCollinear2 hfan hx1).2)
  have hbrE : 1 < (ee x.1 E).ncard := by
    rw [show ee x.1 E = EE_p2 x.1 E from rfl, EE_elim hfan x.1]; exact hncard1
  have hazimIn : azimInFan x E = azimInFan x (ePrime_p3 E FF) := by
    rw [azimInFan_eq_azimInFan_p3 hfan hx1, azimInFan_eq_azimInFan_p3 hfan' hxE2,
      ← p22c_azimDart_eq_azimInFan hfan hx1, ← p22c_azimDart_eq_azimInFan hfan' hxE2]
    exact hazimDart x hxF
  rintro z ⟨hzV, w, hzw⟩
  have hzwE : ({z, w} : Set V3) ∈ E := hFFdart1 (z, w) hzw
  have hpc := POINT_IN_CLOSURE_AFF_GT_1_2 0 z w (fun he => hfan.2.2.2.1 (he ▸ hzV))
    (fun he => hfan.2.2.2.1 (he ▸ (FAN_in_setOfEdge 0 V E z w hfan hzwE).2.1))
    (edge_ne_of_fan hfan hzwE)
  have hA3 := AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl V E FF (z, w) hfan hconf.1 hfan80 hFFmem hzw
  have hA2 := DARTSET_LEADS_INTO_SUBSET_WDART_FAN hfan hFFmem hxF hconf
  have hzwedge : z ∈ wedgeGe 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) := by
    have h1 := closure_mono (hA3.trans (closure_mono (hwd ▸ hA2))) hpc
    exact hcl (by rwa [closure_closure] at h1)
  unfold wedgeInFanGe
  by_cases hbr : 1 < (ee x.1 (ePrime_p3 E FF)).ncard
  · simp only [hbr, ↓reduceIte]
    unfold azimInFan at hazimIn
    simp only [hbrE, hbr, ↓reduceIte, sigmaFan_univ_eq hfan.1] at hazimIn
    exact ⟨hzwedge.1, hazimIn ▸ hzwedge.2⟩
  · simp [hbr]

theorem p22dJ_convexLocalFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hsimple : H2.Simple)
    (hclosed : ∀ u0 u1 u2 u3 : V3, ¬ Collinear3 u0 u1 u2 → ¬ Collinear3 u0 u1 u3 →
      IsClosed (wedgeGe u0 u1 u2 u3)) :
    ConvexLocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF := by
  obtain ⟨hnc1, -, hazimDartEq, -, -⟩ := p22c2_f_surr_localization_cond_noHcard
    hfan h1 hx hFF h2 hfs hsimple (p22c2_noSlot_slice hfan h1 hx hFF hfs)
  have hxH1 : x ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := hFF ▸ p22c2_face_subset_darts H1 hxH1
  have hfan' := IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, hxH1, hFF⟩
  refine ⟨hnc1, fun y hy => ⟨?_, p22dJ_vPrime_subset_wedgeInFanGe hfan h1 hx hFF hfs hclosed hazimDartEq hy⟩⟩
  have hyE : ({y.1, y.2} : Set V3) ∈ E := p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hy)
  have hyE2 : ({y.1, y.2} : Set V3) ∈ ePrime_p3 E FF := ⟨y.1, y.2, rfl, hyE, hy⟩
  calc azimInFan y (ePrime_p3 E FF)
      = azimInFan_p3 y (ePrime_p3 E FF) := azimInFan_eq_azimInFan_p3 hfan' hyE2
    _ = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y := (p22c_azimDart_eq_azimInFan hfan' hyE2).symm
    _ = azimDart V E y := (hazimDartEq y hy).symm
    _ ≤ Real.pi := (hfs y (Or.inr hyE)).le

theorem p22dJ_convexLocalFan_p2 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p2 V FF) (ePrime_p2 E FF) H2)
    (hfs : FullySurrounded V E) (hsimple : H2.Simple)
    (hclosed : ∀ u0 u1 u2 u3 : V3, ¬ Collinear3 u0 u1 u2 → ¬ Collinear3 u0 u1 u3 →
      IsClosed (wedgeGe u0 u1 u2 u3)) :
    ConvexLocalFan (vPrime_p2 V FF) (ePrime_p2 E FF) FF :=
  p22dJ_convexLocalFan hfan h1 hx hFF h2 hfs hsimple hclosed

theorem p22dK_H1_simple {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {H1 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) : H1.Simple := by
  have hs := SRPRNPL hfan (p22a_fully_surrounded_imp_conforming hfan hfs (p22b_fully_surrounded_imp_fan80 hfan hfs))
  have hno0 : dartsOfHyp_p3 E V = dart1OfFan V E := hno_of_no_isolated (p22a_fs_has_edge hfs)
  have hd : @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V E hfan) = H1.darts :=
    Finset.coe_injective (by rw [dartsLA1 0 V E hfan, ← hno0, ← h1.1])
  have he : @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V E hfan) = H1.edgeMap :=
    Equiv.ext fun d => congrFun ((eeOfHyp_p3_eq_edgeMapLA1_fun hfan).symm.trans h1.2.1.symm) d
  have hn : @Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V E hfan) = H1.nodeMap :=
    Equiv.ext fun d => congrFun ((nnOfHyp_p3_eq_nodeMapLA1_fun hfan).symm.trans h1.2.2.1.symm) d
  have hf : @Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V E hfan) = H1.faceMap :=
    Equiv.ext fun d => congrFun ((ffOfHyp_p3_eq_faceMapLA1_fun hfan).symm.trans h1.2.2.2.symm) d
  exact (Simple_congr_inst hd he hn hf).mp hs

theorem p22c2_f_surr_localization_cond_full {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) :
    LocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF ∧
    FF = H2.face x ∧
    (∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y) ∧
    (∀ y ∈ FF, wedgeInFanGt_p2 y E = wedgeInFanGt_p2 y (ePrime_p3 E FF)) ∧
    (∀ y ∈ FF, wedgeInFanGe_p2 y E = wedgeInFanGe_p2 y (ePrime_p3 E FF)) := by
  have hcard := p22c3_hcard_bridge hfan h1 hx hFF hfs
  exact p22c2_f_surr_localization_cond hfan h1 hx hFF h2 hfs hcard
    (p22d_locSimple_hypermap hfan h1 hx hFF h2 hcard.le (p22dK_H1_simple hfan hfs h1))
    (p22c2_noSlot_slice hfan h1 hx hFF hfs)

theorem p22dK_isHypOn_dart {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hno : dartsOfHyp_p3 E V = dart1OfFan V E) :
    IsHypOn_p10 0 V E (hypermap_toDart (hypermapOfFan 0 V E hfan)) :=
  ⟨by show ((hypermap_toDart (hypermapOfFan 0 V E hfan)).darts : Set (V3 × V3)) = _; rw [toDart_darts]; exact (dartsLA1 0 V E hfan).trans hno.symm,
    (eeOfHyp_p3_eq_edgeMap_fun hfan).symm,
    (nnOfHyp_p3_eq_nodeMap_fun hfan).symm,
    (ffOfHyp_p3_eq_faceMap_fun hfan).symm⟩

theorem p21_hL_of_fullySurrounded {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) :
    ∀ d, d ∈ (hypermapOfFanTl V E hfan).darts →
      ConvexLocalFan (vPrime_p2 V ((hypermapOfFanTl V E hfan).face d))
        (ePrime_p2 E ((hypermapOfFanTl V E hfan).face d))
        ((hypermapOfFanTl V E hfan).face d) := by
  intro d hd
  let FF := (hypermapOfFanTl V E hfan).face d
  let H1 := hypermap_toDart (hypermapOfFan 0 V E hfan)
  have hno0 : dartsOfHyp_p3 E V = dart1OfFan V E := hno_of_no_isolated (p22a_fs_has_edge hfs)
  have h1 : IsHypOn_p10 0 V E H1 := p22dK_isHypOn_dart hfan hno0
  have hx : d ∈ dartsOfHyp_p3 E V := by
    have hd1 : d ∈ ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan 0 V E hfan)) : Set (V3 × V3)) := Finset.mem_coe.mpr (dartsTl_eq ▸ hd)
    rw [hno0, ← dartsLA1 0 V E hfan]; exact hd1
  have hFF : FF = H1.face d := rfl
  have hfan' := IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, d, Finset.mem_coe.mp (h1.1.symm ▸ hx), hFF⟩
  have h2 := p22dK_isHypOn_dart hfan' (p22c2_noSlot_slice hfan h1 hx hFF hfs)
  have hsimple := p22d_locSimple_hypermap hfan h1 hx hFF h2
    (p22c3_hcard_bridge hfan h1 hx hFF hfs).le (p22dK_H1_simple hfan hfs h1)
  exact p22dJ_convexLocalFan_p2 hfan h1 hx hFF h2 hfs hsimple p22d_closedWedge

end Kepler.Text
