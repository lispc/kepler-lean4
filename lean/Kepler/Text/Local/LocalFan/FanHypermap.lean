module

public import Kepler.Text.Local.LocalFan.AzimCycle

@[expose] public section

/-!
# Fan Hypermap Darts, Orbits, and Face-Vertex Bijection (`WRGCVDR.hl` Part 2)

Port of the fan-hypermap dart and bijection machinery from Flyspeck `local/WRGCVDR.hl`:
* `nnOfHyp_p3` and `ffOfHyp_p3` permutation proofs on fan darts.
* `FIRST_AAUHTVE`, `HYP_LEMMA`, and `ELMS_OF_HYPERMAP_HYP`.
* `N_HYP_TO_AZIM_CYCLE_LEM`, `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`,
  `CYCLIC_SET_IMP_STABLE_SET2`, `FAN_IMP_BIJ_V_NODE_OF_HYP`, and `BIJ_BETWEEN_FF_AND_V`.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## FAN darts machinery: `nnOfHyp_p3` / `ffOfHyp_p3` vs `nFanPair` / `fFanPair` -/

private theorem nnOfHyp_isolated {x : V3} {V : Set V3} {E : Set (Set V3)}
    {y : V3 × V3} (hy : y.1 = y.2 ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅) :
    nnOfHyp_p3 x V E y = y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inr hy
  simp only [nnOfHyp_p3, hd, ↓reduceIte]
  rw [W_SUBSET_SINGLETON_IMP_IDE (v := x) (w := y.1) (p := y.2) (by simp [hy.2.2])]

private theorem ffOfHyp_isolated {x : V3} {V : Set V3} {E : Set (Set V3)}
    {y : V3 × V3} (hy : y.1 = y.2 ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅) :
    ffOfHyp_p3 x V E y = y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inr hy
  have hE : EE_p3 y.2 E = ∅ := hy.1 ▸ hy.2.2
  simp only [ffOfHyp_p3, hd, ↓reduceIte, hE, ivsAzimCycle_p3]
  exact Prod.ext hy.1.symm hy.1

private theorem nnOfHyp_eq_nFanPair {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    nnOfHyp_p3 x V E y = nFanPair x V E y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inl hy
  have hy2 := (properties_of_setOfEdge_fan x V E y.1 y.2 hfan).mp hy
  simp only [nnOfHyp_p3, hd, ↓reduceIte, AZIM_CYCLE_EQ_SIGMA_FAN hfan hy2, nFanPair]

private theorem ffOfHyp_eq_fFanPair {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    ffOfHyp_p3 x V E y = fFanPair x V E y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inl hy
  have hw : {y.2, y.1} ∈ E := Set.pair_comm _ _ ▸ hy
  simp only [ffOfHyp_p3, hd, ↓reduceIte, IVS_AZIM_EQ_INVERSE_SIGMA_FAN hfan hw,
    inverse_sigma_fan_eq_inverse1 hfan hw, fFanPair]

private theorem sigmaFan_ne_self {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    sigmaFan x V E y.1 y.2 ≠ y.1 := fun h => by
  have hsig := sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan x V E y.1 y.2 hfan).mp hy)
  rw [h] at hsig
  exact edge_ne_of_fan hfan ((properties_of_setOfEdge_fan x V E y.1 y.1 hfan).mpr hsig) rfl

private theorem invSigmaFan_ne_self {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    inverseSigmaFan x V E y.2 y.1 ≠ y.2 := fun h => by
  have hmem := (properties_of_setOfEdge_fan x V E y.2 y.1 hfan).mp (Set.pair_comm _ _ ▸ hy)
  have h1 : extensionSigmaFan x V E y.2 (inverseSigmaFan x V E y.2 y.1) = y.1 :=
    congrFun (inverse_sigma_fan_comp hfan (u := y.1) hmem).2 y.1
  have hnm : y.2 ∉ setOfEdge y.2 V E := fun hm =>
    edge_ne_of_fan hfan ((properties_of_setOfEdge_fan x V E y.2 y.2 hfan).mpr hm) rfl
  rw [h, show extensionSigmaFan x V E y.2 y.2 = y.2 by simp [extensionSigmaFan, hnm]] at h1
  exact edge_ne_of_fan hfan hy h1.symm

/-- WRGCVDR.hl:1302 `IN_DARTS_IFF_NN_OF_HYP_TOO`. -/
theorem IN_DARTS_IFF_NN_OF_HYP_TOO {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ dartsOfHyp_p3 E V ↔ nnOfHyp_p3 x V E y ∈ dartsOfHyp_p3 E V := by
  constructor
  · rintro (h1 | h2)
    · rw [nnOfHyp_eq_nFanPair _hfan h1]; exact Or.inl (nFanPair_mem_dart1 _hfan h1)
    · rw [nnOfHyp_isolated h2]; exact Or.inr h2
  · intro hy; by_contra hnd; simp [nnOfHyp_p3, hnd] at hy

/-- WRGCVDR.hl:1372 `FAN_IMP_NN_OF_HYP_PERMUTES_DARTS`. -/
theorem FAN_IMP_NN_OF_HYP_PERMUTES_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) : permutesF_p3 (nnOfHyp_p3 x V E) (dartsOfHyp_p3 E V) := by
  refine ⟨fun d hd => (IN_DARTS_IFF_NN_OF_HYP_TOO _hfan d).mp hd,
    fun d hd => by simp [nnOfHyp_p3, hd], ?_⟩
  intro a ha b hb hab
  rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
  · rw [nnOfHyp_eq_nFanPair _hfan ha1, nnOfHyp_eq_nFanPair _hfan hb1] at hab
    simp only [nFanPair, Prod.mk.injEq] at hab
    have hmem1 := (properties_of_setOfEdge_fan x V E a.1 a.2 _hfan).mp ha1
    have hmem2 := (properties_of_setOfEdge_fan x V E b.1 b.2 _hfan).mp hb1
    rw [← hab.1] at hmem2
    exact Prod.ext hab.1 (mono_sigma_fan _hfan hmem1 hmem2 (hab.1 ▸ hab.2))
  · rw [nnOfHyp_eq_nFanPair _hfan ha1, nnOfHyp_isolated hb2] at hab
    simp only [nFanPair, Prod.ext_iff] at hab
    exact absurd (hab.2.trans (hb2.1.symm.trans hab.1.symm)) (sigmaFan_ne_self _hfan ha1)
  · rw [nnOfHyp_isolated ha2, nnOfHyp_eq_nFanPair _hfan hb1] at hab
    simp only [nFanPair, Prod.ext_iff] at hab
    exact absurd (hab.2.symm.trans (ha2.1.symm.trans hab.1)) (sigmaFan_ne_self _hfan hb1)
  · rwa [nnOfHyp_isolated ha2, nnOfHyp_isolated hb2] at hab

/-- WRGCVDR.hl:1521 `IVS_AZIM_EMPTY_IDE`. -/
theorem IVS_AZIM_EMPTY_IDE (x y t : V3) : ivsAzimCycle_p3 ∅ x y t = t := by
  simp [ivsAzimCycle_p3]

/-- WRGCVDR.hl:1529 `FAN_IMP_IN_DARTS_IFF_FF_TOO`. -/
theorem FAN_IMP_IN_DARTS_IFF_FF_TOO {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ dartsOfHyp_p3 E V ↔ ffOfHyp_p3 x V E y ∈ dartsOfHyp_p3 E V := by
  constructor
  · rintro (h1 | h2)
    · rw [ffOfHyp_eq_fFanPair _hfan h1]; exact Or.inl (fFanPair_mem_dart1 _hfan h1)
    · rw [ffOfHyp_isolated h2]; exact Or.inr h2
  · intro hy; by_contra hnd; simp [ffOfHyp_p3, hnd] at hy

/-- WRGCVDR.hl:1748 `nn_of_hyp3_alt`. -/
theorem nn_of_hyp3_alt (x : V3) (V : Set V3) (E : Set (Set V3)) (y : V3 × V3) :
    nnOfHyp_p3 x V E y =
      if y ∉ dartsOfHyp_p3 E V ∨ y ∈ selfPairs_p3 E V then y
      else (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) := by
  by_cases h : y ∈ dartsOfHyp_p3 E V
  · by_cases hs : y ∈ selfPairs_p3 E V
    · simp [nnOfHyp_isolated hs, hs]
    · simp [nnOfHyp_p3, h, hs]
  · simp [nnOfHyp_p3, h]

/-- WRGCVDR.hl:1762 `ff_of_hyp3`. -/
theorem ff_of_hyp3 (x : V3) (V : Set V3) (E : Set (Set V3)) (u : V3 × V3) :
    ffOfHyp_p3 x V E u =
      if u ∉ dartsOfHyp_p3 E V ∨ u ∈ selfPairs_p3 E V then u
      else (u.2, ivsAzimCycle_p3 (EE_p3 u.2 E) x u.2 u.1) := by
  by_cases h : u ∈ dartsOfHyp_p3 E V
  · by_cases hs : u ∈ selfPairs_p3 E V
    · simp [ffOfHyp_isolated hs, hs]
    · simp [ffOfHyp_p3, h, hs]
  · simp [ffOfHyp_p3, h]

/-- WRGCVDR.hl:1610 `FAN_IMP_FACE_MAP_PERMUTES_DARTS`. -/
theorem FAN_IMP_FACE_MAP_PERMUTES_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) : permutesF_p3 (ffOfHyp_p3 x V E) (dartsOfHyp_p3 E V) := by
  refine ⟨fun d hd => (FAN_IMP_IN_DARTS_IFF_FF_TOO _hfan d).mp hd,
    fun d hd => by simp [ffOfHyp_p3, hd], ?_⟩
  intro a ha b hb hab
  rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
  · rw [ffOfHyp_eq_fFanPair _hfan ha1, ffOfHyp_eq_fFanPair _hfan hb1] at hab
    simp only [fFanPair, Prod.mk.injEq] at hab
    have hmem := (properties_of_setOfEdge_fan x V E a.2 a.1 _hfan).mp (Set.pair_comm _ _ ▸ ha1)
    have hcomp := (inverse_sigma_fan_comp _hfan (u := a.1) hmem).2
    have h1 : extensionSigmaFan x V E a.2 (inverseSigmaFan x V E a.2 a.1) = a.1 :=
      congrFun hcomp a.1
    have h2 : extensionSigmaFan x V E a.2 (inverseSigmaFan x V E a.2 b.1) = b.1 :=
      congrFun hcomp b.1
    have hc2 : inverseSigmaFan x V E a.2 a.1 = inverseSigmaFan x V E a.2 b.1 :=
      hab.1 ▸ hab.2
    rw [hc2] at h1
    exact Prod.ext (h1.symm.trans h2) hab.1
  · rw [ffOfHyp_eq_fFanPair _hfan ha1, ffOfHyp_isolated hb2] at hab
    simp only [fFanPair, Prod.ext_iff] at hab
    exact absurd (hab.2.trans (hb2.1.symm.trans hab.1.symm)) (invSigmaFan_ne_self _hfan ha1)
  · rw [ffOfHyp_isolated ha2, ffOfHyp_eq_fFanPair _hfan hb1] at hab
    simp only [fFanPair, Prod.ext_iff] at hab
    exact absurd (hab.2.symm.trans (ha2.1.symm.trans hab.1)) (invSigmaFan_ne_self _hfan hb1)
  · rwa [ffOfHyp_isolated ha2, ffOfHyp_isolated hb2] at hab

/-- WRGCVDR.hl:1779 `FAN_IMP_FIMITE_DARTS`. -/
theorem FAN_IMP_FIMITE_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    (dartsOfHyp_p3 E V).Finite :=
  (hfan.2.2.1.1.prod hfan.2.2.1.1).subset fun _ hp => IN_DARTS_HYP_IMP_FST_SND_IN_V hfan.1 hp

/-- WRGCVDR.hl:1802 `FAN_IMP_EE_EQ_SET_OF_EDGE`. -/
theorem FAN_IMP_EE_EQ_SET_OF_EDGE {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (v : V3) : EE_p3 v E = setOfEdge v V E :=
  UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v

/-- WRGCVDR.hl:1809 `FAN_IMP_IN_SELF_PAIRS_IFF_FF_OF_HYP`. -/
theorem FAN_IMP_IN_SELF_PAIRS_IFF_FF_OF_HYP {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ selfPairs_p3 E V ↔ ffOfHyp_p3 x V E y ∈ selfPairs_p3 E V := by
  constructor
  · intro hy; rwa [ffOfHyp_isolated hy]
  · intro hy
    by_cases hd : y ∈ dartsOfHyp_p3 E V
    · rcases hd with h1 | h2
      · rw [ffOfHyp_eq_fFanPair _hfan h1, fFanPair] at hy
        exact absurd hy.1.symm (invSigmaFan_ne_self _hfan h1)
      · exact h2
    · simpa [ffOfHyp_p3, hd] using hy

/-- Kit: the `Hypermap` witness underlying `FIRST_AAUHTVE`/`HYP_LEMMA`/`ELMS_OF_HYPERMAP_HYP`. -/
private theorem p3_exists_hyp_hypermap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := by
  have hfin := FAN_IMP_FIMITE_DARTS hfan
  have hcoe : (↑hfin.toFinset : Set (V3 × V3)) = dartsOfHyp_p3 E V := hfin.coe_toFinset
  have mkPerm : ∀ {g : V3 × V3 → V3 × V3}, permutesF_p3 g (dartsOfHyp_p3 E V) →
      ∃ p : Equiv.Perm (V3 × V3),
        (∀ d, d ∉ hfin.toFinset → p d = d) ∧ (p : V3 × V3 → V3 × V3) = g := by
    intro g hp
    have himg : g '' dartsOfHyp_p3 E V ⊆ dartsOfHyp_p3 E V := Set.mapsTo_iff_image_subset.mp hp.1
    have hsurj : Set.SurjOn g (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) := by
      rw [Set.SurjOn, Set.eq_of_subset_of_ncard_le himg (Set.InjOn.ncard_image hp.2.2).ge hfin]
    have hBr := bijOn_res hcoe ⟨hp.1, hp.2.2, hsurj⟩
    refine ⟨extendPerm hfin.toFinset g hBr, extendPerm_permutes, funext fun d => ?_⟩
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · simp [hd]
    · simp [hd, hp.2.1 d hd]
  obtain ⟨pe, hpe_p, hHe⟩ := mkPerm (EE_OF_HYP_PERMUTES_DARTS x V E)
  obtain ⟨pn, hpn_p, hHn⟩ := mkPerm (FAN_IMP_NN_OF_HYP_PERMUTES_DARTS hfan)
  obtain ⟨pf, hpf_p, hHf⟩ := mkPerm (FAN_IMP_FACE_MAP_PERMUTES_DARTS hfan)
  refine ⟨⟨hfin.toFinset, pe, pn, pf, hpe_p, hpn_p, hpf_p, ?_⟩, hcoe, hHe, hHn, hHf⟩
  refine Equiv.Perm.ext fun d => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hHe, hHn, hHf]
  by_cases hd : d ∈ dartsOfHyp_p3 E V
  · rcases hd with hord | hself
    · rw [ffOfHyp_eq_fFanPair hfan hord]
      have hf1 := fFanPair_mem_dart1 hfan hord
      rw [nnOfHyp_eq_nFanPair hfan hf1]
      have hn1 : nFanPair x V E (fFanPair x V E d) ∈ dartsOfHyp_p3 E V :=
        Or.inl (nFanPair_mem_dart1 hfan hf1)
      simp only [eeOfHyp_p3, hn1, ↓reduceIte]
      exact condition_hypermap_fan hfan d hord
    · rw [ffOfHyp_isolated hself, nnOfHyp_isolated hself]
      have hd' : d ∈ dartsOfHyp_p3 E V := Or.inr hself
      simp only [eeOfHyp_p3, hd', ↓reduceIte]
      exact Prod.ext hself.1.symm hself.1
  · simp [ffOfHyp_p3, nnOfHyp_p3, eeOfHyp_p3, hd]

/-- WRGCVDR.hl:1846 `FIRST_AAUHTVE`: under `FAN`, the components of `HYP`
carry a hypermap structure with `e² = I`. -/
theorem FIRST_AAUHTVE {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
      (H.edgeMap : V3 × V3 → V3 × V3) ∘ (H.edgeMap : V3 × V3 → V3 × V3) = id := by
  obtain ⟨H, hd, he, hn, hf⟩ := p3_exists_hyp_hypermap _hfan
  refine ⟨H, hd, he, hn, hf, ?_⟩
  rw [he]; funext d
  by_cases hm : d ∈ dartsOfHyp_p3 E V
  · have hsw := (EE_OF_HYP_PERMUTES_DARTS x V E).1 d hm
    simp only [Function.comp_apply, eeOfHyp_p3, hm, ↓reduceIte] at hsw ⊢
    simp [hsw]
  · simp [eeOfHyp_p3, hm]

/-- WRGCVDR.hl:1966 `HYP_LEMMA` (structure encoding: the tuple is realized
by an honest `Hypermap`). -/
theorem HYP_LEMMA {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := p3_exists_hyp_hypermap _hfan

/-- WRGCVDR.hl:1986 `ELMS_OF_HYPERMAP_HYP` (component reading of
`hypermap (HYP (x,V,E))`). -/
theorem ELMS_OF_HYPERMAP_HYP {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      HYP_p3 x V E = ((↑H.darts : Set (V3 × V3)),
        ((H.edgeMap : V3 × V3 → V3 × V3),
          ((H.nodeMap : V3 × V3 → V3 × V3), (H.faceMap : V3 × V3 → V3 × V3)))) := by
  obtain ⟨H, hd, he, hn, hf⟩ := p3_exists_hyp_hypermap _hfan
  exact ⟨H, Prod.ext hd.symm (Prod.ext he.symm (Prod.ext hn.symm hf.symm))⟩

/-- WRGCVDR.hl:2030 `iter_sigma_fan_in_set_of_edge`. -/
theorem iter_sigma_fan_in_set_of_edge {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) (n : ℕ) :
    (sigmaFan x V E v)^[n] u ∈ setOfEdge v V E := by
  induction n with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact sigma_fan_in_setOfEdge hfan ih

/-! ## Orbits of the nn map; faces as orbits -/

/-- WRGCVDR.hl:1995 `N_HYP_TO_AZIM_CYCLE_LEM`. -/
theorem N_HYP_TO_AZIM_CYCLE_LEM {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {u v : V3} (_huv : (u, v) ∈ dartsOfHyp_p3 E V) (n : ℕ) :
    (nnOfHyp_p3 x V E)^[n] (u, v) = (u, (azimCycle_p3 (EE_p3 u E) x u)^[n] v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hkD : (nnOfHyp_p3 x V E)^[k] (u, v) ∈ dartsOfHyp_p3 E V := by
      clear ih
      induction k with
      | zero => exact _huv
      | succ j jh =>
        rw [Function.iterate_succ_apply']
        exact (IN_DARTS_IFF_NN_OF_HYP_TOO _hfan _).mp jh
    rw [ih] at hkD
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [nnOfHyp_p3, hkD]

/-- WRGCVDR.hl:2044 `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`. -/
theorem ITER_AZIM_CYCLE_EQ_ITER_SIGMA {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {v u : V3} (_hv : {v, u} ∈ E) (a : V3) (_ha : a ∈ EE_p3 v E)
    (n : ℕ) :
    (azimCycle_p3 (EE_p3 v E) x v)^[n] a = (sigmaFan x V E v)^[n] a := by
  have haE : a ∈ setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE _hfan.1 v ▸ _ha
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact AZIM_CYCLE_EQ_SIGMA_FAN _hfan (iter_sigma_fan_in_set_of_edge _hfan haE k)

/-- WRGCVDR.hl:2070 `pmp_to_iter`. -/
theorem pmp_to_iter (f : V3 → Set V3 → Set (Set V3) → V3 → V3 → V3) (x : V3) (V : Set V3)
    (E : Set (Set V3)) (v w : V3) (n : ℕ) :
    powerMapPoints_p3 f x V E v w n = (f x V E v)^[n] w := rfl

/-! ### Private aux kit and bij theorems -/

private theorem p3_nodeMem_iterate {x : V3} {V : Set V3} {E : Set (Set V3)}
    {H : Hypermap (V3 × V3)}
    (hn : (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E) (d w : V3 × V3) :
    w ∈ H.node d ↔ ∃ n : ℕ, (nnOfHyp_p3 x V E)^[n] d = w := by
  simp only [Hypermap.node, orbitMap, Set.mem_ofPred_eq, Equiv.Perm.coe_pow, hn]

/-- Faces are orbits of the face map (bridge, generic form). -/
theorem p3_faceEqOrbit {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    H.face d = orbitF_p3 (H.faceMap : α → α) d := by
  ext y; simp only [Hypermap.face, orbitMap, orbitF_p3, Set.mem_ofPred_eq, Equiv.Perm.coe_pow]

private theorem p3_fst_iterate (x : V3) (V : Set V3) (E : Set (Set V3)) :
    ∀ (m : ℕ) (d : V3 × V3), ((nnOfHyp_p3 x V E)^[m] d).1 = d.1 := by
  have hFst : ∀ d : V3 × V3, (nnOfHyp_p3 x V E d).1 = d.1 := fun d => by
    unfold nnOfHyp_p3; split <;> rfl
  intro m
  induction m with
  | zero => intro d; rfl
  | succ k ih => intro d; rw [Function.iterate_succ_apply', hFst, ih]

/-- WRGCVDR.hl:589 `DIH2K_IMP_PRE_SIMPLE_HYP`. -/
theorem p3_preSimple {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) (hk : k ≠ 0) :
    ∀ z ∈ H.darts, (H.nodeMap : α → α) z ∉ H.face z := by
  intro z hz hmem
  have hfinS : (H.face z).Finite := H.darts.finite_toSet.subset (H.face_subset_darts hz)
  have hSle : (H.face z).ncard ≤ k := by
    rw [p3_faceEqOrbit]
    exact HAVING_ORDERS_K_IMP_CARD_ORBIT_LE_K (f := (H.faceMap : α → α)) hd.2.2.1 hk z
  have hinter : H.face z ∩ ((H.nodeMap : α → α) '' H.face z) ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨_, hmem, z, H.mem_face_self z, rfl⟩
  have hcard := CARD_UNION_NOT_DISTJ_LT hfinS (hfinS.image _) hinter
  have himg : ((H.nodeMap : α → α) '' H.face z).ncard ≤ (H.face z).ncard :=
    Set.ncard_image_le hfinS
  rw [← hd.2.1 z hz, Set.ncard_coe_finset, hd.1] at hcard
  omega

/-- WRGCVDR.hl:641 `DIH2K_IMP_SIMPLE_HYPERMAP`. -/
theorem p3_simple {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) (hk : k ≠ 0) : H.Simple := by
  intro z hz
  have hnode : H.node z = {z, (H.nodeMap : α → α) z} := by
    have hno : H.node z = orbitF_p3 (H.nodeMap : α → α) z := by
      simp only [Hypermap.node, orbitMap, orbitF_p3, Equiv.Perm.coe_pow]
    rw [hno, HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW hd.2.2.2.2 two_ne_zero z]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hnlt, rfl⟩
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  ext w
  constructor
  · rintro ⟨hn', hf'⟩
    rw [hnode] at hn'
    rcases hn' with rfl | rfl
    · rfl
    · exact absurd hf' (p3_preSimple hd hk z hz)
  · rintro rfl; exact ⟨H.mem_node_self w, H.mem_face_self w⟩

/-- WRGCVDR.hl:717 `DIH_IMP_EVERY_NODE_INTER_FACE`. -/
theorem p3_everyNode {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) {a b : α} (ha : a ∈ H.darts) (hb : b ∈ H.darts) :
    ∃ d, d ∈ H.node a ∧ d ∈ H.face b := by
  have ha' : a ∈ H.face b ∪ (H.nodeMap : α → α) '' H.face b := by
    rw [← hd.2.1 b hb]; exact ha
  rcases ha' with h1 | ⟨z, hzF, hza⟩
  · exact ⟨a, H.mem_node_self a, h1⟩
  · refine ⟨z, ⟨1, ?_⟩, hzF⟩
    have h2 : (H.nodeMap : α → α)^[2] z = z := congrFun hd.2.2.2.2.2 z
    simpa [Equiv.Perm.coe_pow, ← hza] using h2

/-- WRGCVDR.hl:2080 `CYCLIC_SET_IMP_STABLE_SET2`. -/
theorem CYCLIC_SET_IMP_STABLE_SET2 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {v u : V3} (_hv : {v, u} ∈ E) (a : V3) (_ha : a ∈ EE_p3 v E) :
    EE_p3 v E = {y | ∃ n : ℕ, y = (azimCycle_p3 (EE_p3 v E) x v)^[n] a} := by
  have hEE : EE_p3 v E = setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE _hfan.1 v
  have hae : {v, a} ∈ E := (properties_of_setOfEdge_fan x V E v a _hfan).mpr (hEE ▸ _ha)
  ext y
  rw [show (y ∈ EE_p3 v E) ↔ y ∈ setOfOrbitsPointsFan x V E v a by
    rw [hEE, orbit_eq_setOfEdge _hfan hae]]
  simp only [setOfOrbitsPointsFan, Set.mem_ofPred_eq,
    ITER_AZIM_CYCLE_EQ_ITER_SIGMA _hfan _hv a _ha, eq_comm]

/-- Two darts with the same first component lie in the same node orbit. -/
private theorem p3_same_fst_node {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d1 d2 : V3 × V3} (hd1 : d1 ∈ dartsOfHyp_p3 E V)
    (hd2 : d2 ∈ dartsOfHyp_p3 E V) (h12 : d1.1 = d2.1) :
    d2 ∈ orbitF_p3 (nnOfHyp_p3 x V E) d1 := by
  rcases hd1 with ho1 | hs1 <;> rcases hd2 with ho2 | hs2
  · have hvE2 : d2.2 ∈ EE_p3 d1.1 E := h12.symm ▸ ho2
    obtain ⟨m, hm⟩ :=
      (CYCLIC_SET_IMP_STABLE_SET2 (x := x) hfan ho1 d1.2 ho1) ▸ hvE2
    exact ⟨m, by rw [N_HYP_TO_AZIM_CYCLE_LEM hfan (Or.inl ho1) m]; exact Prod.ext h12 hm.symm⟩
  · exact absurd (show d1.2 ∈ EE_p3 d1.1 E from ho1) (by rw [h12, hs2.2.2]; exact id)
  · exact absurd (show d2.2 ∈ EE_p3 d1.1 E from h12.symm ▸ ho2) (by rw [hs1.2.2]; exact id)
  · exact ⟨0, Prod.ext h12 (hs1.1.symm.trans (h12.trans hs2.1))⟩

/-- WRGCVDR.hl:2106 `FAN_IMP_BIJ_V_NODE_OF_HYP`. -/
theorem FAN_IMP_BIJ_V_NODE_OF_HYP {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
      Set.BijOn
        (fun u : V3 =>
          if u ∈ V then H.node (u, chooseNdPoint_p3 u E V) else (∅ : Set (V3 × V3)))
        V ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V) := by
  obtain ⟨H, hd, he, hn, hf⟩ := p3_exists_hyp_hypermap _hfan
  refine ⟨H, hd, he, hn, hf, ?_, ?_, ?_⟩
  · intro u hu
    simpa [hu] using Set.mem_image_of_mem H.node (choose_nd_point u E V _hfan.1 hu).2
  · intro u1 hu1 u2 hu2 heq
    simp only [hu1, hu2, ↓reduceIte] at heq
    obtain ⟨n, hnn⟩ := (p3_nodeMem_iterate hn _ _).mp (heq ▸ H.mem_node_self _)
    have hfst := p3_fst_iterate x V E n (u2, chooseNdPoint_p3 u2 E V)
    rwa [hnn] at hfst
  · rintro _ ⟨d, hdD, rfl⟩
    have hdV : d.1 ∈ V := (IN_DARTS_HYP_IMP_FST_SND_IN_V _hfan.1 hdD).1
    refine ⟨d.1, hdV, ?_⟩
    simp only [hdV, ↓reduceIte]
    have hc := (choose_nd_point d.1 E V _hfan.1 hdV).2
    exact H.node_eq_of_mem ((p3_nodeMem_iterate hn _ _).mpr (p3_same_fst_node _hfan hc hdD rfl))

/-- WRGCVDR.hl:2311 `LOCAL_FAN_IMP_FF_SUBSET_DARTS`. -/
theorem LOCAL_FAN_IMP_FF_SUBSET_DARTS {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : localFan_p3 V E FF) : FF ⊆ dartsOfHyp_p3 E V := by
  obtain ⟨H, hd, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
  rw [hFx, ← hd]; exact H.face_subset_darts hx

/-- WRGCVDR.hl:2333 `LOCAL_IMP_FINITE_DARTS`. -/
theorem LOCAL_IMP_FINITE_DARTS {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) : (dartsOfHyp_p3 E V).Finite := by
  obtain ⟨H, hd, -⟩ := h; rw [← hd]; exact H.darts.finite_toSet

/-- WRGCVDR.hl:2345 `LOCAL_FAN_FINITE_FF`. -/
theorem LOCAL_FAN_FINITE_FF {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) : FF.Finite :=
  (LOCAL_IMP_FINITE_DARTS h).subset (LOCAL_FAN_IMP_FF_SUBSET_DARTS h)

/-- Shared local-fan face properties (`FF.ncard ≠ 0` and face constancy on `FF`). -/
private theorem localFan_face_kit {FF : Set (V3 × V3)}
    {H : Hypermap (V3 × V3)} {z : V3 × V3}
    (hfin : FF.Finite) (hFF : FF = H.face z) (hdih : dih2k_p3 H FF.ncard) :
    FF.ncard ≠ 0 ∧ ∀ d ∈ FF, H.face d = FF := by
  have hk : FF.ncard ≠ 0 := by
    intro h0
    have hz : z ∈ FF := hFF ▸ H.mem_face_self z
    rw [(Set.ncard_eq_zero hfin).mp h0] at hz
    exact hz
  refine ⟨hk, fun d hdF => ?_⟩
  rw [hFF, p3_faceEqOrbit]
  exact HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT (f := (H.faceMap : V3 × V3 → V3 × V3))
    hdih.2.2.1 hk (p3_faceEqOrbit H z ▸ hFF ▸ hdF)

/-- WRGCVDR.hl:2362 `LOCAL_FAN_IMP_BIJ_FF_NODES`. -/
theorem LOCAL_FAN_IMP_BIJ_FF_NODES {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_h : localFan_p3 V E FF) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E ∧
      Set.BijOn (fun y : V3 × V3 => H.node y) FF
        ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V) := by
  have hkeep := _h
  obtain ⟨H, hd, he, hn, hf, -, ⟨z, hzd, hFF⟩, hdih⟩ := _h
  obtain ⟨hk, hface⟩ := localFan_face_kit (LOCAL_FAN_FINITE_FF hkeep) hFF hdih
  refine ⟨H, hd, he, hn, hf,
    fun d hdF => ⟨d, LOCAL_FAN_IMP_FF_SUBSET_DARTS hkeep hdF, rfl⟩, ?_, ?_⟩
  · intro d1 hd1 d2 hd2 heq
    have hnode2 : d2 ∈ H.node d1 := by rw [show H.node d1 = H.node d2 from heq]; exact H.mem_node_self d2
    have hboth : d2 ∈ H.node d1 ∩ H.face d1 := ⟨hnode2, hface d1 hd1 ▸ hd2⟩
    rw [p3_simple hdih hk d1 (H.face_subset_darts hzd (hFF ▸ hd1))] at hboth
    exact hboth.symm
  · rintro _ ⟨d, hdD, rfl⟩
    obtain ⟨e, heN, heF⟩ := p3_everyNode hdih (hd ▸ hdD) hzd
    exact ⟨e, hFF ▸ heF, (H.node_eq_of_mem heN).symm⟩

/-- WRGCVDR.hl:2508 `NOT_IN_DARTS_NN_OF_HYP_POWER_IDE`. -/
theorem NOT_IN_DARTS_NN_OF_HYP_POWER_IDE (x : V3) (V : Set V3) (E : Set (Set V3))
    {y : V3 × V3} (h : y ∉ dartsOfHyp_p3 E V) :
    ∀ n : ℕ, (nnOfHyp_p3 x V E)^[n] y = y := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [nnOfHyp_p3, h]

/-- WRGCVDR.hl:2519 `IN_NODE_IMP_FIRST_EQ`. -/
theorem IN_NODE_IMP_FIRST_EQ {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E)
    {H : Hypermap (V3 × V3)}
    (_hd : (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V)
    (_he : (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E)
    (_hn : (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E)
    (_hf : (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E)
    {a b : V3 × V3} (_ha : a ∈ H.node b) : a.1 = b.1 := by
  obtain ⟨n, rfl⟩ := (p3_nodeMem_iterate _hn b a).mp _ha
  exact p3_fst_iterate x V E n b

/-- WRGCVDR.hl:2548 `BIJ_BETWEEN_FF_AND_V`. -/
theorem BIJ_BETWEEN_FF_AND_V {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_h : localFan_p3 V E FF) : Set.BijOn (fun d : V3 × V3 => d.1) FF V := by
  have hkeep := _h
  obtain ⟨H, hd, -, hn, -, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := _h
  obtain ⟨hk, hface⟩ := localFan_face_kit (LOCAL_FAN_FINITE_FF hkeep) hFF hdih
  have hdartOf := LOCAL_FAN_IMP_FF_SUBSET_DARTS hkeep
  refine ⟨fun d hdF => (IN_DARTS_HYP_IMP_FST_SND_IN_V hfan.1 (hdartOf hdF)).1, ?_, ?_⟩
  · intro d1 hd1 d2 hd2 h12
    have hboth : d2 ∈ H.node d1 ∩ H.face d1 :=
      ⟨(p3_nodeMem_iterate hn d1 d2).mpr (p3_same_fst_node hfan (hdartOf hd1) (hdartOf hd2) h12),
        hface d1 hd1 ▸ hd2⟩
    rw [p3_simple hdih hk d1 (H.face_subset_darts hzd (hFF ▸ hd1))] at hboth
    exact hboth.symm
  · intro v hv
    obtain ⟨d, hdN, hdF⟩ :=
      p3_everyNode hdih (hd ▸ (choose_nd_point v E V hfan.1 hv).2) hzd
    obtain ⟨n, rfl⟩ := (p3_nodeMem_iterate hn _ d).mp hdN
    exact ⟨_, hFF ▸ hdF, p3_fst_iterate 0 V E n _⟩

end Kepler.Text
