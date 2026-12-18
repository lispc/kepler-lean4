module

public import Kepler.Text.Local.TameLp.LpFanYKit

@[expose] public section

/-!
# Restricted Packing, `σ`-Cycle Coverage, and Simple Face Cycles

Local-fan restriction properties and single-cycle face geometry ported from
Flyspeck `lp_main_estimate-compiled.hl` and `LVDUCXU.hl`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)}

/-! ## 1. Restricted Packing, Local Standard Edges, and `tauFun`–`tauVEF` Bridge -/

private theorem yk6_vPrime_subset (f : Set (V3 × V3)) : vPrime_p2 V f ⊆ V :=
  fun _ hv => hv.1

theorem yk6_packing_vPrime (f : Set (V3 × V3)) (hpack : Packing V) :
    Packing (vPrime_p2 V f) := fun u hu v2 hv2 hlt =>
  hpack u (yk6_vPrime_subset f hu) v2 (yk6_vPrime_subset f hv2) hlt

theorem yk6_vPrime_sub_ballAnnulus (f : Set (V3 × V3)) (hsub : V ⊆ ballAnnulus) :
    vPrime_p2 V f ⊆ ballAnnulus := fun _ hv => hsub (yk6_vPrime_subset f hv)

theorem yk6_in_ePrime (f : Set (V3 × V3)) (v w : V3) :
    {v, w} ∈ ePrime_p2 E f ↔ {v, w} ∈ E ∧ ((v, w) ∈ f ∨ (w, v) ∈ f) := by
  constructor
  · rintro ⟨a, c, heq, hEe, hac⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hEe, Or.inl hac⟩
    · exact ⟨Set.pair_comm v w ▸ hEe, Or.inr hac⟩
  · rintro ⟨hEe, hd | hd⟩
    · exact ⟨v, w, rfl, hEe, hd⟩
    · exact ⟨w, v, (Set.pair_comm w v).symm, Set.pair_comm v w ▸ hEe, hd⟩

theorem yk6_ePrime_subset (f : Set (V3 × V3)) : ePrime_p2 E f ⊆ E := by
  rintro _ ⟨_, _, rfl, hEe, -⟩; exact hEe

theorem yk6_local_std (hfan : FAN 0 V (ESTD V)) (hpack : Packing V)
    (f : Set (V3 × V3)) {v w : V3} (he : {v, w} ∈ ePrime_p2 (ESTD V) f) :
    2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := by
  obtain ⟨a, c, heq, hEe, -⟩ := he
  have hd1 : (a, c) ∈ dart1OfFan V (ESTD V) := hEe
  have hmemV := yk_in_dart_inV hfan hd1
  have hge : 2 ≤ dist a c := Packing.dist_ge_two hpack hmemV.1 hmemV.2 (edge_ne_of_fan hfan hd1)
  have hle := (wk_estd_dist_le hEe).2
  rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hge, hle⟩
  · exact ⟨dist_comm v w ▸ hge, dist_comm v w ▸ hle⟩

theorem yk6_local_diag_notE (hlpfan : LpFan V E) (f : Set (V3 × V3))
    {a b : V3} (ha : a ∈ vPrime_p2 V f) (hb2 : b ∈ vPrime_p2 V f) (hab : a ≠ b)
    (hE : {a, b} ∉ E) : 2 * h0 ≤ dist a b := by
  rw [show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
  exact hlpfan.2.2.1 a b (yk6_vPrime_subset f ha) (yk6_vPrime_subset f hb2) hab hE

theorem yk6_fs_ncard_gt1 (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) : 1 < (setOfEdge d.1 V E).ncard := by
  have hπ : azimDart V E d < Real.pi := hfs d (Set.mem_union_right _ hd)
  by_contra hnc
  simp only [azimDart, Fan.azimFan, edge_ne_of_fan hfan hd, hnc, ite_false] at hπ
  linarith [Real.pi_pos]

private theorem yk6_sigmaFan_min_ee {E' : Set (Set V3)} {v u : V3}
    (hfin : (ee v E').Finite) (hu : u ∈ ee v E') (hne : ee v E' ≠ {u}) :
    sigmaFan 0 Set.univ E' v u ∈ ee v E' ∧ sigmaFan 0 Set.univ E' v u ≠ u ∧
      ∀ w1 ∈ ee v E', w1 ≠ u → azim 0 v u (sigmaFan 0 Set.univ E' v u) ≤ azim 0 v u w1 := by
  have hsoe : setOfEdge v Set.univ E' = ee v E' := by
    ext z; simp only [setOfEdge, ee, Set.mem_ofPred_eq, Set.mem_univ, and_true]
  have hne2 : (ee v E' \ {u}).Nonempty := by
    by_contra hempty
    refine hne (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun z hz => ?_⟩)
    by_contra hzu; exact hempty ⟨z, hz, hzu⟩
  obtain ⟨p, hpmem, hpmin⟩ :=
    Set.exists_min_image (ee v E' \ {u}) (fun z => azim 0 v u z) (hfin.subset Set.sdiff_subset) hne2
  have hwit : ∃ w : V3, w ∈ ee v E' ∧ w ≠ u ∧
      ∀ w1 ∈ ee v E', w1 ≠ u → azim 0 v u w ≤ azim 0 v u w1 :=
    ⟨p, hpmem.1, hpmem.2, fun w1 hw1 hw1u => hpmin w1 ⟨hw1, hw1u⟩⟩
  simp only [sigmaFan, hsoe, hne, ite_false]
  exact Classical.epsilon_spec hwit

theorem yk6_ncard_vPrime_le (hfan : FAN 0 V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) : (vPrime_p2 V f).ncard ≤ f.ncard := by
  have _ := hb
  have hfin : f.Finite := hf ▸ orbitMap_finite (hypermapOfFan 0 V E hfan).faceMap_permutes b
  have hsub : vPrime_p2 V f ⊆ Prod.fst '' f := fun v ⟨_, w, hw⟩ => ⟨(v, w), hw, rfl⟩
  exact (Set.ncard_le_ncard hsub (hfin.image Prod.fst)).trans (Set.ncard_image_le hfin)

theorem yk6_azimInFan_ePrime_eq (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) {e : V3 × V3} (he : e ∈ f) :
    azimInFan e (ePrime_p2 E f) = azimInFan e E := by
  set H := hypermapOfFan 0 V E hfan
  have he' : e ∈ yk2_faceOrbit 0 V E hfan b := hf ▸ he
  have hd1 : e ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb he'
  have hco : (⇑H.faceMap) = fFanPairExt 0 V E := funext fun z => yk2_apply_faceMap hfan z
  have hsymm_mem' : H.faceMap.symm e ∈ yk2_faceOrbit 0 V E hfan b :=
    yk2_faceOrbit_symm_closure hfan he'
  have hinv : H.faceMap.symm e = Function.invFun (fFanPairExt 0 V E) e := by
    have h0 := Function.invFun_eq (f := ⇑H.faceMap) ⟨H.faceMap.symm e, H.faceMap.apply_symm_apply e⟩
    exact hco ▸ (H.faceMap.eq_symm_apply.mpr h0).symm
  rw [hinv, yk_invFunFFanPairExt_apply hfan e, show (if e ∈ dart1OfFan V E then _ else _) =
    (sigmaFan 0 V E e.1 e.2, e.1) by simp only [hd1, ite_true]] at hsymm_mem'
  have hsymm_mem : (sigmaFan 0 V E e.1 e.2, e.1) ∈ f := hf.symm ▸ hsymm_mem'
  have hsigE : ({sigmaFan 0 V E e.1 e.2, e.1} : Set V3) ∈ E :=
    yk2_faceOrbit_subset_dart1 hfan b hb hsymm_mem'
  have hN'e : e.2 ∈ ee e.1 (ePrime_p2 E f) := (yk6_in_ePrime f e.1 e.2).mpr ⟨hd1, Or.inl he⟩
  have hN'σ : sigmaFan 0 V E e.1 e.2 ∈ ee e.1 (ePrime_p2 E f) :=
    (yk6_in_ePrime f e.1 _).mpr ⟨Set.pair_comm _ e.1 ▸ hsigE, Or.inr hsymm_mem⟩
  have hsoe_ne : setOfEdge e.1 V E ≠ {e.2} := fun hc =>
    absurd (yk6_fs_ncard_gt1 hfan hfs hd1) (by rw [hc, Set.ncard_singleton]; omega)
  have hsigne : sigmaFan 0 V E e.1 e.2 ≠ e.2 :=
    (SIGMA_FAN hsoe_ne hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan hd1).2.2.1).2.1
  have hfinN' : (ee e.1 (ePrime_p2 E f)).Finite :=
    (remark_finite_fan1 e.1 V E hfan.2.2.1.1).subset fun z hz =>
      let hz2 := yk6_ePrime_subset f hz; ⟨hz2, FAN_EDGE_EL_V hfan hz2⟩
  have hn'E : 1 < (ee e.1 (ePrime_p2 E f)).ncard := by
    have hsub : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3) ⊆ ee e.1 (ePrime_p2 E f) := by
      rintro z (rfl | rfl); exacts [hN'e, hN'σ]
    have := Set.ncard_le_ncard hsub hfinN'
    rw [Set.ncard_pair hsigne.symm] at this; omega
  have hfullE : 1 < (ee e.1 E).ncard :=
    wk_ee_eq_setOfEdge hfan e.1 ▸ yk6_fs_ncard_gt1 hfan hfs hd1
  simp only [azimInFan, hn'E, hfullE, ite_true, wk_sigmaFan_congr hfan]
  obtain ⟨hσ'1, hσ'2, hσ'3⟩ := yk6_sigmaFan_min_ee (E' := ePrime_p2 E f) hfinN' hN'e
    (fun hc => by rw [hc, Set.ncard_singleton] at hn'E; omega)
  have hσ'insoe : sigmaFan 0 Set.univ (ePrime_p2 E f) e.1 e.2 ∈ setOfEdge e.1 V E :=
    let hz2 := yk6_ePrime_subset f hσ'1; ⟨hz2, FAN_EDGE_EL_V hfan hz2⟩
  exact le_antisymm (hσ'3 _ hN'σ hsigne)
    ((SIGMA_FAN hsoe_ne hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan hd1).2.2.1).2.2 _ hσ'insoe hσ'2)

theorem yk6_tauVEF_eq_tauFun_ePrime (hlpfan : LpFan V (ESTD V))
    (b : V3 × V3) (hb : b ∈ dart1OfFan V (ESTD V)) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V (ESTD V) hlpfan.1 b) :
    tauVEF_p2 V (ESTD V) f = tauFun (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f := by
  have hfsin : f ∈ (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet :=
    hf ▸ ⟨b, mem_dartsTl hb, rfl⟩
  rw [← wk_f_surr_tauFun_eq_tauVEF hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hfsin]
  unfold tauFun; congr 1
  exact wk_setSum_congr fun d hd => by rw [yk6_azimInFan_ePrime_eq hlpfan.1 hlpfan.2.1 b hb f hf hd]

/-! ## 2. Simple Face Cycle, `ncard vPrime`, and Restricted Neighborhood Size -/

private theorem yk8_node_iterate {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (n : ℕ) :
    ((hypermapOfFan x V E hfan).nodeMap : V3 × V3 → V3 × V3)^[n] d =
      (d.1, (sigmaFan x V E d.1)^[n] d.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : (d.1, (sigmaFan x V E d.1)^[n] d.2) ∈ dart1OfFan V E :=
      (properties_of_setOfEdge_fan x V E d.1 _ hfan).mpr (image_power_map_points hfan hd n)
    rw [Function.iterate_succ_apply', ih, yk2_apply_nodeMap hfan _]
    simp only [hmem, ite_true, nFanPair, Function.iterate_succ_apply']

private theorem yk8_faceMap_val {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {e : V3 × V3} (he : e ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap e = (e.2, inverseSigmaFan x V E e.2 e.1) := by
  rw [yk2_apply_faceMap hfan e]; simp only [he, ite_true]; rfl

theorem yk8_face_fst_inj {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    ∀ d₁ ∈ f, ∀ d₂ ∈ f, d₁.1 = d₂.1 → d₁ = d₂ := by
  have _ := hV
  set H := hypermapOfFan x V E hfan
  intro d₁ hd₁ d₂ hd₂ heq
  have hd₁' : d₁ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₁)
  have hd₂' : d₂ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₂)
  have hface : H.face d₁ = f := by
    rw [hf]; exact orbitMap_eq_of_mem H.faceMap_permutes (show d₁ ∈ yk2_faceOrbit x V E hfan b from hf ▸ hd₁)
  have hw2 : d₂.2 ∈ setOfEdge d₁.1 V E :=
    (properties_of_setOfEdge_fan x V E d₁.1 d₂.2 hfan).mp (heq ▸ hd₂')
  obtain ⟨n, hn⟩ := (orbit_eq_setOfEdge hfan hd₁').symm ▸ hw2
  have hmem : d₂ ∈ H.node d₁ :=
    ⟨n, by rw [Equiv.Perm.coe_pow, yk8_node_iterate hfan hd₁' n, hn]; exact Prod.ext heq rfl⟩
  have hsimp := SRPRNPL hfan hconf d₁ ((yk2_mem_darts_iff hfan d₁).mpr hd₁')
  rw [hface] at hsimp
  have h2 : d₂ ∈ H.node d₁ ∩ f := ⟨hmem, hd₂⟩
  rw [hsimp, Set.mem_singleton_iff] at h2
  exact h2.symm

private theorem yk8_face_snd_inj {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    ∀ d₁ ∈ f, ∀ d₂ ∈ f, d₁.2 = d₂.2 → d₁ = d₂ := by
  set H := hypermapOfFan x V E hfan
  intro d₁ hd₁ d₂ hd₂ hsnd
  have hd₁1 : d₁ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₁)
  have hd₂1 : d₂ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₂)
  have hfd1 := yk8_faceMap_val hfan hd₁1
  have hfd2 := yk8_faceMap_val hfan hd₂1
  have hfeq := yk8_face_fst_inj hfan hconf hV b hb f hf
    (H.faceMap d₁) (hf.symm ▸ yk2_faceOrbit_closure hfan (hf ▸ hd₁))
    (H.faceMap d₂) (hf.symm ▸ yk2_faceOrbit_closure hfan (hf ▸ hd₂))
    (by rw [hfd1, hfd2]; exact hsnd)
  rw [hfd1, hfd2, ← hsnd] at hfeq
  have hinv : inverseSigmaFan x V E d₁.2 d₁.1 = inverseSigmaFan x V E d₁.2 d₂.1 :=
    congrArg Prod.snd hfeq
  have hv1S : d₁.1 ∈ setOfEdge d₁.2 V E :=
    (properties_of_setOfEdge_fan x V E d₁.2 d₁.1 hfan).mp (Set.pair_comm d₁.1 d₁.2 ▸ hd₁1)
  have hv2S : d₂.1 ∈ setOfEdge d₁.2 V E :=
    (properties_of_setOfEdge_fan x V E d₁.2 d₂.1 hfan).mp (hsnd ▸ Set.pair_comm d₂.1 d₂.2 ▸ hd₂1)
  have hperm := permutes_sigma_fan hfan hv1S
  have hfin := remark_finite_fan1 d₁.2 V E hfan.2.2.1.1
  obtain ⟨s1, _, hsf1⟩ := yk7_finite_surjOf_inj hfin hperm.1 hperm.2.1 d₁.1 hv1S
  obtain ⟨s2, _, hsf2⟩ := yk7_finite_surjOf_inj hfin hperm.1 hperm.2.1 d₂.1 hv2S
  have hF1 : extensionSigmaFan x V E d₁.2 (inverseSigmaFan x V E d₁.2 d₁.1) = d₁.1 :=
    Function.invFun_eq ⟨s1, hsf1⟩
  have hF2 : extensionSigmaFan x V E d₁.2 (inverseSigmaFan x V E d₁.2 d₂.1) = d₂.1 :=
    Function.invFun_eq ⟨s2, hsf2⟩
  exact Prod.ext (hF1.symm.trans ((congrArg (extensionSigmaFan x V E d₁.2) hinv).trans hF2)) hsnd

theorem yk8_fst_ne_snd {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard) :
    ∀ d ∈ f, d.1 ≠ d.2 := by
  set H := hypermapOfFan x V E hfan
  intro d hd hcon
  have hd1 : d ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
  have hfix : H.faceMap d = d :=
    yk8_face_fst_inj hfan hconf hV b hb f hf
      (H.faceMap d) (hf.symm ▸ yk2_faceOrbit_closure hfan (hf ▸ hd)) d hd
      (by rw [yk8_faceMap_val hfan hd1]; exact hcon.symm)
  have hfaceD : orbitMap H.faceMap d = f := by
    rw [hf]; exact orbitMap_eq_of_mem H.faceMap_permutes (show d ∈ yk2_faceOrbit x V E hfan b from hf ▸ hd)
  rw [orbitMap_eq_singleton hfix] at hfaceD
  have : f.ncard = 1 := by rw [← hfaceD, Set.ncard_singleton]
  omega

theorem yk8_symm_snd {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) {d : V3 × V3} (hd : d ∈ f) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm d ∈ f
      ∧ ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm d).2 = d.1 := by
  set H := hypermapOfFan x V E hfan
  have hs1 : H.faceMap.symm d ∈ f := hf.symm ▸ yk2_faceOrbit_symm_closure hfan (hf ▸ hd)
  have he1 : H.faceMap.symm d ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hs1)
  have happ : H.faceMap (H.faceMap.symm d) = d := H.faceMap.apply_symm_apply d
  rw [yk8_faceMap_val hfan he1] at happ
  exact ⟨hs1, congrArg Prod.fst happ⟩

private theorem yk8_face_inter_swap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard) :
    f ∩ (fun d : V3 × V3 => (d.2, d.1)) '' f = ∅ := by
  set H := hypermapOfFan x V E hfan
  by_contra hcon
  obtain ⟨z, hz1, y, hy, rfl⟩ := Set.ne_empty_iff_nonempty.mp hcon
  have hdiag : y.1 ≠ y.2 := yk8_fst_ne_snd hfan hconf hV b hb f hf hk y hy
  have hsy := yk8_symm_snd hfan b hb f hf hz1
  have hinv : H.faceMap.symm (y.2, y.1) = y :=
    yk8_face_snd_inj hfan hconf hV b hb f hf _ hsy.1 y hy hsy.2
  have hstep : H.faceMap y = (y.2, y.1) := by
    have h0 := congrArg H.faceMap hinv; rw [H.faceMap.apply_symm_apply] at h0; exact h0.symm
  have hfix2 : H.faceMap (y.2, y.1) = y :=
    yk8_face_fst_inj hfan hconf hV b hb f hf
      _ (hf.symm ▸ yk2_faceOrbit_closure hfan (hf ▸ hz1)) y hy
      (by rw [yk8_faceMap_val hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hz1))])
  have hpow2 : (H.faceMap ^ 2) y = y := by rw [pow_two, Equiv.Perm.mul_apply, hstep, hfix2]
  have horb : orbitMap H.faceMap y = f := by
    rw [hf]; exact orbitMap_eq_of_mem H.faceMap_permutes (show y ∈ yk2_faceOrbit x V E hfan b from hf ▸ hy)
  have h2orb : orbitMap H.faceMap y = {y, (y.2, y.1)} := by
    rw [orbit_cyclic (f := H.faceMap) (x := y) (m := 2) (by decide) hpow2]
    ext w; simp only [Set.mem_image, Set.mem_singleton_iff, Set.mem_insert_iff,
      Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨k, hk2, rfl⟩
      rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by rw [pow_one]; exact hstep)
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, by rw [pow_one]; exact hstep⟩
  have hyd : y ≠ (y.2, y.1) := fun he => hdiag (congrArg Prod.snd he).symm
  have hcard2 : f.ncard = 2 := by rw [← horb, h2orb, Set.ncard_pair hyd]
  omega

theorem yk8_ncard_vPrime_eq {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) :
    (vPrime_p2 V f).ncard = f.ncard := by
  refine le_antisymm (yk6_ncard_vPrime_le hfan b hb f hf) ?_
  have hsub : Prod.fst '' f ⊆ vPrime_p2 V f := by
    rintro v ⟨w, hw, rfl⟩
    exact ⟨(yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hw))).1,
      w.2, hw⟩
  have hle := Set.ncard_le_ncard hsub (hV.subset (yk6_vPrime_subset f))
  rwa [Set.InjOn.ncard_image (fun c hc e he h =>
    yk8_face_fst_inj hfan hconf hV b hb f hf c hc e he h)] at hle

theorem yk8_four_le_ncard_vPrime {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 4 ≤ f.ncard) :
    4 ≤ (vPrime_p2 V f).ncard := by
  rwa [yk8_ncard_vPrime_eq hfan hconf hV b hb f hf]

private theorem yk8_setOfEdge_ePrime_two {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (v : V3) (hv : v ∈ vPrime_p2 V f) :
    ∃ p s : V3, p ≠ s ∧ p ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ s ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ ∀ u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f), u = p ∨ u = s := by
  set H := hypermapOfFan x V E hfan
  obtain ⟨-, w, hw⟩ := hv
  have hsy := yk8_symm_snd hfan b hb f hf hw
  have hwV : w ∈ V :=
    (yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hw))).2
  have hsV : (H.faceMap.symm (v, w)).1 ∈ V :=
    (yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb (yk2_faceOrbit_symm_closure hfan (hf ▸ hw)))).1
  have hsdart : ((H.faceMap.symm (v, w)).1, v) ∈ f :=
    (Prod.ext rfl hsy.2.symm : ((H.faceMap.symm (v, w)).1, v) = H.faceMap.symm (v, w)) ▸ hsy.1
  have hpne : w ≠ (H.faceMap.symm (v, w)).1 := fun heq => by
    have hmem : (v, w) ∈ f ∩ ((fun d : V3 × V3 => (d.2, d.1)) '' f) :=
      ⟨hw, (w, v), heq ▸ hsdart, rfl⟩
    rw [yk8_face_inter_swap hfan hconf hV b hb f hf hk] at hmem
    exact hmem
  have hch := yk2_setOfEdge_ePrime_eq hfan b hb f hf v
  refine ⟨w, (H.faceMap.symm (v, w)).1, hpne, hch.symm ▸ ⟨hwV, Or.inl hw⟩,
    hch.symm ▸ ⟨hsV, Or.inr hsdart⟩, fun u hu => ?_⟩
  rcases (hch ▸ hu).2 with hd' | hd'
  · exact Or.inl (congrArg Prod.snd (yk8_face_fst_inj hfan hconf hV b hb f hf (v, u) hd' (v, w) hw rfl))
  · exact Or.inr (congrArg Prod.fst (yk8_face_snd_inj hfan hconf hV b hb f hf (u, v) hd'
      (H.faceMap.symm (v, w)) hsy.1 hsy.2.symm))

theorem yk8_sigmaPrime_swap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN x (vPrime_p2 V f) (ePrime_p2 E f))
    (v : V3) (hv : v ∈ vPrime_p2 V f) (u : V3)
    (hu : u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)) :
    sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v u ≠ u
      ∧ sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v
          (sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v u) = u := by
  obtain ⟨p, s, hps, hpS, hsS, htwo⟩ :=
    yk8_setOfEdge_ePrime_two hfan hconf hV b hb f hf hk v hv
  have hσp : sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v p = s := by
    obtain ⟨hσS, hσne, -⟩ := SIGMA_FAN (fun hc => hps (Set.mem_singleton_iff.mp (hc ▸ hsS)).symm) hfan' hpS
    exact (htwo _ hσS).resolve_left hσne
  have hσs : sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v s = p := by
    obtain ⟨hσS, hσne, -⟩ := SIGMA_FAN (fun hc => hps.symm (Set.mem_singleton_iff.mp (hc ▸ hpS)).symm) hfan' hsS
    exact (htwo _ hσS).resolve_right hσne
  rcases htwo u hu with rfl | rfl
  · exact ⟨hσp ▸ hps.symm, by rw [hσp, hσs]⟩
  · exact ⟨hσs ▸ hps, by rw [hσs, hσp]⟩

theorem yk8_swap_image_ncard {f : Set (V3 × V3)} :
    ((fun d : V3 × V3 => (d.2, d.1)) '' f).ncard = f.ncard :=
  Set.InjOn.ncard_image
    (fun _ _ _ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))

theorem yk8_Hdarts_card {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN x (vPrime_p2 V f) (ePrime_p2 E f)) :
    (@Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan')).card
      = 2 * f.ncard := by
  have hfin : f.Finite := hf ▸ orbitMap_finite (hypermapOfFan x V E hfan).faceMap_permutes b
  have hdisj : Disjoint f ((fun d : V3 × V3 => (d.2, d.1)) '' f) :=
    Set.disjoint_iff_inter_eq_empty.mpr (yk8_face_inter_swap hfan hconf hV b hb f hf hk)
  rw [← Set.ncard_coe_finset, yk2_darts_coe hfan',
    yk2_dart1_ePrime_eq_union_swap hfan b hb f hf,
    Set.ncard_union_eq hdisj hfin (hfin.image _), yk8_swap_image_ncard, two_mul]

end Kepler.Text.TameLp
