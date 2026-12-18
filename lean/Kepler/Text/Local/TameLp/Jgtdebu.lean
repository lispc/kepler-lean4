module

public import Kepler.Text.Local.TameLp.FanHypermap

@[expose] public section

/-!
# Face-3 Closure Kit, `JGTDEBU`, and Node Azimuth Sum Lemmas

General properties of contravening fan hypermaps ported from Flyspeck
`tame/JGTDEBU.hl` and `formal_lp/hypermap/ineqs/lp_main_estimate-compiled.hl`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan Classical

/-! ## 1. `setSum` Counting Helpers and Face-3 Closure Kit -/

section SetSumAux
variable {α : Type*}

theorem setSum_ge_of_le {s : Set α} {f : α → ℝ} {c : ℝ}
    (hs : s.Finite) (hf : ∀ y ∈ s, c ≤ f y) : s.ncard * c ≤ setSum s f := by
  simp only [setSum, hs, dite_true, Set.ncard_eq_toFinset_card s hs]
  calc (hs.toFinset.card : ℝ) * c = ∑ _y ∈ hs.toFinset, c := by simp
    _ ≤ ∑ y ∈ hs.toFinset, f y := Finset.sum_le_sum fun y hy => hf y (hs.mem_toFinset.mp hy)

theorem setSum_le_of_le {s : Set α} {f : α → ℝ} {c : ℝ}
    (hs : s.Finite) (hf : ∀ y ∈ s, f y ≤ c) : setSum s f ≤ s.ncard * c := by
  simp only [setSum, hs, dite_true, Set.ncard_eq_toFinset_card s hs]
  calc (∑ y ∈ hs.toFinset, f y) ≤ ∑ _y ∈ hs.toFinset, c :=
      Finset.sum_le_sum fun y hy => hf y (hs.mem_toFinset.mp hy)
    _ = (hs.toFinset.card : ℝ) * c := by simp

theorem setSum_insert {s : Set α} {a : α} (ha : a ∉ s) (hs : s.Finite)
    (f : α → ℝ) : setSum (insert a s) f = f a + setSum s f := by
  simp only [setSum, hs.insert a, hs, dite_true, Set.Finite.toFinset_insert (hs.insert a)]
  exact Finset.sum_insert (by simpa using ha)

theorem setSum_union_disjoint [DecidableEq α] {s t : Set α} {f : α → ℝ}
    (hd : Disjoint s t) (hs : s.Finite) (ht : t.Finite) :
    setSum (s ∪ t) f = setSum s f + setSum t f := by
  simp only [setSum, hs.union ht, hs, ht, dite_true, Set.Finite.toFinset_union hs ht]
  exact Finset.sum_union (Finset.disjoint_left.mpr fun _ ha hta =>
    Set.disjoint_left.mp hd (hs.mem_toFinset.mp ha) (ht.mem_toFinset.mp hta))

end SetSumAux

section W2Kit
variable {V : Set V3} {E : Set (Set V3)} {hfan : FAN 0 V E}

theorem wk_setSum_congr {α : Type*} {s : Set α} {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) : setSum s f = setSum s g := by
  by_cases hfin : s.Finite
  · simp only [setSum, hfin, dite_true]
    exact Finset.sum_congr rfl fun x hx => h x (hfin.mem_toFinset.mp hx)
  · simp only [setSum, hfin, dite_false]

theorem wk_ee_eq_setOfEdge (hfan : FAN 0 V E) (v : V3) :
    ee v E = setOfEdge v V E := by
  ext u; simp only [ee, setOfEdge, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h, FAN_EDGE_EL_V hfan h⟩, fun h => h.1⟩

theorem wk_sigmaFan_congr (hfan : FAN 0 V E) (v u : V3) :
    sigmaFan 0 Set.univ E v u = sigmaFan 0 V E v u := by
  have hE : setOfEdge v Set.univ E = setOfEdge v V E := by
    ext z; simp only [setOfEdge, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, FAN_EDGE_EL_V hfan h.1⟩, fun h => ⟨h.1, Set.mem_univ z⟩⟩
  simp only [sigmaFan, hE]

theorem wk_azimInFan_eq_azimDart (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : azimInFan d E = azimDart V E d := by
  have hvw : d.1 ≠ d.2 := edge_ne_of_fan hfan hd
  have hE : ee d.1 E = setOfEdge d.1 V E := wk_ee_eq_setOfEdge hfan d.1
  by_cases hnc : (setOfEdge d.1 V E).ncard > 1
  · simp only [azimInFan, azimDart, Fan.azimFan, hE, hvw, hnc, ite_true, ite_false,
      wk_sigmaFan_congr hfan]
  · simp only [azimInFan, azimDart, Fan.azimFan, hE, hvw, hnc, ite_false]

private theorem wk_rho_eq {v : V3} (hv2 : ‖v‖ ≤ 2 * h0) :
    rhoFun ‖v‖ = 1 + (sol0 / Real.pi) * (1 - lmfun (‖v‖ / 2)) := by
  have hhalf : ‖v‖ / 2 ≤ h0 := by linarith
  have h20 : (2 : ℝ) * h0 - 2 ≠ 0 := by norm_num [h0]
  have h01 : (h0 : ℝ) - 1 ≠ 0 := by norm_num [h0]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [rho_rho_fun]; simp only [rho, lmfun, hhalf, ite_true]
  field_simp; ring

private theorem wk_norm_bounds (hsub : V ⊆ ballAnnulus) {v : V3} (hv : v ∈ V) :
    (2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 := by
  have hmem := hsub hv
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right] at hmem
  exact ⟨le_of_not_gt hmem.2, hmem.1⟩

theorem wk_estd_dist_le {V : Set V3} {a b : V3} (h : {a, b} ∈ ESTD V) :
    a ≠ b ∧ dist a b ≤ 2 * h0 := by
  obtain ⟨x, y, he, -, -, hxy, hle⟩ := h
  rcases Set.pair_eq_pair_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hxy, hle⟩
  · exact ⟨hxy.symm, dist_comm a b ▸ hle⟩

private theorem wk_card_face_ge2 (hfan : FAN 0 V E) {x : V3 × V3}
    (hx : x ∈ (hypermapOfFanTl V E hfan).darts) :
    2 ≤ ((hypermapOfFanTl V E hfan).face x).ncard := by
  set H := hypermapOfFanTl V E hfan
  have hd1 : x ∈ dart1OfFan V E := dartsTl_mem hx
  have hne : H.faceMap x ≠ x := fun he => by
    rw [faceMapTl_apply hd1] at he
    exact edge_ne_of_fan hfan hd1 (congrArg Prod.fst he).symm
  have hpair : ({x, H.faceMap x} : Set (V3 × V3)) ⊆ H.face x := by
    rintro z (hz | hz); exacts [hz ▸ H.mem_face_self x, hz ▸ apply_mem_orbitMap _ x]
  have hle := Set.ncard_le_ncard hpair (H.face_finite x)
  rwa [Set.ncard_pair hne.symm] at hle

theorem wk_f_surr_tauFun_eq_tauVEF (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet) :
    tauFun V E f = tauVEF_p2 V E f := by
  have _ := hfs
  obtain ⟨x, hx, hxeq⟩ := Hypermap.face_representation (hypermapOfFanTl V E hfan) hf
  have hn2 : 2 ≤ f.ncard := hxeq ▸ wk_card_face_ge2 hfan hx
  have hE : ∀ e ∈ f, rhoFun ‖e.1‖ * azimInFan e E =
      azimDart V E e * (1 + (sol0 / Real.pi) * (1 - lmfun (‖e.1‖ / 2))) := fun e he => by
    have he2 : e ∈ dart1OfFan V E :=
      dartsTl_coe ▸ (hypermapOfFanTl V E hfan).face_subset_darts hx (hxeq ▸ he)
    have hnb := wk_norm_bounds hsub (FAN_in_setOfEdge 0 V E e.1 e.2 hfan he2).1
    rw [wk_rho_eq hnb.2, wk_azimInFan_eq_azimDart hfan he2, mul_comm]
  unfold tauFun tauVEF_p2 hDart_p2
  rw [wk_setSum_congr hE, Nat.cast_sub hn2]; ring

theorem wk_face_mem_faceSet {x : V3 × V3}
    (hx : x ∈ (hypermapOfFanTl V E hfan).darts) :
    (hypermapOfFanTl V E hfan).face x ∈ (hypermapOfFanTl V E hfan).faceSet :=
  ((hypermapOfFanTl V E hfan).mem_darts_iff_face_mem x).mp hx

private theorem wk_orbit3 {α : Type*} [DecidableEq α] (f : Equiv.Perm α) (x : α)
    (h3 : (orbitMap f x).ncard = 3) :
    orbitMap f x = {x, f x, (f ^ 2) x} ∧ (f ^ 3) x = x := by
  have hstep : ∀ m : ℕ, (f ^ (m + 1)) x = f ((f ^ m) x) := fun m => by
    simp [pow_succ', Equiv.Perm.mul_apply]
  have hmem : ({x, f x, (f ^ 2) x} : Set α) ⊆ orbitMap f x := by
    rintro _ (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hfin : (orbitMap f x).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hsub2 : ∀ h : (f ^ 2) x = x, orbitMap f x ⊆ {x, f x} := fun he _ ⟨n, hn⟩ => by
    have hmod : ∀ m, (f ^ m) x = x ∨ (f ^ m) x = f x := fun m => by
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih => rcases ih with h | h
                     · exact Or.inr (by rw [hstep, h])
                     · exact Or.inl (by rw [hstep, h]; exact he)
    rcases hmod n with hp | hp <;> simp [← hn, hp]
  have hxfx : f x ≠ x := fun he => by
    have hle := Set.ncard_le_ncard (show orbitMap f x ⊆ {x} from fun _ ⟨n, hn⟩ => by
      have hfix : ∀ m, (f ^ m) x = x := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [hstep, ih, he]
      simp [← hn, hfix n]) (Set.finite_singleton x)
    rw [Set.ncard_singleton] at hle; omega
  have hf2x : (f ^ 2) x ≠ x := fun he => by
    have hle := Set.ncard_le_ncard (hsub2 he) (by simp)
    rw [Set.ncard_pair hxfx.symm] at hle; omega
  have hfxf2 : f x ≠ (f ^ 2) x := fun he => hxfx (f.injective he).symm
  have hcard3 : ({x, f x, (f ^ 2) x} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxfx.symm, hf2x.symm]),
      Set.ncard_pair hfxf2]
  have heq : orbitMap f x = {x, f x, (f ^ 2) x} :=
    (Set.eq_of_subset_of_ncard_le hmem (by rw [hcard3]; omega) hfin).symm
  refine ⟨heq, ?_⟩
  have hmem3 : (f ^ 3) x ∈ ({x, f x, (f ^ 2) x} : Set α) := heq ▸ pow_apply_mem_orbitMap f 3 x
  rcases hmem3 with h | h | h
  · exact h
  · exact absurd (f.injective (show f ((f ^ 2) x) = f x from h)) hf2x
  · exact absurd (f.injective (show f ((f ^ 2) x) = f (f x) from h)) hfxf2.symm

private theorem wk_sigma_mem_dart1 (hfan : FAN 0 V E) {v w : V3}
    (hd : (v, w) ∈ dart1OfFan V E) : (v, sigmaFan 0 V E v w) ∈ dart1OfFan V E :=
  (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr
    (sigma_fan_in_setOfEdge hfan (FAN_in_setOfEdge 0 V E v w hfan hd).2.2.1)

private theorem wk_azimDart_eq_dihV (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart V E (v, w) = dihV 0 v w (sigmaFan 0 V E v w) := by
  have hπ : azimDart V E (v, w) < Real.pi := hfs (v, w) (Set.mem_union_right _ hd)
  by_cases hnc : (setOfEdge v V E).ncard > 1
  · have hbr : azimDart V E (v, w) = azim 0 v w (sigmaFan 0 V E v w) := by
      simp only [azimDart, Fan.azimFan, edge_ne_of_fan hfan hd, hnc, ite_false, ite_true]
    rw [hbr] at hπ ⊢
    exact azim_dihv_same (hfan.2.2.2.2.1 {v, w} hd)
      (hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} (wk_sigma_mem_dart1 hfan hd)) hπ
  · simp only [azimDart, Fan.azimFan, edge_ne_of_fan hfan hd, hnc, ite_false] at hπ
    linarith [Real.pi_pos]

theorem wk_fan3 (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    (hypermapOfFanTl V E hfan).face (v, w) =
      ({(v, w), (w, sigmaFan 0 V E v w), (sigmaFan 0 V E v w, v)} : Set (V3 × V3)) ∧
    (hypermapOfFanTl V E hfan).faceMap (v, w) = (w, sigmaFan 0 V E v w) ∧
    (hypermapOfFanTl V E hfan).faceMap (w, sigmaFan 0 V E v w) =
      (sigmaFan 0 V E v w, v) ∧
    (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E v w, v) = (v, w) ∧
    sigmaFan 0 V E w (sigmaFan 0 V E v w) = v ∧
    sigmaFan 0 V E (sigmaFan 0 V E v w) v = w ∧
    (w, sigmaFan 0 V E v w) ∈ dart1OfFan V E ∧
    (sigmaFan 0 V E v w, v) ∈ dart1OfFan V E := by
  set H := hypermapOfFanTl V E hfan
  have hba : {w, v} ∈ E := Set.pair_comm v w ▸ hd
  set u := inverse1SigmaFan 0 V E w v
  have hfd1 : H.faceMap (v, w) = (w, u) := by
    rw [faceMapTl_apply hd]; exact Prod.ext rfl (inverse_sigma_fan_eq_inverse1 hfan hba).symm
  have hu_sig : sigmaFan 0 V E w u = v := (INVERSE1_SIGMA_FAN hfan).2.1 v hba
  have hdu : (w, u) ∈ dart1OfFan V E :=
    (hfd1 ▸ (faceMapTl_apply (hfan := hfan) hd).symm ▸ fFanPair_mem_dart1 hfan hd : (w, u) ∈ _)
  have huw : {u, w} ∈ E := Set.pair_comm w u ▸ hdu
  set u2 := inverse1SigmaFan 0 V E u w
  have hfd2 : H.faceMap (w, u) = (u, u2) := by
    rw [faceMapTl_apply hdu]; exact Prod.ext rfl (inverse_sigma_fan_eq_inverse1 hfan huw).symm
  have hu2_sig : sigmaFan 0 V E u u2 = w := (INVERSE1_SIGMA_FAN hfan).2.1 w huw
  have hdu2 : (u, u2) ∈ dart1OfFan V E :=
    (hfd2 ▸ (faceMapTl_apply (hfan := hfan) hdu).symm ▸ fFanPair_mem_dart1 hfan hdu : (u, u2) ∈ _)
  obtain ⟨horb, hfd3⟩ := wk_orbit3 H.faceMap (v, w) h3
  have hz : H.faceMap (sigmaFan 0 V E v w, v) = (v, w) := by
    have hz1 : (sigmaFan 0 V E v w, v) ∈ dart1OfFan V E := by
      change {sigmaFan 0 V E v w, v} ∈ E
      rw [Set.pair_comm]
      exact wk_sigma_mem_dart1 hfan hd
    rw [faceMapTl_apply hz1]
    have hinv := (INVERSE1_SIGMA_FAN hfan).2.2 w hd
    rw [inverse_sigma_fan_eq_inverse1 hfan (Set.pair_comm _ v ▸ hz1)] at hinv
    exact Prod.ext rfl hinv
  have hfd3' : H.faceMap (H.faceMap (H.faceMap (v, w))) = (v, w) := by
    simpa [pow_succ, pow_two, Equiv.Perm.mul_apply] using hfd3
  have hcomp : (u, u2) = (sigmaFan 0 V E v w, v) := by
    rw [← hfd2, ← hfd1]
    exact H.faceMap.injective (hfd3'.trans hz.symm)
  obtain ⟨hu1, hu22⟩ := Prod.mk.injEq .. |>.mp hcomp
  rw [hfd1, hfd2, hu1, hu22] at hfd3'
  rw [hu1] at hfd1 hfd2 hu_sig hu2_sig hdu hdu2
  rw [hu22] at hfd2 hu2_sig hdu2
  refine ⟨?_, hfd1, hfd2, hfd3', hu_sig, hu2_sig, hdu, hdu2⟩
  change orbitMap H.faceMap (v, w) = _
  rw [horb, show (H.faceMap ^ 2) (v, w) = H.faceMap (H.faceMap (v, w)) from rfl, hfd1, hfd2]

private theorem wk_tau3_eq_tauFun (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    tau3 (sigmaFan 0 V E v w) v w = tauFun V E ((hypermapOfFanTl V E hfan).face (v, w)) := by
  obtain ⟨hfeq, -, -, -, hσw, hσw', hdu, hdu2⟩ := wk_fan3 hfan hd h3
  set u := sigmaFan 0 V E v w
  have e1 : azimInFan (v, w) E = dihV 0 v w u :=
    (wk_azimInFan_eq_azimDart hfan hd).trans (wk_azimDart_eq_dihV hfan hfs hd)
  have e2 : azimInFan (w, u) E = dihV 0 w u v := by
    rw [wk_azimInFan_eq_azimDart hfan hdu, wk_azimDart_eq_dihV hfan hfs hdu, hσw]
  have e3 : azimInFan (u, v) E = dihV 0 u v w := by
    rw [wk_azimInFan_eq_azimDart hfan hdu2, wk_azimDart_eq_dihV hfan hfs hdu2, hσw']
  have hne1 : v ≠ w := edge_ne_of_fan hfan hd
  have hne2 : w ≠ u := edge_ne_of_fan hfan hdu
  have hne3 : u ≠ v := edge_ne_of_fan hfan hdu2
  unfold tauFun tau3
  rw [h3, hfeq, setSum_insert (by simp [hne1, hne3.symm]) (by simp),
    setSum_insert (by simp [hne2]) (by simp),
    show setSum ({(u, v)} : Set (V3 × V3)) _ = rhoFun ‖u‖ * azimInFan (u, v) E by simp [setSum]]
  simp only [e1, e2, e3, rho_rho_fun]; norm_num; ring

end W2Kit

theorem ineq_tau3_tauVEF_std (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_std3_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 3 (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    0 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  obtain ⟨hdarts, hcard3⟩ := hd
  obtain ⟨v, w⟩ := d
  have hfan := hlpfan.1
  have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1
  have hpack := hlpfan.2.2.2.2
  have hd1 : (v, w) ∈ dart1OfFan V (ESTD V) := dartsTl_mem hdarts
  obtain ⟨-, -, -, -, -, -, hdu, hdu2⟩ := wk_fan3 hfan hd1 hcard3
  set u := sigmaFan 0 V (ESTD V) v w
  have hvV : v ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v w hfan hd1).1
  have hwV : w ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v w hfan hd1).2.1
  have huV : u ∈ V := FAN_EDGE_EL_V hfan hdu
  obtain ⟨hnv, hnv2⟩ := wk_norm_bounds hsub hvV
  obtain ⟨hnw, hnw2⟩ := wk_norm_bounds hsub hwV
  obtain ⟨hnu, hnu2⟩ := wk_norm_bounds hsub huV
  rw [← (wk_tau3_eq_tauFun hfan hfs hd1 hcard3).trans
    (wk_f_surr_tauFun_eq_tauVEF hfan hfs hsub (wk_face_mem_faceSet (mem_dartsTl hd1)))]
  exact hineq u v w hnu hnv hnw hnu2 hnv2 hnw2
    (Packing.dist_ge_two hpack huV hvV (edge_ne_of_fan hfan hdu2))
    (dist_comm w u ▸ Packing.dist_ge_two hpack hwV huV (edge_ne_of_fan hfan hdu))
    (Packing.dist_ge_two hpack hvV hwV (edge_ne_of_fan hfan hd1))
    (wk_estd_dist_le hdu2).2 (dist_comm w u ▸ (wk_estd_dist_le hdu).2) (wk_estd_dist_le hd1).2

theorem wk_dtame4 : dTame 4 = 0.206 := rfl
theorem wk_dtame5 : dTame 5 = 0.4819 := rfl
theorem wk_dtame6 : dTame 6 = 0.712 := rfl

/-! ## 2. `JGTDEBU` General Properties of Contravening Packings (`tame/JGTDEBU.hl`) -/

theorem contraveningConformingTl (V : Set V3) (hc : Contravening V)
    (hfan : FAN 0 V (ESTD V)) : conformingFan 0 V (ESTD V) hfan :=
  p6g_fullySurrounded_conforming V (ESTD V) hfan
    (fun d hd => hc.2.2.2.2.2.1 d.1 (dartOfFan_fst_mem hfan hd) d hd rfl)

theorem JGTDEBU1 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    (hypermapOfFanTl V (ESTD V) hfan).Planar :=
  PlanarTl hfan (GGRLKHP 0 V (ESTD V) hfan (contraveningConformingTl V hc hfan))

theorem JGTDEBU2 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    (hypermapOfFanTl V (ESTD V) hfan).Plain := by
  have _ := hc
  refine Equiv.Perm.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hx : x ∈ dart1OfFan V (ESTD V)
  · rw [edgeMapTl_apply hx, edgeMapTl_apply (eFanPair_mem_dart1 hx), eFanPair_sq x hx]
  · rw [edgeMapTl_of_notMem hx, edgeMapTl_of_notMem hx]

theorem JGTDEBU3 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    (hypermapOfFanTl V (ESTD V) hfan).Connected :=
  ConnectedTl hfan (WGVWSKE 0 V (ESTD V) hfan (contraveningConformingTl V hc hfan))

theorem JGTDEBU4 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    (hypermapOfFanTl V (ESTD V) hfan).Simple :=
  SimpleTl hfan (SRPRNPL hfan (contraveningConformingTl V hc hfan))

theorem JGTDEBU5 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    (hypermapOfFanTl V (ESTD V) hfan).EdgeNondegenerate := by
  have _ := hc
  intro d hd
  have hd1 : d ∈ dart1OfFan V (ESTD V) := dartsTl_mem hd
  rw [edgeMapTl_apply hd1]
  exact fun h => edge_ne_of_fan hfan hd1 (congrArg Prod.fst h).symm

theorem JGTDEBU6 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    Tame4 (hypermapOfFanTl V (ESTD V) hfan) := by
  have _ := hc
  rintro x y ⟨k, hk⟩ ⟨m, hm⟩
  rw [Equiv.Perm.coe_pow] at hk hm
  by_cases hy : y ∈ dart1OfFan V (ESTD V)
  · rcases edgeMapTl_iterate y hy k with hx | hx
    · exact hk.symm.trans hx
    · have e1 : (y.2, y.1) = x := hx.symm.trans hk
      have e2 : (y.1, (sigmaFan 0 V (ESTD V) y.1)^[m] y.2) = x :=
        (nodeMapTl_iterate hy m).symm.trans hm
      exact (edge_ne_of_fan hfan hy (congrArg Prod.fst (e1.trans e2.symm)).symm).elim
  · exact hk.symm.trans (iterate_of_notMemTl hy k _ fun _ hz => edgeMapTl_of_notMem hz)

theorem JGTDEBU7 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    Tame5a (hypermapOfFanTl V (ESTD V) hfan) := by
  have _ := hc
  rintro u v hu ⟨k, hk⟩ ⟨m, hm⟩
  rw [Equiv.Perm.coe_pow] at hk hm
  have hu1 : u ∈ dart1OfFan V (ESTD V) := dartsTl_mem hu
  have hvnode : v = (u.1, (sigmaFan 0 V (ESTD V) u.1)^[k] u.2) := hk.symm.trans (nodeMapTl_iterate hu1 k)
  have hv1 : v ∈ dart1OfFan V (ESTD V) := hvnode ▸ nodeIterateTl_mem hfan hu1 k
  rw [edgeMapTl_apply hu1, edgeMapTl_apply hv1] at hm
  have hjoin' : (v.2, v.1) = (u.2, (sigmaFan 0 V (ESTD V) u.2)^[m] u.1) :=
    hm.symm.trans (nodeMapTl_iterate (eFanPair_mem_dart1 hu1) m)
  exact Prod.ext (congrArg Prod.fst hvnode).symm (congrArg Prod.fst hjoin').symm

theorem JGTDEBU8 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    Tame8 (hypermapOfFanTl V (ESTD V) hfan) := by
  set H := hypermapOfFanTl V (ESTD V) hfan
  have hvne : V ≠ ∅ := fun he => by have := hc.2.2.2.2.1; rw [he, Set.ncard_empty] at this; omega
  obtain ⟨v, hvV⟩ := Set.ne_empty_iff_nonempty.mp hvne
  obtain ⟨w, hw⟩ := DART_EXISTS_TL hfan v hvV
  have hlt : azimDart V (ESTD V) (v, w) < Real.pi := hc.2.2.2.2.2.1 v hvV (v, w) hw rfl
  have hvw : v ≠ w := by rintro rfl; simp only [azimDart, ite_true] at hlt; linarith [Real.pi_pos]
  have hd1 : (v, w) ∈ dart1OfFan V (ESTD V) :=
    (Set.mem_union _ _ _).mp hw |>.resolve_left fun h => hvw h.out.1
  have hdarts : (v, w) ∈ H.darts := mem_dartsTl hd1
  have hnode3 : 3 ≤ (H.face '' H.node (v, w)).ncard := by
    rw [Set.InjOn.ncard_image (faceInjOn_of_node (JGTDEBU4 V hc hfan) (v, w) hdarts)]
    exact SURROUNDED_IMP_CARD_NODE_GE_3_TL hfan hd1 (hc.2.2.2.2.2.1 v hvV)
  have hsub : H.face '' H.node (v, w) ⊆ H.faceSet := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨y, H.node_subset_darts hdarts hy, rfl⟩
  exact hnode3.trans (Set.ncard_le_ncard hsub H.faceSet_finite)

theorem JGTDEBU10 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    Tame10 (hypermapOfFanTl V (ESTD V) hfan) := by
  set H := hypermapOfFanTl V (ESTD V) hfan
  have hcard3 : ∀ v ∈ V, 3 ≤ (setOfEdge v V (ESTD V)).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hc.2.2.2.2.2.1 v hv)
  have hne_soe : ∀ v ∈ V, (setOfEdge v V (ESTD V)).Nonempty := fun v hv =>
    Set.ne_empty_iff_nonempty.mp fun he => by
      have := hcard3 v hv; rw [he, Set.ncard_empty] at this; omega
  have himg : H.nodeSet =
      (fun v : V3 => (fun y => (v, y)) '' setOfEdge v V (ESTD V)) '' V := by
    ext S; constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d.1, (FAN_in_setOfEdge 0 V (ESTD V) d.1 d.2 hfan (dartsTl_mem hd)).1,
        (nodeTl_eq_image hfan (dartsTl_mem hd)).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w, hw⟩ := hne_soe v hv
      have hd1 := (properties_of_setOfEdge_fan 0 V (ESTD V) v w hfan).mpr hw
      exact ⟨(v, w), mem_dartsTl hd1, nodeTl_eq_image hfan hd1⟩
  have hinj : Set.InjOn (fun v : V3 => (fun y => (v, y)) '' setOfEdge v V (ESTD V)) V := by
    intro v hv w _ heq
    obtain ⟨a, ha⟩ := hne_soe v hv
    have hmemw : (v, a) ∈ (fun y => (w, y)) '' setOfEdge w V (ESTD V) := by
      have heq' : (fun y => (v, y)) '' setOfEdge v V (ESTD V) =
          (fun y => (w, y)) '' setOfEdge w V (ESTD V) := heq
      rw [← heq']; exact ⟨a, ha, rfl⟩
    obtain ⟨_, -, hbe⟩ := hmemw
    exact (congrArg Prod.fst hbe).symm
  change H.nodeSet.ncard = 13 ∨ H.nodeSet.ncard = 14 ∨ H.nodeSet.ncard = 15
  rw [himg, Set.InjOn.ncard_image hinj]
  exact hc.2.2.2.2.1

theorem JGTDEBU11 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    Tame11a (hypermapOfFanTl V (ESTD V) hfan) := fun d hd =>
  SURROUNDED_IMP_CARD_NODE_GE_3_TL hfan (dartsTl_mem hd)
    (hc.2.2.2.2.2.1 d.1 (FAN_in_setOfEdge 0 V (ESTD V) d.1 d.2 hfan (dartsTl_mem hd)).1)

/-! ## 3. Node Azimuth Sum Kit (`SUM_AZIM_DART_NODE_TL`) and `CARD_FACE_GE_3_TL` -/

section CdtetatAux
variable {V : Set V3} {E : Set (Set V3)}

theorem sigmaFan_surj_soe (hfan : FAN 0 V E) (v : V3) (w : V3)
    (hw : w ∈ setOfEdge v V E) :
    ∃ z ∈ setOfEdge v V E, sigmaFan 0 V E v z = w := by
  have hsub : (sigmaFan 0 V E v) '' setOfEdge v V E ⊆ setOfEdge v V E := by
    rintro _ ⟨z, hz, rfl⟩; exact sigma_fan_in_setOfEdge hfan hz
  have heq : (sigmaFan 0 V E v) '' setOfEdge v V E = setOfEdge v V E :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [card_sigmaFan_image hfan v])
      (remark_finite_fan1 v V E hfan.2.2.1.1)
  have hw' : w ∈ (sigmaFan 0 V E v) '' setOfEdge v V E := heq.symm ▸ hw
  exact hw'

theorem inverseSigmaFan_eq (hfan : FAN 0 V E) {v w z : V3}
    (hw : w ∈ setOfEdge v V E) (hinv : inverseSigmaFan 0 V E v w = z) :
    z ∈ setOfEdge v V E ∧ sigmaFan 0 V E v z = w := by
  obtain ⟨w₀, hw₀, hw₀sig⟩ := sigmaFan_surj_soe hfan v w hw
  have happly : extensionSigmaFan 0 V E v z = w := by
    rw [← hinv]
    exact Function.invFun_eq ⟨w₀, by simp only [extensionSigmaFan, hw₀, not_true_eq_false, ite_false, hw₀sig]⟩
  have hzsoe : z ∈ setOfEdge v V E := by
    by_contra hnot
    simp only [extensionSigmaFan, hnot, not_false_eq_true, ite_true] at happly
    exact hnot (happly ▸ hw)
  simp only [extensionSigmaFan, hzsoe, not_true_eq_false, ite_false] at happly
  exact ⟨hzsoe, happly⟩

theorem CARD_FACE_GE_3_TL (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E)
    (hcard : ∀ v ∈ V, 3 ≤ (setOfEdge v V E).ncard) :
    3 ≤ ((hypermapOfFanTl V E hfan).face d).ncard := by
  set H := hypermapOfFanTl V E hfan
  have hdarts : d ∈ H.darts := mem_dartsTl hd
  have hf_d_eq : H.faceMap d = (d.2, inverseSigmaFan 0 V E d.2 d.1) := by
    rw [faceMapTl_apply hd]; rfl
  have hne : H.faceMap d ≠ d := fun he =>
    edge_ne_of_fan hfan hd (congrArg Prod.fst (hf_d_eq.symm.trans he)).symm
  have hfin : (H.face d).Finite := orbitMap_finite H.faceMap_permutes d
  have hpair : ({d, H.faceMap d} : Set (V3 × V3)) ⊆ H.face d := by
    rintro z (hz | hz); exacts [hz ▸ H.mem_face_self d, hz ▸ apply_mem_orbitMap H.faceMap d]
  have h2 : 2 ≤ (H.face d).ncard := by
    have := Set.ncard_le_ncard hpair hfin; rwa [Set.ncard_pair hne.symm] at this
  by_contra hcon; push Not at hcon
  have hsub_eq : ({d, H.faceMap d} : Set (V3 × V3)) = H.face d :=
    Set.eq_of_subset_of_ncard_le hpair (by rw [Set.ncard_pair hne.symm]; omega) hfin
  have hf2 : H.faceMap (H.faceMap d) ∈ ({d, H.faceMap d} : Set (V3 × V3)) := by
    rw [hsub_eq]; change H.faceMap (H.faceMap d) ∈ orbitMap H.faceMap d
    simpa [pow_two, Equiv.Perm.mul_apply] using pow_apply_mem_orbitMap H.faceMap 2 d
  rcases hf2 with h22 | h22
  · have hfd1 : H.faceMap d ∈ dart1OfFan V E := dartsTl_coe ▸ H.faceMap_permutes.apply_mem hdarts
    have hι : inverseSigmaFan 0 V E d.2 d.1 = d.1 := by
      have h : H.faceMap (H.faceMap d) = (d.1, d.2) := h22
      rw [faceMapTl_apply hfd1, hf_d_eq] at h
      exact congrArg Prod.fst h
    have hfan21 := FAN_in_setOfEdge 0 V E d.2 d.1 hfan (Set.pair_comm d.1 d.2 ▸ hd)
    obtain ⟨hmem, hsig⟩ := inverseSigmaFan_eq hfan hfan21.2.2.1 hι
    have hne1 : setOfEdge d.2 V E ≠ {d.1} := fun he => by
      have := hcard d.2 hfan21.1; rw [he, Set.ncard_singleton] at this; omega
    exact (SIGMA_FAN hne1 hfan hmem).2.1 hsig
  · exact hne (H.faceMap.injective h22)

theorem azimDart_iterate_eq (hfan : FAN 0 V E) {v u : V3} (hvu : {v, u} ∈ E)
    (hcard1 : 1 < (setOfEdge v V E).ncard) (i : ℕ)
    (hin : i < (setOfEdge v V E).ncard) :
    azimDart V E (v, (sigmaFan 0 V E v)^[i] u) = azimIfan 0 V E v u i := by
  have _ := hin
  have hvw : v ≠ (sigmaFan 0 V E v)^[i] u :=
    edge_ne_of_fan hfan ((properties_of_setOfEdge_fan 0 V E v _ hfan).mpr
      (iterates_mem_setOfEdge hfan v u ((properties_of_setOfEdge_fan 0 V E v u hfan).mp hvu) i))
  simp only [azimDart, Fan.azimFan, azimIfan, hvw, hcard1, ite_false, ite_true,
    Function.iterate_succ_apply']

theorem SUM_AZIM_DART_NODE_TL (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) (hsurr : surroundedNode V E d.1) :
    setSum ((hypermapOfFanTl V E hfan).node d) (fun y => azimDart V E y) = 2 * Real.pi := by
  rcases d with ⟨v, u⟩
  have hcard3 : 3 ≤ (setOfEdge v V E).ncard := SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan
    (FAN_in_setOfEdge 0 V E v u hfan hd).1 hsurr
  have hne_u : setOfEdge v V E ≠ {u} := fun he => by
    rw [he, Set.ncard_singleton] at hcard3; omega
  have hfin : ((hypermapOfFanTl V E hfan).node (v, u)).Finite :=
    orbitMap_finite (hypermapOfFanTl V E hfan).nodeMap_permutes (v, u)
  simp only [setSum, hfin, dite_true]
  rw [← sum_azims_eq_2pi hfan hd hne_u]
  refine (Finset.sum_bij (fun i _ => (v, (sigmaFan 0 V E v)^[i] u)) ?_ ?_ ?_ ?_).symm
  · intro i _
    refine hfin.mem_toFinset.mpr ?_
    rw [← nodeMapTl_iterate (hfan := hfan) hd i]
    exact pow_apply_mem_orbitMap (hypermapOfFanTl V E hfan).nodeMap i (v, u)
  · intro i hi j hj heq
    simp only [Prod.mk.injEq] at heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq.2.symm (cyclic_power_sigmaFan 0 V E hfan hd j i (Finset.mem_range.mp hj) hlt)
    · rfl
    · exact absurd heq.2 (cyclic_power_sigmaFan 0 V E hfan hd i j (Finset.mem_range.mp hi) hgt)
  · intro y hy
    obtain ⟨n, hn⟩ := hfin.mem_toFinset.mp hy
    rw [Equiv.Perm.coe_pow, nodeMapTl_iterate hd n] at hn
    have hsoe := iterates_mem_setOfEdge hfan v u
      ((properties_of_setOfEdge_fan 0 V E v u hfan).mp hd) n
    obtain ⟨j, hj, hj_eq⟩ := iterates_mem_sigmaFan hfan hd hsoe
    exact ⟨j, Finset.mem_range.mpr hj, hj_eq ▸ hn⟩
  · intro i hi
    exact (azimDart_iterate_eq hfan (show {v, u} ∈ E from hd) (by omega) i (Finset.mem_range.mp hi)).symm

end CdtetatAux

end Kepler.Text.TameLp
