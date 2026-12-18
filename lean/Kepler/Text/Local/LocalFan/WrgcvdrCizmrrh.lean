module

public import Kepler.Text.Local.LocalFan.FanHypermap

@[expose] public section

/-!
# Fan Localization (`WRGCVDR`) and Generic/Circular/Lunar Trichotomy (`CIZMRRH`)
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

theorem WRGCVDR {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_hlf : localFan_p3 V E FF) (hro : V3 → V3) :
    Set.BijOn (fun d : V3 × V3 => d.1) FF V ∧
      ((∀ x ∈ V, (x, hro x) ∈ FF) →
        (∀ x ∈ FF, x = (x.1, hro x.1)) →
        ∀ x ∈ V, V = orbitF_p3 hro x) := by
  refine ⟨BIJ_BETWEEN_FF_AND_V _hlf, fun h1 h2 x hxV => ?_⟩
  have hlf := _hlf
  obtain ⟨H, -, -, -, hf, -, ⟨z, -, hFF⟩, -⟩ := _hlf
  have hfaceEq : ∀ d ∈ FF, H.face d = FF := fun d hd => by
    rw [hFF]; exact (H.face_eq_of_mem (hFF ▸ hd)).symm
  have hstep : ∀ d ∈ FF, (H.faceMap : V3 × V3 → V3 × V3) d = (d.2, hro d.2) := fun d hd => by
    have hmemF : H.faceMap d ∈ FF := by
      rw [← hfaceEq d hd, p3_faceEqOrbit]; exact ⟨1, by simp⟩
    have hfst : (H.faceMap d).1 = d.2 := by
      rw [hf]; change (if d ∈ dartsOfHyp_p3 E V then (d.2, _) else d).1 = d.2
      rw [ite_eq_left (LOCAL_FAN_IMP_FF_SUBSET_DARTS hlf hd)]
    rw [h2 _ hmemF, hfst]
  have hiter : ∀ n : ℕ, H.faceMap^[n] (x, hro x) = (hro^[n] x, hro^[n + 1] x) := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : (hro^[k] x, hro^[k + 1] x) ∈ FF := by
        rw [← ih, ← hfaceEq _ (h1 x hxV), p3_faceEqOrbit]; exact ⟨k, rfl⟩
      rw [Function.iterate_succ_apply', ih, hstep _ hk]
      simp only [Function.iterate_succ_apply']
  ext y; constructor
  · intro hyV
    have hmem : (y, hro y) ∈ orbitF_p3 H.faceMap (x, hro x) := by
      rw [← p3_faceEqOrbit, hfaceEq _ (h1 x hxV)]; exact h1 y hyV
    obtain ⟨n, hn⟩ := hmem
    exact ⟨n, by simpa using congrArg Prod.fst ((hiter n).symm.trans hn)⟩
  · rintro ⟨n, rfl⟩
    have hk : (hro^[n] x, hro^[n + 1] x) ∈ FF := by
      rw [← hiter n, ← hfaceEq _ (h1 x hxV), p3_faceEqOrbit]; exact ⟨n, rfl⟩
    exact (BIJ_BETWEEN_FF_AND_V hlf).1 hk

theorem IMP_FAN_V_PRIME_E_PRIME {v : V3} {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (_hfan : FAN v V E)
    (_hH : ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 v V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 v V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 v V E ∧
      ∃ x ∈ H.darts, FF = H.face x) :
    FAN v (vPrime_p3 V FF) (ePrime_p3 E FF) := by
  obtain ⟨hUn, hGraph, hfan1, hfan2, hfan6, hfan7⟩ := _hfan
  obtain ⟨H, hdarts, -, -, hface, x, hxd, hxFF⟩ := _hH
  have hFFdarts : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := fun d hd =>
    hdarts ▸ H.face_subset_darts hxd (hxFF ▸ hd)
  have hstep : ∀ d ∈ FF, ∃ c : V3, (d.2, c) ∈ FF := fun d hd => by
    have hfaceD : H.face d = FF := by rw [hxFF]; exact (H.face_eq_of_mem (hxFF ▸ hd)).symm
    have hmem : H.faceMap d ∈ FF := hfaceD ▸ by simpa using H.pow_faceMap_mem_face d 1
    rw [hface, ffOfHyp_p3, ite_eq_left (hFFdarts d hd)] at hmem
    exact ⟨_, hmem⟩
  refine ⟨?_, fun e ⟨a, b, h, hE, _⟩ => h ▸ hGraph _ hE,
          ⟨hfan1.1.subset fun _ hz => hz.1, Set.ne_empty_iff_nonempty.mpr
            ⟨x.1, (IN_DARTS_HYP_IMP_FST_SND_IN_V hUn (hdarts ▸ hxd)).1, x.2, hxFF ▸ H.mem_face_self x⟩⟩,
          fun h0 => hfan2 h0.1,
          fun e ⟨a, b, h, hE, _⟩ => h ▸ hfan6 _ hE,
          fun e1 he1 e2 he2 => hfan7 e1 ?_ e2 ?_⟩
  · rintro z ⟨e, ⟨a, b, rfl, -, hab⟩, hze⟩
    have hend := IN_DARTS_HYP_IMP_FST_SND_IN_V hUn (hFFdarts _ hab)
    rcases Set.mem_insert_iff.mp hze with rfl | hzb
    · exact ⟨hend.1, b, hab⟩
    · rw [Set.mem_singleton_iff.mp hzb]
      obtain ⟨c, hbc⟩ := hstep (a, b) hab; exact ⟨hend.2, c, hbc⟩
  · rcases he1 with ⟨a, b, rfl, hE, -⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl hE
    · exact Or.inr ⟨u, hu.1, rfl⟩
  · rcases he2 with ⟨a, b, rfl, hE, -⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl hE
    · exact Or.inr ⟨u, hu.1, rfl⟩

theorem E_PRIME_SUBSET_E (E : Set (Set V3)) (FF : Set (V3 × V3)) :
    ePrime_p3 E FF ⊆ E := fun _ ⟨_, _, h, hE, _⟩ => h ▸ hE

theorem CYCLIC_MAP_IMP_CIRCLE_ITSELF {α : Type*} {f : α → α} {W : Set α}
    (h : ∀ x ∈ W, W = orbitF_p3 f x) {y : α} (hy : y ∈ W) : ∃ x ∈ W, y = f x := by
  have h1 : f y ∈ W := (h y hy).symm ▸ IN_ORBIT_MAP_IMP_F_Y (X_IN_ITS_ORBIT f y)
  obtain ⟨n, hn⟩ : y ∈ orbitF_p3 f (f y) := (h (f y) h1).symm ▸ hy
  exact ⟨f^[n] y, (h y hy).symm ▸ ⟨n, rfl⟩, by
    symm; rw [← Function.iterate_succ_apply' f n y, Function.iterate_succ_apply]; exact hn⟩

theorem DIH2K_IMP_PRE_SIMPLE_HYP {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) :
    ∀ x ∈ H.darts, (H.nodeMap : α → α) x ∉ H.face x := p3_preSimple _hd _hk

theorem DIH2K_IMP_SIMPLE_HYPERMAP {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) : H.Simple := p3_simple _hd _hk

theorem DIH_IMP_EVERY_NODE_INTER_FACE {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) :
    ∀ x ∈ H.darts, ∀ y ∈ H.darts, ∃ d, d ∈ H.node x ∧ d ∈ H.face y :=
  fun _ hx _ hy => p3_everyNode _hd hx hy

theorem DIH2K_IMP_NODE_MAP_X_DIFF_X {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) :
    ∀ x ∈ H.darts, (H.nodeMap : α → α) x ≠ x := fun x hx h0 =>
  p3_preSimple _hd _hk x hx (by rw [h0]; exact H.mem_face_self x)

theorem FAN7_SIMPLE {V : Set V3} {E : Set (Set V3)} {x : V3} (h : fan7 x V E)
    (a b : V3) (ha : a ∈ V) (hb : b ∈ V) :
    affGe {x} ({a} : Set V3) ∩ affGe {x} ({b} : Set V3) = affGe {x} (({a} ∩ {b} : Set V3)) := by
  simpa using h {a} (Set.mem_union_right _ ⟨a, ha, rfl⟩) {b} (Set.mem_union_right _ ⟨b, hb, rfl⟩)

theorem FAN_IMP_NOT_EMPTY_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) : dartsOfHyp_p3 E V ≠ ∅ := by
  obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp hfan.2.2.1.2
  by_cases hE : EE_p3 u E = ∅
  · exact Set.ne_empty_iff_nonempty.mpr ⟨(u, u), Set.mem_union_right _ ⟨rfl, hu, hE⟩⟩
  · obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp hE
    exact Set.ne_empty_iff_nonempty.mpr ⟨(u, w), Set.mem_union_left _ hw⟩

theorem FAN_IMP_DIFF {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ∀ v ∈ (V ∪ ⋃₀ E), v ≠ x := by
  rintro v (hv | hv) rfl
  · exact hfan.2.2.2.1 hv
  · exact hfan.2.2.2.1 (hfan.1 hv)

/-! ### Unified `Affsign` helpers -/

private theorem affGt_sub_affGe {s t : Set V3} : affGt s t ⊆ affGe s t :=
  fun _ ⟨f, hfin, hv, hpos, hone⟩ => ⟨f, hfin, hv, fun w hw => le_of_lt (hpos w hw), hone⟩

private theorem affGe_empty (x : V3) : affGe {x} (∅ : Set V3) = {x} := by
  ext y; constructor
  · rintro ⟨f, hfin, hsum, -, hone⟩
    have hT : hfin.toFinset = {x} := by ext; simp
    rw [hT, Finset.sum_singleton] at hsum hone; rw [hsum, hone, one_smul]; rfl
  · rintro rfl
    have hfin : ({y} ∪ (∅ : Set V3)).Finite := by simp
    exact ⟨fun _ => 1, hfin, by simp, by simp, by simp⟩

private theorem affsign_single_iff {P : ℝ → Prop} {x v z : V3} (hxv : x ≠ v) :
    Affsign P {x} {v} z ↔ ∃ t : ℝ, P t ∧ z = (1 - t) • x + t • v := by
  constructor
  · rintro ⟨f, hfin, hvz, hP, hone⟩
    rw [sum_insert_single_s hfin hxv] at hone
    rw [sum_insert_single_v hfin hxv] at hvz
    exact ⟨f v, hP v rfl, by rw [hvz, show f x = 1 - f v by linarith]⟩
  · rintro ⟨t, ht, rfl⟩
    have hfin : ({x} ∪ {v} : Set V3).Finite := by simp
    refine ⟨fun w => if w = v then t else 1 - t, hfin, ?_, ?_, ?_⟩
    · rw [sum_insert_single_v hfin hxv]; simp [hxv]
    · rintro _ rfl; simpa
    · rw [sum_insert_single_s hfin hxv]; simp [hxv]

private theorem affGe_single_iff {x v z : V3} (hxv : x ≠ v) :
    z ∈ affGe {x} {v} ↔ ∃ t : ℝ, 0 ≤ t ∧ z = (1 - t) • x + t • v := affsign_single_iff hxv

private theorem affLt_single_iff {x v z : V3} (hxv : x ≠ v) :
    z ∈ affLt {x} {v} ↔ ∃ t : ℝ, t < 0 ∧ z = (1 - t) • x + t • v :=
  affsign_single_iff (P := fun r => r < 0) hxv

private theorem affGe_pair_ray {x u v z : V3} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hmem : z ∈ affGe {x} {u, v}) :
    ∃ a b c : ℝ, a + b + c = 1 ∧ 0 ≤ b ∧ 0 ≤ c ∧ z = a • x + b • u + c • v := by
  obtain ⟨f, hfin, hvz, hsign, hone⟩ := hmem
  have hT : hfin.toFinset = {x, u, v} := by ext; simp; tauto
  rw [hT, Finset.sum_insert (by simp [hxu, hxv]), Finset.sum_insert (by simp [huv]),
    Finset.sum_singleton, ← add_assoc] at hone hvz
  exact ⟨f x, f u, f v, hone, hsign u (by simp), hsign v (by simp), hvz⟩

theorem AFF_GE_TO_AFF_GT2_GE1 {x u v : V3} (hu : u ≠ x) (hv : v ≠ x) :
    affGe {x} {u, v} = affGt {x} {u, v} ∪ affGe {x} {u} ∪ affGe {x} {v} := by
  by_cases huv : u = v
  · subst huv; ext z; simp only [Set.pair_eq_singleton, Set.mem_union]
    exact ⟨fun hz => Or.inr hz, fun h => by rcases h with (h | h) | h; exact affGt_sub_affGe h; exact h; exact h⟩
  · have hxu := hu.symm; have hxv := hv.symm
    ext z; constructor
    · intro hz
      obtain ⟨a, b, c, habc, hb, hc, hzabc⟩ := affGe_pair_ray hxu hxv huv hz
      rcases lt_or_eq_of_le hb with hb0 | rfl
      · rcases lt_or_eq_of_le hc with hc0 | rfl
        · exact Or.inl (Or.inl (Affsign.of_triple b c hb0 hc0 (by rw [show 1 - b - c = a by linarith]; exact hzabc) hxu hxv huv))
        · exact Or.inl (Or.inr ((affGe_single_iff hxu).2 ⟨b, hb, by simp [show 1 - b = a by linarith, hzabc]⟩))
      · exact Or.inr ((affGe_single_iff hxv).2 ⟨c, hc, by simp [show 1 - c = a by linarith, hzabc]⟩)
    · rintro ((h | h) | h)
      · exact affGt_sub_affGe h
      · obtain ⟨t, ht, rfl⟩ := (affGe_single_iff hxu).1 h
        exact Affsign.of_triple t 0 ht le_rfl (by simp) hxu hxv huv
      · obtain ⟨t, ht, rfl⟩ := (affGe_single_iff hxv).1 h
        exact Affsign.of_triple 0 t le_rfl ht (by simp) hxu hxv huv

theorem AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL {u v : V3} (hv : v ≠ 0) (hu : u ≠ 0)
    (hne : affGe {0} {v} ∩ affLt {0} {u} ≠ ∅) :
    u ≠ v ∧ Collinear3 0 u v := by
  obtain ⟨z, hz1, hz2⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨t, ht, hzt⟩ := (affGe_single_iff hv.symm).1 hz1
  obtain ⟨s, hs, hzs⟩ := (affLt_single_iff hu.symm).1 hz2
  rw [smul_zero, zero_add] at hzt hzs
  have huv : u ≠ v := by
    rintro rfl
    have hts : (t - s) • u = 0 := by rw [sub_smul, ← hzt, hzs, sub_self]
    rcases smul_eq_zero.mp hts with h1 | h1 <;> [linarith; exact hu h1]
  have ht0 : t ≠ 0 := by
    rintro rfl; rw [zero_smul] at hzt
    rcases smul_eq_zero.mp (hzs.symm.trans hzt) with h1 | h1 <;> [linarith; exact hu h1]
  refine ⟨huv, (collinear3_iff_smul hu).2 ⟨s / t, ?_⟩⟩
  simp only [sub_zero]
  apply smul_right_injective V3 ht0
  show t • v = t • ((s / t) • u)
  rw [← hzt, smul_smul, mul_div_cancel₀ _ ht0, hzs]

private theorem w3b_lunar_absent {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hlf : localFan_p3 V E FF) (hgen : generic_p3 V E) {p q : V3}
    (hsub : {p, q} ⊆ V) (hpq : p ≠ q) (hcol : Collinear3 0 p q) : False := by
  obtain ⟨H, hdarts, -, hnode, -, hfan, -, hdih⟩ := hlf
  have hpV : p ∈ V := hsub (by simp); have hqV : q ∈ V := hsub (by simp)
  have hp0 : p ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hpV)
  have hq0 : q ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hqV)
  have hk0 : FF.ncard ≠ 0 := fun h0 => FAN_IMP_NOT_EMPTY_DARTS hfan (by
    have hE : H.darts = ∅ := Finset.card_eq_zero.mp (by rw [hdih.1, h0])
    rw [← hdarts, hE]; simp)
  obtain ⟨q', hq'V, hdart⟩ := IN_V_OF_FAN_EXISTS_DART hfan.1 hpV
  have hq'0 : q' ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hq'V)
  have hdart0 := hdart
  have hdartH : (p, q') ∈ H.darts := Finset.mem_coe.mp (by rw [hdarts]; exact hdart)
  rcases hdart with hE | ⟨-, -, hEE⟩
  · have hpq' : p ≠ q' := by
      rintro rfl; obtain ⟨hfin, hcard⟩ := hfan.2.1 _ hE
      have : hfin.toFinset = {p} := by ext; simp
      rw [this, Finset.card_singleton] at hcard; omega
    obtain ⟨t, ht⟩ := (collinear3_iff_smul hp0).1 hcol
    simp only [sub_zero] at ht
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · have hge : -q ∈ affGe ({0} : Set V3) {p, q'} :=
        Affsign.of_triple (-t) 0 (by linarith) le_rfl (by simp [neg_smul, ← ht]) hp0.symm hq'0.symm hpq'
      have hlt : -q ∈ affLt ({0} : Set V3) {q} :=
        (affLt_single_iff hq0.symm).2 ⟨-1, by norm_num, by simp⟩
      have hmem : -q ∈ affGe ({0} : Set V3) {p, q'} ∩ affLt ({0} : Set V3) {q} := ⟨hge, hlt⟩
      rwa [hgen p q' q hE hqV] at hmem
    · simp at ht; exact hq0 ht
    · have h12 := FAN7_SIMPLE hfan.2.2.2.2.2 p q hpV hqV
      rw [Set.singleton_inter_of_notMem (by simp [hpq]), affGe_empty] at h12
      have hqp : q ∈ affGe {0} {p} := (affGe_single_iff hp0.symm).2 ⟨t, ht0.le, by simp [ht]⟩
      have hqq : q ∈ affGe {0} {q} := (affGe_single_iff hq0.symm).2 ⟨1, by norm_num, by simp⟩
      exact hq0 (Set.mem_singleton_iff.mp (h12 ▸ ⟨hqp, hqq⟩))
  · refine DIH2K_IMP_NODE_MAP_X_DIFF_X hdih hk0 _ hdartH ?_
    rw [hnode]; simp [nnOfHyp_p3, hdart0, hEE, W_SUBSET_SINGLETON_IMP_IDE (Set.empty_subset {q'})]

theorem CIZMRRH {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_hlf : localFan_p3 V E FF) :
    generic_p3 V E ∧ ¬(circular_p3 V E ∨ ∃ v w, lunar_p3 (v, w) V E) ∨
      circular_p3 V E ∧ ¬(generic_p3 V E ∨ ∃ v w, lunar_p3 (v, w) V E) ∨
      (∃ v w, lunar_p3 (v, w) V E) ∧ ¬(generic_p3 V E ∨ circular_p3 V E) := by
  by_cases hgen : generic_p3 V E
  · refine Or.inl ⟨hgen, ?_⟩
    rintro (⟨a, b, c, he, hu, hgt⟩ | ⟨d, e, -, hsub, hne, hcol⟩)
    · obtain ⟨z, hz1, hz2⟩ := Set.ne_empty_iff_nonempty.mp hgt
      have hmem : z ∈ affGe ({0} : Set V3) {a, b} ∩ affLt ({0} : Set V3) {c} := ⟨affGt_sub_affGe hz1, hz2⟩
      rwa [hgen a b c he hu] at hmem
    · exact w3b_lunar_absent _hlf hgen hsub hne hcol
  · by_cases hcirc : circular_p3 V E
    · exact Or.inr (Or.inl ⟨hcirc, fun h => by rcases h with hg | ⟨_, _, hnc, _⟩; exact hgen hg; exact hnc hcirc⟩)
    · refine Or.inr (Or.inr ⟨?_, fun h => by rcases h with hg | hc; exact hgen hg; exact hcirc hc⟩)
      have hgen' := hgen; unfold generic_p3 at hgen'; push Not at hgen'
      obtain ⟨v, w, u, he, hu, z, hz1, hz2⟩ := hgen'
      obtain ⟨-, -, -, -, -, hfan, -, -⟩ := _hlf
      have hvV : v ∈ V := hfan.1 ⟨{v, w}, he, by simp⟩
      have hwV : w ∈ V := hfan.1 ⟨{v, w}, he, by simp⟩
      have hv0 : v ≠ 0 := FAN_IMP_DIFF hfan v (Or.inl hvV)
      have hw0 : w ≠ 0 := FAN_IMP_DIFF hfan w (Or.inl hwV)
      have hu0 : u ≠ 0 := FAN_IMP_DIFF hfan u (Or.inl hu)
      have mkLunar : ∀ a : V3, a ∈ V → a ≠ 0 → z ∈ affGe {0} {a} → ∃ p q, lunar_p3 (p, q) V E :=
        fun a haV ha0 hza => by
          obtain ⟨hne2, hcol⟩ := AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL ha0 hu0
            (Set.ne_empty_iff_nonempty.mpr ⟨z, hza, hz2⟩)
          refine ⟨a, u, hcirc, fun y hy => by rcases hy with rfl | rfl; exact haV; exact hu, hne2.symm, ?_⟩
          show Collinear ℝ ({0, a, u} : Set V3)
          rwa [show ({0, a, u} : Set V3) = {0, u, a} by ext; simp; tauto]
      rw [AFF_GE_TO_AFF_GT2_GE1 hv0 hw0] at hz1
      rcases hz1 with (hzgt | hzv) | hzw
      · exact absurd ⟨v, w, u, he, hu, Set.ne_empty_iff_nonempty.mpr ⟨z, hzgt, hz2⟩⟩ hcirc
      · exact mkLunar v hvV hv0 hzv
      · exact mkLunar w hwV hw0 hzw

end Kepler.Text
