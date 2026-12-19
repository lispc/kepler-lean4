module

public import Kepler.Text.Local.TameLp.ListHypermap

@[expose] public section

/-!
# `y_fan` Kit, `sol0` Bounds, and Restricted Face-Orbit Agreement

`y_fan` geometric coordinate kit and face-orbit localization ported from
Flyspeck `MQMSMAB-compiled.hl`, `lp_ineqs_defs.hl`, `lp_ineqs_proofs-compiled.hl`,
`CFYXFTY.hl`, and `LVDUCXU.hl`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan Classical

/-! ## 1. Certified `sol0` Lower Bound and `4π - 20·sol0 < tgt` -/

theorem four_pi_sub_20_sol0_lt_tgt : 4 * Real.pi - 20 * sol0 < tgt := by
  have hhalf : (816497 / 10 ^ 6 : ℝ) ≤ Real.cos (6154772 / 10 ^ 7) :=
    le_trans (by norm_num) (taylor_cos_lo (6154772 / 10 ^ 7) (by norm_num) (by norm_num))
  have hcos : (1 / 3 : ℝ) ≤ Real.cos (12309544 / 10 ^ 7) := by
    have hsq := pow_le_pow_left₀ (by norm_num) hhalf 2
    rw [show (12309544 / 10 ^ 7 : ℝ) = 2 * (6154772 / 10 ^ 7) by norm_num, Real.cos_two_mul]
    nlinarith
  have harccos : (12309544 / 10 ^ 7 : ℝ) ≤ Real.arccos (1 / 3) := by
    rw [← Real.arccos_cos (x := 12309544 / 10 ^ 7) (by norm_num) (by linarith [Real.pi_gt_d4])]
    exact Real.arccos_le_arccos hcos
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  change 4 * Real.pi - 20 * (3 * Real.arccos (1 / 3) - Real.pi) < 1.541
  linarith

/-! ## 2. `y_fan` Definition Layer and Geometric Bounds -/

noncomputable def y1Fan (d : V3 × V3) : ℝ := ‖d.1‖
noncomputable def y2Fan (d : V3 × V3) : ℝ := ‖d.2‖
noncomputable def y3Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  ‖(Function.invFun (fFanPairExt 0 V E) d).1‖
noncomputable def y4Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (fFanPairExt 0 V E d).1 (fFanPairExt 0 V E d).2
noncomputable def y5Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (Function.invFun (fFanPairExt 0 V E) d).1 (Function.invFun (fFanPairExt 0 V E) d).2
noncomputable def y6Fan (d : V3 × V3) : ℝ := dist d.1 d.2
noncomputable def y4pFan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist d.2 (Function.invFun (fFanPairExt 0 V E) d).1
noncomputable def y8Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  y5Fan V E (Function.invFun (fFanPairExt 0 V E) d)
noncomputable def y9Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (fFanPairExt 0 V E d).1 (fFanPairExt 0 V E d).2

variable {V : Set V3} {E : Set (Set V3)}

theorem yk_invFunFFanPairExt_apply (hfan : FAN 0 V E) (d : V3 × V3) :
    Function.invFun (fFanPairExt 0 V E) d =
      if d ∈ dart1OfFan V E then (sigmaFan 0 V E d.1 d.2, d.1) else d := by
  let g : V3 × V3 → V3 × V3 :=
    fun e => if e ∈ dart1OfFan V E then (sigmaFan 0 V E e.1 e.2, e.1) else e
  have hfg : ∀ e, fFanPairExt 0 V E (g e) = e := fun e => by
    by_cases he : e ∈ dart1OfFan V E
    · have hsoe : e.2 ∈ setOfEdge e.1 V E := (FAN_in_setOfEdge 0 V E e.1 e.2 hfan he).2.2.1
      have hge1 : (sigmaFan 0 V E e.1 e.2, e.1) ∈ dart1OfFan V E := by
        change {sigmaFan 0 V E e.1 e.2, e.1} ∈ E
        rw [Set.pair_comm]
        exact (properties_of_setOfEdge_fan 0 V E e.1 _ hfan).mpr (sigma_fan_in_setOfEdge hfan hsoe)
      have hinv : inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2) = e.2 := by
        have h := congrFun (inverse_sigma_fan_comp hfan hsoe).1 e.2
        simpa only [Function.comp_apply, id_eq, extensionSigmaFan, hsoe, not_true_eq_false, ite_false] using h
      simp only [g, he, fFanPairExt, hge1, ite_true, fFanPair, hinv]
    · simp only [g, fFanPairExt, he, ite_false]
  have hgf : ∀ e, g (fFanPairExt 0 V E e) = e := fun e => by
    by_cases he : e ∈ dart1OfFan V E
    · have hf1 : (e.2, inverseSigmaFan 0 V E e.2 e.1) ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan he
      have hσ : sigmaFan 0 V E e.2 (inverseSigmaFan 0 V E e.2 e.1) = e.1 :=
        (inverseSigmaFan_eq hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan he).2.2.2 rfl).2
      simp only [g, fFanPairExt, he, fFanPair, hf1, ite_true, hσ]
    · simp only [g, fFanPairExt, he, ite_false]
  exact Function.LeftInverse.injective hgf ((Function.invFun_eq ⟨g d, hfg d⟩).trans (hfg d).symm)

theorem yk_fd_in (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    fFanPairExt 0 V E d ∈ dart1OfFan V E := by
  simp only [fFanPairExt, hd, ite_true]; exact fFanPair_mem_dart1 hfan hd

theorem yk_ifd_in (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    Function.invFun (fFanPairExt 0 V E) d ∈ dart1OfFan V E := by
  rw [yk_invFunFFanPairExt_apply hfan d]; simp only [hd, ite_true]
  change {sigmaFan 0 V E d.1 d.2, d.1} ∈ E
  rw [Set.pair_comm]
  exact (properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr
    (sigma_fan_in_setOfEdge hfan (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.2.1)

theorem yk_in_dart_inV (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    d.1 ∈ V ∧ d.2 ∈ V :=
  ⟨(FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).1, (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.1⟩

theorem yk_norm_v (hsub : V ⊆ ballAnnulus) {v : V3} (hv : v ∈ V) :
    (2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 := by
  have hmem := hsub hv
  exact ⟨two_le_norm_of_mem_ballAnnulus hmem, by simpa [ballAnnulus] using hmem.1⟩

theorem yk_dart1_eq (hfan : FAN 0 V E) (hfs : FullySurrounded V E) :
    dartOfFan V E = dart1OfFan V E :=
  dartOfFan_eq_dart1_of_surrounded hfan fun v hv => by
    have := SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (fun d hd _ => hfs d hd); omega

theorem yk_pack_dist (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : 2 ≤ dist d.1 d.2 :=
  Packing.dist_ge_two hpack (yk_in_dart_inV hfan hd).1 (yk_in_dart_inV hfan hd).2
    (edge_ne_of_fan hfan hd)

theorem yk_in_std (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    dist d.1 d.2 ≤ 2 * h0 ∧ dist d.1 d.2 ≤ 3 := by
  have hle : dist d.1 d.2 ≤ 2 * h0 := (wk_estd_dist_le (hE ▸ hd)).2
  exact ⟨hle, hle.trans (by norm_num [h0])⟩

theorem y1_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y1Fan d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).1).1

theorem y1_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y1Fan d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).1).2

theorem y2_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y2Fan d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).2).1

theorem y2_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y2Fan d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).2).2

theorem y6_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y6Fan d :=
  yk_pack_dist hfan hpack hd

theorem y3_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y3Fan V E d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan (yk_ifd_in hfan hd)).1).1

theorem y3_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y3Fan V E d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan (yk_ifd_in hfan hd)).1).2

theorem y4_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y4Fan V E d :=
  yk_pack_dist hfan hpack (yk_fd_in hfan hd)

theorem y5_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y5Fan V E d :=
  yk_pack_dist hfan hpack (yk_ifd_in hfan hd)

theorem y4_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y4Fan V E d ≤ 3 :=
  (yk_in_std hE (yk_fd_in hfan hd)).2

theorem y5_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y5Fan V E d ≤ 3 :=
  (yk_in_std hE (yk_ifd_in hfan hd)).2

theorem y6_hi_std (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y6Fan d ≤ 3 := (yk_in_std hE hd).2

theorem y8_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y8Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_ifd_in hfan (yk_ifd_in hfan hd))).1

theorem y9_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y9Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_fd_in hfan hd)).1

theorem y4_hi_std2 (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y4Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_fd_in hfan hd)).1

theorem y5_hi_std2 (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y5Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_ifd_in hfan hd)).1

theorem y6_hi_std2 (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y6Fan d ≤ 2 * h0 := (yk_in_std hE hd).1

theorem ys_eq (hfan : FAN 0 V E) {v w : V3} (hvw : (v, w) ∈ dart1OfFan V E) :
    y1Fan (v, w) = ‖v‖ ∧ y2Fan (v, w) = ‖w‖ ∧
      y3Fan V E (v, w) = ‖sigmaFan 0 V E v w‖ ∧
      y4pFan V E (v, w) = dist w (sigmaFan 0 V E v w) ∧
      y5Fan V E (v, w) = dist v (sigmaFan 0 V E v w) ∧
      y6Fan (v, w) = dist v w := by
  have hinv : Function.invFun (fFanPairExt 0 V E) (v, w) = (sigmaFan 0 V E v w, v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w)]; simp only [hvw, ite_true]
  simp only [y1Fan, y2Fan, y3Fan, y4pFan, y5Fan, y6Fan, hinv, dist_comm, and_self]

theorem ys_eq_alt (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y1Fan d = ‖d.1‖ ∧ y2Fan d = ‖d.2‖ ∧
      y3Fan V E d = ‖sigmaFan 0 V E d.1 d.2‖ ∧
      y4pFan V E d = dist d.2 (sigmaFan 0 V E d.1 d.2) ∧
      y5Fan V E d = dist d.1 (sigmaFan 0 V E d.1 d.2) ∧
      y6Fan d = dist d.1 d.2 := by
  obtain ⟨v, w⟩ := d; exact ys_eq hfan hd

theorem y4p_eq_y4 (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    y4pFan V E d = y4Fan V E d := by
  obtain ⟨hdarts, hcard3⟩ := hd
  obtain ⟨v, w⟩ := d
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hdarts
  obtain ⟨-, hfeq, -, -, -, -, -, -⟩ := wk_fan3 hfan hd1 hcard3
  have hp : y4pFan V E (v, w) = dist w (sigmaFan 0 V E v w) := (ys_eq hfan hd1).2.2.2.1
  have hq : y4Fan V E (v, w) = dist w (sigmaFan 0 V E v w) := by
    simp only [y4Fan, fFanPairExt, hd1, ite_true, ← faceMapTl_apply (hfan := hfan) hd1, hfeq]
  rw [hp, hq]

private theorem wk_affGt12_subset_closure_affGt13 {x u v w : V3}
    (hdis12 : Disjoint ({x} : Set V3) ({u, w} : Set V3))
    (hdis13 : Disjoint ({x} : Set V3) ({v, u, w} : Set V3)) :
    affGt ({x} : Set V3) ({u, w} : Set V3) ⊆
      closure (affGt ({x} : Set V3) ({v, u, w} : Set V3)) := by
  intro z hz
  rw [aff_gt_1_2 hdis12] at hz
  obtain ⟨t1, t2, t3, ht2, ht3, hsum, hzeq⟩ := hz
  rw [AFF_GT_1_3 x v u w hdis13, Metric.mem_closure_iff]
  intro ε hε
  let p : V3 := (1 / 4 : ℝ) • x + (1 / 4 : ℝ) • v + (1 / 4 : ℝ) • u + (1 / 4 : ℝ) • w
  let t : ℝ := min (1 / 2) (ε / (2 * (‖z - p‖ + 1)))
  have hN : 0 ≤ ‖z - p‖ := norm_nonneg _
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨(1 - t) • z + t • p, ?_, ?_⟩
  · refine ⟨(1 - t) * t1 + t / 4, t / 4, (1 - t) * t2 + t / 4, (1 - t) * t3 + t / 4,
      by nlinarith, by positivity, by nlinarith, by linear_combination (1 - t) * hsum,
      by rw [hzeq]; dsimp only [p]; module⟩
  · rw [dist_eq_norm, show z - ((1 - t) • z + t • p) = t • (z - p) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have htmin : t ≤ ε / (2 * (‖z - p‖ + 1)) := min_le_right _ _
    have hpos : 0 < 2 * (‖z - p‖ + 1) := by linarith
    have heq : ε / (2 * (‖z - p‖ + 1)) * (‖z - p‖ + 1) = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right htmin hN,
      mul_lt_mul_of_pos_left (show ‖z - p‖ < ‖z - p‖ + 1 by linarith) (div_pos hε hpos)]

theorem AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN
    (x : V3) (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) (e : V3 × V3)
    (hfan : FAN x V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E)
    (hf : f ∈ @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) (he : e ∈ f) :
    affGt ({x} : Set V3) ({e.1, e.2} : Set V3) ⊆
      closure (dartsetLeadsIntoFan x V E f) := by
  set H := hypermapOfFan x V E hfan
  have he_darts : e ∈ (↑H.darts : Set (V3 × V3)) := by
    rw [sUnion_setOfOrbits H.faceMap_permutes]; exact Set.mem_sUnion.mpr ⟨f, hf, he⟩
  have hvw : ({e.1, e.2} : Set V3) ∈ E := by
    have h : e ∈ dart1OfFan V E := (finite_dart1_fan hfan).coe_toFinset ▸ he_darts
    exact h
  have huv : ({sigmaFan x V E e.1 e.2, e.1} : Set V3) ∈ E := by
    rw [Set.pair_comm]
    exact (properties_of_setOfEdge_fan x V E e.1 _ hfan).mpr
      (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan x V E e.1 e.2 hfan).mp hvw))
  have hnc := fan_not_collinear hfan hvw
  have hncσ := fan_not_collinear hfan huv
  have hxe1 : x ≠ e.1 := fun h => hnc (collinear3_of_eq h.symm)
  have hxe2 : x ≠ e.2 := fun h => hnc (collinear3_pair_left h.symm)
  have hxσ : x ≠ sigmaFan x V E e.1 e.2 := fun h => hncσ (collinear3_of_eq h.symm)
  have hdis12 : Disjoint ({x} : Set V3) ({e.1, e.2} : Set V3) := by simp [hxe1, hxe2]
  have hdis13 : Disjoint ({x} : Set V3) ({sigmaFan x V E e.1 e.2, e.1, e.2} : Set V3) := by
    simp [hxσ, hxe1, hxe2]
  calc affGt ({x} : Set V3) ({e.1, e.2} : Set V3)
      ⊆ closure (affGt ({x} : Set V3) ({sigmaFan x V E e.1 e.2, e.1, e.2} : Set V3)) :=
        wk_affGt12_subset_closure_affGt13 hdis12 hdis13
    _ ⊆ closure (dartLeadsInto x V E e.1 e.2) :=
        closure_mono (aff_gt_1_3_subset_dart_leads_into_fan x V E
          (sigmaFan x V E e.1 e.2) e.1 e.2 hfan huv hvw rfl hcard hfan80)
    _ = closure (dartsetLeadsIntoFan x V E f) := by
        rw [DARTSET_LEADS_INTO_FAN hfan hcard hfan80 hf e he]

theorem AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl
    (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) (e : V3 × V3)
    (hfan : FAN 0 V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 0 V E)
    (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet) (he : e ∈ f) :
    affGt ({0} : Set V3) ({e.1, e.2} : Set V3) ⊆
      closure (dartsetLeadsIntoFan 0 V E f) :=
  AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN 0 V E f e hfan hcard hfan80 hf he

/-! ## 3. Face-Orbit Bookkeeping and Restricted-Fan Agreement (`LVDUCXU.hl`) -/

variable {x : V3}

theorem yk2_darts_coe (hfan : FAN x V E) :
    (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) = dart1OfFan V E :=
  (finite_dart1_fan hfan).coe_toFinset

theorem yk2_mem_darts_iff (hfan : FAN x V E) (d : V3 × V3) :
    d ∈ @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan) ↔ d ∈ dart1OfFan V E := by
  rw [← Finset.mem_coe, yk2_darts_coe hfan]

theorem yk2_apply_nodeMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then nFanPair x V E d else d := by
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

theorem yk2_apply_faceMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then fFanPair x V E d else d := by
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

theorem yk2_apply_edgeMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then eFanPair V E d else d := by
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

theorem yk2_mem_dart1_pair_comm {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (d.2, d.1) ∈ dart1OfFan V E := by
  change {d.2, d.1} ∈ E; rw [Set.pair_comm]; exact hd

theorem yk2_edgeMap_involutive (hfan : FAN x V E) :
    @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan)
      * @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan) = 1 := by
  refine Equiv.Perm.ext fun d => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, yk2_apply_edgeMap hfan]
  by_cases hd : d ∈ dart1OfFan V E
  · simp only [hd, ite_true, eFanPair, yk2_mem_dart1_pair_comm hd]
  · simp only [hd, ite_false]

noncomputable def yk2_faceOrbit (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E)
    (b : V3 × V3) : Set (V3 × V3) :=
  orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan x V E hfan)) b

theorem yk2_faceOrbit_closure (hfan : FAN x V E) {b d : V3 × V3}
    (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) d ∈ yk2_faceOrbit x V E hfan b := by
  obtain ⟨n, hn⟩ := hd
  exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hn]⟩

theorem yk2_faceOrbit_symm_closure (hfan : FAN x V E) {b d : V3 × V3}
    (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm d ∈ yk2_faceOrbit x V E hfan b := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ := (hypermapOfFan x V E hfan).faceMap_permutes.exists_pow_eq_inv
  have hjs : (hypermapOfFan x V E hfan).faceMap.symm = (hypermapOfFan x V E hfan).faceMap ^ j := hj
  exact ⟨j + k, by rw [pow_add, Equiv.Perm.mul_apply, hk, hjs]⟩

theorem yk2_faceOrbit_subset_dart1 (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) : yk2_faceOrbit x V E hfan b ⊆ dart1OfFan V E := fun d hd =>
  (yk2_mem_darts_iff hfan d).mp (Finset.mem_coe.mp
    ((hypermapOfFan x V E hfan).face_subset_darts ((yk2_mem_darts_iff hfan b).mpr hb) hd))

theorem yk2_dart_fst_snd_mem_V (hfan : FAN x V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : d.1 ∈ V ∧ d.2 ∈ V :=
  ⟨(FAN_in_setOfEdge x V E d.1 d.2 hfan hd).1, (FAN_in_setOfEdge x V E d.1 d.2 hfan hd).2.1⟩

theorem yk2_face_fst_mem_vPrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    d.1 ∈ vPrime_p2 V (yk2_faceOrbit x V E hfan b) :=
  ⟨(yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb hd)).1, d.2, hd⟩

theorem yk2_face_snd_mem_vPrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    d.2 ∈ vPrime_p2 V (yk2_faceOrbit x V E hfan b) := by
  have hd1 := yk2_faceOrbit_subset_dart1 hfan b hb hd
  have hfc : (hypermapOfFan x V E hfan).faceMap d = (d.2, inverseSigmaFan x V E d.2 d.1) := by
    rw [yk2_apply_faceMap hfan d]; simp only [hd1, ite_true]; rfl
  exact ⟨(yk2_dart_fst_snd_mem_V hfan hd1).2, inverseSigmaFan x V E d.2 d.1,
    hfc ▸ yk2_faceOrbit_closure hfan hd⟩

theorem yk2_face_dart_mem_ePrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    ({d.1, d.2} : Set V3) ∈ ePrime_p2 E (yk2_faceOrbit x V E hfan b) :=
  ⟨d.1, d.2, rfl, yk2_faceOrbit_subset_dart1 hfan b hb hd, hd⟩

theorem yk2_FAN_vPrime_ePrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    FAN x (vPrime_p2 V f) (ePrime_p2 E f) := by
  subst hf
  have htr : ∀ {e}, e ∈ ePrime_p2 E (yk2_faceOrbit x V E hfan b) ∪
      {s | ∃ v ∈ vPrime_p2 V (yk2_faceOrbit x V E hfan b), s = {v}} →
      e ∈ E ∪ {s | ∃ v ∈ V, s = {v}} := by
    rintro e (⟨v, w, rfl, hEe, -⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl hEe
    · exact Or.inr ⟨v, hv.1, rfl⟩
  refine ⟨?_, ?_,
    ⟨hfan.2.2.1.1.subset fun _ hv => hv.1,
      Set.ne_empty_iff_nonempty.mpr ⟨b.1, yk2_face_fst_mem_vPrime hfan b hb (mem_orbitMap_self _ _)⟩⟩,
    fun h0 => hfan.2.2.2.1 h0.1, ?_,
    fun e1 he1 e2 he2 => hfan.2.2.2.2.2 e1 (htr he1) e2 (htr he2)⟩
  · rintro _ ⟨_, ⟨v, w, rfl, -, hvwf⟩, rfl | rfl⟩
    · exact yk2_face_fst_mem_vPrime hfan b hb hvwf
    · exact yk2_face_snd_mem_vPrime hfan b hb hvwf
  · rintro _ ⟨v, w, rfl, hEe, -⟩; exact hfan.2.1 {v, w} hEe
  · rintro _ ⟨v, w, rfl, hEe, -⟩; exact hfan.2.2.2.2.1 {v, w} hEe

theorem yk2_setOfEdge_ePrime_eq (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (v : V3) :
    setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      = {u | u ∈ V ∧ ((v, u) ∈ f ∨ (u, v) ∈ f)} := by
  subst hf; ext u; constructor
  · rintro ⟨⟨a, c, heq, -, hac⟩, hvp⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hvp.1, Or.inl hac⟩
    · exact ⟨hvp.1, Or.inr hac⟩
  · rintro ⟨-, hd | hd⟩
    · exact ⟨⟨v, u, rfl, yk2_faceOrbit_subset_dart1 hfan b hb hd, hd⟩,
        yk2_face_snd_mem_vPrime hfan b hb hd⟩
    · exact ⟨⟨u, v, Set.pair_comm v u, yk2_faceOrbit_subset_dart1 hfan b hb hd, hd⟩,
        yk2_face_fst_mem_vPrime hfan b hb hd⟩

theorem yk2_orbit_subset_of_closed {α : Type*} [DecidableEq α]
    {fc' : Equiv.Perm α} {f : Set α} {b : α} (hb : b ∈ f)
    (hclosed : ∀ d ∈ f, fc' d ∈ f) : ∀ n : ℕ, (fc' ^ n) b ∈ f := by
  intro n; induction n with
  | zero => simpa using hb
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hclosed _ ih

theorem yk2_dart1_ePrime_eq_union_swap (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
      = f ∪ (fun d => (d.2, d.1)) '' f := by
  subst hf; ext ⟨p, q⟩; constructor
  · rintro ⟨a, c, heq, -, hac⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hac
    · exact Or.inr ⟨(q, p), hac, rfl⟩
  · rintro (hd | ⟨⟨a, c⟩, hac, heq⟩)
    · exact ⟨p, q, rfl, yk2_faceOrbit_subset_dart1 hfan b hb hd, hd⟩
    · rcases Prod.mk.injEq .. |>.mp heq with ⟨rfl, rfl⟩
      exact ⟨a, c, Set.pair_comm c a, yk2_faceOrbit_subset_dart1 hfan b hb hac, hac⟩

theorem yk7_finite_surjOf_inj {f : V3 → V3} {S : Set V3} (hfin : S.Finite)
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) :
    ∀ b ∈ S, ∃ a ∈ S, f a = b := by
  have heq : f '' S = S := Set.eq_of_subset_of_ncard_le
    (by rintro _ ⟨a, ha, rfl⟩; exact hmaps a ha)
    (by rw [Set.InjOn.ncard_image fun a ha b hb h => hinj a ha b hb h]) hfin
  intro b hb; have hb' : b ∈ f '' S := heq.symm ▸ hb; exact hb'

theorem yk7_invFun_eq_of_apply {f : V3 → V3} {S : Set V3}
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hout : ∀ a ∉ S, f a = a) {x y : V3} (hx : x ∈ S) (hy : y ∈ S)
    (hfx : f x = y) : Function.invFun f y = x := by
  have _ := hmaps
  have hfx' : f (Function.invFun f y) = y := Function.invFun_eq ⟨x, hfx⟩
  have hmem : Function.invFun f y ∈ S := by
    by_contra hcon; rw [hout _ hcon] at hfx'; exact hcon (hfx'.symm ▸ hy)
  exact hinj _ hmem x hx (hfx'.trans hfx.symm)

private theorem yk7_sigma_agree {V' : Set V3} {E' : Set (Set V3)} {w u : V3}
    (hfan : FAN x V E) (hfan' : FAN x V' E')
    (hsub : setOfEdge w V' E' ⊆ setOfEdge w V E)
    (hu : u ∈ setOfEdge w V' E')
    (hσ : sigmaFan x V E w u ∈ setOfEdge w V' E') :
    sigmaFan x V E w u = sigmaFan x V' E' w u := by
  by_cases hSfull : setOfEdge w V E = {u}
  · have hSrst : setOfEdge w V' E' = {u} :=
      Set.Subset.antisymm (hSfull ▸ hsub) (Set.singleton_subset_iff.mpr hu)
    simp only [sigmaFan, hSfull, hSrst, ite_true]
  · obtain ⟨hσS, hσne, hσmin⟩ := SIGMA_FAN hSfull hfan (hsub hu)
    have hSrst : setOfEdge w V' E' ≠ {u} := fun h => hσne (Set.mem_singleton_iff.mp (h ▸ hσ))
    obtain ⟨hσS', hσne', hσmin'⟩ := SIGMA_FAN hSrst hfan' hu
    exact unique_azim_point_fan hfan
      ((properties_of_setOfEdge_fan x V E w u hfan).mpr (hsub hu))
      ((properties_of_setOfEdge_fan x V E w _ hfan).mpr hσS)
      ((properties_of_setOfEdge_fan x V E w _ hfan).mpr (hsub hσS'))
      (le_antisymm (hσmin _ (hsub hσS') hσne') (hσmin' _ hσ hσne))

theorem yk7_FF_eq_faceOrbit (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f)
          (yk2_FAN_vPrime_ePrime hfan b hb f hf))) b = f := by
  set hfan' := yk2_FAN_vPrime_ePrime hfan b hb f hf
  set fc := (hypermapOfFan x V E hfan).faceMap
  set fc' := (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan').faceMap
  have hagree : ∀ d ∈ f, fc' d = fc d := by
    rintro ⟨a, c⟩ hd
    have hd1 : (a, c) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
    have hH : fc (a, c) = (c, inverseSigmaFan x V E c a) := by
      rw [yk2_apply_faceMap hfan]; simp only [hd1, ite_true]; rfl
    have hct : (c, inverseSigmaFan x V E c a) ∈ f :=
      hH ▸ hf.symm ▸ yk2_faceOrbit_closure hfan (hf ▸ hd)
    have hct1 : (c, inverseSigmaFan x V E c a) ∈ dart1OfFan V E :=
      yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hct)
    have htSfull : inverseSigmaFan x V E c a ∈ setOfEdge c V E :=
      (properties_of_setOfEdge_fan x V E c _ hfan).mp hct1
    have hsoe_eq := yk2_setOfEdge_ePrime_eq hfan b hb f hf c
    have htSrst : inverseSigmaFan x V E c a ∈ setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) :=
      hsoe_eq.symm ▸ ⟨(yk2_dart_fst_snd_mem_V hfan hct1).2, Or.inl hct⟩
    have haSfull : a ∈ setOfEdge c V E :=
      (properties_of_setOfEdge_fan x V E c a hfan).mp (Set.pair_comm a c ▸ hd1)
    have haSrst : a ∈ setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) :=
      hsoe_eq.symm ▸ ⟨(yk2_dart_fst_snd_mem_V hfan hd1).1, Or.inr hd⟩
    have hpermF := permutes_sigma_fan hfan htSfull
    obtain ⟨s, -, hsf⟩ := yk7_finite_surjOf_inj (remark_finite_fan1 c V E hfan.2.2.1.1)
      hpermF.1 hpermF.2.1 a haSfull
    have hFt : sigmaFan x V E c (inverseSigmaFan x V E c a) = a := by
      have h : extensionSigmaFan x V E c (inverseSigmaFan x V E c a) = a :=
        Function.invFun_eq ⟨s, hsf⟩
      simpa only [extensionSigmaFan, htSfull, not_true_eq_false, ite_false] using h
    have hsub : setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) ⊆ setOfEdge c V E := by
      intro u hu; rw [hsoe_eq] at hu
      rcases hu.2 with h1 | h1
      · exact (properties_of_setOfEdge_fan x V E c u hfan).mp
          (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ h1))
      · exact (properties_of_setOfEdge_fan x V E c u hfan).mp
          (Set.pair_comm u c ▸ yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ h1))
    have hσagree := yk7_sigma_agree hfan hfan' hsub htSrst (hFt.symm ▸ haSrst)
    have hpermR := permutes_sigma_fan hfan' htSrst
    have ht' : inverseSigmaFan x V E c a = inverseSigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) c a :=
      (yk7_invFun_eq_of_apply hpermR.1 hpermR.2.1 hpermR.2.2 htSrst haSrst (by
        simp only [extensionSigmaFan, htSrst, not_true_eq_false, ite_false, ← hσagree, hFt])).symm
    have hd1' : (a, c) ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
      hf.symm ▸ yk2_face_dart_mem_ePrime hfan b hb (hf ▸ hd)
    have hfinal : fc' (a, c) = (c, inverseSigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) c a) := by
      rw [yk2_apply_faceMap hfan']; simp only [hd1', ite_true]; rfl
    rw [hfinal, hH, ht']
  have hpow : ∀ n, (fc' ^ n) b = (fc ^ n) b := fun n => by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact hagree _ (hf.symm ▸ pow_apply_mem_orbitMap fc m b)
  ext y; constructor
  · rintro ⟨n, rfl⟩; rw [hpow n]; exact hf.symm ▸ pow_apply_mem_orbitMap fc n b
  · intro hy; obtain ⟨n, rfl⟩ := hf ▸ hy; exact ⟨n, hpow n⟩

end Kepler.Text.TameLp
