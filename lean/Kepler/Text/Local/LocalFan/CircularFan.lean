module

public import Kepler.Text.Local.LocalFan.AffineIntersection

@[expose] public section

/-!
# Circular and Convex Local Fans (`local_lemmas.hl` Part 5, `KCHMAMG`, `PGSQVBL`)

Port of the circular-fan and convex-wedge theorems from Flyspeck
`local/local_lemmas.hl`:
* `DETER_RHO_NODE`, `CARD_RECUSIVE_EQ`, `LOOP_SET_DETER_FIRTS_ELMS`.
* `KCHMAMG`, `AZIM_PI_WEDGE_GE_CROSS_DOT`, `CONVEX_WEDGE_LE_PI`, `PGSQVBL`.
* `INTERIOR_ANGLE1_POS`, `IN_CONV_LINE_SEPERATABLE`, and `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-- HOL `DETER_RHO_NODE` (local_lemmas.hl:3093): the rho-node is determined by the dart. -/
theorem DETER_RHO_NODE (h : localFan_p2 V E FF) {v w : V3} (hw : (v, w) ∈ FF) :
    rhoNode1_p2 FF v = w :=
  epsilonFixed hw fun _ hy => (congrArg Prod.snd ((WRGCVDR_BIJ h).2.1 hw hy rfl)).symm

/-- HOL `CARD_RECUSIVE_EQ` (local_lemmas.hl:3101). -/
theorem CARD_RECUSIVE_EQ {α : Type*} (f : α → α) (x : α) {k : ℕ} (hk : 0 < k) :
    ({f^[n] x | n < k} : Set α).ncard = k ↔
      ({f^[n] x | n < k - 1} : Set α).ncard = k - 1 ∧
        ∀ i : ℕ, i < k - 1 → f^[i] x ≠ f^[k - 1] x := by
  have hsplit : ({f^[n] x | n < k} : Set α) =
      insert (f^[k - 1] x) ({f^[n] x | n < k - 1} : Set α) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rcases Nat.lt_or_ge n (k - 1) with h | h
      · exact Or.inr ⟨n, h, rfl⟩
      · exact Or.inl (by rw [show n = k - 1 by omega])
    · rintro (rfl | ⟨n, hn, rfl⟩)
      · exact ⟨k - 1, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
  have hfin2 : ({f^[n] x | n < k - 1} : Set α).Finite := FINTE_OF_N_FIRST_ELMS2 f x (k - 1)
  have hbound : ({f^[n] x | n < k - 1} : Set α).ncard ≤ k - 1 := by
    change ((fun n : ℕ => f^[n] x) '' Set.Iio (k - 1)).ncard ≤ k - 1
    exact (Set.ncard_image_le (s := Set.Iio (k - 1))).trans (Set.ncard_Iio_nat (k - 1)).le
  constructor
  · intro hcard
    have hnew : f^[k - 1] x ∉ ({f^[n] x | n < k - 1} : Set α) := fun hmem => by
      rw [hsplit, Set.insert_eq_of_mem hmem] at hcard; omega
    rw [hsplit, Set.ncard_insert_of_notMem hnew hfin2] at hcard
    exact ⟨by omega, fun i hi hc => hnew ⟨i, hi, hc⟩⟩
  · rintro ⟨hsmall, hnew⟩
    have hnew2 : f^[k - 1] x ∉ ({f^[n] x | n < k - 1} : Set α) := fun ⟨i, hi, hc⟩ => hnew i hi hc
    rw [hsplit, Set.ncard_insert_of_notMem hnew2 hfin2]; omega

/-- HOL `LE_CARDV_IMP_CARD_DETERED` (local_lemmas.hl:3129). -/
theorem LE_CARDV_IMP_CARD_DETERED {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ v ∈ V, orbitF_p2 f v = V) {v : α} (hv : v ∈ V) :
    ∀ l : ℕ, l ≤ V.ncard → ({f^[n] v | n < l} : Set α).ncard = l := by
  obtain ⟨p, -, -, hdis, -, hcard⟩ := la5_orbit_cycle horb hv
  intro l hl; rw [hcard] at hl
  have hInj : Set.InjOn (fun n : ℕ => f^[n] v) (Set.Iio l) := fun i hi j hj hc => by
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hc (hdis i j h (by have := Set.mem_Iio.mp hj; omega))
    · exact h
    · exact absurd hc.symm (hdis j i h (by have := Set.mem_Iio.mp hi; omega))
  change ((fun n : ℕ => f^[n] v) '' Set.Iio l).ncard = l
  rw [Set.InjOn.ncard_image hInj, Set.ncard_Iio_nat]

/-- HOL `LEMMA_SUBSET_ORBIT_MAP` (local_lemmas.hl:3149). -/
theorem LEMMA_SUBSET_ORBIT_MAP {α : Type*} (p : α → α) (x : α) (n : ℕ) :
    {p^[i] x | i ≤ n} ⊆ orbitF_p2 p x :=
  fun _ ⟨i, _, hi⟩ => ⟨i, hi⟩

/-- HOL `LEMMA_SUBSET_ORBIT_MAP_LT` (local_lemmas.hl:3153). -/
theorem LEMMA_SUBSET_ORBIT_MAP_LT {α : Type*} (p : α → α) (x : α) (n : ℕ) :
    {p^[i] x | i < n} ⊆ orbitF_p2 p x :=
  fun _ ⟨i, _, hi⟩ => ⟨i, hi⟩

/-- HOL `LOOP_SET_DETER_FIRTS_ELMS` (local_lemmas.hl:3161). -/
theorem LOOP_SET_DETER_FIRTS_ELMS {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ v ∈ V, orbitF_p2 f v = V) (v : α) (hv : v ∈ V) :
    {f^[n] v | n < V.ncard} = V := by
  obtain ⟨p, -, -, -, hset, hcard⟩ := la5_orbit_cycle horb hv
  rwa [hcard]

/-- HOL `lemma_in_orbit_iter` (local_lemmas.hl:3186). -/
theorem lemma_in_orbit_iter {α : Type*} (p : α → α) (x : α) (i : ℕ) :
    p^[i] x ∈ orbitF_p2 p x :=
  ⟨i, rfl⟩

/-- HOL `SIN_SUB_PERIODIC` (local_lemmas.hl:3191). -/
theorem SIN_SUB_PERIODIC (x : ℝ) : Real.sin x = -Real.sin (x - Real.pi) := by
  rw [Real.sin_sub]; simp

/-- HOL `WHEN_A_B_POS_ARCV_STABLE` (Trigonometry2, trig2.hl:2665). -/
theorem WHEN_A_B_POS_ARCV_STABLE {a b : ℝ} {x y : V3} (ha : 0 < a) (hb : 0 < b) :
    arcV 0 x y = arcV 0 (a • x) (b • y) := by
  have dl : ∀ (t : ℝ) (p q : V3), (t • p).ofLp ⬝ᵥ q.ofLp = t * (p.ofLp ⬝ᵥ q.ofLp) :=
    fun t p q => smul_dotProduct t p.ofLp q.ofLp
  have dr : ∀ (p : V3) (t : ℝ) (q : V3), p.ofLp ⬝ᵥ (t • q).ofLp = t * (p.ofLp ⬝ᵥ q.ofLp) :=
    fun p t q => by rw [show (t • q).ofLp = t • q.ofLp from rfl, dotProduct_smul, smul_eq_mul]
  rw [arcV, arcV]
  have coez : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl
  simp only [coez, sub_zero, dist_eq_norm, dl, dr, norm_smul,
    Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
  field_simp

private theorem la5_dihv_eq_arcv {Ex x y : V3}
    (hxe : x ⬝ᵥ Ex = 0) (hye : y ⬝ᵥ Ex = 0)
    (hE : 0 < ((Ex : V3) : Fin 3 → ℝ) ⬝ᵥ ((Ex : V3) : Fin 3 → ℝ)) :
    dihV 0 Ex x y = arcV 0 x y := by
  unfold dihV; simp only [sub_zero, hxe, hye, zero_smul, sub_zero]
  exact (WHEN_A_B_POS_ARCV_STABLE hE hE).symm

private theorem la5_interior_angle_pi {u v w z : V3}
    (h : convexLocalFan_p2 V E FF)
    (hdis : Disjoint ({0} : Set V3) ({v, w} : Set V3)) (h0u : (0 : V3) ≠ u)
    (hne : ¬ (affGt ({0} : Set V3) ({v, w} : Set V3) ∩ affLt ({0} : Set V3) ({u} : Set V3) = ∅))
    (hcol : ¬ Collinear ℝ ({0, v, w} : Set V3)) (hsubV : ({u, v, w} : Set V3) ⊆ V)
    (hzV : z ∈ V) (hz0 : z ≠ 0)
    (hzP : z ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3))
    (hzline : z ∈ (affineSpan ℝ ({0, v, w} : Set V3) : Set V3)) :
    interiorAngle1_p2 0 FF z = Real.pi := by
  obtain ⟨x', hx'⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hset3 : ({0, v, w} : Set V3) = ({v, w, 0} : Set V3) := by ext; simp; tauto
  have hsubP : ({u, v, w} : Set V3) ⊆ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := by
    rintro t (rfl | rfl | rfl)
    · exact hset3 ▸ IN_AFF_HULL_3 (x := (0 : V3)) hx'
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
  obtain ⟨a, b, t, hsubab, htmem, haint⟩ :=
    EXISTS_INTERSECTION_PROPERPLY (x := (0 : V3)) (z := z) hz0 hdis h0u hne hzline hcol
  have hnotb : b ∉ (affineSpan ℝ ({0, z} : Set V3) : Set V3) := fun hbm =>
    haint ((AFF2_ITR_CONV0_IMP_SAME_ENDS (x := (0 : V3)) (y := z) htmem).2 hbm)
  have hdisOZ : (({a, b} : Set V3) ∩ (affineSpan ℝ ({0, z} : Set V3) : Set V3)) = ∅ := by
    ext t2; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl); exacts [haint, hnotb]
  have hneOZ : ¬ (((affineSpan ℝ ({z, 0} : Set V3) : Set V3) ∩ conv0_p2 ({b, a} : Set V3)) = ∅) :=
    Set.ne_empty_iff_nonempty.mpr ⟨t, Set.pair_comm z 0 ▸ htmem.1, Set.pair_comm b a ▸ htmem.2⟩
  have hsubax : ({a, z, b} : Set V3) ⊆ V := by
    rintro t2 (rfl | rfl | rfl)
    exacts [hsubV (hsubab (by simp)), hzV, hsubV (hsubab (by simp))]
  have hsub2 : ({0, a, z, b} : Set V3) ⊆ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := by
    rintro t2 (rfl | rfl | rfl | rfl)
    exacts [subset_affineSpan ℝ _ (by simp), hsubP (hsubab (by simp)), hzP,
      hsubP (hsubab (by simp))]
  exact (OZQVSFF (u := a) (v := z) (w := b) (P := affineSpan ℝ ({v, w, 0} : Set V3))
    h hsubax ⟨0, v, w, hcol, by rw [hset3]⟩ hsub2 hdisOZ hneOZ).1

/-- HOL `KCHMAMG` (local_lemmas.hl:3197): the circular-fan characterization. -/
theorem KCHMAMG (h : convexLocalFan_p2 V E FF) (hc : circular_p2 V E) :
    (∀ v ∈ V, interiorAngle1_p2 0 FF v = Real.pi) ∧
      (∃ A : Set V3, plane_p2 A ∧ (0 : V3) ∈ A ∧ V ⊆ A ∧
        (∃ e : V3, (∀ x ∈ A, e ⬝ᵥ x = 0) ∧
          cyclicSet_p3 V 0 e ∧
          (∀ v ∈ V, azimCycle_p2 V 0 e v = rhoNode1_p2 FF v ∧
            azim 0 e v (rhoNode1_p2 FF v) = dihV 0 e v (rhoNode1_p2 FF v) ∧
            azim 0 e v (rhoNode1_p2 FF v) = arcV 0 v (rhoNode1_p2 FF v) ∧
            azim 0 e v (rhoNode1_p2 FF v) < Real.pi))) := by
  obtain ⟨v₀, w₀, u₀, hE₀, hu₀V, hne₀⟩ := hc
  have main : ∀ p q : V3, (p, q) ∈ FF →
      ¬ (affGt ({0} : Set V3) ({p, q} : Set V3) ∩ affLt ({0} : Set V3) ({u₀} : Set V3) = ∅) →
      (∀ z ∈ V, interiorAngle1_p2 0 FF z = Real.pi) ∧
      (∃ A : Set V3, plane_p2 A ∧ (0 : V3) ∈ A ∧ V ⊆ A ∧
        (∃ e : V3, (∀ x ∈ A, e ⬝ᵥ x = 0) ∧
          cyclicSet_p3 V 0 e ∧
          (∀ z ∈ V, azimCycle_p2 V 0 e z = rhoNode1_p2 FF z ∧
            azim 0 e z (rhoNode1_p2 FF z) = dihV 0 e z (rhoNode1_p2 FF z) ∧
            azim 0 e z (rhoNode1_p2 FF z) = arcV 0 z (rhoNode1_p2 FF z) ∧
            azim 0 e z (rhoNode1_p2 FF z) < Real.pi))) := by
    intro p q hFF hne'
    obtain ⟨hVsubA, hnc⟩ := LOFA_V_SUBSET_AFF_HULL hFF h hu₀V hne'
    have hlo := h.1
    have hp : p ∈ V := (WRGCVDR_BIJ hlo).1 hFF
    have hrq : rhoNode1_p2 FF p = q := DETER_RHO_NODE hlo hFF
    have hq : q ∈ V := hrq ▸ LOCAL_FAN_ORBIT_MAP_VITER hlo hp 1
    have h0V : (0 : V3) ∉ V := (la5_FAN_of_localFan hlo).2.2.2.1
    have hset3 : ({0, p, q} : Set V3) = ({p, q, 0} : Set V3) := by ext; simp; tauto
    have h0mem : (0 : V3) ∈ (affineSpan ℝ ({p, q, 0} : Set V3) : Set V3) :=
      subset_affineSpan ℝ _ (by simp)
    have hdis0 : Disjoint ({0} : Set V3) ({p, q} : Set V3) := by
      rw [Set.disjoint_left]; rintro _ rfl (rfl | rfl); exacts [h0V hp, h0V hq]
    have hsubV0 : ({u₀, p, q} : Set V3) ⊆ V := by
      rintro _ (rfl | rfl | rfl); exacts [hu₀V, hp, hq]
    have hang : ∀ z ∈ V, interiorAngle1_p2 0 FF z = Real.pi := fun z hzV =>
      la5_interior_angle_pi h hdis0 (fun hc => h0V (hc ▸ hu₀V)) hne' hnc hsubV0 hzV
        (fun hc => h0V (hc ▸ hzV)) (hVsubA hzV) (hset3 ▸ hVsubA hzV)
    let e : V3 := WithLp.toLp 2 (crossProduct (p : Fin 3 → ℝ) ((rhoNode1_p2 FF p : V3) : Fin 3 → ℝ))
    have hecoe : (e : Fin 3 → ℝ) = crossProduct (p : Fin 3 → ℝ) (q : Fin 3 → ℝ) := by
      show crossProduct _ _ = _; rw [hrq]
    have hne0 : e ≠ 0 := fun hc => hnc (COLLINEAR_CROSS_0.mpr (by
      have : (WithLp.toLp 2 (crossProduct (p : Fin 3 → ℝ) (q : Fin 3 → ℝ)) : V3) = 0 := by
        simpa [e, hrq] using hc
      simpa [sub_zero] using this))
    have h2e : 0 < (e : Fin 3 → ℝ) ⬝ᵥ (e : Fin 3 → ℝ) := by
      rw [← inner_eq_dot, real_inner_self_eq_norm_sq]
      exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne0)
    have hdotA : ∀ x ∈ (affineSpan ℝ ({p, q, 0} : Set V3) : Set V3), e ⬝ᵥ x = 0 := by
      intro x hx
      obtain ⟨β, γ, hxβγ⟩ := la5_span3_extract (x := (0 : V3)) (v := p) (w := q) (hset3 ▸ hx)
      have hx' : x = β • p + γ • q := by simpa [sub_zero] using hxβγ
      show (e : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) = 0
      rw [hecoe, hx']
      show (crossProduct (p : Fin 3 → ℝ) (q : Fin 3 → ℝ)) ⬝ᵥ
        (β • (p : Fin 3 → ℝ) + γ • (q : Fin 3 → ℝ)) = 0
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
        (dotProduct_comm _ _).trans (dot_self_cross p q),
        (dotProduct_comm _ _).trans (dot_cross_self p q)]
      ring
    have hVset : {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} = V :=
      LOOP_SET_DETER_FIRTS_ELMS (fun y hy => LOCAL_FAN_ORBIT_MAP_V hlo hy) p hp
    have hU : {(rhoNode1_p2 FF)^[n0] p | n0 ≤ V.ncard} = V := by
      have hins : {(rhoNode1_p2 FF)^[n0] p | n0 ≤ V.ncard} =
          insert ((rhoNode1_p2 FF)^[V.ncard] p) {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨n, hn, rfl⟩
          rcases Nat.lt_or_eq_of_le hn with hlt | rfl
          · exact Or.inr ⟨n, hlt, rfl⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨n, hn, rfl⟩); exacts [⟨V.ncard, le_rfl, rfl⟩, ⟨n, hn.le, rfl⟩]
      rw [hins, hVset, Set.insert_eq_of_mem (LOCAL_FAN_ORBIT_MAP_VITER hlo hp _)]
    obtain ⟨hcyc, hpos, hcycaz, -⟩ := KOMWBWC (v := p) (l := V.ncard) (U := V)
      (P := affineSpan ℝ ({p, q, 0} : Set V3)) (e := e) (ls := q) hlo hp hU
      ⟨0, p, q, hnc, by rw [← hset3]⟩ h0mem hVsubA rfl
    refine ⟨hang, affineSpan ℝ ({p, q, 0} : Set V3), ⟨0, p, q, hnc, by rw [← hset3]⟩,
      h0mem, hVsubA, e, hdotA, hcyc, fun z hzV => ?_⟩
    have hncE : ∀ y ∈ V, ¬ Collinear3 0 e y := fun y hy hc2 =>
      CYCLIC_SET_IMP_NOT_COLLINEAR hcyc y hy ((la5_collinear3_rotate (a := y) (b := 0) (c := e)).mpr hc2)
    obtain ⟨n, hn, hzn⟩ : z ∈ {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} := hVset.symm ▸ hzV
    have hrz : rhoNode1_p2 FF z = (rhoNode1_p2 FF)^[n + 1] p := by
      rw [Function.iterate_succ_apply', ← hzn]
    have hmix : 0 < (WithLp.toLp 2 (crossProduct (e : Fin 3 → ℝ) (z : Fin 3 → ℝ)) : V3) ⬝ᵥ
        (rhoNode1_p2 FF z : V3) := by
      show crossProduct (e : Fin 3 → ℝ) (z : Fin 3 → ℝ) ⬝ᵥ (rhoNode1_p2 FF z : Fin 3 → ℝ) > 0
      rw [la5_dot_cross_cyclic, dotProduct_comm, hrz, ← hzn]
      exact hpos n hn
    have hznextV := LOFA_IN_V_SO_DO_RHO_NODE_V hlo hzV
    have hpair := MIXED_PROD_POS_IMP_RANGE_AZIM (hncE z hzV) (hncE _ hznextV) hmix
    have hdih := azim_dihv_same (hncE z hzV) (hncE _ hznextV) hpair.2
    refine ⟨hcycaz z n hzn.symm hn, hdih, ?_, hpair.2⟩
    rw [hdih]
    exact la5_dihv_eq_arcv ((dotProduct_comm _ _).trans (hdotA z (hVsubA hzV)))
      ((dotProduct_comm _ _).trans (hdotA _ (hVsubA hznextV))) h2e
  rcases LOFA_IN_E_IMP_IN_FF h.1 hE₀ with hF | hF
  · exact main v₀ w₀ hF hne₀
  · exact main w₀ v₀ hF (Set.pair_comm w₀ v₀ ▸ hne₀)

/-- HOL `AZIM_PI_WEDGE_GE_SIN` (local_lemmas.hl:3672). -/
theorem AZIM_PI_WEDGE_GE_SIN {u v w ww : V3} (h : azim u v w ww = Real.pi) :
    wedgeGe_p2 u v w ww = {x : V3 | 0 ≤ Real.sin (azim u v w x)} := by
  ext z; simp only [wedgeGe_p2, Set.mem_ofPred_eq, h]
  refine ⟨fun ⟨h1, h2⟩ => Real.sin_nonneg_of_nonneg_of_le_pi h1 h2, fun hsin => ⟨azim_nonneg _ _ _ _, ?_⟩⟩
  by_contra hcon
  exact absurd hsin (not_le.mpr (PI_TO_TWO_PI_NEG_SIN _ (not_le.mp hcon) (azim_lt_two_pi u v w z)))

private theorem la5_collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases ha : a = x
  · subst ha; rw [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (sub_ne_zero.mpr ha)]; simp only [sub_zero]

/-- HOL `AZIM_PI_WEDGE_GE_CROSS_DOT` (local_lemmas.hl:3702). -/
theorem AZIM_PI_WEDGE_GE_CROSS_DOT {u v w ww : V3} (h : azim u v w ww = Real.pi) :
    wedgeGe_p2 u v w ww = {x : V3 |
      0 ≤ ((WithLp.toLp 2 (crossProduct ((v - u : V3) : Fin 3 → ℝ)
        ((w - u : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (x - u))} := by
  have hnc : ¬ Collinear3 u v w := fun hc => by
    rw [azim, ite_eq_left_iff.mpr fun h' => absurd (Or.inl hc) h'] at h
    exact Real.pi_ne_zero h.symm
  have huv : u ≠ v := fun hc => hnc (hc ▸ collinear3_of_eq rfl)
  let N : V3 := WithLp.toLp 2 (crossProduct ((v - u : V3) : Fin 3 → ℝ) ((w - u : V3) : Fin 3 → ℝ))
  rw [AZIM_PI_WEDGE_GE_SIN h]
  ext x; simp only [Set.mem_ofPred_eq]
  by_cases hcol : Collinear3 u v x
  · obtain ⟨s, hs⟩ := (collinear3_iff_smul huv.symm).mp hcol
    have haz : azim u v w x = 0 := by simp [azim, hcol]
    have hdot : N ⬝ᵥ (x - u) = 0 := by
      show crossProduct ((v - u : V3) : Fin 3 → ℝ) ((w - u : V3) : Fin 3 → ℝ) ⬝ᵥ
        ((x - u : V3) : Fin 3 → ℝ) = 0
      rw [congrArg WithLp.ofLp hs]
      show _ ⬝ᵥ (s • ((v - u : V3) : Fin 3 → ℝ)) = 0
      rw [dotProduct_smul, smul_eq_mul, (dotProduct_comm _ _).trans (dot_self_cross _ _), mul_zero]
    rw [haz, Real.sin_zero, hdot]
  · obtain ⟨t, ht, hsin⟩ := JBDNJJB (u := v - u) (v := w - u) (w := x - u)
      (fun hc => hnc (la5_collinear3_zero_sub.mpr hc))
      (fun hc => hcol (la5_collinear3_zero_sub.mpr hc))
    rw [azim_sub_self, hsin]
    exact ⟨fun hs => le_of_not_gt fun hc => absurd hs (not_le.mpr (mul_neg_of_pos_of_neg ht hc)),
      mul_nonneg ht.le⟩

private theorem la5_convex_halfspace_dot (n u : V3) :
    Convex ℝ {x : V3 | 0 ≤ (n ⬝ᵥ (x - u))} := by
  have hlin : IsLinearMap ℝ (fun x : V3 => (n : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ)) :=
    ⟨fun x y => dotProduct_add _ _ _, fun c x => dotProduct_smul c _ _⟩
  have h := convex_halfSpace_ge hlin ((n : Fin 3 → ℝ) ⬝ᵥ (u : Fin 3 → ℝ))
  rwa [show {w : V3 | (n : Fin 3 → ℝ) ⬝ᵥ (u : Fin 3 → ℝ) ≤ (n : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ)} =
      {x : V3 | 0 ≤ (n ⬝ᵥ (x - u))} by
    ext x; simp only [Set.mem_ofPred_eq]
    change _ ≤ _ ↔ 0 ≤ (n : Fin 3 → ℝ) ⬝ᵥ ((x : Fin 3 → ℝ) - (u : Fin 3 → ℝ))
    rw [dotProduct_sub, sub_nonneg]] at h

/-- HOL `AZIM_PI_CONVEX_WEDGE` (local_lemmas.hl:3717). -/
theorem AZIM_PI_CONVEX_WEDGE {u v w ww : V3} (h : azim u v w ww = Real.pi) :
    Convex ℝ (wedgeGe_p2 u v w ww) := by
  rw [AZIM_PI_WEDGE_GE_CROSS_DOT h]
  exact la5_convex_halfspace_dot _ u

private theorem la5_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
    Convex ℝ (affGe s t) := by
  intro x hx y hy a b ha hb hab
  simp only [affGe, Affsign, Set.mem_ofPred_eq] at hx hy
  obtain ⟨f1, _, hx1, hx2, hx3⟩ := hx
  obtain ⟨f2, _, hy1, hy2, hy3⟩ := hy
  refine ⟨fun p => a * f1 p + b * f2 p, hfin, ?_,
    fun p hp => add_nonneg (mul_nonneg ha (hx2 p hp)) (mul_nonneg hb (hy2 p hp)), ?_⟩
  · simp_rw [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hx1, hy1]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx3, hy3]; linarith

/-- HOL `CONVEX_WEDGE_LE_PI` (local_lemmas.hl:3735). -/
theorem CONVEX_WEDGE_LE_PI {v0 v1 w1 w2 : V3} (h : azim v0 v1 w1 w2 ≤ Real.pi)
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
    (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3)) :
    Convex ℝ (wedgeGe_p2 v0 v1 w1 w2) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [WEDGE_GE_EQ_AFF_GE hlt hw1 hw2]; exact la5_convex_affGe (by simp)
  · exact AZIM_PI_CONVEX_WEDGE heq

/-- HOL `wedge_in_fan_ge2` (local_lemmas.hl:3749). -/
theorem wedge_in_fan_ge2 (x : V3 × V3) (E : Set (Set V3)) :
    wedgeInFanGe_p2 x E =
      if 1 < (EE_p2 x.1 E).ncard then
        wedgeGe_p2 0 x.1 x.2 (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2)
      else {_y : V3 | True} := by
  unfold wedgeInFanGe_p2; split_ifs <;> rfl

/-- HOL `azim_in_fan2` (local_lemmas.hl:3760). -/
theorem azim_in_fan2 (x : V3 × V3) (E : Set (Set V3)) :
    azimInFan_p2 x E =
      if 1 < (EE_p2 x.1 E).ncard then
        azim 0 x.1 x.2 (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2)
      else 2 * Real.pi := by
  unfold azimInFan_p2; split_ifs <;> rfl

/-- HOL `LOFA_IMP_NOT_INCLUDE_VEC0` (local_lemmas.hl:3769). -/
theorem LOFA_IMP_NOT_INCLUDE_VEC0 (h : localFan_p2 V E FF) : ¬ ((0 : V3) ∈ V) :=
  (la5_FAN_of_localFan h).2.2.2.1

/-- HOL `AZIM_SPEC_DEGENERATE` (local_lemmas.hl:3778). -/
theorem AZIM_SPEC_DEGENERATE (v0 v1 w1 : V3) :
    azim v0 v1 w1 v0 = 0 ∧ azim v0 v1 w1 v1 = 0 :=
  ⟨by simp [azim, collinear3_pair_left rfl], by simp [azim, collinear3_pair_right rfl]⟩

/-- HOL `CONDS_IN_CONV2` (local_lemmas.hl:3789). -/
theorem CONDS_IN_CONV2 {v w : V3} {t2 t3 : ℝ} (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3)
    (hne : ¬ (t2 = 0 ∧ t3 = 0)) :
    (t2 / (t2 + t3)) • v + (t3 / (t2 + t3)) • w ∈ convexHull ℝ ({v, w} : Set V3) := by
  have hpos : 0 < t2 + t3 := lt_of_le_of_ne (add_nonneg ht2 ht3) fun h =>
    hne ⟨by linarith, by linarith⟩
  rw [convexHull_pair]
  exact ⟨t2 / (t2 + t3), t3 / (t2 + t3), div_nonneg ht2 hpos.le, div_nonneg ht3 hpos.le,
    by field_simp, rfl⟩

private theorem la5_azim_ray_scale {a b p : V3} {t : ℝ} (ht : 0 < t) :
    azim (0 : V3) a b (t • p) = azim (0 : V3) a b p := by
  by_cases hcol1 : Collinear3 (0 : V3) a b
  · simp [azim, hcol1]
  · have ha0 : a ≠ 0 := fun he => hcol1 (collinear3_of_eq he)
    have hiff : Collinear3 (0 : V3) a (t • p) ↔ Collinear3 (0 : V3) a p := by
      rw [collinear3_iff_smul ha0, collinear3_iff_smul ha0]
      simp only [sub_zero]
      refine ⟨fun ⟨c, hc⟩ => ⟨c / t, smul_right_injective V3 ht.ne'
          (show t • p = t • ((c / t) • a) by rw [smul_smul, mul_div_cancel₀ _ ht.ne']; exact hc)⟩,
        fun ⟨c, hc⟩ => ⟨t * c, by rw [hc, smul_smul]⟩⟩
    by_cases hcolp : Collinear3 (0 : V3) a p
    · simp [azim, hcolp, hiff.mpr hcolp]
    · have hcolt : ¬ Collinear3 (0 : V3) a (t • p) := fun hc => hcolp (hiff.mp hc)
      obtain ⟨θ, hθ0, hθ1, h1v, h2v, hframes⟩ := azimSpec_exists hcol1 hcolp
      rw [azim_eq_of_spec hcol1 hcolp ⟨hθ0, hθ1, h1v, h2v, hframes⟩]
      refine azim_eq_of_spec hcol1 hcolt ⟨hθ0, hθ1, h1v, t * h2v, fun e1 e2 e3 hon hax hwv => ?_⟩
      obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 hon hax hwv
      refine ⟨ψ, r1, t * r2, hrep1, ?_, hr1, mul_pos ht hr2⟩
      simp only [sub_zero] at hrep2 ⊢
      rw [hrep2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_assoc, mul_assoc]

private theorem la5_affGe0_decomp {v w z : V3}
    (hz : z ∈ affGe ({0} : Set V3) ({v, w} : Set V3)) :
    ∃ t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ z = t2 • v + t3 • w := by
  obtain ⟨f, hfin, hsum, hpos, -⟩ := hz
  have main : ∀ (F : Finset V3), (∀ q ∈ F, q = 0 ∨ q = v ∨ q = w) →
      ∃ t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ ∑ q ∈ F, f q • q = t2 • v + t3 • w := by
    intro F; induction F using Finset.induction_on with
    | empty => intro _; exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
    | @insert a F haF ih =>
      intro hFa
      obtain ⟨t2, t3, ht2, ht3, hs⟩ := ih fun q hq => hFa q (Finset.mem_insert_of_mem hq)
      rw [Finset.sum_insert haF, hs]
      rcases hFa a (Finset.mem_insert_self a F) with rfl | rfl | rfl
      · exact ⟨t2, t3, ht2, ht3, by simp⟩
      · exact ⟨t2 + f a, t3, add_nonneg ht2 (hpos a (by simp)), ht3, by module⟩
      · exact ⟨t2, t3 + f a, ht2, add_nonneg ht3 (hpos a (by simp)), by module⟩
  obtain ⟨t2, t3, ht2, ht3, hs⟩ := main hfin.toFinset fun q hq => by
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq; tauto
  exact ⟨t2, t3, ht2, ht3, hsum.trans hs⟩

/-- HOL `PGSQVBL` (local_lemmas.hl:3815). -/
theorem PGSQVBL {x : V3 × V3} (h : convexLocalFan_p2 V E FF) {v w : V3} (hvw : {v, w} ⊆ V)
    (hx : x ∈ FF) :
    affGe ({0} : Set V3) ({v, w} : Set V3) ⊆ wedgeInFanGe_p2 x E := by
  obtain ⟨hl, hconv⟩ := h
  have hxx := LOCAL_FAN_IMP_IN_V hl hx hx
  have h1lt : 1 < (EE_p2 x.1 E).ncard := by rw [LOFA_CARD_EE_V_1 hl hxx.1]; omega
  obtain ⟨hazim0, hsub0⟩ := hconv x hx
  rw [azim_in_fan2, ite_eq_left_iff.mpr fun hc => absurd h1lt hc] at hazim0
  rw [wedge_in_fan_ge2, ite_eq_left_iff.mpr fun hc => absurd h1lt hc] at hsub0
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V hl hxx.1
  have hdart : (vv, x.1) ∈ FF := hrv ▸ (LOCAL_FAN_RHO_NODE_PROS hl).1 vv hvv
  have hcyc : azimCycle_p2 (EE_p2 x.1 E) (0 : V3) x.1 x.2 = vv := by
    rw [LOFA_IMP_EE_TWO_ELMS hl hvv hrv, DETER_RHO_NODE hl hx]
    exact AZIM_CYCLE_TWO_POINT_SET x.2 vv 0 x.1
  rw [hcyc] at hazim0 hsub0
  have hcol2 : ¬ Collinear ℝ ({0, x.1, vv} : Set V3) := fun hc =>
    LOCAL_FAN_IN_FF_NOT_COLLINEAR hl hdart
      ((show ({0, x.1, vv} : Set V3) = {0, vv, x.1} by ext; simp; tauto) ▸ hc)
  have hconvV : convexHull ℝ ({v, w} : Set V3) ⊆ wedgeGe_p2 0 x.1 x.2 vv :=
    convexHull_min (hvw.trans hsub0)
      (CONVEX_WEDGE_LE_PI hazim0 (LOCAL_FAN_IN_FF_NOT_COLLINEAR hl hx) hcol2)
  intro z hz
  rw [wedge_in_fan_ge2, ite_eq_left_iff.mpr fun hc => absurd h1lt hc, hcyc]
  refine ⟨azim_nonneg _ _ _ _, ?_⟩
  obtain ⟨t2, t3, ht2, ht3, hzcoef⟩ := la5_affGe0_decomp hz
  by_cases hz0 : t2 + t3 = 0
  · have hzz : z = 0 := by
      rw [hzcoef, show t2 = 0 by linarith, show t3 = 0 by linarith]; simp
    rw [hzz, (AZIM_SPEC_DEGENERATE 0 x.1 x.2).1]
    exact azim_nonneg _ _ _ _
  · have htp : 0 < t2 + t3 := lt_of_le_of_ne (add_nonneg ht2 ht3) (Ne.symm hz0)
    have hscale : z = (t2 + t3) • ((t2 / (t2 + t3)) • v + (t3 / (t2 + t3)) • w) := by
      rw [hzcoef, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hz0, mul_div_cancel₀ _ hz0]
    rw [hscale, la5_azim_ray_scale htp]
    exact (hconvV (CONDS_IN_CONV2 ht2 ht3 fun hc => hz0 (by linarith [hc.1, hc.2]))).2

/-- HOL `FST_EQ_IF_SAME_SND` (local_lemmas.hl:3939). -/
theorem FST_EQ_IF_SAME_SND (h : localFan_p2 V E FF) {w1 w2 v : V3}
    (h1 : (w1, v) ∈ FF) (h2 : (w2, v) ∈ FF) : w1 = w2 :=
  (LOFA_IMP_BIJ_VV h).2.1 (LOCAL_FAN_IMP_IN_V h h1 h1).1 (LOCAL_FAN_IMP_IN_V h h2 h2).1
    ((DETER_RHO_NODE h h1).trans (DETER_RHO_NODE h h2).symm)

/-- HOL `PRE_IVS_RHO_NODE1_DETE` (local_lemmas.hl:3958). -/
theorem PRE_IVS_RHO_NODE1_DETE (h : localFan_p2 V E FF) {vv v : V3}
    (hv : (vv, v) ∈ FF) : ivsRhoNode1_p2 FF v = vv :=
  RHO_NODE_INVERSE_POINT hv fun _ hw => FST_EQ_IF_SAME_SND h hw hv

/-- HOL `IVS_RHO_NODE1_DETE` (local_lemmas.hl:3966). -/
theorem IVS_RHO_NODE1_DETE (h : localFan_p2 V E FF) {vv v : V3}
    (hv : (vv, v) ∈ FF) : ivsRhoNode1_p2 FF v = vv :=
  PRE_IVS_RHO_NODE1_DETE h hv

/-- HOL `AZIM_EQ_0_SYM2` (local_lemmas.hl:3973). -/
theorem AZIM_EQ_0_SYM2 (v0 v1 w1 w2 : V3) :
    azim v0 v1 w1 w2 = 0 ↔ azim v0 v1 w2 w1 = 0 := by
  by_cases h1 : Collinear3 v0 v1 w1
  · simp [azim, h1]
  · by_cases h2 : Collinear3 v0 v1 w2
    · simp [azim, h2]
    · exact azim_eq_zero_symm h1 h2

/-- HOL `LOCAL_FAN_IN_FF_IN_ORD_PAIRS2` (local_lemmas.hl:3979). -/
theorem LOCAL_FAN_IN_FF_IN_ORD_PAIRS2 (h : localFan_p2 V E FF) {x y : V3 × V3}
    (hx : x ∈ FF) (hy : y ∈ FF) :
    ({x.1, x.2} : Set V3) ∈ E ∧ ({y.1, y.2} : Set V3) ∈ E :=
  ⟨LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hx, LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hy⟩

/-- HOL `INTERIOR_ANGLE1_POS` (local_lemmas.hl:3989). -/
theorem INTERIOR_ANGLE1_POS (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    0 < interiorAngle1_p2 0 FF v := by
  refine lt_of_le_of_ne (AZIM_RANGE 0 v _ _).1 fun h0 => ?_
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h hv
  have hdart : (vv, v) ∈ FF := hrv ▸ (LOCAL_FAN_RHO_NODE_PROS h).1 vv hvv
  have hsym : azim 0 v vv (rhoNode1_p2 FF v) = 0 :=
    (AZIM_EQ_0_SYM2 _ _ _ _).mp (PRE_IVS_RHO_NODE1_DETE h hdart ▸ h0.symm)
  have hE1 : ({v, rhoNode1_p2 FF v} : Set V3) ∈ E :=
    LOCAL_FAN_IN_FF_IN_ORD_PAIRS h ((LOCAL_FAN_RHO_NODE_PROS h).1 v hv)
  have hE2 : ({v, vv} : Set V3) ∈ E :=
    Set.pair_comm v vv ▸ LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hdart
  have hEq : rhoNode1_p2 FF v = vv :=
    unique_azim_point_fan (la5_FAN_of_localFan h) hE2 hE1 hE2 (hsym.trans (azim_self 0 v vv).symm)
  exact LOCAL_FAN_IMP_NOT_SEMI_IDE h hv (by rw [hEq, hrv])

private theorem la5_affSign2_intro {sgn : ℝ → Prop} {p q y : V3} {s t : ℝ} (hpq : p ≠ q)
    (hst : s + t = 1) (ht : sgn t) (hy : y = s • p + t • q) :
    Affsign sgn ({p} : Set V3) ({q} : Set V3) y := by
  have hfin : (({p} : Set V3) ∪ {q}).Finite := by simp
  have hEq : hfin.toFinset = ({p, q} : Finset V3) := by ext; simp; tauto
  refine ⟨fun w => if w = q then t else s, hfin, ?_,
    fun w hw => by rw [Set.mem_singleton_iff.mp hw]; simpa, ?_⟩
  · rw [hEq, Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]; simpa [hpq] using hy
  · rw [hEq, Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]; simpa [hpq] using hst

/-- HOL `FAN_IMP_NOT_IN_AFF_GE` (local_lemmas.hl:4034). -/
theorem FAN_IMP_NOT_IN_AFF_GE {x v w : V3} (hfan : FAN x V E)
    (hvw : ({v, w} : Set V3) ⊆ V) (hvw2 : v ≠ w) : ¬ (v ∈ affGe ({x} : Set V3) ({w} : Set V3)) := by
  obtain ⟨-, -, -, h2, -, h7⟩ := hfan
  have hvV : v ∈ V := hvw (by simp)
  have hwV : w ∈ V := hvw (by simp)
  intro hmem
  have hkey : v ∈ affGe ({x} : Set V3) ({v} : Set V3) ∩ affGe ({x} : Set V3) ({w} : Set V3) :=
    ⟨CONDS_IN_HAFL_LINE (t := 1) zero_le_one (one_smul _ _).symm, hmem⟩
  rw [h7 {v} (Or.inr ⟨v, hvV, rfl⟩) {w} (Or.inr ⟨w, hwV, rfl⟩),
    Set.singleton_inter_eq_empty.mpr (by simp [hvw2])] at hkey
  obtain ⟨f, hfin, hvec, -, hsum⟩ := hkey
  have hEq : hfin.toFinset = ({x} : Finset V3) := by ext; simp
  rw [hEq, Finset.sum_singleton] at hvec hsum
  rw [hvec, hsum, one_smul] at hvV
  exact h2 hvV

/-- HOL `IN_AFF_LT_IMP_IN_CONV` (local_lemmas.hl:4061). -/
theorem IN_AFF_LT_IMP_IN_CONV {x a b : V3} (hdis : Disjoint ({x} : Set V3) ({b} : Set V3))
    (ha : a ∈ affLt ({x} : Set V3) ({b} : Set V3)) : x ∈ conv0_p2 ({a, b} : Set V3) := by
  let _ := hdis
  obtain ⟨b0, hb0, htab⟩ := la5_affLt_extract ha
  have ha' : a = (1 - b0) • x + b0 • b := by rw [sub_eq_iff_eq_add.mp htab]; module
  have hc : (1 : ℝ) - b0 ≠ 0 := by linarith
  have h12 : (1 : ℝ) / (1 - b0) + (-b0) / (1 - b0) = 1 := by field_simp; ring
  have hmem := IN_CONV0 (x := a) (y := b) (a := (1 : ℝ) / (1 - b0)) (b := (-b0) / (1 - b0))
    (div_pos one_pos (by linarith)) (div_pos (by linarith) (by linarith))
  rw [h12, one_div_one, one_smul] at hmem
  convert hmem using 1
  rw [ha', smul_add, smul_smul, smul_smul, one_div_mul_cancel hc, one_smul, add_assoc, ← add_smul]
  rw [show 1 / (1 - b0) * b0 + -b0 / (1 - b0) = 0 by ring, zero_smul, add_zero]

/-- HOL `FAN_SUB_NOT_EQ_COLL_IN_CONV0` (local_lemmas.hl:4090). -/
theorem FAN_SUB_NOT_EQ_COLL_IN_CONV0 {x v w : V3} (hfan : FAN x V E)
    (hvw : ({v, w} : Set V3) ⊆ V) (hvw2 : v ≠ w)
    (hcol : Collinear ℝ ({x, v, w} : Set V3)) : x ∈ conv0_p2 ({v, w} : Set V3) := by
  have hxw : x ≠ w := fun h => hfan.2.2.2.1 (h ▸ hvw (by simp))
  have hcol2 : Collinear ℝ ({x, w, v} : Set V3) :=
    (show ({x, w, v} : Set V3) = {x, v, w} by ext; simp; tauto) ▸ hcol
  rcases (collinear_triple_iff (x := x) (v := w) (u := v)).mp hcol2 with hmem | hxw2
  · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    rw [AffineMap.lineMap_apply_module] at ht
    by_cases htc : 0 ≤ t
    · exact absurd (CONDS_IN_HAFL_LINE htc (by rw [← ht]; module))
        (FAN_IMP_NOT_IN_AFF_GE hfan hvw hvw2)
    · exact IN_AFF_LT_IMP_IN_CONV (Set.disjoint_singleton.mpr hxw)
        (la5_affSign2_intro (sgn := (· < 0)) (s := 1 - t) (t := t) hxw (by ring) (not_le.mp htc) ht.symm)
  · exact absurd hxw2 hxw

/-- Lane support (LA5): `conv0_p2` ignores the order of its two points. -/
theorem la5_conv02_comm {a b : V3} :
    conv0_p2 ({a, b} : Set V3) = conv0_p2 ({b, a} : Set V3) :=
  Set.pair_comm a b ▸ rfl

/-- HOL `IN_CONV_LINE_SEPERATABLE` (local_lemmas.hl:4119). -/
theorem IN_CONV_LINE_SEPERATABLE {a b x : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    (affineSpan ℝ ({a, b} : Set V3) : Set V3) =
      affGe ({x} : Set V3) ({a} : Set V3) ∪ affGe ({x} : Set V3) ({b} : Set V3) := by
  by_cases hab : a = b
  · have hxa : x = a := (IN_CONV0_EQ_EQ hx).mpr hab
    rw [← hab, ← hxa, Set.pair_eq_singleton, Set.union_self]
    have hsp : (affineSpan ℝ ({x} : Set V3) : Set V3) = {x} := by ext; simp
    rw [hsp]
    ext z; constructor
    · intro hz; rw [Set.mem_singleton_iff.mp hz]
      have hfin : (({x} : Set V3) ∪ {x}).Finite := by simp
      have hEq : hfin.toFinset = ({x} : Finset V3) := by ext; simp
      exact ⟨fun _ => 1, hfin, by rw [hEq]; simp, fun _ _ => zero_le_one, by rw [hEq]; simp⟩
    · rintro ⟨f, hfin, hvec, -, hsum⟩
      have hEq : hfin.toFinset = ({x} : Finset V3) := by ext; simp
      rw [hEq, Finset.sum_singleton] at hvec hsum
      simp [hvec, hsum]
  · obtain ⟨α, β, hα, hβ, hsum, hxab⟩ := la5_conv02_extract hx
    have hxa : x ≠ a := fun h => hab ((IN_CONV0_EQ_EQ hx).mp h)
    have hxb : x ≠ b := fun h => hab (((IN_CONV0_EQ_EQ (la5_conv02_comm ▸ hx)).mp h).symm)
    have hsum' : (α + β) • a = (1 : ℝ) • a := by rw [hsum]
    have hsum'' : (α + β) • b = (1 : ℝ) • b := by rw [hsum]
    ext z; constructor
    · intro hz
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
      rw [AffineMap.lineMap_apply_module] at hr
      by_cases hca : 0 ≤ 1 - r / β
      · have hza : z = (r / β) • x + (1 - r / β) • a := by
          have h1 : z - a = r • (b - a) := by rw [← hr]; module
          have h2 : x - a = β • (b - a) := by linear_combination (norm := module) hxab + hsum'
          have h3 : z - a = (r / β) • (x - a) := by rw [h1, h2, smul_smul, div_mul_cancel₀ _ hβ.ne']
          rw [sub_eq_iff_eq_add.mp h3, sub_smul]; module
        exact Or.inl (la5_affSign2_intro hxa (by ring) hca hza)
      · have h2 : β ≤ r := by
          have h3 := mul_lt_mul_of_pos_right (show (1 : ℝ) < r / β by linarith) hβ
          rw [div_mul_cancel₀ _ hβ.ne', one_mul] at h3; linarith
        have hsign : 0 ≤ 1 - (1 - r) / α := by rw [sub_nonneg, div_le_one hα]; linarith
        have hzb : z = ((1 - r) / α) • x + (1 - (1 - r) / α) • b := by
          have h1b : z - b = (1 - r) • (a - b) := by rw [← hr]; module
          have h2b : x - b = α • (a - b) := by linear_combination (norm := module) hxab + hsum''
          have h3b : z - b = ((1 - r) / α) • (x - b) := by
            rw [h1b, h2b, smul_smul, div_mul_cancel₀ _ hα.ne']
          rw [sub_eq_iff_eq_add.mp h3b, sub_smul]; module
        exact Or.inr (la5_affSign2_intro hxb (by ring) hsign hzb)
    · rintro (hz | hz)
      · obtain ⟨t, ht⟩ := affGe_ray hxa hz
        exact la5_affComb_mem_affSpan (α := (1 - t) * α + t) (β := (1 - t) * β)
          (by linear_combination (1 - t) * hsum)
          (by rw [sub_eq_iff_eq_add.mp ht, hxab]; module)
      · obtain ⟨t, ht⟩ := affGe_ray hxb hz
        exact la5_affComb_mem_affSpan (α := (1 - t) * α) (β := (1 - t) * β + t)
          (by linear_combination (1 - t) * hsum)
          (by rw [sub_eq_iff_eq_add.mp ht, hxab]; module)

/-- HOL `CVLF_LF_F` (local_lemmas.hl:4210). -/
theorem CVLF_LF_F (h : convexLocalFan_p2 V E FF) : localFan_p2 V E FF ∧ FAN 0 V E :=
  ⟨CVX_LO_IMP_LO h, la5_FAN_of_localFan (CVX_LO_IMP_LO h)⟩

/-- HOL `EMPTY_NOT_EXISTS_IN` (local_lemmas.hl:4217). -/
theorem EMPTY_NOT_EXISTS_IN {α : Type*} (a : Set α) : a = ∅ ↔ ¬ ∃ x, x ∈ a :=
  Set.eq_empty_iff_forall_notMem.trans not_exists.symm

/-- HOL `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI` (local_lemmas.hl:4222). -/
theorem LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    (0 : V3) ∈ conv0_p2 ({v, w} : Set V3) ∧
      (∀ u ∈ V \ {v, w}, interiorAngle1_p2 0 FF u = Real.pi ∧
        rhoNode1_p2 FF u ∈ affineSpan ℝ ({u, v, w} : Set V3) ∧
        ivsRhoNode1_p2 FF u ∈ affineSpan ℝ ({u, v, w} : Set V3)) := by
  obtain ⟨-, hvw, hvw2, hcol⟩ := hl
  have hFAN0 := (CVLF_LF_F h).2
  have h0c : (0 : V3) ∈ conv0_p2 ({v, w} : Set V3) :=
    FAN_SUB_NOT_EQ_COLL_IN_CONV0 hFAN0 hvw hvw2 hcol
  refine ⟨h0c, fun u ⟨huV, hnv⟩ => ?_⟩
  have huv : u ≠ v := fun hc => hnv (by simp [hc])
  have huw : u ≠ w := fun hc => hnv (by simp [hc])
  have hvV : v ∈ V := hvw (by simp)
  have hwV : w ∈ V := hvw (by simp)
  have h0v : (0 : V3) ≠ v := fun hc => hFAN0.2.2.2.1 (hc ▸ hvV)
  obtain ⟨α, β, -, -, hsum, h0vw⟩ := la5_conv02_extract h0c
  have h0span : (0 : V3) ∈ (affineSpan ℝ ({v, w} : Set V3) : Set V3) :=
    la5_affComb_mem_affSpan hsum h0vw
  have affSpan_vw : (affineSpan ℝ ({v, w} : Set V3) : Set V3) =
      affGe ({0} : Set V3) ({v} : Set V3) ∪ affGe ({0} : Set V3) ({w} : Set V3) :=
    IN_CONV_LINE_SEPERATABLE h0c
  have huNotSpan : u ∉ (affineSpan ℝ ({v, w} : Set V3) : Set V3) := by
    rw [affSpan_vw]
    rintro (hcu | hcu)
    · exact FAN_IMP_NOT_IN_AFF_GE hFAN0 (by rintro _ (rfl | rfl) <;> assumption) huv hcu
    · exact FAN_IMP_NOT_IN_AFF_GE hFAN0 (by rintro _ (rfl | rfl) <;> assumption) huw hcu
  have hncol : ¬ Collinear ℝ ({u, v, w} : Set V3) := fun hc => by
    have hc4 : Collinear ℝ ({v, w, u} : Set V3) :=
      (show ({v, w, u} : Set V3) = {u, v, w} by ext; simp; tauto) ▸ hc
    rcases (collinear_triple_iff (x := v) (v := w) (u := u)).mp hc4 with hu2 | hvw3
    · exact huNotSpan hu2
    · exact hvw2 hvw3
  have hvn : v ∉ (affineSpan ℝ ({0, u} : Set V3) : Set V3) := fun hv => by
    have h0u_eq := AFF2_DET_BY_TWO_POINTS (a := 0) (b := u) (x := 0) (y := v)
      (by rintro _ (rfl | rfl); exacts [subset_affineSpan ℝ _ (by simp), hv]) h0v
    have hvw_eq := AFF2_DET_BY_TWO_POINTS (a := v) (b := w) (x := 0) (y := v)
      (by rintro _ (rfl | rfl); exacts [h0span, subset_affineSpan ℝ _ (by simp)]) h0v
    exact huNotSpan (by rw [hvw_eq, ← h0u_eq]; exact subset_affineSpan ℝ _ (by simp))
  have hwn : w ∉ (affineSpan ℝ ({0, u} : Set V3) : Set V3) := fun hw =>
    hvn ((AFF2_ITR_CONV0_IMP_SAME_ENDS ⟨subset_affineSpan ℝ _ (by simp), h0c⟩).mpr hw)
  have hne : ¬ (((affineSpan ℝ ({u, 0} : Set V3) : Set V3) ∩ conv0_p2 ({w, v} : Set V3)) = ∅) :=
    Set.ne_empty_iff_nonempty.mpr ⟨0, subset_affineSpan ℝ _ (by simp), Set.pair_comm w v ▸ h0c⟩
  have hdisj : (({v, w} : Set V3) ∩ (affineSpan ℝ ({0, u} : Set V3) : Set V3)) = ∅ := by
    ext z; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl); exacts [hvn, hwn]
  have hOZsub : ({v, u, w} : Set V3) ⊆ V := by rintro _ (rfl | rfl | rfl) <;> assumption
  have hOZsub2 : ({0, v, u, w} : Set V3) ⊆ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) := by
    rintro _ (rfl | rfl | rfl | rfl)
    · exact S_SUBSET_IMP_AFF_S_TOO (by rintro _ (rfl | rfl) <;> exact subset_affineSpan ℝ _ (by simp)) h0span
    all_goals exact subset_affineSpan ℝ _ (by simp)
  exact OZQVSFF (u := v) (v := u) (w := w) (P := affineSpan ℝ ({u, v, w} : Set V3))
    h hOZsub ⟨u, v, w, hncol, rfl⟩ hOZsub2 hdisj hne

end Kepler.Text
