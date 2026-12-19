module

public import Kepler.Text.Local.LocalFan.CircularFan

@[expose] public section

/-!
# Lunar Local Fans and Half-Circle Inclusion (`local_lemmas.hl` Part 6)
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

private theorem affsign_mono {sgn : ℝ → Prop} {s1 t1 s2 t2 : Set V3} {v : V3}
    (h1 : Affsign sgn s1 t1 v) (ht2 : t2 ⊆ t1)
    (hsub : s1 ∪ t1 ⊆ s2 ∪ t2) (hf2 : (s2 ∪ t2).Finite) :
    Affsign sgn s2 t2 v := by
  obtain ⟨f, hfin1, hvec, hcond, hone⟩ := h1
  have hle : hfin1.toFinset ⊆ hf2.toFinset := fun w hw =>
    hf2.mem_toFinset.mpr (hsub (hfin1.mem_toFinset.mp hw))
  let g : V3 → ℝ := fun w => if w ∈ s1 ∪ t1 then f w else 0
  have hgmem : ∀ w ∈ hfin1.toFinset, g w = f w := fun w hw => by
    simp only [g, hfin1.mem_toFinset.mp hw, ↓reduceIte]
  have hgzero : ∀ w ∈ hf2.toFinset, w ∉ hfin1.toFinset → g w = 0 := fun w _ hwout => by
    simp only [g, mt hfin1.mem_toFinset.mpr hwout, ↓reduceIte]
  refine ⟨g, hf2, ?_, fun w hw => ?_, ?_⟩
  · rw [hvec, ← Finset.sum_subset hle (fun w hw hno => by rw [hgzero w hw hno, zero_smul])]
    exact Finset.sum_congr rfl fun w hw => by rw [hgmem w hw]
  · change sgn (if w ∈ s1 ∪ t1 then f w else 0)
    simp only [Set.mem_union_right s1 (ht2 hw), ↓reduceIte]
    exact hcond w (ht2 hw)
  · rw [← Finset.sum_subset hle hgzero, Finset.sum_congr rfl hgmem, hone]

private theorem affsign_mono_trans {sgn : ℝ → Prop} {S X Y : Set V3} (hsub : S ⊆ X) {v : V3}
    (hv : Affsign sgn (X \ S) (Y ∪ S) v) : Affsign sgn X Y v := by
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := hv
  have hfXY : (X ∪ Y).Finite := hfin.subset fun w hw => by
    rcases hw with hw | hw
    · by_cases hws : w ∈ S
      · exact Or.inr (Or.inr hws)
      · exact Or.inl ⟨hw, hws⟩
    · exact Or.inr (Or.inl hw)
  refine affsign_mono ⟨f, hfin, hvec, hpos, hone⟩ Set.subset_union_left ?_ hfXY
  rintro w (⟨hw, _⟩ | hw | hw)
  · exact Or.inl hw
  · exact Or.inr hw
  · exact Or.inl (hsub hw)

theorem AFF_GE_MONO_TRANS {S X Y : Set V3} (hsub : S ⊆ X) :
    affGe (X \ S) (Y ∪ S) ⊆ affGe X Y := fun _ hv => affsign_mono_trans hsub hv

theorem AFF_GT_MONO_TRANS {S X Y : Set V3} (hsub : S ⊆ X) :
    affGt (X \ S) (Y ∪ S) ⊆ affGt X Y := fun _ hv => affsign_mono_trans hsub hv

theorem LOFA_IMP_BIJ_FF_V (h : localFan_p2 V E FF) : Set.BijOn Prod.fst FF V :=
  WRGCVDR_BIJ h

theorem LOFA_IMP_CARD_FF_V_EQ (h : localFan_p2 V E FF) : FF.ncard = V.ncard := by
  have hbij := LOFA_IMP_BIJ_FF_V h
  rw [← hbij.image_eq, hbij.injOn.ncard_image]

theorem FIRST_IN_AFF (a : V3) (S : Set V3) :
    a ∈ (affineSpan ℝ (insert a S) : Set V3) :=
  subset_affineSpan ℝ (insert a S) (Set.mem_insert a S)

theorem HALF_CIRCULAR_IN_PLANE {v w : V3} {n : ℕ} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E)
    (hn : n < V.ncard) (hw : w = (rhoNode1_p2 FF)^[n] v) :
    {(rhoNode1_p2 FF)^[l] v | l ≤ n} ⊆ affineSpan ℝ ({0, v, rhoNode1_p2 FF v} : Set V3) := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  obtain ⟨h0c, hsec⟩ := LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl
  have hvV : v ∈ V := hl.2.1 (by simp)
  have hwaff : w ∈ (affineSpan ℝ ({(0 : V3), v, rhoNode1_p2 FF v} : Set V3) : Set V3) := by
    have h1 : w ∈ (affineSpan ℝ ({v, w} : Set V3) : Set V3) := mem_affineSpan _ (by simp)
    rw [IN_CONV0_IMP_AFF_EQ h0c, Set.pair_comm] at h1
    exact affineSpan_mono ℝ (fun z hz => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto) h1
  have key : ∀ l ≤ n, (rhoNode1_p2 FF)^[l] v ∈ (affineSpan ℝ ({(0 : V3), v, rhoNode1_p2 FF v} : Set V3) : Set V3) := by
    intro l; induction l with
    | zero => intro _; exact subset_affineSpan ℝ _ (by simp)
    | succ m ih =>
      intro hle
      rw [Function.iterate_succ_apply']
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact subset_affineSpan ℝ _ (by simp)
      · have hcard := LOFA_IMP_CARD_FF_V_EQ hlo
        have hne1 : (rhoNode1_p2 FF)^[m] v ≠ v := fun hc =>
          LOFA_IMP_DIS_ELMS hlo hvV (by omega) 0 hm0 (by simpa using hc)
        have hnew : (rhoNode1_p2 FF)^[m] v ≠ w := fun hc =>
          LOFA_IMP_DIS_ELMS hlo hvV (by omega) m (by omega) (hc.trans hw).symm
        have hmemo := hsec _ ⟨LOCAL_FAN_ORBIT_MAP_VITER hlo hvV m, by simp [hne1, hnew]⟩
        refine (affineSpan_le.mpr ?_) hmemo.2.1
        rintro z (rfl | rfl | rfl)
        · exact ih (by omega)
        · exact subset_affineSpan ℝ _ (by simp)
        · exact hwaff
  rintro _ ⟨l, hlle, rfl⟩; exact key l hlle

private theorem cross_ne_zero_of_not_collinear {a b : V3} (h : ¬ Collinear ℝ ({0, a, b} : Set V3)) :
    crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ) ≠ 0 := fun hc =>
  h (by simpa using (COLLINEAR_CROSS_0 (x := (0 : V3)) (y := a) (z := b)).mpr (la5_toLp_eq_zero.mpr (by simpa using hc)))

theorem LOFA_IMP_AZIM_RHO_NODE_ST (h : localFan_p2 V E FF) {v e : V3} (hv : v ∈ V)
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ¬(azim 0 e v (rhoNode1_p2 FF v) = 0 ∨ azim 0 e v (rhoNode1_p2 FF v) = Real.pi) := by
  have hnc := cross_ne_zero_of_not_collinear (LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv).2.2
  have hdotpos : 0 < ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := by
    rw [← he]; exact (dot_self_pos_iff _).mpr hnc
  obtain ⟨-, -, -, h0, hπ⟩ :=
    la5_noncol_triple_of_dot_cross_pos (a := v) (b := rhoNode1_p2 FF v) (c := e) (he ▸ hdotpos)
  rintro (h | h)
  · exact h0.ne h.symm
  · exact hπ.ne h

theorem LOFA_IMP_DIS_ELMS2 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∀ i l : ℕ, i < l → l < FF.ncard → (rhoNode1_p2 FF)^[l] v ≠ (rhoNode1_p2 FF)^[i] v :=
  fun i _ hi hl => LOFA_IMP_DIS_ELMS h hv hl i hi

theorem RHO_NODE1_MONO_WITH_AZIM (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0 : V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ n m : ℕ, n < m → m < V.ncard → m ≤ l →
      azim 0 e v ((rhoNode1_p2 FF)^[n] v) < azim 0 e v ((rhoNode1_p2 FF)^[m] v) := by
  have hUmem : ∀ m ≤ l, (rhoNode1_p2 FF)^[m] v ∈ U := fun m hm => hU ▸ ⟨m, hm, rfl⟩
  have hcard := LOFA_IMP_CARD_FF_V_EQ h
  have hrung : ∀ i, i + 1 < V.ncard → i < l →
      azim 0 e v ((rhoNode1_p2 FF)^[i] v) < azim 0 e v ((rhoNode1_p2 FF)^[i + 1] v) := by
    intro i hi hl
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Function.iterate_zero_apply, azim_self]
      have hnz : azim 0 e v (rhoNode1_p2 FF v) ≠ 0 := fun hc => LOFA_IMP_AZIM_RHO_NODE_ST h hv he (Or.inl hc)
      exact lt_of_le_of_ne (azim_nonneg _ _ _ _) hnz.symm
    · have hne1 : (rhoNode1_p2 FF)^[i] v ≠ v := LOFA_IMP_DIS_ELMS h hv (by omega) 0 hi0
      have hne2 : (rhoNode1_p2 FF)^[i + 1] v ≠ v := LOFA_IMP_DIS_ELMS h hv (by omega) 0 (by omega)
      rw [Function.iterate_succ_apply']
      exact SEQUENCE_OF_RHO_NODE_IS_SUC h hv hU hP h0 hsub he _ i rfl hl v
        (hUmem 0 (by omega)) hne1.symm (fun hc => hne2 (by rw [Function.iterate_succ_apply', ← hc]))
  intro n m hnm hmv hml
  have key : ∀ k ≤ m, ∀ n < k, azim 0 e v ((rhoNode1_p2 FF)^[n] v) < azim 0 e v ((rhoNode1_p2 FF)^[k] v) := by
    intro k; induction k with
    | zero => intro _ _ hn; omega
    | succ k ih =>
      intro hkm n hn
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hn) with rfl | hnk
      · exact hrung n (by omega) (by omega)
      · have := ih (by omega) n hnk
        have := hrung k (by omega) (by omega)
        linarith
  exact key m le_rfl n hnm

theorem DISJOINT_IMP_Z_IN_AFF_GT {x y z : V3}
    (h : Disjoint ({x, y} : Set V3) ({z} : Set V3)) :
    z ∈ affGt ({x, y} : Set V3) ({z} : Set V3) := by
  have _ := h
  have hfin : ({x, y} ∪ {z} : Set V3).Finite := Set.toFinite _
  have hzmem : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Or.inr rfl)
  refine ⟨fun w => if w = z then 1 else 0, hfin, ?_, fun w hw => by simp [Set.mem_singleton_iff.mp hw], ?_⟩
  · rw [Finset.sum_eq_single_of_mem z hzmem (fun _ _ hw => by simp [hw])]; simp
  · rw [Finset.sum_eq_single_of_mem z hzmem (fun _ _ hw => by simp [hw])]; simp

theorem LOFA_IMP_DIS_ELMS23 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∀ i l : ℕ, i < l → l < V.ncard → (rhoNode1_p2 FF)^[l] v ≠ (rhoNode1_p2 FF)^[i] v :=
  fun i l hi hl => LOFA_IMP_DIS_ELMS2 h hv i l hi (LOFA_IMP_CARD_FF_V_EQ h ▸ hl)

theorem NOT_COLL_IMP_COPL {v w : V3} (h : ¬ Collinear ℝ ({0, v, w} : Set V3)) :
    ¬ Coplanar ({0, v, w, (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) : V3)} : Set V3) := fun hcop => by
  have hncross := cross_ne_zero_of_not_collinear h
  obtain ⟨a, b, hnab⟩ := Submodule.mem_span_pair.mp (la5_coplanar_diff_span hcop h)
  have h2 : a • ((v : V3) : Fin 3 → ℝ) + b • ((w : V3) : Fin 3 → ℝ) =
      crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ) := by
    simpa using congrArg WithLp.ofLp hnab
  have hpos := (dot_self_pos_iff _).mpr hncross
  have hnn : crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ) ⬝ᵥ
      crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ) = 0 := by
    nth_rewrite 2 [← h2]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm,
      dot_self_cross, dotProduct_comm, dot_cross_self]; simp
  linarith

theorem COLL_IFF_COLL_CROSS {v w : V3} :
    Collinear ℝ ({0, v, w} : Set V3) ↔
      Collinear ℝ ({0, v, (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) : V3)} : Set V3) := by
  constructor
  · intro hcol
    have h0 : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)) : V3) = 0 := by
      simpa using (COLLINEAR_CROSS_0 (x := (0 : V3)) (y := v) (z := w)).mp hcol
    rw [h0]; simpa using collinear_pair ℝ v 0
  · intro hcol; by_contra hnc
    have hcross := cross_ne_zero_of_not_collinear hnc
    have hv0 : v ≠ 0 := fun h0 => hnc (by rw [h0]; exact collinear_triple_iff.mpr (Or.inr rfl))
    have hmem := (collinear_triple_iff.mp hcol).resolve_right hv0.symm
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    have hexp : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)) : V3) = t • v := by
      simpa [AffineMap.lineMap_apply] using ht.symm
    have hdot : t * (((v : V3) : Fin 3 → ℝ) ⬝ᵥ v) = 0 := by
      have h1 : crossProduct ((v : V3) : Fin 3 → ℝ) w ⬝ᵥ v = 0 :=
        (dotProduct_comm _ _).trans (dot_self_cross v w)
      have h2 := congrArg (fun z : V3 => (z : Fin 3 → ℝ) ⬝ᵥ v) hexp
      simpa [smul_dotProduct, h1] using h2.symm
    have hvv : ((v : V3) : Fin 3 → ℝ) ⬝ᵥ v ≠ 0 := fun h0 =>
      hv0 (WithLp.ofLp_injective 2 (by simpa using dotProduct_self_eq_zero.mp h0))
    have ht0 : t = 0 := (mul_eq_zero.mp hdot).resolve_right hvv
    rw [ht0, zero_smul] at hexp
    exact hcross (la5_toLp_eq_zero.mp hexp)

theorem LOCAL_FAN_CHARACTER_OF_RHO_NODE2 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ¬ Collinear ℝ ({0, v, rhoNode1_p2 FF v} : Set V3) :=
  (LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv).2.2

private theorem span_pair_eq {a b x : V3}
    (hx : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3))
    (hb : b ∈ (affineSpan ℝ ({a, x} : Set V3) : Set V3)) :
    affineSpan ℝ ({a, b} : Set V3) = affineSpan ℝ ({a, x} : Set V3) :=
  le_antisymm
    (affineSpan_le.mpr (Set.pair_subset (mem_affineSpan _ (by simp)) hb))
    (affineSpan_le.mpr (Set.pair_subset (mem_affineSpan _ (by simp)) hx))

theorem IN_CONV0_IMP_COLL_IFF {a b x v : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    Collinear ℝ ({a, x, v} : Set V3) ↔ Collinear ℝ ({a, b, v} : Set V3) := by
  rw [collinear_triple_iff, collinear_triple_iff]
  by_cases hab : a = b
  · have hxa : x = a := (IN_CONV0_EQ_EQ hx).mpr hab
    subst hab; subst hxa; exact Iff.rfl
  · obtain ⟨α, β, _, hβ, hsum, hxab⟩ := la5_conv02_extract hx
    have hxa : x ≠ a := fun h => hab ((IN_CONV0_EQ_EQ hx).mp h)
    have hspan := span_pair_eq (la5_affComb_mem_affSpan hsum hxab)
      (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨1 / β, (la5_conv02_partner hsum hβ.ne' hxab).symm⟩)
    rw [hspan]; simp [hab, hxa.symm]

theorem IN_CONV0_IMP_COLL_ENDS_AFF {a b x v : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    Collinear ℝ ({a, x, v} : Set V3) ↔ Collinear ℝ ({b, x, v} : Set V3) := by
  have hx' : x ∈ conv0_p2 ({b, a} : Set V3) := la5_conv02_comm ▸ hx
  rw [IN_CONV0_IMP_COLL_IFF hx, IN_CONV0_IMP_COLL_IFF hx',
    show ({a, b, v} : Set V3) = {b, a, v} by ext z; simp; tauto]

theorem IN_CONV0_IMP_AZIM_PI {x a b e : V3} (hcol : ¬ Collinear ℝ ({x, a, e} : Set V3))
    (hx : x ∈ conv0_p2 ({a, b} : Set V3)) : azim x e a b = Real.pi := by
  obtain ⟨α, β, hα, hβ, hsum, hxab⟩ := la5_conv02_extract hx
  have hex : e ≠ x := fun h => hcol (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  have h1 : ¬ Collinear3 x e a := fun hc => hcol (by
    change Collinear ℝ ({x, e, a} : Set V3) at hc
    rwa [show ({x, e, a} : Set V3) = {x, a, e} by ext w; simp; tauto] at hc)
  have hcol' : ¬ Collinear ℝ ({a, x, e} : Set V3) := fun hc =>
    hcol (by rwa [show ({a, x, e} : Set V3) = {x, a, e} by ext w; simp; tauto] at hc)
  have h2 : ¬ Collinear ℝ ({x, e, b} : Set V3) := fun hc =>
    hcol' ((IN_CONV0_IMP_COLL_ENDS_AFF hx).mpr (by rwa [show ({x, e, b} : Set V3) = {b, x, e} by ext w; simp; tauto] at hc))
  have hxa' : (x - a : V3) = β • (b - a) := by rw [hxab, show β = 1 - α by linarith]; module
  have hbx : α • (b - a) = b - x := by
    have hsum'' : (α + β) • b = (1 : ℝ) • b := by rw [hsum, one_smul]
    linear_combination (norm := module) hxab + hsum''
  have hbx2 : b - x = (α / β) • (x - a) := by rw [← hbx, hxa', smul_smul, div_mul_cancel₀ _ hβ.ne']
  have hsub : b - x = -(α / β) • (a - x) := by rw [hbx2]; module
  obtain ⟨θ, hspec⟩ := azimSpec_exists h1 h2
  rw [azim_eq_of_spec h1 h2 hspec]
  refine azimSpec_unique hex hspec ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    ((a - x : V3) ⬝ᵥ (e - x)) / (dist e x) ^ 2, ((b - x : V3) ⬝ᵥ (e - x)) / (dist e x) ^ 2, ?_⟩
  intro e1 e2 e3 hon hax hex
  have hd : 0 < dist e x := dist_pos.mpr hex
  set A := zOf e1 e2 (a - x)
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr ((zOf_ne_zero_iff hon hax hex a).mpr h1)
  have hdecA := rep_of_zOf hon hax hex a (Complex.arg A) ‖A‖ (Complex.norm_mul_exp_arg_mul_I A).symm
  have hco3 : ∀ y : V3, ((y - x : V3) ⬝ᵥ (e - x)) / (dist e x) ^ 2 = ((y - x : V3) ⬝ᵥ e3) / dist e x := fun y => by
    have hdot : ((y - x : V3) ⬝ᵥ ((e - x : V3) : Fin 3 → ℝ)) = dist e x * ((y - x : V3) ⬝ᵥ e3) := by
      have q1 := (inner_eq_dot (y - x) (e - x)).symm
      have q2 := (inner_eq_dot (y - x) e3).symm
      rw [q1, real_inner_comm, hax, real_inner_smul_left, real_inner_comm, ← q2]
    rw [show ((y - x : V3) ⬝ᵥ (e - x)) = ((y - x : V3) ⬝ᵥ ((e - x : V3) : Fin 3 → ℝ)) from rfl, hdot]
    field_simp
  have hkab : ((b - x : V3) ⬝ᵥ e3) = -(α / β) * ((a - x : V3) ⬝ᵥ e3) := by
    rw [hsub, ← inner_eq_dot, real_inner_smul_left, ← inner_eq_dot]
  refine ⟨Complex.arg A, ‖A‖, (α / β) * ‖A‖, by rw [hco3 a]; exact hdecA, ?_, hApos,
    mul_pos (div_pos hα hβ) hApos⟩
  rw [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, hco3 b, hkab]
  have hdecA2 : (α / β) • (a - x) =
      ((α / β) * (‖A‖ * Real.cos (Complex.arg A))) • e1 +
      ((α / β) * (‖A‖ * Real.sin (Complex.arg A))) • e2 +
      ((α / β) * (((a - x : V3) ⬝ᵥ e3) / dist e x)) • (e - x) := by
    nth_rewrite 1 [hdecA]; rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  linear_combination (norm := module) hbx2 - hdecA2

private theorem sin_azim_cross_combo {v w e z : V3} {α β : ℝ}
    (hncvw : ¬ Collinear ℝ ({0, v, w} : Set V3))
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)) : V3) = e)
    (hncv : ¬ Collinear3 0 e v) (hncz : ¬ Collinear3 0 e z)
    (hz : z = α • v + β • w) :
    ∃ c : ℝ, 0 < c ∧ Real.sin (azim 0 e v z) = c * β := by
  obtain ⟨t, ht, hsin⟩ := JBDNJJB (u := e) (v := v) (w := z) hncv hncz
  have hnn : 0 < crossProduct ((v : V3) : Fin 3 → ℝ) w ⬝ᵥ crossProduct ((v : V3) : Fin 3 → ℝ) w :=
    (dot_self_pos_iff _).mpr (cross_ne_zero_of_not_collinear hncvw)
  have hefin : ((e : V3) : Fin 3 → ℝ) = crossProduct ((v : V3) : Fin 3 → ℝ) w := by
    rw [← he, WithLp.ofLp_toLp]
  have hzfin : ((z : V3) : Fin 3 → ℝ) = α • ((v : V3) : Fin 3 → ℝ) + β • ((w : V3) : Fin 3 → ℝ) := by
    rw [hz]; rfl
  have hdot : crossProduct ((e : V3) : Fin 3 → ℝ) v ⬝ᵥ z =
      β * (crossProduct ((v : V3) : Fin 3 → ℝ) w ⬝ᵥ crossProduct ((v : V3) : Fin 3 → ℝ) w) := by
    rw [hefin, hzfin, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      la5_dot_cross_cyclic, cross_self, dotProduct_zero, mul_zero, zero_add, la5_dot_cross_cyclic]
  exact ⟨t * (crossProduct ((v : V3) : Fin 3 → ℝ) w ⬝ᵥ crossProduct ((v : V3) : Fin 3 → ℝ) w),
    mul_pos ht hnn, by rw [hsin, hdot]; ring⟩

theorem LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, i < V.ncard ∧ w = (rhoNode1_p2 FF)^[i] v ∧
      ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) ⊆
        affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  obtain ⟨h0c, -⟩ := LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl
  have hvV : v ∈ V := hl.2.1 (by simp)
  have hwV : w ∈ V := hl.2.1 (by simp)
  have hVne0 : ∀ z ∈ V, z ≠ 0 := FAN_IMP_V_DIFF (la5_FAN_of_localFan hlo)
  have hchar := LOCAL_FAN_CHARACTER_OF_RHO_NODE hlo hvV
  have hdeter := LOOP_SET_DETER_FIRTS_ELMS (fun _ hu => LOCAL_FAN_ORBIT_MAP_V hlo hu) v hvV
  obtain ⟨i, hiV, rfl⟩ : w ∈ {(rhoNode1_p2 FF)^[n] v | n < V.ncard} := hdeter.symm ▸ hwV
  refine ⟨i, hiV, rfl, ?_⟩
  set e : V3 := WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ))
  set U : Set V3 := {(rhoNode1_p2 FF)^[n] v | n ≤ i}
  set P : Set V3 := (affineSpan ℝ ({(0 : V3), v, rhoNode1_p2 FF v} : Set V3) : Set V3)
  have hUsub : ∀ m ≤ i, (rhoNode1_p2 FF)^[m] v ∈ U := fun m hm => ⟨m, hm, rfl⟩
  have h0P : (0 : V3) ∈ P := mem_affineSpan ℝ (by simp)
  have hsubP : U ⊆ P := HALF_CIRCULAR_IN_PLANE h hl hiV rfl
  have hPplane : plane_p2 P := ⟨0, v, rhoNode1_p2 FF v, hchar.2.2, rfl⟩
  have hnc := CYCLIC_SET_IMP_NOT_COLLINEAR (LOCAL_FAN_IMP_CYCLIC_SET hlo hvV rfl hPplane h0P hsubP rfl)
  have hmono := RHO_NODE1_MONO_WITH_AZIM hlo hvV rfl hPplane h0P hsubP rfl
  have hnc0e : ∀ z ∈ U, ¬ Collinear3 0 e z := fun z hz hc =>
    hnc z hz ((la5_collinear3_rotate (a := e) (b := z) (c := (0 : V3))).mp
      ((la5_collinear3_rotate (a := (0 : V3)) (b := e) (c := z)).mp hc))
  have hpi : azim 0 e v ((rhoNode1_p2 FF)^[i] v) = Real.pi :=
    IN_CONV0_IMP_AZIM_PI (fun hc => hnc0e v (hUsub 0 (Nat.zero_le _))
      ((la5_collinear3_swap23 (a := (0 : V3)) (b := v) (c := e)).mp hc)) h0c
  rintro _ ⟨l, ⟨hl0, hli⟩, rfl⟩
  have hlt1 : 0 < azim 0 e v ((rhoNode1_p2 FF)^[l] v) := by
    have := hmono 0 l hl0 (by omega) (by omega); rwa [Function.iterate_zero_apply, azim_self] at this
  have hlt2 : azim 0 e v ((rhoNode1_p2 FF)^[l] v) < Real.pi := hpi ▸ hmono l i hli hiV le_rfl
  have hsinpos := Real.sin_pos_of_pos_of_lt_pi hlt1 hlt2
  obtain ⟨α, β, hzab⟩ := Submodule.mem_span_pair.mp (la5_affSpan_origin_mem_span (hsubP (hUsub l hli.le)))
  obtain ⟨c, hc, hsin⟩ := sin_azim_cross_combo hchar.2.2 rfl
    (hnc0e v (hUsub 0 (Nat.zero_le _))) (hnc0e _ (hUsub l hli.le)) hzab.symm
  have hβ : 0 < β := by nlinarith
  exact (affGt_pair_iff (v0 := (0 : V3)) (v1 := v) (x := rhoNode1_p2 FF v)
    (Ne.symm (hVne0 v hvV)) (hVne0 _ (LOCAL_FAN_ITER_RHO_NODE_IN_V hlo hvV 1)) hchar.1).mpr
    ⟨β, hβ, α, by dsimp only; rw [sub_zero, sub_zero, ← hzab]; module⟩

theorem LOOP_SET_ITER_CARD_ID {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ v ∈ V, orbitF_p2 f v = V) {v : α} (hv : v ∈ V) : f^[V.ncard] v = v := by
  obtain ⟨_, -, hpx, -, -, hcard⟩ := la5_orbit_cycle horb hv
  rwa [hcard]

theorem LOFA_IMP_ITER_RHO_NODE_ID (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (rhoNode1_p2 FF)^[V.ncard] v = v :=
  LOOP_SET_ITER_CARD_ID (fun _ hu => LOCAL_FAN_ORBIT_MAP_V h hu) hv

theorem CONV_SUBSET_AFF_GE {S SS : Set V3} (hS : S.Finite) (hSS : SS.Finite) :
    convexHull ℝ SS ⊆ (affGe S SS : Set V3) :=
  convexHull_min (fun w hw => by
    have hfin : (S ∪ SS).Finite := hS.union hSS
    have hmem : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Or.inr hw)
    refine ⟨fun z => if z = w then 1 else 0, hfin, ?_, fun z _ => by by_cases hz : z = w <;> simp [hz], ?_⟩
    · rw [Finset.sum_eq_single_of_mem w hmem (fun _ _ hu => by simp [hu])]; simp
    · rw [Finset.sum_eq_single_of_mem w hmem (fun _ _ hu => by simp [hu])]; simp) Affsign_convex

theorem CONV0_SUBSET_AFF_GT {S SS : Set V3} (hS : S.Finite) :
    conv0_p2 SS ⊆ (affGt S SS : Set V3) := fun _ hv =>
  affsign_mono hv subset_rfl (fun _ hw => Or.inr (hw.resolve_left (Set.notMem_empty _)))
    (hS.union (hv.choose_spec.choose.subset (by simp)))

theorem collinear_fan22 (x v u : V3) :
    Collinear ℝ ({x, v, u} : Set V3) ↔ u ∈ (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∨ x = v :=
  collinear_triple_iff

theorem AFF_GT_MONO {X Y S : Set V3} (hS : S ⊆ Y) :
    affGt X Y ⊆ affGt (X ∪ S) (Y \ S) := fun _ hv => by
  have hfin := hv.choose_spec.choose
  refine affsign_mono hv Set.sdiff_subset (fun w hw => ?_)
    (((hfin.subset Set.subset_union_left).union ((hfin.subset Set.subset_union_right).subset hS)).union
      ((hfin.subset Set.subset_union_right).subset Set.sdiff_subset))
  rcases hw with hw | hw
  · exact Or.inl (Or.inl hw)
  · by_cases hws : w ∈ S
    · exact Or.inl (Or.inr hws)
    · exact Or.inr ⟨hw, hws⟩

theorem AFF_GT_SUB_AFF_UNION (X Y : Set V3) :
    affGt X Y ⊆ (affineSpan ℝ (X ∪ Y) : Set V3) := by
  rintro v ⟨f, hfin, rfl, -, hone⟩
  have hsum1 : ∑ w ∈ hfin.toFinset.attach, f (w : V3) = 1 := by rw [Finset.sum_attach]; exact hone
  have hmem := affineCombination_mem_affineSpan hsum1 (fun w : ↥hfin.toFinset => (w : V3))
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1,
    Finset.sum_attach (s := hfin.toFinset) (f := fun w : V3 => f w • w),
    Subtype.range_coe_subtype] at hmem
  rwa [show ({x | x ∈ hfin.toFinset} : Set V3) = X ∪ Y from hfin.coe_toFinset] at hmem

theorem SIN_AZIM_NEG_PI_LT (x y u v : V3) :
    Real.sin (azim x y u v) < 0 ↔ Real.pi < azim x y u v := by
  constructor
  · intro h; by_contra hcon; push Not at hcon
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (azim_nonneg x y u v) hcon]
  · intro h
    have h3 : 0 < Real.sin (azim x y u v - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [azim_lt_two_pi x y u v])
    have h4 : Real.sin (azim x y u v) = -Real.sin (azim x y u v - Real.pi) := by
      rw [Real.sin_sub]; simp
    linarith

theorem la5_affComb3_in_span {t a b c : V3} {α β γ : ℝ} (hsum : α + β + γ = 1)
    (ht : t = α • a + β • b + γ • c) {S : AffineSubspace ℝ V3}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : t ∈ S := by
  have hdir : (t -ᵥ c : V3) ∈ S.direction := by
    have h1 : (t -ᵥ c : V3) = α • (a -ᵥ c) + β • (b -ᵥ c) := by
      rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, ht, show γ = 1 - α - β by linarith]; module
    rw [h1]
    exact S.direction.add_mem (S.direction.smul_mem α (AffineSubspace.vsub_mem_direction ha hc))
      (S.direction.smul_mem β (AffineSubspace.vsub_mem_direction hb hc))
  simpa using AffineSubspace.vadd_mem_of_mem_direction hdir hc

theorem NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, w = (rhoNode1_p2 FF)^[i] v ∧ i + 1 < V.ncard ∧
      ¬((rhoNode1_p2 FF)^[i + 1] v ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3)) := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  obtain ⟨h0c, -⟩ := LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl
  have hvV : v ∈ V := hl.2.1 (by simp)
  have hwV : w ∈ V := hl.2.1 (by simp)
  have hVne0 : ∀ z ∈ V, z ≠ 0 := FAN_IMP_V_DIFF (la5_FAN_of_localFan hlo)
  have hcharV := LOCAL_FAN_CHARACTER_OF_RHO_NODE hlo hvV
  obtain ⟨i, hiV, harc⟩ := LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT h hl
  have hi1 : i + 1 < V.ncard := by
    by_contra hcon
    have hEq : i + 1 = V.ncard := by omega
    have hrhow : rhoNode1_p2 FF w = v := by
      have hiter : (rhoNode1_p2 FF)^[i + 1] v = v := by rw [hEq]; exact LOFA_IMP_ITER_RHO_NODE_ID hlo hvV
      rw [harc.1]
      exact (Function.iterate_succ_apply' (rhoNode1_p2 FF) i v).symm.trans hiter
    exact (LOCAL_FAN_CHARACTER_OF_RHO_NODE hlo hwV).2.2
      (hrhow ▸ (la5_collinear3_swap23 (a := (0 : V3)) (b := v) (c := w)).mp hl.2.2.2)
  refine ⟨i, harc.1, hi1, fun hmemGT => ?_⟩
  obtain ⟨β, hβpos, α, hα⟩ := (affGt_pair_iff (v0 := (0 : V3)) (v1 := v)
    (x := rhoNode1_p2 FF v) (Ne.symm (hVne0 v hvV))
    (hVne0 _ (LOCAL_FAN_ITER_RHO_NODE_IN_V hlo hvV 1)) hcharV.1).mp hmemGT
  simp only [sub_zero] at hα
  set e : V3 := WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ))
  set U : Set V3 := {(rhoNode1_p2 FF)^[n] v | n ≤ i + 1}
  set P : Set V3 := (affineSpan ℝ ({(0 : V3), v, rhoNode1_p2 FF v} : Set V3) : Set V3)
  have hUsub : ∀ m ≤ i + 1, (rhoNode1_p2 FF)^[m] v ∈ U := fun m hm => ⟨m, hm, rfl⟩
  have h0P : (0 : V3) ∈ P := mem_affineSpan ℝ (by simp)
  have hsubP : U ⊆ P := by
    rintro _ ⟨m, hm, rfl⟩
    rcases eq_or_lt_of_le hm with rfl | hmlt
    · exact la5_affComb3_in_span (a := (0 : V3)) (b := v) (c := rhoNode1_p2 FF v)
        (α := 1 - β - α) (β := α) (γ := β) (by ring) (by rw [hα]; module)
        (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp))
    · exact HALF_CIRCULAR_IN_PLANE h hl hiV harc.1 ⟨m, by omega, rfl⟩
  have hPplane : plane_p2 P := ⟨0, v, rhoNode1_p2 FF v, hcharV.2.2, rfl⟩
  have hnc := CYCLIC_SET_IMP_NOT_COLLINEAR (LOCAL_FAN_IMP_CYCLIC_SET hlo hvV rfl hPplane h0P hsubP rfl)
  have hmono := RHO_NODE1_MONO_WITH_AZIM hlo hvV rfl hPplane h0P hsubP rfl
  have hnc0e : ∀ z ∈ U, ¬ Collinear3 0 e z := fun z hz hc =>
    hnc z hz ((la5_collinear3_rotate (a := e) (b := z) (c := (0 : V3))).mp
      ((la5_collinear3_rotate (a := (0 : V3)) (b := e) (c := z)).mp hc))
  have hpi : azim 0 e v ((rhoNode1_p2 FF)^[i] v) = Real.pi :=
    IN_CONV0_IMP_AZIM_PI (fun hc => hnc0e v (hUsub 0 (Nat.zero_le _))
      ((la5_collinear3_swap23 (a := (0 : V3)) (b := v) (c := e)).mp hc)) (harc.1 ▸ h0c)
  have hsinNeg : Real.sin (azim 0 e v ((rhoNode1_p2 FF)^[i + 1] v)) < 0 :=
    (SIN_AZIM_NEG_PI_LT _ _ _ _).mpr (hpi ▸ hmono i (i + 1) (by omega) hi1 le_rfl)
  obtain ⟨c, hc, hsin⟩ := sin_azim_cross_combo hcharV.2.2 rfl
    (hnc0e v (hUsub 0 (Nat.zero_le _))) (hnc0e _ (hUsub (i + 1) le_rfl)) (by rw [hα]; abel)
  nlinarith

theorem FOR_AFF_GT_NOT_INTERSECTION {x y u v : V3} {a1 b1 a2 b2 t tt : ℝ}
    (h : a1 • x + b1 • y + t • u = a2 • x + b2 • y + tt • v)
    (ht : 0 < t) (htt : 0 < tt)
    (hs1 : a1 + b1 + t = 1) (hs2 : a2 + b2 + tt = 1) :
    u = ((a2 - a1) / t) • x + ((b2 - b1) / t) • y + (tt / t) • v ∧
      (a2 - a1) / t + (b2 - b1) / t + tt / t = 1 ∧ 0 < tt / t := by
  have h2 : t • u = (a2 - a1) • x + (b2 - b1) • y + tt • v := by linear_combination (norm := module) h
  refine ⟨?_, by field_simp; linarith, div_pos htt ht⟩
  rw [← inv_smul_smul₀ ht.ne' u, h2, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]

theorem NOT_COLL_RHONODE_SND_POINT {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) : ¬ Collinear ℝ ({0, v, rhoNode1_p2 FF w} : Set V3) := by
  have h0c := (LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).1
  obtain ⟨hlo, hFAN0⟩ := CVLF_LF_F h
  have hvV : v ∈ V := hl.2.1 (by simp)
  have hwV : w ∈ V := hl.2.1 (by simp)
  have hEq : (affineSpan ℝ ({0, v} : Set V3) : Set V3) = (affineSpan ℝ ({0, w} : Set V3) : Set V3) := by
    rw [Set.pair_comm (0 : V3) v, ← IN_CONV0_IMP_AFF_EQ h0c, Set.pair_comm v w,
      IN_CONV0_IMP_AFF_EQ (la5_conv02_comm ▸ h0c), Set.pair_comm w 0]
  rw [collinear_fan22]
  rintro (hrin | h0v)
  · exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 hlo hwV
      ((collinear_fan22 0 w _).mpr (Or.inl (hEq ▸ hrin)))
  · exact hFAN0.2.2.2.1 (h0v ▸ hvV)

theorem la5_affGt212_extract {x y z u : V3}
    (hu : u ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    ∃ gx gy gz : ℝ, 0 < gz ∧ gx + gy + gz = 1 ∧ u = gx • x + gy • y + gz • z := by
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := hu
  have hposz : 0 < f z := hpos z rfl
  by_cases hxy : x = y
  · subst hxy
    by_cases hxz : x = z
    · subst hxz
      have hEq : hfin.toFinset = {x} := by ext w; simp
      rw [hEq, Finset.sum_singleton] at hvec hone
      exact ⟨0, 0, f x, hposz, by linarith, by simpa using hvec⟩
    · have hEq : hfin.toFinset = {x, z} := by ext w; simp; tauto
      rw [hEq, Finset.sum_pair hxz] at hvec hone
      exact ⟨f x, 0, f z, hposz, by linarith, by simpa using hvec⟩
  · by_cases hxz : x = z
    · subst hxz
      have hEq : hfin.toFinset = {x, y} := by ext w; simp
      rw [hEq, Finset.sum_pair hxy] at hvec hone
      exact ⟨0, f y, f x, hposz, by linarith, by rw [hvec]; module⟩
    · by_cases hyz : y = z
      · subst hyz
        have hEq : hfin.toFinset = {x, y} := by ext w; simp
        rw [hEq, Finset.sum_pair hxy] at hvec hone
        exact ⟨f x, 0, f y, hposz, by linarith, by simpa using hvec⟩
      · have hEq : hfin.toFinset = {x, y, z} := by ext w; simp; tauto
        have hxnm : x ∉ ({y, z} : Finset V3) := by simp [hxy, hxz]
        rw [hEq, Finset.sum_insert hxnm, Finset.sum_pair hyz] at hvec hone
        exact ⟨f x, f y, f z, hposz, by linarith, by rw [hvec]; abel⟩

theorem NOT_INTERSECTION_BWT_AFF_GTS {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    affGt ({0, v} : Set V3) ({rhoNode1_p2 FF w} : Set V3) ∩
      affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) = ∅ := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hVne0 : ∀ z ∈ V, z ≠ 0 := FAN_IMP_V_DIFF (la5_FAN_of_localFan hlo)
  have hvV : v ∈ V := hl.2.1 (by simp)
  obtain ⟨i, hiV, -, hnmem⟩ := NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT h hl
  refine Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ => ?_
  obtain ⟨t1', t2', t3', ht3', hsum', hxw⟩ := la5_affGt212_extract hx1
  obtain ⟨t1, t2, t3, ht3, hsum, hxv2⟩ := la5_affGt212_extract hx2
  obtain ⟨hrw, -, hcoeff⟩ := FOR_AFF_GT_NOT_INTERSECTION (hxw.symm.trans hxv2) ht3' ht3 hsum' hsum
  have hrhow : rhoNode1_p2 FF w = (rhoNode1_p2 FF)^[i + 1] v :=
    hiV ▸ (Function.iterate_succ_apply' (rhoNode1_p2 FF) i v).symm
  refine hnmem (hrhow ▸ (affGt_pair_iff (v0 := (0 : V3)) (v1 := v) (x := rhoNode1_p2 FF v)
    (Ne.symm (hVne0 v hvV)) (hVne0 _ (LOCAL_FAN_ITER_RHO_NODE_IN_V hlo hvV 1))
    (LOCAL_FAN_CHARACTER_OF_RHO_NODE hlo hvV).1).mpr
    ⟨t3 / t3', hcoeff, (t2 - t2') / t3', by rw [hrw, sub_zero, sub_zero]; module⟩)

theorem LUNAR_COMM (v w : V3) (V : Set V3) (E : Set (Set V3)) :
    lunar_p2 v w V E ↔ lunar_p2 w v V E := by
  unfold lunar_p2
  rw [Set.pair_comm v w, ne_comm]

end Kepler.Text
