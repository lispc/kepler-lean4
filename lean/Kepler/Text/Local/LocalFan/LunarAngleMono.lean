-- Consolidated from: LunarHalfCircle, LunarAngleMono
module

public import Kepler.Text.Local.LocalFan.CircularFan
public import Mathlib.Geometry.Euclidean.Inversion.Basic

@[expose] public section

/-! ### Section: `LunarHalfCircle` -/
section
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
end

/-! ### Section: `LunarAngleMono` -/
section
/-!
# Lunar Interior Angle Equality and Fan Determination (`local_lemmas.hl` Part 7, `HKIRPEP`)
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

private theorem affsign_insert {sgn : ℝ → Prop} {s t : Set V3} {p q : V3}
    (h : Affsign sgn s t p) : Affsign sgn (insert q s) t p := by
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := h
  have hfin2 : (insert q s ∪ t : Set V3).Finite := by rw [Set.insert_union]; exact hfin.insert q
  have hT2 : hfin2.toFinset = insert q hfin.toFinset := by ext; simp; tauto
  by_cases hq : q ∈ s ∪ t
  · refine ⟨f, hfin2, ?_, hpos, ?_⟩
    · rwa [hT2, Finset.insert_eq_of_mem (hfin.mem_toFinset.mpr hq)]
    · rwa [hT2, Finset.insert_eq_of_mem (hfin.mem_toFinset.mpr hq)]
  · have hqT : q ∉ hfin.toFinset := hfin.mem_toFinset.not.mpr hq
    have hpt : ∀ w ∈ hfin.toFinset, (if w = q then (0 : ℝ) else f w) = f w := fun w hw =>
      ite_eq_right fun (he : w = q) => hq (he ▸ hfin.mem_toFinset.mp hw)
    refine ⟨fun w => if w = q then (0 : ℝ) else f w, hfin2, ?_, ?_, ?_⟩
    · rw [hT2, Finset.sum_insert hqT]; dsimp only
      rw [ite_eq_left rfl, zero_smul, zero_add,
          Finset.sum_congr rfl fun w hw => by rw [hpt w hw]]; exact hvec
    · intro w hw; dsimp only; rw [ite_eq_right fun (he : w = q) => hq (Or.inr (he ▸ hw))]; exact hpos w hw
    · rw [hT2, Finset.sum_insert hqT, ite_eq_left rfl, zero_add,
          Finset.sum_congr rfl fun w hw => hpt w hw]; exact hone

private theorem solve_third {x y z a : V3} {fx fy fz : ℝ} (hfz : fz ≠ 0)
    (hvec : a = fx • x + fy • y + fz • z) :
    z = (1 / fz) • a + (-(fx / fz)) • x + (-(fy / fz)) • y := by
  have h1 : (1 / fz) • (fx • x) = (fx / fz) • x := by rw [smul_smul]; field_simp
  have h2 : (1 / fz) • (fy • y) = (fy / fz) • y := by rw [smul_smul]; field_simp
  rw [hvec, smul_add, smul_add, h1, h2, neg_smul, neg_smul, smul_smul, div_mul_cancel₀ _ hfz, one_smul]
  abel

private theorem affGt212_intro {x y z u : V3} {gx gy gz : ℝ} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hgz : 0 < gz) (hsum : gx + gy + gz = 1)
    (hu : u = gx • x + gy • y + gz • z) :
    u ∈ affGt ({x, y} : Set V3) ({z} : Set V3) := by
  have hfin : (({x, y} : Set V3) ∪ {z}).Finite := by simp
  have hEq : hfin.toFinset = ({x, y, z} : Finset V3) := by ext; simp; tauto
  refine ⟨fun w => if w = x then gx else if w = y then gy else gz, hfin, ?_, ?_, ?_⟩
  · rw [hEq, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    simp only [ite_true, ite_eq_right hxy.symm, ite_eq_right hxz.symm, ite_eq_right hyz.symm]
    rw [hu, add_assoc]
  · rintro _ rfl; simp only [ite_eq_right hxz.symm, ite_eq_right hyz.symm]; exact hgz
  · rw [hEq, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    simp only [ite_true, ite_eq_right hxy.symm, ite_eq_right hxz.symm, ite_eq_right hyz.symm]
    rw [← hsum, add_assoc]

theorem CONV0_AFF_GT_EQ {a b x v : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3))
    (hcol : ¬ Collinear ℝ ({a, x, v} : Set V3)) :
    affGt ({x, a} : Set V3) ({v} : Set V3) = affGt ({x, a, b} : Set V3) ({v} : Set V3) := by
  rw [show ({x, a, b} : Set V3) = insert b ({x, a} : Set V3) by ext; simp; tauto]
  ext u; refine ⟨affsign_insert, fun hu => ?_⟩
  by_cases hbx : b = x
  · rwa [hbx, Set.insert_eq_of_mem (by simp)] at hu
  by_cases hba : b = a
  · rwa [hba, Set.insert_eq_of_mem (by simp)] at hu
  obtain ⟨α, β, _, hβ, hsum, hxab⟩ := la5_conv02_extract hx
  have hβ0 : β ≠ 0 := hβ.ne'
  have hbdec : b = (1 / β) • x + (-(α / β)) • a := by
    have h1 : (1 / β) • (α • a) = (α / β) • a := by rw [smul_smul]; field_simp
    rw [hxab, smul_add, h1, neg_smul, smul_smul, div_mul_cancel₀ _ hβ0, one_smul]; abel
  have hxa : x ≠ a := fun h => hcol (collinear_triple_iff.mpr (Or.inr h.symm))
  have hxv : x ≠ v := fun h => hcol (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  have hav : a ≠ v := fun h => hcol (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  have hsum2 : -(α / β) + 1 / β = 1 := by field_simp; linarith
  have hbv : b ≠ v := fun h => hcol (collinear_triple_iff.mpr (Or.inl
    (la5_affComb_mem_affSpan hsum2 (by rw [← h, hbdec]; abel))))
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := hu
  have hT1 : hfin.toFinset = ({x, a, b, v} : Finset V3) := by ext; simp; tauto
  have hfin2 : (({x, a} : Set V3) ∪ {v}).Finite := by simp
  have hT2 : hfin2.toFinset = ({x, a, v} : Finset V3) := by ext; simp; tauto
  rw [hT1, Finset.sum_insert (by simp [hxa, Ne.symm hbx, hxv]),
      Finset.sum_insert (by simp [Ne.symm hba, hav]),
      Finset.sum_insert (by simp [hbv]), Finset.sum_singleton] at hvec hone
  let g : V3 → ℝ := fun w => if w = x then f w + f b / β
    else if w = a then f w + -(f b * α / β) else f w
  have gx : g x = f x + f b / β := by simp [g]
  have ga : g a = f a + -(f b * α / β) := by simp [g, hxa.symm]
  have gv : g v = f v := by simp [g, hxv.symm, hav.symm]
  have key : ∀ r : ℝ, r • b = (r / β) • x + (-(r * α / β)) • a := fun r => by
    rw [hbdec, smul_add, smul_smul, smul_smul,
        show r * (1 / β) = r / β by field_simp, show r * (-(α / β)) = -(r * α / β) by field_simp]
  refine ⟨g, hfin2, ?_, ?_, ?_⟩
  · rw [hT2, Finset.sum_insert (by simp [hxa, hxv]), Finset.sum_insert (by simp [hav]),
        Finset.sum_singleton, gx, ga, gv, hvec, key (f b)]; module
  · intro w hw; rw [Set.mem_singleton_iff.1 hw, gv]; exact hpos v (by simp)
  · rw [hT2, Finset.sum_insert (by simp [hxa, hxv]), Finset.sum_insert (by simp [hav]),
        Finset.sum_singleton, gx, ga, gv]
    have : f b / β + -(f b * α / β) = f b := by
      rw [show f b / β + -(f b * α / β) = f b * (1 - α) / β by ring,
          show 1 - α = β by linarith, mul_div_cancel_right₀ _ hβ0]
    linarith

theorem AFF_GT_SAME_WITH_ENDS {v w : V3} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    affGt ({0, v} : Set V3) ({rhoNode1_p2 FF w} : Set V3) =
      affGt ({0, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) := by
  have h0c : (0 : V3) ∈ conv0_p2 ({v, w} : Set V3) := (LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).1
  have hnc1 : ¬ Collinear ℝ ({v, (0 : V3), rhoNode1_p2 FF w} : Set V3) := by
    rw [show ({v, (0 : V3), rhoNode1_p2 FF w} : Set V3) = {0, v, rhoNode1_p2 FF w} by ext; simp; tauto]
    exact NOT_COLL_RHONODE_SND_POINT h hl
  have hnc2 : ¬ Collinear ℝ ({w, (0 : V3), rhoNode1_p2 FF w} : Set V3) := by
    rw [show ({w, (0 : V3), rhoNode1_p2 FF w} : Set V3) = {0, w, rhoNode1_p2 FF w} by ext; simp; tauto]
    exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 (CVLF_LF_F h).1 (hl.2.1 (by simp))
  have e_a := CONV0_AFF_GT_EQ h0c hnc1
  have e_b := CONV0_AFF_GT_EQ (show (0 : V3) ∈ conv0_p2 ({w, v} : Set V3) by
    rwa [Set.pair_comm]) hnc2
  rw [e_a, e_b, show ({(0 : V3), v, w} : Set V3) = {0, w, v} by ext; simp; tauto]

theorem USEFULL_THHM {b c z w : V3} (h1 : z ∈ affineSpan ℝ ({b, c} : Set V3))
    (h2 : z ∈ affGt ({b, c} : Set V3) ({w} : Set V3)) :
    w ∈ affineSpan ℝ ({b, c} : Set V3) := by
  obtain ⟨gx, gy, gw, hgw, hsum, hvec⟩ := la5_affGt212_extract h2
  have hgw0 : gw ≠ 0 := hgw.ne'
  exact la5_affComb3_in_span (by field_simp; linarith) (solve_third hgw0 hvec)
    h1 (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp))

theorem COLL_IN_AFF_GT_TOO {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    ¬ Collinear ℝ ({x, y, a} : Set V3) := fun hcol2 =>
  (collinear_triple_iff.mp hcol2).elim
    (fun hmem => hcol (collinear_triple_iff.mpr (Or.inl (USEFULL_THHM hmem ha))))
    (fun hxy => hcol (collinear_triple_iff.mpr (Or.inr hxy)))

theorem AFF_GT_IN_IMP_SUBSET {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    affGt ({x, y} : Set V3) ({a} : Set V3) ⊆ affGt ({x, y} : Set V3) ({z} : Set V3) := by
  have hxy : x ≠ y := fun h => hcol (collinear_triple_iff.mpr (Or.inr h))
  have hxz : x ≠ z := fun h => hcol (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  have hyz : y ≠ z := fun h => hcol (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  intro u hu
  obtain ⟨fx, fy, fz, hfz, hf, hfa⟩ := la5_affGt212_extract ha
  obtain ⟨gx, gy, ga, hga, hg, hua⟩ := la5_affGt212_extract hu
  exact affGt212_intro hxy hxz hyz (gx := gx + ga * fx) (gy := gy + ga * fy) (gz := ga * fz)
    (mul_pos hga hfz) (by nlinarith) (by rw [hua, hfa]; module)

theorem FOR_AFF_GT_NOT_INTERSECTION2 {x y u v : V3} {a1 b1 t : ℝ}
    (h : a1 • x + b1 • y + t • u = v) (ht : 0 < t) (hs : a1 + b1 + t = 1) :
    u = ((0 - a1) / t) • x + ((0 - b1) / t) • y + (1 / t) • v ∧
      (0 - a1) / t + (0 - b1) / t + 1 / t = 1 ∧ 0 < 1 / t :=
  FOR_AFF_GT_NOT_INTERSECTION (a2 := 0) (b2 := 0) (tt := 1)
    (by simpa [mul_zero, zero_add] using h) ht (by norm_num) hs (by norm_num)

theorem INVS_IN_AFF_GT {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    z ∈ affGt ({x, y} : Set V3) ({a} : Set V3) := by
  have hcol2 := COLL_IN_AFF_GT_TOO hcol ha
  have hxy : x ≠ y := fun h => hcol (collinear_triple_iff.mpr (Or.inr h))
  have hxa : x ≠ a := fun h => hcol2 (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  have hya : y ≠ a := fun h => hcol2 (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  obtain ⟨fx, fy, fz, hfz, hf, hfa⟩ := la5_affGt212_extract ha
  have hfz0 : fz ≠ 0 := hfz.ne'
  exact affGt212_intro hxy hxa hya (gx := -(fx / fz)) (gy := -(fy / fz)) (gz := 1 / fz)
    (by positivity) (by field_simp; linarith) (by rw [solve_third hfz0 hfa]; abel)

theorem COLL_IN_AFF_GT_AFF_GT_EQ {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    affGt ({x, y} : Set V3) ({z} : Set V3) = affGt ({x, y} : Set V3) ({a} : Set V3) :=
  subset_antisymm
    (AFF_GT_IN_IMP_SUBSET (COLL_IN_AFF_GT_TOO hcol ha) (INVS_IN_AFF_GT hcol ha))
    (AFF_GT_IN_IMP_SUBSET hcol ha)

private theorem lunar_idx_ne_zero_one {v w : V3} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E)
    {i : ℕ} (hiw : w = (rhoNode1_p2 FF)^[i] v) : ¬(i = 0) ∧ ¬(i = 1) :=
  ⟨fun h0 => hl.2.2.1 (by simpa [h0] using hiw.symm),
   fun h1 => (LOCAL_FAN_CHARACTER_OF_RHO_NODE (CVLF_LF_F h).1 (hl.2.1 (Set.mem_insert v {w}))).2.2
     (by rw [show rhoNode1_p2 FF v = w by simpa [h1] using hiw.symm]; exact hl.2.2.2)⟩

theorem NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT2 {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, w = (rhoNode1_p2 FF)^[i] v ∧ i + 1 < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧
      ¬((rhoNode1_p2 FF)^[i + 1] v ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3)) := by
  obtain ⟨i, hiV, hi1, hnmem⟩ := NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT h hl
  have ⟨h0, h1⟩ := lunar_idx_ne_zero_one h hl hiV
  exact ⟨i, hiV, hi1, h0, h1, hnmem⟩

theorem LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, i < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧ w = (rhoNode1_p2 FF)^[i] v ∧
      ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) ⊆
        affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) := by
  obtain ⟨i, hiV, hiw, harc⟩ := LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT h hl
  have ⟨h0, h1⟩ := lunar_idx_ne_zero_one h hl hiw
  exact ⟨i, hiV, h0, h1, hiw, harc⟩

theorem IVS_RHO_IDD (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ivsRhoNode1_p2 FF (rhoNode1_p2 FF v) = v :=
  RHO_NODE_INVERSE_POINT ((LOCAL_FAN_RHO_NODE_PROS h).1 v hv) fun _ww hww =>
    (LOFA_IMP_BIJ_VV h).2.1 (LOCAL_FAN_IMP_IN_V h hww hww).1 hv
      (congrArg Prod.snd ((LOCAL_FAN_RHO_NODE_PROS h).2 _ hww)).symm

theorem ITER_CARD_MINUS1_EQ_IVS_RN1 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (rhoNode1_p2 FF)^[V.ncard - 1] v = ivsRhoNode1_p2 FF v := by
  have h1 : 0 < V.ncard := Nat.pos_of_ne_zero fun h0 =>
    Set.notMem_empty v ((Set.ncard_eq_zero (hs := (la5_FAN_of_localFan h).2.2.1.1)).mp h0 ▸ hv)
  have hvv := LOCAL_FAN_ORBIT_MAP_VITER h hv (V.ncard - 1)
  have hrv : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] v) = v := by
    rw [← Function.iterate_succ_apply' (rhoNode1_p2 FF), show (V.ncard - 1).succ = V.ncard by omega]
    exact LOFA_IMP_ITER_RHO_NODE_ID h hv
  exact (hrv ▸ IVS_RHO_IDD h hvv).symm

theorem AFF_IVS_RHO_NODE_EQQ {v w : V3} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    affGt ({0, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) =
      affGt ({0, v} : Set V3) ({ivsRhoNode1_p2 FF v} : Set V3) := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  obtain ⟨i, -, hi0, hi1, hiw, harc⟩ :=
    LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 h ((LUNAR_COMM v w V E).mp hl)
  have hrho : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[i - 1] w) = v := by
    rw [← Function.iterate_succ_apply' (rhoNode1_p2 FF), show (i - 1).succ = i by omega]; exact hiw.symm
  have hivs : ivsRhoNode1_p2 FF v = (rhoNode1_p2 FF)^[i - 1] w :=
    hrho ▸ IVS_RHO_IDD hlo (LOCAL_FAN_ORBIT_MAP_VITER hlo (hl.2.1 (by simp)) (i - 1))
  have hmem : ivsRhoNode1_p2 FF v ∈ affGt ({0, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) :=
    hivs ▸ harc ⟨i - 1, ⟨by omega, by omega⟩, rfl⟩
  rw [← AFF_GT_SAME_WITH_ENDS h hl]
  exact COLL_IN_AFF_GT_AFF_GT_EQ (NOT_COLL_RHONODE_SND_POINT h hl)
    (by rw [AFF_GT_SAME_WITH_ENDS h hl]; exact hmem)

theorem LOFA_IMP_LT_CARD_SET_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    {(rhoNode1_p2 FF)^[n] v | n < V.ncard} = V :=
  LOOP_SET_DETER_FIRTS_ELMS (fun _u hu => LOCAL_FAN_ORBIT_MAP_V h hu) v hv

theorem NOT_COLL_IMP_NOT_AFF_SUB {x y z v : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (hv : v ∈ affineSpan ℝ ({x, y} : Set V3)) :
    ¬(v ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) := fun hmem =>
  hcol (collinear_triple_iff.mpr (Or.inl (USEFULL_THHM hv hmem)))

theorem HALP_CIRCLE_IS_INTERSECTION {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, i < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧ w = (rhoNode1_p2 FF)^[i] v ∧
      ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) =
        affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) ∩ V := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hlswap := (LUNAR_COMM v w V E).mp hl
  have hvV : v ∈ V := hl.2.1 (by simp)
  obtain ⟨i', hiV', hi0', hi1', hiw', harc'⟩ := LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 h hl
  obtain ⟨i, hiV, hi0, hi1, hiw, harc⟩ := LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 h hlswap
  refine ⟨i', hiV', hi0', hi1', hiw', subset_antisymm
    (fun x ⟨l, hl', hx⟩ => ⟨harc' ⟨l, hl', hx⟩, hx ▸ LOCAL_FAN_ORBIT_MAP_VITER hlo hvV l⟩)
    (fun x ⟨hxgt, hxV⟩ => ?_)⟩
  have hxmem : x ∈ ({(rhoNode1_p2 FF)^[n] v | n < V.ncard} : Set V3) := by
    rw [LOFA_IMP_LT_CARD_SET_V hlo hvV]; exact hxV
  obtain ⟨n, hnV, hnx⟩ := hxmem
  by_cases hn0 : n = 0
  · have hvx : x = v := by rw [hn0] at hnx; simpa using hnx.symm
    rw [hvx] at hxgt
    exact absurd hxgt
      (NOT_COLL_IMP_NOT_AFF_SUB (LOCAL_FAN_CHARACTER_OF_RHO_NODE2 hlo hvV) (mem_affineSpan _ (by simp)))
  by_cases hni : n = i'
  · have hxw : x = w := hnx.symm.trans (hni ▸ hiw'.symm)
    rw [hxw, ← AFF_GT_SAME_WITH_ENDS h hlswap] at hxgt
    exact absurd hxgt (NOT_COLL_IMP_NOT_AFF_SUB (NOT_COLL_RHONODE_SND_POINT h hlswap) (mem_affineSpan _ (by simp)))
  by_cases hbig : i' < n
  · exfalso
    have hstep : (rhoNode1_p2 FF)^[n - i'] w = x := by
      rw [hiw', ← Function.iterate_add_apply, Nat.sub_add_cancel hbig.le]; exact hnx
    by_cases hlt : n - i' < i
    · have hcap : x ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF w} : Set V3) ∩
          affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) :=
        ⟨(AFF_GT_SAME_WITH_ENDS h hl).symm ▸ harc ⟨n - i', ⟨by omega, hlt⟩, hstep⟩, hxgt⟩
      exact Set.notMem_empty x (NOT_INTERSECTION_BWT_AFF_GTS h hl ▸ hcap)
    · exact LOFA_IMP_DIS_ELMS23 hlo hvV 0 (i + i') (by omega) (by omega)
        (by rw [Function.iterate_add_apply, ← hiw']; exact hiw.symm)
  · exact ⟨n, ⟨by omega, by omega⟩, hnx⟩

theorem CONVEX_LOFA_IMP_INANGLE_LE_PI (h : convexLocalFan_p2 V E FF) {v : V3}
    (hv : v ∈ V) : interiorAngle1_p2 0 FF v ≤ Real.pi := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have haf := (h.2 _ ((LOCAL_FAN_RHO_NODE_PROS hlo).1 v hv)).1
  have hcard := LOFA_CARD_EE_V_1 hlo hv
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V hlo hv
  have hivs : ivsRhoNode1_p2 FF v = vv :=
    PRE_IVS_RHO_NODE1_DETE hlo (hrv ▸ (LOCAL_FAN_RHO_NODE_PROS hlo).1 vv hvv)
  rw [azimInFan_p2, ite_eq_left (by omega : 1 < (EE_p2 v E).ncard),
      LOFA_IMP_EE_TWO_ELMS hlo hvv hrv, ← hivs, AZIM_CYCLE_TWO_POINT_SET] at haf
  exact haf

theorem X_IN_AFF_GT_X {S : Set V3} (hS : S.Finite) (x : V3) :
    x ∈ affGt S ({x} : Set V3) := by
  have hfin : (S ∪ {x} : Set V3).Finite := by simp [hS]
  have hmem : x ∈ hfin.toFinset := by simp
  refine ⟨fun w => if w = x then 1 else 0, hfin, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single_of_mem x hmem fun _ _ hu => by simp [hu]]; simp
  · rintro _ rfl; simp
  · rw [Finset.sum_eq_single_of_mem x hmem fun _ _ hu => by simp [hu]]; simp

theorem IVS_RNODE_IN_AFF_V {v w : V3} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    ivsRhoNode1_p2 FF w ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) :=
  AFF_IVS_RHO_NODE_EQQ h ((LUNAR_COMM v w V E).mp hl) ▸ X_IN_AFF_GT_X (by simp) _

theorem AZIM_LE_PI_EQ_DIHV {a b x y : V3} (h1 : ¬ Collinear ℝ ({a, b, x} : Set V3))
    (h2 : ¬ Collinear ℝ ({a, b, y} : Set V3)) (h : azim a b x y ≤ Real.pi) :
    azim a b x y = dihV a b x y :=
  (lt_or_eq_of_le h).elim (azim_dihv_same h1 h2) fun heq => by
    linarith [azim_dihv_compl h1 h2 heq.ge]

theorem LOFA_IMP_NOT_COLL_IVS (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ¬ Collinear ℝ ({0, v, ivsRhoNode1_p2 FF v} : Set V3) := by
  have h1 : 0 < V.ncard := Nat.pos_of_ne_zero fun h0 =>
    Set.notMem_empty v ((Set.ncard_eq_zero (hs := (la5_FAN_of_localFan h).2.2.1.1)).mp h0 ▸ hv)
  have hvv := LOCAL_FAN_ORBIT_MAP_VITER h hv (V.ncard - 1)
  have hrv : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] v) = v := by
    rw [← Function.iterate_succ_apply' (rhoNode1_p2 FF), show (V.ncard - 1).succ = V.ncard by omega]
    exact LOFA_IMP_ITER_RHO_NODE_ID h hv
  intro hcol
  refine LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h hvv ?_
  rw [hrv, show ({(0 : V3), (rhoNode1_p2 FF)^[V.ncard - 1] v, v} : Set V3) =
      {0, v, (rhoNode1_p2 FF)^[V.ncard - 1] v} by ext; simp; tauto, ITER_CARD_MINUS1_EQ_IVS_RN1 h hv]
  exact hcol

theorem DIHV_NOT_CHANGE {x y v w : V3} {a b c : ℝ} (hc : 0 < c) (hsum : a + b + c = 1) :
    dihV x y (a • x + b • y + c • v) w = dihV x y v w := by
  have hsumv : (a + b + c) • x = (1 : ℝ) • x := by rw [hsum, one_smul]
  have hva : (a • x + b • y + c • v - x : V3) = b • (y - x) + c • (v - x) := by
    linear_combination (norm := module) hsumv
  set VA : V3 := ((y - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (v - x) -
    ((v - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (y - x)
  set VBP : V3 := ((y - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (w - x) -
    ((w - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (y - x)
  have hvap : ((y - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (a • x + b • y + c • v - x) -
      ((a • x + b • y + c • v - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (y - x) = c • VA := by
    rw [hva, show VA = _ from rfl]; simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct]; simp only [smul_eq_mul]; module
  show arcV 0 _ VBP = arcV 0 VA VBP
  rw [hvap, arcV, arcV]
  have hdl : (c • VA).ofLp ⬝ᵥ VBP.ofLp = c * (VA.ofLp ⬝ᵥ VBP.ofLp) := smul_dotProduct c _ _
  simp only [show ((0 : V3) : Fin 3 → ℝ) = 0 from rfl, sub_zero, dist_eq_norm, hdl, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc]
  field_simp

private theorem dihv_swap23 (w0 w1 w2 w3 : V3) : dihV w0 w1 w2 w3 = dihV w0 w1 w3 w2 := by
  simp only [dihV, arcV, dist_zero_right]; congr 1; simp [dotProduct_comm, mul_comm]

private theorem dihv_special_scale {x z w : V3} {t : ℝ} (ht : t ≠ 0) :
    dihV 0 (t • x) z w = dihV 0 x z w := by
  have hsq : 0 < t * t := by nlinarith [sq_pos_of_ne_zero ht]
  have dsl : ∀ (r : ℝ) (a b : V3), (r • a).ofLp ⬝ᵥ b.ofLp = r * (a.ofLp ⬝ᵥ b.ofLp) :=
    fun r a b => smul_dotProduct r _ _
  have dsr : ∀ (a : Fin 3 → ℝ) (r : ℝ) (b : Fin 3 → ℝ), a ⬝ᵥ (r • b) = r * (a ⬝ᵥ b) :=
    fun a r b => by rw [dotProduct_smul, smul_eq_mul]
  have key : ∀ u : V3,
      ((t • x - (0 : V3) : V3).ofLp ⬝ᵥ (t • x - (0 : V3) : V3).ofLp) • (u - (0 : V3)) -
        ((u - (0 : V3)).ofLp ⬝ᵥ (t • x - (0 : V3) : V3).ofLp) • (t • x - (0 : V3)) =
      (t * t) • (((x - (0 : V3) : V3).ofLp ⬝ᵥ (x - (0 : V3) : V3).ofLp) • (u - (0 : V3)) -
        ((u - (0 : V3)).ofLp ⬝ᵥ (x - (0 : V3) : V3).ofLp) • (x - (0 : V3))) := fun u => by
    simp only [sub_zero, WithLp.ofLp_smul, smul_dotProduct, dsr, smul_eq_mul]; module
  show arcV 0 _ _ = arcV 0 _ _
  rw [key z, key w, arcV, arcV]
  simp only [show ((0 : V3) : Fin 3 → ℝ) = 0 from rfl, sub_zero, dist_eq_norm, dsl,
    show ∀ (a : V3) (r : ℝ) (b : V3), a.ofLp ⬝ᵥ (r • b).ofLp = r * (a.ofLp ⬝ᵥ b.ofLp) from
      fun a r b => dsr a.ofLp r b.ofLp,
    norm_smul, Real.norm_eq_abs, abs_of_pos hsq]
  field_simp

theorem LUNAR_IMP_INTERIOR_ANGLE_EQQ {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) : interiorAngle1_p2 0 FF v = interiorAngle1_p2 0 FF w := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  obtain ⟨fv, fw, hfv, hfw, -, hfzero⟩ := la5_conv02_extract (LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).1
  have hstep : ∀ {a b : V3} {fa fb : ℝ}, lunar_p2 a b V E → 0 < fa → 0 < fb → fa • a + fb • b = 0 →
      interiorAngle1_p2 0 FF b = dihV 0 a (rhoNode1_p2 FF a) (rhoNode1_p2 FF b) :=
    fun {a b fa fb} hlab hfa hfb h0 => by
      have hbV : b ∈ V := hlab.2.1 (by simp)
      obtain ⟨gx, gy, gz, hgz, hsum, hib⟩ := la5_affGt212_extract (IVS_RNODE_IN_AFF_V h hlab)
      have hba : fb • b = (-fa) • a := by rw [neg_smul, eq_neg_iff_add_eq_zero]; rw [add_comm]; exact h0
      change azim 0 b (rhoNode1_p2 FF b) (ivsRhoNode1_p2 FF b) = _
      rw [AZIM_LE_PI_EQ_DIHV (LOCAL_FAN_CHARACTER_OF_RHO_NODE2 hlo hbV)
            (LOFA_IMP_NOT_COLL_IVS hlo hbV) (CONVEX_LOFA_IMP_INANGLE_LE_PI h hbV),
          dihv_swap23, ← dihv_special_scale hfb.ne', hba,
          dihv_special_scale (neg_ne_zero.mpr hfa.ne'), hib]
      exact DIHV_NOT_CHANGE hgz hsum
  rw [hstep ((LUNAR_COMM v w V E).mp hl) hfw hfv (by rw [add_comm]; exact hfzero.symm),
      hstep hl hfv hfw hfzero.symm]
  have hv1 : v = (1 / fv) • (fv • v) := by rw [smul_smul, show (1 : ℝ) / fv * fv = 1 by field_simp, one_smul]
  have hvw : fv • v = (-fw) • w := by rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hfzero.symm
  nth_rewrite 2 [hv1]
  rw [hvw, smul_smul, dihv_special_scale (mul_ne_zero (div_ne_zero one_ne_zero hfv.ne') (neg_ne_zero.mpr hfw.ne')),
      dihv_swap23]

theorem HKIRPEP {v w : V3} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    (∀ u ∈ V \ {v, w}, interiorAngle1_p2 0 FF u = Real.pi) ∧
      0 < interiorAngle1_p2 0 FF v ∧
      interiorAngle1_p2 0 FF v ≤ Real.pi ∧
      interiorAngle1_p2 0 FF v = interiorAngle1_p2 0 FF w ∧
      (∃ i : ℕ, i < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧ w = (rhoNode1_p2 FF)^[i] v ∧
        ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) =
          affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) ∩ V) ∧
      (∃ j : ℕ, j < V.ncard ∧ ¬(j = 0) ∧ ¬(j = 1) ∧ v = (rhoNode1_p2 FF)^[j] w ∧
        ((fun l => (rhoNode1_p2 FF)^[l] w) '' {l : ℕ | 0 < l ∧ l < j}) =
          affGt ({0, v} : Set V3) ({ivsRhoNode1_p2 FF v} : Set V3) ∩ V) := by
  have hvV : v ∈ V := hl.2.1 (by simp)
  obtain ⟨j, hjV, hj0, hj1, hjw, hjarc⟩ := HALP_CIRCLE_IS_INTERSECTION h ((LUNAR_COMM v w V E).mp hl)
  exact ⟨fun u hu => ((LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).2 u hu).1,
    INTERIOR_ANGLE1_POS (CVLF_LF_F h).1 hvV, CONVEX_LOFA_IMP_INANGLE_LE_PI h hvV,
    LUNAR_IMP_INTERIOR_ANGLE_EQQ h hl, HALP_CIRCLE_IS_INTERSECTION h hl,
    ⟨j, hjV, hj0, hj1, hjw, (AFF_IVS_RHO_NODE_EQQ h hl) ▸ hjarc⟩⟩

theorem FINITE_CARD1_IMP_SINGLETON {α : Type*} {S : Set α} (hS : S.Finite)
    (h1 : S.ncard = 1) : ∃ x, S = {x} := by
  rw [← Set.encard_eq_one, hS.encard_eq_coe_toFinset_card]
  rw [Set.ncard_eq_toFinset_card S hS] at h1; exact_mod_cast h1

theorem SURJ_IMP_FINITE {α β : Type*} (f : α → β) {A : Set α} {B : Set β}
    (hsurj : ∀ b ∈ B, ∃ a ∈ A, f a = b) (hA : A.Finite) : B.Finite :=
  (hA.image f).subset fun b hb => hsurj b hb

theorem LOFA_V_NOT_EMP (h : localFan_p2 V E FF) : V ≠ ∅ := (la5_FAN_of_localFan h).2.2.1.2

theorem LOCAL_FAN_FINITE_V (h : localFan_p2 V E FF) : V.Finite := (la5_FAN_of_localFan h).2.2.1.1

theorem FIRST_EQ0_LAST_LT_PI (h : convexLocalFan_p2 V E FF) {v0 : V3} (hv0 : v0 ∈ V)
    {k : ℕ} (hk : V.ncard = k) {vv : ℕ → V3} (hvv : ∀ i : ℕ, (rhoNode1_p2 FF)^[i] v0 = vv i)
    {bta : ℕ → ℝ} (hbta : ∀ i : ℕ, azim 0 v0 (vv 1) (vv i) = bta i) :
    bta 1 = 0 ∧ bta (k - 1) ≤ Real.pi := by
  refine ⟨(hbta 1).symm.trans (azim_self 0 v0 (vv 1)), ?_⟩
  have h1 : vv (k - 1) = ivsRhoNode1_p2 FF v0 := by
    rw [← hvv (k - 1), ← hk]; exact ITER_CARD_MINUS1_EQ_IVS_RN1 (CVX_LO_IMP_LO h) hv0
  have h2 : vv 1 = rhoNode1_p2 FF v0 := by simpa using (hvv 1).symm
  rw [← hbta (k - 1), h1, h2]; exact CONVEX_LOFA_IMP_INANGLE_LE_PI h hv0

theorem DETERMINE_WEDGE_IN_FAN (h : localFan_p2 V E FF) {x : V3 × V3} (hx : x ∈ FF) :
    wedgeInFanGe_p2 x E = wedgeGe_p2 0 x.1 x.2
      (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2) := by
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h (LOCAL_FAN_IMP_IN_V h hx hx).1
  have := LOFA_CARD_EE_V_2 h hvv hrv
  rw [wedgeInFanGe_p2, ite_eq_left (by omega)]

theorem LOCAL_FAN_IMP_IN_V2 (h : localFan_p2 V E FF) {d : V3 × V3} (hd : d ∈ FF) :
    d.1 ∈ V ∧ d.2 ∈ V :=
  la5_dart_mem_V h.choose_spec.2.2.2.2.1 (la5_FF_subset_darts h hd)

theorem LOFA_DETERMINE_AZIM_IN_FA (h : localFan_p2 V E FF) {x : V3 × V3} (hx : x ∈ FF) :
    azimInFan_p2 x E = azim 0 x.1 x.2 (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2) := by
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h (LOCAL_FAN_IMP_IN_V h hx hx).1
  have := LOFA_CARD_EE_V_2 h hvv hrv
  rw [azimInFan_p2, ite_eq_left (by omega)]

end Kepler.Text
end
