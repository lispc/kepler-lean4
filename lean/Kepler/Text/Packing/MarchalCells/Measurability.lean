module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Fan.Polytope
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Marchal-Cell Boundedness and Measurability (`URRPHBZ1`)
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

noncomputable def projPoint_p10 (v w : V3) : V3 :=
  ((w ⬝ᵥ v) / (v ⬝ᵥ v)) • v

def betweenP10 (x a b : V3) : Prop := dist a x + dist x b = dist a b

theorem INTER_RCONE_GE_IMP_BETWEEN_PROJ_POINT {a b p : V3} {r : ℝ}
    (hab : ¬(a = b)) (hr : 0 ≤ r)
    (h : p ∈ rconeGe a b r ∩ rconeGe b a r) :
    betweenP10 (projPoint_p10 (b - a) (p - a) + a) a b := by
  set v : V3 := b - a with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have h1i : dist p a * dist b a * r ≤ inner ℝ (p - a) v := by rw [inner_eq_dot]; exact h.1
  have h2i : dist p b * dist a b * r ≤ inner ℝ (p - b) (a - b) := by rw [inner_eq_dot]; exact h.2
  have h2' : inner ℝ (p - b) (a - b) = inner ℝ v v - inner ℝ (p - a) v := by
    rw [show p - b = (p - a) - v by rw [hv]; abel, show a - b = -v by rw [hv]; abel,
        inner_sub_left, inner_neg_right, inner_neg_right]; ring
  have hsq0 : 0 < inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq, sq_pos_iff]; exact norm_ne_zero_iff.mpr hv0
  set t : ℝ := inner ℝ (p - a) v / inner ℝ v v
  have ht0 : 0 ≤ t := div_nonneg (le_trans (by positivity) h1i) hsq0.le
  have ht1 : t ≤ 1 := (div_le_one hsq0).2 (by linarith [show 0 ≤ dist p b * dist a b * r by positivity])
  have hproj : projPoint_p10 v (p - a) = t • v := by simp only [projPoint_p10, ← inner_eq_dot, t]
  have e1 : dist a (t • v + a) = t * ‖v‖ := by
    rw [dist_eq_norm, show a - (t • v + a) = -(t • v) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  have e2 : dist (t • v + a) b = (1 - t) * ‖v‖ := by
    rw [dist_eq_norm, show (t • v + a) - b = -((1 - t) • v) by rw [sub_smul, one_smul, hv]; abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [betweenP10, hproj, e1, e2, dist_eq_norm, hv, norm_sub_rev]; ring

private theorem inter_rcone_ge_le_aux {a b p s : V3} {r : ℝ}
    (hab : ¬(a = b)) (hs : s = midpoint ℝ a b) (hr : 0 < r)
    (hpa : ¬(p = a)) (hpb : ¬(p = b)) (hinv : 1 / 2 ≤ r ^ 2)
    (hmem : p ∈ rconeGe a b r ∩ rconeGe b a r) :
    dist s p ≤ dist s a := by
  set v : V3 := b - a with hv
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
  set A : ℝ := inner ℝ (p - a) v / ‖v‖
  set B : ℝ := ‖v‖ - A
  set hsq : ℝ := ‖p - a‖ ^ 2 - A ^ 2
  have hpa_in : inner ℝ (p - a) v = A * ‖v‖ := (div_mul_cancel₀ _ hnv.ne').symm
  have hpb_in : inner ℝ (p - b) (a - b) = B * ‖v‖ := by
    rw [show p - b = (p - a) - v by rw [hv]; abel, show a - b = -v by rw [hv]; abel,
        inner_sub_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq, hpa_in]
    simp only [B]; ring
  have hA_ge : ‖p - a‖ * r ≤ A := by
    have h1 : dist p a * dist b a * r ≤ inner ℝ (p - a) v := by rw [inner_eq_dot]; exact hmem.1
    rw [dist_eq_norm, dist_eq_norm, hpa_in] at h1
    exact le_of_mul_le_mul_right (by linarith) hnv
  have hB_ge : ‖p - b‖ * r ≤ B := by
    have h2 : dist p b * dist a b * r ≤ inner ℝ (p - b) (a - b) := by rw [inner_eq_dot]; exact hmem.2
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev a b, hpb_in] at h2
    exact le_of_mul_le_mul_right (by linarith) hnv
  have hApos : 0 < A := lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpa)) hr) hA_ge
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpb)) hr) hB_ge
  have hpb_sq : ‖p - b‖ ^ 2 = B ^ 2 + hsq := by
    rw [show p - b = (p - a) - v by rw [hv]; abel, norm_sub_sq_real, hpa_in]; simp only [B, hsq]; ring
  have hcone1 : r ^ 2 * (A ^ 2 + hsq) ≤ A ^ 2 := by
    have h1sq : (‖p - a‖ * r) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hr.le) hA_ge 2
    have : ‖p - a‖ ^ 2 = A ^ 2 + hsq := by simp only [hsq]; ring
    nlinarith
  have hcone2 : r ^ 2 * (B ^ 2 + hsq) ≤ B ^ 2 := by
    have h2sq : (‖p - b‖ * r) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hr.le) hB_ge 2
    nlinarith [hpb_sq]
  have hsq_le_AB : hsq ≤ A * B := by
    have hsqA : hsq ≤ A ^ 2 := by nlinarith
    have hsqB : hsq ≤ B ^ 2 := by nlinarith
    rcases le_total A B with h | h <;> nlinarith
  have hsa : s - a = (1 / 2 : ℝ) • v := by rw [hs, midpoint_sub_left, hv]; norm_num
  have hps_sq : ‖p - s‖ ^ 2 = hsq + ((A - B) / 2) ^ 2 := by
    rw [show p - s = (p - a) - (s - a) by abel, norm_sub_sq_real, hsa, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        real_inner_smul_right, hpa_in]
    simp only [B, hsq]; ring
  have hsa_sq : ‖a - s‖ ^ 2 = ((A + B) / 2) ^ 2 := by
    rw [norm_sub_rev, hsa, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [B]; ring
  have hsq_d : dist s p ^ 2 ≤ dist s a ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev s p, norm_sub_rev s a, hps_sq, hsa_sq]
    nlinarith
  nlinarith [dist_nonneg (x := s) (y := p), dist_nonneg (x := s) (y := a)]

theorem INTER_RCONE_GE_LE_lemma {a b p s : V3} {r : ℝ}
    (hab : ¬(a = b)) (hs : s = midpoint ℝ a b) (hr : 0 < r)
    (hpa : ¬(p = a)) (hpb : ¬(p = b)) (hinv : 1 / 2 ≤ r ^ 2)
    (_hbet : betweenP10 (projPoint_p10 (b - a) (p - a) + a) a s)
    (hmem : p ∈ rconeGe a b r ∩ rconeGe b a r) :
    dist s p ≤ dist s a :=
  inter_rcone_ge_le_aux hab hs hr hpa hpb hinv hmem

private theorem hl_pair (u v : V3) : hl [u, v] = dist u v / 2 := by
  have hset : setOfList [u, v] = ({u, v} : Set V3) := by ext; simp [setOfList]
  have hcc : circumcenter ({u, v} : Set V3) = midpoint ℝ u v := CIRCUMCENTER_2 u v
  have hexi : ∃ c : ℝ, ∀ w ∈ ({u, v} : Set V3), c = dist (circumcenter ({u, v} : Set V3)) w :=
    ⟨dist (midpoint ℝ u v) u, fun w hw => by
      rw [hcc]; rcases hw with rfl | rfl <;> simp⟩
  have key : radV ({u, v} : Set V3) = dist (circumcenter ({u, v} : Set V3)) u :=
    Classical.epsilon_spec hexi u (Set.mem_insert u {v})
  change radV (setOfList [u, v]) = _
  rw [hset, key, hcc]; simp; ring

theorem MCELL_2_PROPERTIES_lemma1 {V : Set V3} {ul : List V3} {p : V3}
    (_hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hp : p ∈ mcell2 V ul) :
    dist (midpoint ℝ (hdV ul) (hdV ul.tail)) p ≤ hl (truncateSimplex 1 ul) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
  have hT : truncateSimplex 1 [u0, u1, u2, u3] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
  have hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
    by_contra hc; rw [mcell2, ite_eq_right hc] at hp; exact hp
  have hcones : p ∈ rconeGe u0 u1 (hl [u0, u1] / Real.sqrt 2) ∩ rconeGe u1 u0 (hl [u0, u1] / Real.sqrt 2) := by
    rw [mcell2, ite_eq_left hcond, hT] at hp; exact hp.1
  change dist (midpoint ℝ u0 u1) p ≤ hl (truncateSimplex 1 [u0, u1, u2, u3])
  rw [hT]
  have hb1 : barV V 1 [u0, u1] := hT ▸ TRUNCATE_SIMPLEX_BARV V 1 3 [u0, u1, u2, u3] hbar (by omega)
  have hab : ¬(u0 = u1) := by
    rintro rfl; have := BARV_IMP_LENGTH_EQ_CARD V [u0, u0] 1 hpack hb1
    have : Nat.card (setOfList [u0, u0]) = 1 := by simp [setOfList]
    omega
  have hhl : hl [u0, u1] = dist u0 u1 / 2 := hl_pair u0 u1
  have hmid : dist (midpoint ℝ u0 u1) u0 = hl [u0, u1] := by
    rw [hhl, dist_midpoint_left, Real.norm_ofNat]; ring
  by_cases hp0 : p = u0
  · subst hp0; exact hmid.le
  by_cases hp1 : p = u1
  · subst hp1; rw [dist_midpoint_right, hhl, Real.norm_ofNat]; linarith
  have hsub := BARV_SUBSET V 1 [u0, u1] hb1
  have hle2 : 2 ≤ dist u0 u1 := Packing.dist_ge_two hpack (hsub (by simp [setOfList])) (hsub (by simp [setOfList])) hab
  have hhl1 : 1 ≤ hl [u0, u1] := by rw [hhl]; linarith
  have hr : 0 < hl [u0, u1] / Real.sqrt 2 := div_pos (by linarith) (by positivity)
  have hinv : 1 / 2 ≤ (hl [u0, u1] / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith
  exact hmid ▸ inter_rcone_ge_le_aux hab rfl hr hp0 hp1 hinv hcones

private theorem rogers_isCompact (V : Set V3) (ul : List V3) : IsCompact (rogers V ul) :=
  (Set.Finite.image _ (Set.finite_Iio ul.length)).isCompact_convexHull (𝕜 := ℝ)

private theorem finite_setOfList (ul : List V3) : (setOfList ul).Finite :=
  Set.Finite.ofFinset ul.toFinset (fun _ => by simp [setOfList])

private theorem mcell_ge_four (V : Set V3) (ul : List V3) {k : ℕ} (hk : 4 ≤ k) :
    mcell k V ul = mcell4 V ul := by
  simp only [mcell, ite_eq_right (show k ≠ 0 by omega), ite_eq_right (show k ≠ 1 by omega),
    ite_eq_right (show k ≠ 2 by omega), ite_eq_right (show k ≠ 3 by omega)]

theorem BOUNDED_MCELL (V : Set V3) (ul : List V3) (k : ℕ)
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul) :
    Bornology.IsBounded (mcell k V ul) := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · exact (rogers_isCompact V ul).isBounded.subset fun _ hx => hx.1
    · change Bornology.IsBounded (mcell1 V ul); rw [mcell1]
      split_ifs
      · exact (rogers_isCompact V ul).isBounded.subset fun _ hx => hx.1.1
      · exact Bornology.isBounded_empty
    · refine (Metric.isBounded_ball (x := midpoint ℝ (hdV ul) (hdV ul.tail))
        (r := hl (truncateSimplex 1 ul) + 1)).subset fun x hx => ?_
      rw [Metric.mem_ball, dist_comm x]
      exact lt_add_of_le_of_pos (MCELL_2_PROPERTIES_lemma1 hsat hpack hbar hx) one_pos
    · change Bornology.IsBounded (mcell3 V ul); rw [mcell3]
      split_ifs
      · exact ((finite_setOfList _).union (Set.finite_singleton _)).isCompact_convexHull (𝕜 := ℝ) |>.isBounded
      · exact Bornology.isBounded_empty
  · rw [mcell_ge_four V ul hk, mcell4]
    split_ifs
    · exact (finite_setOfList ul).isCompact_convexHull (𝕜 := ℝ) |>.isBounded
    · exact Bornology.isBounded_empty

private theorem continuous_rcone (v w : V3) (a : ℝ) :
    Continuous fun x : V3 => (x - v) ⬝ᵥ (w - v) - dist x v * dist w v * a := by
  have hdot : Continuous fun x : V3 => (x - v) ⬝ᵥ (w - v) := by
    have h : Continuous fun x : V3 => inner ℝ (x - v) (w - v) :=
      (continuous_id.sub continuous_const).inner continuous_const
    exact (show (fun x : V3 => inner ℝ (x - v) (w - v)) = fun x : V3 => (x - v) ⬝ᵥ (w - v) from
      funext fun x => inner_eq_dot (x - v) (w - v)) ▸ h
  exact hdot.sub (((continuous_id.dist continuous_const).mul continuous_const).mul continuous_const)

private theorem measurableSet_rconeGe (v w : V3) (a : ℝ) : MeasurableSet (rconeGe v w a) := by
  have hset : rconeGe v w a = (fun x : V3 => (x - v) ⬝ᵥ (w - v) - dist x v * dist w v * a) ⁻¹' Set.Ici 0 := by
    ext x; simp only [rconeGe, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, sub_nonneg]
  exact hset ▸ isClosed_Ici.preimage (continuous_rcone v w a) |>.measurableSet

private theorem measurableSet_rconeGt (v w : V3) (a : ℝ) : MeasurableSet (rconeGt v w a) := by
  have hset : rconeGt v w a = (fun x : V3 => (x - v) ⬝ᵥ (w - v) - dist x v * dist w v * a) ⁻¹' Set.Ioi 0 := by
    ext x; simp only [rconeGt, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, sub_pos]
  exact hset ▸ isOpen_Ioi.preimage (continuous_rcone v w a) |>.measurableSet

private theorem measurableSet_affGe_finite {s t : Set V3}
    (hs : s.Finite) (ht : t.Finite) : MeasurableSet (affGe s t) := by
  let S : Finset V3 := (hs.union ht).toFinset
  have hS : (S : Set V3) = s ∪ t := by ext; simp [S]
  let φ : (S → ℝ) → V3 := fun g => ∑ w : S, g w • (w : V3)
  let K : ℕ → Set (S → ℝ) := fun n =>
    Set.univ.pi (fun w : S => if (w : V3) ∈ t then Set.Icc (0 : ℝ) n else Set.Icc (-(n : ℝ)) n) ∩
      {g | ∑ w, g w = 1}
  have hEq : affGe s t = ⋃ n : ℕ, φ '' K n := by
    ext v; constructor
    · rintro ⟨f, hfin, rfl, hpos, hsum⟩
      have hEqS : hfin.toFinset = S := by ext x; simp [S]
      let g : S → ℝ := fun w => f w
      let n : ℕ := Finset.univ.sup fun w : S => ⌈|g w|⌉₊
      refine Set.mem_iUnion.mpr ⟨n, g, ⟨fun w _ => ?_, ?_⟩, ?_⟩
      · have hb : |g w| ≤ n :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.le_sup (f := fun w : S => ⌈|g w|⌉₊) (Finset.mem_univ w)))
        dsimp only; split_ifs with hwt
        · exact ⟨hpos w hwt, (le_abs_self _).trans hb⟩
        · exact abs_le.mp hb
      · show ∑ w : S, f w = 1
        rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach S f, ← hEqS]; exact hsum
      · show ∑ w : S, f w • (w : V3) = ∑ x ∈ hfin.toFinset, f x • x
        rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach S (fun x => f x • x), hEqS]
    · rintro ⟨_, ⟨n, rfl⟩, g, ⟨hKn, hsum⟩, rfl⟩
      have hfin : (s ∪ t).Finite := hs.union ht
      have hEqS : hfin.toFinset = S := by ext x; simp [S]
      refine ⟨fun z => if hz : z ∈ S then g ⟨z, hz⟩ else 0, hfin, ?_, ?_, ?_⟩
      · rw [hEqS, ← Finset.sum_attach S, ← Finset.sum_coe_sort_eq_attach]
        exact Finset.sum_congr rfl fun w _ => by simp [w.2]
      · intro z hzt
        have hzS : z ∈ S := by rw [← Finset.mem_coe, hS]; exact Or.inr hzt
        have := hKn ⟨z, hzS⟩ trivial
        simp only [dite_eq_left hzS, ite_eq_left hzt] at this ⊢; exact this.1
      · rw [hEqS, ← Finset.sum_attach S, ← Finset.sum_coe_sort_eq_attach]
        simpa [Finset.sum_congr rfl fun (w : S) _ => dite_eq_left w.2] using hsum
  rw [hEq]
  refine MeasurableSet.iUnion fun n => ?_
  have hKcomp : IsCompact (K n) :=
    (isCompact_univ_pi fun w => by split_ifs <;> exact isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const)
  exact (hKcomp.image (continuous_finsetSum _ fun w _ => (continuous_apply w).smul continuous_const)).measurableSet

theorem MEASURABLE_MCELL (V : Set V3) (ul : List V3) (k : ℕ)
    (_hsat : saturated V) (_hpack : Packing V) (_hbar : barV V 3 ul) :
    MeasurableSet (mcell k V ul) := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · exact (rogers_isCompact V ul).measurableSet.diff Metric.isOpen_ball.measurableSet
    · change MeasurableSet (mcell1 V ul); rw [mcell1]
      split_ifs
      · exact ((rogers_isCompact V ul).measurableSet.inter Metric.isClosed_closedBall.measurableSet).diff
          (measurableSet_rconeGt _ _ _)
      · exact MeasurableSet.empty
    · change MeasurableSet (mcell2 V ul); rw [mcell2]
      split_ifs
      · exact ((measurableSet_rconeGe _ _ _).inter (measurableSet_rconeGe _ _ _)).inter
          (measurableSet_affGe_finite (by simp) (by simp))
      · exact MeasurableSet.empty
    · change MeasurableSet (mcell3 V ul); rw [mcell3]
      split_ifs
      · exact ((finite_setOfList _).union (Set.finite_singleton _)).isCompact_convexHull (𝕜 := ℝ) |>.measurableSet
      · exact MeasurableSet.empty
  · rw [mcell_ge_four V ul hk, mcell4]
    split_ifs
    · exact (finite_setOfList ul).isCompact_convexHull (𝕜 := ℝ) |>.measurableSet
    · exact MeasurableSet.empty

theorem URRPHBZ1 (V : Set V3) (ul : List V3) (k : ℕ) (hsat : saturated V)
    (hpack : Packing V) (hbar : barV V 3 ul) : MeasurableSet (mcell k V ul) :=
  MEASURABLE_MCELL V ul k hsat hpack hbar

end Kepler.Text
