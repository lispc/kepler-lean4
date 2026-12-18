module

public import Kepler.Text.Local.TameLp.Jgtdebu

@[expose] public section

/-!
# Arc Properties, `HRXEFDM`, and `CRTTXAT` Face-Size Bound

Self-contained real-analytic arc inequalities and the `CRTTXAT` face-cardinality
bound ported from Flyspeck `tame/arc_properties.hl`, `tame/HRXEFDM.hl`, and
`tame/CRTTXAT.hl`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom Kepler.Text.Fan Classical

/-! ## 1. Certified Taylor Cosine Bounds and `arcLen` Inequalities -/

private theorem nonneg_of_deriv_chain (f f₁ : ℝ → ℝ) {X : ℝ} (hX : 0 ≤ X)
    (hstep : ∀ t : ℝ, HasDerivAt f (f₁ t) t)
    (hpos : ∀ t ∈ Set.Icc 0 X, 0 ≤ f₁ t) (hzero : f 0 = 0) :
    ∀ t ∈ Set.Icc 0 X, 0 ≤ f t := by
  have hdiff : Differentiable ℝ f := fun t => (hstep t).differentiableAt
  have hmono : MonotoneOn f (Set.Icc 0 X) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 X) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht => by
        rw [(hstep t).deriv]; exact hpos t (Set.Ioo_subset_Icc_self (interior_Icc (a := (0:ℝ)) ▸ ht))
  intro t ht
  have hv := hmono ⟨le_rfl, hX⟩ ht ht.1
  rwa [hzero] at hv

private theorem hasDerivAt_pow_div (n : ℕ) (c : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n + 1 : ℕ) * c)) (t ^ n / c) t := by
  have h := (hasDerivAt_pow (n + 1) t).div_const ((n + 1 : ℕ) * c)
  refine h.congr_deriv ?_
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.add_sub_cancel]; field_simp

private theorem taylor_cos_bounds (t : ℝ) (ht : 0 ≤ t) :
    (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t) ∧
    (Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) := by
  have d : ∀ (k : ℕ) (f d' : ℝ), f = (k + 1 : ℕ) * d' →
      ∀ s : ℝ, HasDerivAt (fun x : ℝ => x ^ (k + 1) / f) (s ^ k / d') s := fun k f d' h s =>
    h ▸ hasDerivAt_pow_div k d' s
  have h0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ 1 - Real.cos s := fun s _ => sub_nonneg.mpr (Real.cos_le_one s)
  have h1 := nonneg_of_deriv_chain (fun s => s - Real.sin s) (fun s => 1 - Real.cos s) ht
    (fun s => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)) h0 (by simp)
  have h2 := nonneg_of_deriv_chain (fun s => s ^ 2 / 2 - 1 + Real.cos s)
    (fun s => s - Real.sin s) ht
    (fun s => (((d 1 2 1 (by norm_num) s).sub (hasDerivAt_const s 1)).add
      (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h1 (by simp)
  have h3 := nonneg_of_deriv_chain (fun s => s ^ 3 / 6 - s + Real.sin s)
    (fun s => s ^ 2 / 2 - 1 + Real.cos s) ht
    (fun s => (((d 2 6 2 (by norm_num) s).sub (hasDerivAt_id s)).add
      (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h2 (by simp)
  have h4 := nonneg_of_deriv_chain (fun s => s ^ 4 / 24 - s ^ 2 / 2 + 1 - Real.cos s)
    (fun s => s ^ 3 / 6 - s + Real.sin s) ht
    (fun s => ((((d 3 24 6 (by norm_num) s).sub (d 1 2 1 (by norm_num) s)).add
      (hasDerivAt_const s 1)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h3 (by simp)
  have h5 := nonneg_of_deriv_chain (fun s => s ^ 5 / 120 - s ^ 3 / 6 + s - Real.sin s)
    (fun s => s ^ 4 / 24 - s ^ 2 / 2 + 1 - Real.cos s) ht
    (fun s => ((((d 4 120 24 (by norm_num) s).sub (d 2 6 2 (by norm_num) s)).add
      (hasDerivAt_id s)).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h4 (by simp)
  have h6 := nonneg_of_deriv_chain
    (fun s => s ^ 6 / 720 - s ^ 4 / 24 + s ^ 2 / 2 - 1 + Real.cos s)
    (fun s => s ^ 5 / 120 - s ^ 3 / 6 + s - Real.sin s) ht
    (fun s => (((((d 5 720 120 (by norm_num) s).sub (d 3 24 6 (by norm_num) s)).add
      (d 1 2 1 (by norm_num) s)).sub (hasDerivAt_const s 1)).add
      (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h5 (by simp)
  have h7 := nonneg_of_deriv_chain
    (fun s => s ^ 7 / 5040 - s ^ 5 / 120 + s ^ 3 / 6 - s + Real.sin s)
    (fun s => s ^ 6 / 720 - s ^ 4 / 24 + s ^ 2 / 2 - 1 + Real.cos s) ht
    (fun s => (((((d 6 5040 720 (by norm_num) s).sub (d 4 120 24 (by norm_num) s)).add
      (d 2 6 2 (by norm_num) s)).sub (hasDerivAt_id s)).add
      (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h6 (by simp)
  have h8 := nonneg_of_deriv_chain
    (fun s => s ^ 8 / 40320 - s ^ 6 / 720 + s ^ 4 / 24 - s ^ 2 / 2 + 1 - Real.cos s)
    (fun s => s ^ 7 / 5040 - s ^ 5 / 120 + s ^ 3 / 6 - s + Real.sin s) ht
    (fun s => ((((((d 7 40320 5040 (by norm_num) s).sub (d 5 720 120 (by norm_num) s)).add
      (d 3 24 6 (by norm_num) s)).sub (d 1 2 1 (by norm_num) s)).add
      (hasDerivAt_const s 1)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h7 (by simp)
  exact ⟨by linarith [h6 t ⟨ht, le_rfl⟩], by linarith [h8 t ⟨ht, le_rfl⟩]⟩

theorem taylor_cos_lo (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t * t / 2 + t * t * t * t / 24 - t * t * t * t * t * t / 720 ≤ Real.cos t := by
  have _ := ht1
  have h := (taylor_cos_bounds t ht).1
  linarith [show t * t = t ^ 2 by ring, show t * t * t * t = t ^ 4 by ring,
    show t * t * t * t * t * t = t ^ 6 by ring]

private noncomputable def arcLen (a b c : ℝ) : ℝ :=
  Real.arccos ((a * a + b * b - c * c) / (2 * a * b))

private theorem arcLen_sym (a b c : ℝ) : arcLen a b c = arcLen b a c := by
  unfold arcLen; congr 1; ring

private theorem arcLen_num_eqs :
    arcLen 2 2.52 2 = Real.arccos (63 / 100) ∧
      arcLen 2.52 2.52 2 = Real.arccos (2719 / 3969) := by
  unfold arcLen; constructor <;> congr 1 <;> norm_num

private theorem estimate0 : arcLen 2 2.52 2 - arcLen 2.52 2.52 2 ≥ 0.073 := by
  obtain ⟨e1, e2⟩ := arcLen_num_eqs
  have h1 : (2223 / 2500 : ℝ) ≤ Real.arccos (63 / 100) := by
    have ht := (taylor_cos_bounds (2223 / 2500) (by norm_num)).1
    have hnum : (63 / 100 : ℝ) ≤ Real.cos (2223 / 2500) := by norm_num at ht; linarith
    rw [← Real.arccos_cos (x := 2223 / 2500) (by norm_num) (by linarith [Real.pi_gt_three])]
    exact Real.arccos_le_arccos hnum
  have h2 : Real.arccos (2719 / 3969) ≤ 4081 / 5000 := by
    have ht := (taylor_cos_bounds (4081 / 5000) (by norm_num)).2
    have hnum : Real.cos (4081 / 5000) ≤ 2719 / 3969 := by norm_num at ht; linarith
    rw [← Real.arccos_cos (x := 4081 / 5000) (by norm_num) (by linarith [Real.pi_gt_three])]
    exact Real.arccos_le_arccos hnum
  rw [e1, e2]; linarith

private theorem arc_lemma5_num : arcLen 2.52 2.52 2 ≥ 0.816 := by
  have ht := (taylor_cos_bounds (102 / 125) (by norm_num)).1
  have hnum : (2719 / 3969 : ℝ) ≤ Real.cos (102 / 125) := by norm_num at ht; linarith
  rw [arcLen_num_eqs.2,
    show (0.816 : ℝ) = 102 / 125 by norm_num,
    ← Real.arccos_cos (x := 102 / 125) (by norm_num) (by linarith [Real.pi_gt_three])]
  exact Real.arccos_le_arccos hnum

private theorem arcV_eq_arcLen (v w : V3) : arcV 0 v w = arcLen ‖v‖ ‖w‖ (dist v w) := by
  rw [arcV, arcLen, dist_zero_right, dist_zero_right, dist_eq_norm]
  congr 1
  have hdot : (v ⬝ᵥ w) * 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - ‖v - w‖ ^ 2 := by
    have h1 := real_inner_self_eq_norm_sq v
    have h2 := real_inner_self_eq_norm_sq w
    have h3 := real_inner_self_eq_norm_sq (v - w)
    have h4 : inner ℝ v w = v ⬝ᵥ w := inner_eq_dot v w
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v w] at h3
    linarith
  have hl : (v - (0 : V3)) ⬝ᵥ (w - (0 : V3)) = v ⬝ᵥ w := by
    rw [← inner_eq_dot, ← inner_eq_dot]; simp
  rw [hl]
  by_cases hv : ‖v‖ = 0
  · simp [norm_eq_zero.mp hv]
  · by_cases hw : ‖w‖ = 0
    · simp [norm_eq_zero.mp hw]
    · field_simp; linarith

private theorem arc_lemma1 {a b c : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    arcLen a b 2 ≤ arcLen a b c :=
  Real.arccos_le_arccos (div_le_div_of_nonneg_right (by nlinarith) (by nlinarith))

private noncomputable def arcPhi (b t : ℝ) : ℝ := (t * t + (b * b - 4)) / (2 * b * t)
private noncomputable def arcPhiD (b t : ℝ) : ℝ := (t * t - (b * b - 4)) / (2 * b * (t * t))

private theorem hasDerivAt_arcPhi (b t : ℝ) (hb : b ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun x => arcPhi b x) (arcPhiD b t) t := by
  have h1 : HasDerivAt (fun x => x * x + (b * b - 4)) (2 * t) t :=
    (((hasDerivAt_id t).mul (hasDerivAt_id t)).add (hasDerivAt_const t _)).congr_deriv
      (by simp only [id_eq]; ring)
  have h2 : HasDerivAt (fun x => 2 * b * x) (2 * b) t :=
    ((hasDerivAt_const t (2 * b)).mul (hasDerivAt_id t)).congr_deriv (by simp)
  exact (h1.fun_div h2 (mul_ne_zero (mul_ne_zero two_ne_zero hb) ht)).congr_deriv (by
    unfold arcPhiD; field_simp; ring)

private theorem arcPhi_mem_Ioo {b t : ℝ} (hb : 2 ≤ b) (hb' : b ≤ 2.52) (ht : 2 ≤ t) (ht' : t ≤ 2.52) :
    arcPhi b t ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold arcPhi
  exact ⟨div_pos (by nlinarith) (by nlinarith),
    (div_lt_one (by nlinarith)).mpr (by nlinarith)⟩

private theorem hasDerivAt_arcLen_x (b t : ℝ) (hb : 2 ≤ b) (hb' : b ≤ 2.52)
    (ht : 2 ≤ t) (ht' : t ≤ 2.52) :
    HasDerivAt (fun x => arcLen x b 2)
      (-(arcPhiD b t) / Real.sqrt (1 - arcPhi b t * arcPhi b t)) t := by
  have hmem := arcPhi_mem_Ioo hb hb' ht ht'
  have hc := (Real.hasDerivAt_arccos (by linarith [hmem.1]) hmem.2.ne).comp t
    (hasDerivAt_arcPhi b t (by linarith) (by linarith))
  have hfe : (fun x => arcLen x b 2) = (fun x => Real.arccos (arcPhi b x)) := by
    funext x; unfold arcLen arcPhi; congr 1; ring
  rw [hfe]
  exact hc.congr_deriv (by rw [sq]; ring)

private theorem lmfun_nonneg (h : ℝ) : 0 ≤ lmfun h := by
  unfold lmfun; split_ifs with hh
  · exact div_nonneg (sub_nonneg.mpr hh) (by norm_num [h0])
  · exact le_rfl

private theorem lmfun_le_one_of_one_le {h : ℝ} (hh : 1 ≤ h) : lmfun h ≤ 1 := by
  unfold lmfun; split_ifs
  · exact (div_le_one (by norm_num [h0])).mpr (by linarith)
  · norm_num

private theorem arc_lemma3 {x b : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 2.52)
    (hb : 2 ≤ b) (hb' : b ≤ 2.52) :
    arcLen 2.52 b 2 + lmfun (x / 2) * (arcLen 2 b 2 - arcLen 2.52 b 2) ≤ arcLen x b 2 := by
  have hlm : lmfun (x / 2) = (2.52 - x) / 0.52 := by
    have hxs : x / 2 ≤ h0 := by norm_num [h0]; linarith
    simp only [lmfun, hxs, ite_true]
    rw [show h0 = 1.26 from rfl]; ring
  rw [hlm]
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · norm_num
  rcases eq_or_lt_of_le hx' with rfl | hx_lt
  · norm_num
  let f : ℝ → ℝ := fun u => arcLen u b 2
  let f' : ℝ → ℝ := fun u => -(arcPhiD b u) / Real.sqrt (1 - arcPhi b u * arcPhi b u)
  have hf : ∀ u ∈ Set.Icc (2 : ℝ) 2.52, HasDerivAt f (f' u) u :=
    fun u hu => hasDerivAt_arcLen_x b u hb hb' hu.1 hu.2
  have hcont : ContinuousOn f (Set.Icc 2 2.52) :=
    fun u hu => (hf u hu).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' hx_gt
    (hcont.mono (Set.Icc_subset_Icc_right hx'))
    (fun u hu => hf u ⟨hu.1.le, hu.2.le.trans hx'⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hx_lt
    (hcont.mono (Set.Icc_subset_Icc_left hx))
    (fun u hu => hf u ⟨hx.trans hu.1.le, hu.2.le⟩)
  have hc1_mem : c₁ ∈ Set.Icc (2 : ℝ) 2.52 := ⟨hc₁.1.le, hc₁.2.le.trans hx'⟩
  have hc2_mem : c₂ ∈ Set.Icc (2 : ℝ) 2.52 := ⟨hx.trans hc₂.1.le, hc₂.2.le⟩
  have hc12 : c₁ ≤ c₂ := hc₁.2.le.trans hc₂.1.le
  have hb0 : 0 < b := by linarith
  have hc10 : 0 < c₁ := by linarith [hc1_mem.1]
  have hc20 : 0 < c₂ := by linarith [hc2_mem.1]
  have hD_pos : 0 < arcPhiD b c₁ := div_pos (by nlinarith only [hc1_mem.1, hb, hb']) (by positivity)
  have hD_le : arcPhiD b c₁ ≤ arcPhiD b c₂ := by
    unfold arcPhiD
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : (c₂ * c₂ - (b * b - 4)) * (2 * b * (c₁ * c₁)) -
        (c₁ * c₁ - (b * b - 4)) * (2 * b * (c₂ * c₂)) =
        2 * b * (b * b - 4) * (c₂ - c₁) * (c₂ + c₁) := by ring
    have hnn : 0 ≤ 2 * b * (b * b - 4) * (c₂ - c₁) * (c₂ + c₁) := by
      have : 0 ≤ b * b - 4 := by nlinarith only [hb]
      have : 0 ≤ c₂ - c₁ := by linarith
      positivity
    linarith
  have hφ_le : arcPhi b c₁ ≤ arcPhi b c₂ := by
    unfold arcPhi
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : (c₂ * c₂ + (b * b - 4)) * (2 * b * c₁) -
        (c₁ * c₁ + (b * b - 4)) * (2 * b * c₂) =
        2 * b * (c₂ - c₁) * (c₁ * c₂ - (b * b - 4)) := by ring
    have hnn : 0 ≤ 2 * b * (c₂ - c₁) * (c₁ * c₂ - (b * b - 4)) := by
      have : 0 ≤ c₂ - c₁ := by linarith
      have : 0 ≤ c₁ * c₂ - (b * b - 4) := by nlinarith only [hc1_mem.1, hc2_mem.1, hb, hb']
      positivity
    linarith
  have hm₁ := arcPhi_mem_Ioo hb hb' hc1_mem.1 hc1_mem.2
  have hm₂ := arcPhi_mem_Ioo hb hb' hc2_mem.1 hc2_mem.2
  have hs₂_pos : 0 < Real.sqrt (1 - arcPhi b c₂ * arcPhi b c₂) :=
    Real.sqrt_pos.mpr (by nlinarith only [hm₂.1, hm₂.2])
  have hs_le : Real.sqrt (1 - arcPhi b c₂ * arcPhi b c₂) ≤
      Real.sqrt (1 - arcPhi b c₁ * arcPhi b c₁) :=
    Real.sqrt_le_sqrt (by nlinarith only [hm₁.1, hm₂.1, hφ_le])
  have hf'_anti : f' c₂ ≤ f' c₁ := by
    simp only [f', neg_div]
    exact neg_le_neg (div_le_div₀ (hD_pos.le.trans hD_le) hD_le hs₂_pos hs_le)
  rw [hslope₁, hslope₂, div_le_div_iff₀ (by linarith) (by linarith)] at hf'_anti
  change f 2.52 + (2.52 - x) / 0.52 * (f 2 - f 2.52) ≤ f x
  have hlin : 0.52 * (f 2.52 + (2.52 - x) / 0.52 * (f 2 - f 2.52) - f x) =
      (f 2.52 - f x) * (x - 2) - (f x - f 2) * (2.52 - x) := by ring
  linarith

private theorem arc_lemma4 {x : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 2.52) :
    0.073 ≤ arcLen 2 x 2 - arcLen 2.52 x 2 := by
  have hmono : MonotoneOn (fun t => arcLen t 2.52 2 - arcLen t 2 2) (Set.Icc 2 2.52) := by
    have hd : ∀ t ∈ Set.Icc (2 : ℝ) 2.52,
        HasDerivAt (fun u => arcLen u 2.52 2 - arcLen u 2 2)
          (-(arcPhiD 2.52 t) / Real.sqrt (1 - arcPhi 2.52 t * arcPhi 2.52 t)
            - -(arcPhiD 2 t) / Real.sqrt (1 - arcPhi 2 t * arcPhi 2 t)) t := fun t ht =>
      (hasDerivAt_arcLen_x 2.52 t (by norm_num) (by norm_num) ht.1 ht.2).sub
        (hasDerivAt_arcLen_x 2 t (by norm_num) (by norm_num) ht.1 ht.2)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 2 2.52)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Set.Ioo_subset_Icc_self (interior_Icc (a := (2:ℝ)) ▸ ht))).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    obtain ⟨ht2, ht2'⟩ := Set.Ioo_subset_Icc_self (interior_Icc (a := (2:ℝ)) ▸ ht)
    have ht0 : t ≠ 0 := by linarith
    rw [(hd t ⟨ht2, ht2'⟩).deriv,
      show arcPhiD 2 t = 1 / 4 by unfold arcPhiD; field_simp; ring,
      show arcPhi 2 t = t / 4 by unfold arcPhi; field_simp; ring]
    simp only [neg_div]
    have hD1le : arcPhiD 2.52 t ≤ 13 / 100 := by
      unfold arcPhiD; rw [div_le_iff₀ (by positivity)]; nlinarith only [ht2, ht2']
    have hphi34 : arcPhi 2.52 t ≤ 3 / 4 := by
      unfold arcPhi; rw [div_le_iff₀ (by positivity)]; nlinarith only [ht2, ht2']
    have hphi0 : 0 < arcPhi 2.52 t := (arcPhi_mem_Ioo (by norm_num) (by norm_num) ht2 ht2').1
    have hs12 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - arcPhi 2.52 t * arcPhi 2.52 t) :=
      (Real.le_sqrt (by norm_num) (by nlinarith only [hphi0, hphi34])).mpr
        (by nlinarith only [hphi0, hphi34])
    have hu : arcPhiD 2.52 t / Real.sqrt (1 - arcPhi 2.52 t * arcPhi 2.52 t) ≤ 13 / 50 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hs2_pos : 0 < Real.sqrt (1 - (t / 4) * (t / 4)) :=
      Real.sqrt_pos.mpr (by nlinarith only [ht2, ht2'])
    have hq28 : Real.sqrt (1 - (t / 4) * (t / 4)) ≤ 25 / 28 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith only [ht2, ht2'])
    have hv : (7 : ℝ) / 25 ≤ 1 / 4 / Real.sqrt (1 - (t / 4) * (t / 4)) :=
      (le_div_iff₀ hs2_pos).mpr (by linarith)
    linarith
  have hFge := hmono ⟨hx, hx'⟩ ⟨by norm_num, le_rfl⟩ hx'
  rw [arcLen_sym 2 x 2, arcLen_sym 2.52 x 2]
  linarith [arcLen_sym 2 2.52 2 ▸ estimate0]

/-! ## 2. `HRXEFDM` / `CRTTXAT` Support and Capstone -/

theorem two_le_norm_of_mem_ballAnnulus {v : V3} (hv : v ∈ ballAnnulus) : 2 ≤ ‖v‖ := by
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right] at hv
  exact le_of_not_gt hv.2

private theorem setSum_mono_pt {α : Type*} {s : Set α} {g h : α → ℝ}
    (hs : s.Finite) (hle : ∀ y ∈ s, g y ≤ h y) : setSum s g ≤ setSum s h := by
  simp only [setSum, hs, dite_true]
  exact Finset.sum_le_sum fun y hy => hle y (hs.mem_toFinset.mp hy)

private theorem setSum_image_injOn {α β : Type*} [DecidableEq β] {s : Set α} (hs : s.Finite)
    {φ : α → β} (hφ : Set.InjOn φ s) (g : β → ℝ) :
    setSum (φ '' s) g = setSum s (fun x => g (φ x)) := by
  have hfin : (φ '' s).Finite := hs.image φ
  simp only [setSum, hfin, hs, dite_true]
  refine (Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro x hx; exact hfin.mem_toFinset.mpr ⟨x, hs.mem_toFinset.mp hx, rfl⟩
  · intro x hx y hy h; exact hφ (hs.mem_toFinset.mp hx) (hs.mem_toFinset.mp hy) h
  · intro y hy; obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.mp hy; exact ⟨x, hs.mem_toFinset.mpr hx, rfl⟩

private theorem face_sum_snd_eq_fst {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) {x : V3 × V3}
    (hx : x ∈ (hypermapOfFanTl V E hfan).darts) (g : V3 → ℝ) :
    setSum ((hypermapOfFanTl V E hfan).face x) (fun d => g d.2) =
      setSum ((hypermapOfFanTl V E hfan).face x) (fun d => g d.1) := by
  set H := hypermapOfFanTl V E hfan
  have hffe : (H.face x).Finite := H.face_finite x
  have hfw : ∀ y ∈ H.face x, H.faceMap y ∈ H.face x := by
    rintro y ⟨n, rfl⟩
    exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  simp only [setSum, hffe, dite_true]
  refine Finset.sum_bij (fun y _ => H.faceMap y)
    (fun y hy => hffe.mem_toFinset.mpr (hfw y (hffe.mem_toFinset.mp hy)))
    (fun _ _ _ _ h => H.faceMap.injective h) ?_ fun y hy => ?_
  · intro z hz
    have himg : hffe.toFinset.image (fun d => H.faceMap d) = hffe.toFinset :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun y hy => hffe.mem_toFinset.mpr (hfw y (hffe.mem_toFinset.mp hy)))
        (by rw [Finset.card_image_of_injOn fun _ _ _ _ h => H.faceMap.injective h])
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp (himg.symm ▸ hz)
    exact ⟨y, hy, hyz⟩
  · have hd : y ∈ dart1OfFan V E := dartsTl_coe ▸ H.face_subset_darts hx (hffe.mem_toFinset.mp hy)
    show g y.2 = g (H.faceMap y).1
    rw [faceMapTl_apply hd]; rfl

private theorem face_fst_injOn {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hsimple : (hypermapOfFanTl V E hfan).Simple) {x : V3 × V3}
    (hx : x ∈ (hypermapOfFanTl V E hfan).darts) :
    Set.InjOn (Prod.fst : V3 × V3 → V3) ((hypermapOfFanTl V E hfan).face x) := by
  set H := hypermapOfFanTl V E hfan
  intro y hy z hz heq
  have hface_eq : H.face y = H.face x := orbitMap_eq_of_mem H.faceMap_permutes hy
  have hyd : y ∈ dart1OfFan V E := dartsTl_mem (H.face_subset_darts hx hy)
  have hzd : z ∈ dart1OfFan V E := dartsTl_mem (H.face_subset_darts hx hz)
  have hznode : z ∈ H.node y := by
    rw [nodeTl_eq_image hfan hyd]
    exact ⟨z.2, ⟨heq ▸ hzd, (FAN_in_setOfEdge 0 V E z.1 z.2 hfan hzd).2.1⟩, Prod.ext heq rfl⟩
  have hmem : z ∈ H.node y ∩ H.face y := ⟨hznode, hface_eq.symm ▸ hz⟩
  rw [hsimple y (H.face_subset_darts hx hy)] at hmem
  exact (Set.mem_singleton_iff.mp hmem).symm

theorem CRTTXAT_lemma1 (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (hsimple : (hypermapOfFanTl V E hfan).Simple) (hc : Contravening V)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet)
    (hff : f.Finite) :
    12 + (f.ncard : ℝ) - (V.ncard : ℝ) ≤ setSum f (fun x => lmfun (hDart_p2 x)) := by
  have _ := hff
  set H := hypermapOfFanTl V E hfan
  have hVfin : V.Finite := hfan.2.2.1.1
  obtain ⟨x, hx, hfx⟩ := hf
  rw [← hfx]
  have hffe : (H.face x).Finite := H.face_finite x
  have hAj : Set.InjOn Prod.fst (H.face x) := face_fst_injOn hfan hsimple hx
  have hsubA : Prod.fst '' H.face x ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact (FAN_in_setOfEdge 0 V E y.1 y.2 hfan (dartsTl_mem (H.face_subset_darts hx hy))).1
  have hAfin : (Prod.fst '' H.face x).Finite := hffe.image Prod.fst
  have hVAdiff : (V \ Prod.fst '' H.face x).Finite := hVfin.sdiff
  have hkey : setSum (H.face x) (fun y => lmfun (hDart_p2 y)) =
      setSum (Prod.fst '' H.face x) (fun v : V3 => lmfun (‖v‖ / 2)) :=
    (setSum_image_injOn hffe hAj (fun v : V3 => lmfun (‖v‖ / 2))).symm
  have hscript : scriptL V = setSum V (fun v : V3 => lmfun (‖v‖ / 2)) := by
    simp only [scriptL, setSum, hVfin, dite_true]
  have hsplit : setSum V (fun v : V3 => lmfun (‖v‖ / 2)) =
      setSum (Prod.fst '' H.face x) (fun v : V3 => lmfun (‖v‖ / 2)) +
        setSum (V \ Prod.fst '' H.face x) (fun v : V3 => lmfun (‖v‖ / 2)) := by
    rw [← setSum_union_disjoint disjoint_sdiff_self_right hAfin hVAdiff,
      Set.union_sdiff_cancel hsubA]
  have hbd : setSum (V \ Prod.fst '' H.face x) (fun v : V3 => lmfun (‖v‖ / 2)) ≤
      ((V \ Prod.fst '' H.face x).ncard : ℝ) * 1 :=
    setSum_le_of_le hVAdiff fun v hv =>
      lmfun_le_one_of_one_le (by linarith [two_le_norm_of_mem_ballAnnulus (hc.2.1 hv.1)])
  have hnc' : ((V \ Prod.fst '' H.face x).ncard : ℝ) + ((Prod.fst '' H.face x).ncard : ℝ) =
      (V.ncard : ℝ) := by
    rw [← Nat.cast_add, Set.ncard_sdiff_add_ncard_of_subset hsubA hVfin]
  have hcardA : (Prod.fst '' H.face x).ncard = (H.face x).ncard := Set.InjOn.ncard_image hAj
  change 12 + ((H.face x).ncard : ℝ) - (V.ncard : ℝ) ≤ setSum (H.face x) (fun y => lmfun (hDart_p2 y))
  rw [← hcardA]
  linarith [hc.2.2.1]

theorem CRTTXAT
    (hsimple : ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
      Contravening V → (hypermapOfFanTl V (ESTD V) hfan).Simple)
    (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V))
    (hpb : PerimeterBound V (ESTD V) hfan) :
    Tame9a (hypermapOfFanTl V (ESTD V) hfan) := by
  set H := hypermapOfFanTl V (ESTD V) hfan
  have hnb : ∀ v ∈ V, 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2.52 := fun v hv => by
    have hba := hc.2.1 hv
    have hle : ‖v‖ ≤ 2 * h0 := by simpa [ballAnnulus] using hba.1
    exact ⟨two_le_norm_of_mem_ballAnnulus hba, by norm_num [h0] at hle; linarith⟩
  intro x hx
  have hxd : x ∈ dart1OfFan V (ESTD V) := dartsTl_mem hx
  refine ⟨CARD_FACE_GE_3_TL hfan hxd
    (fun v hv => SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hc.2.2.2.2.2.1 v hv)), ?_⟩
  set f := H.face x
  have hffe : f.Finite := H.face_finite x
  have hbd : ∀ d ∈ f, 2 ≤ ‖d.1‖ ∧ ‖d.1‖ ≤ 2.52 ∧ 2 ≤ ‖d.2‖ ∧ ‖d.2‖ ≤ 2.52 ∧ 2 ≤ dist d.1 d.2 := by
    intro d hd
    have hd1 : d ∈ dart1OfFan V (ESTD V) := dartsTl_mem (H.face_subset_darts hx hd)
    have hV := FAN_in_setOfEdge 0 V (ESTD V) d.1 d.2 hfan hd1
    exact ⟨(hnb d.1 hV.1).1, (hnb d.1 hV.1).2, (hnb d.2 hV.2.1).1, (hnb d.2 hV.2.1).2,
      Packing.dist_ge_two hc.1 hV.1 hV.2.1 (edge_ne_of_fan hfan hd1)⟩
  have hfset : f ∈ H.faceSet := ⟨x, hx, rfl⟩
  have hbase := CRTTXAT_lemma1 V (ESTD V) hfan (hsimple V hfan hc) hc hfset hffe
  have hlm2 : 12 + (f.ncard : ℝ) - (V.ncard : ℝ) ≤ setSum f (fun d => lmfun (‖d.2‖ / 2)) := by
    rw [face_sum_snd_eq_fst hfan hx (fun v => lmfun (‖v‖ / 2))]; exact hbase
  have hchain : setSum f (fun d => arcLen 2.52 ‖d.2‖ 2 +
      lmfun (‖d.1‖ / 2) * (arcLen 2 ‖d.2‖ 2 - arcLen 2.52 ‖d.2‖ 2)) ≤ 2 * Real.pi := by
    calc _ ≤ setSum f (fun d => arcLen ‖d.1‖ ‖d.2‖ 2) :=
            setSum_mono_pt hffe fun d hd =>
              arc_lemma3 (hbd d hd).1 (hbd d hd).2.1 (hbd d hd).2.2.1 (hbd d hd).2.2.2.1
      _ ≤ setSum f (fun d => arcLen ‖d.1‖ ‖d.2‖ (dist d.1 d.2)) :=
            setSum_mono_pt hffe fun d hd =>
              arc_lemma1 (hbd d hd).1 (hbd d hd).2.2.1 (hbd d hd).2.2.2.2
      _ = setSum f (fun d => arcV 0 d.1 d.2) :=
            wk_setSum_congr fun d _ => (arcV_eq_arcLen d.1 d.2).symm
      _ ≤ 2 * Real.pi := hpb f hfset
  have hs1s2 : setSum f (fun d => arcLen 2.52 2.52 2 +
      lmfun (‖d.2‖ / 2) * (arcLen 2.52 2 2 - arcLen 2.52 2.52 2)) ≤
      setSum f (fun d => arcLen 2.52 ‖d.2‖ 2) :=
    setSum_mono_pt hffe fun d hd => by
      have h3 := arc_lemma3 (x := ‖d.2‖) (b := 2.52) (hbd d hd).2.2.1 (hbd d hd).2.2.2.1
        (by norm_num) (by norm_num)
      rw [arcLen_sym ‖d.2‖ 2.52 2, arcLen_sym 2 2.52 2] at h3; linarith
  have hsplit : setSum f (fun d => arcLen 2.52 ‖d.2‖ 2) +
      setSum f (fun d => lmfun (‖d.1‖ / 2) * (arcLen 2 ‖d.2‖ 2 - arcLen 2.52 ‖d.2‖ 2)) =
      setSum f (fun d => arcLen 2.52 ‖d.2‖ 2 +
        lmfun (‖d.1‖ / 2) * (arcLen 2 ‖d.2‖ 2 - arcLen 2.52 ‖d.2‖ 2)) := by
    simp only [setSum, hffe, dite_true, Finset.sum_add_distrib]
  have hs3lo : (12 + (f.ncard : ℝ) - (V.ncard : ℝ)) * 0.073 ≤
      setSum f (fun d => lmfun (‖d.1‖ / 2) * (arcLen 2 ‖d.2‖ 2 - arcLen 2.52 ‖d.2‖ 2)) := by
    calc _ ≤ setSum f (fun d => lmfun (‖d.1‖ / 2)) * 0.073 :=
            mul_le_mul_of_nonneg_right hbase (by norm_num)
      _ ≤ _ := by
            simp only [setSum, hffe, dite_true, Finset.sum_mul]
            exact Finset.sum_le_sum fun d hd =>
              mul_le_mul_of_nonneg_left
                (arc_lemma4 (hbd d (hffe.mem_toFinset.mp hd)).2.2.1
                  (hbd d (hffe.mem_toFinset.mp hd)).2.2.2.1) (lmfun_nonneg _)
  have hs1lo : (f.ncard : ℝ) * arcLen 2.52 2.52 2 +
      (12 + (f.ncard : ℝ) - (V.ncard : ℝ)) * 0.073 ≤
      setSum f (fun d => arcLen 2.52 2.52 2 +
        lmfun (‖d.2‖ / 2) * (arcLen 2.52 2 2 - arcLen 2.52 2.52 2)) := by
    have hpt452 : 0.073 ≤ arcLen 2.52 2 2 - arcLen 2.52 2.52 2 := by
      have h := arc_lemma4 (x := (2.52 : ℝ)) (by norm_num) (by norm_num)
      rwa [arcLen_sym 2 2.52 2] at h
    have hrew : setSum f (fun d => arcLen 2.52 2.52 2 +
        lmfun (‖d.2‖ / 2) * (arcLen 2.52 2 2 - arcLen 2.52 2.52 2)) =
        (f.ncard : ℝ) * arcLen 2.52 2.52 2 +
          setSum f (fun d => lmfun (‖d.2‖ / 2)) * (arcLen 2.52 2 2 - arcLen 2.52 2.52 2) := by
      simp only [setSum, hffe, dite_true, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card f hffe, Finset.sum_mul]
    have hw0 : 0 ≤ setSum f (fun d => lmfun (‖d.2‖ / 2)) := by
      simp only [setSum, hffe, dite_true]; exact Finset.sum_nonneg fun _ _ => lmfun_nonneg _
    rw [hrew]
    linarith [mul_le_mul_of_nonneg_right hlm2 (show (0 : ℝ) ≤ 0.073 by norm_num),
      mul_le_mul_of_nonneg_left hpt452 hw0]
  have hcardV : (V.ncard : ℝ) ≤ 15 := by
    rcases hc.2.2.2.2.1 with h | h | h <;> rw [h] <;> norm_num
  have hkarc : (f.ncard : ℝ) * 0.816 ≤ (f.ncard : ℝ) * arcLen 2.52 2.52 2 :=
    mul_le_mul_of_nonneg_left arc_lemma5_num (Nat.cast_nonneg _)
  have hk : (f.ncard : ℝ) < 7 := by linarith [Real.pi_lt_d4]
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp hk)

end Kepler.Text.TameLp
