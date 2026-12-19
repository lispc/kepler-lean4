-- Consolidated from: AzimDihBridge, OrbitPerimeter, CircularLunar
module

public import Kepler.Geom.Aff
public import Kepler.Geom.LuneVolume
public import Kepler.Text.Fan.AzimBridge
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Local.LocalFan.LunarAngleMono
public import Kepler.Text.Local.Scs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Mathlib.Geometry.Euclidean.Triangle

@[expose] public section

/-! ### Section: `AzimDihBridge` -/
section
namespace Kepler.Text

open Kepler.Geom

set_option autoImplicit false

private theorem ad_col_112 (a b : V3) : Collinear3 a a b := by
  have : ({a, a, b} : Set V3) = {a, b} := by ext z; simp
  rw [Collinear3, this]
  exact collinear_pair ℝ a b

private theorem ad_col_122 (a b : V3) : Collinear3 a b b := by
  have : ({a, b, b} : Set V3) = {a, b} := by ext z; simp
  rw [Collinear3, this]
  exact collinear_pair ℝ a b

private theorem ad_col_131 (a b : V3) : Collinear3 a b a := by
  have : ({a, b, a} : Set V3) = {a, b} := by ext z; simp; tauto
  rw [Collinear3, this]
  exact collinear_pair ℝ a b

private theorem ad_ncol_ne12 {a b c : V3} (h : ¬ Collinear3 a b c) : a ≠ b :=
  fun hab => h (hab ▸ ad_col_112 a c)

private theorem ad_ncol_ne13 {a b c : V3} (h : ¬ Collinear3 a b c) : a ≠ c :=
  fun hac => h (hac ▸ ad_col_131 a b)

private theorem ad_ncol_ne23 {a b c : V3} (h : ¬ Collinear3 a b c) : b ≠ c :=
  fun hbc => h (hbc ▸ ad_col_122 a b)

private theorem ad_affGe_pair_extract {a p q y : V3} (hpa : p ≠ a) (hqa : q ≠ a)
    (hmem : y ∈ affGe ({a} : Set V3) ({p, q})) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ y - a = r • (p - a) + s • (q - a) := by
  simp only [affGe, Set.mem_ofPred_eq, Affsign] at hmem
  obtain ⟨f, hfin, hvec, hsgn, hone⟩ := hmem
  by_cases hpq : p = q
  · subst hpq
    have hTeq : hfin.toFinset = ({a, p} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hTeq, Finset.sum_insert (by simp [Ne.symm hpa]), Finset.sum_singleton] at hvec hone
    have hfp : 0 ≤ f p := hsgn p (by simp)
    have hfa : f a = 1 - f p := by linarith
    refine ⟨f p, 0, hfp, by positivity, ?_⟩
    rw [hvec, hfa, sub_smul, one_smul, zero_smul, smul_sub]
    abel
  · have hTeq : hfin.toFinset = ({a, p, q} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [hTeq, Finset.sum_insert (by simp [Ne.symm hpa, Ne.symm hqa]),
      Finset.sum_insert (by simp [hpq]), Finset.sum_singleton] at hvec hone
    have hfp : 0 ≤ f p := hsgn p (by simp)
    have hfq : 0 ≤ f q := hsgn q (by simp)
    have hfa : f a = 1 - f p - f q := by linarith
    refine ⟨f p, f q, hfp, hfq, ?_⟩
    rw [hvec, hfa, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
    abel

/-- HOL `AZIM_DIHV_SAME_STRONG` (polar_fan.hl:23). -/
theorem AZIM_DIHV_SAME_STRONG {v w v1 v2 : V3} (h1 : ¬ Collinear3 v w v1)
    (h2 : ¬ Collinear3 v w v2) (hπ : azim v w v1 v2 ≤ Real.pi) :
    azim v w v1 v2 = dihV v w v1 v2 := by
  rcases lt_or_eq_of_le hπ with hlt | heq
  · exact azim_dihv_same h1 h2 hlt
  · have hcompl := azim_dihv_compl h1 h2 (le_of_eq heq.symm)
    rw [heq]; linarith

/-- HOL `AZIM_SAME_WITHIN_AFF_GE` (polar_fan.hl:120). -/
theorem AZIM_SAME_WITHIN_AFF_GE (a u v w z : V3) (hmem : v ∈ affGe {a} {u, w})
    (h1 : ¬ Collinear3 a u v) (h2 : ¬ Collinear3 a u w) :
    azim a u v z = azim a u w z := by
  by_cases hz : Collinear3 a u z
  · have h1z : azim a u v z = 0 := by unfold azim; simp only [hz, or_true, ↓reduceIte]
    have h2z : azim a u w z = 0 := by unfold azim; simp only [hz, or_true, ↓reduceIte]
    rw [h1z, h2z]
  · have hau : a ≠ u := ad_ncol_ne12 h1
    obtain ⟨m, n, hm, hn, hv⟩ := ad_affGe_pair_extract (Ne.symm hau)
      (Ne.symm (ad_ncol_ne13 h2)) hmem
    have hn0 : 0 < n := by
      rcases lt_or_eq_of_le hn with h | h
      · exact h
      · exfalso
        apply h1
        rw [← h, zero_smul, add_zero] at hv
        exact (collinear3_iff_smul (Ne.symm hau)).mpr ⟨m, hv⟩
    have hv' : v - a = n • (w - a) + m • (u - a) := by rw [hv]; abel
    have hvgt : v ∈ affGt {a, u} {w} :=
      (affGt_pair_iff hau (Ne.symm (ad_ncol_ne13 h2))
        (Ne.symm (ad_ncol_ne23 h2))).mpr ⟨n, hn0, m, hv'⟩
    rw [azim_compl hz h1, azim_compl hz h2]
    rw [(azim_eq_azim_iff_alt hz h1 h2).mpr hvgt]

/-- HOL `AZIM_SAME_WITHIN_AFF_GE_ALT` (polar_fan.hl:148). -/
theorem AZIM_SAME_WITHIN_AFF_GE_ALT (a u v w z : V3) (hmem : v ∈ affGe {a} {u, w})
    (h1 : ¬ Collinear3 a u v) (h2 : ¬ Collinear3 a u w) :
    azim a u z v = azim a u z w := by
  by_cases hz : Collinear3 a u z
  · have h1z : azim a u z v = 0 := by unfold azim; simp only [hz, true_or, ↓reduceIte]
    have h2z : azim a u z w = 0 := by unfold azim; simp only [hz, true_or, ↓reduceIte]
    rw [h1z, h2z]
  · have hau : a ≠ u := ad_ncol_ne12 h1
    obtain ⟨m, n, hm, hn, hv⟩ := ad_affGe_pair_extract (Ne.symm hau)
      (Ne.symm (ad_ncol_ne13 h2)) hmem
    have hn0 : 0 < n := by
      rcases lt_or_eq_of_le hn with h | h
      · exact h
      · exfalso
        apply h1
        rw [← h, zero_smul, add_zero] at hv
        exact (collinear3_iff_smul (Ne.symm hau)).mpr ⟨m, hv⟩
    have hkey : w - a = (1 / n) • (v - a) + (-(m / n)) • (u - a) := by
      apply smul_right_injective V3 (ne_of_gt hn0)
      show n • (w - a)
          = n • ((1 / n) • (v - a) + (-(m / n)) • (u - a))
      rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel (ne_of_gt hn0),
        one_smul, mul_neg, mul_div_cancel₀ m (ne_of_gt hn0), hv]
      module
    have hwgt : w ∈ affGt {a, u} {v} :=
      (affGt_pair_iff hau (Ne.symm (ad_ncol_ne13 h1))
        (Ne.symm (ad_ncol_ne23 h1))).mpr ⟨1 / n, by positivity, -(m / n), hkey⟩
    exact ((azim_eq_azim_iff_alt hz h2 h1).mpr hwgt).symm

end Kepler.Text
end

/-! ### Section: `OrbitPerimeter` -/
section
attribute [local instance 2000] instDecidableEqProd

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## Basic `V3` Coercion & Collinearity Helpers -/

theorem coe_cross3P (a b : V3) :
    ((cross3 a b : V3) : Fin 3 → ℝ) = crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) := rfl

@[reducible] private def dotV (x y : V3) : ℝ := ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((y : V3) : Fin 3 → ℝ)

theorem coe_smulP (t : ℝ) (a : V3) : ((t • a : V3) : Fin 3 → ℝ) = t • ((a : V3) : Fin 3 → ℝ) := rfl

theorem coe_subP (a b : V3) : ((a - b : V3) : Fin 3 → ℝ) = ((a : V3) : Fin 3 → ℝ) - ((b : V3) : Fin 3 → ℝ) := rfl

theorem coe_zeroV : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl

theorem smul_dotP (t : ℝ) (a b : Fin 3 → ℝ) : (t • a) ⬝ᵥ b = t * (a ⬝ᵥ b) := smul_dotProduct t a b

private theorem dot_smulP (a : Fin 3 → ℝ) (t : ℝ) (b : Fin 3 → ℝ) :
    a ⬝ᵥ (t • b) = t * (a ⬝ᵥ b) := dotProduct_smul t a b

theorem p7w_dot_coe {x y : V3} :
    x ⬝ᵥ y = ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((y : V3) : Fin 3 → ℝ) := by
  have h1 : x = WithLp.toLp 2 ((x : V3) : Fin 3 → ℝ) := (WithLp.toLp_ofLp 2 x).symm
  rw [h1, dot_toLp]

theorem p7w_v3_eq {x y : V3} (h : ((x : V3) : Fin 3 → ℝ) = ((y : V3) : Fin 3 → ℝ)) : x = y := by
  rw [← WithLp.toLp_ofLp 2 x, ← WithLp.toLp_ofLp 2 y, h]

private theorem p7w_col_122 (x y : V3) : Collinear3 x y y :=
  if h : y = x then collinear3_of_eq h else (collinear3_iff_smul h).mpr ⟨1, by simp⟩

theorem p7w_col_131 (x y : V3) : Collinear3 x y x :=
  if h : y = x then collinear3_of_eq h else (collinear3_iff_smul h).mpr ⟨0, by simp⟩

private theorem p7w_ncol_ne {a b c : V3} (h : ¬ Collinear3 a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨fun he => h (he ▸ collinear3_of_eq rfl), fun he => h (he ▸ p7w_col_131 c b),
   fun he => h (he ▸ p7w_col_122 a c)⟩

private theorem p7w_collinear3_translate (t v w w1 : V3) :
    Collinear3 (v + t) (w + t) (w1 + t) ↔ Collinear3 v w w1 := by
  unfold Collinear3
  have htr : ∀ (s : Set V3) (u : V3), Collinear ℝ ((· + u) '' s) → Collinear ℝ s := fun s u hcol => by
    obtain ⟨p₀, vec, hall⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p₀ - u, vec, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := hall (p + u) ⟨p, hp, rfl⟩
    exact ⟨r, by change p = r • vec + (p₀ - u); change p + u = r • vec + p₀ at hr; linear_combination (norm := abel) hr⟩
  have himg : ∀ u a b c : V3, ({a + u, b + u, c + u} : Set V3) = (· + u) '' ({a, b, c} : Set V3) := by
    intro u a b c; simp [Set.image_insert_eq]
  exact ⟨fun h => htr _ t (himg t v w w1 ▸ h),
    fun h => htr _ (-t) (by rw [← himg (-t)]; simpa [add_assoc] using h)⟩

private theorem p7w_azimSpec_translate (t v w w1 w2 : V3) (θ : ℝ) :
    AzimSpec (v + t) (w + t) (w1 + t) (w2 + t) θ ↔ AzimSpec v w w1 w2 θ := by
  have hs : ∀ a b : V3, (a + t) - (b + t) = a - b := fun a b => by abel
  have hd : dist (w + t) (v + t) = dist w v := by rw [dist_eq_norm, dist_eq_norm, hs]
  constructor <;> rintro ⟨h0, h2π, hk1, hk2, hfr⟩ <;>
    refine ⟨h0, h2π, hk1, hk2, fun e1 e2 e3 he hax hwv => ?_⟩
  · obtain ⟨ψ, r1, r2, h1, h2, hr1, hr2⟩ := hfr e1 e2 e3 he (by rwa [hs, hd]) (fun h => hwv (add_right_cancel h))
    rw [hs, hs] at h1 h2; exact ⟨ψ, r1, r2, h1, h2, hr1, hr2⟩
  · obtain ⟨ψ, r1, r2, h1, h2, hr1, hr2⟩ := hfr e1 e2 e3 he (by rw [← hs, ← hd]; exact hax) (fun h => hwv (by rw [h]))
    rw [← hs w1 v, ← hs w v] at h1; rw [← hs w2 v, ← hs w v] at h2; exact ⟨ψ, r1, r2, h1, h2, hr1, hr2⟩

private theorem p7w_azim_translate (t v w w1 w2 : V3) :
    azim (v + t) (w + t) (w1 + t) (w2 + t) = azim v w w1 w2 := by
  unfold azim
  have hc : (Collinear3 (v + t) (w + t) (w1 + t) ∨ Collinear3 (v + t) (w + t) (w2 + t)) ↔
      (Collinear3 v w w1 ∨ Collinear3 v w w2) :=
    or_congr (p7w_collinear3_translate t v w w1) (p7w_collinear3_translate t v w w2)
  have hp : AzimSpec (v + t) (w + t) (w1 + t) (w2 + t) = AzimSpec v w w1 w2 :=
    funext fun θ => propext (p7w_azimSpec_translate t v w w1 w2 θ)
  simp only [hc, hp]

private theorem p7w_azim_sin_zero {v w w1 w2 : V3} (h : Real.sin (azim v w w1 w2) = 0) :
    azim v w w1 w2 = 0 ∨ azim v w w1 w2 = Real.pi := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
  have hpi := Real.pi_pos
  have h0 := azim_nonneg v w w1 w2
  have h2 := azim_lt_two_pi v w w1 w2
  have hm0 : (0 : ℤ) ≤ m := by
    by_contra hlt; push Not at hlt
    have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    nlinarith
  have hm2 : m ≤ 1 := by
    by_contra hgt; push Not at hgt
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    nlinarith
  interval_cases m <;> [left; right] <;> rw [← hm] <;> norm_num

private theorem p7w_cross3_zero_left (v : V3) : cross3 (0 : V3) v = 0 :=
  p7w_v3_eq (by ext i; fin_cases i <;> simp [coe_cross3P])

private theorem p7w_cross3_smul_right_self (u : V3) (c : ℝ) : cross3 u (c • u) = 0 :=
  p7w_v3_eq (by ext i; fin_cases i <;> simp [coe_cross3P])

/-! ## Dihedral / Azimuth / Angle Identities -/

theorem DIHV_ARCV {e u v w : V3} (h1 : (e - u) ⬝ᵥ (v - u) = 0)
    (h2 : (e - u) ⬝ᵥ (w - u) = 0) (he : e ≠ u) : dihV u e v w = arcV u v w := by
  have hc : 0 < dotV (e - u) (e - u) := by
    rw [show dotV (e - u) (e - u) = ‖(e - u : V3)‖ ^ 2 from (norm_sq_eq_dot (e - u : V3)).symm]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) 2
  have h1' : dotV (v - u) (e - u) = 0 := by rw [dotV, dotProduct_comm]; exact h1
  have h2' : dotV (w - u) (e - u) = 0 := by rw [dotV, dotProduct_comm]; exact h2
  unfold dihV; dsimp only
  show arcV 0 (dotV (e - u) (e - u) • (v - u) - dotV (v - u) (e - u) • (e - u))
    (dotV (e - u) (e - u) • (w - u) - dotV (w - u) (e - u) • (e - u)) = arcV u v w
  rw [h1', h2', zero_smul, sub_zero]
  simp only [arcV, coe_zeroV, coe_smulP, coe_subP, sub_zero, dist_eq_norm, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc, smul_dotP, dot_smulP]
  by_cases ha : v - u = 0
  · rw [ha]; simp
  by_cases hb : w - u = 0
  · rw [hb]; simp
  · have hna : ‖(v - u : V3)‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hnb : ‖(w - u : V3)‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    have hcne : dotV (e - u) (e - u) ≠ 0 := hc.ne'
    exact congrArg Real.arccos (by field_simp)

theorem AZIM_ARCV {e u v w : V3} (h1 : (e - u) ⬝ᵥ (v - u) = 0)
    (h2 : (e - u) ⬝ᵥ (w - u) = 0) (h3 : ¬ Collinear3 u e v) (h4 : ¬ Collinear3 u e w)
    (hπ : azim u e v w ≤ Real.pi) : azim u e v w = arcV u v w :=
  (AZIM_DIHV_SAME_STRONG h3 h4 hπ).trans (DIHV_ARCV h1 h2 fun h => h3 (collinear3_of_eq h))

/-- HOL `COLLINEAR_AZIM_0_OR_PI`: if `{u, v, w}` is collinear, then `azim u e v w` is either `0` or `π`. -/
theorem COLLINEAR_AZIM_0_OR_PI (u e v w : V3) (hcol : Collinear ℝ ({u, v, w} : Set V3)) :
    azim u e v w = 0 ∨ azim u e v w = Real.pi := by
  by_cases h1 : Collinear3 u e v
  · left; unfold azim; simp [h1]
  by_cases h2 : Collinear3 u e w
  · left; unfold azim; simp [h2]
  obtain ⟨hae, huv, _⟩ := p7w_ncol_ne h1
  obtain ⟨_, huw, hew⟩ := p7w_ncol_ne h2
  obtain ⟨c, hwc⟩ := (collinear3_iff_smul huv.symm).mp hcol
  have hne0 : c ≠ 0 := fun h0 => by
    rw [h0, zero_smul, sub_eq_zero] at hwc; exact huw hwc.symm
  rcases lt_trichotomy c 0 with hcn | hcz | hcp
  · right
    have htr : azim (0 : V3) (e - u) (v - u) (w - u) = azim u e v w := by
      simpa [sub_eq_add_neg] using p7w_azim_translate (-u) u e v w
    have hnc1 : ¬ Collinear3 (0 : V3) (e - u) (v - u) := by
      simpa [sub_eq_add_neg] using (p7w_collinear3_translate (-u) u e v).not.mpr h1
    have hnc2 : ¬ Collinear3 (0 : V3) (e - u) (w - u) := by
      simpa [sub_eq_add_neg] using (p7w_collinear3_translate (-u) u e w).not.mpr h2
    have hzsin : Real.sin (azim (0 : V3) (e - u) (v - u) (w - u)) = 0 := by
      obtain ⟨t, _, hJ⟩ := JBDNJJB hnc1 hnc2
      rw [hJ, hwc, coe_smulP, dotProduct_smul, smul_eq_mul, dotProduct_comm, dot_cross_self,
        mul_zero, mul_zero]
    rcases p7w_azim_sin_zero hzsin with h0 | hpi
    · exfalso
      obtain ⟨c', hc'pos, h, heq⟩ :=
        (affGt_pair_iff hae huw.symm hew.symm).mp ((azim_eq_zero_iff h1 h2).mp (htr ▸ h0))
      rw [hwc, smul_smul] at heq
      have hcomb : (1 - c' * c) • (v - u) = h • (e - u) := by
        rw [sub_smul, one_smul]; nth_rw 1 [heq]; abel
      have hkne : 1 - c' * c ≠ 0 := by nlinarith
      have hpar : v - u = ((1 - c' * c)⁻¹ * h) • (e - u) :=
        smul_right_injective V3 hkne (by
          dsimp only; rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hkne, one_mul, hcomb])
      exact h1 ((collinear3_iff_smul hae.symm).mpr ⟨_, hpar⟩)
    · exact htr ▸ hpi
  · exact absurd hcz hne0
  · left
    exact (azim_eq_zero_iff h1 h2).mpr ((affGt_pair_iff hae huw.symm hew.symm).mpr
      ⟨1 / c, by positivity, 0, by
        rw [hwc, smul_smul, one_div, inv_mul_cancel₀ hne0, one_smul, zero_smul, add_zero]⟩)

theorem ANGLES_ADD_AFF_GE {u v w x : V3} (hv : v ≠ u) (hw : w ≠ u) (hx : x ≠ u)
    (hmem : x ∈ affGt {u} {v, w}) :
    EuclideanGeometry.angle v u x + EuclideanGeometry.angle x u w
      = EuclideanGeometry.angle v u w := by
  have _ := hx
  by_cases hvw : v = w
  · subst w
    obtain ⟨f, hfin, hxsum, hpos, hone⟩ := show x ∈ affGt {u} {v} by simpa using hmem
    rw [sum_insert_single_s hfin hv.symm] at hone
    have hfv : 0 < f v := hpos v (by simp)
    have hxu : x - u = f v • (v - u) := by
      rw [hxsum, sum_insert_single_v hfin hv.symm, show f u = 1 - f v by linarith]; module
    have h1 : EuclideanGeometry.angle v u x = EuclideanGeometry.angle v u v :=
      EuclideanGeometry.angle_smul_right_of_pos v hfv (by simpa [vsub_eq_sub] using hxu.symm)
    have h2 : EuclideanGeometry.angle x u v = EuclideanGeometry.angle v u v :=
      EuclideanGeometry.angle_smul_left_of_pos v hfv (by simpa [vsub_eq_sub] using hxu.symm)
    rw [h1, h2, EuclideanGeometry.angle_self_of_ne hv]; ring
  · obtain ⟨f, hfin, hxsum, hpos, hone⟩ := hmem
    rw [sum_insert_pair_s hfin hv.symm hw.symm hvw] at hone
    have hrv : 0 < f v := hpos v (by simp)
    have hsw : 0 < f w := hpos w (by simp)
    have hrs : 0 < f v + f w := add_pos hrv hsw
    have hxu : x - u = f v • (v - u) + f w • (w - u) := by
      rw [hxsum, sum_insert_pair_v hfin hv.symm hw.symm hvw,
        show f u = 1 - f v - f w by linarith]; module
    set x' : V3 := u + (f v + f w)⁻¹ • (x - u)
    have hx'u : (f v + f w) • (x' - u) = x - u := by
      simp only [x', add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hrs.ne', one_smul]
    have hx'line : x' = AffineMap.lineMap v w (f w / (f v + f w)) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      have h1 : (f v + f w)⁻¹ * f v = 1 - f w / (f v + f w) := by field_simp [hrs.ne']; ring
      have h2 : (f v + f w)⁻¹ * f w = f w / (f v + f w) := by field_simp [hrs.ne']
      simp only [x', hxu, smul_add, smul_smul, h1, h2]; module
    have hW : Wbtw ℝ v x' w :=
      ⟨f w / (f v + f w), ⟨(div_pos hsw hrs).le, (div_le_one hrs).mpr (by linarith)⟩, hx'line.symm⟩
    rw [EuclideanGeometry.angle_smul_right_of_pos v hrs (by simpa [vsub_eq_sub] using hx'u),
      EuclideanGeometry.angle_smul_left_of_pos w hrs (by simpa [vsub_eq_sub] using hx'u),
      EuclideanGeometry.angle_add_of_ne_of_ne hv.symm hw.symm hW]

private theorem p12a_affLt_0_iff {u v w : V3} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) :
    w ∈ affLt ({0, u} : Set V3) ({v} : Set V3) ↔
      ∃ t2 t3 : ℝ, t3 < 0 ∧ w = t2 • u + t3 • v := by
  have hfin : (({0, u} : Set V3) ∪ {v}).Finite := by simp
  have htf : ∀ (hf : (({0, u} : Set V3) ∪ {v}).Finite), hf.toFinset = ({0, u, v} : Finset V3) := by
    intro hf; ext q; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]; tauto
  constructor
  · rintro ⟨f, hf, hsum, hneg, _⟩
    rw [htf hf, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
      Finset.sum_insert (by simp [huv]), Finset.sum_singleton, smul_zero, zero_add] at hsum
    exact ⟨f u, f v, hneg v (by simp), hsum⟩
  · rintro ⟨t2, t3, ht3, hrep⟩
    refine ⟨fun q => if q = v then t3 else if q = u then t2 else 1 - t2 - t3, hfin, ?_, ?_, ?_⟩
    · rw [htf hfin, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
        Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
      simp [hu0.symm, hv0.symm, huv, hrep]
    · intro q hq; rcases hq with rfl; simpa using ht3
    · rw [htf hfin, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
        Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
      simp [hu0.symm, hv0.symm, huv]

private theorem p12a_azim_pi_imp {u v w : V3}
    (huv : ¬ Collinear3 0 u v) (huw : ¬ Collinear3 0 u w)
    (hpi : azim 0 u v w = Real.pi) : w ∈ affLt ({0, u} : Set V3) ({v} : Set V3) := by
  obtain ⟨hu0, hv0, huvne⟩ := p7w_ncol_ne huv
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (u - 0) (sub_ne_zero.mpr hu0.symm)
  have hax : (u - 0 : V3) = dist u 0 • e3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨h1, h2, hframes⟩ := (azim_master (0 : V3) u v w).2.2
  obtain ⟨ψ, r1, r2, repv, repw, hr1, hr2⟩ := hframes e1 e2 e3 hon hax hu0.symm
  have hr1' : 0 < r1 := hr1 huv
  have hr2' : 0 < r2 := hr2 huw
  rw [hpi, Real.cos_add_pi, Real.sin_add_pi] at repw
  refine (p12a_affLt_0_iff hu0.symm hv0.symm huvne).mpr ⟨h2 + (r2 / r1) * h1, -(r2 / r1),
    neg_lt_zero.mpr (div_pos hr2' hr1'), ?_⟩
  have hkey : w - 0 = (h2 + (r2 / r1) * h1) • (u - 0) + (-(r2 / r1)) • (v - 0) := by
    rw [repv, repw]; simp only [smul_add, smul_smul]
    have hc1 : -(r2 / r1) * (r1 * Real.cos ψ) = -(r2 * Real.cos ψ) := by field_simp
    have hc2 : -(r2 / r1) * (r1 * Real.sin ψ) = -(r2 * Real.sin ψ) := by field_simp
    rw [hc1, hc2]; module
  simpa using hkey

private theorem affGe_1_2_0_mem {v w y : V3} (hv : v ≠ (0 : V3)) (hw : w ≠ (0 : V3))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : y = a • v + b • w) :
    y ∈ affGe ({0} : Set V3) {v, w} := by
  have hfin : (({0} : Set V3) ∪ {v, w}).Finite := by simp
  have h0S : (0 : V3) ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by simp)
  have hvS : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by simp)
  have hwS : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by simp)
  let f : V3 → ℝ := fun q => (if q = 0 then 1 - a - b else 0) + (if q = v then a else 0) +
    (if q = w then b else 0)
  refine ⟨f, hfin, ?_, ?_, ?_⟩
  · simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      h0S, hvS, hwS, ↓reduceIte, smul_zero, zero_add, hy]
  · intro q hq; rcases hq with rfl | rfl <;>
      simp only [f, hv, hw, ↓reduceIte, zero_add] <;> split_ifs <;> linarith
  · simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', h0S, hvS, hwS, ↓reduceIte]; ring

/-- HOL `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`: straight azimuth `azim 0 v w u = π` and ray disjointness imply `v ∈ affGe {0} {u, w}`. -/
theorem GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE (u v w : V3)
    (h1 : ¬ Collinear3 (0 : V3) v u) (h2 : ¬ Collinear3 (0 : V3) v w)
    (hπ : azim (0 : V3) v w u = Real.pi)
    (hdis : affGe ({0} : Set V3) {v, w} ∩ affLt ({0} : Set V3) {u} = ∅) :
    v ∈ affGe ({0} : Set V3) {u, w} := by
  obtain ⟨hv0, hu0, _⟩ := p7w_ncol_ne h1
  obtain ⟨_, hw0, hvw⟩ := p7w_ncol_ne h2
  obtain ⟨t2, t3, ht3, hrep⟩ := (p12a_affLt_0_iff hv0.symm hw0.symm hvw).mp (p12a_azim_pi_imp h2 h1 hπ)
  by_cases ht2 : 0 < t2
  · refine affGe_1_2_0_mem hu0.symm hw0.symm (a := 1 / t2) (b := -(t3 / t2)) (by positivity)
      (by have := div_neg_of_neg_of_pos ht3 ht2; linarith) ?_
    rw [hrep, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
      show (1 / t2) * t2 = 1 by field_simp,
      show (1 / t2) * t3 + -(t3 / t2) = 0 by field_simp; ring, one_smul, zero_smul, add_zero]
  · exfalso
    have hy_ge : t3 • u ∈ affGe ({0} : Set V3) {v, w} :=
      affGe_1_2_0_mem hv0.symm hw0.symm (mul_nonneg_of_nonpos_of_nonpos ht3.le (le_of_not_gt ht2))
        (mul_self_nonneg t3) (by rw [hrep, smul_add, smul_smul, smul_smul])
    have hy_lt : t3 • u ∈ affLt ({0} : Set V3) {u} := by
      have hfin : (({0} : Set V3) ∪ {u}).Finite := by simp
      have hT : hfin.toFinset = ({0, u} : Finset V3) := by
        ext q; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_singleton_iff,
          Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun q => if q = u then t3 else 1 - t3, hfin, ?_, fun q hq => by rcases hq with rfl; simpa using ht3, ?_⟩
      · rw [hT, Finset.sum_insert (by simp [hu0]), Finset.sum_singleton]; simp [hu0]
      · rw [hT, Finset.sum_insert (by simp [hu0]), Finset.sum_singleton]; simp [hu0]
    exact Set.eq_empty_iff_forall_notMem.mp hdis (t3 • u) ⟨hy_ge, hy_lt⟩

/-! ## Local-Fan Orbit Cycle & `rhoNode1` / `ivsRhoNode1` Kit -/

theorem p7w2_coe_darts {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ((hypermapOfFan x V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E :=
  (finite_dart1_fan hfan).coe_toFinset

private theorem p7w2_apply_faceMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    (hypermapOfFan x V E hfan).faceMap d =
      if d ∈ dart1OfFan V E then fFanPair x V E d else d := by
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

theorem w6a_to_p2 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : localFan_p2 V E FF :=
  localFan_p2.of_LocalFan_noIso h hedge

private theorem w6a_epsilon_fixed {α : Type*} [Nonempty α] {p : α → Prop} {a : α} (hpa : p a)
    (huniq : ∀ y, p y → y = a) : Classical.epsilon p = a :=
  huniq _ (Classical.epsilon_spec ⟨a, hpa⟩)

private theorem w6a_period_mul {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (k : ℕ) : f^[k * q] x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hqx, ih]

theorem w6a_period_mod {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (n : ℕ) : f^[n] x = f^[n % q] x := by
  have hqx' : f^[q] (f^[n % q] x) = f^[n % q] x := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hqx]
  nth_rw 1 [← Nat.div_add_mod' n q]
  rw [Function.iterate_add_apply, w6a_period_mul f hqx']

theorem w6a_orbit_cycle {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ x ∈ V, orbitF_p2 f x = V) {x : α} (hx : x ∈ V) :
    ∃ p : ℕ, 0 < p ∧ f^[p] x = x ∧
      (∀ i j : ℕ, i < j → j < p → f^[i] x ≠ f^[j] x) ∧
      ({f^[n] x | n < p} : Set α) = V ∧ V.ncard = p := by
  have hmem : ∀ n : ℕ, f^[n] x ∈ V := fun n => horb x hx ▸ ⟨n, rfl⟩
  have hex : ∃ n, 0 < n ∧ f^[n] x = x := by
    obtain ⟨n, hn⟩ := show x ∈ orbitF_p2 f (f x) by rw [horb (f x) (hmem 1)]; exact hx
    exact ⟨n + 1, Nat.succ_pos n, by rw [Function.iterate_succ_apply]; exact hn⟩
  set p := Nat.find hex
  have ⟨hp0, hpx⟩ := Nat.find_spec hex
  have hdis : ∀ i j : ℕ, i < j → j < p → f^[i] x ≠ f^[j] x := by
    intro i j hij hjp hcon
    obtain ⟨t, hxt⟩ := show x ∈ orbitF_p2 f (f^[i] x) by rw [horb _ (hmem i)]; exact hx
    have hfix : f^[j - i] (f^[i] x) = f^[i] x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, hcon]
    have hret : f^[j - i] x = x := by
      rw [← hxt, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfix]
    exact Nat.find_min hex (show j - i < p by omega) ⟨by omega, hret⟩
  have hset : ({f^[n] x | n < p} : Set α) = V := by
    ext y; constructor
    · rintro ⟨n, -, rfl⟩; exact hmem n
    · intro hy; obtain ⟨m, hm⟩ := show y ∈ orbitF_p2 f x by rw [horb x hx]; exact hy
      exact ⟨m % p, Nat.mod_lt _ hp0, (w6a_period_mod f hpx m).symm.trans hm⟩
  have hcard : V.ncard = p := by
    have hInj : Set.InjOn (fun n : ℕ => f^[n] x) (Set.Iio p) := fun i hi j hj hcon => by
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd hcon (hdis i j h hj)
      · exact h
      · exact absurd hcon.symm (hdis j i h hi)
    rw [← hset, show ({f^[n] x | n < p} : Set α) = (fun n => f^[n] x) '' Set.Iio p from rfl,
      Set.InjOn.ncard_image hInj, Set.ncard_Iio_nat]
  exact ⟨p, hp0, hpx, hdis, hset, hcard⟩

theorem w6a_iter_rho_mem {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∀ i : ℕ, (rhoNode1_p2 FF)^[i] v ∈ V := fun i =>
  WRGCVDR_ORBIT h v hv ▸ ⟨i, rfl⟩

theorem w6a_iter_rho_card {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (rhoNode1_p2 FF)^[V.ncard] v = v := by
  obtain ⟨p, -, hpx, -, -, hcard⟩ := w6a_orbit_cycle (fun x hx => WRGCVDR_ORBIT h x hx) hv
  exact hcard ▸ hpx

private theorem w6a_vcard_pos {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) : 0 < V.ncard := by
  obtain ⟨p, hp0, -, -, -, hcard⟩ := w6a_orbit_cycle (fun x hx => WRGCVDR_ORBIT h x hx) hv
  exact hcard ▸ hp0

private theorem w6a_injOn_rho {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {a b : V3} (ha : a ∈ V) (hb : b ∈ V)
    (hab : rhoNode1_p2 FF a = rhoNode1_p2 FF b) : a = b := by
  obtain ⟨p, _, hpx, hdis, hcover, -⟩ := w6a_orbit_cycle (fun x hx => WRGCVDR_ORBIT h x hx) ha
  obtain ⟨ib, hiblt, hib⟩ := show b ∈ {(rhoNode1_p2 FF)^[n] a | n < p} from hcover ▸ hb
  rcases Nat.eq_zero_or_pos ib with rfl | hp1
  · exact hib
  · have hstep : rhoNode1_p2 FF a = (rhoNode1_p2 FF)^[ib + 1] a := by
      rw [Function.iterate_succ_apply', hib, hab]
    by_cases hlt : ib + 1 < p
    · exact absurd hstep (hdis 1 (ib + 1) (by omega) hlt)
    · have hq1 : (rhoNode1_p2 FF)^[1] a = a := by rwa [show ib + 1 = p by omega, hpx] at hstep
      rw [← hib, w6a_period_mod _ hq1 ib, Nat.mod_one, Function.iterate_zero_apply]

private theorem w6a_ivs_eq_rho_pred {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {u : V3} (hu : u ∈ V) :
    ivsRhoNode1_p2 FF u = (rhoNode1_p2 FF)^[V.ncard - 1] u := by
  have hp0 := w6a_vcard_pos h hu
  have hzV : (rhoNode1_p2 FF)^[V.ncard - 1] u ∈ V := w6a_iter_rho_mem h hu (V.ncard - 1)
  have hru : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] u) = u := by
    rw [← Function.iterate_succ_apply' (rhoNode1_p2 FF),
      show (V.ncard - 1).succ = V.ncard by omega, w6a_iter_rho_card h hu]
  have hpro : ((rhoNode1_p2 FF)^[V.ncard - 1] u, u) ∈ FF := by
    obtain ⟨-, -, hsurj⟩ := WRGCVDR_BIJ h
    obtain ⟨d, hd, hfd⟩ := hsurj hzV
    have hdeq : ((rhoNode1_p2 FF)^[V.ncard - 1] u, d.2) = d := Prod.ext hfd.symm rfl
    have hmem : ((rhoNode1_p2 FF)^[V.ncard - 1] u, d.2) ∈ FF := hdeq ▸ hd
    have hspec := Classical.epsilon_spec (p := fun w => ((rhoNode1_p2 FF)^[V.ncard - 1] u, w) ∈ FF) ⟨d.2, hmem⟩
    rwa [show Classical.epsilon _ = rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] u) from rfl, hru] at hspec
  refine w6a_epsilon_fixed hpro fun ww hww => w6a_injOn_rho h ((WRGCVDR_BIJ h).1 hww) hzV ?_
  have hd1 : rhoNode1_p2 FF ww = u :=
    w6a_epsilon_fixed hww fun y hy => (congrArg Prod.snd ((WRGCVDR_BIJ h).2.1 hww hy rfl)).symm
  exact hd1.trans hru.symm

private theorem w6a_iter_ivs_eq {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {u : V3} (hu : u ∈ V) (n : ℕ) :
    (ivsRhoNode1_p2 FF)^[n] u = (rhoNode1_p2 FF)^[n * (V.ncard - 1)] u := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', w6a_ivs_eq_rho_pred h (ih ▸ w6a_iter_rho_mem h hu _), ih,
      ← Function.iterate_add_apply, show (V.ncard - 1) + k * (V.ncard - 1) = (k + 1) * (V.ncard - 1) by ring]

theorem RHO_NODE1_INJECTIVE {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) :
    ∀ v ∈ V, ∀ w ∈ V, (rhoNode1 FF v = rhoNode1 FF w ↔ v = w) := fun _ hv _ hw =>
  ⟨w6a_injOn_rho (w6a_to_p2 h hedge) hv hw, fun he => he ▸ rfl⟩

theorem IVS_RHO_NODE1_IN_V {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : ∀ v ∈ V, ivsRhoNode1 FF v ∈ V := fun v hv => by
  have h2 := w6a_to_p2 h hedge
  show ivsRhoNode1_p2 FF v ∈ V
  rw [w6a_ivs_eq_rho_pred h2 hv]
  exact w6a_iter_rho_mem h2 hv (V.ncard - 1)

theorem LOCAL_FAN_ORBIT_MAP_EXPLICIT_LA7 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v w : V3)
    (hv : v ∈ V) (hw : w ∈ V) :
    ∃ i, i < V.ncard ∧ w = (rhoNode1 FF)^[i] v := by
  have h2 := w6a_to_p2 h hedge
  obtain ⟨p, -, -, -, hset, hcard⟩ := w6a_orbit_cycle (fun x hx => WRGCVDR_ORBIT h2 x hx) hv
  obtain ⟨n, hn, hnw⟩ := show w ∈ {(rhoNode1_p2 FF)^[n] v | n < p} from hset ▸ hw
  exact ⟨n, hcard ▸ hn, hnw.symm⟩

theorem ITER_RHO_IVS_IDD {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v : V3) (hv : v ∈ V) (n : ℕ) :
    (rhoNode1 FF)^[n] ((ivsRhoNode1 FF)^[n] v) = v := by
  have h2 := w6a_to_p2 h hedge
  have hp0 := w6a_vcard_pos h2 hv
  show (rhoNode1_p2 FF)^[n] ((ivsRhoNode1_p2 FF)^[n] v) = v
  rw [w6a_iter_ivs_eq h2 hv n, ← Function.iterate_add_apply,
    show n + n * (V.ncard - 1) = n * V.ncard by
      rw [Nat.add_comm, ← Nat.mul_succ, show (V.ncard - 1).succ = V.ncard by omega]]
  exact w6a_period_mul _ (w6a_iter_rho_card h2 hv) n

theorem LOFA_IMP_ITER_IVS_RHO_NODE_ID {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v : V3) (hv : v ∈ V) :
    (ivsRhoNode1 FF)^[V.ncard] v = v := by
  have h2 := w6a_to_p2 h hedge
  show (ivsRhoNode1_p2 FF)^[V.ncard] v = v
  rw [w6a_iter_ivs_eq h2 hv V.ncard, Nat.mul_comm]
  exact w6a_period_mul _ (w6a_iter_rho_card h2 hv) (V.ncard - 1)

theorem w6a9_clf2 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) :
    convexLocalFan_p2 V E FF := by
  obtain ⟨hlf, hcvx⟩ := h
  obtain ⟨-, -, -, -, -, hsub, -⟩ := localFan_data hlf
  refine ⟨localFan_p2.of_LocalFan_noIso hlf hedge, fun d hd => ⟨?_, ?_⟩⟩
  · show azimInFan_p3 d E ≤ Real.pi
    rw [← azimInFan_eq_azimInFan_p3 hlf.1 (hsub hd)]; exact (hcvx d hd).1
  · show V ⊆ wedgeInFanGe_p3 d E
    rw [← wedgeInFanGe_eq_wedgeInFanGe_p3 hlf.1 (hsub hd)]; exact (hcvx d hd).2

/-! ## Azimuth Sum, Cardinality & Cross-Product Sign Identities -/

theorem ORDER_AZIM_SUM2Pi_0 {x y z : V3} {n : ℕ} {g : ℕ → V3}
    (h1 : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (h2 : ∀ i ∈ Finset.Ico 0 (n + 1), ¬ Collinear ℝ ({x, y, g i} : Set V3))
    (h3 : g (n + 1) = g 0) (h4 : 0 < n)
    (h5 : ∀ j ∈ Finset.Ico 0 (n + 1), ∀ k ∈ Finset.Ico 0 (n + 1), j < k →
      azim x y z (g j) < azim x y z (g k)) :
    (∑ i ∈ Finset.Ico 0 (n + 1), azim x y (g i) (g (i + 1))) = 2 * Real.pi := by
  have hcol : ∀ i, i < n + 1 → ¬ Collinear3 x y (g i) := fun i hi =>
    h2 i (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hi⟩)
  have hlt : ∀ p q, p < q → q < n + 1 → azim x y z (g p) < azim x y z (g q) := fun p q hpq hqn =>
    h5 p (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩) q (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hqn⟩) hpq
  have key : ∀ p q, p < q → q < n + 1 →
      azim x y (g p) (g q) = azim x y z (g q) - azim x y z (g p) := fun p q hpq hqn => by
    have h := AZIM_BASE_SHIFT_LE x y z (g p) (g p) (g q)
      h1 (hcol p (by omega)) (hcol p (by omega)) (hcol q hqn) le_rfl (hlt p q hpq hqn).le
    rw [azim_self] at h; linarith
  have htel : ∑ i ∈ Finset.range n, azim x y (g i) (g (i + 1)) = azim x y z (g n) - azim x y z (g 0) := by
    have hcongr : ∑ i ∈ Finset.range n, azim x y (g i) (g (i + 1)) =
        ∑ i ∈ Finset.range n, (azim x y z (g (i + 1)) - azim x y z (g i)) :=
      Finset.sum_congr rfl fun i hi => key i (i + 1) (Nat.lt_succ_self i) (by simp only [Finset.mem_range] at hi; omega)
    rw [hcongr, Finset.sum_range_sub (fun i => azim x y z (g i)) n]
  have hwrap : azim x y (g n) (g (n + 1)) = 2 * Real.pi - (azim x y z (g n) - azim x y z (g 0)) := by
    rw [h3, azim_compl (hcol 0 (by omega)) (hcol n (by omega)), key 0 n h4 (by omega)]
    have hpos : 0 < azim x y z (g n) - azim x y z (g 0) := sub_pos.mpr (hlt 0 n h4 (by omega))
    simp [hpos.ne']
  rw [show Finset.Ico 0 (n + 1) = Finset.range (n + 1) by ext i; simp, Finset.sum_range_succ, htel, hwrap]
  ring

theorem LOCAL_FAN_NOT_EMPTY_FF {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) : FF ≠ ∅ := by
  obtain ⟨_, x, _, hFF, _, _⟩ := h
  exact Set.ne_empty_iff_nonempty.mpr ⟨x, hFF ▸ mem_orbitMap_self _ x⟩

theorem LOCAL_FAN_NOT_CARD_FF_GE_2 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : LocalFan V E FF) : 2 ≤ FF.ncard := by
  obtain ⟨hfan, x, hx, hFF, -, -⟩ := h
  have hsub : FF ⊆ dart1OfFan V E := hFF ▸
    (orbitMap_subset_of_permutesOn (hypermapOfFan 0 V E hfan).faceMap_permutes hx).trans
      (p7w2_coe_darts hfan).subset
  have h1le : 0 < FF.ncard :=
    (Set.ncard_pos ((finite_dart1_fan hfan).subset hsub)).mpr ⟨x, hFF ▸ mem_orbitMap_self _ x⟩
  by_contra hlt; push Not at hlt
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (show FF.ncard = 1 by omega)
  have hxy : x = y := Set.mem_singleton_iff.mp (hy ▸ hFF ▸ mem_orbitMap_self _ x)
  have hfix : (hypermapOfFan 0 V E hfan).faceMap x = x := by
    have hmem := pow_apply_mem_orbitMap (hypermapOfFan 0 V E hfan).faceMap 1 x
    rw [← hFF, hy, ← hxy] at hmem; simpa using hmem
  have hxd : x ∈ dart1OfFan V E := (p7w2_coe_darts hfan) ▸ Finset.mem_coe.mpr hx
  simp only [p7w2_apply_faceMap hfan x, hxd, ↓reduceIte] at hfix
  exact f_fan_no_fix hfan x hxd hfix

theorem SIN_AZIM_MUTUAL_CROSS (u v w : V3) :
    (Real.sin (azim (0 : V3) u v w) < 0 ↔ (cross3 u v) ⬝ᵥ w < 0) ∧
    (0 < Real.sin (azim (0 : V3) u v w) ↔ 0 < (cross3 u v) ⬝ᵥ w) ∧
    (Real.sin (azim (0 : V3) u v w) ≤ 0 ↔ (cross3 u v) ⬝ᵥ w ≤ 0) ∧
    (0 ≤ Real.sin (azim (0 : V3) u v w) ↔ 0 ≤ (cross3 u v) ⬝ᵥ w) ∧
    (Real.sin (azim (0 : V3) u v w) = 0 ↔ (cross3 u v) ⬝ᵥ w = 0) := by
  set C := ((cross3 u v) ⬝ᵥ w : ℝ)
  have hsin : ∃ t : ℝ, 0 < t ∧ Real.sin (azim (0 : V3) u v w) = t * C := by
    by_cases hcol : Collinear3 (0 : V3) u v ∨ Collinear3 (0 : V3) u w
    · refine ⟨1, one_pos, ?_⟩
      have haz : azim (0 : V3) u v w = 0 := by unfold azim; simp [hcol]
      have hc : C = 0 := by
        by_cases hu : u = 0
        · simp [C, hu, p7w_cross3_zero_left]
        · rcases hcol with h | h
          · obtain ⟨c, hc⟩ := (collinear3_iff_smul hu).mp h
            rw [sub_zero, sub_zero] at hc
            simp [C, hc, p7w_cross3_smul_right_self]
          · obtain ⟨c, hc⟩ := (collinear3_iff_smul hu).mp h
            rw [sub_zero, sub_zero] at hc
            simp only [C, hc, coe_smulP, dotProduct_smul, smul_eq_mul]
            rw [coe_cross3P, dotProduct_comm, dot_self_cross, mul_zero]
      rw [haz, hc, Real.sin_zero, mul_zero]
    · obtain ⟨hn1, hn2⟩ := not_or.mp hcol
      obtain ⟨t, ht, hJ⟩ := JBDNJJB hn1 hn2
      exact ⟨t, ht, by rw [hJ]; rfl⟩
  obtain ⟨t, ht, hs⟩ := hsin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hs]
  · exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · exact mul_pos_iff_of_pos_left ht
  · exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · exact mul_nonneg_iff_of_pos_left ht
  · simp [ht.ne']

theorem CROSS_POSITIVE_MULTIPLE_AZIM_AXIS {x y z : V3} (hx : x ≠ 0)
    (h1 : x ⬝ᵥ y = 0) (h2 : x ⬝ᵥ z = 0)
    (h3 : 0 < azim (0 : V3) x y z) (h4 : azim (0 : V3) x y z < Real.pi) :
    ∃ a : ℝ, 0 < a ∧ cross3 y z = a • x := by
  have hBAC : crossProduct (x : Fin 3 → ℝ) ((cross3 y z : V3) : Fin 3 → ℝ) = 0 := by
    rw [coe_cross3P, cross_cross_eq_smul_sub_smul',
      show ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((z : V3) : Fin 3 → ℝ) = 0 from p7w_dot_coe ▸ h2,
      show ((y : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 from by
        rw [dotProduct_comm, ← p7w_dot_coe]; exact h1,
      zero_smul, zero_smul, sub_zero]
  have hx' : ((x : V3) : Fin 3 → ℝ) ≠ 0 := fun h0 => hx (p7w_v3_eq h0)
  have hdep : ¬ LinearIndependent ℝ ![((x : V3) : Fin 3 → ℝ), ((cross3 y z : V3) : Fin 3 → ℝ)] :=
    fun hli => (crossProduct_ne_zero_iff_linearIndependent.mpr hli) hBAC
  rw [LinearIndependent.pair_iff' hx'] at hdep; push Not at hdep
  obtain ⟨c, hc⟩ := hdep
  have hcz : cross3 y z = c • x := p7w_v3_eq (by rw [coe_smulP]; exact hc.symm)
  have hpos1 : (0 : ℝ) < (cross3 x y) ⬝ᵥ z :=
    (SIN_AZIM_MUTUAL_CROSS x y z).2.1.mp (Real.sin_pos_of_pos_of_lt_pi h3 h4)
  have hxx : (0 : ℝ) < x ⬝ᵥ x := by
    rw [← norm_sq_eq_dot]; exact pow_pos (norm_pos_iff.mpr hx) 2
  have hkey : (0 : ℝ) < c * (x ⬝ᵥ x) := by
    have hcyc : ((cross3 x y) ⬝ᵥ z : ℝ) = (cross3 y z) ⬝ᵥ x := by
      rw [p7w_dot_coe, p7w_dot_coe, coe_cross3P, coe_cross3P, dotProduct_comm,
        triple_product_permutation, dotProduct_comm]
    rw [hcyc, hcz, p7w_dot_coe, coe_smulP, smul_dotProduct, smul_eq_mul, ← p7w_dot_coe] at hpos1
    exact hpos1
  exact ⟨c, (mul_pos_iff_of_pos_right hxx).mp hkey, hcz⟩

/-! ## `fanPerimeter` & Invariance -/

noncomputable def fanPerimeter (V : Set V3) (_E : Set (Set V3)) (FF : Set (V3 × V3)) : ℝ :=
  let v := Classical.epsilon (fun v : V3 => v ∈ V)
  ∑ i ∈ Finset.range ((FF.ncard - 1 : ℕ) + 1),
    arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v)

theorem p7w3_period_all {α : Type*} (f : α → α) {x : α} {k : ℕ}
    (hx : f^[k] x = x) (j : ℕ) : f^[k] (f^[j] x) = f^[j] x := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hx]

private theorem p7w3_sum_mod_shift {k m : ℕ} (hk : 0 < k) (hmk : m < k) (f : ℕ → ℝ)
    (hper : ∀ j, f (j + k) = f j) :
    ∑ i ∈ Finset.range k, f (i + m) = ∑ i ∈ Finset.range k, f i := by
  have hper_mul : ∀ q x, f (x + k * q) = f x := fun q x => by
    induction q with
    | zero => simp
    | succ q ih => rw [show x + k * (q + 1) = (x + k * q) + k by ring, hper, ih]
  have step1 : ∑ i ∈ Finset.range k, f (i + m) = ∑ i ∈ Finset.range k, f ((i + m) % k) :=
    Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [← Nat.mod_add_div (i + m) k]
      exact hper_mul _ _
  rw [step1]
  refine Finset.sum_nbij' (fun i => (i + m) % k) (fun j => (j + k - m) % k)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hk))
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hk)) ?_ ?_ (fun _ _ => rfl)
  · intro i hi; simp only [Finset.mem_range] at hi
    rcases Nat.lt_or_ge (i + m) k with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show i + m + k - m = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hm1 : (i + m) % k = i + m - k := by
        nth_rw 1 [← Nat.sub_add_cancel hge]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, show i + m - k + k - m = i by omega, Nat.mod_eq_of_lt hi]
  · intro j hj; simp only [Finset.mem_range] at hj
    rcases Nat.lt_or_ge j m with hlt | hge
    · have hm1 : (j + k - m) % k = j + k - m := Nat.mod_eq_of_lt (by omega)
      rw [hm1, show j + k - m + m = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hm1 : (j + k - m) % k = j - m := by
        rw [show j + k - m = (j - m) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, show j - m + m = j by omega, Nat.mod_eq_of_lt hj]

theorem FAN_PERIMETER_INVARIANT {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v : V3) (hv : v ∈ V) :
    fanPerimeter V E FF =
      ∑ i ∈ Finset.range ((FF.ncard - 1 : ℕ) + 1),
        arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v) := by
  have h2 := w6a_to_p2 h hedge
  have hcard : FF.ncard = V.ncard := LOFA_IMP_CARD_FF_V_EQ h2
  have hv0 : 0 < V.ncard := w6a_vcard_pos h2 hv
  have hwV : Classical.epsilon (fun z : V3 => z ∈ V) ∈ V := Classical.epsilon_spec ⟨v, hv⟩
  obtain ⟨m, hmk, hmwe⟩ := LOCAL_FAN_ORBIT_MAP_EXPLICIT_LA7 h hedge v _ hv hwV
  unfold fanPerimeter; dsimp only
  rw [hmwe, show (FF.ncard - 1 : ℕ) + 1 = V.ncard by rw [hcard]; omega]
  simp only [← Function.iterate_add_apply, Nat.add_right_comm]
  have hK : ∀ n : ℕ, (rhoNode1 FF)^[n + V.ncard] v = (rhoNode1 FF)^[n] v := fun n => by
    rw [Nat.add_comm, Function.iterate_add_apply, p7w3_period_all (rhoNode1 FF) (w6a_iter_rho_card h2 hv) n]
  exact p7w3_sum_mod_shift hv0 hmk
    (fun i => arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v))
    fun j => by simp only [hK j, show j + V.ncard + 1 = (j + 1) + V.ncard by ring, hK (j + 1)]

theorem FAN_PERIMETER_INVARIANT_CARD_V {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v : V3) (hv : v ∈ V) :
    fanPerimeter V E FF =
      ∑ i ∈ Finset.range ((V.ncard - 1 : ℕ) + 1),
        arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v) := by
  rw [FAN_PERIMETER_INVARIANT h hedge v hv, LOFA_IMP_CARD_FF_V_EQ (w6a_to_p2 h hedge)]

theorem FAN_PERIMETER {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) :
    fanPerimeter V E FF = setSum V (fun v : V3 => arcV (0 : V3) v (rhoNode1 FF v)) := by
  have h2 := w6a_to_p2 h hedge
  obtain ⟨d, hdFF⟩ : FF.Nonempty := Set.ne_empty_iff_nonempty.mp (LOCAL_FAN_NOT_EMPTY_FF h)
  have hv : d.1 ∈ V := (WRGCVDR_BIJ h2).1 hdFF
  obtain ⟨p, hp0, -, hdis, hcover, hcard⟩ := w6a_orbit_cycle (fun z hz => WRGCVDR_ORBIT h2 z hz) hv
  have hVfin : V.Finite := hcover ▸ (Set.finite_Iio p).image (fun n : ℕ => (rhoNode1_p2 FF)^[n] d.1)
  rw [FAN_PERIMETER_INVARIANT_CARD_V h hedge d.1 hv, hcard, show p - 1 + 1 = p by omega]
  simp only [setSum, hVfin, ↓reduceDIte]
  refine Finset.sum_nbij (fun i => (rhoNode1_p2 FF)^[i] d.1)
    (fun i _ => hVfin.mem_toFinset.mpr (w6a_iter_rho_mem h2 hv i)) ?_ ?_
    (fun i _ => by rw [Function.iterate_succ_apply']; rfl)
  · intro i hi j hj hcon
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hcon (hdis i j hlt hj)
    · exact heq
    · exact absurd hcon.symm (hdis j i hgt hi)
  · intro b hb
    obtain ⟨n, hn, hnb⟩ := show b ∈ {(rhoNode1_p2 FF)^[n] d.1 | n < p} from
      hcover ▸ hVfin.mem_toFinset.mp hb
    exact ⟨n, Finset.mem_range.mpr hn, hnb⟩

theorem LOCAL_FAN_IMP_HEDGE {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) : ∀ v ∈ V, ∃ w, {v, w} ∈ E := fun v hv => by
  obtain ⟨-, -, -, -, -, hee⟩ := h
  have h2 : (ee v E).ncard = 2 := hee v hv
  rcases Set.eq_empty_or_nonempty (ee v E) with h0 | ⟨w, hw⟩
  · simp [h0] at h2
  · exact ⟨w, hw⟩

theorem FAN_PERIMETER_LE_2PI_OF_CARD_LE {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hcard : V.ncard ≤ 2) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  have h2 := w6a_to_p2 h.1 hed
  obtain ⟨d0, hd0⟩ : FF.Nonempty := Set.ne_empty_iff_nonempty.mp (LOCAL_FAN_NOT_EMPTY_FF h.1)
  rw [FAN_PERIMETER_INVARIANT h.1 hed d0.1 ((WRGCVDR_BIJ h2).1 hd0), LOFA_IMP_CARD_FF_V_EQ h2]
  refine (Finset.sum_le_sum fun _ _ => Real.arccos_le_pi _).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range 2)
    (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ _ _ => Real.pi_pos.le)).trans ?_
  simp

end Kepler.Text
end

/-! ### Section: `CircularLunar` -/
section
attribute [local instance 2000] instDecidableEqProd

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

private theorem p9w_azimSpec_axis_smul {v w u w1 w2 : V3} {θ c : ℝ}
    (hc : 0 < c) (hu : u - v = c • (w - v)) (hspec : AzimSpec v w w1 w2 θ) :
    AzimSpec v u w1 w2 θ := by
  obtain ⟨hθ0, hθ1, h1, h2, hframes⟩ := hspec
  refine ⟨hθ0, hθ1, h1 / c, h2 / c, fun e1 e2 e3 he hax hu_ne => ?_⟩
  have hwv : w ≠ v := fun h => hu_ne (sub_eq_zero.mp (by rw [hu, h, sub_self, smul_zero]))
  have hwv_eq : (w - v : V3) = (c⁻¹ * dist u v) • e3 := by
    rw [mul_smul, ← hax, hu, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have he3 : ‖e3‖ = 1 := by
    have hsq : ‖e3‖ ^ 2 = 1 := by rw [norm_sq_eq_dot, he.2.2.1]
    nlinarith [norm_nonneg e3]
  have hdist : dist w v = c⁻¹ * dist u v := by
    rw [dist_eq_norm, hwv_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) dist_nonneg), he3, mul_one]
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 he (hdist ▸ hwv_eq) hwv
  exact ⟨ψ, r1, r2, by rw [hrep1, hu, smul_smul, div_mul_cancel₀ _ hc.ne'],
    by rw [hrep2, hu, smul_smul, div_mul_cancel₀ _ hc.ne'], hr1, hr2⟩

private theorem p9w_collinear3_axis_smul {e z : V3} {a : ℝ} (ha : a ≠ 0) (hw : e ≠ 0) :
    Collinear3 0 (a • e) z ↔ Collinear3 0 e z := by
  constructor <;> intro hcol <;> by_cases hwz : z = 0
  · exact hwz ▸ p7w_col_131 0 e
  · obtain ⟨t, ht⟩ := (collinear3_iff_smul (smul_ne_zero ha hw)).mp hcol
    exact (collinear3_iff_smul hw).mpr ⟨t * a, by simp only [ht, sub_zero, smul_smul]⟩
  · exact hwz ▸ p7w_col_131 0 (a • e)
  · obtain ⟨t, ht⟩ := (collinear3_iff_smul hw).mp hcol
    exact (collinear3_iff_smul (smul_ne_zero ha hw)).mpr
      ⟨t / a, by simp only [ht, sub_zero, smul_smul, div_mul_cancel₀ _ ha]⟩

private theorem p9w_azim_axis_smul {e u w1 w2 : V3} {a : ℝ} (ha : 0 < a) (hu : u = a • e) :
    azim 0 u w1 w2 = azim 0 e w1 w2 := by
  have hct : ∀ z : V3, Collinear3 0 u z ↔ Collinear3 0 e z := fun z => by
    by_cases hw : e = 0
    · subst hw; rw [hu, smul_zero]
    · rw [hu]; exact p9w_collinear3_axis_smul ha.ne' hw
  by_cases h1c : Collinear3 0 e w1
  · simp only [azim, h1c, (hct w1).mpr h1c, true_or, ↓reduceIte]
  · by_cases h2c : Collinear3 0 e w2
    · simp only [azim, h2c, (hct w2).mpr h2c, or_true, ↓reduceIte]
    · have hn1 : ¬ Collinear3 0 u w1 := mt (hct w1).mp h1c
      have hn2 : ¬ Collinear3 0 u w2 := mt (hct w2).mp h2c
      have hspecE : AzimSpec 0 e w1 w2 (azim 0 e w1 w2) := by
        unfold azim; simp only [h1c, h2c, or_self, ↓reduceIte]
        exact Classical.epsilon_spec (azimSpec_exists h1c h2c)
      exact azim_eq_of_spec hn1 hn2
        (p9w_azimSpec_axis_smul ha (by rw [hu, sub_zero, sub_zero]) hspecE)

private theorem p9w_smul_mem_affineSpan_zero (a : V3) (c : ℝ) :
    c • a ∈ affineSpan ℝ ({0, a} : Set V3) := by
  show c • a ∈ (affineSpan ℝ (insert 0 ({a} : Set V3)) : Set V3)
  rw [affineSpan_insert_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a))

private theorem p9w_notCollinear3_of_cyclicSet {W : Set V3} {e x : V3}
    (hcy : cyclicSet_p3 W 0 e) (hx : x ∈ W) : ¬ Collinear3 0 e x := fun hcol => by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm hcy.1)).mp hcol
  simp only [sub_zero] at hc
  exact Set.notMem_empty x <| hcy.2.2.2 ▸ Set.mem_inter hx (hc ▸ p9w_smul_mem_affineSpan_zero e c)

private theorem dot_cross_ortho_id (a b c d : Fin 3 → ℝ) :
    (a ⬝ᵥ a) * (crossProduct b c ⬝ᵥ d) - (crossProduct b c ⬝ᵥ a) * (a ⬝ᵥ d) =
      (a ⬝ᵥ b) * (crossProduct a c ⬝ᵥ d) - (a ⬝ᵥ c) * (crossProduct a b ⬝ᵥ d) := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring

private theorem dot_self_pos_of_ne_zero {v : V3} (hv : v ≠ 0) :
    (0 : ℝ) < ((v : V3) : Fin 3 → ℝ) ⬝ᵥ ((v : V3) : Fin 3 → ℝ) := by
  have : (0 : ℝ) < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  rwa [norm_sq_eq_dot, p7w_dot_coe] at this

private theorem kchmamg_of_planar {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h2 : localFan_p2 V E FF)
    (hplane : ∃ P : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        P = affineSpan ℝ ({u, v, w} : Set V3)) ∧ (0 : V3) ∈ P ∧ V ⊆ P) :
    ∃ A : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        A = affineSpan ℝ ({u, v, w} : Set V3)) ∧
      (0 : V3) ∈ A ∧ V ⊆ A ∧
      ∃ e : V3,
        (∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) ∧
        cyclicSet_p3 V 0 e ∧
        ∀ v ∈ V,
          azimCycle_p2 V 0 e v = rhoNode1_p2 FF v ∧
            azim 0 e v (rhoNode1_p2 FF v) = dihV 0 e v (rhoNode1_p2 FF v) ∧
            azim 0 e v (rhoNode1_p2 FF v) = arcV 0 v (rhoNode1_p2 FF v) ∧
            azim 0 e v (rhoNode1_p2 FF v) < Real.pi := by
  obtain ⟨P, ⟨uP, vP, wP, hncP, hdefP⟩, h0P, hVP⟩ := hplane
  have ⟨_, _, _, _, _, _, ⟨z0, _, hFFz⟩, _⟩ := h2
  set p : V3 := z0.1
  have hp : p ∈ V := (WRGCVDR_BIJ h2).1 (hFFz ▸ ⟨0, rfl⟩)
  set q : V3 := rhoNode1_p2 FF p
  have hq : q ∈ V := LOFA_IN_V_SO_DO_RHO_NODE_V h2 hp
  have hnc : ¬ Collinear ℝ ({(0 : V3), p, q} : Set V3) := LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hp
  set e : V3 := WithLp.toLp 2 (crossProduct ((p : V3) : Fin 3 → ℝ) ((q : V3) : Fin 3 → ℝ))
  have hne0 : e ≠ 0 := fun hc => hnc (COLLINEAR_CROSS_0.mpr (by simpa [sub_zero, e] using hc))
  have h2e := dot_self_pos_of_ne_zero hne0
  set n : Fin 3 → ℝ := crossProduct ((vP - uP : V3) : Fin 3 → ℝ) ((wP - uP : V3) : Fin 3 → ℝ)
  have hnn : (0 : ℝ) < n ⬝ᵥ n :=
    dot_self_pos_of_ne_zero (v := WithLp.toLp 2 n) (fun h => hncP (COLLINEAR_CROSS_0.mpr h))
  have hn_sub : ∀ x ∈ P, n ⬝ᵥ ((x - uP : V3) : Fin 3 → ℝ) = 0 := by
    let f : V3 →ₗ[ℝ] ℝ :=
      { toFun := fun y => n ⬝ᵥ ((y : V3) : Fin 3 → ℝ)
        map_add' := fun a b => dotProduct_add _ _ _
        map_smul' := fun c a => by simp [dotProduct_smul] }
    have hsubS : affineSpan ℝ ({uP, vP, wP} : Set V3) ≤ AffineSubspace.mk' uP (LinearMap.ker f) :=
      affineSpan_le.mpr fun y hy => by
        change f (y -ᵥ uP) = 0
        rcases hy with hy | hy | hy
        · rw [hy]; simp [f]
        · rw [hy]; show n ⬝ᵥ ((vP - uP : V3) : Fin 3 → ℝ) = 0
          exact (dotProduct_comm _ _).trans (dot_self_cross _ _)
        · rw [hy]; show n ⬝ᵥ ((wP - uP : V3) : Fin 3 → ℝ) = 0
          exact (dotProduct_comm _ _).trans (dot_cross_self _ _)
    exact fun x hx => by rw [hdefP] at hx; exact hsubS hx
  have hn_zero : ∀ x ∈ P, n ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 := fun x hx => by
    have h1 : n ⬝ᵥ ((x : V3) : Fin 3 → ℝ) - n ⬝ᵥ ((uP : V3) : Fin 3 → ℝ) = 0 := by
      simpa [coe_subP, dotProduct_sub] using hn_sub x hx
    have h0 : -(n ⬝ᵥ ((uP : V3) : Fin 3 → ℝ)) = 0 := by
      simpa [coe_subP, coe_zeroV, dotProduct_sub] using hn_sub 0 h0P
    linarith
  have hdotA : ∀ x ∈ P, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 := fun x hx => by
    have hid := dot_cross_ortho_id n p q x
    rw [hn_zero p (hVP hp), hn_zero q (hVP hq), hn_zero x hx] at hid
    simp only [zero_mul, mul_zero, sub_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left hnn.ne'
  have hVset : {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} = V :=
    LOOP_SET_DETER_FIRTS_ELMS (fun y hy => LOCAL_FAN_ORBIT_MAP_V h2 hy) p hp
  have hU : {(rhoNode1_p2 FF)^[n0] p | n0 ≤ V.ncard} = V := by
    have hUins : {(rhoNode1_p2 FF)^[n0] p | n0 ≤ V.ncard} =
        insert ((rhoNode1_p2 FF)^[V.ncard] p) {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} := by
      ext z; constructor
      · rintro ⟨m, hm, rfl⟩
        rcases lt_or_eq_of_le hm with h | rfl
        · exact Or.inr ⟨m, h, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨V.ncard, le_rfl, rfl⟩
        · exact ⟨m, hm.le, rfl⟩
    rw [hUins, hVset, Set.insert_eq_of_mem (LOCAL_FAN_ORBIT_MAP_VITER h2 hp _)]
  obtain ⟨hcyc, hpos, hcycaz, -⟩ := KOMWBWC (v := p) (l := V.ncard) (U := V)
    (P := P) (e := e) (ls := q) h2 hp hU ⟨uP, vP, wP, hncP, hdefP⟩ h0P hVP rfl
  refine ⟨P, ⟨uP, vP, wP, hncP, hdefP⟩, h0P, hVP, e, hdotA, hcyc, fun z hzV => ?_⟩
  have hncE : ∀ y ∈ V, ¬ Collinear3 0 e y := fun y hy hc2 =>
    CYCLIC_SET_IMP_NOT_COLLINEAR hcyc y hy <| by
      show Collinear ℝ ({y, (0 : V3), e} : Set V3)
      rw [show ({y, (0 : V3), e} : Set V3) = {0, e, y} by ext; simp; tauto]; exact hc2
  obtain ⟨m, hm, hzm⟩ := hVset.symm ▸ hzV
  have hrz : rhoNode1_p2 FF z = (rhoNode1_p2 FF)^[m + 1] p := by rw [Function.iterate_succ_apply', ← hzm]
  have hmix : 0 < (WithLp.toLp 2 (crossProduct ((e : V3) : Fin 3 → ℝ)
      ((z : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (rhoNode1_p2 FF z : V3) := by
    show crossProduct ((e : V3) : Fin 3 → ℝ) ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) > 0
    rw [show crossProduct ((e : V3) : Fin 3 → ℝ) ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) =
      crossProduct ((z : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) by
      simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring, hrz, ← hzm]
    exact hpos m hm
  have hrzV := LOFA_IN_V_SO_DO_RHO_NODE_V h2 hzV
  have hpair := MIXED_PROD_POS_IMP_RANGE_AZIM (hncE z hzV) (hncE _ hrzV) hmix
  have hdih := azim_dihv_same (hncE z hzV) (hncE _ hrzV) hpair.2
  refine ⟨hcycaz z m hzm.symm hm, hdih, ?_, hpair.2⟩
  have hve' : ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]; exact hdotA z (hVP hzV)
  have hrve' : ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]; exact hdotA _ (hVP hrzV)
  rw [hdih]; unfold dihV
  simp only [sub_zero, hve', hrve', zero_smul, sub_zero]
  exact (WHEN_A_B_POS_ARCV_STABLE h2e h2e).symm

theorem FAN_PERIMETER_LE_2PI_OF_CIRCULAR_STRUCT {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    (hplane : ∃ P : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        P = affineSpan ℝ ({u, v, w} : Set V3)) ∧ (0 : V3) ∈ P ∧ V ⊆ P)
    (_hint : ∀ v ∈ V, interiorAngle1 0 FF v = Real.pi) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  have hcl' : LocalFan V E FF := hcl.1
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl' hed
  obtain ⟨A, ⟨uP, vP, wP, hncP, hdefP⟩, h0A, hVA, e, heA, hcyc, hvc⟩ := kchmamg_of_planar h2 hplane
  obtain ⟨d0, hd0⟩ := Set.ne_empty_iff_nonempty.mp (LOCAL_FAN_NOT_EMPTY_FF hcl')
  have hv0 : d0.1 ∈ V := (WRGCVDR_BIJ h2).1 hd0
  have hmem : ∀ i : ℕ, (rhoNode1 FF)^[i] d0.1 ∈ V := w6a_iter_rho_mem h2 hv0
  have hncE : ∀ z ∈ V, ¬ Collinear ℝ ({(0 : V3), e, z} : Set V3) :=
    fun z hz => p9w_notCollinear3_of_cyclicSet hcyc hz
  have he0 : e ≠ 0 := fun hz => hncE (rhoNode1 FF d0.1) (hmem 1) (hz ▸ collinear3_of_eq rfl)
  have hv0ne : d0.1 ≠ 0 := fun hz =>
    LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hv0 (hz ▸ collinear3_of_eq rfl)
  have hpos : 0 < azim 0 e d0.1 (rhoNode1 FF d0.1) :=
    lt_of_le_of_ne (azim_nonneg _ _ _ _) <| Ne.symm fun hz0 => by
      obtain ⟨c', hc'0, e', hx'⟩ := (affGt_pair_iff
        (fun h => hncE d0.1 hv0 (by rw [h]; exact collinear3_of_eq rfl))
        hv0ne (fun h => hncE d0.1 hv0 (by rw [h]; exact collinear3_pair_right rfl))).mp
        ((azim_eq_zero_iff_alt (hncE d0.1 hv0) (hncE _ (hmem 1))).mp hz0)
      have hx'' : rhoNode1 FF d0.1 = e' • e + c' • d0.1 := by simpa [add_comm] using hx'
      have hcongr : e' * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) = 0 := by
        have h := congrArg (fun w : V3 => ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((w : V3) : Fin 3 → ℝ)) hx''
        simp only [show ∀ a b : V3, ((a + b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) + (b : Fin 3 → ℝ) from
          fun _ _ => rfl, coe_smulP, dotProduct_add, dotProduct_smul, smul_eq_mul,
          heA _ (hVA hv0), mul_zero, add_zero] at h
        rw [heA (rhoNode1 FF d0.1) (hVA (hmem 1))] at h
        exact h.symm
      have he'0 : e' = 0 := (mul_eq_zero.mp hcongr).resolve_right (dot_self_pos_of_ne_zero he0).ne'
      exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hv0
        ((collinear3_iff_smul hv0ne).mpr ⟨c', by
          simp only [sub_zero]
          change rhoNode1 FF d0.1 = c' • d0.1
          rw [hx'', he'0, zero_smul, zero_add]⟩)
  obtain ⟨a, ha0, hcpl⟩ := CROSS_POSITIVE_MULTIPLE_AZIM_AXIS he0
    (by rw [p7w_dot_coe]; exact heA d0.1 (hVA hv0))
    (by rw [p7w_dot_coe]; exact heA _ (hVA (hmem 1))) hpos (hvc d0.1 hv0).2.2.2
  have hcnc : ∀ z ∈ V, ¬ Collinear ℝ ({(0 : V3), cross3 d0.1 (rhoNode1 FF d0.1), z} : Set V3) :=
    fun z hz hc => hncE z hz ((p9w_collinear3_axis_smul ha0.ne' he0).mp (hcpl ▸ hc))
  have hge2 : 2 ≤ V.ncard := (LOFA_IMP_CARD_FF_V_EQ h2) ▸ LOCAL_FAN_NOT_CARD_FF_GE_2 hcl'
  have hmono := RHO_NODE1_MONO_WITH_AZIM h2 hv0 (l := V.ncard - 1)
    (U := {(rhoNode1_p2 FF)^[n] d0.1 | n ≤ V.ncard - 1}) rfl ⟨uP, vP, wP, hncP, hdefP⟩ h0A
    (fun _ ⟨n, _, hEq⟩ => hEq ▸ hVA (hmem n)) (p7w_v3_eq rfl)
  have hsum := ORDER_AZIM_SUM2Pi_0 (x := 0) (y := cross3 d0.1 (rhoNode1 FF d0.1)) (z := d0.1)
    (n := V.ncard - 1) (g := fun i => (rhoNode1 FF)^[i] d0.1)
    (hcnc d0.1 hv0) (fun i _ => hcnc _ (hmem i))
    (by rw [show V.ncard - 1 + 1 = V.ncard by omega]; exact w6a_iter_rho_card h2 hv0)
    (by omega) (fun j hj k hk hjk => hmono j k hjk (by simp at hk; omega) (by simp at hk; omega))
  refine le_of_eq ?_
  rw [FAN_PERIMETER_INVARIANT hcl' hed d0.1 hv0, LOFA_IMP_CARD_FF_V_EQ h2]
  rw [show (Finset.Ico 0 (V.ncard - 1 + 1)) = Finset.range (V.ncard - 1 + 1) by ext; simp] at hsum
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum
  rw [p9w_azim_axis_smul ha0 hcpl, Function.iterate_succ_apply']
  exact (hvc _ (hmem i)).2.2.1.symm

private theorem p10w_sum_range_telescope (f : ℕ → ℝ) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, (f (k + 1) - f k)) = f n - f 0
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, p10w_sum_range_telescope f n]; ring

private theorem p10w_half_sum {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h2 : localFan_p2 V E FF) {b e : V3} (hb : b ∈ V) {p : ℕ} (hp0 : 0 < p)
    (hpV : p < V.ncard) (hend : (rhoNode1 FF)^[p] b = e)
    (hcol : Collinear ℝ ({(0 : V3), b, e} : Set V3))
    (hperp : ∀ k : ℕ, k ≤ p → (cross3 b (rhoNode1 FF b)) ⬝ᵥ ((rhoNode1 FF)^[k] b) = 0)
    (hplane : ∀ k : ℕ, k ≤ p →
      (rhoNode1 FF)^[k] b ∈ affineSpan ℝ ({(0 : V3), b, rhoNode1 FF b} : Set V3)) :
    (∑ k ∈ Finset.range p, arcV (0 : V3) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b)) ≤ Real.pi := by
  have hmem := w6a_iter_rho_mem h2 hb
  have hnc0 := LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hb
  have haxne : cross3 b (rhoNode1 FF b) ≠ 0 := fun hz => hnc0 <| COLLINEAR_CROSS_0.mpr <| by
    have hcoe : (WithLp.toLp 2 (crossProduct ((b - 0 : V3) : Fin 3 → ℝ)
        ((rhoNode1 FF b - 0 : V3) : Fin 3 → ℝ)) : V3) = cross3 b (rhoNode1 FF b) :=
      p7w_v3_eq (by rw [coe_toLp, coe_subP, coe_subP, coe_zeroV, sub_zero, sub_zero, coe_cross3P])
    change WithLp.toLp 2 (crossProduct ((b - 0 : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF b - 0 : V3) : Fin 3 → ℝ)) = 0
    rw [hcoe, hz]
  have hcnc : ∀ k ≤ p, ¬ Collinear3 0 (cross3 b (rhoNode1 FF b)) ((rhoNode1 FF)^[k] b) := fun k hk hcon => by
    obtain ⟨c, hc⟩ := (collinear3_iff_smul haxne).mp hcon
    simp only [sub_zero] at hc
    have hd : c * (((cross3 b (rhoNode1 FF b) : V3) : Fin 3 → ℝ) ⬝ᵥ (cross3 b (rhoNode1 FF b) : V3)) = 0 := by
      have h := hperp k hk; rwa [hc, p7w_dot_coe, coe_smulP, dotProduct_smul] at h
    have hc0 : c = 0 := (mul_eq_zero.mp hd).resolve_right (dot_self_pos_of_ne_zero haxne).ne'
    exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 (hmem k) (by
      change Collinear ℝ ({0, (rhoNode1 FF)^[k] b, rhoNode1 FF ((rhoNode1 FF)^[k] b)} : Set V3)
      rw [hc, hc0, zero_smul]; exact collinear3_of_eq rfl)
  have hmono := RHO_NODE1_MONO_WITH_AZIM h2 hb (l := p) (U := {(rhoNode1_p2 FF)^[n'] b | n' ≤ p})
    rfl ⟨0, b, rhoNode1 FF b, hnc0, rfl⟩ (subset_affineSpan ℝ _ (by simp))
    (fun _ ⟨n', hn', hEq⟩ => hEq ▸ hplane n' hn') (p7w_v3_eq rfl)
  set A : ℕ → ℝ := fun k => azim 0 (cross3 b (rhoNode1 FF b)) b ((rhoNode1 FF)^[k] b)
  have hAend : A p ≤ Real.pi := by
    rw [show A p = azim 0 (cross3 b (rhoNode1 FF b)) b e by simp [A, hend]]
    rcases COLLINEAR_AZIM_0_OR_PI 0 (cross3 b (rhoNode1 FF b)) b e hcol with h | h <;> linarith [Real.pi_pos]
  have hdiff : ∀ k < p, azim 0 (cross3 b (rhoNode1 FF b)) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b) =
      A (k + 1) - A k := fun k hk => by
    have hsum4 := sum4_azim_fan (x := 0) (v := cross3 b (rhoNode1 FF b)) (u := b)
      (w1 := (rhoNode1 FF)^[k] b) (w2 := (rhoNode1 FF)^[k + 1] b)
      haxne (hcnc 0 (by omega)) (hcnc k (by omega)) (hcnc (k + 1) (by omega)) <| by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [azim_self, azim_nonneg]
        · exact (hmono k (k + 1) (by omega) (by omega) (by omega)).le
    linarith [hsum4]
  have hterm : ∀ k < p, arcV (0 : V3) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b) = A (k + 1) - A k :=
    fun k hk => by
      have hAk : A (k + 1) ≤ Real.pi := by
        rcases lt_or_eq_of_le (show k + 1 ≤ p by omega) with hlt | heq
        · exact (hmono (k + 1) p hlt hpV le_rfl).le.trans hAend
        · exact heq ▸ hAend
      have hpi : azim 0 (cross3 b (rhoNode1 FF b)) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b) ≤ Real.pi := by
        linarith [hdiff k hk, azim_nonneg 0 (cross3 b (rhoNode1 FF b)) b ((rhoNode1 FF)^[k] b)]
      rw [← AZIM_ARCV (by simpa using hperp k (by omega)) (by simpa using hperp (k + 1) (by omega))
        (hcnc k (by omega)) (hcnc (k + 1) (by omega)) hpi]
      exact hdiff k hk
  calc _ = ∑ k ∈ Finset.range p, (A (k + 1) - A k) :=
          Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk)
    _ = A p - A 0 := p10w_sum_range_telescope A p
    _ ≤ Real.pi := by simp only [A, Function.iterate_zero_apply, azim_self, sub_zero]; exact hAend

theorem FAN_PERIMETER_LE_2PI_OF_LUNAR_STRUCT {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hvV : v ∈ V) (hwV : w ∈ V)
    (hcol : Collinear ℝ ({(0 : V3), v, w} : Set V3))
    (m n : ℕ) (hn0 : 0 < n) (hm0 : 0 < m)
    (hmV : m < V.ncard) (hnV : n < V.ncard)
    (hvw : v = (rhoNode1 FF)^[n] w) (hwv : w = (rhoNode1 FF)^[m] v)
    (hperp1 : ∀ k : ℕ, k ≤ n → (cross3 w (rhoNode1 FF w)) ⬝ᵥ ((rhoNode1 FF)^[k] w) = 0)
    (hperp2 : ∀ k : ℕ, k ≤ m → (cross3 v (rhoNode1 FF v)) ⬝ᵥ ((rhoNode1 FF)^[k] v) = 0)
    (hplane1 : ∀ k : ℕ, k ≤ n →
      (rhoNode1 FF)^[k] w ∈ affineSpan ℝ ({(0 : V3), w, rhoNode1 FF w} : Set V3))
    (hplane2 : ∀ k : ℕ, k ≤ m →
      (rhoNode1 FF)^[k] v ∈ affineSpan ℝ ({(0 : V3), v, rhoNode1 FF v} : Set V3)) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl.1 hed
  have hperw : (rhoNode1 FF)^[V.ncard] w = w := w6a_iter_rho_card h2 hwV
  have hpermn : (rhoNode1 FF)^[m + n] w = w := by rw [Function.iterate_add_apply, ← hvw, ← hwv]
  have hpdiv : V.ncard ∣ m + n := by
    have hmod : (rhoNode1 FF)^[(m + n) % V.ncard] w = w := by
      rw [← w6a_period_mod (rhoNode1 FF) hperw (m + n), hpermn]
    rcases Nat.eq_zero_or_pos ((m + n) % V.ncard) with h0 | hpos
    · exact Nat.dvd_of_mod_eq_zero h0
    · obtain ⟨p', -, -, hdis, -, hcard_eq⟩ := w6a_orbit_cycle (WRGCVDR_ORBIT h2) hwV
      exact absurd hmod.symm (hdis 0 _ hpos (hcard_eq ▸ Nat.mod_lt _ (by omega)))
  have hcard : V.ncard = m + n := by
    obtain ⟨q, hq⟩ := hpdiv
    have hq1 : q = 1 := by
      have : q < 2 := Nat.lt_of_mul_lt_mul_left (show V.ncard * q < V.ncard * 2 by omega)
      have : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hq; omega
      omega
    rw [hq1, mul_one] at hq; omega
  rw [FAN_PERIMETER_INVARIANT hcl.1 hed w hwV, LOFA_IMP_CARD_FF_V_EQ h2,
    show V.ncard - 1 + 1 = n + m by omega, Finset.sum_range_add]
  have h1 := p10w_half_sum h2 hwV hn0 hnV hvw.symm (by simpa [Set.pair_comm] using hcol) hperp1 hplane1
  have h2' := p10w_half_sum h2 hvV hm0 hmV hwv.symm hcol hperp2 hplane2
  have hshift : (∑ i ∈ Finset.range m, arcV (0 : V3) ((rhoNode1 FF)^[n + i] w) ((rhoNode1 FF)^[n + i + 1] w)) =
      ∑ i ∈ Finset.range m, arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Nat.add_comm n i, Function.iterate_add_apply, ← hvw,
        show i + n + 1 = (i + 1) + n by omega, Function.iterate_add_apply, ← hvw]
  linarith

private theorem p10w_affine_perp {a b x : V3}
    (hx : x ∈ affineSpan ℝ ({(0 : V3), a, b} : Set V3)) :
    (cross3 a b) ⬝ᵥ x = 0 := by
  have hx' : x ∈ Submodule.span ℝ ({a, b} : Set V3) := by
    have h := affineSpan_subset_span (k := ℝ) hx
    rwa [SetLike.mem_coe, show ({(0 : V3), a, b} : Set V3) = insert 0 ({a, b} : Set V3) from rfl,
      Submodule.span_insert_zero] at h
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hx'
  rw [p7w_dot_coe, show ((α • a + β • b : V3) : Fin 3 → ℝ) = α • (a : Fin 3 → ℝ) + β • (b : Fin 3 → ℝ) from rfl,
    dotProduct_add, dotProduct_smul, dotProduct_smul, coe_cross3P,
    dotProduct_comm _ (a : Fin 3 → ℝ), dot_self_cross,
    dotProduct_comm _ (b : Fin 3 → ℝ), dot_cross_self]; simp

private theorem p10w_lunar_half_plane {V : Set V3} {FF : Set (V3 × V3)} {a b : V3} {p : ℕ} {c : ℝ}
    (hb : b = (rhoNode1 FF)^[p] a) (hcb : b = c • a)
    (harc : ((fun l => (rhoNode1 FF)^[l] a) '' {l : ℕ | 0 < l ∧ l < p}) =
      (affGt ({0, a} : Set V3) ({rhoNode1 FF a} : Set V3) ∩ V)) :
    ∀ k ≤ p, (rhoNode1 FF)^[k] a ∈ affineSpan ℝ ({(0 : V3), a, rhoNode1 FF a} : Set V3) := fun k hk => by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact subset_affineSpan ℝ _ (by simp)
  · rcases lt_or_eq_of_le hk with hlt | rfl
    · have hmem : (rhoNode1 FF)^[k] a ∈ affGt ({0, a} : Set V3) {rhoNode1 FF a} ∩ V :=
        harc ▸ ⟨k, ⟨hkpos, hlt⟩, rfl⟩
      have hres := AFF_GT_SUB_AFF_UNION ({0, a} : Set V3) {rhoNode1 FF a} hmem.1
      rwa [show ({0, a} : Set V3) ∪ {rhoNode1 FF a} = {0, a, rhoNode1 FF a} by ext; simp; tauto] at hres
    · rw [← hb, hcb]
      exact affineSpan_mono ℝ (by intro z hz; rcases hz with rfl | rfl <;> simp)
        (p9w_smul_mem_affineSpan_zero a c)

private theorem p10w_lunar_data {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    ∃ (m n : ℕ), 0 < m ∧ 0 < n ∧ m < V.ncard ∧ n < V.ncard ∧
      w = (rhoNode1 FF)^[m] v ∧ v = (rhoNode1 FF)^[n] w ∧
      ((fun l => (rhoNode1 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < m}) =
        (affGt ({0, v} : Set V3) ({rhoNode1 FF v} : Set V3) ∩ V) ∧
      ((fun l => (rhoNode1 FF)^[l] w) '' {l : ℕ | 0 < l ∧ l < n}) =
        (affGt ({0, v} : Set V3) ({ivsRhoNode1 FF v} : Set V3) ∩ V) := by
  obtain ⟨-, -, -, -, ⟨i, hiV, _, hi1, hiw, hiarc⟩, ⟨j, hjV, _, hj1, hjv, hjarc⟩⟩ :=
    HKIRPEP (w6a9_clf2 hcl hed) hlun
  exact ⟨i, j, by omega, by omega, hiV, hjV, hiw, hjv, hiarc, hjarc⟩

theorem LUNAR_VHALF_SLOTS {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    ∃ m : ℕ, 0 < m ∧ m < V.ncard ∧ w = (rhoNode1 FF)^[m] v ∧
      (∀ k : ℕ, k ≤ m →
        (rhoNode1 FF)^[k] v ∈ affineSpan ℝ ({(0 : V3), v, rhoNode1 FF v} : Set V3)) ∧
      (∀ k : ℕ, k ≤ m →
        (cross3 v (rhoNode1 FF v)) ⬝ᵥ ((rhoNode1 FF)^[k] v) = 0) := by
  obtain ⟨m, _, hm0, _, hmV, _, hwv, _, harc, -⟩ := p10w_lunar_data hcl hed hlun
  have hvV : v ∈ V := hlun.2.1 (Set.mem_insert v {w})
  have hvne : v ≠ 0 := fun hz => LOCAL_FAN_CHARACTER_OF_RHO_NODE2 (w6a_to_p2 hcl.1 hed)
    hvV (by rw [hz]; exact collinear3_of_eq rfl)
  obtain ⟨c, hc⟩ := (collinear3_iff_smul hvne).mp hlun.2.2.2
  have hpl := p10w_lunar_half_plane hwv (by simpa using hc) harc
  exact ⟨m, hm0, hmV, hwv, hpl, fun k hk => p10w_affine_perp (hpl k hk)⟩

theorem LUNAR_WHALF_SLOTS {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    ∃ n : ℕ, 0 < n ∧ n < V.ncard ∧ v = (rhoNode1 FF)^[n] w ∧
      (∀ k : ℕ, k ≤ n →
        (rhoNode1 FF)^[k] w ∈ affineSpan ℝ ({(0 : V3), w, rhoNode1 FF w} : Set V3)) ∧
      (∀ k : ℕ, k ≤ n →
        (cross3 w (rhoNode1 FF w)) ⬝ᵥ ((rhoNode1 FF)^[k] w) = 0) := by
  obtain ⟨_, n, _, hn0, _, hnV, _, hvw, -, harc2⟩ := p10w_lunar_data hcl hed hlun
  have h2 := w6a_to_p2 hcl.1 hed
  have hvV : v ∈ V := hlun.2.1 (Set.mem_insert v {w})
  have hwV : w ∈ V := hlun.2.1 (Set.mem_insert_of_mem v rfl)
  have hvne : v ≠ 0 := fun hz => LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hvV (by rw [hz]; exact collinear3_of_eq rfl)
  have hwne : w ≠ 0 := fun hz => LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hwV (by rw [hz]; exact collinear3_of_eq rfl)
  obtain ⟨c, hc⟩ := (collinear3_iff_smul hvne).mp hlun.2.2.2
  have hcw : w = c • v := by simpa using hc
  have hcne : c ≠ 0 := fun hz => hwne (by rw [hcw, hz, zero_smul])
  have hcv : v = c⁻¹ • w := by rw [hcw, smul_smul, inv_mul_cancel₀ hcne, one_smul]
  have hcone : affGt ({0, v} : Set V3) ({ivsRhoNode1 FF v} : Set V3) =
      affGt ({0, w} : Set V3) ({rhoNode1 FF w} : Set V3) := (AFF_IVS_RHO_NODE_EQQ (w6a9_clf2 hcl hed) hlun).symm
  have harc2' := harc2.trans (by rw [hcone])
  have hpl := p10w_lunar_half_plane hvw hcv harc2'
  exact ⟨n, hn0, hnV, hvw, hpl, fun k hk => p10w_affine_perp (hpl k hk)⟩

private theorem p10w_iter_inj {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h2 : localFan_p2 V E FF) {a : V3} (ha : a ∈ V) {i j : ℕ}
    (hi : i < V.ncard) (hj : j < V.ncard) (heq : (rhoNode1 FF)^[i] a = (rhoNode1 FF)^[j] a) :
    i = j := by_contra fun hne => by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact LOFA_IMP_DIS_ELMS2 h2 ha i j hlt ((LOFA_IMP_CARD_FF_V_EQ h2).symm ▸ hj) heq.symm
  · exact LOFA_IMP_DIS_ELMS2 h2 ha j i hgt ((LOFA_IMP_CARD_FF_V_EQ h2).symm ▸ hi) heq

theorem FAN_PERIMETER_LE_2PI_OF_LUNAR {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  obtain ⟨m, n, hm0, hn0, hmV, hnV, hwv, hvw, -, -⟩ := p10w_lunar_data hcl hed hlun
  obtain ⟨m', _, hmV', hwv', hpl2, hperp2⟩ := LUNAR_VHALF_SLOTS hcl hed hlun
  obtain ⟨n', _, hnV', hvw', hpl1, hperp1⟩ := LUNAR_WHALF_SLOTS hcl hed hlun
  have hvV : v ∈ V := hlun.2.1 (by simp)
  have hwV : w ∈ V := hlun.2.1 (by simp)
  have h2 := w6a_to_p2 hcl.1 hed
  have hmm := p10w_iter_inj h2 hvV hmV hmV' (hwv.symm.trans hwv')
  have hnn := p10w_iter_inj h2 hwV hnV hnV' (hvw.symm.trans hvw')
  subst hmm; subst hnn
  exact FAN_PERIMETER_LE_2PI_OF_LUNAR_STRUCT hcl hed hvV hwV hlun.2.2.2 m n hn0 hm0
    hmV hnV hvw hwv hperp1 hperp2 hpl1 hpl2

theorem FAN_PERIMETER_LE_2PI_OF_CIRCULAR {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hcirc : Circular V E) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  obtain ⟨a, b, c, he, hcV, hne⟩ := hcirc
  have hclf2 := w6a9_clf2 hcl hedge
  have hpair : V ⊆ (affineSpan ℝ ({a, b, (0 : V3)} : Set V3) : Set V3) ∧
      ¬ Collinear ℝ ({a, b, (0 : V3)} : Set V3) := by
    rcases LOFA_IN_E_IMP_IN_FF (w6a_to_p2 hcl.1 hedge) he with hFF | hFF
    · obtain ⟨h1, h2⟩ := LOFA_V_SUBSET_AFF_HULL hFF hclf2 hcV hne
      exact ⟨h1, by rwa [show ({(0 : V3), a, b} : Set V3) = {a, b, 0} by ext; simp; tauto] at h2⟩
    · obtain ⟨h1, h2⟩ := LOFA_V_SUBSET_AFF_HULL hFF hclf2 hcV (by rwa [Set.pair_comm])
      exact ⟨by rwa [show ({b, a, (0 : V3)} : Set V3) = {a, b, 0} by ext; simp; tauto] at h1,
        by rwa [show ({(0 : V3), b, a} : Set V3) = {a, b, 0} by ext; simp; tauto] at h2⟩
  exact FAN_PERIMETER_LE_2PI_OF_CIRCULAR_STRUCT hcl hedge
    ⟨affineSpan ℝ ({a, b, (0 : V3)} : Set V3), ⟨a, b, 0, hpair.2, rfl⟩,
      subset_affineSpan ℝ _ (by simp), hpair.1⟩
    (KCHMAMG hclf2 ⟨a, b, c, he, hcV, hne⟩).1

end Kepler.Text
end
