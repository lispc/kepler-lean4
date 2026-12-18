/-
Kepler.Text.Local.PolarFan.OrbitPerimeter — Local-fan orbit & `fanPerimeter`
infrastructure extracted during `LocalAuto7.lean` retirement (B4b-Phase1).

HOL provenance: `scripts/local/polar_fan.hl` (orbit cycle, `fan_perimeter`,
`FAN_PERIMETER_INVARIANT`, `FAN_PERIMETER`, `CARD V ≤ 2` bound, plus
`ANGLES_ADD_AFF_GE`, `SIN_AZIM_MUTUAL_CROSS`, `RHO_NODE1_INJECTIVE`,
`GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Geom.Aff
public import Kepler.Geom.LuneVolume
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Local.Scs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Fan.AzimBridge
public import Kepler.Text.Local.LocalFan.LunarAngleMono
public import Kepler.Text.Local.AzimDihBridge
public import Mathlib.Geometry.Euclidean.Triangle

@[expose] public section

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
