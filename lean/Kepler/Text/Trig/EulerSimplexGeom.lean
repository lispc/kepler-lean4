/-
Kepler.Text.EulerSimplexGeom — Geometric layer for Euler's solid angle formula:
Cayley–Menger determinant `Δ = 4 det²`, non-collinearity from `Δ > 0`,
`simplex_exists`, `dihV = dihX = dihY`, and rescaling invariance.
-/

module

public import Kepler.Text.Trig.SphereKit
public import Kepler.Geom.LuneVolume

@[expose] public section

open Kepler.Geom

noncomputable section

namespace Kepler.Text

/-! ## Private vector / Gram-form helpers -/

private theorem ea2_dist_sq (x y : V3) :
    dist x y ^ 2 = ((y - x : V3)) ⬝ᵥ ((y - x : V3)) := by
  rw [dist_comm, dist_eq_norm, norm_sq_eq_dot]

private theorem ea2_dist_sq' (x y : V3) :
    dist x y ^ 2 = ((x - y : V3)) ⬝ᵥ ((x - y : V3)) := by
  rw [dist_eq_norm, norm_sq_eq_dot]

private theorem ea2_dist_sq_components (u v : V3) :
    dist u v ^ 2 = ((WithLp.ofLp u) 0 - (WithLp.ofLp v) 0) ^ 2 +
      ((WithLp.ofLp u) 1 - (WithLp.ofLp v) 1) ^ 2 +
      ((WithLp.ofLp u) 2 - (WithLp.ofLp v) 2) ^ 2 := by
  rw [ea2_dist_sq']
  change ((WithLp.ofLp u) - (WithLp.ofLp v)) ⬝ᵥ ((WithLp.ofLp u) - (WithLp.ofLp v)) = _
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]
  ring

private theorem ea2_dmix (f g : Fin 3 → ℝ) :
    (f - g) ⬝ᵥ (f - g) = f ⬝ᵥ f + g ⬝ᵥ g - 2 * (f ⬝ᵥ g) := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm f g]; ring

private theorem ea2_chi_sq_atoms (a b c : Fin 3 → ℝ) :
    (crossProduct a b ⬝ᵥ c) ^ 2
      = (a ⬝ᵥ a) * (b ⬝ᵥ b) * (c ⬝ᵥ c) + 2 * ((a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c))
        - (a ⬝ᵥ a) * (b ⬝ᵥ c) ^ 2 - (b ⬝ᵥ b) * (a ⬝ᵥ c) ^ 2 - (c ⬝ᵥ c) * (a ⬝ᵥ b) ^ 2 := by
  rw [cross_apply]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem ea2_norm_cross_sq (a b : Fin 3 → ℝ) :
    (crossProduct a b) ⬝ᵥ (crossProduct a b) = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  rw [cross_apply]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem ea2_collinear3_iff_cross (v w w1 : V3) :
    Collinear3 v w w1 ↔ crossProduct ((w - v : V3) : Fin 3 → ℝ) ((w1 - v : V3) : Fin 3 → ℝ) = 0 := by
  constructor
  · intro hcol
    by_cases hw : w = v
    · subst hw; simp
    · obtain ⟨c, hc⟩ := (collinear3_iff_smul hw).mp hcol
      have hcoe : ((w1 - v : V3) : Fin 3 → ℝ) = c • ((w - v : V3) : Fin 3 → ℝ) :=
        congrArg WithLp.ofLp hc
      rw [hcoe, LinearMap.map_smul, cross_self, smul_zero]
  · intro hcross
    by_cases hw : w = v
    · exact collinear3_of_eq hw
    · rw [collinear3_iff_smul hw]
      have hfne : ((w - v : V3) : Fin 3 → ℝ) ≠ 0 :=
        fun hz => hw (sub_eq_zero.mp (WithLp.ofLp_injective 2 (by simpa using hz)))
      have hli : ¬ LinearIndependent ℝ ![((w - v : V3) : Fin 3 → ℝ), ((w1 - v : V3) : Fin 3 → ℝ)] :=
        (crossProduct_ne_zero_iff_linearIndependent (v := ((w - v : V3) : Fin 3 → ℝ))
          (w := ((w1 - v : V3) : Fin 3 → ℝ))).not.mp (not_not.mpr hcross)
      have hnel : ¬ ∀ a : ℝ, a • ((w - v : V3) : Fin 3 → ℝ) ≠ ((w1 - v : V3) : Fin 3 → ℝ) :=
        fun hcon => hli ((LinearIndependent.pair_iff' hfne).mpr hcon)
      push Not at hnel
      obtain ⟨a, ha⟩ := hnel
      exact ⟨a, WithLp.ofLp_injective 2 ha.symm⟩

/-! ## Cayley–Menger Determinant Identity and Non-Collinearity -/

theorem ea2_chi_eq_det (v0 v1 v2 v3 : V3) :
    crossProduct ((v1 - v0 : V3) : Fin 3 → ℝ) ((v2 - v0 : V3) : Fin 3 → ℝ)
        ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ)
      = Matrix.det ![((v3 - v0 : V3) : Fin 3 → ℝ), ((v1 - v0 : V3) : Fin 3 → ℝ),
          ((v2 - v0 : V3) : Fin 3 → ℝ)] := by
  rw [dotProduct_comm]
  exact triple_product_eq_det _ _ _

theorem ea2_delta_eq_four_det_sq (v0 v1 v2 v3 : V3) :
    deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2)
      = 4 * (crossProduct ((v1 - v0 : V3) : Fin 3 → ℝ)
          ((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ)) ^ 2 := by
  set a : Fin 3 → ℝ := ((v1 - v0 : V3) : Fin 3 → ℝ)
  set b : Fin 3 → ℝ := ((v2 - v0 : V3) : Fin 3 → ℝ)
  set c : Fin 3 → ℝ := ((v3 - v0 : V3) : Fin 3 → ℝ)
  have e4 : dist v2 v3 ^ 2 = (b - c) ⬝ᵥ (b - c) := by
    rw [ea2_dist_sq']; exact congrArg (fun z : V3 => z ⬝ᵥ z) (show v2 - v3 = (v2 - v0) - (v3 - v0) by abel)
  have e5 : dist v1 v3 ^ 2 = (c - a) ⬝ᵥ (c - a) := by
    rw [ea2_dist_sq]; exact congrArg (fun z : V3 => z ⬝ᵥ z) (show v3 - v1 = (v3 - v0) - (v1 - v0) by abel)
  have e6 : dist v1 v2 ^ 2 = (b - a) ⬝ᵥ (b - a) := by
    rw [ea2_dist_sq]; exact congrArg (fun z : V3 => z ⬝ᵥ z) (show v2 - v1 = (v2 - v0) - (v1 - v0) by abel)
  rw [ea2_dist_sq v0 v1, ea2_dist_sq v0 v2, ea2_dist_sq v0 v3, e4, e5, e6,
    ea2_dmix b c, ea2_dmix c a, ea2_dmix b a, ea2_chi_sq_atoms a b c,
    dotProduct_comm c a, dotProduct_comm b a]
  simp only [deltaX]; ring

theorem ea2_not_collinear_of_delta_pos (v0 v1 v2 v3 : V3)
    (hd : 0 < deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2)) :
    ¬ Collinear3 v0 v1 v2 ∧ ¬ Collinear3 v0 v1 v3 ∧ ¬ Collinear3 v0 v3 v2 := by
  rw [ea2_delta_eq_four_det_sq] at hd
  have hchi : crossProduct ((v1 - v0 : V3) : Fin 3 → ℝ)
      ((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ) ≠ 0 := by
    intro hz; rw [hz] at hd; norm_num at hd
  refine ⟨fun hcol => ?_, fun hcol => ?_, fun hcol => ?_⟩
  · rw [(ea2_collinear3_iff_cross v0 v1 v2).mp hcol, zero_dotProduct] at hchi; exact hchi rfl
  · rw [dotProduct_comm, triple_product_permutation, triple_product_permutation, dotProduct_comm,
      (ea2_collinear3_iff_cross v0 v3 v1).mp (by
        rwa [Collinear3, show ({v0, v3, v1} : Set V3) = {v0, v1, v3} by ext; simp; tauto]),
      zero_dotProduct] at hchi
    exact hchi rfl
  · rw [dotProduct_comm, triple_product_permutation, dotProduct_comm, ← cross_anticomm,
      (ea2_collinear3_iff_cross v0 v3 v2).mp hcol, neg_zero, zero_dotProduct] at hchi
    exact hchi rfl

theorem ea2_upsX_pos_iff (a b c : V3) :
    0 < upsX (dist a b ^ 2) (dist a c ^ 2) (dist b c ^ 2) ↔ ¬ Collinear3 a b c := by
  set f : Fin 3 → ℝ := ((b - a : V3) : Fin 3 → ℝ)
  set g : Fin 3 → ℝ := ((c - a : V3) : Fin 3 → ℝ)
  have e3 : dist b c ^ 2 = (g - f) ⬝ᵥ (g - f) := by
    rw [ea2_dist_sq]; exact congrArg (fun z : V3 => z ⬝ᵥ z) (show c - b = (c - a) - (b - a) by abel)
  have hups : upsX (dist a b ^ 2) (dist a c ^ 2) (dist b c ^ 2) =
      4 * ((crossProduct f g) ⬝ᵥ (crossProduct f g)) := by
    rw [ea2_dist_sq a b, ea2_dist_sq a c, e3, ea2_dmix g f, dotProduct_comm g f, ea2_norm_cross_sq f g]
    simp only [upsX]; ring
  rw [hups, ea2_collinear3_iff_cross, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 4),
    show (crossProduct f g) ⬝ᵥ (crossProduct f g) = ‖(WithLp.toLp 2 (crossProduct f g) : V3)‖ ^ 2
      from (norm_sq_eq_dot _).symm, sq_pos_iff, norm_ne_zero_iff]
  exact ⟨fun h hz => h (by change WithLp.toLp 2 (crossProduct (b - a).ofLp (c - a).ofLp) = 0; rw [hz]; rfl),
    fun h hz => h (congrArg WithLp.ofLp hz)⟩

/-! ## Private `atn2` branch lemmas and `arccos ↔ atn2` bridge -/

private theorem ea2_atn2_pos_compat {x y a : ℝ} (ha : 0 < a) :
    atn2 x y = atn2 (a * x) (a * y) := by
  simp only [atn2, abs_mul, abs_of_pos ha, mul_lt_mul_iff_right₀ ha,
    mul_pos_iff_of_pos_left ha, mul_neg_iff, not_lt.mpr ha.le, false_and, or_false,
    ha, true_and, mul_div_mul_left _ _ ha.ne']

private theorem ea2_atn2_rneg {x y : ℝ} (h : y ≠ 0 ∨ 0 < x) :
    atn2 x (-y) = -(atn2 x y) := by
  simp only [atn2, abs_neg]
  by_cases h1 : |y| < x
  · simp [h1, neg_div, Real.arctan_neg]
  · rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · simp only [h1, ↓reduceIte, neg_pos.mpr hlt, not_lt.mpr hlt.le, hlt, div_neg, Real.arctan_neg]
      ring
    · rcases h with h0 | hx
      · exact absurd rfl h0
      · exact absurd (by simpa using hx) h1
    · simp only [h1, ↓reduceIte, not_lt.mpr (neg_nonpos.mpr hgt.le), neg_lt_zero.mpr hgt,
        hgt, div_neg, Real.arctan_neg]
      ring

private theorem ea2_arccos_eq_pi2_sub_atn2 {y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    Real.arccos y = Real.pi / 2 - atn2 (Real.sqrt (1 - y * y)) y := by
  set φ := Real.arccos y
  have hφge : 0 ≤ φ := Real.arccos_nonneg y
  have hφle : φ ≤ Real.pi := Real.arccos_le_pi y
  have hcos : Real.cos φ = y := Real.cos_arccos hy1 hy2
  have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφge hφle
  have hs : Real.sqrt (1 - y * y) = Real.sin φ := by
    rw [← Real.sqrt_sq hsin_nn]; congr 1; nlinarith [Real.sin_sq_add_cos_sq φ, hcos]
  rw [hs]; unfold atn2
  by_cases h1 : |y| < Real.sin φ
  · have hφ0 : 0 < φ := lt_of_le_of_ne hφge fun h0 => by
      rw [← h0, Real.sin_zero] at h1; linarith [abs_nonneg y]
    have hφπ : φ < Real.pi := lt_of_le_of_ne hφle fun hπ => by
      rw [hπ, Real.sin_pi] at h1; linarith [abs_nonneg y]
    have htan : y / Real.sin φ = Real.tan (Real.pi / 2 - φ) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hcos]
    rw [ite_eq_left h1, htan, Real.arctan_tan (by linarith) (by linarith)]
    ring
  · rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · have hφgt : Real.pi / 2 < φ := by
        rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos hy1 hlt (by norm_num)
      have htan : Real.sin φ / y = Real.tan (φ - Real.pi) := by
        rw [Real.tan_sub_pi, Real.tan_eq_sin_div_cos, hcos]
      rw [ite_eq_right h1, ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, htan,
        Real.arctan_tan (by linarith) (by linarith)]
      ring
    · exfalso; simp [φ] at h1
    · have hφlt : φ < Real.pi / 2 := by
        rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) hgt hy2
      have htan : Real.sin φ / y = Real.tan φ := by rw [Real.tan_eq_sin_div_cos, hcos]
      rw [ite_eq_right h1, ite_eq_left hgt, htan, Real.arctan_tan (by linarith) hφlt]
      ring

/-! ## Realizing a Tetrahedron from Six Edge Lengths (`simplex_exists`) -/

theorem ea2_simplex_exists (x1 x2 x3 x4 x5 x6 : ℝ)
    (hx1 : 0 < x1) (hu : 0 < upsX x1 x2 x6)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    ∃ v0 v1 v2 v3 : V3,
      dist v0 v1 ^ 2 = x1 ∧ dist v0 v2 ^ 2 = x2 ∧ dist v0 v3 ^ 2 = x3 ∧
      dist v2 v3 ^ 2 = x4 ∧ dist v1 v3 ^ 2 = x5 ∧ dist v1 v2 ^ 2 = x6 ∧
      ¬ Collinear3 v0 v1 v2 ∧ ¬ Collinear3 v0 v1 v3 ∧ ¬ Collinear3 v0 v3 v2 ∧
      crossProduct ((v1 - v0 : V3) : Fin 3 → ℝ) ((v2 - v0 : V3) : Fin 3 → ℝ)
          ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ) ≠ 0 := by
  set y1 : ℝ := Real.sqrt x1
  set u1 : ℝ := Real.sqrt (upsX x1 x2 x6)
  set d1 : ℝ := Real.sqrt (deltaX x1 x2 x3 x4 x5 x6)
  set Pp : ℝ := x1 * x1 - x1 * x2 - x1 * x3 + x2 * x3 + 2 * x1 * x4 - x1 * x5 -
    x2 * x5 - x1 * x6 - x3 * x6 + x5 * x6
  have hy1sq : y1 ^ 2 = x1 := Real.sq_sqrt hx1.le
  have hu1sq : u1 ^ 2 = upsX x1 x2 x6 := Real.sq_sqrt hu.le
  have hd1sq : d1 ^ 2 = deltaX x1 x2 x3 x4 x5 x6 := Real.sq_sqrt hd.le
  have hy1 : 0 < y1 := Real.sqrt_pos.mpr hx1
  have hu1 : 0 < u1 := Real.sqrt_pos.mpr hu
  set v1 : V3 := WithLp.toLp 2 ![y1, 0, 0]
  set v2 : V3 := WithLp.toLp 2 ![(x1 + x2 - x6) / (2 * y1), u1 / (2 * y1), 0]
  set v3 : V3 := WithLp.toLp 2 ![(x1 + x3 - x5) / (2 * y1), -Pp / (2 * y1 * u1), d1 / u1]
  have e1 : dist (0 : V3) v1 ^ 2 = x1 := by
    rw [ea2_dist_sq_components]; simp [v1, hy1sq]
  have e2 : dist (0 : V3) v2 ^ 2 = x2 := by
    simp only [ea2_dist_sq_components, v2, WithLp.ofLp_zero, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_sub, neg_sq]
    field_simp [hy1.ne']
    rw [hy1sq, hu1sq]; simp only [upsX]; ring
  have e3 : dist (0 : V3) v3 ^ 2 = x3 := by
    simp only [ea2_dist_sq_components, v3, WithLp.ofLp_zero, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_sub, neg_sq]
    field_simp [hy1.ne', hu1.ne']
    rw [hy1sq, hu1sq, hd1sq]; simp only [Pp, upsX, deltaX]; ring
  have e4 : dist v2 v3 ^ 2 = x4 := by
    simp only [ea2_dist_sq_components, v2, v3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_sub, neg_sq]
    field_simp [hy1.ne', hu1.ne']
    rw [hy1sq, hu1sq, hd1sq]; simp only [Pp, upsX, deltaX]; ring
  have e5 : dist v1 v3 ^ 2 = x5 := by
    simp only [ea2_dist_sq_components, v1, v3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_sub, neg_sq]
    field_simp [hy1.ne', hu1.ne']
    rw [hy1sq, hu1sq, hd1sq]; simp only [Pp, upsX, deltaX]; ring
  have e6 : dist v1 v2 ^ 2 = x6 := by
    simp only [ea2_dist_sq_components, v1, v2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_sub, sub_self, neg_sq]
    field_simp [hy1.ne']
    rw [hy1sq, hu1sq]; simp only [upsX]; ring
  have hd' : 0 < deltaX (dist (0 : V3) v1 ^ 2) (dist (0 : V3) v2 ^ 2) (dist (0 : V3) v3 ^ 2)
      (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
    rwa [e1, e2, e3, e4, e5, e6]
  obtain ⟨hn1, hn2, hn3⟩ := ea2_not_collinear_of_delta_pos 0 v1 v2 v3 hd'
  have hchi : crossProduct ((v1 - (0 : V3) : V3) : Fin 3 → ℝ)
      ((v2 - (0 : V3) : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - (0 : V3) : V3) : Fin 3 → ℝ) ≠ 0 := by
    intro hz
    rw [ea2_delta_eq_four_det_sq, hz] at hd'
    norm_num at hd'
  exact ⟨0, v1, v2, v3, e1, e2, e3, e4, e5, e6, hn1, hn2, hn3, hchi⟩

theorem ea2_simplex_exists_y (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4) (hy5 : 0 < y5)
    (hy6 : 0 < y6) (hu : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hd : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    ∃ v0 v1 v2 v3 : V3,
      dist v0 v1 = y1 ∧ dist v0 v2 = y2 ∧ dist v0 v3 = y3 ∧
      dist v2 v3 = y4 ∧ dist v1 v3 = y5 ∧ dist v1 v2 = y6 ∧
      ¬ Collinear3 v0 v1 v2 ∧ ¬ Collinear3 v0 v1 v3 ∧ ¬ Collinear3 v0 v3 v2 ∧
      crossProduct ((v1 - v0 : V3) : Fin 3 → ℝ) ((v2 - v0 : V3) : Fin 3 → ℝ)
          ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ) ≠ 0 := by
  obtain ⟨v0, v1, v2, v3, h1, h2, h3, h4, h5, h6, hn1, hn2, hn3, hchi⟩ :=
    ea2_simplex_exists (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      (mul_pos hy1 hy1) hu hd
  have uns : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → a ^ 2 = b * b → a = b :=
    fun ha hb h => (sq_eq_sq₀ ha hb.le).mp (by rwa [← sq] at h)
  exact ⟨v0, v1, v2, v3, uns dist_nonneg hy1 h1, uns dist_nonneg hy2 h2, uns dist_nonneg hy3 h3,
    uns dist_nonneg hy4 h4, uns dist_nonneg hy5 h5, uns dist_nonneg hy6 h6, hn1, hn2, hn3, hchi⟩

/-! ## Dihedral Angle Bridge (`dihV`, `dihX`, `dihY`, and Rescaling) -/

private theorem ea2_dihv_arith_core (x01 dl ups1 ups2 d4 : ℝ)
    (hx01 : 0 ≤ x01) (hdl : 0 ≤ dl) (hu1 : 0 < ups1) (hu2 : 0 < ups2)
    (hkey : 4 * x01 * dl = ups1 * ups2 - d4 ^ 2) :
    Real.arccos (d4 / Real.sqrt (ups1 * ups2))
      = Real.pi / 2 + atn2 (Real.sqrt (4 * x01 * dl)) (-d4) := by
  have hdle : 0 ≤ 4 * x01 * dl := by positivity
  have hspp : 0 < ups1 * ups2 := mul_pos hu1 hu2
  have hdenpos : 0 < Real.sqrt (ups1 * ups2) := Real.sqrt_pos.mpr hspp
  have h3 : |d4| ≤ Real.sqrt (ups1 * ups2) := by
    rw [← sq_le_sq₀ (abs_nonneg d4) hdenpos.le, sq_abs, Real.sq_sqrt hspp.le]
    linarith
  have hq1 : -1 ≤ d4 / Real.sqrt (ups1 * ups2) ∧ d4 / Real.sqrt (ups1 * ups2) ≤ 1 :=
    abs_le.mp (by rw [abs_div, abs_of_pos hdenpos, div_le_one hdenpos]; exact h3)
  rw [ea2_arccos_eq_pi2_sub_atn2 hq1.1 hq1.2]
  have h1q : 1 - (d4 / Real.sqrt (ups1 * ups2)) * (d4 / Real.sqrt (ups1 * ups2)) =
      4 * x01 * dl / (ups1 * ups2) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hspp.le, one_sub_div hspp.ne', ← sq, ← hkey]
  rw [h1q, Real.sqrt_div hdle (ups1 * ups2),
    ea2_atn2_pos_compat (a := Real.sqrt (ups1 * ups2)) hdenpos,
    mul_div_cancel₀ _ hdenpos.ne', mul_div_cancel₀ _ hdenpos.ne']
  by_cases hd4 : d4 = 0
  · subst hd4
    have hx' : 0 < Real.sqrt (4 * x01 * dl) := Real.sqrt_pos.mpr (by rw [hkey]; linarith)
    simp [atn2, hx']
  · rw [ea2_atn2_rneg (Or.inl hd4)]; ring

private theorem ea2_dot_subsmul {va vb vc : Fin 3 → ℝ} (X Y Z : ℝ) :
    (X • va - Y • vc) ⬝ᵥ (X • vb - Z • vc)
      = X * X * (va ⬝ᵥ vb) - X * Z * (va ⬝ᵥ vc) - X * Y * (vb ⬝ᵥ vc)
        + Y * Z * (vc ⬝ᵥ vc) := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    dotProduct_comm vc vb]
  ring

theorem ea2_dihV_dih_x (v0 v1 v2 v3 : V3)
    (hu1 : 0 < upsX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v1 v2 ^ 2))
    (hu2 : 0 < upsX (dist v0 v1 ^ 2) (dist v0 v3 ^ 2) (dist v1 v3 ^ 2)) :
    dihV v0 v1 v2 v3 = dihXf (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
  set x01 := dist v0 v1 ^ 2
  set x02 := dist v0 v2 ^ 2
  set x03 := dist v0 v3 ^ 2
  set x12 := dist v1 v2 ^ 2
  set x13 := dist v1 v3 ^ 2
  set x23 := dist v2 v3 ^ 2
  set b1 : V3 := v2 - v0
  set b2 : V3 := v3 - v0
  set b3 : V3 := v1 - v0
  set AC := b1 ⬝ᵥ b3
  set BC := b2 ⬝ᵥ b3
  set AB := b1 ⬝ᵥ b2
  have e01 : x01 = b3 ⬝ᵥ b3 := ea2_dist_sq v0 v1
  have e02 : x02 = b1 ⬝ᵥ b1 := ea2_dist_sq v0 v2
  have e03 : x03 = b2 ⬝ᵥ b2 := ea2_dist_sq v0 v3
  have e12 : x12 = x02 + x01 - 2 * AC := by
    have : dist v1 v2 ^ 2 = ((b1 - b3 : V3) : Fin 3 → ℝ) ⬝ᵥ ((b1 - b3 : V3) : Fin 3 → ℝ) := by
      rw [ea2_dist_sq]; exact congrArg (fun z : V3 => z ⬝ᵥ z) (show v2 - v1 = b1 - b3 by simp only [b1, b3]; abel)
    exact this.trans ((ea2_dmix b1 b3).trans (by rw [e02, e01]))
  have e13 : x13 = x03 + x01 - 2 * BC := by
    have : dist v1 v3 ^ 2 = ((b2 - b3 : V3) : Fin 3 → ℝ) ⬝ᵥ ((b2 - b3 : V3) : Fin 3 → ℝ) := by
      rw [ea2_dist_sq]; exact congrArg (fun z : V3 => z ⬝ᵥ z) (show v3 - v1 = b2 - b3 by simp only [b2, b3]; abel)
    exact this.trans ((ea2_dmix b2 b3).trans (by rw [e03, e01]))
  have e23 : x23 = x02 + x03 - 2 * AB := by
    have : dist v2 v3 ^ 2 = ((b1 - b2 : V3) : Fin 3 → ℝ) ⬝ᵥ ((b1 - b2 : V3) : Fin 3 → ℝ) := by
      rw [ea2_dist_sq']; exact congrArg (fun z : V3 => z ⬝ᵥ z) (show v2 - v3 = b1 - b2 by simp only [b1, b2]; abel)
    exact this.trans ((ea2_dmix b1 b2).trans (by rw [e02, e03]))
  have hu1eq : upsX x01 x02 x12 = 4 * (x01 * x02 - AC * AC) := by rw [e12]; simp only [upsX]; ring
  have hu2eq : upsX x01 x03 x13 = 4 * (x01 * x03 - BC * BC) := by rw [e13]; simp only [upsX]; ring
  have hd4eq : deltaX4 x01 x02 x03 x23 x13 x12 = 4 * (x01 * AB - AC * BC) := by
    rw [e12, e13, e23]; simp only [deltaX4]; ring
  have hkeyeq : 4 * x01 * deltaX x01 x02 x03 x23 x13 x12 =
      upsX x01 x02 x12 * upsX x01 x03 x13 - deltaX4 x01 x02 x03 x23 x13 x12 ^ 2 := by
    simp only [deltaX, upsX, deltaX4]; ring
  have hK1 : 0 < x01 * x02 - AC * AC := by linarith
  have hK2 : 0 < x01 * x03 - BC * BC := by linarith
  have hxp01 : 0 < x01 := lt_of_le_of_ne (sq_nonneg _) fun h => by
    rw [← h, zero_mul] at hK1; nlinarith
  have hdl : 0 ≤ deltaX x01 x02 x03 x23 x13 x12 := by
    rw [ea2_delta_eq_four_det_sq v0 v1 v2 v3]; positivity
  have hvapn : dist (x01 • b1 - AC • b3) 0 = Real.sqrt (x01 * (x01 * x02 - AC * AC)) := by
    rw [dist_eq_norm, sub_zero, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_dot]
    congr 1; simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    rw [ea2_dot_subsmul, ← e01, ← e02]; ring
  have hvbpn : dist (x01 • b2 - BC • b3) 0 = Real.sqrt (x01 * (x01 * x03 - BC * BC)) := by
    rw [dist_eq_norm, sub_zero, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_dot]
    congr 1; simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    rw [ea2_dot_subsmul, ← e01, ← e03]; ring
  have hden : dist (x01 • b1 - AC • b3) 0 * dist (x01 • b2 - BC • b3) 0 =
      x01 * Real.sqrt ((x01 * x02 - AC * AC) * (x01 * x03 - BC * BC)) := by
    rw [hvapn, hvbpn, ← Real.sqrt_mul (by positivity),
      show x01 * (x01 * x02 - AC * AC) * (x01 * (x01 * x03 - BC * BC)) =
        x01 ^ 2 * ((x01 * x02 - AC * AC) * (x01 * x03 - BC * BC)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hxp01.le]
  have hsqrtden : Real.sqrt (upsX x01 x02 x12 * upsX x01 x03 x13) =
      4 * Real.sqrt ((x01 * x02 - AC * AC) * (x01 * x03 - BC * BC)) := by
    rw [hu1eq, hu2eq, show 4 * (x01 * x02 - AC * AC) * (4 * (x01 * x03 - BC * BC)) =
        4 ^ 2 * ((x01 * x02 - AC * AC) * (x01 * x03 - BC * BC)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hdihv : dihV v0 v1 v2 v3 =
      Real.arccos (deltaX4 x01 x02 x03 x23 x13 x12 / Real.sqrt (upsX x01 x02 x12 * upsX x01 x03 x13)) := by
    unfold dihV arcV; dsimp only; congr 1
    have hdot_eq : ((v1 - v0 : V3) ⬝ᵥ (v1 - v0 : V3)) = x01 := e01.symm
    have hsub0 : ∀ z : V3, (z - 0 : V3) = z := sub_zero
    simp only [hsub0, WithLp.ofLp_zero, sub_zero, hdot_eq]
    change ((x01 • b1 - AC • b3 : V3) ⬝ᵥ (x01 • b2 - BC • b3 : V3)) /
      (dist (x01 • b1 - AC • b3) 0 * dist (x01 • b2 - BC • b3) 0) = _
    rw [hden, hd4eq, hsqrtden]
    change ((x01 • (b1 : Fin 3 → ℝ) - AC • (b3 : Fin 3 → ℝ)) ⬝ᵥ
      (x01 • (b2 : Fin 3 → ℝ) - BC • (b3 : Fin 3 → ℝ))) / _ = _
    rw [ea2_dot_subsmul, ← e01]
    have hK'pos : (Real.sqrt ((x01 * x02 - AC * AC) * (x01 * x03 - BC * BC))) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hK1 hK2)).ne'
    field_simp [hxp01.ne', hK'pos]; ring
  rw [hdihv]
  exact ea2_dihv_arith_core x01 (deltaX x01 x02 x03 x23 x13 x12)
    (upsX x01 x02 x12) (upsX x01 x03 x13) (deltaX4 x01 x02 x03 x23 x13 x12)
    hxp01.le hdl hu1 hu2 hkeyeq

theorem ea2_dihV_eq_dih_y (v0 v1 v2 v3 : V3)
    (h1 : ¬ Collinear3 v0 v1 v2) (h2 : ¬ Collinear3 v0 v1 v3) :
    dihV v0 v1 v2 v3 = dihY (dist v0 v1) (dist v0 v2) (dist v0 v3)
        (dist v2 v3) (dist v1 v3) (dist v1 v2) := by
  rw [dihY, ← sq, ← sq, ← sq, ← sq, ← sq, ← sq]
  exact ea2_dihV_dih_x v0 v1 v2 v3 ((ea2_upsX_pos_iff v0 v1 v2).mpr h1)
    ((ea2_upsX_pos_iff v0 v1 v3).mpr h2)

theorem ea2_dihv_rescale_unchanged (v0 v1 v2 v3 w0 w1 w2 w3 : V3) (m n p : ℝ)
    (hm1 : v1 - v0 = m • (w1 - w0)) (hm2 : v2 - v0 = n • (w2 - w0))
    (hm3 : v3 - v0 = p • (w3 - w0)) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    dihV v0 v1 v2 v3 = dihV w0 w1 w2 w3 := by
  have hvap : ∀ (A B : V3) (r1 r2 : ℝ),
      ((r1 • A : V3) ⬝ᵥ (r1 • A : V3)) • (r2 • B : V3) -
        ((r2 • B : V3) ⬝ᵥ (r1 • A : V3)) • (r1 • A : V3) =
      (r1 * r1 * r2) • ((A ⬝ᵥ A) • B - (B ⬝ᵥ A) • A) := fun A B r1 r2 => by
    simp only [WithLp.ofLp_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_sub, smul_smul]
    congr 2 <;> ring
  have harc : ∀ (u v : V3) {s t : ℝ}, 0 < s → 0 < t →
      Kepler.Geom.arcV 0 (s • u) (t • v) = Kepler.Geom.arcV 0 u v := fun u v s t hs ht => by
    simp only [Kepler.Geom.arcV, sub_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg ht.le, WithLp.ofLp_smul, WithLp.ofLp_zero, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 1; field_simp [hs.ne', ht.ne']
  unfold dihV; dsimp only
  rw [hm1, hm2, hm3, hvap, hvap, harc _ _ (by positivity) (by positivity)]

theorem ea2_sqrt_delta_rescale (v0 v1 v2 v3 v0' v1' v2' v3' : V3) (m n p : ℝ)
    (hm1 : v1 - v0 = m • (v1' - v0')) (hm2 : v2 - v0 = n • (v2' - v0'))
    (hm3 : v3 - v0 = p • (v3' - v0')) (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p) :
    Real.sqrt (deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2))
      = (m * n * p) * Real.sqrt (deltaX (dist v0' v1' ^ 2) (dist v0' v2' ^ 2)
        (dist v0' v3' ^ 2) (dist v2' v3' ^ 2) (dist v1' v3' ^ 2)
        (dist v1' v2' ^ 2)) := by
  have hchi : crossProduct ((v1 - v0 : V3) : Fin 3 → ℝ) ((v2 - v0 : V3) : Fin 3 → ℝ)
      ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ) =
      (m * n * p) * (crossProduct ((v1' - v0' : V3) : Fin 3 → ℝ)
        ((v2' - v0' : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3' - v0' : V3) : Fin 3 → ℝ)) := by
    rw [hm1, hm2, hm3, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_smul,
      map_smul, map_smul, LinearMap.smul_apply, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [ea2_delta_eq_four_det_sq v0 v1 v2 v3, ea2_delta_eq_four_det_sq v0' v1' v2' v3', hchi,
    mul_pow, ← mul_assoc, mul_comm (4 : ℝ), mul_assoc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end Kepler.Text
