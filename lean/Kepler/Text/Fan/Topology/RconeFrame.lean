module

public import Kepler.Text.Fan.Topology.WedgeDisjoint

/-!
# Kepler.Text.Fan.Topology.RconeFrame

`rconeFan` and orthonormal `e`-frame geometry, unit-sphere compact–closed
separation, cone disjointness, `CTVTAQA`, and `rwDartFan` avoidance of `xfan`.
-/

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Complex TopologyInternal

variable {x v u w : V3} {V : Set V3} {E : Set (Set V3)} {v1 w1 : V3}

/-! ## `rconeFan` and the Orthonormal `e`-Frame -/

def rconeFan (x v : V3) (h : ℝ) : Set V3 :=
  {y | (y - x) ⬝ᵥ (v - x) > dist y x * dist v x * h}

noncomputable def cross3 (a b : V3) : V3 :=
  WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ))

noncomputable def e3Fan (x v _u : V3) : V3 := (‖v - x‖⁻¹ : ℝ) • (v - x)

noncomputable def e2Fan (x v u : V3) : V3 :=
  (‖cross3 (e3Fan x v u) (u - x)‖⁻¹ : ℝ) • cross3 (e3Fan x v u) (u - x)

noncomputable def e1Fan (x v u : V3) : V3 := cross3 (e2Fan x v u) (e3Fan x v u)

theorem TopologyInternal.coe_cross3 (a b : V3) :
    ((cross3 a b : V3) : Fin 3 → ℝ) = crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) := coe_toLp _

theorem TopologyInternal.dot_coe (a b : V3) :
    (a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ) = a ⬝ᵥ b := by rw [← dot_toLp, WithLp.toLp_ofLp]

theorem TopologyInternal.coe_smul (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • (a : Fin 3 → ℝ) := rfl

theorem TopologyInternal.coe_sub (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl

theorem TopologyInternal.zero_dot (a : V3) : (0 : V3) ⬝ᵥ a = 0 :=
  zero_dotProduct (a : Fin 3 → ℝ)

theorem TopologyInternal.dot_comm (a b : V3) : a ⬝ᵥ b = b ⬝ᵥ a :=
  dotProduct_comm (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

private theorem cross3_smul_left (t : ℝ) (a b : V3) : cross3 (t • a) b = t • cross3 a b := by
  apply WithLp.ofLp_injective 2
  change crossProduct (t • (a : Fin 3 → ℝ)) (b : Fin 3 → ℝ) = _
  rw [map_smul, LinearMap.smul_apply]; rfl

private theorem cross3_dot_left (a b : V3) : a ⬝ᵥ cross3 a b = 0 := by
  rw [cross3, dotProduct_comm, dot_toLp, dotProduct_comm, triple_product_permutation]
  exact dot_cross_self _ _

private theorem cross3_dot_right (a b : V3) : b ⬝ᵥ cross3 a b = 0 := by
  rw [cross3, dotProduct_comm, dot_toLp, dotProduct_comm]
  exact dot_cross_self _ _

theorem TopologyInternal.cross3_cross3 (a b c : V3) :
    cross3 (cross3 a b) c = ((a : Fin 3 → ℝ) ⬝ᵥ (c : Fin 3 → ℝ)) • b -
      ((b : Fin 3 → ℝ) ⬝ᵥ (c : Fin 3 → ℝ)) • a := by
  apply WithLp.ofLp_injective 2
  exact cross_cross_eq_smul_sub_smul (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

private theorem unit_dot_self {a : V3} (ha : a ≠ 0) :
    (‖a‖⁻¹ • a) ⬝ᵥ (‖a‖⁻¹ • a) = 1 := by
  have h1 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [coe_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← norm_sq_eq_dot]
  field_simp [h1]

theorem e3Fan_dot_self (hvx : v ≠ x) (u : V3) : e3Fan x v u ⬝ᵥ e3Fan x v u = 1 :=
  unit_dot_self (sub_ne_zero.mpr hvx)

theorem e3Fan_cross_ux_ne_zero (hnc : ¬ Collinear3 x v u) :
    cross3 (e3Fan x v u) (u - x) ≠ 0 := by
  intro hzero
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have he3 : e3Fan x v u ⬝ᵥ e3Fan x v u = 1 := e3Fan_dot_self hvx u
  have hsq : ‖u - x‖ ^ 2 = ((u - x) ⬝ᵥ e3Fan x v u) ^ 2 := by
    have h1 : cross3 (e3Fan x v u) (u - x) ⬝ᵥ cross3 (e3Fan x v u) (u - x) = 0 := by
      rw [hzero]; exact zero_dot _
    rw [cross3, dot_toLp, coe_toLp, cross_dot_cross, dot_coe, dot_coe, dot_coe, dot_coe,
      he3, dot_comm (e3Fan x v u) (u - x), ← norm_sq_eq_dot] at h1
    linarith
  have hp : ‖(u - x) - ((u - x) ⬝ᵥ e3Fan x v u) • e3Fan x v u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, inner_eq_dot, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_eq_dot (e3Fan x v u), he3, hsq]
    ring
  have hux : u - x = ((u - x) ⬝ᵥ e3Fan x v u) • e3Fan x v u :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))
  exact hnc ((collinear3_iff_smul hvx).mpr ⟨((u - x) ⬝ᵥ e3Fan x v u) * ‖v - x‖⁻¹, by
    rwa [e3Fan, smul_smul] at hux⟩)

theorem e2Fan_dot_self (hnc : ¬ Collinear3 x v u) : e2Fan x v u ⬝ᵥ e2Fan x v u = 1 :=
  unit_dot_self (e3Fan_cross_ux_ne_zero hnc)

theorem e2Fan_dot_e3 (_hnc : ¬ Collinear3 x v u) : e2Fan x v u ⬝ᵥ e3Fan x v u = 0 := by
  rw [e2Fan, coe_smul, smul_dotProduct, dot_comm, cross3_dot_left, smul_zero]

theorem e1Fan_dot_self (hnc : ¬ Collinear3 x v u) : e1Fan x v u ⬝ᵥ e1Fan x v u = 1 := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  rw [e1Fan, cross3, dot_toLp, coe_toLp, cross_dot_cross, dot_coe, dot_coe, dot_coe,
    dot_coe, e2Fan_dot_self hnc, e3Fan_dot_self hvx u,
    dot_comm (e3Fan x v u) (e2Fan x v u), e2Fan_dot_e3 hnc]
  ring

theorem e1Fan_dot_e2 (_hnc : ¬ Collinear3 x v u) : e1Fan x v u ⬝ᵥ e2Fan x v u = 0 := by
  rw [e1Fan, dot_comm]; exact cross3_dot_left _ _

theorem e1Fan_dot_e3 (_hnc : ¬ Collinear3 x v u) : e1Fan x v u ⬝ᵥ e3Fan x v u = 0 := by
  rw [e1Fan, dot_comm]; exact cross3_dot_right _ _

theorem dot_e2Fan (_hnc : ¬ Collinear3 x v u) : (u - x) ⬝ᵥ e2Fan x v u = 0 := by
  rw [e2Fan, coe_smul, dotProduct_smul, cross3_dot_right, smul_zero]

theorem vdot_e2Fan (_hnc : ¬ Collinear3 x v u) : (v - x) ⬝ᵥ e2Fan x v u = 0 := by
  rw [e2Fan, coe_smul, dotProduct_smul, e3Fan, cross3_smul_left, coe_smul,
    dotProduct_smul, cross3_dot_left, smul_zero, smul_zero]

theorem udot_e1Fan (hnc : ¬ Collinear3 x v u) : 0 < (u - x) ⬝ᵥ e1Fan x v u := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hn : 0 < ‖cross3 (e3Fan x v u) (u - x)‖ :=
    norm_pos_iff.mpr (e3Fan_cross_ux_ne_zero hnc)
  have he1eq : e1Fan x v u = ‖cross3 (e3Fan x v u) (u - x)‖⁻¹ •
      ((u - x) - ((u - x) ⬝ᵥ e3Fan x v u) • e3Fan x v u) := by
    rw [e1Fan, e2Fan, cross3_smul_left, cross3_cross3, dot_coe, dot_coe,
      e3Fan_dot_self hvx u, one_smul]
  have hsq : ‖u - x‖ ^ 2 - ((u - x) ⬝ᵥ e3Fan x v u) * ((u - x) ⬝ᵥ e3Fan x v u) =
      ‖cross3 (e3Fan x v u) (u - x)‖ ^ 2 := by
    rw [norm_sq_eq_dot (cross3 _ _), cross3, dot_toLp, coe_toLp, cross_dot_cross, dot_coe, dot_coe,
      dot_coe, dot_coe, e3Fan_dot_self hvx u, dot_comm (e3Fan x v u) (u - x), ← norm_sq_eq_dot]
    ring
  have h1 : (u - x) ⬝ᵥ e1Fan x v u = ‖cross3 (e3Fan x v u) (u - x)‖ := by
    rw [he1eq, ← inner_eq_dot, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_eq_dot, hsq]
    field_simp [hn.ne']
  rw [h1]; exact hn

theorem vdot_e1Fan (_hnc : ¬ Collinear3 x v u) : (v - x) ⬝ᵥ e1Fan x v u = 0 := by
  rw [e1Fan, cross3, dot_comm, dot_toLp, dotProduct_comm, triple_product_permutation, e3Fan,
    coe_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero, dotProduct_zero]

theorem TopologyInternal.coord_eq_sum {e1 e2 e3 : V3} (h1 : e1 ⬝ᵥ e1 = 1) (h2 : e2 ⬝ᵥ e2 = 1)
    (h3 : e3 ⬝ᵥ e3 = 1) (h12 : e1 ⬝ᵥ e2 = 0) (h13 : e1 ⬝ᵥ e3 = 0)
    (h23 : e2 ⬝ᵥ e3 = 0) (w : V3) :
    w = (w ⬝ᵥ e1) • e1 + (w ⬝ᵥ e2) • e2 + (w ⬝ᵥ e3) • e3 := by
  have hdot : ∀ (a b c : ℝ),
      (a • e1 + b • e2 + c • e3) ⬝ᵥ e1 = a ∧
      (a • e1 + b • e2 + c • e3) ⬝ᵥ e2 = b ∧
      (a • e1 + b • e2 + c • e3) ⬝ᵥ e3 = c := fun a b c => by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [← inner_eq_dot, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot]
      simp only [h1, h2, h3, h12, h13, h23, dot_comm e2 e1, dot_comm e3 e1, dot_comm e3 e2]
      ring
  have hli : LinearIndependent ℝ ![e1, e2, e3] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • e1 + g 1 • e2 + g 2 • e3 = 0 := by
      simpa [Fin.sum_univ_three] using hg
    fin_cases i
    · exact (hdot (g 0) (g 1) (g 2)).1.symm.trans (by rw [hsum, zero_dot])
    · exact (hdot (g 0) (g 1) (g 2)).2.1.symm.trans (by rw [hsum, zero_dot])
    · exact (hdot (g 0) (g 1) (g 2)).2.2.symm.trans (by rw [hsum, zero_dot])
  have hmem : w ∈ Submodule.span ℝ (Set.range ![e1, e2, e3]) :=
    (hli.span_eq_top_of_card_eq_finrank (by simp [finrank_euclideanSpace])).symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hw : w = c 0 • e1 + c 1 • e2 + c 2 • e3 := by
    rw [← hc, Finsupp.sum_fintype c (fun i a => a • ![e1, e2, e3] i) (fun _ => zero_smul _ _)]
    simp [Fin.sum_univ_three]
  rw [hw, (hdot _ _ _).1, (hdot _ _ _).2.1, (hdot _ _ _).2.2]

theorem exp_aff_ge_by_dot {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    affGe {x, v} {u} =
      {w : V3 | (w - x) ⬝ᵥ e2Fan x v u = 0 ∧ 0 ≤ (w - x) ⬝ᵥ e1Fan x v u} := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hdisj : Disjoint ({x, v} : Set V3) {u} := by
    rw [Set.disjoint_singleton_right]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun he => hnc (collinear3_pair_left he), fun he => hnc (collinear3_pair_right he)⟩
  ext w
  rw [mem_affGe_pair hdisj hvx.symm, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t1, t2, t3, ht3, hsum, hy⟩
    have hwx : w - x = t2 • (v - x) + t3 • (u - x) := by
      rw [hy, show t1 = 1 - t2 - t3 by linarith]; module
    rw [hwx, ← inner_eq_dot, ← inner_eq_dot, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_eq_dot, inner_eq_dot, inner_eq_dot, inner_eq_dot,
      vdot_e2Fan hnc, dot_e2Fan hnc, vdot_e1Fan hnc]
    exact ⟨by ring, by rw [mul_zero, zero_add]; exact mul_nonneg ht3 (udot_e1Fan hnc).le⟩
  · rintro ⟨he2, he1⟩
    have hcoord := coord_eq_sum (e1Fan_dot_self hnc) (e2Fan_dot_self hnc)
      (e3Fan_dot_self hvx u) (e1Fan_dot_e2 hnc) (e1Fan_dot_e3 hnc) (e2Fan_dot_e3 hnc) (w - x)
    have hux := coord_eq_sum (e1Fan_dot_self hnc) (e2Fan_dot_self hnc)
      (e3Fan_dot_self hvx u) (e1Fan_dot_e2 hnc) (e1Fan_dot_e3 hnc) (e2Fan_dot_e3 hnc) (u - x)
    rw [he2, zero_smul, add_zero] at hcoord
    rw [dot_e2Fan hnc, zero_smul, add_zero] at hux
    set A := (w - x) ⬝ᵥ e1Fan x v u
    set T1 := (u - x) ⬝ᵥ e1Fan x v u
    set T3 := (u - x) ⬝ᵥ e3Fan x v u
    set C := (w - x) ⬝ᵥ e3Fan x v u
    have hT1 : 0 < T1 := udot_e1Fan hnc
    have he1eq : e1Fan x v u = T1⁻¹ • ((u - x) - T3 • e3Fan x v u) := by
      have h : (u - x) - T3 • e3Fan x v u = T1 • e1Fan x v u := by
        conv_lhs => rw [hux]
        module
      rw [h, inv_smul_smul₀ hT1.ne']
    have hcoord2 : w - x = (A * T1⁻¹) • (u - x) + ((C - A * T1⁻¹ * T3) * ‖v - x‖⁻¹) • (v - x) := by
      conv_lhs => rw [hcoord]
      rw [he1eq, e3Fan]; module
    refine ⟨1 - (C - A * T1⁻¹ * T3) * ‖v - x‖⁻¹ - A * T1⁻¹,
      (C - A * T1⁻¹ * T3) * ‖v - x‖⁻¹, A * T1⁻¹, mul_nonneg he1 (inv_nonneg.mpr hT1.le),
      by ring, ?_⟩
    conv_lhs => rw [show w = x + (w - x) by abel, hcoord2]
    module

private theorem continuous_dot_sub (x e : V3) : Continuous fun w : V3 => (w - x) ⬝ᵥ e := by
  have h : Continuous fun w : V3 => inner ℝ (w - x) e :=
    (continuous_id.sub continuous_const).inner continuous_const
  simpa only [inner_eq_dot] using h

theorem closed_aff_ge_2_1 {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    IsClosed (affGe {x, v} {u}) := by
  rw [exp_aff_ge_by_dot hnc]
  exact (isClosed_eq (continuous_dot_sub x _) continuous_const).inter
    (isClosed_le continuous_const (continuous_dot_sub x _))

theorem closed_aff_ge_1_2 {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    IsClosed (affGe {x} {v, w}) := by
  have hnc' : ¬ Collinear3 x w v := fun hc => hnc (by
    rwa [Collinear3, show ({x, v, w} : Set V3) = {x, w, v} by ext; simp; tauto])
  rw [aff_ge_inter_aff_ge hnc]
  exact (closed_aff_ge_2_1 hnc).inter (closed_aff_ge_2_1 hnc')

theorem mem_affGe_singleton {x v : V3} (hxv : x ≠ v) {y : V3} :
    y ∈ affGe {x} {v} ↔
      ∃ t1 t2 : ℝ, 0 ≤ t2 ∧ t1 + t2 = 1 ∧ y = t1 • x + t2 • v := by
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    rw [sum_insert_single_s hfin hxv] at hone
    rw [sum_insert_single_v hfin hxv] at hsum
    exact ⟨f x, f v, hpos v rfl, hone, hsum⟩
  · rintro ⟨t1, t2, ht2, hsum, hy⟩
    have hfin : ({x} ∪ {v} : Set V3).Finite := by simp
    refine ⟨fun z => if z = v then t2 else 1 - t2, hfin, ?_, ?_, ?_⟩
    · rw [sum_insert_single_v hfin hxv]; simp [hxv, show 1 - t2 = t1 by linarith, hy]
    · intro z hz; subst hz; simpa using ht2
    · rw [sum_insert_single_s hfin hxv]; simp [hxv]

theorem exp_aff_ge_by_dot_1_1 {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    affGe {x} {v} =
      {w : V3 | (w - x) ⬝ᵥ e2Fan x v u = 0 ∧ 0 ≤ (w - x) ⬝ᵥ e3Fan x v u ∧
        (w - x) ⬝ᵥ e1Fan x v u = 0} := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hdote3 : (v - x) ⬝ᵥ e3Fan x v u = ‖v - x‖ := by
    have hn : ‖v - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvx)
    rw [e3Fan, coe_smul, dotProduct_smul, smul_eq_mul, ← norm_sq_eq_dot]; field_simp [hn]
  ext w
  rw [mem_affGe_singleton hvx.symm, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t1, t2, ht2, hsum, hy⟩
    have hwx : w - x = t2 • (v - x) := by rw [hy, show t1 = 1 - t2 by linarith]; module
    rw [hwx, coe_smul, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      vdot_e2Fan hnc, hdote3, vdot_e1Fan hnc]
    exact ⟨by simp, mul_nonneg ht2 (norm_nonneg _), by simp⟩
  · rintro ⟨he2, he3, he1⟩
    have hcoord := coord_eq_sum (e1Fan_dot_self hnc) (e2Fan_dot_self hnc)
      (e3Fan_dot_self hvx u) (e1Fan_dot_e2 hnc) (e1Fan_dot_e3 hnc) (e2Fan_dot_e3 hnc) (w - x)
    rw [he1, he2, zero_smul, zero_smul, add_zero, zero_add] at hcoord
    set C := (w - x) ⬝ᵥ e3Fan x v u
    refine ⟨1 - C * ‖v - x‖⁻¹, C * ‖v - x‖⁻¹, mul_nonneg he3 (inv_nonneg.mpr (norm_nonneg _)),
      by ring, ?_⟩
    conv_lhs => rw [show w = x + (w - x) by abel, hcoord, e3Fan]
    module

theorem closed_halfline_fan {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    IsClosed (affGe {x} {v}) := by
  rw [exp_aff_ge_by_dot_1_1 hnc]
  exact (isClosed_eq (continuous_dot_sub x _) continuous_const).inter
    ((isClosed_le continuous_const (continuous_dot_sub x _)).inter
      (isClosed_eq (continuous_dot_sub x _) continuous_const))

/-! ## Unit Sphere and Compact–Closed Separation -/

def ballnormFan (x : V3) : Set V3 := {y | dist x y = 1}

private theorem ballnormFan_eq_sphere (x : V3) : ballnormFan x = Metric.sphere x 1 := by
  ext y; simp [ballnormFan, Metric.sphere, dist_comm]

theorem closed_ballnorm_fan (x : V3) : IsClosed (ballnormFan x) :=
  ballnormFan_eq_sphere x ▸ Metric.isClosed_sphere

theorem bounded_ballnorm_fan (x : V3) : Bornology.IsBounded (ballnormFan x) :=
  ballnormFan_eq_sphere x ▸ Metric.isBounded_sphere

theorem bounded_ballnorm_fans (x v w : V3) :
    Bornology.IsBounded (affGe {x} {v, w} ∩ ballnormFan x) :=
  (bounded_ballnorm_fan x).subset Set.inter_subset_right

theorem closed_aff_ge_ballnorm_fan {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    IsClosed (affGe {x} {v, w} ∩ ballnormFan x) :=
  (closed_aff_ge_1_2 hnc).inter (closed_ballnorm_fan x)

theorem compact_aff_ge_ballnorm_fan {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    IsCompact (affGe {x} {v, w} ∩ ballnormFan x) :=
  Metric.isCompact_of_isClosed_isBounded (closed_aff_ge_ballnorm_fan hnc)
    (bounded_ballnorm_fans x v w)

theorem closed_point_fan {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    IsClosed (affGe {x} {v} ∩ ballnormFan x) :=
  (closed_halfline_fan hnc).inter (closed_ballnorm_fan x)

private theorem unit_pt_mem_ballnormFan {x y : V3} (hyx : y ≠ x) :
    ‖y - x‖⁻¹ • (y - x) + x ∈ ballnormFan x := by
  have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  show dist x (‖y - x‖⁻¹ • (y - x) + x) = 1
  rw [dist_comm, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]

private theorem unit_pt_mem_affGe {x v : V3} (hvx : v ≠ x) :
    ‖v - x‖⁻¹ • (v - x) + x ∈ affGe {x} {v} :=
  (mem_affGe_singleton hvx.symm).mpr
    ⟨1 - ‖v - x‖⁻¹, ‖v - x‖⁻¹, inv_nonneg.mpr (norm_nonneg _), by ring, by module⟩

private theorem affGe_singleton_empty (x : V3) : affGe {x} ∅ = {x} := by
  ext y; constructor
  · rintro ⟨f, hfin, hsum, -, hone⟩
    have h2 : hfin.toFinset = {x} := by ext; simp
    rw [h2, Finset.sum_singleton] at hsum hone
    simp [hsum, hone]
  · intro hy; subst y
    have hfin : ({x} ∪ ∅ : Set V3).Finite := by simp
    exact ⟨fun _ => 1, hfin, by simp, fun _ h => h.elim, by simp⟩

theorem exist_fan (hfan : FAN x V E) (hv : v ∉ ({v1, w1} : Set V3))
    (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) :
    ∃ h : ℝ, 0 < h ∧
      ∀ y1 y2 : V3, y1 ∈ affGe {x} {v} ∩ ballnormFan x →
        y2 ∈ affGe {x} {v1, w1} ∩ ballnormFan x → h ≤ dist y1 y2 := by
  have hnc : ¬ Collinear3 x v w := fan_not_collinear hfan he
  have hnc1 : ¬ Collinear3 x v1 w1 := fan_not_collinear hfan he1
  have hvx : v ≠ x := fun he2 => hnc (collinear3_of_eq (v := x) (w := v) (w1 := w) he2)
  have hVv : v ∈ V := hfan.1 (Set.mem_sUnion.mpr ⟨{v, w}, he, Set.mem_insert v {w}⟩)
  have h77 : affGe {x} {v} ∩ affGe {x} {v1, w1} = affGe {x} ({v} ∩ {v1, w1}) :=
    hfan.2.2.2.2.2 {v} (Or.inr ⟨v, hVv, rfl⟩) {v1, w1} (Or.inl he1)
  have hAB : (affGe {x} {v} ∩ ballnormFan x) ∩ (affGe {x} {v1, w1} ∩ ballnormFan x) = ∅ := by
    rw [Set.inter_inter_inter_comm, Set.inter_self, h77, Set.singleton_inter_eq_empty.mpr hv,
      affGe_singleton_empty]
    ext y; simp [ballnormFan]
  have hAne : (affGe {x} {v} ∩ ballnormFan x).Nonempty :=
    ⟨‖v - x‖⁻¹ • (v - x) + x, unit_pt_mem_affGe hvx, unit_pt_mem_ballnormFan hvx⟩
  obtain ⟨h, hh0, hh⟩ := (compact_aff_ge_ballnorm_fan hnc1).exists_forall_le'
    (Metric.continuous_infDist_pt _).continuousOn fun y2 hy2 =>
      (Metric.infDist_pos_iff_notMem_closure hAne).mp <| by
        rw [(closed_point_fan hnc).closure_eq]
        exact fun hmem => Set.notMem_empty y2 (hAB ▸ ⟨hmem, hy2⟩)
  exact ⟨h, hh0, fun y1 y2 hy1 hy2 =>
    (hh y2 hy2).trans (by rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hy1)⟩

def ballsetsFan (s : Set V3) (h : ℝ) : Set V3 := {y | ∃ x, dist x y < h ∧ x ∈ s}

theorem exists_ballsets_fan (hfan : FAN x V E) (hv : v ∉ ({v1, w1} : Set V3))
    (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) :
    ∃ h : ℝ, 0 < h ∧
      ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩
        (affGe {x} {v1, w1} ∩ ballnormFan x) = ∅ := by
  obtain ⟨h, hh0, hh⟩ := exist_fan hfan hv he1 he
  refine ⟨h, hh0, ?_⟩
  ext y; simp only [Set.mem_inter_iff, ballsetsFan, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨z, hzd, hzA⟩ hyA2 hyB2
  linarith [hh z y hzA ⟨hyA2, hyB2⟩]

def coneGeFan (x : V3) (s : Set V3) : Set V3 :=
  {y | ∃ a : ℝ, ∃ z : V3, 0 ≤ a ∧ z ∈ s ∧ y = a • (z - x) + x}

/-! ## Cone Regions, `rconeFan`, `CTVTAQA`, and `rwDartFan` Avoidance -/

theorem cone_ge_fan_inter_aff_ge_is_empty (hfan : FAN x V E)
    (hv : v ∉ ({v1, w1} : Set V3)) (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) :
    ∃ h : ℝ, 0 < h ∧
      coneGeFan x (ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩ ballnormFan x) ∩
        affGe {x} {v1, w1} = {x} := by
  have hnc : ¬ Collinear3 x v w := fan_not_collinear hfan he
  have hnc1 : ¬ Collinear3 x v1 w1 := fan_not_collinear hfan he1
  have hvx : v ≠ x := fun he2 => hnc (collinear3_of_eq (v := x) (w := v) (w1 := w) he2)
  have hdisj1 : Disjoint ({x} : Set V3) {v1, w1} := by
    rw [Set.disjoint_singleton_left]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun he2 => hnc1 (collinear3_of_eq (v := x) (w := v1) (w1 := w1) he2.symm),
      fun he2 => hnc1 (collinear3_pair_left he2.symm)⟩
  have hv1w1 : v1 ≠ w1 := fun he2 => hnc1
    (collinear3_pair_right (v0 := x) (v1 := v1) (x := w1) he2.symm)
  obtain ⟨h, hh0, hh⟩ := exists_ballsets_fan hfan hv he1 he
  refine ⟨h, hh0, ?_⟩
  ext y; constructor
  · rintro ⟨⟨a, z, ha, hz, hy⟩, hyB⟩
    by_cases hyx : y = x
    · exact hyx
    · exfalso
      obtain ⟨t1, t2, t3, ht2, ht3, hsum, hyaff⟩ := (mem_affGe_singleton_pair hdisj1 hv1w1).mp hyB
      have hapos : 0 < a := lt_of_le_of_ne ha fun h0 => hyx (by rw [hy, ← h0]; module)
      have hnorm : ‖y - x‖ = a := by
        have hzn : ‖z - x‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hz.2
        rw [show y - x = a • (z - x) by rw [hy]; abel, norm_smul,
          Real.norm_of_nonneg hapos.le, hzn, mul_one]
      have hy1z : ‖y - x‖⁻¹ • (y - x) + x = z := by
        rw [hnorm, show y - x = a • (z - x) by rw [hy]; abel, inv_smul_smul₀ hapos.ne']; abel
      have hy1aff : ‖y - x‖⁻¹ • (y - x) + x ∈ affGe {x} {v1, w1} :=
        (mem_affGe_singleton_pair hdisj1 hv1w1).mpr
          ⟨1 - ‖y - x‖⁻¹ + ‖y - x‖⁻¹ * t1, ‖y - x‖⁻¹ * t2, ‖y - x‖⁻¹ * t3,
            mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ht2,
            mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ht3,
            by linear_combination ‖y - x‖⁻¹ * hsum, by rw [hyaff]; module⟩
      have hmem : ‖y - x‖⁻¹ • (y - x) + x ∈
          ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩ (affGe {x} {v1, w1} ∩ ballnormFan x) :=
        ⟨hy1z ▸ hz.1, hy1aff, unit_pt_mem_ballnormFan hyx⟩
      exact Set.notMem_empty _ (hh ▸ hmem)
  · intro hy; subst y
    set z0 : V3 := ‖v - x‖⁻¹ • (v - x) + x
    have hz0A : z0 ∈ affGe {x} {v} ∩ ballnormFan x :=
      ⟨unit_pt_mem_affGe hvx, unit_pt_mem_ballnormFan hvx⟩
    exact ⟨⟨0, z0, le_rfl, ⟨⟨z0, by simpa using hh0, hz0A⟩, hz0A.2⟩, by module⟩,
      (mem_affGe_singleton_pair hdisj1 hv1w1).mpr ⟨1, 0, 0, by norm_num, by norm_num,
        by norm_num, by module⟩⟩

theorem subset_by_inequality_fan (_hfan : FAN x V E) (_hv : v ∉ ({v1, w1} : Set V3))
    (_he1 : {v1, w1} ∈ E) (_he : {v, w} ∈ E) (h h1 : ℝ) (hh : h < h1) :
    coneGeFan x (ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩ ballnormFan x) ∩
      affGe {x} {v1, w1} ⊆
    coneGeFan x (ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h1 ∩ ballnormFan x) ∩
      affGe {x} {v1, w1} :=
  fun _ ⟨⟨a, z, ha, ⟨⟨p, hpd, hp⟩, hzn⟩, hy⟩, hyB⟩ =>
    ⟨⟨a, z, ha, ⟨⟨p, hpd.trans hh, hp⟩, hzn⟩, hy⟩, hyB⟩

theorem cone_ge_fan_inter_aff_ge_is_empty_fan (hfan : FAN x V E)
    (hv : v ∉ ({v1, w1} : Set V3)) (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      coneGeFan x (ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩ ballnormFan x) ∩
        affGe {x} {v1, w1} ⊆ {x} := by
  obtain ⟨h, hh0, hh⟩ := cone_ge_fan_inter_aff_ge_is_empty hfan hv he1 he
  rcases le_or_gt 1 h with h1 | h1
  · exact ⟨1 / 2, by norm_num, by norm_num,
      (subset_by_inequality_fan hfan hv he1 he (1 / 2) h (by linarith)).trans hh.subset⟩
  · exact ⟨h, h1, hh0, hh.subset⟩

theorem rcone_subset_cone {h : ℝ} (hfan : FAN x V E) (he : {v, w} ∈ E) (h0 : 0 < h)
    (h1 : h < 1) :
    ∃ h1 : ℝ, 1 > h1 ∧ h1 > 0 ∧
      rconeFan x v h1 ⊆
        coneGeFan x (ballsetsFan (affGe {x} {v} ∩ ballnormFan x) h ∩ ballnormFan x) := by
  have hvx : v ≠ x := fun he2 => fan_not_collinear hfan he (collinear3_of_eq (v := x) (w := v) (w1 := w) he2)
  have hnvp : 0 < ‖v - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvx)
  refine ⟨(2 - h ^ 2) / 2, by nlinarith, by nlinarith, fun y hy => ?_⟩
  change (y - x) ⬝ᵥ (v - x) > dist y x * dist v x * ((2 - h ^ 2) / 2) at hy
  have hyx : y ≠ x := fun h => by subst h; rw [sub_self, zero_dot] at hy; simp at hy
  have hnyp : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  refine ⟨‖y - x‖, ‖y - x‖⁻¹ • (y - x) + x, norm_nonneg _, ⟨?_, unit_pt_mem_ballnormFan hyx⟩,
    by rw [add_sub_cancel_right, smul_inv_smul₀ hnyp.ne']; abel⟩
  refine ⟨‖v - x‖⁻¹ • (v - x) + x, ?_, unit_pt_mem_affGe hvx, unit_pt_mem_ballnormFan hvx⟩
  have hdot : (2 - h ^ 2) / 2 < inner ℝ (‖v - x‖⁻¹ • (v - x)) (‖y - x‖⁻¹ • (y - x)) := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_eq_dot, dot_comm]
    rw [dist_eq_norm, dist_eq_norm] at hy
    calc (2 - h ^ 2) / 2
        = ‖v - x‖⁻¹ * (‖y - x‖⁻¹ * (‖y - x‖ * ‖v - x‖ * ((2 - h ^ 2) / 2))) := by
          field_simp [hnvp.ne', hnyp.ne']
      _ < ‖v - x‖⁻¹ * (‖y - x‖⁻¹ * ((y - x) ⬝ᵥ (v - x))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hy (inv_pos.mpr hnyp)) (inv_pos.mpr hnvp)
  have hsq : ‖‖v - x‖⁻¹ • (v - x) - ‖y - x‖⁻¹ • (y - x)‖ ^ 2 < h ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnvp.ne', inv_mul_cancel₀ hnyp.ne']
    nlinarith
  rw [dist_eq_norm, show ‖v - x‖⁻¹ • (v - x) + x - (‖y - x‖⁻¹ • (y - x) + x) =
    ‖v - x‖⁻¹ • (v - x) - ‖y - x‖⁻¹ • (y - x) by abel]
  exact (sq_lt_sq₀ (norm_nonneg _) h0.le).mp hsq

theorem origin_not_in_rcone_fan (x v : V3) (h : ℝ) : x ∉ rconeFan x v h := fun hy => by
  change (x - x) ⬝ᵥ (v - x) > dist x x * dist v x * h at hy
  rw [sub_self, zero_dot] at hy; simp at hy

theorem inter_is_empty (hfan : FAN x V E) (hv : v ∉ ({v1, w1} : Set V3))
    (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) :
    ∃ h1 : ℝ, 1 > h1 ∧ h1 > 0 ∧ rconeFan x v h1 ∩ affGe {x} {v1, w1} = ∅ := by
  obtain ⟨h, hh1, hh0, hh⟩ := cone_ge_fan_inter_aff_ge_is_empty_fan hfan hv he1 he
  obtain ⟨h1, hh1', hh0', hsub⟩ := rcone_subset_cone hfan he hh0 hh1
  refine ⟨h1, hh1', hh0', Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_⟩
  have hyx : y = x := ((Set.inter_subset_inter_left _ hsub).trans hh) hy
  exact origin_not_in_rcone_fan x v h1 (hyx ▸ hy.1)

noncomputable def rwDartFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (p : V3 × V3 × V3 × V3) (h : ℝ) : Set V3 :=
  wDartFan x V E p ∩ rconeFan x p.2.1 h

theorem avoids_fan (hfan : FAN x V E) (hv : v ∉ ({v1, w1} : Set V3))
    (he1 : {v1, w1} ∈ E) (he : {v, w} ∈ E) (w2 : V3) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, w, w2) h ∩ affGe {x} {v1, w1} = ∅ := by
  obtain ⟨h1, hh1, hh0, hh⟩ := inter_is_empty hfan hv he1 he
  exact ⟨h1, hh1, hh0, by rw [rwDartFan, Set.inter_assoc, hh, Set.inter_empty]⟩

theorem avoids1_fan (hfan : FAN x V E) (he : {v, w} ∈ E) (he1 : {v, w1} ∈ E) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ∩ affGe {x} {v, w1} = ∅ :=
  ⟨1 / 2, by norm_num, by norm_num, Set.eq_empty_of_subset_empty
    ((Set.inter_subset_inter Set.inter_subset_left Set.Subset.rfl).trans (IBZWFFH hfan he he1).subset)⟩

theorem finish_avoids_fan (hfan : FAN x V E) (he : {v, w} ∈ E) (he1 : {v1, w1} ∈ E) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ∩ affGe {x} {v1, w1} = ∅ := by
  by_cases hv : v ∈ ({v1, w1} : Set V3)
  · rcases hv with rfl | rfl
    · exact avoids1_fan hfan he he1
    · obtain ⟨h, hh1, hh0, hh⟩ := avoids1_fan hfan he (Set.pair_comm v1 v ▸ he1)
      exact ⟨h, hh1, hh0, by rwa [Set.pair_comm v1 v]⟩
  · exact avoids_fan hfan hv he1 he (sigmaFan x V E v w)

theorem continuous_set_fan (_hfan : FAN x V E) (_he : {v, w} ∈ E) (h h1 : ℝ)
    (hle : h1 ≤ h) :
    rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ⊆
      rwDartFan x V E (x, v, w, sigmaFan x V E v w) h1 :=
  fun _ ⟨hy1, hy2⟩ => ⟨hy1, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hle (mul_nonneg dist_nonneg dist_nonneg)) hy2⟩

theorem CTVTAQA {E1 : Set (Set V3)} (hfan : FAN x V E) (hE1 : E1 ⊆ E) : FAN x V E1 := by
  obtain ⟨hsub, hgraph, hfan1, hfan2, hfan6, hfan7⟩ := hfan
  exact ⟨(Set.sUnion_subset_sUnion hE1).trans hsub, fun e he => hgraph e (hE1 he),
    hfan1, hfan2, fun e he => hfan6 e (hE1 he), fun e1 he1 e2 he2 =>
      hfan7 e1 (he1.elim (fun h => Or.inl (hE1 h)) Or.inr)
        e2 (he2.elim (fun h => Or.inl (hE1 h)) Or.inr)⟩

theorem expand_edge_graph_fan {e : Set V3} (hfan : FAN x V E) (he : e ∈ E) :
    ∃ v w : V3, e = {v, w} := by
  obtain ⟨hfin, hcard⟩ := hfan.2.1 e he
  obtain ⟨v, w, -, hfin'⟩ := Finset.card_eq_two.mp hcard
  exact ⟨v, w, by rw [← hfin.coe_toFinset, hfin']; simp⟩

theorem finish_avoids1_fan {E' : Set (Set V3)} (hfan : FAN x V E) (he : {v, w} ∈ E)
    (hE' : E' ⊆ E) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ∩
        {y | ∃ e ∈ E', y ∈ affGe {x} e} = ∅ := by
  have hE'fin : E'.Finite := (setEdgesFiniteFan hfan).subset hE'
  have key : ∀ s : Finset (Set V3), (↑s : Set (Set V3)) ⊆ E →
      ∃ h : ℝ, 1 > h ∧ h > 0 ∧
        rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ∩
          {y | ∃ e ∈ (↑s : Set (Set V3)), y ∈ affGe {x} e} = ∅ := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    | @insert e t _ ih =>
      intro hsub
      have heE : e ∈ E := hsub (by simp)
      obtain ⟨v', w', he'⟩ := expand_edge_graph_fan hfan heE
      obtain ⟨h', hh1', hh0', hh'⟩ := finish_avoids_fan hfan he (he' ▸ heE)
      obtain ⟨ht', hht1, hht0, hht⟩ := ih (fun e2 he2 => hsub (by simp [he2]))
      refine ⟨max h' ht', max_lt hh1' hht1, lt_max_of_lt_left hh0', ?_⟩
      have hunion : {y : V3 | ∃ e2 ∈ (↑(insert e t) : Set (Set V3)), y ∈ affGe {x} e2} =
          affGe {x} e ∪ {y | ∃ e2 ∈ (↑t : Set (Set V3)), y ∈ affGe {x} e2} := by
        ext y; simp [exists_eq_or_imp]
      rw [hunion, Set.inter_union_distrib_left]
      have h1 : rwDartFan x V E (x, v, w, sigmaFan x V E v w) (max h' ht') ∩ affGe {x} e = ∅ := by
        rw [he']
        exact Set.eq_empty_of_subset_empty
          ((Set.inter_subset_inter_left _ (continuous_set_fan hfan he _ _ (le_max_left _ _))).trans hh'.subset)
      have h2 : rwDartFan x V E (x, v, w, sigmaFan x V E v w) (max h' ht') ∩
          {y | ∃ e2 ∈ (↑t : Set (Set V3)), y ∈ affGe {x} e2} = ∅ :=
        Set.eq_empty_of_subset_empty
          ((Set.inter_subset_inter_left _ (continuous_set_fan hfan he _ _ (le_max_right _ _))).trans hht.subset)
      rw [h1, h2, Set.union_empty]
  obtain ⟨h, hh1, hh0, hh⟩ := key hE'fin.toFinset (fun e he2 => hE' (hE'fin.mem_toFinset.mp he2))
  exact ⟨h, hh1, hh0, by simpa using hh⟩

theorem rw_dart_avoids_fan (hfan : FAN x V E) (he : {v, w} ∈ E) :
    ∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, w, sigmaFan x V E v w) h ⊆ yfan x V E := by
  obtain ⟨h, hh1, hh0, hh⟩ := finish_avoids1_fan hfan he Set.Subset.rfl
  exact ⟨h, hh1, hh0, Set.subset_sdiff.mpr ⟨Set.subset_univ _, Set.disjoint_iff_inter_eq_empty.mpr hh⟩⟩

end Kepler.Text
