module

public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.CellRigidity
public import Kepler.Text.Packing.MarchalCells.ConicCapPositivity
public import Kepler.Text.Packing.MarchalCells.DihedralSymmetry
public import Kepler.Text.Packing.MarchalCells.GammaXBounds
public import Kepler.Text.Packing.MarchalCells.BetaBump
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Fan.PolytopeEdges
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Kepler.Text.Packing.LeafCell.Defs

@[expose] public section

/-!
# Leaf Cells: Spherical Arclength Monotonicity and Planar Geometry

Flyspeck source: `packing/YSSKQOY.hl` and `packing/leaf_cell.hl` (generic lemmas).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-! ## Azimuth–affine bridge kit -/

theorem pa18_toFinset3 {v0 v1 w : V3} (h01 : v0 ≠ v1) (h0w : v0 ≠ w) (h1w : v1 ≠ w)
    (hfin : ({v0, v1} ∪ {w} : Set V3).Finite) :
    hfin.toFinset = insert v0 (insert v1 ({w} : Finset V3)) := by
  have _ := h01; have _ := h0w; have _ := h1w; ext z; simp; tauto

private theorem pa18_collinear3_line_affGe {v0 v1 w x : V3} (hcolx : Collinear3 v0 v1 x)
    (hw : ¬Collinear3 v0 v1 w) : x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  have h01 := ne₁₂_of_not_collinear hw
  have h0w := ne₁₃_of_not_collinear hw
  have h1w := ne₂₃_of_not_collinear hw
  have hfin : ({v0, v1} ∪ {w} : Set V3).Finite := Set.toFinite _
  obtain ⟨c, hc⟩ := (collinear3_iff_smul h01.symm).1 hcolx
  have hv0 : v0 ∉ insert v1 ({w} : Finset V3) := by simp [h01, h0w]
  have hv1 : v1 ∉ ({w} : Finset V3) := by simp [h1w]
  refine ⟨fun z => if z = v0 then 1 - c else if z = v1 then c else 0, hfin, ?_, ?_, ?_⟩
  · rw [pa18_toFinset3 h01 h0w h1w hfin, Finset.sum_insert hv0, Finset.sum_insert hv1,
      Finset.sum_singleton]
    simp only [ite_true, h01.symm, h0w.symm, h1w.symm, ite_false, zero_smul, add_zero]
    linear_combination (norm := module) hc
  · intro z hz; rw [Set.mem_singleton_iff.1 hz]; simp [h0w.symm, h1w.symm]
  · rw [pa18_toFinset3 h01 h0w h1w hfin, Finset.sum_insert hv0, Finset.sum_insert hv1,
      Finset.sum_singleton]
    simp [h01.symm, h0w.symm, h1w.symm]

/-- A point of `affGe {v0,v1} {w}` off the base line lies in `affGt`. -/
theorem pa18_affGe_affGt_of_ncol {v0 v1 w x : V3} (hw : ¬Collinear3 v0 v1 w)
    (hx : ¬Collinear3 v0 v1 x) (hmem : x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3)) :
    x ∈ affGt ({v0, v1} : Set V3) ({w} : Set V3) := by
  have h01 := ne₁₂_of_not_collinear hw
  have h0w := ne₁₃_of_not_collinear hw
  have h1w := ne₂₃_of_not_collinear hw
  have hv0 : v0 ∉ insert v1 ({w} : Finset V3) := by simp [h01, h0w]
  have hv1 : v1 ∉ ({w} : Finset V3) := by simp [h1w]
  obtain ⟨f, hf, hvec, hpos, hone⟩ := hmem
  have hvec3 := hvec
  have hone3 := hone
  rw [pa18_toFinset3 h01 h0w h1w hf, Finset.sum_insert hv0, Finset.sum_insert hv1,
    Finset.sum_singleton] at hvec3 hone3
  refine ⟨f, hf, hvec, fun z hz => ?_, hone⟩
  obtain rfl := Set.mem_singleton_iff.1 hz
  refine lt_of_le_of_ne (hpos z rfl) fun hfw => hx ?_
  rw [← hfw, zero_smul, add_zero] at hvec3
  rw [← hfw, add_zero] at hone3
  refine (collinear3_iff_smul h01.symm).2 ⟨f v1, ?_⟩
  have h2 : (f v0 + f v1 - 1) • v0 = 0 := by rw [hone3, sub_self, zero_smul]
  linear_combination (norm := module) hvec3 + h2

theorem pa18_azim_zero_affGe {v0 v1 w x : V3} (hw : ¬Collinear3 v0 v1 w) :
    azim v0 v1 w x = 0 ↔ x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  by_cases hcolx : Collinear3 v0 v1 x
  · exact ⟨fun _ => pa18_collinear3_line_affGe hcolx hw, fun _ => by simp [azim, hcolx]⟩
  · constructor
    · intro h0
      obtain ⟨f, hf, hvec, hpos, hone⟩ := (azim_eq_zero_iff_alt hw hcolx).1 h0
      exact ⟨f, hf, hvec, fun z hz => (hpos z hz).le, hone⟩
    · intro hmem
      exact (azim_eq_zero_iff_alt hw hcolx).2 (pa18_affGe_affGt_of_ncol hw hcolx hmem)

/-! ## `YSSKQOY.hl`: general, complex, cardinality, and arclength lemmas -/

/-- HOL `selectd_cases` (YSSKQOY.hl:42-53). -/
theorem selectd_cases {α : Type*} [Nonempty α] (P : α → Prop) (d : α) :
    P (selectd P d) ∨ selectd P d = d := by
  by_cases h : ∃ r, P r
  · exact Or.inl (by simp only [selectd, h, ite_true]; exact Classical.epsilon_spec h)
  · exact Or.inr (by simp [selectd, h])

/-- HOL `selectd_exists` (YSSKQOY.hl:55-63). -/
theorem selectd_exists {α : Type*} [Nonempty α] {P : α → Prop} {d : α}
    (h : ∃ r, P r) : P (selectd P d) := by
  simp only [selectd, h, ite_true]; exact Classical.epsilon_spec h

/-- HOL `DOT_COMPLEX` (YSSKQOY.hl:66-72). -/
theorem DOT_COMPLEX (x y x' y' : ℝ) :
    complexDot (x + y * Complex.I) (x' + y' * Complex.I) = x * x' + y * y' := by
  simp [complexDot]

/-- HOL `DOT_RE` (YSSKQOY.hl:74-81). -/
theorem DOT_RE (z1 z2 : ℂ) : complexDot z1 z2 = (z1 * conj z2).re := by
  simp only [complexDot, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- HOL `ARG_0_DIV` (YSSKQOY.hl:99-105). -/
theorem ARG_0_DIV (u v : ℂ) : u / v = 0 ↔ u = 0 ∨ v = 0 := div_eq_zero_iff

/-- HOL `RE_CEXP_CX` (YSSKQOY.hl:198-204). -/
theorem RE_CEXP_CX (x : ℝ) : (Complex.exp (Complex.I * x)).re = Real.cos x := by
  rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re x

/-- HOL `ARG_CNJ` (YSSKQOY.hl:83-97). -/
theorem ARG_CNJ (z w : ℂ) (hw : w ≠ 0) :
    Complex.arg (z / w) = Complex.arg (z * conj w) := by
  have hr : (0 : ℝ) < ‖w‖ ^ 2 := by positivity
  have hwinv : (w⁻¹ : ℂ) = (((‖w‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * conj w := by
    refine mul_left_cancel₀ hw ?_
    rw [mul_inv_cancel₀ hw, mul_comm (((‖w‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ), ← mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hr.ne', Complex.ofReal_one]
  rw [div_eq_mul_inv, hwinv, mul_left_comm, Complex.arg_ofReal_mul (inv_pos.2 hr)]

/-- HOL `RE_NORM_1` (YSSKQOY.hl:216-224). -/
theorem RE_NORM_1 (z : ℂ) (h : ‖z‖ = 1) : z.re = Real.cos (Complex.arg z) := by
  have hz : z ≠ 0 := fun hc => by simp [hc] at h
  have := Complex.cos_arg hz
  rw [h, div_one] at this; exact this.symm

/-- HOL `COS_ARG_VECTOR_ANGLE` (YSSKQOY.hl:226-261). -/
theorem COS_ARG_VECTOR_ANGLE (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.cos (Complex.arg (u / v)) =
      Real.cos (Real.arccos (complexDot u v / (‖u‖ * ‖v‖))) := by
  have huv : u / v ≠ 0 := div_ne_zero hu hv
  have hcs : |complexDot u v| ≤ ‖u‖ * ‖v‖ := by
    rw [DOT_RE]
    exact (Complex.abs_re_le_norm _).trans ((norm_mul_le _ _).trans (by rw [Complex.norm_conj]))
  have hpos : 0 < ‖u‖ * ‖v‖ := by positivity
  have hdiv : |complexDot u v / (‖u‖ * ‖v‖)| ≤ 1 := by
    rwa [abs_div, abs_of_pos hpos, div_le_one hpos]
  have hbound := abs_le.1 hdiv
  rw [Complex.cos_arg huv, norm_div, Complex.div_re, Complex.normSq_eq_norm_sq,
    Real.cos_arccos hbound.1 hbound.2]
  have hu' : ‖u‖ ≠ 0 := (norm_pos_iff.mpr hu).ne'
  have hv' : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
  simp only [complexDot]; field_simp

/-- HOL `norm_normalize` (YSSKQOY.hl:189-196). -/
theorem norm_normalize (v : V3) (h : v ≠ 0) : ‖normalize v‖ = 1 := by
  simp [normalize, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- HOL `CARD_UNION_EQ` (YSSKQOY.hl:107-110). -/
theorem CARD_UNION_EQ {α : Type*} {s t u : Set α} (hu : u.Finite)
    (hst : s ∩ t = ∅) (huni : s ∪ t = u) :
    Nat.card s + Nat.card t = Nat.card u := by
  have hs : s.Finite := hu.subset (huni ▸ subset_union_left)
  have ht : t.Finite := hu.subset (huni ▸ subset_union_right)
  rw [_root_.Nat.card_coe_set_eq, _root_.Nat.card_coe_set_eq, _root_.Nat.card_coe_set_eq, ← huni]
  exact (Set.ncard_union_eq (Set.disjoint_iff_inter_eq_empty.mpr hst) hs ht).symm

/-- HOL `INJ_SURJ` (YSSKQOY.hl:112-155). -/
theorem INJ_SURJ {α β : Type*} {a : Set α} {b : Set β} {f : α → β}
    (ha : a.Finite) (hb : b.Finite) (hcard : Nat.card a = Nat.card b)
    (hi : Set.InjOn f a) (hmem : ∀ x ∈ a, f x ∈ b) :
    ∀ y ∈ b, ∃ x, x ∈ a ∧ f x = y := by
  have him : (f '' a).Finite := ha.image f
  have hcardimg : (f '' a).ncard = a.ncard := by
    have he := hi.encard_image
    rw [← him.cast_ncard_eq, ← ha.cast_ncard_eq] at he; simpa using he
  have himsub : f '' a ⊆ b := fun _ ⟨x, hx, hfx⟩ => hfx ▸ hmem x hx
  have heq : f '' a = b := Set.eq_of_subset_of_ncard_le himsub
    (by rw [hcardimg, ← _root_.Nat.card_coe_set_eq, ← _root_.Nat.card_coe_set_eq, hcard]) hb
  intro y hy; exact (Set.mem_image f a y).1 (heq.symm ▸ hy)

/-- HOL `INJ_IFF_SURJ` (YSSKQOY.hl:157-185). -/
theorem INJ_IFF_SURJ {α β : Type*} {a : Set α} {b : Set β} {f : α → β}
    (ha : a.Finite) (hb : b.Finite) (hcard : Nat.card a = Nat.card b)
    (hmem : ∀ x ∈ a, f x ∈ b) :
    Set.InjOn f a ↔ ∀ y ∈ b, ∃ x, x ∈ a ∧ f x = y := by
  refine ⟨fun hi => INJ_SURJ ha hb hcard hi hmem, fun hsurj => ?_⟩
  have himg : f '' a = b := Set.Subset.antisymm (fun _ ⟨x, hx, hfx⟩ => hfx ▸ hmem x hx)
    (fun y hy => hsurj y hy)
  exact Set.injOn_of_ncard_image_eq (himg.symm ▸ hcard.symm) ha

/-- HOL `TRI_UPS_X_STRICT_POS` (YSSKQOY.hl:340-346). -/
theorem TRI_UPS_X_STRICT_POS (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < c + a) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have _ := hb; have _ := hc
  rw [show upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) by simp [upsX]; ring]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

/-- HOL `ups_x_pos` (YSSKQOY.hl:348-357). -/
theorem ups_x_pos (a b : ℝ) (h1 : 2 ≤ a) (h2 : a ≤ 2.52) (h3 : 2 ≤ b)
    (h4 : b ≤ 2.52) : 0 < upsX (a ^ 2) (b ^ 2) 4 := by
  rw [sq a, sq b, show (4 : ℝ) = 2 * 2 from by norm_num]
  exact TRI_UPS_X_STRICT_POS a b 2 (by linarith) (by linarith) (by norm_num)
    (by linarith) (by linarith) (by linarith)

/-- HOL `SEC_DOT` (YSSKQOY.hl:263-285). -/
theorem SEC_DOT (u v : V3) (r ψ : ℝ) (hr : 0 < r) (hψ1 : 0 ≤ ψ)
    (hψ2 : ψ < Real.pi / 2) (hv : ‖v‖ = r / Real.cos ψ) (hu : ‖u‖ = r)
    (hcos : Real.cos (vectorAngle u v) = Real.cos ψ) :
    u ⬝ᵥ (v - u) = 0 := by
  have hcosψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ2⟩
  have hu0 : u ≠ 0 := fun hc => hr.ne' (by rw [hc, norm_zero] at hu; exact hu.symm)
  have hv0 : v ≠ 0 := fun hc => (div_pos hr hcosψ).ne' (by rw [hc, norm_zero] at hv; exact hv.symm)
  have hcs : |(u ⬝ᵥ v : ℝ)| ≤ ‖u‖ * ‖v‖ := by
    simpa [Kepler.Geom.inner_eq_dot] using abs_real_inner_le_norm (x := u) (y := v)
  have hpos : 0 < ‖u‖ * ‖v‖ := by positivity
  have hdiv : |(u ⬝ᵥ v) / (‖u‖ * ‖v‖)| ≤ 1 := by rwa [abs_div, abs_of_pos hpos, div_le_one hpos]
  have hbound := abs_le.1 hdiv
  have h1 : (u ⬝ᵥ v) / (‖u‖ * ‖v‖) = Real.cos ψ := by
    rw [← Real.cos_arccos hbound.1 hbound.2, ← hcos]
    simp [vectorAngle, hu0, hv0]
  rw [hu, hv] at h1
  have hden : r * (r / Real.cos ψ) ≠ 0 := mul_ne_zero hr.ne' (div_ne_zero hr.ne' hcosψ.ne')
  have hkey : (u ⬝ᵥ v : ℝ) = r ^ 2 := by
    have := (div_eq_iff hden).mp h1
    rw [this]; field_simp
  rw [dotProduct_sub, hkey, ← Kepler.Geom.norm_sq_eq_dot, hu, sub_self]

/-- HOL `Arc_properties.arc_sym`. -/
theorem arc_sym (a b c : ℝ) : arcLength a b c = arcLength b a c := by
  have hu : upsX (a * a) (b * b) (c * c) = upsX (b * b) (a * a) (c * c) := by simp [upsX]; ring
  have hy : c * c - a * a - b * b = c * c - b * b - a * a := by ring
  rw [arcLength, arcLength, hu, hy]

/-- HOL `arclength2` (YSSKQOY.hl:297-313). -/
theorem arclength2 {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ h0) :
    arcLength 2 (2 * h) 2 = Real.arccos (h / 2) := by
  have h126 : h ≤ 1.26 := h2
  have hp : (0 : ℝ) < 4 - h * h := by nlinarith
  have hx : Real.sqrt (upsX (2 * 2) ((2 * h) * (2 * h)) (2 * 2)) =
      4 * h * Real.sqrt (4 - h * h) := by
    rw [show upsX (2 * 2) ((2 * h) * (2 * h)) (2 * 2) = (4 * h) ^ 2 * (4 - h * h) by
        simp [upsX]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hyx : |2 * 2 - 2 * 2 - (2 * h) * (2 * h)| < 4 * h * Real.sqrt (4 - h * h) := by
    rw [abs_of_neg (by nlinarith)]
    have hsqrt : h < Real.sqrt (4 - h * h) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    nlinarith
  have htsqrt : Real.sqrt (1 + (h / Real.sqrt (4 - h * h)) ^ 2) = 2 / Real.sqrt (4 - h * h) := by
    rw [div_pow, Real.sq_sqrt hp.le, one_add_div hp.ne',
      show 4 - h * h + h ^ 2 = 4 by ring, Real.sqrt_div (by norm_num)]
    norm_num
  have hatn : atn2 (Real.sqrt (upsX (2 * 2) ((2 * h) * (2 * h)) (2 * 2)))
      (2 * 2 - 2 * 2 - (2 * h) * (2 * h)) = Real.arctan (-(h / Real.sqrt (4 - h * h))) := by
    rw [atn2, hx]; simp only [hyx, ite_true]
    congr 1; field_simp; ring
  rw [arcLength, hatn, Real.arctan_neg, Real.arctan_eq_arcsin, htsqrt, div_div_div_comm,
    div_self ((Real.sqrt_ne_zero hp.le).2 hp.ne'), div_one, Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- HOL `yssk_reduction` (YSSKQOY.hl:316-338). -/
theorem yssk_reduction
    (hmono : ∀ a1 a2 b1 b2 : ℝ, 2 ≤ a1 → a1 ≤ a2 → a2 ≤ 2 * h0 →
      2 ≤ b1 → b1 ≤ b2 → b2 ≤ 2 * h0 →
      0 ≤ arcLength a2 b2 2 - arcLength a1 b2 2 - arcLength a2 b1 2 +
        arcLength a1 b1 2)
    {h h' : ℝ} (hh1 : 1 ≤ h) (hh2 : h ≤ h0) (hh1' : 1 ≤ h') (hh2' : h' ≤ h0) :
    Real.arccos (h / 2) + Real.arccos (h' / 2) - Real.pi / 3 ≤
      arcLength (2 * h) (2 * h') 2 := by
  have hstep := hmono 2 (2 * h) 2 (2 * h') le_rfl (by linarith) (by linarith)
    le_rfl (by linarith) (by linarith)
  have e4 : arcLength 2 2 2 = Real.pi / 3 := by
    have h1' : arcLength 2 (2 * 1) 2 = Real.arccos (1 / 2) := arclength2 le_rfl (by norm_num [h0])
    rw [mul_one] at h1'
    rw [h1', Real.arccos_eq_pi_div_two_sub_arcsin, ← Real.sin_pi_div_six, Real.arcsin_sin] <;>
      linarith [Real.pi_pos]
  rw [arclength2 hh1' hh2', arc_sym (2 * h) 2 2, arclength2 hh1 hh2, e4] at hstep
  linarith

/-! ## Planar geometry, `reEqvl`, and affine dimension -/

/-- HOL `plane` (collect_geom.hl:217-218). -/
def Plane (x : Set V3) : Prop :=
  ∃ u v w : V3, ¬Collinear3 u v w ∧ x = affineSpan ℝ {u, v, w}

/-- HOL `coplanar_alt` (collect_geom.hl:222). -/
def CoplanarAlt (S : Set V3) : Prop := ∃ x : Set V3, Plane x ∧ S ⊆ x

private theorem pa18_exists_notMem_span_single (d : V3) :
    ∃ e : V3, e ∉ Submodule.span ℝ ({d} : Set V3) := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({d} : Set V3)) ≤ 1 :=
    (finrank_span_le_card (R := ℝ) (M := V3) (s := ({d} : Set V3))).trans (by simp)
  refine SetLike.exists_notMem_of_ne_top _ fun htop => ?_
  have h3 : Module.finrank ℝ (⊤ : Submodule ℝ V3) = 3 := by
    rw [finrank_top]; exact finrank_euclideanSpace_fin
  rw [htop] at h1; omega

/-- HOL `coplanar_eq_coplanar_alt` (leaf_cell.hl:23-27). -/
theorem coplanar_eq_coplanar_alt {s : Set V3} : Coplanar s ↔ CoplanarAlt s := by
  refine ⟨?_, fun ⟨_, ⟨u, v, w, _, rfl⟩, hsub⟩ => ⟨u, v, w, hsub⟩⟩
  rintro ⟨u, v, w, hsub⟩
  by_cases hnc : Collinear3 u v w
  · obtain ⟨p₀, d, hd⟩ := (collinear_iff_exists_forall_eq_smul_vadd ({u, v, w} : Set V3)).mp hnc
    have mk_plane : ∀ {a b : V3}, a ≠ 0 → b ∉ Submodule.span ℝ ({a} : Set V3) →
        ¬Collinear3 p₀ (p₀ + a) (p₀ + b) := fun {a b} ha hb hcol => by
      obtain ⟨c₀, hc₀⟩ := (collinear3_iff_smul (show p₀ + a ≠ p₀ by simpa using ha)).mp hcol
      exact hb (Submodule.mem_span_singleton.2 ⟨c₀, by simpa using hc₀.symm⟩)
    rcases eq_or_ne d 0 with rfl | hdne
    · obtain ⟨e, he⟩ := pa18_exists_notMem_span_single (0 : V3)
      have he0 : e ≠ 0 := fun h0 => he (by rw [h0]; exact Submodule.zero_mem _)
      obtain ⟨f, hf⟩ := pa18_exists_notMem_span_single e
      refine ⟨affineSpan ℝ ({p₀, p₀ + e, p₀ + f} : Set V3),
        ⟨p₀, p₀ + e, p₀ + f, mk_plane he0 hf, rfl⟩, hsub.trans ?_⟩
      refine affineSpan_mono ℝ fun q hq => ?_
      obtain ⟨c, hc⟩ := hd q hq; simp [hc]
    · obtain ⟨e, he⟩ := pa18_exists_notMem_span_single d
      refine ⟨affineSpan ℝ ({p₀, p₀ + d, p₀ + e} : Set V3),
        ⟨p₀, p₀ + d, p₀ + e, mk_plane hdne he, rfl⟩, hsub.trans ?_⟩
      have hpair : affineSpan ℝ ({p₀, p₀ + d} : Set V3) ≤
          affineSpan ℝ ({p₀, p₀ + d, p₀ + e} : Set V3) :=
        affineSpan_mono ℝ (by intro x hx; rcases hx with rfl | rfl <;> simp)
      refine affineSpan_le_of_subset_coe fun q hq => hpair ?_
      obtain ⟨c, hc⟩ := hd q hq
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.2
        ⟨c, by simp [hc, AffineMap.lineMap_apply]⟩
  · exact ⟨affineSpan ℝ ({u, v, w} : Set V3), ⟨u, v, w, hnc, rfl⟩, hsub⟩

/-- HOL `RE_EQVL_IMP_SYM` (leaf_cell.hl:28-41). -/
theorem RE_EQVL_IMP_SYM {a b : ℝ} (h : reEqvl a b) : reEqvl b a := by
  obtain ⟨t, ht, hab⟩ := h
  exact ⟨t⁻¹, inv_pos.2 ht, by rw [hab]; field_simp⟩

/-- HOL `RE_EQVL_SYM` (leaf_cell.hl:42-49). -/
theorem RE_EQVL_SYM (a b : ℝ) : reEqvl a b ↔ reEqvl b a := ⟨RE_EQVL_IMP_SYM, RE_EQVL_IMP_SYM⟩

/-- HOL `RE_EQVL_SCALE1` (leaf_cell.hl:50-71). -/
theorem RE_EQVL_SCALE1 (a b t : ℝ) (ht : 0 < t) :
    reEqvl (t * a) b ↔ reEqvl a b :=
  ⟨fun ⟨s, hs, hsa⟩ => ⟨s / t, div_pos hs ht, by
      rw [div_mul_eq_mul_div, eq_div_iff ht.ne', mul_comm]; exact hsa⟩,
   fun ⟨u, hu, hua⟩ => ⟨t * u, mul_pos ht hu, by rw [hua]; ring⟩⟩

/-- HOL `RE_EQVL_SCALE2` (leaf_cell.hl:72-79). -/
theorem RE_EQVL_SCALE2 (a b t : ℝ) (ht : 0 < t) :
    reEqvl a (t * b) ↔ reEqvl a b :=
  ⟨fun ⟨s, hs, hsa⟩ => ⟨s * t, mul_pos hs ht, by rw [hsa]; ring⟩,
   fun ⟨u, hu, hua⟩ => ⟨u / t, div_pos hu ht, by rw [hua]; field_simp⟩⟩

/-- HOL `RE_EQVL_REFL` (leaf_cell.hl:80-90). -/
theorem RE_EQVL_REFL (a : ℝ) : reEqvl a a := ⟨1, one_pos, by ring⟩

/-- HOL `AFF_DIM_3` (leaf_cell.hl:209-226). -/
theorem AFF_DIM_3 (a b c : V3) : affDim {a, b, c} ≤ 2 := by
  rw [affDim]; split; · norm_num
  have hsub : vectorSpan ℝ {a, b, c} ≤ Submodule.span ℝ ({a - b, a - c} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_left (k := ℝ) (Set.mem_insert a _), Submodule.span_le]
    rintro _ ⟨x, rfl | rfl | rfl, rfl⟩
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hcard : Module.finrank ℝ (Submodule.span ℝ ({a - b, a - c} : Set V3)) ≤ 2 := by
    refine (finrank_span_le_card (R := ℝ) (M := V3) (s := ({a - b, a - c} : Set V3))).trans ?_
    have h1 := Set.ncard_insert_le (a - b) ({a - c} : Set V3)
    rw [Set.ncard_singleton, Set.ncard_eq_toFinset_card'] at h1
    omega
  have := (Submodule.finrank_mono hsub).trans hcard
  omega

/-- HOL `COPLANAR_IMP_AFF_DIM` (leaf_cell.hl:209-226). -/
theorem COPLANAR_IMP_AFF_DIM {s : Set V3} (h : Coplanar s) : affDim s ≤ 2 := by
  obtain ⟨u, v, w, hsub⟩ := h
  by_cases hse : s = ∅
  · rw [hse, affDim_empty]; norm_num
  · have hmono := affDim_mono hsub (Set.ne_empty_iff_nonempty.1 hse)
    have hspanne : (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) ≠ ∅ :=
      Set.ne_empty_iff_nonempty.2 ⟨u, subset_affineSpan ℝ _ (by simp)⟩
    have hspaneq : affDim (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) = affDim {u, v, w} := by
      simp only [affDim, hspanne, ite_false, show ({u, v, w} : Set V3) ≠ ∅ by simp]
      rw [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
    exact (hmono.trans hspaneq.le).trans (AFF_DIM_3 u v w)

/-- HOL `NOT_COLLINEAR_AFF_DIM2` (leaf_cell.hl:3913-3926). -/
theorem NOT_COLLINEAR_AFF_DIM2 (a b c : V3) (h : ¬Collinear3 a b c) :
    affDim {a, b, c} = 2 := by
  have hle := AFF_DIM_3 a b c
  have hgt : 1 < Module.finrank ℝ (vectorSpan ℝ {a, b, c}) := by
    by_contra h1; exact h ((collinear_iff_finrank_le_one (s := {a, b, c})).2 (by omega))
  simp [affDim] at hle ⊢; omega

/-- Inserting a point outside the affine span raises the affine dimension by one. -/
theorem pa18_affDim_insert (S : Set V3) (y : V3) (hne : S.Nonempty)
    (hy : y ∉ (affineSpan ℝ S : Set V3)) :
    affDim (insert y S) = affDim S + 1 := by
  obtain ⟨y0, hy0⟩ := hne
  set D := vectorSpan ℝ S
  have mD : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ D := fun a ha b hb =>
    Submodule.subset_span (Set.mem_vsub.2 ⟨a, ha, b, hb, rfl⟩)
  have hvec : vectorSpan ℝ (insert y S) = D ⊔ Submodule.span ℝ {y - y0} := by
    have hgen : y - y0 ∈ vectorSpan ℝ (insert y S) :=
      Submodule.subset_span (Set.mem_vsub.2 ⟨y, Set.mem_insert _ _, y0, Set.mem_insert_of_mem _ hy0, rfl⟩)
    refine le_antisymm ?_ (sup_le (vectorSpan_mono ℝ (Set.subset_insert y S))
      (Submodule.span_singleton_le_iff_mem _ _ |>.2 hgen))
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, rfl | hx, x', rfl | hx', rfl⟩
    · simp
    · change x - x' ∈ D ⊔ Submodule.span ℝ {x - y0}
      rw [show x - x' = (x - y0) - (x' - y0) by abel]
      exact sub_mem (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left (mD x' hx' y0 hy0))
    · change x - x' ∈ D ⊔ Submodule.span ℝ {x' - y0}
      rw [show x - x' = (x - y0) - (x' - y0) by abel]
      exact sub_mem (Submodule.mem_sup_left (mD x hx y0 hy0))
        (Submodule.mem_sup_right (Submodule.subset_span rfl))
    · exact Submodule.mem_sup_left (mD x hx x' hx')
  have hvD : y - y0 ∉ D := fun h => hy <| by
    have hmem : (y - y0) +ᵥ y0 ∈ (affineSpan ℝ S : Set V3) :=
      AffineSubspace.vadd_mem_of_mem_direction (by rw [direction_affineSpan]; exact h)
        (subset_affineSpan ℝ S hy0)
    rwa [vadd_eq_add, sub_add_cancel] at hmem
  have hinf : D ⊓ Submodule.span ℝ {y - y0} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w ⟨hwD, hwS⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hwS
    by_cases hs : s = 0
    · simp [hs]
    · exfalso; apply hvD
      simpa [smul_smul, inv_mul_cancel₀ hs] using Submodule.smul_mem D s⁻¹ hwD
  have hfr : Module.finrank ℝ (vectorSpan ℝ (insert y S)) = Module.finrank ℝ (vectorSpan ℝ S) + 1 := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span ℝ {y - y0})
    have hne0 : y - y0 ≠ 0 := fun h0 => hvD (by rw [h0]; exact Submodule.zero_mem D)
    rw [hinf, finrank_bot, finrank_span_singleton hne0] at h2
    rw [hvec]; dsimp only [D] at h2; omega
  simp only [affDim, show insert y S ≠ ∅ by simp, Set.ne_empty_iff_nonempty.2 ⟨y0, hy0⟩,
    ite_false, hfr]; omega

/-- HOL `COPLANAR_INSERT` (leaf_cell.hl:227-240). -/
theorem COPLANAR_INSERT {s : Set V3} (p : V3) (h : affDim s = 2)
    (hc : Coplanar (insert p s)) : p ∈ affineSpan ℝ s := by
  by_contra hcon
  have hne : s.Nonempty := Set.ne_empty_iff_nonempty.1 fun h0 => by simp [h0, affDim_empty] at h
  have hle := COPLANAR_IMP_AFF_DIM hc
  rw [pa18_affDim_insert s p hne hcon, h] at hle
  norm_num at hle

/-- HOL `COPLANAR_UNION` (leaf_cell.hl:241-303). -/
theorem COPLANAR_UNION {P Q : Set V3} {a b : V3} (hP : P ≠ ∅) (hQ : Q ≠ ∅)
    (h1 : ∀ p ∈ P, ¬Collinear3 p a b) (h2 : ∀ q ∈ Q, ¬Collinear3 q a b)
    (h3 : ∀ p ∈ P, ∀ q ∈ Q, Coplanar ({p, q, a, b} : Set V3)) :
    Coplanar (P ∪ Q ∪ {a, b} : Set V3) := by
  obtain ⟨x, hxP⟩ := Set.ne_empty_iff_nonempty.1 hP
  obtain ⟨y, hyQ⟩ := Set.ne_empty_iff_nonempty.1 hQ
  have hdim := NOT_COLLINEAR_AFF_DIM2 x a b (h1 x hxP)
  have hdim' := NOT_COLLINEAR_AFF_DIM2 y a b (h2 y hyQ)
  have hyMem : y ∈ (affineSpan ℝ ({x, a, b} : Set V3) : Set V3) :=
    COPLANAR_INSERT y hdim (by
      rw [show ({y, x, a, b} : Set V3) = {x, y, a, b} from by ext; simp; tauto]
      exact h3 x hxP y hyQ)
  have hspanle : affineSpan ℝ ({y, a, b} : Set V3) ≤ affineSpan ℝ ({x, a, b} : Set V3) :=
    affineSpan_le_of_subset_coe fun w hw => by
      rcases hw with rfl | rfl | rfl
      · exact hyMem
      · exact subset_affineSpan ℝ _ (by simp)
      · exact subset_affineSpan ℝ _ (by simp)
  refine ⟨x, a, b, fun z hz => ?_⟩
  rcases hz with (hz | hz) | hz
  · exact hspanle (COPLANAR_INSERT z hdim' (h3 z hz y hyQ))
  · exact COPLANAR_INSERT z hdim (by
      rw [show ({z, x, a, b} : Set V3) = {x, z, a, b} from by ext; simp; tauto]
      exact h3 x hxP z hz)
  · exact subset_affineSpan ℝ _ (Set.mem_insert_of_mem x hz)

/-- HOL `CONNECTED_SEGMENT_NOT_COVERED` (leaf_cell.hl:304-327). -/
theorem CONNECTED_SEGMENT_NOT_COVERED {A B : Set V3} {a b : V3}
    (hA : IsOpen A) (hB : IsOpen B) (ha : a ∈ A) (hb : b ∈ B) (hd : A ∩ B = ∅) :
    ∃ x, x ∈ segment ℝ a b ∧ x ∉ A ∧ x ∉ B := by
  by_contra hcon
  push Not at hcon
  have hsub : segment ℝ a b ⊆ A ∪ B := fun y hy =>
    if hyA : y ∈ A then Or.inl hyA else Or.inr (hcon y hy hyA)
  obtain ⟨_, _, hxAB⟩ := (convex_segment a b).isPreconnected A B hA hB hsub
    ⟨a, left_mem_segment ℝ a b, ha⟩ ⟨b, right_mem_segment ℝ a b, hb⟩
  rw [hd] at hxAB; exact hxAB

/-- HOL `WEDGE_GE_NULL` (leaf_cell.hl:91-106). -/
theorem WEDGE_GE_NULL (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1)
    (h2 : ¬Collinear3 u0 u1 v2) (haz : azim u0 u1 v1 v2 = 0) :
    wedgeGe u0 u1 v1 v2 = affGe {u0, u1} {v1} := by
  have _ := h2
  ext z
  simp only [wedgeGe, haz, Set.mem_ofPred_eq, ← pa18_azim_zero_affGe h1]
  exact ⟨fun hz => le_antisymm hz.2 hz.1, fun h0 => ⟨azim_nonneg _ _ _ _, h0.le⟩⟩

/-- HOL `WEDGE_WEDGE_GE` (leaf_cell.hl:107-153). -/
theorem WEDGE_WEDGE_GE (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1)
    (h2 : ¬Collinear3 u0 u1 v2) :
    wedgeGe u0 u1 v1 v2 ⊆ wedge u0 u1 v1 v2 ∪ affGe {u0, u1} {v1} ∪
      affGe {u0, u1} {v2} := by
  intro z hz
  by_cases h0 : azim u0 u1 v1 z = 0
  · exact Or.inl (Or.inr ((pa18_azim_zero_affGe h1).1 h0))
  · by_cases hcol : Collinear3 u0 u1 z
    · exact absurd (by simp [azim, hcol] : azim u0 u1 v1 z = 0) h0
    · rcases lt_or_eq_of_le hz.2 with hlt | heq
      · exact Or.inl (Or.inl ⟨hcol, lt_of_le_of_ne (azim_nonneg _ _ _ _) (Ne.symm h0), hlt⟩)
      · obtain ⟨f, hf, hvec, hpos, hone⟩ := (azim_eq_azim_iff h1 h2 hcol).1 heq.symm
        exact Or.inr ⟨f, hf, hvec, fun w2 hw2 => (hpos w2 hw2).le, hone⟩

/-- HOL `GBEWYFX` (leaf_cell.hl:328-341). -/
theorem GBEWYFX {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) : ¬Collinear3 ul[0]! ul[1]! ul[2]! := by
  have _ := hs
  have hdim0 : affDim (setOfList ul) = 2 := MHFTTZN1 V ul 2 hp hl'.1
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ul = [a, b, c] := by
    have h3 := hl'.1.1
    rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp at h3
    · simp at h3
    · simp at h3
    · exact ⟨a, b, c, rfl⟩
    · simp at h3
  have hset : setOfList [a, b, c] = ({a, b, c} : Set V3) := by ext; simp [setOfList]
  rw [hset] at hdim0
  simp only [affDim, show ({a, b, c} : Set V3) ≠ ∅ by simp, ite_false] at hdim0
  intro hcol
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at hcol
  have h1 := (collinear_iff_finrank_le_one (s := ({a, b, c} : Set V3))).1 hcol
  omega

private theorem pa18_affDim_zero_sing {S : Set V3} (h : affDim S = 0) :
    ∃ a : V3, S = {a} := by
  have hne : S ≠ ∅ := fun he => by simp [he, affDim_empty] at h
  obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.1 hne
  have hfr : Module.finrank ℝ (vectorSpan ℝ S) = 0 := by
    simp only [affDim, hne, ite_false] at h; omega
  have hbot : vectorSpan ℝ S = ⊥ := Submodule.finrank_eq_zero.mp hfr
  refine ⟨a, Set.ext fun b => ⟨fun hb => ?_, fun hb => hb.symm ▸ ha⟩⟩
  have hdir : b - a ∈ vectorSpan ℝ S := Submodule.subset_span (Set.mem_vsub.2 ⟨b, hb, a, ha, rfl⟩)
  rw [hbot, Submodule.mem_bot] at hdir
  exact sub_eq_zero.mp hdir

private theorem pa18_facet_segment {a b : V3} (hne : a ≠ b) {f : Set V3}
    (hf : FacetOf f (segment ℝ a b)) : f = {a} ∨ f = {b} := by
  have hfdim : affDim f = 0 := by
    have := hf.2.2; rw [(affDim_segment a b).2 hne] at this; omega
  obtain ⟨x, rfl⟩ := pa18_affDim_zero_sing hfdim
  rcases (EXTREME_POINT_OF_SEGMENT a b x).1 (faceOf_sing.1 hf.1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- HOL `YBZFUPO` (leaf_cell.hl:360-423). -/
theorem YBZFUPO {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) :
    ∃ p1 p2 : V3, voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3) ∧ p1 ≠ p2 ∧
      ∀ f, FacetOf f (voronoiList V ul) → f = {p1} ∨ f = {p2} := by
  have hdim : affDim (voronoiList V ul) = 1 := by
    have := AFF_DIM_VORONOI_LIST V ul 2 hl'.1; omega
  obtain ⟨F, hFfin, hFconv⟩ := POLYTOPE_VORONOI_LIST_BARV V ul 2 hp hs hl'.1
  have hface := FaceOf.refl (CONVEX_VORONOI_LIST V ul)
  obtain ⟨a, b, hab⟩ := EXPAND_EDGE_POLYTOPE ⟨F, hFfin, hFconv.symm⟩
    ⟨hface.1, hface.2.1, hface.2.2⟩ (by simpa only [affDim_p7, affDim] using hdim)
  have hne : a ≠ b := fun heq => by
    subst heq; rw [hab, segment_same, affDim_singleton] at hdim; norm_num at hdim
  exact ⟨a, b, hab.trans (convexHull_pair a b).symm, hne, fun f hf =>
    pa18_facet_segment hne (hab ▸ hf)⟩

end

end Kepler.Text
