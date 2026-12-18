module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Fan.Polytope
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Rogers Simplices: Projection Angles and Nearest-Neighbor Gap (`Rogers.hl`, Part 1)
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

private theorem pi2_lt_iff_cos_neg {a : ℝ} (h0 : 0 ≤ a) (hp : a ≤ Real.pi) :
    Real.pi / 2 < a ↔ Real.cos a < 0 := by
  constructor
  · intro h
    simpa [Real.cos_pi_div_two] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hp h
  · intro h; by_contra hc
    have h2 := Real.strictAntiOn_cos.antitoneOn ⟨h0, hp⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith : a ≤ Real.pi / 2)
    rw [Real.cos_pi_div_two] at h2; linarith

private theorem dot_self_ne_zero {n : V3} (hn : n ≠ 0) : n ⬝ᵥ n ≠ 0 := fun h0 =>
  hn (norm_eq_zero.mp (sq_eq_zero_iff.mp ((norm_sq_eq_dot n).trans h0)))

private theorem vec_pi2_iff_inner_neg (x y : V3) :
    Real.pi / 2 < InnerProductGeometry.angle x y ↔ inner ℝ x y < 0 := by
  rw [pi2_lt_iff_cos_neg (InnerProductGeometry.angle_nonneg x y) (InnerProductGeometry.angle_le_pi x y),
    InnerProductGeometry.cos_angle]
  by_cases hnorm : ‖x‖ * ‖y‖ = 0
  · rw [hnorm, div_zero]
    rcases mul_eq_zero.mp hnorm with hx | hy
    · simp [norm_eq_zero.mp hx]
    · simp [norm_eq_zero.mp hy]
  · have hpos : 0 < ‖x‖ * ‖y‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hnorm)
    exact div_neg_iff.trans (by simp [hpos, not_lt_of_gt hpos])

private theorem arcV_eq_angle (u v w : V3) : arcV u v w = EuclideanGeometry.angle v u w := by
  rw [arcV, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle,
    inner_eq_dot, ← dist_eq_norm, ← dist_eq_norm]
  simp only [WithLp.ofLp_sub]

theorem DIHV_GT_PI2 (v w x y : V3) :
    Real.pi / 2 < dihV v w x y ↔ Real.cos (dihV v w x y) < 0 :=
  pi2_lt_iff_cos_neg (Real.arccos_nonneg _) (Real.arccos_le_pi _)

private theorem ncol_of_azim_pos {p z w : V3} (h : 0 < azim 0 p z w) :
    ¬ Collinear3 0 p z ∧ ¬ Collinear3 0 p w :=
  ⟨fun hc => by simp [azim, hc] at h, fun hc => by simp [azim, hc] at h⟩

private theorem azim_exp_comp {p a b c : V3} (hp : p ≠ 0)
    (ha : ¬ Collinear3 0 p a) (hb : ¬ Collinear3 0 p b) (hc : ¬ Collinear3 0 p c) :
    Complex.exp (((azim 0 p a b + azim 0 p b c : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((azim 0 p a c : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (p - 0) (sub_ne_zero.mpr hp)
  have hax : (p - 0 : V3) = dist p 0 • f3 := dist_eq_norm p 0 ▸ halign
  obtain ⟨ψ₁, r₁, s₁, hr₁, hs₁, hz₁, hzz₁⟩ := azim_frame_spec ha hb hon hax hp
  obtain ⟨ψ₂, r₂, s₂, hr₂, hs₂, hz₂, hzz₂⟩ := azim_frame_spec hb hc hon hax hp
  obtain ⟨ψ₃, r₃, s₃, hr₃, hs₃, hz₃, hzz₃⟩ := azim_frame_spec ha hc hon hax hp
  have hA := exp_pos_mul_eq hr₁ hr₃ (hz₁.symm.trans hz₃)
  have hB := exp_pos_mul_eq hs₁ hr₂ (hzz₁.symm.trans hz₂)
  have hC := exp_pos_mul_eq hs₂ hs₃ (hzz₂.symm.trans hzz₃)
  rw [exp_add_I] at hB; rw [exp_add_I, exp_add_I] at hC
  refine mul_left_cancel₀ (Complex.exp_ne_zero (((ψ₃ : ℝ) : ℂ) * Complex.I)) ?_
  rw [exp_add_I, ← mul_assoc, ← hA, hB, hC, hA]

private theorem theta_comp {p e₀ a c : V3} (hp : p ≠ 0)
    (he : ¬ Collinear3 0 p e₀) (ha : ¬ Collinear3 0 p a) (hc : ¬ Collinear3 0 p c) :
    azim 0 p a c = azim 0 p e₀ c - azim 0 p e₀ a ∨
      azim 0 p a c = azim 0 p e₀ c - azim 0 p e₀ a + 2 * Real.pi := by
  have hcomp := azim_exp_comp hp he ha hc
  have h3 : Complex.exp (((azim 0 p a c : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((azim 0 p e₀ c - azim 0 p e₀ a : ℝ) : ℂ)) * Complex.I) := by
    refine mul_left_cancel₀ (Complex.exp_ne_zero (((azim 0 p e₀ a : ℝ) : ℂ) * Complex.I)) ?_
    rw [← exp_add_I, ← exp_add_I, hcomp]; congr 2; push_cast; ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h3
  have hkR : azim 0 p a c = azim 0 p e₀ c - azim 0 p e₀ a + (k : ℝ) * (2 * Real.pi) := by
    have h2 : ((azim 0 p a c : ℝ) : ℂ) * Complex.I =
        (((azim 0 p e₀ c - azim 0 p e₀ a + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
      rw [hk]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have := azim_nonneg 0 p a c; have := azim_lt_two_pi 0 p a c
  have := azim_nonneg 0 p e₀ c; have := azim_lt_two_pi 0 p e₀ c
  have := azim_nonneg 0 p e₀ a; have := azim_lt_two_pi 0 p e₀ a
  rcases Int.lt_trichotomy k 0 with hk0 | rfl | hkpos
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith
  · left; simpa using hkR
  · rcases eq_or_lt_of_le (by omega : (1 : ℤ) ≤ k) with rfl | hk2
    · right; simpa using hkR
    · have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
      nlinarith

theorem ANGLE_SUM_lemma (V : Set V3) (p : V3) (hfin : V.Finite)
    (hcard : 2 ≤ Nat.card V)
    (hazim : ∀ v w, v ∈ V → w ∈ V → v ≠ w → 0 < azim 0 p v w) :
    ∃ f : V3 → V3, (∀ x, x ∈ V → f x ∈ V ∧ x ≠ f x) ∧
      setSum V (fun x => azim 0 p x (f x)) = 2 * Real.pi := by
  classical
  set S := hfin.toFinset
  have : Fintype ↥V := hfin.fintype
  have h2le : 2 ≤ S.card := by
    have hcardF : Nat.card ↥V = S.card := by rw [Nat.card_eq_fintype_card]; exact hfin.card_toFinset.symm
    omega
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp h2le
  have hmem : ∀ x ∈ S, x ∈ V := fun _ hx => hfin.mem_toFinset.mp hx
  have hmem' : ∀ x ∈ V, x ∈ S := fun _ hx => hfin.mem_toFinset.mpr hx
  have hncol : ∀ z ∈ S, ¬ Collinear3 0 p z := fun z hz => by
    obtain ⟨w, hwS, hwz⟩ : ∃ w ∈ S, w ≠ z :=
      if haz : a₀ = z then ⟨b₀, hb₀, fun h => hab₀ (haz.trans h.symm)⟩ else ⟨a₀, ha₀, haz⟩
    exact (ncol_of_azim_pos (hazim z w (hmem z hz) (hmem w hwS) hwz.symm)).1
  have he₀ := hncol a₀ ha₀
  have hp : p ≠ 0 := fun h0 => he₀ (by
    change Collinear ℝ ({(0 : V3), p, a₀} : Set V3)
    rw [h0, show ({(0 : V3), 0, a₀} : Set V3) = {0, a₀} by ext q; simp]
    exact collinear_pair ℝ 0 a₀)
  set theta : V3 → ℝ := fun z => azim 0 p a₀ z
  have hinj : ∀ x ∈ S, ∀ y ∈ S, theta x = theta y → x = y := fun x hx y hy hθ => by_contra fun hne => by
    have := hazim x y (hmem x hx) (hmem y hy) hne; have := azim_lt_two_pi 0 p x y
    rcases theta_comp hp he₀ (hncol x hx) (hncol y hy) with h | h <;> linarith
  have himgne : (S.image theta).Nonempty := ⟨theta a₀, Finset.mem_image_of_mem _ ha₀⟩
  obtain ⟨xM, hxMS, hxMθ⟩ := Finset.mem_image.mp ((S.image theta).max'_mem himgne)
  obtain ⟨yM, hyMS, hyMθ⟩ := Finset.mem_image.mp ((S.image theta).min'_mem himgne)
  set tMax := (S.image theta).max' himgne
  set tMin := (S.image theta).min' himgne
  have hxMax : ∀ w ∈ S, theta w ≤ tMax := fun _ hw => Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)
  have hyMin : ∀ w ∈ S, tMin ≤ theta w := fun _ hw => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
  have hstrict : tMin < tMax := by
    have hθne : theta a₀ ≠ theta b₀ := fun h => hab₀ (hinj _ ha₀ _ hb₀ h)
    rcases lt_or_gt_of_ne hθne with h | h <;> linarith [hyMin a₀ ha₀, hxMax b₀ hb₀, hyMin b₀ hb₀, hxMax a₀ ha₀]
  set f : V3 → V3 := fun x =>
    if theta x = tMax then yM else
      Classical.epsilon (fun w => w ∈ S ∧ theta x < theta w ∧
        ∀ w₁ ∈ S, theta x < theta w₁ → theta w ≤ theta w₁)
  have hfmax : f xM = yM := by simp [f, hxMθ]
  have hfA : ∀ x ∈ S, theta x ≠ tMax →
      f x ∈ S ∧ theta x < theta (f x) ∧ ∀ w₁ ∈ S, theta x < theta w₁ → theta (f x) ≤ theta w₁ := by
    intro x hx hne
    simp only [f, hne, ↓reduceIte]
    have hUne : ((S.filter (theta x < theta ·)).image theta).Nonempty :=
      ⟨theta xM, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxMS,
        hxMθ.symm ▸ lt_of_le_of_ne (hxMax x hx) hne⟩)⟩
    obtain ⟨u, huU, huθ⟩ := Finset.mem_image.mp (((S.filter (theta x < theta ·)).image theta).min'_mem hUne)
    obtain ⟨huS, hxu⟩ := Finset.mem_filter.mp huU
    exact Classical.epsilon_spec (p := fun w => w ∈ S ∧ theta x < theta w ∧
      ∀ w₁ ∈ S, theta x < theta w₁ → theta w ≤ theta w₁) ⟨u, huS, hxu, fun w₁ hw₁ hlt =>
      huθ ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw₁, hlt⟩))⟩
  have hfmem : ∀ x ∈ S, f x ∈ S := fun x hx =>
    if h : theta x = tMax then by simp [f, h, hyMS] else (hfA x hx h).1
  have hfne : ∀ x ∈ S, x ≠ f x := fun x hx hcon => by
    by_cases hxm : x = xM
    · subst hxm; rw [hfmax] at hcon; exact hstrict.ne (by rw [← hyMθ, ← hcon, hxMθ])
    · have hlt := (hfA x hx fun hh => hxm (hinj _ hx _ hxMS (hh.trans hxMθ.symm))).2.1
      rw [← hcon] at hlt; exact lt_irrefl _ hlt
  refine ⟨f, fun x hx => ⟨hmem _ (hfmem x (hmem' x hx)), hfne x (hmem' x hx)⟩, ?_⟩
  simp only [setSum, hfin, ↓reduceDIte]
  rw [← Finset.sum_erase_add S (fun x => azim 0 p x (f x)) hxMS, hfmax]
  have hxne : ∀ x ∈ S.erase xM, theta x ≠ tMax := fun x hx hh =>
    (Finset.mem_erase.mp hx).1 (hinj _ (Finset.mem_erase.mp hx).2 _ hxMS (hh.trans hxMθ.symm))
  have hxAB : ∀ x ∈ S.erase xM, theta x < theta (f x) := fun x hx =>
    (hfA x (Finset.mem_erase.mp hx).2 (hxne x hx)).2.1
  have hinner : ∀ x ∈ S.erase xM, azim 0 p x (f x) = theta (f x) - theta x := fun x hx => by
    have hxS := (Finset.mem_erase.mp hx).2
    rcases theta_comp hp he₀ (hncol x hxS) (hncol (f x) (hfmem x hxS)) with h | h
    · exact h
    · linarith [azim_lt_two_pi 0 p x (f x), hxAB x hx]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  have hbij : (S.erase xM).sum (fun x => theta (f x)) = (S.erase yM).sum theta := by
    refine Finset.sum_bij (fun x _ => f x)
      (fun x hx => Finset.mem_erase.mpr ⟨fun heq => by
        have hxS := (Finset.mem_erase.mp hx).2
        have hlt := hxAB x hx; rw [heq, hyMθ] at hlt; linarith [hyMin x hxS],
        hfmem x (Finset.mem_erase.mp hx).2⟩)
      (fun x₁ h₁ x₂ h₂ heq => by_contra fun hne => by
        have hx₁ := (Finset.mem_erase.mp h₁).2; have hx₂ := (Finset.mem_erase.mp h₂).2
        rcases lt_trichotomy (theta x₁) (theta x₂) with h | h | h
        · have := (hfA x₁ hx₁ (hxne x₁ h₁)).2.2 x₂ hx₂ h; rw [heq] at this; linarith [hxAB x₂ h₂]
        · exact hne (hinj _ hx₁ _ hx₂ h)
        · have := (hfA x₂ hx₂ (hxne x₂ h₂)).2.2 x₁ hx₁ h; rw [← heq] at this; linarith [hxAB x₁ h₁])
      (fun y hy => by
        obtain ⟨hyNe, hyS⟩ := Finset.mem_erase.mp hy
        have hyθ : theta y ≠ tMin := fun hh => hyNe (hinj _ hyS _ hyMS (hh.trans hyMθ.symm))
        have hTne : ((S.filter (theta · < theta y)).image theta).Nonempty :=
          ⟨theta yM, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hyMS,
            hyMθ.symm ▸ lt_of_le_of_ne (hyMin y hyS) hyθ.symm⟩)⟩
        obtain ⟨x, hxT, hxθu⟩ := Finset.mem_image.mp (((S.filter (theta · < theta y)).image theta).max'_mem hTne)
        obtain ⟨hxS, hxy⟩ := Finset.mem_filter.mp hxT
        have hxMne : x ≠ xM := fun heq => by rw [heq, hxMθ] at hxy; linarith [hxMax y hyS]
        have hxtMax : theta x ≠ tMax := fun hh => hxMne (hinj _ hxS _ hxMS (hh.trans hxMθ.symm))
        have hle := (hfA x hxS hxtMax).2.2 y hyS hxy
        have heqθ : theta (f x) = theta y := le_antisymm hle (le_of_not_gt fun hlt => by
          have hmemF : f x ∈ S.filter (theta · < theta y) := Finset.mem_filter.mpr ⟨hfmem x hxS, hlt⟩
          have hmax := Finset.le_max' ((S.filter (theta · < theta y)).image theta) (theta (f x))
            (Finset.mem_image_of_mem _ hmemF)
          rw [← hxθu] at hmax; linarith [(hfA x hxS hxtMax).2.1])
        exact ⟨x, Finset.mem_erase.mpr ⟨hxMne, hxS⟩, hinj _ (hfmem x hxS) _ hyS heqθ⟩)
      (fun _ _ => rfl)
  have hwrap : azim 0 p xM yM = theta yM - theta xM + 2 * Real.pi := by
    rcases theta_comp hp he₀ (hncol xM hxMS) (hncol yM hyMS) with h | h
    · exfalso; have := azim_nonneg 0 p xM yM; change azim 0 p xM yM = theta yM - theta xM at h
      rw [hyMθ, hxMθ] at h; linarith
    · exact h
  have hA := Finset.sum_erase_add S theta hxMS
  have hB := Finset.sum_erase_add S theta hyMS
  rw [hbij, hwrap]; linarith

theorem ANGLE_SUM_BOUND (V : Set V3) (p : V3) (a : ℝ) (ha : 0 ≤ a)
    (hfin : V.Finite) (hcard : 2 ≤ Nat.card V)
    (hazim : ∀ v w, v ∈ V → w ∈ V → v ≠ w → a < azim 0 p v w) :
    a * (Nat.card V) < 2 * Real.pi := by
  obtain ⟨f, hf, hsum⟩ := ANGLE_SUM_lemma V p hfin hcard fun v w hv hw hne =>
    lt_of_le_of_lt ha (hazim v w hv hw hne)
  have : Fintype ↥V := hfin.fintype
  have hcardF : Nat.card V = hfin.toFinset.card := by rw [Nat.card_eq_fintype_card, hfin.card_toFinset]
  simp only [setSum, hfin, ↓reduceDIte] at hsum
  rw [← hsum, hcardF]
  calc a * (hfin.toFinset.card : ℝ) = ∑ _w ∈ hfin.toFinset, a := by simp [mul_comm]
    _ < ∑ w ∈ hfin.toFinset, azim 0 p w (f w) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun w hw => by
        have hwV : w ∈ V := hfin.mem_toFinset.mp hw
        exact hazim w (f w) hwV (hf w hwV).1 (hf w hwV).2

theorem DIHV_LE_AZIM (v w x y : V3) (h1 : ¬ Collinear3 v w x)
    (h2 : ¬ Collinear3 v w y) : dihV v w x y ≤ azim v w x y := by
  by_cases hge : Real.pi ≤ azim v w x y
  · rw [azim_dihv_compl h1 h2 hge]
    linarith [Real.arccos_le_pi (dihV v w x y), Real.pi_pos,
      show dihV v w x y ≤ Real.pi from Real.arccos_le_pi _]
  · exact (azim_dihv_same h1 h2 (lt_of_not_ge hge)).symm.le

theorem IN_PLANE_NOT_COLLINEAR (v n : V3) (hv : v ≠ 0) (hn : n ≠ 0)
    (horth : n ⬝ᵥ v = 0) : ¬ Collinear3 0 n v := fun hcol => by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := n) (w1 := v) hn).mp hcol
  have hv' : v = c • n := by simpa using hc
  have h1 : c * (n ⬝ᵥ n) = 0 := by
    rw [← horth, hv', ← inner_eq_dot n (c • n), real_inner_smul_right, ← inner_eq_dot]
  have hc0 : c = 0 := (mul_eq_zero.mp h1).resolve_right (dot_self_ne_zero hn)
  exact hv (by simpa [hc0] using hv')

theorem ANGLE_EQ_DIHV (v w n : V3) (hv : v ≠ 0) (hw : w ≠ 0) (hn : n ≠ 0)
    (h1 : n ⬝ᵥ v = 0) (h2 : n ⬝ᵥ w = 0) :
    EuclideanGeometry.angle v 0 w = dihV 0 n v w := by
  have hnn : (0 : ℝ) < n ⬝ᵥ n := by rw [← norm_sq_eq_dot n]; positivity
  have hvap : ((n ⬝ᵥ n : ℝ) • v - (v ⬝ᵥ n) • n : V3) = (n ⬝ᵥ n) • v := by
    rw [dotProduct_comm v.ofLp n.ofLp, h1, zero_smul, sub_zero]
  have hvbp : ((n ⬝ᵥ n : ℝ) • w - (w ⬝ᵥ n) • n : V3) = (n ⬝ᵥ n) • w := by
    rw [dotProduct_comm w.ofLp n.ofLp, h2, zero_smul, sub_zero]
  rw [dihV]; simp only [sub_zero]
  rw [hvap, hvbp, arcV_eq_angle, EuclideanGeometry.angle, EuclideanGeometry.angle]
  simp only [vsub_eq_sub, sub_zero, InnerProductGeometry.angle,
    real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hnn]
  congr 1; field_simp [hnn.ne', (norm_pos_iff.mpr hv).ne', (norm_pos_iff.mpr hw).ne']

theorem PYTHAGORAS_PROJECTION (x y n : V3) (h : x ⬝ᵥ n = 0) :
    dist x y ^ 2 = dist x (projection y n) ^ 2 + dist (projection y n) y ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [projection]
  set c := (y ⬝ᵥ n) / (n ⬝ᵥ n)
  have hcn : c * inner ℝ n n = inner ℝ y n := by
    rw [inner_eq_dot, inner_eq_dot]; exact div_mul_cancel₀ _ (dot_self_ne_zero hn)
  have hinn : inner ℝ x n = 0 := inner_eq_dot x n ▸ h
  have hinn' : inner ℝ n x = 0 := real_inner_comm x n ▸ hinn
  have hny : inner ℝ n y = inner ℝ y n := real_inner_comm y n
  change dist x y ^ 2 = dist x (y - c • n) ^ 2 + dist (y - c • n) y ^ 2
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    show x - (y - c • n) = (x - y) + c • n by abel, show (y - c • n) - y = -(c • n) by abel]
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    hinn, hinn', hny]
  linear_combination (-2 * c) * hcn

theorem OBTUSE_ANGLE_PROJECTION (a w n : V3)
    (h : Real.pi / 2 < EuclideanGeometry.angle a 0 w) (ha : a ⬝ᵥ n = 0) :
    Real.pi / 2 < EuclideanGeometry.angle a 0 (projection w n) := by
  change Real.pi / 2 < InnerProductGeometry.angle (a - 0) (w - 0) at h
  change Real.pi / 2 < InnerProductGeometry.angle (a - 0) (projection w n - 0)
  rw [vec_pi2_iff_inner_neg] at h ⊢
  simp only [sub_zero, projection, inner_sub_right, real_inner_smul_right] at h ⊢
  rw [inner_eq_dot a n, ha, mul_zero, sub_zero]; exact h

private theorem cos_arcV_eq (u x y : V3) (hxu : x ≠ u) (hyu : y ≠ u) :
    Real.cos (arcV u x y) = ((x - u) ⬝ᵥ (y - u)) / (dist x u * dist y u) := by
  have hpos : 0 < dist x u * dist y u := mul_pos (dist_pos.mpr hxu) (dist_pos.mpr hyu)
  have hcs : |((x - u : V3) : Fin 3 → ℝ) ⬝ᵥ (y - u)| ≤ dist x u * dist y u := by
    simpa [Real.norm_eq_abs, inner_eq_dot, dist_eq_norm] using norm_inner_le_norm (𝕜 := ℝ) (x - u) (y - u)
  rw [arcV, Real.cos_arccos ((le_div_iff₀ hpos).mpr (by linarith [(abs_le.mp hcs).1]))
    ((div_le_iff₀ hpos).mpr (by linarith [(abs_le.mp hcs).2]))]

private theorem sq_lt_two {r : ℝ} (hr0 : 0 ≤ r) (hrlt : r < Real.sqrt 2) : r ^ 2 < 2 := by
  have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hrlt
  rwa [Real.sq_sqrt (by norm_num)] at h

private theorem exists_normal3 {a b c : V3}
    (h0 : (0 : V3) ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) :
    ∃ n : V3, n ≠ 0 ∧ a ⬝ᵥ n = 0 ∧ b ⬝ᵥ n = 0 ∧ c ⬝ᵥ n = 0 := by
  classical
  set K : Submodule ℝ V3 := Submodule.span ℝ ({b - a, c - a} : Set V3)
  have hmemBA : b - a ∈ K := Submodule.subset_span (by simp)
  have hmemCA : c - a ∈ K := Submodule.subset_span (by simp)
  have hKle : Module.finrank ℝ K ≤ 2 := by
    have h := finrank_span_le_card (R := ℝ) (M := V3) ({b - a, c - a} : Set V3)
    exact h.trans (by simpa using Finset.card_le_two (a := b - a) (b := c - a))
  have hvsle : vectorSpan ℝ ({a, b, c} : Set V3) ≤ K := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    dsimp only; rw [vsub_eq_sub]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · simp
    · rw [show p - q = -(q - p) by abel]; exact K.neg_mem hmemBA
    · rw [show p - q = -(q - p) by abel]; exact K.neg_mem hmemCA
    · exact hmemBA
    · simp
    · rw [show p - q = (p - a) - (q - a) by abel]; exact K.sub_mem hmemBA hmemCA
    · exact hmemCA
    · rw [show p - q = (p - a) - (q - a) by abel]; exact K.sub_mem hmemCA hmemBA
    · simp
  have hna : (-a : V3) ∈ K := by
    have h := hvsle (direction_affineSpan ℝ ({a, b, c} : Set V3) ▸
      AffineSubspace.vsub_mem_direction h0 (mem_affineSpan ℝ (Set.mem_insert a ({b, c} : Set V3))))
    simpa using h
  have hpos : 0 < Module.finrank ℝ Kᗮ := by
    have := K.finrank_add_finrank_orthogonal
    have : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    omega
  obtain ⟨n, hnK, hn0⟩ : ∃ n ∈ Kᗮ, n ≠ 0 := by
    by_contra hcon; push Not at hcon
    have hbot : Kᗮ = ⊥ := by ext x; simp only [Submodule.mem_bot]; exact ⟨hcon x, fun h => h ▸ Kᗮ.zero_mem⟩
    rw [hbot, finrank_bot] at hpos; omega
  have horth : ∀ z ∈ K, inner ℝ n z = 0 := by rw [Submodule.mem_orthogonal'] at hnK; exact hnK
  have hinna : inner ℝ n a = 0 := by have := horth _ hna; rw [inner_neg_right] at this; linarith
  refine ⟨n, hn0, ?_, ?_, ?_⟩
  · rw [← inner_eq_dot, real_inner_comm]; exact hinna
  · have := horth _ hmemBA; rw [inner_sub_right] at this; rw [← inner_eq_dot, real_inner_comm]; linarith
  · have := horth _ hmemCA; rw [inner_sub_right] at this; rw [← inner_eq_dot, real_inner_comm]; linarith

theorem XYOFCGX_3_0 (V S : Set V3) (hV : Packing V) (hSV : S ⊆ V)
    (hind : ¬ affineDependent S) (hc : circumcenter S = 0)
    (hr : radV S < Real.sqrt 2) (hcard : Nat.card S = 3) :
    ∀ u v, u ∈ S → v ∈ V \ S → dist v 0 > dist u 0 := by
  intro u v hu hv
  have hfin : S.Finite := (finite_vectorSpan_iff_setFinite ℝ (not_not.mp hind)).mp inferInstance
  have hrad : ∀ z ∈ S, dist z 0 = radV S := fun z hz => by
    have h := OAPVION2 S hind z hz; rw [hc, dist_comm] at h; exact h.symm
  by_contra hcomp; push Not at hcomp
  have hdv : dist v 0 ≤ radV S := hcomp.trans (hrad u hu).le
  have : Fintype ↥S := hfin.fintype
  have h3 : hfin.toFinset.card = 3 := by rwa [hfin.card_toFinset, ← Nat.card_eq_fintype_card]
  obtain ⟨a, b, c, _, _, _, hfinEq⟩ := Finset.card_eq_three.mp h3
  have hSab : S = {a, b, c} := by rw [← hfin.coe_toFinset, hfinEq]; simp
  have hSne : S ≠ ∅ := fun h0 => by rw [h0] at hu; exact hu
  have h0aff : (0 : V3) ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := by
    rw [← hc, ← hSab]; exact OAPVION1 S hSne hind
  obtain ⟨n, hn0, han, hbn, hcn⟩ := exists_normal3 h0aff
  have dotS : ∀ z ∈ S, z ⬝ᵥ n = 0 := fun z hz => by
    rw [hSab] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  set w := projection v n with hwdef
  have hwn : w ⬝ᵥ n = 0 := by
    have hnn : inner ℝ n n ≠ 0 := inner_eq_dot n n ▸ dot_self_ne_zero hn0
    rw [hwdef, projection, ← inner_eq_dot, inner_sub_left, real_inner_smul_left, ← inner_eq_dot,
      ← inner_eq_dot, div_mul_cancel₀ _ hnn, sub_self]
  have hwne : w ≠ 0 := fun h0 => by
    have h2le : (2 : ℝ) ≤ dist u v := hV.dist_ge_two (hSV hu) hv.1 (fun hh => hv.2 (hh ▸ hu))
    have hpy := PYTHAGORAS_PROJECTION u v n (dotS u hu)
    rw [← hwdef, h0, hrad u hu, dist_comm 0 v] at hpy
    have hb1 := sq_lt_two (hrad u hu ▸ dist_nonneg) hr
    have hb2 := sq_lt_two dist_nonneg (lt_of_le_of_lt hdv hr)
    nlinarith [dist_nonneg (x := u) (y := v)]
  have hz0 : ∀ z ∈ S, z ≠ 0 := fun z hz hzz =>
    CIRCUMCENTER_NOT_EQ S hind (by omega) z hz (hzz ▸ hc)
  have hL := XYOFCGX_lemma0 V S 0 v hV hSV hind hc.symm hr hv (by rwa [dist_comm]) (by omega)
  have hobtuse : ∀ z ∈ S, Real.pi / 2 < EuclideanGeometry.angle z 0 w := fun z hz => by
    have hang : Real.pi / 2 < EuclideanGeometry.angle v 0 z := arcV_eq_angle 0 v z ▸ hL.1 z hz
    rw [EuclideanGeometry.angle_comm] at hang
    exact OBTUSE_ANGLE_PROJECTION z v n hang (dotS z hz)
  have hwnS : w ∉ S := fun hws => by
    have h0w := hobtuse w hws
    rw [EuclideanGeometry.angle, vsub_eq_sub, sub_zero, InnerProductGeometry.angle_self hwne] at h0w
    linarith [Real.pi_pos]
  have hcardW : Nat.card ↥(insert w S) = 4 := by
    rw [Nat.card_eq_fintype_card, card_insert S hwnS, ← Nat.card_eq_fintype_card, hcard]
  have hazim : ∀ x y : V3, x ∈ insert w S → y ∈ insert w S → x ≠ y → Real.pi / 2 < azim 0 n x y := by
    intro x y hx hy hxy
    have hx0 : x ≠ 0 := hx.elim (· ▸ hwne) (hz0 x)
    have hy0 : y ≠ 0 := hy.elim (· ▸ hwne) (hz0 y)
    have hxn : n ⬝ᵥ x = 0 := dotProduct_comm x.ofLp n.ofLp ▸ hx.elim (· ▸ hwn) (dotS x)
    have hyn : n ⬝ᵥ y = 0 := dotProduct_comm y.ofLp n.ofLp ▸ hy.elim (· ▸ hwn) (dotS y)
    have hang : Real.pi / 2 < EuclideanGeometry.angle x 0 y := by
      rcases hx with rfl | hxS
      · rw [EuclideanGeometry.angle_comm]; exact hobtuse y (hy.resolve_left hxy.symm)
      · rcases hy with rfl | hyS
        · exact hobtuse x hxS
        · exact arcV_eq_angle 0 x y ▸ hL.2 x hxS y hyS hxy
    rw [ANGLE_EQ_DIHV x y n hx0 hy0 hn0 hxn hyn] at hang
    exact lt_of_lt_of_le hang (DIHV_LE_AZIM 0 n x y
      (IN_PLANE_NOT_COLLINEAR x n hx0 hn0 hxn) (IN_PLANE_NOT_COLLINEAR y n hy0 hn0 hyn))
  have hbound := ANGLE_SUM_BOUND (insert w S) n (Real.pi / 2) (by positivity) (hfin.insert w)
    (by rw [hcardW]; norm_num) hazim
  rw [hcardW] at hbound; linarith [Real.pi_pos]

private theorem cos_dihV_lt_zero {x y v : V3} (hv : v ≠ 0) (hvv : 0 < v ⬝ᵥ v)
    (hxy : x ⬝ᵥ y < 0) (hβ : x ⬝ᵥ v < 0) (hγ : y ⬝ᵥ v < 0)
    (hncx : ¬ Collinear3 0 v x) (hncy : ¬ Collinear3 0 v y) :
    Real.cos (dihV 0 v x y) < 0 := by
  have proj_ne : ∀ {z : V3}, ¬ Collinear3 0 v z → ((v ⬝ᵥ v : ℝ) • z - (z ⬝ᵥ v) • v : V3) ≠ 0 :=
    fun {z} hnc h0 => hnc ((collinear3_iff_smul (v := 0) (w := v) (w1 := z) hv).mpr
      ⟨(z ⬝ᵥ v) / (v ⬝ᵥ v), by
        have h2 : (v ⬝ᵥ v : ℝ) • z = (z ⬝ᵥ v) • v := eq_of_sub_eq_zero h0
        have h3 : z = ((z ⬝ᵥ v) / (v ⬝ᵥ v)) • v :=
          calc z = (v ⬝ᵥ v : ℝ)⁻¹ • ((v ⬝ᵥ v : ℝ) • z) := (inv_smul_smul₀ hvv.ne' z).symm
            _ = (v ⬝ᵥ v : ℝ)⁻¹ • ((z ⬝ᵥ v) • v) := by rw [h2]
            _ = ((z ⬝ᵥ v) / (v ⬝ᵥ v)) • v := by rw [smul_smul, inv_mul_eq_div]
        rw [sub_zero, sub_zero]
        exact h3⟩)
  have hvapne := proj_ne hncx
  have hvbpne := proj_ne hncy
  rw [dihV]; simp only [sub_zero]
  rw [cos_arcV_eq 0 _ _ hvapne hvbpne]; simp only [sub_zero]
  have hden : 0 < dist ((v ⬝ᵥ v) • x - (x ⬝ᵥ v) • v) 0 * dist ((v ⬝ᵥ v) • y - (y ⬝ᵥ v) • v) 0 :=
    mul_pos (dist_pos.mpr hvapne) (dist_pos.mpr hvbpne)
  have hnum : ((v ⬝ᵥ v : ℝ) • x - (x ⬝ᵥ v) • v) ⬝ᵥ ((v ⬝ᵥ v) • y - (y ⬝ᵥ v) • v) < 0 := by
    have heq : ∀ x' y' v' : Fin 3 → ℝ,
        ((v' ⬝ᵥ v') • x' - (x' ⬝ᵥ v') • v') ⬝ᵥ ((v' ⬝ᵥ v') • y' - (y' ⬝ᵥ v') • v') =
        (v' ⬝ᵥ v') * ((v' ⬝ᵥ v') * (x' ⬝ᵥ y') - (x' ⬝ᵥ v') * (y' ⬝ᵥ v')) := fun x' y' v' => by
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_comm v' y']
      ring
    change ((v.ofLp ⬝ᵥ v.ofLp) • x.ofLp - (x.ofLp ⬝ᵥ v.ofLp) • v.ofLp) ⬝ᵥ
        ((v.ofLp ⬝ᵥ v.ofLp) • y.ofLp - (y.ofLp ⬝ᵥ v.ofLp) • v.ofLp) < 0
    rw [heq]
    nlinarith [mul_pos (neg_pos.mpr hβ) (neg_pos.mpr hγ), mul_neg_of_pos_of_neg hvv hxy]
  exact (div_lt_iff₀ hden).mpr (by simpa using hnum)

theorem XYOFCGX_4_0 (V S : Set V3) (hV : Packing V) (hSV : S ⊆ V)
    (hind : ¬ affineDependent S) (hc : circumcenter S = 0)
    (hr : radV S < Real.sqrt 2) (hcard : Nat.card S = 4) :
    ∀ u v, u ∈ S → v ∈ V \ S → dist v 0 > dist u 0 := by
  intro u v hu hv
  have hfin : S.Finite := (finite_vectorSpan_iff_setFinite ℝ (not_not.mp hind)).mp inferInstance
  have hrad : ∀ z ∈ S, dist z 0 = radV S := fun z hz => by
    have h := OAPVION2 S hind z hz; rw [hc, dist_comm] at h; exact h.symm
  by_contra hcomp; push Not at hcomp
  have hdv : dist v 0 ≤ radV S := hcomp.trans (hrad u hu).le
  have hv0 : v ≠ 0 := fun h0 => by
    have h2le : (2 : ℝ) ≤ dist u v := hV.dist_ge_two (hSV hu) hv.1 (fun hh => hv.2 (hh ▸ hu))
    rw [h0, hrad u hu] at h2le
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hz0 : ∀ z ∈ S, z ≠ 0 := fun z hz hzz =>
    CIRCUMCENTER_NOT_EQ S hind (by omega) z hz (hzz ▸ hc)
  obtain ⟨hLi, hLii⟩ := XYOFCGX_lemma0 V S 0 v hV hSV hind hc.symm hr hv (by rwa [dist_comm]) (by omega)
  have dot_neg_of_arc : ∀ {a b : V3}, a ≠ 0 → b ≠ 0 → Real.pi / 2 < arcV 0 a b → a ⬝ᵥ b < 0 :=
    fun {a b} ha hb hobs => by
      have hcos := (ARCV_GT_PI2 0 a b).mp hobs
      rw [cos_arcV_eq 0 a b ha hb] at hcos
      simpa using (div_lt_iff₀ (mul_pos (dist_pos.mpr ha) (dist_pos.mpr hb))).mp hcos
  have hdoti : ∀ z ∈ S, v ⬝ᵥ z < 0 := fun z hz => dot_neg_of_arc hv0 (hz0 z hz) (hLi z hz)
  have hdotii : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ⬝ᵥ y < 0 :=
    fun x hx y hy hxy => dot_neg_of_arc (hz0 x hx) (hz0 y hy) (hLii x hx y hy hxy)
  have hvv : (0 : ℝ) < v ⬝ᵥ v := by rw [← norm_sq_eq_dot v]; positivity
  have hncol : ∀ x ∈ S, ¬ Collinear3 0 v x := fun x hx hcol => by
    obtain ⟨t, htx⟩ := (collinear3_iff_smul (v := 0) (w := v) (w1 := x) hv0).mp hcol
    have htx' : x = t • v := by simpa using htx
    have hxiv : t * (v ⬝ᵥ v) < 0 := by
      have := hdoti x hx; rwa [htx', ← inner_eq_dot, real_inner_smul_right, inner_eq_dot] at this
    have htneg : t < 0 := by nlinarith
    obtain ⟨w, hwS, hwx⟩ : ∃ z ∈ S, z ≠ x := by
      by_contra hcon; push Not at hcon
      have hSx : S = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, hcon⟩
      rw [hSx] at hcard; simp at hcard
    have h3 : t * (v ⬝ᵥ w) < 0 := by
      have := hdotii x hx w hwS hwx.symm
      rwa [htx', ← inner_eq_dot, real_inner_smul_left, inner_eq_dot] at this
    nlinarith [hdoti w hwS]
  have hazim : ∀ x y : V3, x ∈ S → y ∈ S → x ≠ y → Real.pi / 2 < azim 0 v x y := fun x y hx hy hxy =>
    lt_of_lt_of_le ((DIHV_GT_PI2 0 v x y).mpr (cos_dihV_lt_zero hv0 hvv (hdotii x hx y hy hxy)
      (dotProduct_comm x.ofLp v.ofLp ▸ hdoti x hx) (dotProduct_comm y.ofLp v.ofLp ▸ hdoti y hy)
      (hncol x hx) (hncol y hy))) (DIHV_LE_AZIM 0 v x y (hncol x hx) (hncol y hy))
  have hbound := ANGLE_SUM_BOUND S v (Real.pi / 2) (by positivity) hfin (by rw [hcard]; norm_num) hazim
  rw [hcard] at hbound; linarith [Real.pi_pos]

private theorem not_affdep_translate (s : Set V3) (a : V3) (h2 : ¬ affineDependent s) :
    ¬ affineDependent ((fun x : V3 => a + x) '' s) := by
  let hidx : ↥s ≃ ↥((fun x : V3 => a + x) '' s) :=
    { toFun := fun x => ⟨a + x, ⟨x, x.2, rfl⟩⟩
      invFun := fun y => ⟨(y : V3) - a, by obtain ⟨z, hz, heq⟩ := y.2; simpa [← heq] using hz⟩
      left_inv := fun _ => Subtype.ext (by simp)
      right_inv := fun _ => Subtype.ext (by simp) }
  rw [affineDependent, not_not] at h2 ⊢
  exact (affineIndependent_equiv hidx).mp ((AffineEquiv.constVAdd ℝ V3 a).affineIndependent_iff.mpr h2)

theorem XYOFCGX (V S : Set V3) (p : V3) (hV : Packing V) (hSV : S ⊆ V)
    (hind : ¬ affineDependent S) (hp : p = circumcenter S)
    (hr : radV S < Real.sqrt 2) :
    ∀ u v, u ∈ S → v ∈ V \ S → dist v p > dist u p := by
  intro u v hu hv
  have hfin : S.Finite := (finite_vectorSpan_iff_setFinite ℝ (not_not.mp hind)).mp inferInstance
  have : Fintype ↥S := hfin.fintype
  have hcardle : Nat.card S ≤ 4 := by
    have h2 := (not_not.mp hind).card_le_finrank_succ (k := ℝ) (V := V3) (P := V3)
    have h3 : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range fun x : ↥S => (x : V3))) ≤ 3 :=
      (Submodule.finrank_le _).trans finrank_euclideanSpace_fin.le
    rw [Nat.card_eq_fintype_card]; omega
  have hcardpos : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨u, hu⟩, hfin⟩
  by_cases h1 : Nat.card S = 1
  · exact XYOFCGX_1 V S p hV hSV hind hp hr (by omega) u hu v hv
  by_cases h2 : Nat.card S = 2
  · exact XYOFCGX_2 V S p hV hSV hind hp hr h2 u hu v hv
  have hSne : S ≠ ∅ := fun h0 => by rw [h0] at hu; exact hu
  set K : Set V3 := (fun x : V3 => -p + x) '' S
  set W : Set V3 := (fun x : V3 => -p + x) '' V
  have hwV : Packing W := fun _ ⟨w', hw', hwe⟩ _ ⟨z', hz', hze⟩ hlt => by
    subst hwe; subst hze
    exact congrArg (-p + ·) (hV w' hw' z' hz' (by rwa [← dist_add_left]))
  have hcK : circumcenter K = 0 := by
    rw [CIRCUMCENTER_TRANSLATION S (-p) hSne hind, hp, neg_add_cancel]
  have hrK : radV K < Real.sqrt 2 := (RADV_TRANSLATION S (-p) hind).symm ▸ hr
  have hcardK : Nat.card K = Nat.card S := Nat.card_image_of_injective (fun _ _ => add_left_cancel) S
  have hvW : -p + v ∈ W \ K := ⟨⟨v, hv.1, rfl⟩, fun ⟨z, hzS, hzeq⟩ => hv.2 (add_left_cancel hzeq ▸ hzS)⟩
  have hzp : ∀ z : V3, dist (-p + z) 0 = dist z p := fun z => by
    rw [show (0 : V3) = -p + p from (neg_add_cancel p).symm, dist_add_left]
  by_cases h3 : Nat.card S = 3
  · have key := XYOFCGX_3_0 W K hwV (Set.image_mono hSV) (not_affdep_translate S (-p) hind) hcK hrK
      (hcardK.trans h3) (-p + u) (-p + v) ⟨u, hu, rfl⟩ hvW
    rwa [hzp, hzp] at key
  · have key := XYOFCGX_4_0 W K hwV (Set.image_mono hSV) (not_affdep_translate S (-p) hind) hcK hrK
      (by omega) (-p + u) (-p + v) ⟨u, hu, rfl⟩ hvW
    rwa [hzp, hzp] at key

end Kepler.Text
