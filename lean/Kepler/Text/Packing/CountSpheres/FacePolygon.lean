/-
Kepler.Text.Packing.CountSpheres.FacePolygon — 2D planar frame, cyclic vertex
ordering, convexity edge-support, and supporting half-spaces for each face of
the polar polytope.
-/
module

public import Kepler.Text.Packing.CountSpheres.PolarPolytope

@[expose] public section

set_option autoImplicit false

namespace Kepler.Text.CountSpheres

open Kepler.Geom Kepler.Text Kepler.Text.Fan.GaussBonnet Set Classical
open scoped BigOperators

namespace CapConfig

variable (C : CapConfig)

/-! ## Section 1: 2D Cross-Product & Angular Helpers -/

def cross2 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

lemma cross2_cramer (a b c : ℂ) :
    (a.re * b.im - a.im * b.re) • c =
      (c.re * b.im - c.im * b.re) • a + (a.re * c.im - a.im * c.re) • b := by
  apply Complex.ext <;> simp <;> ring

lemma complex_eq_norm_mul_exp_ang (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp ((ang z : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  unfold ang angArg
  split
  · rw [show (((z.arg + 2 * Real.pi : ℝ) : ℂ)) * Complex.I =
        (z.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact h.symm
  · exact h.symm

private lemma complex_re_im_ang (z : ℂ) :
    z.re = ‖z‖ * Real.cos (ang z) ∧ z.im = ‖z‖ * Real.sin (ang z) := by
  have hz := complex_eq_norm_mul_exp_ang z
  constructor <;>
  · conv_lhs => rw [hz]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma cross2_eq_mul_sin_sub {z w : ℂ} (_hz : z ≠ 0) (_hw : w ≠ 0) :
    cross2 z w = ‖z‖ * ‖w‖ * Real.sin (ang w - ang z) := by
  obtain ⟨hzr, hzi⟩ := complex_re_im_ang z
  obtain ⟨hwr, hwi⟩ := complex_re_im_ang w
  rw [cross2, hzr, hzi, hwr, hwi, Real.sin_sub]; ring

lemma dot2_div_norm_eq_cos_sub {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    (z.re * w.re + z.im * w.im) / (‖z‖ * ‖w‖) = Real.cos (ang w - ang z) := by
  obtain ⟨hzr, hzi⟩ := complex_re_im_ang z
  obtain ⟨hwr, hwi⟩ := complex_re_im_ang w
  rw [hzr, hzi, hwr, hwi, Real.cos_sub]
  field_simp [norm_ne_zero_iff.mpr hz, norm_ne_zero_iff.mpr hw]

lemma exists_real_smul_of_cross2_eq_zero {d w : ℂ} (hd : d ≠ 0) (h0 : cross2 d w = 0) :
    ∃ t : ℝ, w = (t : ℂ) * d := by
  have hdet : d.re * w.im - d.im * w.re = 0 := h0
  by_cases hre : d.re ≠ 0
  · refine ⟨w.re / d.re, Complex.ext ?_ ?_⟩
    · simp; field_simp [hre]
    · simp; field_simp [hre]; linarith
  · push Not at hre
    have him : d.im ≠ 0 := fun hi0 => hd (Complex.ext hre hi0)
    have hvre : w.re = 0 := by
      rw [hre, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left him
    refine ⟨w.im / d.im, Complex.ext ?_ ?_⟩
    · simp [hre, hvre]
    · simp; field_simp [him]

lemma dihV_zero_unit {u x y : V3} (hu : dotV u u = 1) :
    dihV 0 u x y = Real.arccos
      (dotV (x - dotV x u • u) (y - dotV y u • u) /
        (‖x - dotV x u • u‖ * ‖y - dotV y u • u‖)) := by
  have hu' : u.ofLp ⬝ᵥ u.ofLp = 1 := dotV_eq_dotProduct u u ▸ hu
  simp only [dihV, arcV, sub_zero, dist_zero_right, hu', one_smul, WithLp.ofLp_zero,
    dotV_eq_dotProduct]

private lemma crossV_add_left' (u v w : V3) : crossV (u + v) w = crossV u w + crossV v w := by
  ext i; fin_cases i <;> simp [crossV, PiLp.add_apply] <;> ring

private lemma crossV_add_right' (u v w : V3) : crossV u (v + w) = crossV u v + crossV u w := by
  ext i; fin_cases i <;> simp [crossV, PiLp.add_apply] <;> ring

private lemma crossV_smul_left' (t : ℝ) (u v : V3) : crossV (t • u) v = t • crossV u v := by
  ext i; fin_cases i <;> simp [crossV, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma crossV_smul_right' (t : ℝ) (u v : V3) : crossV u (t • v) = t • crossV u v := by
  ext i; fin_cases i <;> simp [crossV, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma crossV_self' (u : V3) : crossV u u = 0 := by
  ext i; fin_cases i <;> simp [crossV] <;> ring

lemma triple_on_plane {e1 e2 u0 : V3}
    (h11 : dotV e1 e1 = 1) (h22 : dotV e2 e2 = 1) (h33 : dotV u0 u0 = 1)
    (h12 : dotV e1 e2 = 0) (h13 : dotV e1 u0 = 0) (h23 : dotV e2 u0 = 0)
    (hcr : crossV e1 e2 = u0) (hcr23 : crossV e2 u0 = e1) (hcr31 : crossV u0 e1 = e2)
    (a1 b1 a2 b2 a3 b3 c0 : ℝ) :
    dotV (crossV (c0 • u0 + a1 • e1 + b1 • e2) (c0 • u0 + a2 • e1 + b2 • e2))
      (c0 • u0 + a3 • e1 + b3 • e2) =
    c0 * ((a2 - a1) * (b3 - b1) - (b2 - b1) * (a3 - a1)) := by
  have hcr21 : crossV e2 e1 = -u0 := by rw [crossV_anticomm, hcr]
  have hcr32 : crossV u0 e2 = -e1 := by rw [crossV_anticomm, hcr23]
  have hcr13 : crossV e1 u0 = -e2 := by rw [crossV_anticomm, hcr31]
  simp only [crossV_add_left', crossV_add_right', crossV_smul_left', crossV_smul_right',
    crossV_self', hcr, hcr21, hcr23, hcr32, hcr31, hcr13,
    dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right, dotV_neg_left,
    dotV_zero_left, h11, h22, h33, h12, h13, h23,
    dotV_comm e2 e1, dotV_comm u0 e1, dotV_comm u0 e2]
  ring

/-! ## Section 2: Right-Handed Frame & Cyclic Face Setup -/

private lemma exists_frame_u {v : V3} (hv : v ∈ C.V) :
    ∃ e1 e2 : V3, dotV e1 e1 = 1 ∧ dotV e2 e2 = 1 ∧
      dotV e1 e2 = 0 ∧ dotV e1 (C.u v) = 0 ∧ dotV e2 (C.u v) = 0 ∧
      crossV e1 e2 = C.u v := by
  have hu_ne : C.u v ≠ 0 := fun h => by
    have := C.norm_u hv; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨e1, e2, e3, hon, heq⟩ := exists_on3_eq_smul (C.u v) hu_ne
  rw [C.norm_u hv, one_smul] at heq
  have h11 : dotV e1 e1 = 1 := by rw [← dotV_eq_dotProduct]; exact hon.1
  have h22 : dotV e2 e2 = 1 := by rw [← dotV_eq_dotProduct]; exact hon.2.1
  have h33 : dotV e3 e3 = 1 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.1
  have h12 : dotV e1 e2 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.1
  have h13 : dotV e1 e3 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.2.1
  have h23 : dotV e2 e3 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.2.2.1
  have hpos : 0 < dotV (crossV e1 e2) e3 := by
    rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]; exact hon.2.2.2.2.2.2
  have hcr : crossV e1 e2 = e3 := by
    have hnorm : dotV (crossV e1 e2) (crossV e1 e2) = 1 := by
      rw [crossV_dot_lagrange, h11, h22, h12]; norm_num
    have hcram := cramer_3d e1 e2 e3 (crossV e1 e2)
    have hdot1 : dotV (crossV e2 e3) (crossV e1 e2) = 0 := by
      rw [crossV_dot_lagrange, dotV_comm e2 e1, h12, dotV_comm e3 e2, h23, h22,
        dotV_comm e3 e1, h13]; ring
    have hdot2 : dotV (crossV e3 e1) (crossV e1 e2) = 0 := by
      rw [crossV_dot_lagrange, dotV_comm e3 e1, h13, dotV_comm e3 e2, h23, h11, h12]; ring
    rw [hdot1, hdot2, zero_smul, zero_smul, zero_add, zero_add, hnorm, one_smul] at hcram
    have hsq : dotV (crossV e1 e2) e3 ^ 2 = 1 := by
      have h := congrArg (fun z => dotV z z) hcram
      rw [dotV_smul_left, dotV_smul_right, hnorm, h33] at h; linarith
    have hone : dotV (crossV e1 e2) e3 = 1 := by nlinarith
    rw [hone, one_smul] at hcram; exact hcram
  rw [heq]
  exact ⟨e1, e2, h11, h22, h12, h13, h23, hcr⟩

private structure PlanarFrame (C : CapConfig) (v : V3) where
  hv : v ∈ C.V
  e1 : V3
  e2 : V3
  h11 : dotV e1 e1 = 1
  h22 : dotV e2 e2 = 1
  h33 : dotV (C.u v) (C.u v) = 1
  h12 : dotV e1 e2 = 0
  h13 : dotV e1 (C.u v) = 0
  h23 : dotV e2 (C.u v) = 0
  hcr : crossV e1 e2 = C.u v
  hcr23 : crossV e2 (C.u v) = e1
  hcr31 : crossV (C.u v) e1 = e2

namespace PlanarFrame

private noncomputable def Φ {C : CapConfig} {v : V3} (F : C.PlanarFrame v) (q : V3) : ℂ :=
  ⟨dotV (q - C.center v) F.e1, dotV (q - C.center v) F.e2⟩

private noncomputable def Ψ {C : CapConfig} {v : V3} (F : C.PlanarFrame v) (z : ℂ) : V3 :=
  C.center v + z.re • F.e1 + z.im • F.e2

private lemma Ψ_Φ {C : CapConfig} {v : V3} (F : C.PlanarFrame v) {q : V3} (hq : dotV (C.a v) q = 1) :
    F.Ψ (F.Φ q) = q := by
  have hqu : dotV (q - C.center v) (C.u v) = 0 := by
    rw [dotV_sub_left, center, dotV_smul_left, F.h33, mul_one]
    rw [C.dotV_a_eq, ← div_eq_inv_mul, div_eq_one_iff_eq (C.cos_pos F.hv).ne'] at hq
    rw [dotV_comm, hq, sub_self]
  have hcram := cramer_3d F.e1 F.e2 (C.u v) (q - C.center v)
  rw [F.hcr, F.hcr23, F.hcr31, F.h33, one_smul, dotV_comm (C.u v), hqu, zero_smul, add_zero,
    dotV_comm F.e1, dotV_comm F.e2] at hcram
  simp only [Ψ, Φ]; rw [add_assoc, ← hcram]; abel

private lemma Φ_Ψ {C : CapConfig} {v : V3} (F : C.PlanarFrame v) (z : ℂ) : F.Φ (F.Ψ z) = z := by
  apply Complex.ext
  · simp only [Φ, Ψ, add_assoc, add_sub_cancel_left, dotV_add_left, dotV_smul_left,
      F.h11, F.h12, dotV_comm F.e2 F.e1]; ring
  · simp only [Φ, Ψ, add_assoc, add_sub_cancel_left, dotV_add_left, dotV_smul_left,
      F.h22, F.h12]; ring

private lemma Φ_lin {C : CapConfig} {v : V3} (F : C.PlanarFrame v)
    (t1 t2 : ℝ) (q1 q2 : V3) (hsum : t1 + t2 = 1) :
    F.Φ (t1 • q1 + t2 • q2) = (t1 : ℂ) * F.Φ q1 + (t2 : ℂ) * F.Φ q2 := by
  have heq : t1 • q1 + t2 • q2 - C.center v = t1 • (q1 - C.center v) + t2 • (q2 - C.center v) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hsum, one_smul]
  apply Complex.ext <;> simp [Φ, heq, dotV_add_left, dotV_smul_left]

private lemma Φ_center {C : CapConfig} {v : V3} (F : C.PlanarFrame v) : F.Φ (C.center v) = 0 := by
  apply Complex.ext <;> simp [Φ, dotV_zero_left]

private lemma det_eq {C : CapConfig} {v : V3} (F : C.PlanarFrame v)
    {q1 q2 : V3} (hq1 : dotV (C.a v) q1 = 1) (hq2 : dotV (C.a v) q2 = 1) :
    dotV (crossV (C.u v) q1) q2 = cross2 (F.Φ q1) (F.Φ q2) := by
  set z1 := F.Φ q1; set z2 := F.Φ q2
  rw [← F.Ψ_Φ hq1, ← F.Ψ_Φ hq2]
  have h0 : crossV (C.u v) (C.center v) = 0 := by
    rw [center]; ext i; fin_cases i <;> simp [crossV, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hcr32 : crossV (C.u v) F.e2 = -F.e1 := by rw [crossV_anticomm, F.hcr23]
  have hc1 : crossV (C.u v) (F.Ψ z1) = z1.re • F.e2 - z1.im • F.e1 := by
    dsimp only [Ψ]
    rw [crossV_add_right', crossV_add_right', h0, zero_add,
      crossV_smul_right', crossV_smul_right', F.hcr31, hcr32, smul_neg, sub_eq_add_neg]
  dsimp only [Ψ] at hc1 ⊢
  rw [hc1]
  simp only [dotV_sub_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
    center, F.h11, F.h22, F.h12, F.h13, F.h23, dotV_comm F.e2 F.e1, cross2]
  ring

end PlanarFrame

/-- Intermediate planar-coordinate & cyclic-vertex setup for face `v`. -/
structure FaceSetup (C : CapConfig) (v : V3) where
  hv : v ∈ C.V
  e1 : V3
  e2 : V3
  h11 : dotV e1 e1 = 1
  h22 : dotV e2 e2 = 1
  h33 : dotV (C.u v) (C.u v) = 1
  h12 : dotV e1 e2 = 0
  h13 : dotV e1 (C.u v) = 0
  h23 : dotV e2 (C.u v) = 0
  hcr : crossV e1 e2 = C.u v
  hcr23 : crossV e2 (C.u v) = e1
  hcr31 : crossV (C.u v) e1 = e2
  k : ℕ
  hk : 3 ≤ k
  hk_eq : k = (C.faceVerts v).ncard
  p : ℕ → V3
  hper : ∀ i, p (i + k) = p i
  hmem : ∀ i, p i ∈ C.faceVerts v
  hinj : ∀ i < k, ∀ j < k, p i = p j → i = j
  hsurj : ∀ q ∈ C.faceVerts v, ∃ i < k, p i = q
  hΦ_ne : ∀ q ∈ C.faceVerts v, (⟨dotV (q - C.center v) e1, dotV (q - C.center v) e2⟩ : ℂ) ≠ 0
  hmono : ∀ i < k, ∀ j < k, i ≤ j →
    ang ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩ ≤
    ang ⟨dotV (p j - C.center v) e1, dotV (p j - C.center v) e2⟩
  hstep : ∀ i < k,
    let β := if i + 1 < k
      then ang ⟨dotV (p (i + 1) - C.center v) e1, dotV (p (i + 1) - C.center v) e2⟩ -
           ang ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩
      else 2 * Real.pi + ang ⟨dotV (p 0 - C.center v) e1, dotV (p 0 - C.center v) e2⟩ -
           ang ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩
    0 < β ∧ β < Real.pi
  hcross_pos : ∀ i, 0 < cross2
    ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩
    ⟨dotV (p (i + 1) - C.center v) e1, dotV (p (i + 1) - C.center v) e2⟩
  hdet : ∀ i, 0 < dotV (crossV (C.u v) (p i)) (p (i + 1))
  hedge_nonneg : ∀ i, ∀ q ∈ C.face v,
    0 ≤ cross2
      ((⟨dotV (p (i + 1) - C.center v) e1, dotV (p (i + 1) - C.center v) e2⟩ : ℂ) -
       ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩)
      ((⟨dotV (q - C.center v) e1, dotV (q - C.center v) e2⟩ : ℂ) -
       ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩)
  hsupp : ∀ i, ∃ w ∈ C.V, w ≠ v ∧ dotV (C.a w) (p i) = 1 ∧ dotV (C.a w) (p (i + 1)) = 1

namespace FaceSetup

variable {C : CapConfig} {v : V3} (S : C.FaceSetup v)

private def toPlanarFrame : C.PlanarFrame v where
  hv := S.hv; e1 := S.e1; e2 := S.e2
  h11 := S.h11; h22 := S.h22; h33 := S.h33
  h12 := S.h12; h13 := S.h13; h23 := S.h23
  hcr := S.hcr; hcr23 := S.hcr23; hcr31 := S.hcr31

noncomputable def Φ (q : V3) : ℂ := ⟨dotV (q - C.center v) S.e1, dotV (q - C.center v) S.e2⟩
noncomputable def Ψ (z : ℂ) : V3 := C.center v + z.re • S.e1 + z.im • S.e2

lemma hk_pos : 0 < S.k := by have := S.hk; omega

lemma Ψ_Φ {q : V3} (hq : dotV (C.a v) q = 1) : S.Ψ (S.Φ q) = q :=
  S.toPlanarFrame.Ψ_Φ hq

lemma Φ_Ψ (z : ℂ) : S.Φ (S.Ψ z) = z :=
  S.toPlanarFrame.Φ_Ψ z

lemma Φ_lin (t1 t2 : ℝ) (q1 q2 : V3) (hsum : t1 + t2 = 1) :
    S.Φ (t1 • q1 + t2 • q2) = (t1 : ℂ) * S.Φ q1 + (t2 : ℂ) * S.Φ q2 :=
  S.toPlanarFrame.Φ_lin t1 t2 q1 q2 hsum

lemma Φ_center : S.Φ (C.center v) = 0 :=
  S.toPlanarFrame.Φ_center

lemma det_eq {q1 q2 : V3} (hq1 : dotV (C.a v) q1 = 1) (hq2 : dotV (C.a v) q2 = 1) :
    dotV (crossV (C.u v) q1) q2 = cross2 (S.Φ q1) (S.Φ q2) :=
  S.toPlanarFrame.det_eq hq1 hq2

lemma diff_eq_Φ {q1 q2 : V3} (hq1 : dotV (C.a v) q1 = 1) (hq2 : dotV (C.a v) q2 = 1) :
    q1 - q2 = (S.Φ q1 - S.Φ q2).re • S.e1 + (S.Φ q1 - S.Φ q2).im • S.e2 := by
  conv_lhs => rw [← S.Ψ_Φ hq1, ← S.Ψ_Φ hq2]
  simp only [Ψ, Complex.sub_re, Complex.sub_im]; module

lemma triple_eq {q1 q2 q3 : V3} (hq1 : dotV (C.a v) q1 = 1)
    (hq2 : dotV (C.a v) q2 = 1) (hq3 : dotV (C.a v) q3 = 1) :
    dotV (crossV q1 q2) q3 =
      Real.cos (C.theta v) * cross2 (S.Φ q2 - S.Φ q1) (S.Φ q3 - S.Φ q1) := by
  set z1 := S.Φ q1; set z2 := S.Φ q2; set z3 := S.Φ q3
  conv_lhs => rw [← S.Ψ_Φ hq1, ← S.Ψ_Φ hq2, ← S.Ψ_Φ hq3]
  simpa only [Ψ, center, cross2, Complex.sub_re, Complex.sub_im] using
    triple_on_plane S.h11 S.h22 S.h33 S.h12 S.h13 S.h23 S.hcr S.hcr23 S.hcr31
      z1.re z1.im z2.re z2.im z3.re z3.im (Real.cos (C.theta v))

lemma p_prev_succ (i : ℕ) : S.p (i + S.k - 1 + 1) = S.p i := by
  have hk := S.hk_pos
  rw [show i + S.k - 1 + 1 = i + S.k by omega, S.hper]

lemma p_ne_next (i : ℕ) : S.p (i + 1) ≠ S.p i := fun h => by
  have := S.hcross_pos i
  change 0 < cross2 (S.Φ (S.p i)) (S.Φ (S.p (i + 1))) at this
  rw [h, cross2] at this; ring_nf at this; exact lt_irrefl 0 this

lemma p_ne_prev (i : ℕ) : S.p (i + S.k - 1) ≠ S.p i := fun h => by
  have h1 := S.p_prev_succ i
  have := S.hcross_pos (i + S.k - 1)
  change 0 < cross2 (S.Φ (S.p (i + S.k - 1))) (S.Φ (S.p (i + S.k - 1 + 1))) at this
  rw [h1, h, cross2] at this; ring_nf at this; exact lt_irrefl 0 this

lemma center_ne_p (i : ℕ) : C.center v ≠ S.p i := fun h =>
  S.hΦ_ne (S.p i) (S.hmem i) (by change S.Φ (S.p i) = 0; rw [← h, S.Φ_center])

end FaceSetup

/-! ## Section 3: Constructing `FaceSetup C v` -/

private lemma exists_planarFrame (v : V3) (hv : v ∈ C.V) : Nonempty (C.PlanarFrame v) := by
  obtain ⟨e1, e2, h11, h22, h12, h13, h23, hcr⟩ := C.exists_frame_u hv
  have h33 : dotV (C.u v) (C.u v) = 1 := C.dotV_u_self hv
  have hcr23 : crossV e2 (C.u v) = e1 := by
    have h1 : dotV (crossV e2 (C.u v) - e1) (crossV e2 (C.u v) - e1) = 0 := by
      simp only [dotV_sub_left, dotV_sub_right, crossV_dot_lagrange, h22, h33, h11,
        h23, dotV_comm e1 (crossV e2 (C.u v))]
      rw [crossV_dot_cycle e2 (C.u v) e1, crossV_dot_cycle (C.u v) e1 e2, hcr, h33]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (dotV_self_eq_norm_sq _ ▸ h1)))
  have hcr31 : crossV (C.u v) e1 = e2 := by
    have h1 : dotV (crossV (C.u v) e1 - e2) (crossV (C.u v) e1 - e2) = 0 := by
      simp only [dotV_sub_left, dotV_sub_right, crossV_dot_lagrange, h33, h11, h22,
        dotV_comm (C.u v) e1, h13, dotV_comm e2 (crossV (C.u v) e1)]
      rw [crossV_dot_cycle (C.u v) e1 e2, hcr, h33]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (dotV_self_eq_norm_sq _ ▸ h1)))
  exact ⟨⟨hv, e1, e2, h11, h22, h33, h12, h13, h23, hcr, hcr23, hcr31⟩⟩

private lemma frame_ball_mem {v : V3} (F : C.PlanarFrame v) {ρ : ℝ}
    (hρ_ball : ∀ d : V3, dotV (C.u v) d = 0 → ‖d‖ ≤ ρ →
      C.center v + d ∈ C.face v ∧ ∀ w ∈ C.V, w ≠ v → dotV (C.a w) (C.center v + d) < 1)
    {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    F.Ψ z ∈ C.face v := by
  have hzu : dotV (C.u v) (z.re • F.e1 + z.im • F.e2) = 0 := by
    rw [dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_comm (C.u v) F.e1,
      dotV_comm (C.u v) F.e2, F.h13, F.h23]; ring
  have hzn : ‖z.re • F.e1 + z.im • F.e2‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg z)).mp
    rw [← dotV_self_eq_norm_sq, Complex.sq_norm, Complex.normSq_apply]
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      F.h11, F.h22, F.h12, dotV_comm F.e2 F.e1]; ring
  have h := (hρ_ball (z.re • F.e1 + z.im • F.e2) hzu (hzn ▸ hz)).1
  simpa only [PlanarFrame.Ψ, add_assoc] using h

private lemma face_ang_injOn {v : V3} (F : C.PlanarFrame v)
    (hΦ_ne : ∀ q ∈ C.faceVerts v, F.Φ q ≠ 0) :
    Set.InjOn (fun q => ang (F.Φ q)) (C.faceVerts v) := by
  intro q1 hq1 q2 hq2 hang
  by_contra hne
  have hz1 := hΦ_ne q1 hq1
  have hz2 := hΦ_ne q2 hq2
  have harg : (F.Φ q1).arg = (F.Φ q2).arg := by
    dsimp only [ang, angArg] at hang
    split at hang <;> split at hang
    · linarith
    · linarith [Complex.neg_pi_lt_arg (F.Φ q1), Complex.arg_le_pi (F.Φ q2)]
    · linarith [Complex.neg_pi_lt_arg (F.Φ q2), Complex.arg_le_pi (F.Φ q1)]
    · exact hang
  have hratio : F.Φ q1 = ((‖F.Φ q1‖ / ‖F.Φ q2‖ : ℝ) : ℂ) * F.Φ q2 := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (F.Φ q1)
    have h2 := Complex.norm_mul_exp_arg_mul_I (F.Φ q2)
    have h2n : (‖F.Φ q2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz2)
    calc F.Φ q1 = (‖F.Φ q1‖ : ℂ) * Complex.exp ((F.Φ q1).arg * Complex.I) := h1.symm
      _ = ((‖F.Φ q1‖ / ‖F.Φ q2‖ : ℝ) : ℂ) * ((‖F.Φ q2‖ : ℂ) * Complex.exp ((F.Φ q2).arg * Complex.I)) := by
        rw [harg]; push_cast; field_simp [h2n]
      _ = ((‖F.Φ q1‖ / ‖F.Φ q2‖ : ℝ) : ℂ) * F.Φ q2 := by rw [h2]
  have hnorm_ne : ‖F.Φ q1‖ ≠ ‖F.Φ q2‖ := fun hne_n => hne <| by
    have hΦeq : F.Φ q1 = F.Φ q2 := by rw [hratio, hne_n, div_self (norm_ne_zero_iff.mpr hz2)]; simp
    rw [← F.Ψ_Φ hq1.1.2, ← F.Ψ_Φ hq2.1.2, hΦeq]
  have hopen : ∀ a b : V3, a ∈ C.faceVerts v → b ∈ C.faceVerts v →
      0 < ‖F.Φ a‖ / ‖F.Φ b‖ → ‖F.Φ a‖ / ‖F.Φ b‖ < 1 →
      F.Φ a = ((‖F.Φ a‖ / ‖F.Φ b‖ : ℝ) : ℂ) * F.Φ b → False := by
    intro a b ha hb hpos hlt hr
    set lam := ‖F.Φ a‖ / ‖F.Φ b‖
    have ha_eq : a = lam • b + (1 - lam) • C.center v := by
      rw [← F.Ψ_Φ ha.1.2, ← F.Ψ_Φ (q := lam • b + (1 - lam) • C.center v)
        (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right, hb.1.2,
          (C.center_mem_face F.hv).2]; ring)]
      congr 1
      rw [F.Φ_lin lam (1 - lam) b (C.center v) (by ring), F.Φ_center, mul_zero, add_zero, hr]
    have heq : b = a := ha.2 hb.1 (C.center_mem_face F.hv) ⟨lam, 1 - lam, hpos, by linarith, by ring, ha_eq.symm⟩
    have h1 : lam = 1 := by
      rw [show lam = ‖F.Φ a‖ / ‖F.Φ b‖ from rfl, heq, div_self (norm_ne_zero_iff.mpr (hΦ_ne a ha))]
    linarith
  rcases lt_or_gt_of_ne hnorm_ne with hlt | hgt
  · exact hopen q1 q2 hq1 hq2 (div_pos (norm_pos_iff.mpr hz1) (norm_pos_iff.mpr hz2))
      ((div_lt_one (norm_pos_iff.mpr hz2)).mpr hlt) hratio
  · have hratio2 : F.Φ q2 = ((‖F.Φ q2‖ / ‖F.Φ q1‖ : ℝ) : ℂ) * F.Φ q1 := by
      have h1n : (‖F.Φ q1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz1)
      have h2n : (‖F.Φ q2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz2)
      calc F.Φ q2 = ((‖F.Φ q2‖ / ‖F.Φ q1‖ : ℝ) : ℂ) * (((‖F.Φ q1‖ / ‖F.Φ q2‖ : ℝ) : ℂ) * F.Φ q2) := by
            push_cast; field_simp [h1n, h2n]
        _ = ((‖F.Φ q2‖ / ‖F.Φ q1‖ : ℝ) : ℂ) * F.Φ q1 := by rw [← hratio]
    exact hopen q2 q1 hq2 hq1 (div_pos (norm_pos_iff.mpr hz2) (norm_pos_iff.mpr hz1))
      ((div_lt_one (norm_pos_iff.mpr hz1)).mpr hgt) hratio2

private lemma face_step_lt_pi {v : V3} (F : C.PlanarFrame v) {k : ℕ} (hk_pos : 0 < k)
    {p : ℕ → V3} (hp_surj : ∀ q ∈ C.faceVerts v, ∃ i < k, p i = q)
    (hmono : ∀ i < k, ∀ j < k, i ≤ j → ang (F.Φ (p i)) ≤ ang (F.Φ (p j)))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hΨ_ball : ∀ z : ℂ, ‖z‖ ≤ ρ → F.Ψ z ∈ C.face v)
    {i : ℕ} (hi : i < k)
    (hge : Real.pi ≤ if i + 1 < k then ang (F.Φ (p (i + 1))) - ang (F.Φ (p i))
      else 2 * Real.pi + ang (F.Φ (p 0)) - ang (F.Φ (p i))) : False := by
  set θ0 := ang (F.Φ (p i))
  have hall_le : ∀ q ∈ C.faceVerts v, (Complex.exp (-(θ0 * Complex.I)) * F.Φ q).im ≤ 0 := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := hp_surj q hq
    have harg_q := complex_eq_norm_mul_exp_ang (F.Φ (p j))
    have him : (Complex.exp (-(θ0 * Complex.I)) * F.Φ (p j)).im =
        ‖F.Φ (p j)‖ * Real.sin (ang (F.Φ (p j)) - θ0) := by
      conv_lhs => rw [harg_q]
      rw [show Complex.exp (-(θ0 * Complex.I)) * (↑‖F.Φ (p j)‖ * Complex.exp (↑(ang (F.Φ (p j))) * Complex.I)) =
          ↑‖F.Φ (p j)‖ * Complex.exp (↑(ang (F.Φ (p j)) - θ0) * Complex.I) by
            rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring]
      simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.mul_im, Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [him]
    refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ?_
    by_cases hji : j ≤ i
    · have hle_ang : ang (F.Φ (p j)) ≤ θ0 := hmono j hj i hi hji
      have hsub_pi : θ0 - ang (F.Φ (p j)) ≤ Real.pi := by
        by_cases hlt1 : i + 1 < k
        · simp only [hlt1, ↓reduceIte] at hge
          linarith [ang_nonneg (F.Φ (p j)), ang_lt_two_pi (F.Φ (p (i + 1)))]
        · have h0le : ang (F.Φ (p 0)) ≤ ang (F.Φ (p j)) := hmono 0 hk_pos j hj (Nat.zero_le j)
          simp only [hlt1, ↓reduceIte] at hge
          linarith
      have hs := Real.sin_nonneg_of_mem_Icc (show θ0 - ang (F.Φ (p j)) ∈ Set.Icc 0 Real.pi from
        ⟨by linarith, hsub_pi⟩)
      rw [show ang (F.Φ (p j)) - θ0 = -(θ0 - ang (F.Φ (p j))) by ring, Real.sin_neg]; linarith
    · have hlt1 : i + 1 < k := by omega
      have hle_j : ang (F.Φ (p (i + 1))) ≤ ang (F.Φ (p j)) := hmono (i + 1) hlt1 j hj (by omega)
      simp only [hlt1, ↓reduceIte] at hge
      have hge_pi : Real.pi ≤ ang (F.Φ (p j)) - θ0 := by linarith
      have hlt_2pi : ang (F.Φ (p j)) - θ0 ≤ 2 * Real.pi := by
        linarith [ang_lt_two_pi (F.Φ (p j)), ang_nonneg (F.Φ (p i))]
      have hs := Real.sin_nonneg_of_mem_Icc (show ang (F.Φ (p j)) - θ0 - Real.pi ∈ Set.Icc 0 Real.pi from
        ⟨by linarith, by linarith⟩)
      rw [Real.sin_sub_pi] at hs; linarith
  let S_half : Set V3 := {q | (Complex.exp (-(θ0 * Complex.I)) * F.Φ q).im ≤ 0}
  have hS_conv : Convex ℝ S_half := by
    intro x hx y hy a1 b1 ha1 hb1 hab
    change (Complex.exp (-(θ0 * Complex.I)) * F.Φ x).im ≤ 0 at hx
    change (Complex.exp (-(θ0 * Complex.I)) * F.Φ y).im ≤ 0 at hy
    change (Complex.exp (-(θ0 * Complex.I)) * F.Φ (a1 • x + b1 • y)).im ≤ 0
    rw [F.Φ_lin a1 b1 x y hab, mul_add, Complex.add_im]
    have hmul : ∀ (r : ℝ) (z : ℂ), (Complex.exp (-(θ0 * Complex.I)) * (↑r * z)).im =
        r * (Complex.exp (-(θ0 * Complex.I)) * z).im := fun r z => by
      rw [← mul_assoc, mul_comm (Complex.exp _) (r : ℂ), mul_assoc, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hmul, hmul]; nlinarith
  have hsub : C.face v ⊆ S_half := by
    rw [C.face_eq_convexHull_faceVerts v F.hv]; exact convexHull_min hall_le hS_conv
  let z_test : ℂ := (ρ : ℂ) * Complex.exp (((θ0 + Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  have hzt_norm : ‖z_test‖ ≤ ρ := by
    simp only [z_test, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
  have hmem_test : F.Ψ z_test ∈ S_half := hsub (hΨ_ball z_test hzt_norm)
  change (Complex.exp (-(θ0 * Complex.I)) * F.Φ (F.Ψ z_test)).im ≤ 0 at hmem_test
  rw [F.Φ_Ψ] at hmem_test
  have hval : (Complex.exp (-(θ0 * Complex.I)) * z_test).im = ρ := by
    simp only [z_test]
    rw [mul_left_comm, ← Complex.exp_add,
      show -(↑θ0 * Complex.I) + ↑(θ0 + Real.pi / 2) * Complex.I = ↑(Real.pi / 2) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
    simp
  linarith

private lemma edge_vertex_interior_contra {v : V3} (F : C.PlanarFrame v)
    {q a b : V3} (hq : q ∈ C.faceVerts v) (ha : a ∈ C.faceVerts v) (hb : b ∈ C.faceVerts v)
    (hΦb : F.Φ b ≠ 0) {d s_rem c12 : ℝ} (hc12 : 0 < c12) (hgt : c12 < d + s_rem)
    (hrem : s_rem ≤ 0) (hc_eq : d • F.Φ b = c12 • F.Φ q + (-s_rem) • F.Φ a) : False := by
  have hd_pos : 0 < d := by linarith
  set α := c12 / d
  set γ := (-s_rem) / d
  have hα : 0 < α := div_pos hc12 hd_pos
  have hγ : 0 ≤ γ := div_nonneg (by linarith) hd_pos.le
  have hsum_pos : 0 < α + γ := by linarith
  have hsum_lt : α + γ < 1 := by
    rw [show α + γ = (c12 - s_rem) / d by ring, div_lt_one hd_pos]; linarith
  set w_mid : V3 := (α / (α + γ)) • q + (γ / (α + γ)) • a
  have hfrac_sum : α / (α + γ) + γ / (α + γ) = 1 := by rw [← add_div, div_self hsum_pos.ne']
  have hw_mem : w_mid ∈ C.face v :=
    C.face_convex v hq.1 ha.1 (div_nonneg hα.le hsum_pos.le) (div_nonneg hγ hsum_pos.le) hfrac_sum
  have hb_eq : b = (α + γ) • w_mid + (1 - (α + γ)) • C.center v := by
    rw [← F.Ψ_Φ hb.1.2, ← F.Ψ_Φ (q := (α + γ) • w_mid + (1 - (α + γ)) • C.center v)
      (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right, hw_mem.2,
        (C.center_mem_face F.hv).2]; ring)]
    congr 1
    rw [F.Φ_lin (α + γ) (1 - (α + γ)) w_mid (C.center v) (by ring), F.Φ_center, mul_zero, add_zero,
      F.Φ_lin (α / (α + γ)) (γ / (α + γ)) q a hfrac_sum]
    have hdiv : F.Φ b = (α : ℂ) * F.Φ q + (γ : ℂ) * F.Φ a := by
      have h1 := congrArg (fun x : ℂ => ((d⁻¹ : ℝ) : ℂ) * x) hc_eq
      simp only [Complex.real_smul] at h1
      push_cast at h1 ⊢
      rw [show (d⁻¹ : ℂ) * (↑d * F.Φ b) = F.Φ b by
        rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel₀ hd_pos.ne', Complex.ofReal_one, one_mul]] at h1
      rw [h1]; simp only [α, γ]; push_cast; ring
    rw [hdiv, mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hsum_pos.ne', mul_div_cancel₀ _ hsum_pos.ne']
  have heq : w_mid = b := hb.2 hw_mem (C.center_mem_face F.hv)
    ⟨α + γ, 1 - (α + γ), hsum_pos, by linarith, by ring, hb_eq.symm⟩
  have hφ := congrArg F.Φ (heq ▸ hb_eq)
  rw [F.Φ_lin (α + γ) (1 - (α + γ)) b (C.center v) (by ring), F.Φ_center, mul_zero, add_zero] at hφ
  have hzero : ((1 - (α + γ) : ℝ) : ℂ) * F.Φ b = 0 := by push_cast at hφ ⊢; linear_combination hφ
  exact hΦb ((mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith)))

private lemma face_edge_nonneg {v : V3} (F : C.PlanarFrame v) {k : ℕ} (hk_pos : 0 < k)
    {p : ℕ → V3} (hp_mem : ∀ i, p i ∈ C.faceVerts v)
    (hp_surj : ∀ q ∈ C.faceVerts v, ∃ i < k, p i = q)
    (hp_per : ∀ i, p (i + k) = p i)
    (hmono : ∀ i < k, ∀ j < k, i ≤ j → ang (F.Φ (p i)) ≤ ang (F.Φ (p j)))
    (hstep : ∀ i < k, 0 < (if i + 1 < k then ang (F.Φ (p (i + 1))) - ang (F.Φ (p i))
        else 2 * Real.pi + ang (F.Φ (p 0)) - ang (F.Φ (p i))) ∧
      (if i + 1 < k then ang (F.Φ (p (i + 1))) - ang (F.Φ (p i))
        else 2 * Real.pi + ang (F.Φ (p 0)) - ang (F.Φ (p i))) < Real.pi)
    (hΦ_ne : ∀ q ∈ C.faceVerts v, F.Φ q ≠ 0)
    (hcross_pos : ∀ i, 0 < cross2 (F.Φ (p i)) (F.Φ (p (i + 1))))
    (i : ℕ) (q : V3) (hq : q ∈ C.face v) :
    0 ≤ cross2 (F.Φ (p (i + 1)) - F.Φ (p i)) (F.Φ q - F.Φ (p i)) := by
  have hverts : ∀ q ∈ C.faceVerts v,
      0 ≤ cross2 (F.Φ (p (i + 1)) - F.Φ (p i)) (F.Φ q - F.Φ (p i)) := by
    intro q hq
    by_contra hneg; push Not at hneg
    set z1 := F.Φ (p i); set z2 := F.Φ (p (i + 1)); set z := F.Φ q
    have h12 : 0 < cross2 z1 z2 := hcross_pos i
    have hid : cross2 (z2 - z1) (z - z1) = cross2 z1 z2 - cross2 z1 z - cross2 z z2 := by
      simp only [cross2, Complex.sub_re, Complex.sub_im]; ring
    set s1 := cross2 z1 z; set s2 := cross2 z z2
    have hsum_gt : cross2 z1 z2 < s1 + s2 := by linarith [hid]
    rcases lt_or_ge 0 s1 with hs1 | hs1
    · rcases lt_or_ge 0 s2 with hs2 | hs2
      · obtain ⟨j, hj, rfl⟩ := hp_surj q hq
        have hi : i % k < k := Nat.mod_lt i hk_pos
        set m := i % k
        have hp_mod : ∀ n : ℕ, p n = p (n % k) := fun n => by
          have hdn := Nat.div_add_mod n k
          conv_lhs => rw [← hdn]
          clear hdn
          induction n / k with
          | zero => simp
          | succ t ih =>
            rw [Nat.mul_add, mul_one, add_right_comm, hp_per, ih]
        have hm_per : p m = p i := (hp_mod i).symm
        have hm1_per : p (m + 1) = p (i + 1) := by
          rw [hp_mod (m + 1), hp_mod (i + 1), show (m + 1) % k = (i + 1) % k by simp [m, Nat.add_mod]]
        have h1a : ang z1 = ang (F.Φ (p m)) := by rw [hm_per]
        have h2a : ang z2 = ang (F.Φ (p (m + 1))) := by rw [hm1_per]
        have hs1_sin : 0 < Real.sin (ang z - ang z1) := by
          have h := cross2_eq_mul_sin_sub (hΦ_ne _ (hp_mem i)) (hΦ_ne _ hq)
          change s1 = ‖z1‖ * ‖z‖ * Real.sin (ang z - ang z1) at h
          exact pos_of_mul_pos_right (h ▸ hs1)
            (mul_pos (norm_pos_iff.mpr (hΦ_ne _ (hp_mem i))) (norm_pos_iff.mpr (hΦ_ne _ hq))).le
        have hs2_sin : 0 < Real.sin (ang z2 - ang z) := by
          have h := cross2_eq_mul_sin_sub (hΦ_ne _ hq) (hΦ_ne _ (hp_mem (i + 1)))
          change s2 = ‖z‖ * ‖z2‖ * Real.sin (ang z2 - ang z) at h
          exact pos_of_mul_pos_right (h ▸ hs2)
            (mul_pos (norm_pos_iff.mpr (hΦ_ne _ hq)) (norm_pos_iff.mpr (hΦ_ne _ (hp_mem (i + 1))))).le
        have hstep_m := hstep m hi
        have hgt_pi_of_sin_pos : ∀ α β : ℝ, 0 < Real.sin (β - α) → β ≤ α → Real.pi < α - β := by
          intro α β hsin hle
          rcases eq_or_lt_of_le hle with rfl | _
          · rw [sub_self, Real.sin_zero] at hsin; exact absurd hsin (lt_irrefl 0)
          · by_contra hle2; push Not at hle2
            have hsn := Real.sin_nonneg_of_mem_Icc (show α - β ∈ Set.Icc 0 Real.pi from ⟨by linarith, hle2⟩)
            rw [show β - α = -(α - β) by ring, Real.sin_neg] at hsin; linarith
        have hnot_sin_pos_pi : ∀ α β : ℝ, Real.pi < β - α → β - α < 2 * Real.pi →
            0 < Real.sin (β - α) → False := by
          intro α β hlo hhi hsin
          have hsn := Real.sin_nonneg_of_mem_Icc
            (show β - α - Real.pi ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
          rw [Real.sin_sub_pi] at hsn; linarith
        by_cases hlt : m + 1 < k
        · simp only [hlt, ↓reduceIte] at hstep_m
          have hlt1 : ang z1 < ang z := by
            by_contra hle; push Not at hle
            have hgt_pi := hgt_pi_of_sin_pos (ang z1) (ang z) hs1_sin hle
            exact hnot_sin_pos_pi (ang z) (ang z2) (by linarith [hstep_m.1, h1a, h2a])
              (by linarith [ang_lt_two_pi z2, ang_nonneg z]) hs2_sin
          have hlt2 : ang z < ang z2 := by
            by_contra hle; push Not at hle
            have hgt_pi := hgt_pi_of_sin_pos (ang z) (ang z2) hs2_sin hle
            exact hnot_sin_pos_pi (ang z1) (ang z) (by linarith [hstep_m.1, h1a, h2a])
              (by linarith [ang_lt_two_pi z, ang_nonneg z1]) hs1_sin
          have hm_lt_j : m < j := by
            by_contra hle; push Not at hle
            have := hmono j hj m hi hle
            linarith [h1a]
          have hj_lt_m1 : j < m + 1 := by
            by_contra hle; push Not at hle
            have := hmono (m + 1) hlt j hj hle
            linarith [h2a]
          omega
        · have hmk : m + 1 = k := by omega
          have hp0 : p (m + 1) = p 0 := by rw [hmk]; simpa using hp_per 0
          simp only [hlt, ↓reduceIte] at hstep_m
          have hle_hi : ang z ≤ ang z1 := by rw [h1a]; exact hmono j hj m hi (by omega)
          have hle_lo : ang z2 ≤ ang z := by rw [h2a, hp0]; exact hmono 0 hk_pos j hj (Nat.zero_le j)
          have h1gt := hgt_pi_of_sin_pos (ang z1) (ang z) hs1_sin hle_hi
          have h2gt := hgt_pi_of_sin_pos (ang z) (ang z2) hs2_sin hle_lo
          linarith [ang_lt_two_pi z1, ang_nonneg z2]
      · refine edge_vertex_interior_contra C F hq (hp_mem i) (hp_mem (i + 1)) (hΦ_ne _ (hp_mem (i + 1)))
          h12 hsum_gt hs2 ?_
        have hcram := cross2_cramer z1 z z2
        have h1 : z2.re * z.im - z2.im * z.re = -s2 := by simp only [s2, cross2]; ring
        have h3 : z1.re * z.im - z1.im * z.re = s1 := rfl
        rw [h3, h1] at hcram; rw [hcram]; abel
    · refine edge_vertex_interior_contra C F hq (hp_mem (i + 1)) (hp_mem i) (hΦ_ne _ (hp_mem i))
        h12 (by linarith) hs1 ?_
      have hcram := cross2_cramer z z2 z1
      have h1 : z.re * z2.im - z.im * z2.re = s2 := rfl
      have h2 : z1.re * z2.im - z1.im * z2.re = cross2 z1 z2 := rfl
      have h3 : z.re * z1.im - z.im * z1.re = -s1 := by simp only [s1, cross2]; ring
      rw [h1, h2, h3] at hcram; exact hcram
  let Hset : Set V3 := {q | 0 ≤ cross2 (F.Φ (p (i + 1)) - F.Φ (p i)) (F.Φ q - F.Φ (p i))}
  have hH_conv : Convex ℝ Hset := by
    intro x hx y hy a1 b1 ha1 hb1 hab
    change 0 ≤ cross2 (F.Φ (p (i + 1)) - F.Φ (p i)) (F.Φ x - F.Φ (p i)) at hx
    change 0 ≤ cross2 (F.Φ (p (i + 1)) - F.Φ (p i)) (F.Φ y - F.Φ (p i)) at hy
    change 0 ≤ cross2 (F.Φ (p (i + 1)) - F.Φ (p i)) (F.Φ (a1 • x + b1 • y) - F.Φ (p i))
    rw [F.Φ_lin a1 b1 x y hab]
    have hsub : ((a1 : ℂ) * F.Φ x + (b1 : ℂ) * F.Φ y) - F.Φ (p i) =
        (a1 : ℂ) * (F.Φ x - F.Φ (p i)) + (b1 : ℂ) * (F.Φ y - F.Φ (p i)) := by
      have h1 : (a1 : ℂ) + (b1 : ℂ) = 1 := by exact_mod_cast hab
      calc ((a1 : ℂ) * F.Φ x + (b1 : ℂ) * F.Φ y) - F.Φ (p i)
          = ((a1 : ℂ) * F.Φ x + (b1 : ℂ) * F.Φ y) - ((a1 : ℂ) + (b1 : ℂ)) * F.Φ (p i) := by
            rw [h1, one_mul]
        _ = _ := by ring
    rw [hsub]
    have hlin : ∀ u1 u2 u3 : ℂ, cross2 u1 ((a1 : ℂ) * u2 + (b1 : ℂ) * u3) =
        a1 * cross2 u1 u2 + b1 * cross2 u1 u3 := fun u1 u2 u3 => by simp [cross2]; ring
    rw [hlin]; nlinarith
  rw [C.face_eq_convexHull_faceVerts v F.hv] at hq
  exact convexHull_min (show C.faceVerts v ⊆ Hset from hverts) hH_conv hq

private lemma face_edge_supp {v : V3} (F : C.PlanarFrame v) {p : ℕ → V3}
    (hp_mem : ∀ i, p i ∈ C.faceVerts v)
    (hcross_pos : ∀ i, 0 < cross2 (F.Φ (p i)) (F.Φ (p (i + 1))))
    (hedge_nonneg : ∀ i, ∀ q ∈ C.face v,
      0 ≤ cross2 (F.Φ (p (i + 1)) - F.Φ (p i)) (F.Φ q - F.Φ (p i)))
    (i : ℕ) :
    ∃ w ∈ C.V, w ≠ v ∧ dotV (C.a w) (p i) = 1 ∧ dotV (C.a w) (p (i + 1)) = 1 := by
  set mid := (1 / 2 : ℝ) • p i + (1 / 2 : ℝ) • p (i + 1)
  have hmid_face : mid ∈ C.face v :=
    C.face_convex v (hp_mem i).1 (hp_mem (i + 1)).1 (by norm_num) (by norm_num) (by norm_num)
  by_contra hno; push Not at hno
  have hstrict_mid : ∀ w ∈ C.V, w ≠ v → dotV (C.a w) mid < 1 := fun w hw hne => by
    refine lt_of_le_of_ne (hmid_face.1 w hw) fun heq => ?_
    have h1 : dotV (C.a w) (p i) ≤ 1 := (hp_mem i).1.1 w hw
    have h2 : dotV (C.a w) (p (i + 1)) ≤ 1 := (hp_mem (i + 1)).1.1 w hw
    rw [dotV_add_right, dotV_smul_right, dotV_smul_right] at heq
    exact hno w hw hne (by linarith) (by linarith)
  let R := C.V.erase v
  have hR : R.Nonempty := by
    have hcard : 1 < C.V.card := by have := C.hcard; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    by_cases hav : a = v
    · exact ⟨b, Finset.mem_erase.mpr ⟨by rw [← hav]; exact hab.symm, hb⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨hav, ha⟩⟩
  let d := mid - C.center v
  let δ := R.inf' hR (fun w => 1 - dotV (C.a w) mid)
  let M := R.sup' hR (fun w => |dotV (C.a w) d|) + 1
  have hδ : 0 < δ := (Finset.lt_inf'_iff hR).mpr fun w hw =>
    sub_pos.mpr (hstrict_mid w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw))
  have hM : 0 < M := by
    obtain ⟨_, hw0⟩ := id hR
    have : 0 ≤ R.sup' hR (fun w => |dotV (C.a w) d|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (f := fun w => |dotV (C.a w) d|) hw0)
    linarith
  set ε := δ / M
  have hε : 0 < ε := div_pos hδ hM
  have hout_mem : mid + ε • d ∈ C.face v := by
    refine ⟨fun w hw => ?_, ?_⟩
    · by_cases hvw : w = v
      · subst hvw
        rw [dotV_add_right, dotV_smul_right, hmid_face.2, dotV_sub_right, hmid_face.2,
          (C.center_mem_face F.hv).2]; ring_nf; exact le_rfl
      · have hwR : w ∈ R := Finset.mem_erase.mpr ⟨hvw, hw⟩
        have h1 : δ ≤ 1 - dotV (C.a w) mid := Finset.inf'_le _ hwR
        have h2 : |dotV (C.a w) d| ≤ M := by
          have := Finset.le_sup' (f := fun w => |dotV (C.a w) d|) hwR; linarith
        rw [dotV_add_right, dotV_smul_right]
        have h3 : ε * dotV (C.a w) d ≤ δ := calc
          ε * dotV (C.a w) d ≤ ε * |dotV (C.a w) d| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
          _ ≤ (δ / M) * M := mul_le_mul_of_nonneg_left h2 hε.le
          _ = δ := div_mul_cancel₀ δ hM.ne'
        linarith
    · rw [dotV_add_right, dotV_smul_right, hmid_face.2, dotV_sub_right, hmid_face.2,
        (C.center_mem_face F.hv).2]; ring
  have hge := hedge_nonneg i (mid + ε • d) hout_mem
  have hΦ_out : F.Φ (mid + ε • d) =
      ((1 + ε : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * F.Φ (p i) + ((1 / 2 : ℝ) : ℂ) * F.Φ (p (i + 1))) := by
    have h1 : mid + ε • d - C.center v = (1 + ε) • (mid - C.center v) := by simp only [d]; module
    have h2 : F.Φ mid = ((1 / 2 : ℝ) : ℂ) * F.Φ (p i) + ((1 / 2 : ℝ) : ℂ) * F.Φ (p (i + 1)) :=
      F.Φ_lin (1 / 2) (1 / 2) (p i) (p (i + 1)) (by norm_num)
    rw [← h2]; apply Complex.ext <;> simp [PlanarFrame.Φ, h1, dotV_smul_left]
  rw [hΦ_out] at hge
  have hval : cross2 (F.Φ (p (i + 1)) - F.Φ (p i))
      (((1 + ε : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * F.Φ (p i) +
        ((1 / 2 : ℝ) : ℂ) * F.Φ (p (i + 1))) - F.Φ (p i)) =
      -(ε * cross2 (F.Φ (p i)) (F.Φ (p (i + 1)))) := by
    simp only [cross2, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hval] at hge
  nlinarith [hcross_pos i]

theorem exists_faceSetup (v : V3) (hv : v ∈ C.V) : Nonempty (C.FaceSetup v) := by
  classical
  obtain ⟨F⟩ := C.exists_planarFrame v hv
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := C.exists_face_ball hv
  have hΨ_ball : ∀ z : ℂ, ‖z‖ ≤ ρ → F.Ψ z ∈ C.face v := fun _ hz => C.frame_ball_mem F hρ_ball hz
  have hΦ_ne_zero : ∀ q ∈ C.faceVerts v, F.Φ q ≠ 0 := by
    intro q hq h0
    have hqc : q = C.center v := by rw [← F.Ψ_Φ hq.1.2, h0]; simp [PlanarFrame.Ψ]
    have hp1 := hΨ_ball (ρ : ℂ) (by simp [abs_of_pos hρ_pos])
    have hp2 := hΨ_ball (-(ρ : ℂ)) (by simp [abs_of_pos hρ_pos])
    have hmid : q ∈ openSegment ℝ (F.Ψ (ρ : ℂ)) (F.Ψ (-(ρ : ℂ))) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        rw [hqc]; simp only [PlanarFrame.Ψ, Complex.ofReal_re, Complex.ofReal_im,
          Complex.neg_re, Complex.neg_im, zero_smul, add_zero]; module⟩
    have heq := hq.2 hp1 hp2 hmid
    have hzero : ρ • F.e1 = 0 := by
      have h := congrArg (fun x => x - C.center v) heq
      rw [hqc] at h; simpa [PlanarFrame.Ψ] using h
    have he10 : F.e1 = 0 := (smul_eq_zero.mp hzero).resolve_left hρ_pos.ne'
    have h11 := F.h11
    rw [he10, dotV_zero_left] at h11; norm_num at h11
  have hang_inj := C.face_ang_injOn F hΦ_ne_zero
  let Wfin : Finset V3 := (C.faceVerts_finite v hv).toFinset
  let Angs : Finset ℝ := Wfin.image (fun q => ang (F.Φ q))
  have hcard_eq : Angs.card = Wfin.card :=
    Finset.card_image_of_injOn (fun a ha b hb h =>
      hang_inj ((C.faceVerts_finite v hv).mem_toFinset.mp ha)
        ((C.faceVerts_finite v hv).mem_toFinset.mp hb) h)
  let k := Wfin.card
  have hk_ncard : k = (C.faceVerts v).ncard := (Set.ncard_eq_toFinset_card _ (C.faceVerts_finite v hv)).symm
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hW0 : Wfin = ∅ := Finset.card_eq_zero.mp hk0
    have hemp : C.faceVerts v = ∅ := by
      ext q; rw [← (C.faceVerts_finite v hv).mem_toFinset]; change q ∈ Wfin ↔ q ∈ (∅ : Set V3); rw [hW0]; simp
    have hfe := C.face_eq_convexHull_faceVerts v hv
    rw [hemp, convexHull_empty] at hfe
    have := C.center_mem_face hv; rw [hfe] at this; exact this
  let emb : Fin k ↪o ℝ := Angs.orderEmbOfFin hcard_eq
  have hex_v : ∀ i : Fin k, ∃ q ∈ C.faceVerts v, ang (F.Φ q) = emb i := fun i => by
    obtain ⟨q, hqW, hqang⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem Angs hcard_eq i)
    exact ⟨q, (C.faceVerts_finite v hv).mem_toFinset.mp hqW, hqang⟩
  let pFin : Fin k → V3 := fun i => Classical.choose (hex_v i)
  have hpFin_mem : ∀ i : Fin k, pFin i ∈ C.faceVerts v := fun i => (Classical.choose_spec (hex_v i)).1
  have hpFin_ang : ∀ i : Fin k, ang (F.Φ (pFin i)) = emb i := fun i => (Classical.choose_spec (hex_v i)).2
  let p : ℕ → V3 := fun i => pFin ⟨i % k, Nat.mod_lt i hk_pos⟩
  have hp_per : ∀ i, p (i + k) = p i := fun i => by simp [p, Nat.add_mod_right]
  have hp_mem : ∀ i, p i ∈ C.faceVerts v := fun i => hpFin_mem _
  have hp_inj : ∀ i < k, ∀ j < k, p i = p j → i = j := fun i hi j hj heq => by
    have h1 : ang (F.Φ (p i)) = ang (F.Φ (p j)) := congrArg (fun x => ang (F.Φ x)) heq
    simp only [p, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, hpFin_ang] at h1
    exact congrArg Fin.val (emb.injective h1)
  have hp_surj : ∀ q ∈ C.faceVerts v, ∃ i < k, p i = q := fun q hq => by
    have hmemA : ang (F.Φ q) ∈ Angs :=
      Finset.mem_image.mpr ⟨q, (C.faceVerts_finite v hv).mem_toFinset.mpr hq, rfl⟩
    have hmemR : ang (F.Φ q) ∈ Set.range emb := by
      rwa [Finset.range_orderEmbOfFin Angs hcard_eq]
    obtain ⟨i, hi⟩ := hmemR
    exact ⟨i.1, i.2, hang_inj (hp_mem i.1) hq (by simp only [p, Nat.mod_eq_of_lt i.2, hpFin_ang, hi])⟩
  have hmono_p : ∀ i < k, ∀ j < k, i ≤ j → ang (F.Φ (p i)) ≤ ang (F.Φ (p j)) := fun i hi j hj hij => by
    simp only [p, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, hpFin_ang]; exact emb.monotone hij
  have hstep_pos_lt_pi : ∀ i < k,
      let β := if i + 1 < k then ang (F.Φ (p (i + 1))) - ang (F.Φ (p i))
               else 2 * Real.pi + ang (F.Φ (p 0)) - ang (F.Φ (p i))
      0 < β ∧ β < Real.pi := fun i hi => by
    refine ⟨?_, by_contra fun hge =>
      C.face_step_lt_pi F hk_pos hp_surj hmono_p hρ_pos hΨ_ball hi (not_lt.mp hge)⟩
    split
    · next hlt =>
      simp only [p, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hlt, hpFin_ang]
      exact sub_pos.mpr (emb.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨i + 1, hlt⟩ by simp))
    · linarith [ang_nonneg (F.Φ (p 0)), ang_lt_two_pi (F.Φ (p i))]
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk_le2 : k ≤ 2 := by omega
    have hsum_2pi : ∑ i ∈ Finset.range k,
        (if i + 1 < k then ang (F.Φ (p (i + 1))) - ang (F.Φ (p i))
         else 2 * Real.pi + ang (F.Φ (p 0)) - ang (F.Φ (p i))) = 2 * Real.pi := by
      have h1 : ∀ m : ℕ, 0 < m → m ≤ k →
          ∑ i ∈ Finset.range m, (if i + 1 < k then ang (F.Φ (p (i + 1))) - ang (F.Φ (p i))
            else 2 * Real.pi + ang (F.Φ (p 0)) - ang (F.Φ (p i))) =
            if m < k then ang (F.Φ (p m)) - ang (F.Φ (p 0)) else 2 * Real.pi := by
        intro m; induction m with
        | zero => intro h; omega
        | succ n ih =>
          intro _ hn; rw [Finset.sum_range_succ]
          by_cases hn0 : n = 0
          · subst hn0; simp only [Finset.range_zero, Finset.sum_empty, zero_add]
            split <;> simp_all
          · have hlt' : n < k := by omega
            rw [ih (by omega) (by omega)]; simp only [hlt', ↓reduceIte]; split <;> ring
      simpa using h1 k hk_pos le_rfl
    have hlt_k : ∑ i ∈ Finset.range k,
        (if i + 1 < k then ang (F.Φ (p (i + 1))) - ang (F.Φ (p i))
         else 2 * Real.pi + ang (F.Φ (p 0)) - ang (F.Φ (p i))) < (k : ℝ) * Real.pi := by
      calc _ < ∑ _i ∈ Finset.range k, Real.pi :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk_pos.ne')
              (fun i hi => (hstep_pos_lt_pi i (Finset.mem_range.mp hi)).2)
        _ = (k : ℝ) * Real.pi := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk_le2
    nlinarith [Real.pi_pos]
  have hcross_pos : ∀ i : ℕ, 0 < cross2 (F.Φ (p i)) (F.Φ (p (i + 1))) := by
    intro i
    have hi : i % k < k := Nat.mod_lt i hk_pos
    have hp_i : p i = p (i % k) := by simp [p]
    have hp_i1 : p (i + 1) = p (i % k + 1) := by simp [p, Nat.add_mod]
    rw [hp_i, hp_i1]
    set j := i % k
    have hstep := hstep_pos_lt_pi j hi
    rw [cross2_eq_mul_sin_sub (hΦ_ne_zero _ (hp_mem j)) (hΦ_ne_zero _ (hp_mem (j + 1)))]
    refine mul_pos (mul_pos (norm_pos_iff.mpr (hΦ_ne_zero _ (hp_mem j)))
      (norm_pos_iff.mpr (hΦ_ne_zero _ (hp_mem (j + 1))))) ?_
    by_cases hlt : j + 1 < k
    · simp only [hlt, ↓reduceIte] at hstep
      exact Real.sin_pos_of_pos_of_lt_pi hstep.1 hstep.2
    · have hjk : j + 1 = k := by omega
      have hp0 : p (j + 1) = p 0 := by rw [hjk]; simpa using hp_per 0
      simp only [hlt, ↓reduceIte] at hstep
      rw [hp0, show ang (F.Φ (p 0)) - ang (F.Φ (p j)) =
          (2 * Real.pi + ang (F.Φ (p 0)) - ang (F.Φ (p j))) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi hstep.1 hstep.2
  have hdet_all : ∀ i, 0 < dotV (crossV (C.u v) (p i)) (p (i + 1)) := fun i => by
    rw [F.det_eq (hp_mem i).1.2 (hp_mem (i + 1)).1.2]
    exact hcross_pos i
  have hedge_nonneg : ∀ i, ∀ q ∈ C.face v,
      0 ≤ cross2 (F.Φ (p (i + 1)) - F.Φ (p i)) (F.Φ q - F.Φ (p i)) :=
    C.face_edge_nonneg F hk_pos hp_mem hp_surj hp_per hmono_p hstep_pos_lt_pi hΦ_ne_zero hcross_pos
  have hsupp : ∀ i, ∃ w ∈ C.V, w ≠ v ∧ dotV (C.a w) (p i) = 1 ∧ dotV (C.a w) (p (i + 1)) = 1 :=
    C.face_edge_supp F hp_mem hcross_pos hedge_nonneg
  exact ⟨{
    hv := hv, e1 := F.e1, e2 := F.e2, h11 := F.h11, h22 := F.h22, h33 := F.h33,
    h12 := F.h12, h13 := F.h13, h23 := F.h23, hcr := F.hcr, hcr23 := F.hcr23, hcr31 := F.hcr31,
    k := k, hk := hk3, hk_eq := hk_ncard, p := p, hper := hp_per, hmem := hp_mem,
    hinj := hp_inj, hsurj := hp_surj, hΦ_ne := hΦ_ne_zero, hmono := hmono_p,
    hstep := hstep_pos_lt_pi, hcross_pos := hcross_pos, hdet := hdet_all,
    hedge_nonneg := hedge_nonneg, hsupp := hsupp
  }⟩

end CapConfig
end Kepler.Text.CountSpheres
