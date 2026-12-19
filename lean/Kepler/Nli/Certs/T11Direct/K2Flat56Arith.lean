/-
Kepler.Nli.T11Direct.K2Flat56Arith — Zero-`Taylor*` `2^-56` Arithmetic, `atan`, `sol0`, and `C²` Taylor Foundations.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore
public import Kepler.Text.Local.Scs.MainEstimate
public import Kepler.Text.Local.Scs.AppendixConcl
public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Kepler.Nli.T11Direct.K2Flat56Sound

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)
open Kepler.Nli.Engines.LpCompact
open Filter
open scoped Topology

set_option autoImplicit false

/-! ## 0. Standalone `OxI.QR` / `CBox6` / `FoldF` / `partial1-2` / `atan` / `sol0` Foundations -/

def qrToQ (q : OxI.QR) : ℚ := (q.n : ℚ) / ((q.d : ℚ) + 1)

def boxMem6 (b : CBox6) (x : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 6, (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ)

theorem qrToQ_le_R {a b : OxI.QR} (h : a.le b = true) : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  simp only [OxI.QR.le, decide_eq_true_eq] at h
  unfold qrToQ; push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast h

private theorem qr_mul_dHalf_den (x y : Nat) :
    ((((x + 1) * (y + 1) - 1 + 1) * (1 + 1) - 1 : Nat) : ℚ) + 1 = 2 * (((x : ℚ) + 1) * ((y : ℚ) + 1)) := by
  have hp1 : 1 ≤ (x + 1) * (y + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hnat : ((x + 1) * (y + 1) - 1 + 1) * (1 + 1) - 1 + 1 = 2 * ((x + 1) * (y + 1)) := by omega
  exact_mod_cast hnat

theorem qrMid_toQ (a b : OxI.QR) : qrToQ (qrMid a b) = (qrToQ a + qrToQ b) / 2 := by
  rcases a with ⟨an, ad⟩; rcases b with ⟨bn, bd⟩
  unfold qrMid qrToQ; dsimp only
  split_ifs with hd
  · obtain rfl : ad = bd := by simpa using hd
    have hne : (ad : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  · unfold OxI.QR.add OxI.QR.mul OxI.dHalf; dsimp only
    rw [qr_mul_dHalf_den]; push_cast
    field_simp [show (ad : ℚ) + 1 ≠ 0 by positivity, show (bd : ℚ) + 1 ≠ 0 by positivity]

theorem qrRad_toQ (a b : OxI.QR) : qrToQ (qrRad a b) = (qrToQ b - qrToQ a) / 2 := by
  rcases a with ⟨an, ad⟩; rcases b with ⟨bn, bd⟩
  unfold qrRad qrToQ; dsimp only
  split_ifs with hd
  · obtain rfl : ad = bd := by simpa using hd
    have hne : (ad : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  · unfold OxI.QR.sub OxI.QR.mul OxI.dHalf; dsimp only
    rw [qr_mul_dHalf_den]; push_cast
    field_simp [show (ad : ℚ) + 1 ≠ 0 by positivity, show (bd : ℚ) + 1 ≠ 0 by positivity]

def nthOptF {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthOptF xs k

def idxGetF {α : Type} (prev : List α) (i : Nat) : Option α :=
  nthOptF prev (prev.length - 1 - i)

def FoldF {α β : Type} (step : List β → α → Option β) : List α → List β → Option (List β)
  | [], acc => some acc
  | nd :: rest, acc =>
      match step acc nd with
      | none => none
      | some v => FoldF step rest (v :: acc)

noncomputable def evalFlatFunI (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (qrToQ nd.p0 : ℝ))
  | 1 => if h : nd.a < 6 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match idxGetF prev nd.a, idxGetF prev nd.b with | some A, some B => some (fun x => A x + B x) | _, _ => none
  | 3 => match idxGetF prev nd.a, idxGetF prev nd.b with | some A, some B => some (fun x => A x - B x) | _, _ => none
  | 4 => match idxGetF prev nd.a, idxGetF prev nd.b with | some A, some B => some (fun x => A x * B x) | _, _ => none
  | 5 => match idxGetF prev nd.a with | some A => some (fun x => (A x)⁻¹) | none => none
  | 6 => match idxGetF prev nd.a with | some A => some (fun x => Real.sqrt (A x)) | none => none
  | 7 => match nd.a with
         | 0 => some (fun _ => Real.pi / 2) | 1 => some (fun _ => Real.pi / 4) | 2 => some (fun _ => Real.pi)
         | 3 => some (fun _ => sol0) | 4 => some (fun _ => const1) | 5 => some (fun _ => (25 / 13 : ℝ) * const1)
         | 6 => some (fun _ => Real.sqrt 8) | _ => none
  | 11 => match idxGetF prev nd.a with | some A => some (fun x => Real.arctan (A x)) | none => none
  | _ => none

/-! ### Pure-Mathlib `partial1`, `partial2`, and 2nd-order Taylor identity -/

noncomputable def coord {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1
noncomputable def partial1 {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ := fderiv ℝ f x (coord i)
noncomputable def partial2 {n : ℕ} (j i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ (fun y => partial1 i f y) x (coord j)

theorem contDiffAt_partial1 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) : ContDiffAt ℝ 1 (fun y => partial1 i f y) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem differentiableAt_partial1 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) : DifferentiableAt ℝ (fun y => partial1 i f y) x :=
  (contDiffAt_partial1 hf i).differentiableAt one_ne_zero

theorem partial2_eq_fderiv_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j i : Fin n) :
    partial2 j i f x = fderiv ℝ (fderiv ℝ f) x (coord j) (coord i) := by
  have hc : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa only [partial2, partial1, fderiv_const_apply, Pi.zero_apply, zero_apply, map_zero,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply, zero_add] using
    congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (coord j)) (fderiv_clm_apply hc (differentiableAt_const (c := coord i)))

theorem partial2_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j i : Fin n) : partial2 j i f x = partial2 i j f x := by
  rw [partial2_eq_fderiv_fderiv hf, partial2_eq_fderiv_fderiv hf]
  exact hf.isSymmSndFDerivAt (by simp) (coord j) (coord i)

theorem partial1_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (i : Fin n) :
    partial1 i (fun y => f y + g y) x = partial1 i f x + partial1 i g x := by
  unfold partial1; rw [fderiv_fun_add (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]; rfl

theorem partial1_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (i : Fin n) :
    partial1 i (fun y => f y - g y) x = partial1 i f x - partial1 i g x := by
  unfold partial1; rw [fderiv_fun_sub (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]; rfl

theorem partial1_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (i : Fin n) :
    partial1 i (fun y => f y * g y) x = f x * partial1 i g x + g x * partial1 i f x := by
  unfold partial1; rw [fderiv_fun_mul (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]
  simp only [add_apply, smul_apply, smul_eq_mul]

theorem partial1_comp {n : ℕ} {u : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : ContDiffAt ℝ 1 u (f x)) (hf : ContDiffAt ℝ 1 f x) (i : Fin n) :
    partial1 i (u ∘ f) x = deriv u (f x) * partial1 i f x := by
  unfold partial1; rw [fderiv_comp x (hu.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]

theorem partial2_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (j i : Fin n) :
    partial2 j i (fun y => f y + g y) x = partial2 j i f x + partial2 j i g x := by
  have he : (fun y => partial1 i (fun z => f z + g z) y) =ᶠ[𝓝 x] (fun y => partial1 i f y + partial1 i g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact partial1_add (hyf.of_le (by norm_num)) (hyg.of_le (by norm_num)) i
  unfold partial2; rw [he.fderiv_eq, fderiv_fun_add (differentiableAt_partial1 hf i) (differentiableAt_partial1 hg i)]; rfl

theorem partial2_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (j i : Fin n) :
    partial2 j i (fun y => f y - g y) x = partial2 j i f x - partial2 j i g x := by
  have he : (fun y => partial1 i (fun z => f z - g z) y) =ᶠ[𝓝 x] (fun y => partial1 i f y - partial1 i g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact partial1_sub (hyf.of_le (by norm_num)) (hyg.of_le (by norm_num)) i
  unfold partial2; rw [he.fderiv_eq, fderiv_fun_sub (differentiableAt_partial1 hf i) (differentiableAt_partial1 hg i)]; rfl

theorem partial2_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (j i : Fin n) :
    partial2 j i (fun y => f y * g y) x =
      (f x * partial2 j i g x + partial1 i g x * partial1 j f x) +
        (g x * partial2 j i f x + partial1 i f x * partial1 j g x) := by
  have he : (fun y => partial1 i (fun z => f z * g z) y) =ᶠ[𝓝 x] (fun y => f y * partial1 i g y + g y * partial1 i f y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact partial1_mul (hyf.of_le (by norm_num)) (hyg.of_le (by norm_num)) i
  have hder := ((hf.differentiableAt (by norm_num)).hasFDerivAt.mul (differentiableAt_partial1 hg i).hasFDerivAt).add
    ((hg.differentiableAt (by norm_num)).hasFDerivAt.mul (differentiableAt_partial1 hf i).hasFDerivAt)
  change HasFDerivAt (fun y => f y * partial1 i g y + g y * partial1 i f y) _ x at hder
  unfold partial2; rw [he.fderiv_eq, hder.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; rfl

theorem partial2_comp {n : ℕ} {u : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : ContDiffAt ℝ 2 u (f x)) (hf : ContDiffAt ℝ 2 f x) (j i : Fin n) :
    partial2 j i (u ∘ f) x = (deriv (deriv u) (f x) * partial1 j f x) * partial1 i f x + deriv u (f x) * partial2 j i f x := by
  have he : (fun y => partial1 i (u ∘ f) y) =ᶠ[𝓝 x] (fun y => (deriv u ∘ f) y * partial1 i f y) := by
    filter_upwards [hf.continuousAt (hu.eventually (by norm_num)), hf.eventually (by norm_num)] with y hyu hyf
    change ContDiffAt ℝ 2 u (f y) at hyu
    exact partial1_comp (hyu.of_le (by norm_num)) (hyf.of_le (by norm_num)) i
  have hdu : DifferentiableAt ℝ (deriv u ∘ f) x :=
    ((hu.derivWithin (by norm_num)).differentiableAt one_ne_zero).comp x (hf.differentiableAt (by norm_num))
  have hsec := partial1_comp (hu.derivWithin (by norm_num)) (hf.of_le (by norm_num)) j
  conv_lhs => unfold partial2
  rw [he.fderiv_eq, fderiv_fun_mul hdu (differentiableAt_partial1 hf i)]
  change deriv u (f x) * partial2 j i f x + partial1 i f x * partial1 j (deriv u ∘ f) x = _
  rw [hsec]; ring

theorem clm_apply_eq_sum_coordN {n : Nat} (L : (Fin n → ℝ) →L[ℝ] ℝ) (h : Fin n → ℝ) :
    L h = ∑ i, h i * L (coord i) := by
  have hdecomp : h = ∑ i, h i • coord i := funext fun j => by
    simp only [Finset.sum_apply, Pi.smul_apply, coord, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hdecomp]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [ContinuousLinearMap.map_smul, smul_eq_mul]

theorem taylorN_exact_point {n : Nat} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {c : Fin n → ℝ} (hc : c ∈ D)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hC2 : ∀ x ∈ D, ContDiffAt ℝ 2 f x) {x : Fin n → ℝ} (hx : x ∈ D) :
    ∃ ξ ∈ D, f x = f c + (∑ i, (x i - c i) * partial1 i f c) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, (x i - c i) * (x j - c j) * partial2 j i f ξ := by
  set h : Fin n → ℝ := fun i => x i - c i
  set γ : ℝ → (Fin n → ℝ) := fun t i => c i + t * h i
  set G : ℝ → ℝ := fun t => f (γ t)
  have hγ0 : γ 0 = c := funext fun i => by simp [γ]
  have hγ1 : γ 1 = x := funext fun i => by simp [γ, h]
  have hγγ : γ = fun t => c + t • h := funext fun t => funext fun i => by simp [γ]
  have hγderiv : ∀ t, HasDerivAt γ h t := fun t => by
    rw [hγγ]; exact (((hasDerivAt_id t).smul_const h).const_add c).congr_deriv (by simp)
  have hγmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht => hconv x hx t ht
  have hG2 : ContDiffOn ℝ 2 G (Set.Icc (0 : ℝ) 1) := by
    have hf2 : ContDiffOn ℝ 2 f D := fun y hy => (hC2 y hy).contDiffWithinAt
    have hγ2 : ContDiffOn ℝ 2 γ (Set.Icc (0 : ℝ) 1) := by rw [hγγ]; exact contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
    exact hf2.comp hγ2 hγmem
  have hG1 : ∀ t, γ t ∈ D → HasDerivAt G (∑ i, h i * partial1 i f (γ t)) t := fun t hmem => by
    have hcomp := ((hC2 (γ t) hmem).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγderiv t)
    rw [clm_apply_eq_sum_coordN (fderiv ℝ f (γ t)) h] at hcomp
    exact hcomp
  obtain ⟨ξ, hξ, hLag⟩ := taylor_mean_remainder_lagrange (f := G) (x := 1) (x₀ := 0) (n := 1) (by norm_num)
    (by rw [Set.uIcc_of_le (by norm_num)]; exact hG2.of_le (by norm_num))
    (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact (hG2.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) (uniqueDiffOn_Icc (by norm_num))).mono Set.Ioo_subset_Icc_self)
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hLag
  have hξmem : ξ ∈ Set.Ioo (0 : ℝ) 1 := by rwa [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hξ
  have hd0 : deriv G 0 = ∑ i, h i * partial1 i f c := by have := (hG1 0 (hγ0 ▸ hc)).deriv; rwa [hγ0] at this
  have hdw : derivWithin G (Set.Icc (0 : ℝ) 1) 0 = deriv G 0 := by
    have hset : Set.Icc (0 : ℝ) 1 =ᶠ[𝓝[{(0 : ℝ)}ᶜ] 0] Set.Ici 0 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1))] with y hy
      exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt (Set.mem_Iio.mp hy)⟩⟩
    rw [derivWithin_congr_set' 0 hset]
    have := (hG1 0 (hγ0 ▸ hc)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
    rw [hγ0] at this; exact this.trans hd0.symm
  have hsec : iteratedDerivWithin 2 G (Set.Icc (0 : ℝ) 1) ξ = deriv (deriv G) ξ := by
    have hξc : ContDiffAt ℝ 2 G ξ := (hC2 (γ ξ) (hγmem ξ (Set.Ioo_subset_Icc_self hξmem))).comp ξ (by rw [hγγ]; fun_prop)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) hξc (Set.Ioo_subset_Icc_self hξmem), iteratedDeriv_eq_iterate]; rfl
  have hTaylor : G 1 = G 0 + deriv G 0 + deriv (deriv G) ξ / 2 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, show iteratedDerivWithin (0 + 1) G (Set.Icc 0 1) 0 = deriv G 0 by rw [iteratedDerivWithin_one, hdw], hsec] at hLag
    norm_num at hLag; linarith
  have hd2 : deriv (deriv G) ξ = ∑ i, ∑ j, h i * h j * partial2 j i f (γ ξ) := by
    have hev : deriv G =ᶠ[𝓝 ξ] fun t => ∑ i, h i * partial1 i f (γ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hξmem] with t ht
      exact (hG1 t (hγmem t (Set.Ioo_subset_Icc_self ht))).deriv
    rw [hev.deriv_eq]
    have hstep : ∀ i, HasDerivAt (fun t => h i * partial1 i f (γ t)) (h i * ∑ j, h j * partial2 j i f (γ ξ)) ξ := fun i => by
      have hd := (differentiableAt_partial1 (hC2 (γ ξ) (hγmem ξ (Set.Ioo_subset_Icc_self hξmem))) i).hasFDerivAt.comp_hasDerivAt ξ (hγderiv ξ)
      rw [clm_apply_eq_sum_coordN (fderiv ℝ (fun y => partial1 i f y) (γ ξ)) h] at hd; exact hd.const_mul (h i)
    rw [show (fun t => ∑ i, h i * partial1 i f (γ t)) = ∑ i, fun t => h i * partial1 i f (γ t) from funext fun t => by simp [Finset.sum_apply],
        (HasDerivAt.sum (u := Finset.univ) fun i _ => hstep i).deriv]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  exact ⟨γ ξ, hγmem ξ (Set.Ioo_subset_Icc_self hξmem), by rw [show f x = G 1 by simp [G, hγ1], hTaylor, show G 0 = f c by simp [G, hγ0], hd0, hd2]; ring⟩

/-! ### Pure-Mathlib `atan` Taylor windows & `sol0`/`const1`/`taumX4Atn` identities -/

noncomputable def atanNLo (s : ℝ) : ℝ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13 - s ^ 15 / 15 + s ^ 17 / 17 - s ^ 19 / 19

noncomputable def atanNHi (s : ℝ) : ℝ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13 - s ^ 15 / 15 + s ^ 17 / 17

def atanCoefQ (k : Nat) : ℚ := 1 / ((2 * k + 1 : Nat) : ℚ)

def atanPolyQ (k : Nat) : Nat → ℚ → ℚ
  | 0, _ => 0
  | m + 1, u => atanCoefQ k + (-u) * atanPolyQ (k + 1) m u

def atanNLoQ' (s : ℚ) : ℚ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13 - s ^ 15 / 15 + s ^ 17 / 17 - s ^ 19 / 19

def atanNHiQ' (s : ℚ) : ℚ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13 - s ^ 15 / 15 + s ^ 17 / 17

theorem atanNLoQ'_eq_poly (s : ℚ) : atanNLoQ' s = s * atanPolyQ 0 10 (s * s) := by simp only [atanNLoQ', atanPolyQ, atanCoefQ]; norm_num; ring
theorem atanNHiQ'_eq_poly (s : ℚ) : atanNHiQ' s = s * atanPolyQ 0 9 (s * s) := by simp only [atanNHiQ', atanPolyQ, atanCoefQ]; norm_num; ring
theorem atanNLoQ'_cast (s : ℚ) : ((atanNLoQ' s : ℚ) : ℝ) = atanNLo (s : ℝ) := by unfold atanNLoQ' atanNLo; push_cast; ring
theorem atanNHiQ'_cast (s : ℚ) : ((atanNHiQ' s : ℚ) : ℝ) = atanNHi (s : ℝ) := by unfold atanNHiQ' atanNHi; push_cast; ring

theorem hasDerivAt_pow_div2 (n : ℕ) (hn : 0 < n) (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ n / (n : ℝ)) (x ^ (n - 1)) x := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  exact ((hasDerivAt_pow n x).div_const (n : ℝ)).congr_deriv (by field_simp [hne])

theorem nonneg_of_deriv_nonneg_Ici' {f : ℝ → ℝ} (hC : Continuous f) (hD : Differentiable ℝ f)
    (h0 : f 0 = 0) (hd : ∀ x : ℝ, 0 ≤ deriv f x) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f s := by
  simpa [h0] using monotoneOn_of_deriv_nonneg (convex_Ici _) hC.continuousOn hD.differentiableOn (fun x _ => hd x)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs

private theorem hasDerivAt_atanNHi (x : ℝ) :
    HasDerivAt atanNHi ((((((((1 - x ^ 2 + x ^ 4) - x ^ 6) + x ^ 8) - x ^ 10) + x ^ 12) - x ^ 14) + x ^ 16)) x :=
  ((((((((hasDerivAt_id x).sub (hasDerivAt_pow_div2 3 (by norm_num) x)).add
    (hasDerivAt_pow_div2 5 (by norm_num) x)).sub (hasDerivAt_pow_div2 7 (by norm_num) x)).add
    (hasDerivAt_pow_div2 9 (by norm_num) x)).sub (hasDerivAt_pow_div2 11 (by norm_num) x)).add
    (hasDerivAt_pow_div2 13 (by norm_num) x)).sub (hasDerivAt_pow_div2 15 (by norm_num) x)).add
    (hasDerivAt_pow_div2 17 (by norm_num) x)

theorem atanNLo_le_arctan {s : ℝ} (hs : 0 ≤ s) : atanNLo s ≤ Real.arctan s := by
  have hdiff : Differentiable ℝ atanNLo := by unfold atanNLo; fun_prop
  exact sub_nonneg.mp (nonneg_of_deriv_nonneg_Ici' (Real.continuous_arctan.sub hdiff.continuous)
    (Real.differentiable_arctan.sub hdiff) (by norm_num [atanNLo]) (fun x => by
      have hd : HasDerivAt (Real.arctan - atanNLo)
          (1 / (1 + x ^ 2) - ((((((((1 - x ^ 2 + x ^ 4) - x ^ 6) + x ^ 8) - x ^ 10) + x ^ 12) - x ^ 14) + x ^ 16) - x ^ 18)) x :=
        (Real.hasDerivAt_arctan x).sub ((hasDerivAt_atanNHi x).sub (hasDerivAt_pow_div2 19 (by norm_num) x))
      rw [hd.deriv, show 1 / (1 + x ^ 2) - ((((((((1 - x ^ 2 + x ^ 4) - x ^ 6) + x ^ 8) - x ^ 10) + x ^ 12) - x ^ 14) + x ^ 16) - x ^ 18) =
        x ^ 20 / (1 + x ^ 2) by field_simp [show (1 : ℝ) + x ^ 2 ≠ 0 by positivity]; ring]; positivity) hs)

theorem arctan_le_atanNHi {s : ℝ} (hs : 0 ≤ s) : Real.arctan s ≤ atanNHi s := by
  have hdiff : Differentiable ℝ atanNHi := by unfold atanNHi; fun_prop
  exact sub_nonneg.mp (nonneg_of_deriv_nonneg_Ici' (hdiff.continuous.sub Real.continuous_arctan)
    (hdiff.sub Real.differentiable_arctan) (by norm_num [atanNHi]) (fun x => by
      have hd := (hasDerivAt_atanNHi x).sub (Real.hasDerivAt_arctan x)
      rw [hd.deriv, show ((((((((1 - x ^ 2 + x ^ 4) - x ^ 6) + x ^ 8) - x ^ 10) + x ^ 12) - x ^ 14) + x ^ 16) - 1 / (1 + x ^ 2)) =
        x ^ 18 / (1 + x ^ 2) by field_simp [show (1 : ℝ) + x ^ 2 ≠ 0 by positivity]; ring]; positivity) hs)

theorem atn2_eq_arctan {x y : ℝ} (hx : 0 < x) : atn2 x y = Real.arctan (y / x) := by
  unfold atn2
  split_ifs with h1 h2 h3
  · rfl
  · have hinv := Real.arctan_inv_of_pos (div_pos h2 hx); rw [inv_div] at hinv; linarith
  · have hinv := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos h3 hx); rw [inv_div] at hinv; linarith
  · have hy0 : y = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h3)
    subst hy0; simp at h1; linarith

theorem sol0_eq_arctan : sol0 = Real.pi / 2 - 3 * Real.arctan (1 / Real.sqrt 8) := by
  have hs8 : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have harc : Real.arccos (1 / 3 : ℝ) = Real.pi / 2 - Real.arctan (1 / Real.sqrt 8) := by
    have hcos : Real.cos (Real.pi / 2 - Real.arctan (1 / Real.sqrt 8)) = 1 / 3 := by
      rw [Real.cos_pi_div_two_sub, Real.sin_arctan,
          show (1 : ℝ) + (1 / Real.sqrt 8) ^ 2 = (3 / Real.sqrt 8) ^ 2 by rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
          Real.sqrt_sq (by positivity)]
      field_simp [ne_of_gt hs8]
    rw [← hcos, Real.arccos_cos (by linarith [Real.arctan_lt_pi_div_two (1 / Real.sqrt 8)])
      (by linarith [Real.arctan_pos.mpr (div_pos one_pos hs8), Real.pi_pos])]
  unfold sol0; rw [harc]; ring

theorem solY_two_eq_sol0 : solY 2 2 2 2 2 2 = sol0 := by
  have hs8 : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (4 * (2 * 2) * deltaX (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2)) = 16 * Real.sqrt 8 := by
    rw [show 4 * (2 * 2 : ℝ) * deltaX (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = (16 * Real.sqrt 8) ^ 2 by
      unfold deltaX; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
  have hdih : dihY 2 2 2 2 2 2 = Real.pi / 2 - Real.arctan (1 / Real.sqrt 8) := by
    unfold dihY dihXf
    rw [atn2_eq_arctan (by rw [hsq]; positivity), hsq, show deltaX4 (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = 16 by unfold deltaX4; norm_num,
        show (-16 : ℝ) / (16 * Real.sqrt 8) = -(1 / Real.sqrt 8) by field_simp [ne_of_gt hs8], Real.arctan_neg]; ring
  unfold solY; rw [hdih, sol0_eq_arctan]; ring

theorem const1_eq_sol0_div_pi : const1 = sol0 / Real.pi := by unfold const1; rw [solY_two_eq_sol0]
theorem one_add_const1_mul_pi : (1 + const1) * Real.pi = Real.pi + sol0 := by rw [const1_eq_sol0_div_pi]; field_simp [Real.pi_ne_zero]

theorem sol0_bounds :
    (39724313675525148 : ℝ) / (pS56 : ℝ) ≤ sol0 ∧ sol0 ≤ (39724313963755525 : ℝ) / (pS56 : ℝ) := by
  have hs8_pos : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hs8_lo : (28284271247 / 10000000000 : ℝ) ≤ Real.sqrt 8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs8_hi : Real.sqrt 8 ≤ (28284271248 / 10000000000 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ha_lo : atanNLo (10000000000 / 28284271248 : ℝ) ≤ Real.arctan (1 / Real.sqrt 8) :=
    le_trans (atanNLo_le_arctan (by norm_num)) (Real.arctan_mono (by rw [div_le_div_iff₀ (by norm_num) hs8_pos]; linarith))
  have ha_hi : Real.arctan (1 / Real.sqrt 8) ≤ atanNHi (10000000000 / 28284271247 : ℝ) :=
    le_trans (Real.arctan_mono (by rw [div_le_div_iff₀ hs8_pos (by norm_num)]; linarith)) (arctan_le_atanNHi (by norm_num))
  have hnum_lo : (39724313675525148 : ℝ) / (pS56 : ℝ) ≤ (3.14159265358979323846 : ℝ) / 2 - 3 * atanNHi (10000000000 / 28284271247 : ℝ) := by
    norm_num [pS56, atanNHi]
  have hnum_hi : (3.14159265358979323847 : ℝ) / 2 - 3 * atanNLo (10000000000 / 28284271248 : ℝ) ≤ (39724313963755525 : ℝ) / (pS56 : ℝ) := by
    norm_num [pS56, atanNLo]
  rw [sol0_eq_arctan]; exact ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

theorem sol0_pos : (0 : ℝ) < sol0 := by
  have : (0 : ℝ) < (39724313675525148 : ℝ) / (pS56 : ℝ) := by norm_num [pS56]
  linarith [sol0_bounds.1]

theorem const1_pos : (0 : ℝ) < const1 := by rw [const1_eq_sol0_div_pi]; exact div_pos sol0_pos Real.pi_pos

noncomputable def taumX4Atn (y1 y2 y3 y5 y6 t : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let cLy := const1 * (25 / 13 : ℝ)
  let rho1 := 1 + cLy * (y1 - 2); let rho2 := 1 + cLy * (y2 - 2); let rho3 := 1 + cLy * (y3 - 2)
  let d1 := Real.pi / 2 + Real.arctan (-(deltaX4 x1 x2 x3 t x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 t x5 x6))
  let d2 := Real.pi / 2 + Real.arctan (-(deltaX4 x2 x3 x1 x5 x6 t) / Real.sqrt (4 * x2 * deltaX x1 x2 x3 t x5 x6))
  let d3 := Real.pi / 2 + Real.arctan (-(deltaX4 x3 x1 x2 x6 t x5) / Real.sqrt (4 * x3 * deltaX x1 x2 x3 t x5 x6))
  rho1 * d1 + rho2 * d2 + rho3 * d3 - (1 + const1) * Real.pi

theorem taumX4Atn_eq_taum {y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    taumX4Atn y1 y2 y3 y5 y6 (y4 * y4) = taum y1 y2 y3 y4 y5 y6 := by
  have hD2 : deltaX (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) = deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold deltaX; ring
  have hD3 : deltaX (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5) = deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold deltaX; ring
  unfold taum solY lnazim ly taumX4Atn dihY dihXf
  rw [hD2, hD3, atn2_eq_arctan (Real.sqrt_pos.mpr (by positivity)),
      atn2_eq_arctan (Real.sqrt_pos.mpr (by positivity)),
      atn2_eq_arctan (Real.sqrt_pos.mpr (by positivity))]
  norm_num; ring

/-! ## 1. Elementary `2^56` Arithmetic & `fqiMem` Lemmas -/

theorem f56_pS_pos_I : (0 : Int) < pS56 := by decide
theorem f56_pS_pos_R : (0 : ℝ) < (pS56 : ℝ) := by norm_num [pS56]
theorem f56_cholSL_pos_I : (0 : Int) < cholSL56 := by decide
theorem f56_cholSL_pos_R : (0 : ℝ) < (cholSL56 : ℝ) := by norm_num [cholSL56]
theorem f56_cholSL_sq : (cholSL56 : ℝ) * (cholSL56 : ℝ) = (pS56 : ℝ) := by norm_num [cholSL56, pS56]
theorem f56_pS56Sq_R : (pS56Sq : ℝ) = (pS56 : ℝ) * (pS56 : ℝ) := by norm_num [pS56Sq, pS56]
theorem f56_pS56Cube_R : (pS56Cube : ℝ) = (pS56 : ℝ) * (pS56 : ℝ) * (pS56 : ℝ) := by norm_num [pS56Cube, pS56]
theorem f56_cholTwoPS2_pos_I : (0 : Int) < cholTwoPS2_56 := by decide
theorem f56_cholTwoPS2_R : (cholTwoPS2_56 : ℝ) = 2 * (pS56 : ℝ) * (pS56 : ℝ) := by norm_num [cholTwoPS2_56, pS56]

theorem f56_ediv_le (a b : Int) (hb : 0 < b) : ((Int.ediv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hmul : b * (a.ediv b) ≤ a := by
    have hrem : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    have hmod : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  rw [le_div_iff₀ (by exact_mod_cast hb)]; exact_mod_cast (by linarith : (a.ediv b) * b ≤ a)

theorem f56_div_le_neg_ediv (a b : Int) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((-Int.ediv (-a) b : Int) : ℝ) := by
  have h := f56_ediv_le (-a) b hb; push_cast at h ⊢; rw [neg_div] at h; linarith

theorem f56_div_le_fCeilDiv (a b : Int) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((fCeilDiv a b : Int) : ℝ) := by
  unfold fCeilDiv
  have hmul : a ≤ b * ((a + b - 1).ediv b) := by
    have hrem : b * ((a + b - 1).ediv b) + (a + b - 1).emod b = a + b - 1 := Int.mul_ediv_add_emod (a + b - 1) b
    have hmod : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  rw [div_le_iff₀ (by exact_mod_cast hb)]; exact_mod_cast (by linarith : a ≤ ((a + b - 1).ediv b) * b)

theorem f56_pFloor56_le (n : Int) : ((pFloor56 n : Int) : ℝ) ≤ (n : ℝ) / (pS56 : ℝ) := f56_ediv_le n pS56 f56_pS_pos_I
theorem f56_div_le_pCeil56 (n : Int) : (n : ℝ) / (pS56 : ℝ) ≤ ((pCeil56 n : Int) : ℝ) := f56_div_le_neg_ediv n pS56 f56_pS_pos_I

/-- Real membership in a `2^-56`-scaled `FQI` interval. -/
def fqiMem (I : FQI) (v : ℝ) : Prop := (I.lo : ℝ) / (pS56 : ℝ) ≤ v ∧ v ≤ (I.hi : ℝ) / (pS56 : ℝ)

theorem fqiMem_lo_le_hi {I : FQI} {v : ℝ} (h : fqiMem I v) : I.lo ≤ I.hi := by
  exact_mod_cast (div_le_div_iff_of_pos_right f56_pS_pos_R).mp (le_trans h.1 h.2)

theorem fqiMem_zero : fqiMem fqiZero 0 := by unfold fqiMem fqiZero; simp
theorem fqiMem_one : fqiMem fqiOne 1 := by unfold fqiMem fqiOne; simp [div_self (ne_of_gt f56_pS_pos_R)]

theorem fqiMem_eq_zero_of_isZero {I : FQI} {v : ℝ} (hz : (I.lo == 0 && I.hi == 0) = true) (hv : fqiMem I v) : v = 0 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  unfold fqiMem at hv; rw [hz.1, hz.2] at hv; simp at hv; linarith

theorem fqiMem_packQR56 (q : OxI.QR) : fqiMem (fPackQR56 q) (qrToQ q : ℝ) := by
  have hdenI : (0 : Int) < (q.d : Int) + 1 := by omega
  have hpS := f56_pS_pos_R
  have hlo := f56_ediv_le (q.n * pS56) ((q.d : Int) + 1) hdenI
  have hhi := f56_div_le_neg_ediv (q.n * pS56) ((q.d : Int) + 1) hdenI
  push_cast at hlo hhi
  have hrw : ((q.n : ℝ) * (pS56 : ℝ) / ((q.d : ℝ) + 1)) / (pS56 : ℝ) = (qrToQ q : ℝ) := by
    unfold qrToQ; push_cast; field_simp [ne_of_gt hpS, show (q.d : ℝ) + 1 ≠ 0 by positivity]
  unfold fqiMem fPackQR56; dsimp only; push_cast
  exact ⟨by linarith [div_le_div_of_nonneg_right hlo hpS.le], by linarith [div_le_div_of_nonneg_right hhi hpS.le]⟩

theorem fqiMem_packQI56 {lo hi : OxI.QR} {v : ℝ} (hlo : (qrToQ lo : ℝ) ≤ v) (hhi : v ≤ (qrToQ hi : ℝ)) :
    fqiMem (fPackQI56 lo hi) v := ⟨le_trans (fqiMem_packQR56 lo).1 hlo, le_trans hhi (fqiMem_packQR56 hi).2⟩

theorem fPackQRUp56_ge (q : OxI.QR) : (qrToQ q : ℝ) ≤ (fPackQRUp56 q : ℝ) / (pS56 : ℝ) := (fqiMem_packQR56 q).2

theorem fqiMem_add {I J : FQI} {a b : ℝ} (ha : fqiMem I a) (hb : fqiMem J b) : fqiMem (fAdd I J) (a + b) := by
  unfold fAdd; split_ifs with hI hJ
  · rw [fqiMem_eq_zero_of_isZero hI ha, zero_add]; exact hb
  · rw [fqiMem_eq_zero_of_isZero hJ hb, add_zero]; exact ha
  · unfold fqiMem at ha hb ⊢; push_cast; rw [add_div, add_div]; exact ⟨by linarith, by linarith⟩

theorem fqiMem_neg {I : FQI} {a : ℝ} (ha : fqiMem I a) : fqiMem (fNeg I) (-a) := by
  unfold fqiMem at ha ⊢; unfold fNeg; push_cast; rw [neg_div, neg_div]; exact ⟨by linarith, by linarith⟩

theorem fqiMem_sub {I J : FQI} {a b : ℝ} (ha : fqiMem I a) (hb : fqiMem J b) : fqiMem (fSub I J) (a - b) := by
  unfold fSub; split_ifs with hJ hI
  · rw [fqiMem_eq_zero_of_isZero hJ hb, sub_zero]; exact ha
  · rw [fqiMem_eq_zero_of_isZero hI ha, zero_sub]; exact fqiMem_neg hb
  · unfold fqiMem at ha hb ⊢; push_cast; rw [sub_div, sub_div]; exact ⟨by linarith, by linarith⟩

theorem fqiMem_dbl {I : FQI} {a : ℝ} (ha : fqiMem I a) : fqiMem (fDbl I) (a + a) := by
  unfold fqiMem at ha ⊢; unfold fDbl; push_cast; rw [add_div, add_div]; exact ⟨by linarith, by linarith⟩

theorem fqiMem_iabs {I : FQI} {v : ℝ} (hv : fqiMem I v) : |v| ≤ (fIabs I : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R; unfold fIabs; split_ifs with hle
  · have h1 := div_le_div_of_nonneg_right (show (I.hi : ℝ) ≤ -(I.lo : ℝ) by exact_mod_cast hle) hpS.le
    rw [Int.cast_neg, neg_div, abs_le]; rw [neg_div] at h1; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · have h1 := div_le_div_of_nonneg_right (show -(I.lo : ℝ) ≤ (I.hi : ℝ) by exact_mod_cast le_of_not_ge hle) hpS.le
    rw [abs_le]; rw [neg_div] at h1; exact ⟨by linarith [hv.1], hv.2⟩

theorem fMulUp_ge {w x : Int} (hw : 0 ≤ w) (hx : 0 ≤ x) :
    ((w : ℝ) / (pS56 : ℝ)) * ((x : ℝ) / (pS56 : ℝ)) ≤ (fMulUp w x : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R; unfold fMulUp; split_ifs with hz
  · simp only [Bool.or_eq_true, beq_iff_eq] at hz; rcases hz with rfl | rfl <;> simp
  · have hc := f56_div_le_pCeil56 (w * x); push_cast at hc
    have hd := div_le_div_of_nonneg_right hc hpS.le
    have : ((w : ℝ) * (x : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = ((w : ℝ) / (pS56 : ℝ)) * ((x : ℝ) / (pS56 : ℝ)) := by ring
    linarith

theorem fqiMem_mul_aux {lo hi : Int} {a b : ℝ}
    (hlo : (lo : ℝ) ≤ a * b * ((pS56 : ℝ) * (pS56 : ℝ)))
    (hhi : a * b * ((pS56 : ℝ) * (pS56 : ℝ)) ≤ (hi : ℝ)) :
    fqiMem ⟨pFloor56 lo, pCeil56 hi⟩ (a * b) := by
  have hpS := f56_pS_pos_R; have hpS2 : (0 : ℝ) < (pS56 : ℝ) * (pS56 : ℝ) := mul_pos hpS hpS
  have hf := div_le_div_of_nonneg_right (f56_pFloor56_le lo) hpS.le
  have hc := div_le_div_of_nonneg_right (f56_div_le_pCeil56 hi) hpS.le
  have h1 := (div_le_iff₀ hpS2).mpr hlo; have h2 := (le_div_iff₀ hpS2).mpr hhi
  rw [div_div] at hf hc; exact ⟨le_trans hf h1, le_trans h2 hc⟩

theorem fqiMem_mul {I J : FQI} {a b : ℝ} (ha : fqiMem I a) (hb : fqiMem J b) : fqiMem (fMul I J) (a * b) := by
  have hpS := f56_pS_pos_R
  have haS : (I.lo : ℝ) ≤ a * pS56 ∧ a * pS56 ≤ (I.hi : ℝ) := ⟨(div_le_iff₀ hpS).mp ha.1, (le_div_iff₀ hpS).mp ha.2⟩
  have hbS : (J.lo : ℝ) ≤ b * pS56 ∧ b * pS56 ≤ (J.hi : ℝ) := ⟨(div_le_iff₀ hpS).mp hb.1, (le_div_iff₀ hpS).mp hb.2⟩
  have hprod : a * b * ((pS56 : ℝ) * (pS56 : ℝ)) = (a * pS56) * (b * pS56) := by ring
  unfold fMul; split_ifs with hz hj0 hi0 hi1 hj1 hi0' hi1' hi0'' hi1''
  · rcases Bool.or_eq_true _ _ |>.mp hz with hI | hJ
    · rw [fqiMem_eq_zero_of_isZero hI ha, zero_mul]; exact fqiMem_zero
    · rw [fqiMem_eq_zero_of_isZero hJ hb, mul_zero]; exact fqiMem_zero
  · exact fqiMem_mul_aux
      (by push_cast; rw [hprod]; exact mul_le_mul haS.1 hbS.1 (by exact_mod_cast hj0) (le_trans (by exact_mod_cast hi0) haS.1))
      (by push_cast; rw [hprod]; exact mul_le_mul haS.2 hbS.2 (le_trans (by exact_mod_cast hj0) hbS.1) (le_trans (by exact_mod_cast hi0) (le_trans haS.1 haS.2)))
  · exact fqiMem_mul_aux
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (I.hi : ℝ) ≤ 0 by exact_mod_cast hi1, show (0 : ℝ) ≤ J.lo by exact_mod_cast hj0])
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (I.hi : ℝ) ≤ 0 by exact_mod_cast hi1, show (0 : ℝ) ≤ J.lo by exact_mod_cast hj0])
  · exact fqiMem_mul_aux
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (I.lo : ℝ) < 0 by exact_mod_cast lt_of_not_ge hi0, show (0 : ℝ) < I.hi by exact_mod_cast lt_of_not_ge hi1, show (0 : ℝ) ≤ J.lo by exact_mod_cast hj0])
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (I.lo : ℝ) < 0 by exact_mod_cast lt_of_not_ge hi0, show (0 : ℝ) < I.hi by exact_mod_cast lt_of_not_ge hi1, show (0 : ℝ) ≤ J.lo by exact_mod_cast hj0])
  · exact fqiMem_mul_aux
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (0 : ℝ) ≤ I.lo by exact_mod_cast hi0', show (J.hi : ℝ) ≤ 0 by exact_mod_cast hj1])
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (0 : ℝ) ≤ I.lo by exact_mod_cast hi0', show (J.hi : ℝ) ≤ 0 by exact_mod_cast hj1])
  · exact fqiMem_mul_aux
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (I.hi : ℝ) ≤ 0 by exact_mod_cast hi1', show (J.hi : ℝ) ≤ 0 by exact_mod_cast hj1])
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (I.hi : ℝ) ≤ 0 by exact_mod_cast hi1', show (J.hi : ℝ) ≤ 0 by exact_mod_cast hj1])
  · exact fqiMem_mul_aux
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (I.lo : ℝ) < 0 by exact_mod_cast lt_of_not_ge hi0', show (0 : ℝ) < I.hi by exact_mod_cast lt_of_not_ge hi1', show (J.hi : ℝ) ≤ 0 by exact_mod_cast hj1])
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (I.lo : ℝ) < 0 by exact_mod_cast lt_of_not_ge hi0', show (0 : ℝ) < I.hi by exact_mod_cast lt_of_not_ge hi1', show (J.hi : ℝ) ≤ 0 by exact_mod_cast hj1])
  · exact fqiMem_mul_aux
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (0 : ℝ) ≤ I.lo by exact_mod_cast hi0'', show (J.lo : ℝ) < 0 by exact_mod_cast lt_of_not_ge hj0, show (0 : ℝ) < J.hi by exact_mod_cast lt_of_not_ge hj1])
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (0 : ℝ) ≤ I.lo by exact_mod_cast hi0'', show (J.lo : ℝ) < 0 by exact_mod_cast lt_of_not_ge hj0, show (0 : ℝ) < J.hi by exact_mod_cast lt_of_not_ge hj1])
  · exact fqiMem_mul_aux
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (I.hi : ℝ) ≤ 0 by exact_mod_cast hi1'', show (J.lo : ℝ) < 0 by exact_mod_cast lt_of_not_ge hj0, show (0 : ℝ) < J.hi by exact_mod_cast lt_of_not_ge hj1])
      (by push_cast; rw [hprod]; nlinarith only [haS.1, haS.2, hbS.1, hbS.2, show (I.hi : ℝ) ≤ 0 by exact_mod_cast hi1'', show (J.lo : ℝ) < 0 by exact_mod_cast lt_of_not_ge hj0, show (0 : ℝ) < J.hi by exact_mod_cast lt_of_not_ge hj1])
  · have hj0R : (J.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hj0
    have hj1R : (0 : ℝ) < J.hi := by exact_mod_cast lt_of_not_ge hj1
    have hi0R : (I.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hi0''
    have hi1R : (0 : ℝ) < I.hi := by exact_mod_cast lt_of_not_ge hi1''
    refine fqiMem_mul_aux ?_ ?_
    · rw [Int.cast_min, Int.cast_mul, Int.cast_mul, hprod]
      by_cases hs : 0 ≤ a * pS56
      · exact le_trans (min_le_right _ _) (by nlinarith only [haS.1, haS.2, hbS.1, hbS.2, hs, hj0R, hi1R])
      · exact le_trans (min_le_left _ _) (by nlinarith only [haS.1, haS.2, hbS.1, hbS.2, hs, hi0R, hj1R])
    · rw [Int.cast_max, Int.cast_mul, Int.cast_mul, hprod]
      by_cases hs : 0 ≤ a * pS56
      · exact le_trans (by nlinarith only [haS.1, haS.2, hbS.1, hbS.2, hs, hj1R, hi1R]) (le_max_right _ _)
      · exact le_trans (by nlinarith only [haS.1, haS.2, hbS.1, hbS.2, hs, hi0R, hj0R]) (le_max_left _ _)

theorem fqiMem_inv {I : FQI} {v : ℝ} (hok : fInvOK I = true) (hv : fqiMem I v) : v ≠ 0 ∧ fqiMem (fInv I) v⁻¹ := by
  have hpS := f56_pS_pos_R; have hle := fqiMem_lo_le_hi hv
  simp only [fInvOK, Bool.or_eq_true, decide_eq_true_eq] at hok
  unfold fInv; split_ifs with hpos
  · have hhiI : 0 < I.hi := lt_of_lt_of_le hpos hle
    have hloR : (0 : ℝ) < I.lo := by exact_mod_cast hpos
    have hhiR : (0 : ℝ) < I.hi := by exact_mod_cast hhiI
    have hv_pos : 0 < v := lt_of_lt_of_le (div_pos hloR hpS) hv.1
    have hf := div_le_div_of_nonneg_right (f56_ediv_le pS56Sq I.hi hhiI) hpS.le
    have hc := div_le_div_of_nonneg_right (f56_div_le_fCeilDiv pS56Sq I.lo hpos) hpS.le
    rw [f56_pS56Sq_R, show ((pS56 : ℝ) * pS56 / I.hi) / pS56 = pS56 / I.hi by field_simp [ne_of_gt hpS, ne_of_gt hhiR]] at hf
    rw [f56_pS56Sq_R, show ((pS56 : ℝ) * pS56 / I.lo) / pS56 = pS56 / I.lo by field_simp [ne_of_gt hpS, ne_of_gt hloR]] at hc
    exact ⟨ne_of_gt hv_pos,
      le_trans hf (by rw [inv_eq_one_div, div_le_div_iff₀ hhiR hv_pos]; linarith [(le_div_iff₀ hpS).mp hv.2]),
      le_trans (by rw [inv_eq_one_div, div_le_div_iff₀ hv_pos hloR]; linarith [(div_le_iff₀ hpS).mp hv.1]) hc⟩
  · have hneg : I.hi < 0 := hok.resolve_left hpos
    have hloI : I.lo < 0 := lt_of_le_of_lt hle hneg
    have hloR : (I.lo : ℝ) < 0 := by exact_mod_cast hloI
    have hhiR : (I.hi : ℝ) < 0 := by exact_mod_cast hneg
    have hv_neg : v < 0 := lt_of_le_of_lt hv.2 (div_neg_of_neg_of_pos hhiR hpS)
    have hf := div_le_div_of_nonneg_right (f56_ediv_le (-pS56Sq) (-I.hi) (by omega)) hpS.le
    have hc := div_le_div_of_nonneg_right (f56_div_le_fCeilDiv (-pS56Sq) (-I.lo) (by omega)) hpS.le
    push_cast at hf hc
    rw [f56_pS56Sq_R, show (-((pS56 : ℝ) * pS56) / -I.hi) / pS56 = pS56 / I.hi by field_simp [ne_of_gt hpS, ne_of_lt hhiR]] at hf
    rw [f56_pS56Sq_R, show (-((pS56 : ℝ) * pS56) / -I.lo) / pS56 = pS56 / I.lo by field_simp [ne_of_gt hpS, ne_of_lt hloR]] at hc
    refine ⟨ne_of_lt hv_neg, le_trans hf ?_, le_trans ?_ hc⟩
    · rw [inv_eq_one_div]; have h1 : (1 / v - pS56 / I.hi) * (v * I.hi) = I.hi - v * pS56 := by field_simp [ne_of_lt hv_neg, ne_of_lt hhiR]
      nlinarith only [h1, (le_div_iff₀ hpS).mp hv.2, mul_pos_of_neg_of_neg hv_neg hhiR]
    · rw [inv_eq_one_div]; have h1 : (pS56 / I.lo - 1 / v) * (v * I.lo) = v * pS56 - I.lo := by field_simp [ne_of_lt hv_neg, ne_of_lt hloR]
      nlinarith only [h1, (div_le_iff₀ hpS).mp hv.1, mul_pos_of_neg_of_neg hv_neg hloR]

theorem fSqrtBracket56_sound {I U : FQI} {lo hi : OxI.QR} {v : ℝ}
    (hok : fSqrtBracket56 I lo hi = some U) (hv : fqiMem I v) : 0 < v ∧ fqiMem U (Real.sqrt v) := by
  have hpS := f56_pS_pos_R; unfold fSqrtBracket56 at hok
  split at hok
  · rename_i hpre; dsimp only at hok
    set sLo := if (fPackQI56 lo hi).lo * (fPackQI56 lo hi).lo ≤ I.lo * pS56 then (fPackQI56 lo hi).lo else (fPackQI56 lo hi).lo - 65536
    set sHi := if I.hi * pS56 ≤ (fPackQI56 lo hi).hi * (fPackQI56 lo hi).hi then (fPackQI56 lo hi).hi else (fPackQI56 lo hi).hi + 65536
    split at hok
    · rename_i hpost; injection hok with hU; subst hU
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre hpost
      obtain ⟨⟨⟨hIpos, _⟩, _⟩, _⟩ := hpre; obtain ⟨⟨⟨hsLoPos, hsLe⟩, hsLoSq⟩, hsHiSq⟩ := hpost
      have hsLoSqR : (sLo : ℝ) * sLo ≤ I.lo * pS56 := by exact_mod_cast hsLoSq
      have hsHiSqR : (I.hi : ℝ) * pS56 ≤ sHi * sHi := by exact_mod_cast hsHiSq
      refine ⟨lt_of_lt_of_le (div_pos (by exact_mod_cast hIpos) hpS) hv.1,
        Real.le_sqrt_of_sq_le (le_trans (by rw [sq, div_mul_div_comm, div_le_div_iff₀ (mul_pos hpS hpS) hpS]; nlinarith only [hsLoSqR, hpS]) hv.1),
        (Real.sqrt_le_left (div_nonneg (by exact_mod_cast le_of_lt (lt_of_lt_of_le hsLoPos hsLe)) hpS.le)).mpr
          (le_trans hv.2 (by rw [sq, div_mul_div_comm, div_le_div_iff₀ hpS (mul_pos hpS hpS)]; nlinarith only [hsHiSqR, hpS]))⟩
    · cases hok
  · cases hok

/-! ### `2^56` `atan` Value & Derivative Soundness -/

theorem fAtanCoef_mem (k : Nat) (hk : k < 10) : fqiMem (fAtanCoef k) ((atanCoefQ k : ℚ) : ℝ) := by
  unfold fqiMem fAtanCoef atanCoefQ
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => norm_num [pS56] | _ + 10 => omega

theorem fAtanPoly_mem : ∀ (m k : Nat) (U : FQI) (u : ℚ),
    k + m ≤ 10 → fqiMem U (u : ℝ) → fqiMem (fAtanPoly k m U) ((atanPolyQ k m u : ℚ) : ℝ)
  | 0, _, _, _, _, _ => by simp [fAtanPoly, atanPolyQ, fqiMem_zero]
  | m + 1, k, U, u, hkm, hU => by
      simp only [fAtanPoly, atanPolyQ, Rat.cast_add, Rat.cast_mul, Rat.cast_neg]
      exact fqiMem_add (fAtanCoef_mem k (by omega)) (fqiMem_mul (fqiMem_neg hU) (fAtanPoly_mem m (k + 1) U u (by omega) hU))

theorem fAtanLoPoly_le {s : Int} (hs : 0 ≤ s) : ((fAtanLoPoly s : Int) : ℝ) / (pS56 : ℝ) ≤ Real.arctan ((s : ℝ) / (pS56 : ℝ)) := by
  set q : ℚ := (s : ℚ) / pS56; have hqR : (q : ℝ) = (s : ℝ) / pS56 := by simp [q]
  have hS : fqiMem ⟨s, s⟩ (q : ℝ) := by unfold fqiMem; rw [hqR]; exact ⟨le_rfl, le_rfl⟩
  have hM := fqiMem_mul hS (fAtanPoly_mem 10 0 (fMul ⟨s, s⟩ ⟨s, s⟩) (q * q) (by omega) (by rw [Rat.cast_mul]; exact fqiMem_mul hS hS))
  rw [← Rat.cast_mul, ← atanNLoQ'_eq_poly, atanNLoQ'_cast, hqR] at hM
  exact le_trans hM.1 (atanNLo_le_arctan (div_nonneg (by exact_mod_cast hs) f56_pS_pos_R.le))

theorem fAtanHiPoly_ge {s : Int} (hs : 0 ≤ s) : Real.arctan ((s : ℝ) / (pS56 : ℝ)) ≤ ((fAtanHiPoly s : Int) : ℝ) / (pS56 : ℝ) := by
  set q : ℚ := (s : ℚ) / pS56; have hqR : (q : ℝ) = (s : ℝ) / pS56 := by simp [q]
  have hS : fqiMem ⟨s, s⟩ (q : ℝ) := by unfold fqiMem; rw [hqR]; exact ⟨le_rfl, le_rfl⟩
  have hM := fqiMem_mul hS (fAtanPoly_mem 9 0 (fMul ⟨s, s⟩ ⟨s, s⟩) (q * q) (by omega) (by rw [Rat.cast_mul]; exact fqiMem_mul hS hS))
  rw [← Rat.cast_mul, ← atanNHiQ'_eq_poly, atanNHiQ'_cast, hqR] at hM
  exact le_trans (arctan_le_atanNHi (div_nonneg (by exact_mod_cast hs) f56_pS_pos_R.le)) hM.2

theorem fHalfPi_bounds : (fHalfPiLo : ℝ) / (pS56 : ℝ) ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ (fHalfPiHi : ℝ) / (pS56 : ℝ) :=
  ⟨by linarith [show (fHalfPiLo : ℝ) / pS56 ≤ (3.14159265358979323846 : ℝ) / 2 by norm_num [fHalfPiLo, pS56], Real.pi_gt_d20],
   by linarith [show (3.14159265358979323847 : ℝ) / 2 ≤ (fHalfPiHi : ℝ) / pS56 by norm_num [fHalfPiHi, pS56], Real.pi_lt_d20]⟩

private theorem atan_inv_ceil_hi {k : Int} (hk : 0 < k) :
    Real.arctan (((k : ℝ) / pS56)⁻¹) ≤ (fAtanHiPoly (fCeilDiv pS56Sq k) : ℝ) / pS56 := by
  have hpS := f56_pS_pos_R; have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hc := f56_div_le_fCeilDiv pS56Sq k hk; rw [f56_pS56Sq_R] at hc
  have hnn : 0 ≤ fCeilDiv pS56Sq k := by exact_mod_cast le_trans (by positivity : (0 : ℝ) ≤ _) hc
  have hinv : ((k : ℝ) / pS56)⁻¹ ≤ (fCeilDiv pS56Sq k : ℝ) / pS56 := by
    have hd := div_le_div_of_nonneg_right hc hpS.le
    rw [show ((pS56 : ℝ) * pS56 / k) / pS56 = ((k : ℝ) / pS56)⁻¹ by field_simp [ne_of_gt hpS, ne_of_gt hkR]] at hd; exact hd
  exact le_trans (Real.arctan_mono hinv) (fAtanHiPoly_ge hnn)

private theorem atan_inv_floor_lo {k : Int} (hk : 0 < k) :
    (fAtanLoPoly (Int.ediv pS56Sq k) : ℝ) / pS56 ≤ Real.arctan (((k : ℝ) / pS56)⁻¹) := by
  have hpS := f56_pS_pos_R; have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hf := f56_ediv_le pS56Sq k hk; rw [f56_pS56Sq_R] at hf
  have hinv : (Int.ediv pS56Sq k : ℝ) / pS56 ≤ ((k : ℝ) / pS56)⁻¹ := by
    have hd := div_le_div_of_nonneg_right hf hpS.le
    rw [show ((pS56 : ℝ) * pS56 / k) / pS56 = ((k : ℝ) / pS56)⁻¹ by field_simp [ne_of_gt hpS, ne_of_gt hkR]] at hd; exact hd
  exact le_trans (fAtanLoPoly_le (Int.ediv_nonneg (by decide) hk.le)) (Real.arctan_mono hinv)

theorem fAtanLoPt_le (q : Int) : ((fAtanLoPt q : Int) : ℝ) / (pS56 : ℝ) ≤ Real.arctan ((q : ℝ) / (pS56 : ℝ)) := by
  have hpS := f56_pS_pos_R; obtain ⟨hpiL, hpiH⟩ := fHalfPi_bounds
  unfold fAtanLoPt; split_ifs with h1 h2 h3
  · have hqI : 0 < q := lt_of_lt_of_le f56_pS_pos_I h1
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqI
    have := atan_inv_ceil_hi hqI; have := Real.arctan_inv_of_pos (div_pos hqR hpS)
    push_cast; rw [sub_div]; linarith
  · exact fAtanLoPoly_le h2
  · have hhi := fAtanHiPoly_ge (by omega : 0 ≤ -q); push_cast at hhi ⊢; rw [neg_div, Real.arctan_neg] at hhi; rw [neg_div]; linarith
  · have hnqI : 0 < -q := by omega
    have hqR : (q : ℝ) < 0 := by exact_mod_cast (by omega : q < 0)
    have hlo := atan_inv_floor_lo hnqI
    rw [Int.cast_neg, neg_div, inv_neg, Real.arctan_neg] at hlo
    have := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hqR hpS)
    push_cast; rw [sub_div]; linarith

theorem fAtanHiPt_ge (q : Int) : Real.arctan ((q : ℝ) / (pS56 : ℝ)) ≤ ((fAtanHiPt q : Int) : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R; obtain ⟨hpiL, hpiH⟩ := fHalfPi_bounds
  unfold fAtanHiPt; split_ifs with h1 h2 h3
  · have hqI : 0 < q := lt_of_lt_of_le f56_pS_pos_I h1
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqI
    have := atan_inv_floor_lo hqI; have := Real.arctan_inv_of_pos (div_pos hqR hpS)
    push_cast; rw [sub_div]; linarith
  · exact fAtanHiPoly_ge h2
  · have hlo := fAtanLoPoly_le (by omega : 0 ≤ -q); push_cast at hlo ⊢; rw [neg_div, Real.arctan_neg] at hlo; rw [neg_div]; linarith
  · have hnqI : 0 < -q := by omega
    have hqR : (q : ℝ) < 0 := by exact_mod_cast (by omega : q < 0)
    have hhi := atan_inv_ceil_hi hnqI
    rw [Int.cast_neg, neg_div, inv_neg, Real.arctan_neg] at hhi
    have := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hqR hpS)
    push_cast; rw [sub_div]; linarith

theorem fAtanValuePX_sound {V : FQI} {v : ℝ} (hv : fqiMem V v) : fqiMem (fAtanValuePX V) (Real.arctan v) :=
  ⟨le_trans (fAtanLoPt_le V.lo) (Real.arctan_mono hv.1), le_trans (Real.arctan_mono hv.2) (fAtanHiPt_ge V.hi)⟩

theorem fAtanFirst_sound {V : FQI} {v : ℝ} (hv : fqiMem V v) : fqiMem (fAtanFirst V) ((1 + v ^ 2)⁻¹) := by
  have hpS := f56_pS_pos_R; have hpS2 : (0 : ℝ) < (pS56 : ℝ) * pS56 := mul_pos hpS hpS
  set R := fIabs V
  have hv2_le : v ^ 2 ≤ ((R : ℝ) / pS56) ^ 2 := by rw [← sq_abs v]; nlinarith only [abs_nonneg v, fqiMem_iabs hv]
  set sqMin := if V.lo ≤ 0 && 0 ≤ V.hi then 0 else min (V.lo * V.lo) (V.hi * V.hi)
  have hsqMin_nn : (0 : Int) ≤ sqMin := by
    dsimp only [sqMin]; split_ifs
    · exact le_rfl
    · exact le_min (mul_self_nonneg _) (mul_self_nonneg _)
  have hsqMin_le : (sqMin : ℝ) / ((pS56 : ℝ) * pS56) ≤ v ^ 2 := by
    dsimp only [sqMin]; split_ifs with hz
    · simp; positivity
    · have hlo_le := fqiMem_lo_le_hi hv
      have hcase : 0 < V.lo ∨ V.hi < 0 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hz; omega
      rw [Int.cast_min, Int.cast_mul, Int.cast_mul]
      rcases hcase with hpos | hneg
      · have h0 : 0 < (V.lo : ℝ) / pS56 := div_pos (by exact_mod_cast hpos) hpS
        exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hpS2.le)
          (by rw [show ((V.lo : ℝ) * V.lo) / (pS56 * pS56) = ((V.lo : ℝ) / pS56) ^ 2 by ring]; nlinarith only [h0, hv.1])
      · have h0 : (V.hi : ℝ) / pS56 < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hpS
        exact le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hpS2.le)
          (by rw [show ((V.hi : ℝ) * V.hi) / (pS56 * pS56) = ((V.hi : ℝ) / pS56) ^ 2 by ring]; nlinarith only [h0, hv.2])
  have hden1I : (0 : Int) < pS56Sq + R * R := by
    have : (0 : Int) < pS56Sq := by decide
    linarith [mul_self_nonneg R]
  have hden2I : (0 : Int) < pS56Sq + sqMin := by
    have : (0 : Int) < pS56Sq := by decide
    omega
  have hf := div_le_div_of_nonneg_right (f56_ediv_le pS56Cube (pS56Sq + R * R) hden1I) hpS.le
  have hc := div_le_div_of_nonneg_right (f56_div_le_fCeilDiv pS56Cube (pS56Sq + sqMin) hden2I) hpS.le
  push_cast at hf hc; rw [f56_pS56Cube_R, f56_pS56Sq_R] at hf hc
  have hsqMin_nnR : (0 : ℝ) ≤ sqMin := by exact_mod_cast hsqMin_nn
  have hden1R : (0 : ℝ) < (pS56 : ℝ) * pS56 + (R : ℝ) * R := add_pos_of_pos_of_nonneg hpS2 (mul_self_nonneg _)
  have hden2R : (0 : ℝ) < (pS56 : ℝ) * pS56 + sqMin := by positivity
  rw [show ((pS56 : ℝ) * pS56 * pS56 / (pS56 * pS56 + R * R)) / pS56 = (1 + ((R : ℝ) / pS56) ^ 2)⁻¹ by
    field_simp [ne_of_gt hpS, ne_of_gt hden1R]] at hf
  rw [show ((pS56 : ℝ) * pS56 * pS56 / (pS56 * pS56 + sqMin)) / pS56 = (1 + (sqMin : ℝ) / (pS56 * pS56))⁻¹ by
    field_simp [ne_of_gt hpS, ne_of_gt hden2R]] at hc
  exact ⟨le_trans hf (inv_anti₀ (by positivity) (by linarith)),
    le_trans (inv_anti₀ (by linarith [div_nonneg hsqMin_nnR hpS2.le]) (by linarith)) hc⟩

theorem fCapTight_sound {VB : FQI} {v : ℝ} (hv : fqiMem VB v) : fqiMem (fCapTight VB) ((-2 * v) / (1 + v ^ 2) ^ 2) := by
  have hpS := f56_pS_pos_R; set u : ℝ := |v|; have hu_nn : 0 ≤ u := abs_nonneg v
  have habs_eq : |(-2 * v) / (1 + v ^ 2) ^ 2| = (2 * u) / (1 + u ^ 2) ^ 2 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : 0 < (1 + v ^ 2) ^ 2), sq_abs]
  have hcap_bound : (2 * u) / (1 + u ^ 2) ^ 2 ≤ (fCap2 : ℝ) / pS56 := by
    have h13 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 13 / 20 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show 0 ≤ 13 * (u ^ 2 - 1 / 3) ^ 2 by positivity, show 0 ≤ (104 / 3 : ℝ) * (u - 15 / 26) ^ 2 by positivity]
    linarith [show (13 / 20 : ℝ) ≤ (fCap2 : ℝ) / pS56 by norm_num [fCap2, pS56]]
  set R := fIabs VB; have hR_bd : u ≤ (R : ℝ) / pS56 := fqiMem_iabs hv
  set r2 := if VB.lo ≤ 0 && 0 ≤ VB.hi then 0 else if 0 ≤ VB.lo then pFloor56 (VB.lo * VB.lo) else pFloor56 (VB.hi * VB.hi)
  have hr2_nn : (0 : Int) ≤ r2 := by
    dsimp only [r2]; split_ifs
    · exact le_rfl
    · exact Int.ediv_nonneg (mul_self_nonneg _) f56_pS_pos_I.le
    · exact Int.ediv_nonneg (mul_self_nonneg _) f56_pS_pos_I.le
  have hr2_le : (r2 : ℝ) / pS56 ≤ u ^ 2 := by
    rw [show u ^ 2 = v ^ 2 from sq_abs v]; dsimp only [r2]; split_ifs with h0 hpos
    · simp; positivity
    · have hf := div_le_div_of_nonneg_right (f56_pFloor56_le (VB.lo * VB.lo)) hpS.le; push_cast at hf
      rw [show ((VB.lo : ℝ) * VB.lo / pS56) / pS56 = ((VB.lo : ℝ) / pS56) ^ 2 by ring] at hf
      exact le_trans hf (by nlinarith only [hv.1, div_nonneg (show (0 : ℝ) ≤ VB.lo by exact_mod_cast hpos) hpS.le])
    · have hneg_hi : VB.hi < 0 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h0; omega
      have hf := div_le_div_of_nonneg_right (f56_pFloor56_le (VB.hi * VB.hi)) hpS.le; push_cast at hf
      rw [show ((VB.hi : ℝ) * VB.hi / pS56) / pS56 = ((VB.hi : ℝ) / pS56) ^ 2 by ring] at hf
      exact le_trans hf (by nlinarith only [hv.2, div_nonpos_of_nonpos_of_nonneg (show (VB.hi : ℝ) ≤ 0 by exact_mod_cast hneg_hi.le) hpS.le])
  suffices hbd : ∀ b : Int, (2 * u) / (1 + u ^ 2) ^ 2 ≤ (b : ℝ) / pS56 → fqiMem ⟨-b, b⟩ ((-2 * v) / (1 + v ^ 2) ^ 2) by
    unfold fCapTight; dsimp only; apply hbd; split
    · rename_i hRle1
      rw [Int.cast_min, le_div_iff₀ hpS]; refine le_min ((le_div_iff₀ hpS).mp ?_) ((le_div_iff₀ hpS).mp hcap_bound)
      set rr := pFloor56 (R * R); set den := pFloor56 ((pS56 + rr) * (pS56 + r2))
      have hrr_nn : (0 : Int) ≤ rr := Int.ediv_nonneg (mul_self_nonneg _) f56_pS_pos_I.le
      have hrr_le : (rr : ℝ) / pS56 ≤ ((R : ℝ) / pS56) ^ 2 := by
        have hf := div_le_div_of_nonneg_right (f56_pFloor56_le (R * R)) hpS.le; push_cast at hf
        rwa [show ((R : ℝ) * R / pS56) / pS56 = ((R : ℝ) / pS56) ^ 2 by ring] at hf
      have hden_pos_I : (0 : Int) < den := by
        have hpos : (0 : Int) < pS56 := f56_pS_pos_I
        have hmul : pS56 * pS56 ≤ (pS56 + rr) * (pS56 + r2) := mul_le_mul (by omega) (by omega) (by decide) (by omega)
        have hrem := Int.mul_ediv_add_emod ((pS56 + rr) * (pS56 + r2)) pS56
        have hlt := Int.emod_lt_of_pos ((pS56 + rr) * (pS56 + r2)) hpos
        change 0 < ((pS56 + rr) * (pS56 + r2)) / pS56; nlinarith only [hpos, hmul, hrem, hlt]
      have hden_pos_R : (0 : ℝ) < den := by exact_mod_cast hden_pos_I
      have hden_le : (den : ℝ) / pS56 ≤ (1 + ((R : ℝ) / pS56) ^ 2) * (1 + (r2 : ℝ) / pS56) := by
        have hf := div_le_div_of_nonneg_right (f56_pFloor56_le ((pS56 + rr) * (pS56 + r2))) hpS.le; push_cast at hf
        rw [show (((pS56 : ℝ) + rr) * (pS56 + r2) / pS56) / pS56 = (1 + (rr : ℝ) / pS56) * (1 + (r2 : ℝ) / pS56) by field_simp [ne_of_gt hpS]] at hf
        exact le_trans hf (mul_le_mul_of_nonneg_right (by linarith only [hrr_le]) (by linarith only [div_nonneg (show (0 : ℝ) ≤ r2 by exact_mod_cast hr2_nn) hpS.le]))
      have hRle1R : (R : ℝ) / pS56 ≤ 1 := (div_le_one hpS).mpr (by exact_mod_cast hRle1)
      have hmono : (2 * u) / (1 + u ^ 2) ≤ (2 * ((R : ℝ) / pS56)) / (1 + ((R : ℝ) / pS56) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 0 ≤ 1 - u * ((R : ℝ) / pS56) := by nlinarith only [hu_nn, hR_bd, hRle1R]
        have h2 : 0 ≤ 2 * ((R : ℝ) / pS56 - u) * (1 - u * ((R : ℝ) / pS56)) :=
          mul_nonneg (by linarith only [hR_bd]) h1
        linarith only [h2, show 2 * ((R : ℝ) / pS56) * (1 + u ^ 2) - 2 * u * (1 + ((R : ℝ) / pS56) ^ 2) = 2 * ((R : ℝ) / pS56 - u) * (1 - u * ((R : ℝ) / pS56)) by ring]
      have hr2_nnR : (0 : ℝ) ≤ (r2 : ℝ) / pS56 := div_nonneg (by exact_mod_cast hr2_nn) hpS.le
      have hR_nnR : (0 : ℝ) ≤ (R : ℝ) / pS56 := by linarith
      have hstep1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ (2 * ((R : ℝ) / pS56)) / ((1 + ((R : ℝ) / pS56) ^ 2) * (1 + (r2 : ℝ) / pS56)) := by
        rw [sq, ← div_div, ← div_div]; exact div_le_div₀ (by positivity) hmono (by positivity) (by linarith)
      have hstep2 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 * ((R : ℝ) / pS56) by linarith) (div_pos hden_pos_R hpS) hden_le
      have hc := div_le_div_of_nonneg_right (f56_div_le_fCeilDiv (2 * R * pS56) den hden_pos_I) hpS.le; push_cast at hc
      rw [show (2 * (R : ℝ) * pS56 / den) / pS56 = (2 * ((R : ℝ) / pS56)) / ((den : ℝ) / pS56) by field_simp [ne_of_gt hpS, ne_of_gt hden_pos_R]] at hc
      linarith
    · rw [Int.cast_min, le_div_iff₀ hpS]; refine le_min ((le_div_iff₀ hpS).mp ?_) ((le_div_iff₀ hpS).mp hcap_bound)
      have hdenI : (0 : Int) < pS56 + r2 := by have := f56_pS_pos_I; omega
      have hdenR : (0 : ℝ) < (pS56 : ℝ) + r2 := by exact_mod_cast hdenI
      have hr2_nnR : (0 : ℝ) ≤ (r2 : ℝ) / pS56 := div_nonneg (by exact_mod_cast hr2_nn) hpS.le
      have hstep1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 1 / (1 + (r2 : ℝ) / pS56) :=
        le_trans (show (2 * u) / (1 + u ^ 2) ^ 2 ≤ 1 / (1 + u ^ 2) by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq := mul_nonneg (sq_nonneg (u - 1)) (show (0 : ℝ) ≤ 1 + u ^ 2 by positivity)
            linarith only [hsq, show 1 * (1 + u ^ 2) ^ 2 - 2 * u * (1 + u ^ 2) = (u - 1) ^ 2 * (1 + u ^ 2) by ring])
          (one_div_le_one_div_of_le (by linarith) (by linarith))
      have hc := div_le_div_of_nonneg_right (f56_div_le_fCeilDiv pS56Sq (pS56 + r2) hdenI) hpS.le
      push_cast at hc; rw [f56_pS56Sq_R, show ((pS56 : ℝ) * pS56 / (pS56 + r2)) / pS56 = 1 / (1 + (r2 : ℝ) / pS56) by field_simp [ne_of_gt hpS, ne_of_gt hdenR]] at hc
      linarith
  intro b hb; obtain ⟨h1, h2⟩ := abs_le.mp (habs_eq.symm ▸ hb)
  unfold fqiMem; push_cast; rw [neg_div]; exact ⟨h1, h2⟩

/-! ### Tag-7 Constant Membership (`fPi2..fSqrt8`) — 100% Pure Mathlib -/

theorem fPi2_mem : fqiMem fPi2 (Real.pi / 2) :=
  ⟨by linarith [show (fPi2.lo : ℝ) / pS56 ≤ (3.14159265358979323846 : ℝ) / 2 by norm_num [fPi2, pS56], Real.pi_gt_d20],
   by linarith [show (3.14159265358979323847 : ℝ) / 2 ≤ (fPi2.hi : ℝ) / pS56 by norm_num [fPi2, pS56], Real.pi_lt_d20]⟩

theorem fPi4_mem : fqiMem fPi4 (Real.pi / 4) :=
  ⟨by linarith [show (fPi4.lo : ℝ) / pS56 ≤ (3.14159265358979323846 : ℝ) / 4 by norm_num [fPi4, pS56], Real.pi_gt_d20],
   by linarith [show (3.14159265358979323847 : ℝ) / 4 ≤ (fPi4.hi : ℝ) / pS56 by norm_num [fPi4, pS56], Real.pi_lt_d20]⟩

theorem fPi_mem : fqiMem fPi Real.pi :=
  ⟨by linarith [show (fPi.lo : ℝ) / pS56 ≤ (3.14159265358979323846 : ℝ) by norm_num [fPi, pS56], Real.pi_gt_d20],
   by linarith [show (3.14159265358979323847 : ℝ) ≤ (fPi.hi : ℝ) / pS56 by norm_num [fPi, pS56], Real.pi_lt_d20]⟩

theorem fSol0_mem : fqiMem fSol0 sol0 := sol0_bounds

private theorem fqiMem_scaled_const1 {I : FQI} {num den : ℝ} (hnum : 0 ≤ num) (hden : 0 < den)
    (hlo_nn : (0 : ℝ) ≤ I.lo) (hhi_nn : (0 : ℝ) ≤ I.hi)
    (hlo : (I.lo : ℝ) * (den * 3.14159265358979323847) ≤ num * 39724313675525148)
    (hhi : num * 39724313963755525 ≤ (I.hi : ℝ) * (den * 3.14159265358979323846)) :
    fqiMem I ((num * sol0) / (den * Real.pi)) := by
  obtain ⟨hsL, hsH⟩ := sol0_bounds
  have hsL' : (39724313675525148 : ℝ) ≤ sol0 * pS56 := (div_le_iff₀ f56_pS_pos_R).mp hsL
  have hsH' : sol0 * pS56 ≤ (39724313963755525 : ℝ) := (le_div_iff₀ f56_pS_pos_R).mp hsH
  have hdp : (0 : ℝ) < den * Real.pi := mul_pos hden Real.pi_pos
  exact ⟨by
      rw [div_le_div_iff₀ f56_pS_pos_R hdp]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Real.pi_lt_d20.le hden.le) hlo_nn
      have h2 := mul_le_mul_of_nonneg_left hsL' hnum
      linarith,
    by
      rw [div_le_div_iff₀ hdp f56_pS_pos_R]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le hden.le) hhi_nn
      have h2 := mul_le_mul_of_nonneg_left hsH' hnum
      linarith⟩

theorem fConst1_mem : fqiMem fConst1 const1 := by
  rw [const1_eq_sol0_div_pi, show sol0 / Real.pi = (1 * sol0) / (1 * Real.pi) by ring]
  exact fqiMem_scaled_const1 zero_le_one one_pos (by norm_num [fConst1]) (by norm_num [fConst1]) (by norm_num [fConst1]) (by norm_num [fConst1])

theorem fRhoSlope_mem : fqiMem fRhoSlope ((25 / 13 : ℝ) * const1) := by
  rw [const1_eq_sol0_div_pi, show (25 / 13 : ℝ) * (sol0 / Real.pi) = (25 * sol0) / (13 * Real.pi) by ring]
  exact fqiMem_scaled_const1 (by norm_num) (by norm_num) (by norm_num [fRhoSlope]) (by norm_num [fRhoSlope]) (by norm_num [fRhoSlope]) (by norm_num [fRhoSlope])

theorem fSqrt8_mem : fqiMem fSqrt8 (Real.sqrt 8) :=
  ⟨by rw [Real.le_sqrt (by norm_num [fSqrt8, pS56]) (by norm_num)]; norm_num [fSqrt8, pS56],
   by rw [Real.sqrt_le_left (by norm_num [fSqrt8, pS56])]; norm_num [fSqrt8, pS56]⟩

end Kepler.Nli.T11Direct.K2Flat56Sound
