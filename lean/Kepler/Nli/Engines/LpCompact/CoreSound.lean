/-
Kepler.Nli.Engines.LpCompact.CoreSound — Shared `LpCompact` Real Semantics, Rational Bounds,
Linear Guard Soundness, and Minimal Zero-Import Compatibility Types.

All legacy signed-`Int` `FQI` soundness proofs (`pEvalRoot_sound`, `pSlackOk_pos`,
`pCheckQuadCert_pos`, `pCheckMonoDir_sound`, `pCheckConcave_sound`, `pCheckDualChol_pos`,
`checkLpTreeL2Plus_sound`) have been retired in favor of pure-`Nat` `SI` soundness
(`FlatCoreV2Sound` + `FlatCoreNatLeafSound`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.LpCompact.Core
public import Kepler.Nli.Engines.OxCompact.CoreSound
public import Kepler.Nli.Engines.OxCompact.ShapeBank

@[expose] public section

/-! ## 0. Minimal Zero-Import Compat Types for DO-NOT-TOUCH `Text/Local/QuadDirect/*` -/

namespace Kepler.Text.TaylorSecond

structure QInterval where
  lo : ℚ
  hi : ℚ

def QInterval.mem (I : QInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

namespace Wt0Jet

abbrev QR := OxI.QR

def QR.toQ (q : QR) : ℚ := (q.n : ℚ) / ((q.d : ℚ) + 1)

structure QI where
  lo : QR
  hi : QR

def QI.toQI (I : QI) : QInterval := ⟨I.lo.toQ, I.hi.toQ⟩

end Wt0Jet

namespace NLI6

export OxI (nthOptG idxGetG)

structure Box6 where
  lo : Fin 6 → Wt0Jet.QR
  hi : Fin 6 → Wt0Jet.QR

def Box6.mem (b : Box6) (x : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 6, ((b.lo i).toQ : ℝ) ≤ x i ∧ x i ≤ ((b.hi i).toQ : ℝ)

end NLI6

end Kepler.Text.TaylorSecond

namespace Kepler.OxIslandBridge

abbrev tQR (q : OxI.QR) : Kepler.Text.TaylorSecond.Wt0Jet.QR := q

abbrev tNNode {n : Nat} (nd : OxI.NNode n) : OxI.NNode n := nd

end Kepler.OxIslandBridge

namespace Kepler.Text.OxAtanBridge

theorem dihY_eq_atn {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1)
    (hΔ : 0 < Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Kepler.Text.dihY y1 y2 y3 y4 y5 y6 =
      Real.pi / 2 + Real.arctan
        ((-(Kepler.Text.deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) *
          (Real.sqrt (4 * (y1 * y1) *
            Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹) :=
  Kepler.Nli.Engines.OxCompact.dihY_eq_atn h1 hΔ

end Kepler.Text.OxAtanBridge

/-! ## 1. `OxCompact` Compatibility & Box Helpers (Zero Legacy Imports) -/

namespace Kepler.Nli.Engines.OxCompact

open Kepler.Text

/-- Rational value of `OxI.QR` (`rfl`-equal to `qrVal` and `(tQR q).toQ`). -/
abbrev qrToQ (q : OxI.QR) : ℚ := (Kepler.OxIslandBridge.tQR q).toQ

theorem qrToQ_def (q : OxI.QR) : qrToQ q = (q.n : ℚ) / ((q.d : ℚ) + 1) := rfl

/-- Box view compatible with both `CBox6.mem` (`rfl`-equal) and `Text/Local/QuadDirect`. -/
def tBox (b : CBox6) : Kepler.Text.TaylorSecond.NLI6.Box6 := ⟨b.lo, b.hi⟩

theorem qrMid_toQ (a b : OxI.QR) : qrToQ (qrMid a b) = (qrToQ a + qrToQ b) / 2 :=
  qrMid_val a b

theorem qrRad_toQ (a b : OxI.QR) : qrToQ (qrRad a b) = (qrToQ b - qrToQ a) / 2 :=
  qrRad_val a b

theorem idxGetG_append {β : Type} (more acc : List β) (a : Nat) (ha : a < acc.length) :
    OxI.idxGetG (more ++ acc) a = OxI.idxGetG acc a :=
  idxGetI_append more acc a ha

theorem idxGetG_cons_old {β : Type} (x : β) (acc : List β) (a : Nat) (ha : a < acc.length) :
    OxI.idxGetG (x :: acc) a = OxI.idxGetG acc a :=
  idxGetI_cons_old x acc a ha

theorem idxGetG_cons_top {β : Type} (x : β) (acc : List β) :
    OxI.idxGetG (x :: acc) acc.length = some x :=
  idxGetI_cons_top x acc

/-- Direct 6D Ox real-function step (`rfl`-equal to `evalOxFun6I`). -/
noncomputable def evalOxFun (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (qrToQ nd.p0 : ℝ))
  | 1 => if h : nd.a < 6 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match OxI.idxGetG prev nd.a with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match OxI.idxGetG prev nd.a with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 7 => match nd.a with
         | 0 => some (fun _ => Real.pi / 2)
         | 1 => some (fun _ => Real.pi / 4)
         | 2 => some (fun _ => 8 * mm1)
         | 3 => some (fun _ => 4 * mm1 / Real.pi)
         | 4 => some (fun _ => gchi0R)
         | 5 => some (fun _ => gchi1R)
         | _ => none
  | 11 => match OxI.idxGetG prev nd.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

noncomputable def evalOxFunI (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  evalOxFun prev nd

theorem evalOxFunI_eq_evalOxFun6I : evalOxFunI = evalOxFun6I := by
  funext prev nd
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
  match op with
  | 0 | 1 => rfl
  | 2 | 3 | 4 =>
    simp only [evalOxFunI, evalOxFun, evalOxFun6I, evalNodeFunI]
    cases OxI.idxGetG prev a <;> cases OxI.idxGetG prev b <;> rfl
  | 5 | 6 | 11 =>
    simp only [evalOxFunI, evalOxFun, evalOxFun6I, evalNodeFunI]
    cases OxI.idxGetG prev a <;> rfl
  | 7 => match a with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  | 8 | 9 | 10 | _ + 12 => rfl

-- Retained Ox tag-7 rational intervals used by `TskCell3`
def q4Mm1Pi : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨12886213371, 9999999999⟩, ⟨2577242829, 1999999999⟩⟩
def qGchi1 : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨80896879, 649999999⟩, ⟨632007, 5078124⟩⟩

theorem mem_q4Mm1Pi : q4Mm1Pi.toQI.mem (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := by linarith
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    q4Mm1Pi, qrToQ_def]
  push_cast; constructor
  · rw [le_div_iff₀ hpi]; nlinarith
  · rw [div_le_iff₀ hpi]; nlinarith

theorem mem_qGchi1 : qGchi1.toQI.mem gchi1R := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := by linarith
  have hm2pa : (80896879 / 10000000000 : ℝ) ≤ mm2 / Real.pi := by
    rw [le_div_iff₀ hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (632007 / 78125000 : ℝ) := by
    rw [div_le_iff₀ hpi]; nlinarith
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qGchi1, qrToQ_def]
  push_cast; unfold gchi1R; constructor <;> linarith

end Kepler.Nli.Engines.OxCompact


/-! ## 2. `LpCompact` Tag-7 Constants, `evalLpFunI`, and Affine Guard Soundness -/

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open Kepler.Nli.Engines.OxCompact

set_option autoImplicit false

def qSol0 : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨137821399, 249999999⟩, ⟨689107, 1249999⟩⟩
def qConst1 : Kepler.Text.TaylorSecond.Wt0Jet.QI :=
  ⟨⟨35095931, 199999999⟩, ⟨175479657, 999999999⟩⟩

private theorem const1_eq_sol0_div_pi : const1 = sol0 / Real.pi := by
  have hdx : (deltaX 4 4 4 4 4 4 : ℝ) = 128 := by norm_num [deltaX]
  have hdx4 : (deltaX4 4 4 4 4 4 4 : ℝ) = 16 := by norm_num [deltaX4]
  have hd : dihY 2 2 2 2 2 2 = Real.pi / 2 + atn2 (Real.sqrt 2048) (-16) := by
    simp only [dihY, dihXf]
    norm_num [hdx, hdx4]
  have hsqrt2 : Real.sqrt (2048 : ℝ) = 32 * Real.sqrt 2 := by
    rw [show (2048 : ℝ) = 1024 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.arctan (1 / (2 * Real.sqrt 2))) = 1 / 3 := by
    rw [Real.sin_arctan]
    have hden : (1 : ℝ) + (1 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
      have e1 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / (2 * Real.sqrt 2) ^ 2 := by rw [one_div_pow]
      have e2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, hsq2]; norm_num
      rw [e1, e2]; norm_num
    have hr8 : Real.sqrt (9 / 8) = 3 / (2 * Real.sqrt 2) := by
      have hval : (9 / 8 : ℝ) = (3 / (2 * Real.sqrt 2)) ^ 2 := by
        rw [div_pow, mul_pow, hsq2]; norm_num
      rw [hval, Real.sqrt_sq (by positivity)]
    rw [hden, hr8]; field_simp
  have hθ : Real.arcsin (1 / 3) = Real.arctan (1 / (2 * Real.sqrt 2)) := by
    rw [← hs]
    obtain ⟨hm1, hm2⟩ := Real.arctan_mem_Ioo (1 / (2 * Real.sqrt 2))
    exact Real.arcsin_sin' ⟨le_of_lt hm1, le_of_lt hm2⟩
  have hv : atn2 (32 * Real.sqrt 2) (-16) = -(Real.arcsin (1 / 3)) := by
    have h1s : (1 : ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (x := (1 : ℝ)) (by norm_num)).mpr (by norm_num)
    have hbr : |(-16 : ℝ)| < 32 * Real.sqrt 2 := by
      rw [abs_of_neg (by norm_num : (-16 : ℝ) < 0), neg_neg]
      calc (16 : ℝ) = 16 * 1 := by ring
        _ < 16 * (2 * Real.sqrt 2) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 32 * Real.sqrt 2 := by ring
    have hconv : (-16 : ℝ) / (32 * Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) := by
      field_simp; ring
    simp only [atn2, hbr, ite_true, hconv, Real.arctan_neg, ← hθ]
  have hd222 : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
    rw [hd, hsqrt2, hv, Real.arccos_eq_pi_div_two_sub_arcsin (1 / 3)]; ring
  have hsol : solY 2 2 2 2 2 2 = 3 * Real.arccos (1 / 3) - Real.pi := by
    show dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 - Real.pi = _
    rw [hd222]; ring
  show solY 2 2 2 2 2 2 / Real.pi = sol0 / Real.pi
  rw [hsol]; rfl


theorem mem_qSol0 : qSol0.toQI.mem sol0 := by
  obtain ⟨h1, h2⟩ := sol0_bounds_real
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qSol0, qrToQ_def]
  push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩

theorem mem_qConst1 : qConst1.toQI.mem const1 := by
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  obtain ⟨hs1, hs2⟩ := sol0_bounds_real
  push_cast at hp1 hp2 hs1 hs2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  simp only [Kepler.Text.TaylorSecond.QInterval.mem, Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI,
    qConst1, qrToQ_def, const1_eq_sol0_div_pi]
  push_cast
  constructor
  · rw [le_div_iff₀ hpi]; nlinarith
  · rw [div_le_iff₀ hpi]; nlinarith


/-- Real-function evaluator for LP DAGs on tags `{0..7, 11}`. -/
noncomputable def evalLpFun (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (qrToQ nd.p0 : ℝ))
  | 1 => if h : nd.a < 6 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x + B x)
         | _, _ => none
  | 3 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x - B x)
         | _, _ => none
  | 4 => match OxI.idxGetG prev nd.a, OxI.idxGetG prev nd.b with
         | some A, some B => some (fun x => A x * B x)
         | _, _ => none
  | 5 => match OxI.idxGetG prev nd.a with
         | some A => some (fun x => (A x)⁻¹)
         | none => none
  | 6 => match OxI.idxGetG prev nd.a with
         | some A => some (fun x => Real.sqrt (A x))
         | none => none
  | 7 => match nd.a with
         | 0 => some (fun _ => Real.pi / 2)
         | 1 => some (fun _ => Real.pi / 4)
         | 2 => some (fun _ => Real.pi)
         | 3 => some (fun _ => sol0)
         | 4 => some (fun _ => const1)
         | 5 => some (fun _ => (25 / 13 : ℝ) * const1)
         | 6 => some (fun _ => Real.sqrt 8)
         | _ => none
  | 11 => match OxI.idxGetG prev nd.a with
          | some A => some (fun x => Real.arctan (A x))
          | none => none
  | _ => none

/-- `OxI.NNode 6`-indexed real-function step (`rfl`-equal to `evalNodeFunI lpLit7R`). -/
noncomputable def evalLpFunI (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  evalLpFun prev nd


/-! ## 3. Affine Guard Soundness -/

/-- Real value of an affine pruning guard `c0 + ∑ cy_i * x_i`. -/
noncomputable def guardVal (g : LpGuard) (x : Fin 6 → ℝ) : ℝ :=
  (qrToQ g.c0 : ℝ) + ∑ i : Fin 6, (qrToQ (g.cy i) : ℝ) * x i

/-- Active predicate for an optional linear guard (`guardVal g x ≤ 0`). -/
def guardActive (og : Option LpGuard) (x : Fin 6 → ℝ) : Prop :=
  match og with
  | none => True
  | some g => guardVal g x ≤ 0

private theorem qr_add_toR (a b : OxI.QR) :
    (qrToQ (a.add b) : ℝ) = (qrToQ a : ℝ) + (qrToQ b : ℝ) := by
  have h : qrToQ (a.add b) = qrToQ a + qrToQ b := qrVal_add a b
  rw [h]; push_cast; rfl

private theorem qr_mul_toR (a b : OxI.QR) :
    (qrToQ (a.mul b) : ℝ) = (qrToQ a : ℝ) * (qrToQ b : ℝ) := by
  have h : qrToQ (a.mul b) = qrToQ a * qrToQ b := qrVal_mul a b
  rw [h]; push_cast; rfl

private theorem qr_zero_toR : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by
  simp only [qrToQ_def]; norm_num

private theorem guardInterval_mem (g : LpGuard) (b : CBox6) (x : Fin 6 → ℝ) (hx : (tBox b).mem x) :
    (qrToQ (guardInterval g b).1 : ℝ) ≤ guardVal g x ∧
    guardVal g x ≤ (qrToQ (guardInterval g b).2 : ℝ) := by
  have hgen : ∀ (l : List (Fin 6)) (init : OxI.QR × OxI.QR),
      (qrToQ (l.foldl (fun (acc : OxI.QR × OxI.QR) (i : Fin 6) =>
        let c := g.cy i
        if 0 < c.n then (acc.1.add (c.mul (b.lo i)), acc.2.add (c.mul (b.hi i)))
        else if c.n < 0 then (acc.1.add (c.mul (b.hi i)), acc.2.add (c.mul (b.lo i)))
        else acc) init).1 : ℝ) ≤
        (qrToQ init.1 : ℝ) + (l.map (fun i => (qrToQ (g.cy i) : ℝ) * x i)).sum ∧
      (qrToQ init.2 : ℝ) + (l.map (fun i => (qrToQ (g.cy i) : ℝ) * x i)).sum ≤
        (qrToQ (l.foldl (fun (acc : OxI.QR × OxI.QR) (i : Fin 6) =>
          let c := g.cy i
          if 0 < c.n then (acc.1.add (c.mul (b.lo i)), acc.2.add (c.mul (b.hi i)))
          else if c.n < 0 then (acc.1.add (c.mul (b.hi i)), acc.2.add (c.mul (b.lo i)))
          else acc) init).2 : ℝ) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons i rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hxi : (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i
      have hpos_d : (0 : ℝ) < (((g.cy i).d : ℝ) + 1) := by positivity
      have hcyR : (qrToQ (g.cy i) : ℝ) = ((g.cy i).n : ℝ) / (((g.cy i).d : ℝ) + 1) := by
        simp only [qrToQ_def]; push_cast; rfl
      by_cases hp : 0 < (g.cy i).n
      · simp only [hp, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih (init.1.add ((g.cy i).mul (b.lo i)), init.2.add ((g.cy i).mul (b.hi i)))
        rw [qr_add_toR, qr_mul_toR] at h1 h2
        have hcy_pos : 0 < (qrToQ (g.cy i) : ℝ) := by
          rw [hcyR]; exact div_pos (by exact_mod_cast hp) hpos_d
        exact ⟨by nlinarith, by nlinarith⟩
      · simp only [hp, ↓reduceIte]
        by_cases hn : (g.cy i).n < 0
        · simp only [hn, ↓reduceIte]
          obtain ⟨h1, h2⟩ := ih (init.1.add ((g.cy i).mul (b.hi i)), init.2.add ((g.cy i).mul (b.lo i)))
          rw [qr_add_toR, qr_mul_toR] at h1 h2
          have hcy_neg : (qrToQ (g.cy i) : ℝ) < 0 := by
            rw [hcyR]; exact div_neg_of_neg_of_pos (by exact_mod_cast hn) hpos_d
          exact ⟨by nlinarith, by nlinarith⟩
        · simp only [hn, ↓reduceIte]
          have hz : (g.cy i).n = 0 := by omega
          have hcy0 : (qrToQ (g.cy i) : ℝ) = 0 := by rw [hcyR, hz]; simp
          obtain ⟨h1, h2⟩ := ih init
          exact ⟨by linarith [show (qrToQ (g.cy i) : ℝ) * x i = 0 by simp [hcy0]],
                 by linarith [show (qrToQ (g.cy i) : ℝ) * x i = 0 by simp [hcy0]]⟩
  obtain ⟨h1, h2⟩ := hgen (List.finRange 6) (g.c0, g.c0)
  rw [← Fin.sum_univ_def] at h1 h2
  exact ⟨h1, h2⟩

theorem guardPrunedB_sound (g : LpGuard) (b : CBox6) (x : Fin 6 → ℝ)
    (hx : (tBox b).mem x) (hpr : guardPrunedB g b = true) :
    0 < guardVal g x := by
  have hlt : (qrToQ ⟨0, 0⟩ : ℝ) < (qrToQ (guardInterval g b).1 : ℝ) := by
    exact_mod_cast (qrVal_lt _ _).mp hpr
  rw [qr_zero_toR] at hlt
  linarith [(guardInterval_mem g b x hx).1]

theorem guardActiveB_sound (g : LpGuard) (b : CBox6) (x : Fin 6 → ℝ)
    (hx : (tBox b).mem x) (hact : guardActiveB g b = true) :
    guardVal g x ≤ 0 := by
  have hle : (qrToQ (guardInterval g b).2 : ℝ) ≤ (qrToQ ⟨0, 0⟩ : ℝ) := by
    exact_mod_cast (qrVal_le _ _).mp hact
  rw [qr_zero_toR] at hle
  linarith [(guardInterval_mem g b x hx).2]

private theorem guardVal_update (g : LpGuard) (x : Fin 6 → ℝ) (d : Fin 6) (v : ℝ) :
    guardVal g (Function.update x d v) =
      guardVal g x + (qrToQ (g.cy d) : ℝ) * (v - x d) := by
  unfold guardVal
  have hdiff : (∑ i : Fin 6, (qrToQ (g.cy i) : ℝ) * Function.update x d v i) -
      (∑ i : Fin 6, (qrToQ (g.cy i) : ℝ) * x i) = (qrToQ (g.cy d) : ℝ) * (v - x d) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single d]
    · simp [Function.update_self]; ring
    · intro i _ hid; simp [Function.update_of_ne hid]
    · intro h; exact absurd (Finset.mem_univ d) h
  linarith

private theorem update_endpoint_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (dim : Fin 6) (toHi : Bool) :
    (tBox b).mem (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo dim) : ℝ))) := by
  intro i
  by_cases h : i = dim
  · subst h
    have hxi : (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
      exact ⟨le_rfl, le_trans hxi.1 hxi.2⟩
    · simp only [↓reduceIte, Function.update_self]
      exact ⟨le_trans hxi.1 hxi.2, le_rfl⟩
  · simp only [Function.update_of_ne h]; exact hx i

theorem guardMonoSafeB_sound (og : Option LpGuard) (b : CBox6) (dim : Fin 6) (toHi : Bool)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hact : guardActive og x)
    (hsafe : guardMonoSafeB og b dim toHi = true) :
    guardActive og (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo dim) : ℝ))) := by
  cases og with
  | none => trivial
  | some g =>
    simp only [guardMonoSafeB, Bool.or_eq_true] at hsafe
    simp only [guardActive] at hact ⊢
    rcases hsafe with hga | hsign
    · exact guardActiveB_sound g b _ (update_endpoint_mem hx dim toHi) hga
    · rw [guardVal_update]
      have hxi : (qrToQ (b.lo dim) : ℝ) ≤ x dim ∧ x dim ≤ (qrToQ (b.hi dim) : ℝ) := hx dim
      have hpos_d : (0 : ℝ) < (((g.cy dim).d : ℝ) + 1) := by positivity
      have hcyR : (qrToQ (g.cy dim) : ℝ) = ((g.cy dim).n : ℝ) / (((g.cy dim).d : ℝ) + 1) := by
        simp only [qrToQ_def]; push_cast; rfl
      cases toHi
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsign ⊢
        have hcy_nn : 0 ≤ (qrToQ (g.cy dim) : ℝ) := by
          rw [hcyR]; exact div_nonneg (by exact_mod_cast hsign) (le_of_lt hpos_d)
        nlinarith
      · simp only [↓reduceIte, decide_eq_true_eq] at hsign ⊢
        have hcy_np : (qrToQ (g.cy dim) : ℝ) ≤ 0 := by
          rw [hcyR]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsign) (le_of_lt hpos_d)
        nlinarith

theorem guardConcSafeB_sound (og : Option LpGuard) (b : CBox6) (dim : Fin 6) (toHi : Bool)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hact : guardActive og x)
    (hsafe : guardConcSafeB og b dim = true) :
    guardActive og (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo dim) : ℝ))) := by
  cases og with
  | none => trivial
  | some g =>
    simp only [guardConcSafeB, Bool.or_eq_true] at hsafe
    simp only [guardActive] at hact ⊢
    rcases hsafe with hga | hzero
    · exact guardActiveB_sound g b _ (update_endpoint_mem hx dim toHi) hga
    · rw [guardVal_update]
      have hz : (g.cy dim).n = 0 := by simpa using hzero
      have hcy0 : (qrToQ (g.cy dim) : ℝ) = 0 := by
        simp only [qrToQ_def]; rw [hz]; simp
      simp [hcy0, hact]


end Kepler.Nli.Engines.LpCompact
