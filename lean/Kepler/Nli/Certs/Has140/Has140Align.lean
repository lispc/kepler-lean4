/-
Kepler.Nli.Has140.Has140Align — Unified 3D-`Flat56` Soundness & Alignment Bridge for ALL 35 `Has140` Triples.

Connects the strictly zero-Mathlib `Flat56`-backed `Has140Core` checker directly to
`Kepler.Nli.Engines.LpCompact.FlatCoreSound` (`pEvalRootFlat56_sound`, `pSlackOk56_pos`,
`pCheckQuadCert56_pos`, `pCheckDualChol56_pos`) with ZERO direct `TaylorCert` / `PackedToNLI6TermK2` imports!

Exports:
1. `cqrToR`, `slotY`, `slotD`, `boxMemR`, `symModeHolds`.
2. Symbolic `FoldI evalLpFunI` alignments for `mkEulerDagFlat6 p` (44 nodes) and
   `mkMainDagFlat6 p sq0 sq1 sq2 sq3` (185 nodes) valid for ARBITRARY symbolic `p : StripParams`.
3. Public `checkTreeRec_sound` (arbitrary 3D box, shared with `Has140Slot1Kit`) and
   `stripCover_sound` (root box `[2, 2.52]^3`, shared across ALL 35 triples).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Has140.Has140Core
public import Kepler.Nli.Certs.Has140.Has140MonoKit
public import Kepler.Nli.Engines.LpCompact.FlatCoreSound
public import Kepler.Nli.Certs.Kc.TaumMonoBridge

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.Has140

open Kepler.Text
open Kepler.Nli.Has140.Core
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 boxValidB tBox qrToQ qrToQ_def FoldI mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact (mkSBox56 sEvalRoot56 lpLit7S56 sSlackOk56 sCheckQuadCert56
  sCheckDualChol56 vec6Nat evalLpFun evalLpFunI foldI_evalLpFunI_eq_foldV2 lpLit7S56_sound
  sCheckQuadCert56_pos sCheckDualChol56_pos)
open Kepler.Nli.Engines.LpCompact.V2Sound (mkSBox56_ok sEvalRoot56_sound sSlackOk56_pos)
open Kepler.Nli.Has140 (taumX4Atn taumX4Atn_eq_taum)

/-! ## 1. Real interpretation of `CQR` and 3D-to-6D box embedding -/

noncomputable def cqrToR (x : CQR) : ℝ :=
  (x.n : ℝ) / ((x.d : ℝ) + 1)

private theorem cqrToR_eq_tQR_toQ (x : CQR) :
    (Kepler.Nli.Engines.OxCompact.qrToQ (cqrToOxQR x) : ℝ) = cqrToR x := by
  unfold cqrToR cqrToOxQR
  rw [Kepler.Nli.Engines.OxCompact.qrToQ_def]
  push_cast
  rfl

private theorem cqr_lt_iff {a b : CQR} (h : a.lt b = true) : cqrToR a < cqrToR b := by
  unfold CQR.lt at h
  simp only [decide_eq_true_eq] at h
  unfold cqrToR
  have hda : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  have hdb : (0 : ℝ) < (b.d : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hda hdb]
  exact_mod_cast h

/-- Real flattened long-edge length `y_long(ya, yb) = c0 + c1*(ya + yb)`. -/
noncomputable def slotY (s : StripSlot) (ya yb : ℝ) : ℝ :=
  cqrToR s.c0 + cqrToR s.c1 * (ya + yb)

/-- Real slot D lower bound `dSol * sol0 + muY(2, ya, yb) * (s0 + s1 * (ya + yb))`. -/
noncomputable def slotD (s : StripSlot) (ya yb : ℝ) : ℝ :=
  cqrToR s.dSol * sol0 + muY_t11 2 ya yb * (cqrToR s.s0 + cqrToR s.s1 * (ya + yb))

def boxMemR (b : CBox3) (y1 y2 y3 : ℝ) : Prop :=
  ∀ i : Fin 3, cqrToR (b.loFn i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
               (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (b.hiFn i)

def symModeHolds (sm : SymMode) (y1 y2 y3 : ℝ) : Prop :=
  match sm with
  | .none   => True
  | .ord123 => y1 ≤ y2 ∧ y2 ≤ y3
  | .ord13  => y1 ≤ y3
  | .ord23  => y2 ≤ y3
  | .ord12  => y1 ≤ y2

private def pad6 (y1 y2 y3 : ℝ) : Fin 6 → ℝ :=
  ![y1, y2, y3, 0, 0, 0]

private theorem mem_cBox3To6 {b : CBox3} {y1 y2 y3 : ℝ}
    (hmem : boxMemR b y1 y2 y3) : (tBox (cBox3To6 b)).mem (pad6 y1 y2 y3) := by
  intro i
  have h0 := hmem 0
  have h1 := hmem 1
  have h2 := hmem 2
  simp only [CBox3.loFn, CBox3.hiFn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  fin_cases i
  · change (Kepler.Nli.Engines.OxCompact.qrToQ (cqrToOxQR b.lo0) : ℝ) ≤ y1 ∧ y1 ≤ (Kepler.Nli.Engines.OxCompact.qrToQ (cqrToOxQR b.hi0) : ℝ)
    rw [cqrToR_eq_tQR_toQ, cqrToR_eq_tQR_toQ]; exact h0
  · change (Kepler.Nli.Engines.OxCompact.qrToQ (cqrToOxQR b.lo1) : ℝ) ≤ y2 ∧ y2 ≤ (Kepler.Nli.Engines.OxCompact.qrToQ (cqrToOxQR b.hi1) : ℝ)
    rw [cqrToR_eq_tQR_toQ, cqrToR_eq_tQR_toQ]; exact h1
  · change (Kepler.Nli.Engines.OxCompact.qrToQ (cqrToOxQR b.lo2) : ℝ) ≤ y3 ∧ y3 ≤ (Kepler.Nli.Engines.OxCompact.qrToQ (cqrToOxQR b.hi2) : ℝ)
    rw [cqrToR_eq_tQR_toQ, cqrToR_eq_tQR_toQ]; exact h2
  · change (qrToQ OxI.dZero : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (qrToQ OxI.dZero : ℝ)
    norm_num [OxI.dZero, qrToQ_def]
  · change (qrToQ OxI.dZero : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (qrToQ OxI.dZero : ℝ)
    norm_num [OxI.dZero, qrToQ_def]
  · change (qrToQ OxI.dZero : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (qrToQ OxI.dZero : ℝ)
    norm_num [OxI.dZero, qrToQ_def]

/-! ## 2. Chunked `FoldI evalLpFunI` alignment helpers -/

private theorem foldI_append {α : Type} {n : Nat}
    (step : List α → OxI.NNode n → Option α)
    (l1 l2 : List (OxI.NNode n)) (acc mid out : List α)
    (h1 : FoldI step l1 acc = some mid)
    (h2 : FoldI step l2 mid = some out) :
    FoldI step (l1 ++ l2) acc = some out := by
  induction l1 generalizing acc with
  | nil =>
    simp only [List.nil_append, FoldI] at h1 ⊢
    injection h1 with h; subst h; exact h2
  | cons nd rest ih =>
    simp only [List.cons_append, FoldI] at h1 ⊢
    cases hstep : step acc nd with
    | none => rw [hstep] at h1; cases h1
    | some v => rw [hstep] at h1; exact ih (v :: acc) h1

private theorem idxGetG_cons_self {α : Type} {v : α} {xs : List α} {k : Nat}
    (h1 : xs.length ≤ k) (h2 : k ≤ xs.length) :
    OxI.idxGetG (v :: xs) k = some v := by
  have hk : k = xs.length := Nat.le_antisymm h2 h1
  subst hk
  simp [OxI.idxGetG, OxI.nthOptG]

private theorem idxGetG_cons_of_lt {α : Type} {v : α} {xs : List α} {k : Nat}
    (hk : k < xs.length) :
    OxI.idxGetG (v :: xs) k =
      OxI.idxGetG xs k := by
  have hsub : (v :: xs).length - 1 - k = (xs.length - 1 - k) + 1 := by simp; omega
  simp only [OxI.idxGetG, hsub]
  rfl

private theorem evalLpFunI_mk1_0 (acc : List ((Fin 6 → ℝ) → ℝ)) :
    evalLpFunI acc (mk2 1 0 0) = some (fun x => x 0) := rfl
private theorem evalLpFunI_mk1_1 (acc : List ((Fin 6 → ℝ) → ℝ)) :
    evalLpFunI acc (mk2 1 1 0) = some (fun x => x 1) := rfl
private theorem evalLpFunI_mk1_2 (acc : List ((Fin 6 → ℝ) → ℝ)) :
    evalLpFunI acc (mk2 1 2 0) = some (fun x => x 2) := rfl

private theorem evalLpFunI_mkc (acc : List ((Fin 6 → ℝ) → ℝ)) (q : OxI.QR) :
    evalLpFunI acc (mkc q) = some (fun _ => (qrToQ q : ℝ)) := rfl

private theorem evalLpFunI_add (acc : List ((Fin 6 → ℝ) → ℝ)) (a b : Nat) :
    evalLpFunI acc (mk2 2 a b) =
      match OxI.idxGetG acc a,
            OxI.idxGetG acc b with
      | some A, some B => some (fun x => A x + B x)
      | _, _ => none := rfl

private theorem evalLpFunI_sub (acc : List ((Fin 6 → ℝ) → ℝ)) (a b : Nat) :
    evalLpFunI acc (mk2 3 a b) =
      match OxI.idxGetG acc a,
            OxI.idxGetG acc b with
      | some A, some B => some (fun x => A x - B x)
      | _, _ => none := rfl

private theorem evalLpFunI_mul (acc : List ((Fin 6 → ℝ) → ℝ)) (a b : Nat) :
    evalLpFunI acc (mk2 4 a b) =
      match OxI.idxGetG acc a,
            OxI.idxGetG acc b with
      | some A, some B => some (fun x => A x * B x)
      | _, _ => none := rfl

private theorem evalLpFunI_inv (acc : List ((Fin 6 → ℝ) → ℝ)) (a : Nat) :
    evalLpFunI acc (mk2 5 a 0) =
      match OxI.idxGetG acc a with
      | some A => some (fun x => (A x)⁻¹)
      | none => none := rfl

private theorem evalLpFunI_sqrt (acc : List ((Fin 6 → ℝ) → ℝ)) (a : Nat) (p0 p1 p2 p3 : OxI.QR) :
    evalLpFunI acc (mks a p0 p1 p2 p3) =
      match OxI.idxGetG acc a with
      | some A => some (fun x => Real.sqrt (A x))
      | none => none := rfl

private theorem evalLpFunI_atan (acc : List ((Fin 6 → ℝ) → ℝ)) (a : Nat) :
    evalLpFunI acc (mk2 11 a 0) =
      match OxI.idxGetG acc a with
      | some A => some (fun x => Real.arctan (A x))
      | none => none := rfl

private theorem evalLpFunI_mk7_0 (acc : List ((Fin 6 → ℝ) → ℝ)) :
    evalLpFunI acc (mk7 0) = some (fun _ => Real.pi / 2) := rfl
private theorem evalLpFunI_mk7_2 (acc : List ((Fin 6 → ℝ) → ℝ)) :
    evalLpFunI acc (mk7 2) = some (fun _ => Real.pi) := rfl
private theorem evalLpFunI_mk7_3 (acc : List ((Fin 6 → ℝ) → ℝ)) :
    evalLpFunI acc (mk7 3) = some (fun _ => sol0) := rfl
private theorem evalLpFunI_mk7_5 (acc : List ((Fin 6 → ℝ) → ℝ)) :
    evalLpFunI acc (mk7 5) = some (fun _ => (25 / 13 : ℝ) * const1) := rfl

private theorem tQR_dZero_R : (qrToQ OxI.dZero : ℝ) = (0 : ℝ) := by
  norm_num [OxI.dZero, qrToQ_def]
private theorem tQR_dOne_R : (qrToQ OxI.dOne : ℝ) = (1 : ℝ) := by
  norm_num [OxI.dOne, qrToQ_def]
private theorem tQR_dTwo_R : (qrToQ OxI.dTwo : ℝ) = (2 : ℝ) := by
  norm_num [OxI.dTwo, qrToQ_def]
private theorem tQR_half_R : (qrToQ ⟨1, 1⟩ : ℝ) = (1 / 2 : ℝ) := by
  norm_num [qrToQ_def]
private theorem tQR_mu1_R : (qrToQ ⟨247, 2499⟩ : ℝ) = (247 / 2500 : ℝ) := by
  norm_num [qrToQ_def]
private theorem tQR_mu2_R : (qrToQ ⟨1, 99⟩ : ℝ) = (1 / 100 : ℝ) := by
  norm_num [qrToQ_def]

private theorem muY_t11_eq' (a b : ℝ) :
    muY_t11 2 a b = (247 / 2500 : ℝ) - (1 / 100 : ℝ) * (a + b) := by
  unfold muY_t11; ring

private theorem one_add_const1_mul_pi : (1 + const1) * Real.pi = Real.pi + sol0 := by
  have h := Kepler.Nli.Kc.pi_mul_const1
  linarith

/-! ## 3. Universal symbolic `FoldI evalLpFunI` alignments for `mkEulerDagFlat6` & `mkMainDagFlat6` -/

private theorem eval_prefix_flat6 (p : StripParams) :
    ∃ acc24 : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (mkPrefixDagFlat6 p) [] = some acc24 ∧
      acc24.length = 24 ∧
      OxI.idxGetG acc24 0 = some (fun x => x 0) ∧
      OxI.idxGetG acc24 1 = some (fun x => x 1) ∧
      OxI.idxGetG acc24 2 = some (fun x => x 2) ∧
      OxI.idxGetG acc24 3 = some (fun x => x 1 + x 2) ∧
      OxI.idxGetG acc24 8 = some (fun x => x 0 + x 1) ∧
      OxI.idxGetG acc24 13 = some (fun x => x 0 + x 2) ∧
      OxI.idxGetG acc24 18 = some (fun x => x 0 * x 0) ∧
      OxI.idxGetG acc24 19 = some (fun x => x 1 * x 1) ∧
      OxI.idxGetG acc24 20 = some (fun x => x 2 * x 2) ∧
      OxI.idxGetG acc24 21 =
        some (fun x => slotY p.st234 (x 1) (x 2) * slotY p.st234 (x 1) (x 2)) ∧
      OxI.idxGetG acc24 22 =
        some (fun x => slotY p.st135 (x 0) (x 2) * slotY p.st135 (x 0) (x 2)) ∧
      OxI.idxGetG acc24 23 =
        some (fun x => slotY p.st126 (x 0) (x 1) * slotY p.st126 (x 0) (x 1)) := by
  unfold mkPrefixDagFlat6
  simp (discharger := simp only [List.length_cons, List.length_nil]; omega) only
    [FoldI, evalLpFunI_mk1_0, evalLpFunI_mk1_1, evalLpFunI_mk1_2, evalLpFunI_mkc,
     evalLpFunI_add, evalLpFunI_mul,
     idxGetG_cons_self, idxGetG_cons_of_lt, cqrToR_eq_tQR_toQ]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl

private theorem eval_mkEulerFlat6 (p : StripParams) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerDagFlat6 p) [] = some (ff :: fs) ∧
      ∀ x : Fin 6 → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
        ff x = -eulerAX_t11 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2)
          (slotY p.st234 (x 1) (x 2) * slotY p.st234 (x 1) (x 2))
          (slotY p.st135 (x 0) (x 2) * slotY p.st135 (x 0) (x 2))
          (slotY p.st126 (x 0) (x 1) * slotY p.st126 (x 0) (x 1)) := by
  rcases eval_prefix_flat6 p with ⟨acc24, h24, hlen24, a0, a1, a2, _, _, _, a18, a19, a20, a21, a22, a23⟩
  have htail : ∃ ff fs,
      FoldI evalLpFunI (mkEulerDagFlat6 p |>.drop 24) acc24 = some (ff :: fs) ∧
      ∀ x : Fin 6 → ℝ, 0 ≤ x 0 → 0 ≤ x 1 → 0 ≤ x 2 →
        ff x = -eulerAX_t11 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2)
          (slotY p.st234 (x 1) (x 2) * slotY p.st234 (x 1) (x 2))
          (slotY p.st135 (x 0) (x 2) * slotY p.st135 (x 0) (x 2))
          (slotY p.st126 (x 0) (x 1) * slotY p.st126 (x 0) (x 1)) := by
    have hdrop : (mkEulerDagFlat6 p).drop 24 = [
        mkc ⟨1, 1⟩, mk2 4 0 1, mk2 4 25 2, mk2 2 19 20, mk2 3 27 21,
        mk2 4 0 28, mk2 4 24 29, mk2 2 18 20, mk2 3 31 22, mk2 4 1 32,
        mk2 4 24 33, mk2 2 18 19, mk2 3 35 23, mk2 4 2 36, mk2 4 24 37,
        mk2 2 26 30, mk2 2 34 38, mk2 2 39 40, mkc OxI.dZero, mk2 3 42 41] := rfl
    rw [hdrop]
    simp (discharger := simp only [List.length_cons, hlen24]; omega) only
      [FoldI, evalLpFunI_mkc, evalLpFunI_add, evalLpFunI_sub, evalLpFunI_mul,
       idxGetG_cons_of_lt, idxGetG_cons_self, a0, a1, a2, a18, a19, a20, a21, a22, a23,
       tQR_half_R, tQR_dZero_R]
    refine ⟨_, _, rfl, fun x hx0 hx1 hx2 => ?_⟩
    unfold eulerAX_t11
    rw [Real.sqrt_mul_self hx0, Real.sqrt_mul_self hx1, Real.sqrt_mul_self hx2]
    ring
  rcases htail with ⟨ff, fs, hft, hval⟩
  refine ⟨ff, fs, ?_, hval⟩
  have hsplit : mkEulerDagFlat6 p = mkPrefixDagFlat6 p ++ (mkEulerDagFlat6 p).drop 24 := rfl
  rw [hsplit]
  exact foldI_append evalLpFunI _ _ [] _ _ h24 hft

set_option maxHeartbeats 800000 in
private theorem eval_mkMainFlat6 (p : StripParams) (sq0 sq1 sq2 sq3 : CQR) :
    ∃ ff fs, FoldI evalLpFunI (mkMainDagFlat6 p sq0 sq1 sq2 sq3) [] = some (ff :: fs) ∧
      ∀ x : Fin 6 → ℝ, 0 < x 0 → 0 < x 1 → 0 < x 2 →
        0 < deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2)
          (slotY p.st234 (x 1) (x 2) * slotY p.st234 (x 1) (x 2))
          (slotY p.st135 (x 0) (x 2) * slotY p.st135 (x 0) (x 2))
          (slotY p.st126 (x 0) (x 1) * slotY p.st126 (x 0) (x 1)) →
        ff x = taum (x 0) (x 1) (x 2)
            (slotY p.st234 (x 1) (x 2)) (slotY p.st135 (x 0) (x 2)) (slotY p.st126 (x 0) (x 1)) +
          slotD p.st234 (x 1) (x 2) + slotD p.st126 (x 0) (x 1) + slotD p.st135 (x 0) (x 2) -
          cqrToR p.thresh := by
  rcases eval_prefix_flat6 p with ⟨acc24, h24, hlen24, a0, a1, a2, a3, a8, a13, a18, a19, a20, a21, a22, a23⟩
  let fx1 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0
  let fx2 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1
  let fx3 : (Fin 6 → ℝ) → ℝ := fun x => x 2 * x 2
  let fx4 : (Fin 6 → ℝ) → ℝ := fun x => slotY p.st234 (x 1) (x 2) * slotY p.st234 (x 1) (x 2)
  let fx5 : (Fin 6 → ℝ) → ℝ := fun x => slotY p.st135 (x 0) (x 2) * slotY p.st135 (x 0) (x 2)
  let fx6 : (Fin 6 → ℝ) → ℝ := fun x => slotY p.st126 (x 0) (x 1) * slotY p.st126 (x 0) (x 1)
  let fD : (Fin 6 → ℝ) → ℝ := fun x => deltaX (fx1 x) (fx2 x) (fx3 x) (fx4 x) (fx5 x) (fx6 x)
  let fsD : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (fD x)
  let fd4 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (fx1 x) (fx2 x) (fx3 x) (fx4 x) (fx5 x) (fx6 x)
  let fd5 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (fx2 x) (fx3 x) (fx1 x) (fx5 x) (fx6 x) (fx4 x)
  let fd6 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (fx3 x) (fx1 x) (fx2 x) (fx6 x) (fx4 x) (fx5 x)
  -- Chunk 1: mkDeltaDagFlat6 (35 nodes -> acc59)
  have h59 : ∃ acc59, FoldI evalLpFunI mkDeltaDagFlat6 acc24 = some acc59 ∧
      acc59.length = 59 ∧
      OxI.idxGetG acc59 58 = some fD ∧
      OxI.idxGetG acc59 29 = some (fun _ => (2 : ℝ)) ∧
      (∀ i < 24, OxI.idxGetG acc59 i =
        OxI.idxGetG acc24 i) := by
    unfold mkDeltaDagFlat6
    simp (discharger := simp only [List.length_cons, hlen24]; omega) only
      [FoldI, evalLpFunI_mkc, evalLpFunI_add, evalLpFunI_sub, evalLpFunI_mul,
       idxGetG_cons_of_lt, idxGetG_cons_self, a18, a19, a20, a21, a22, a23, tQR_dTwo_R]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen24]
    · rw [idxGetG_cons_self (by simp only [List.length_cons, hlen24]; omega) (by simp only [List.length_cons, hlen24]; omega)]
      congr 1; funext x; dsimp only [fD, fx1, fx2, fx3, fx4, fx5, fx6, deltaX]; ring
    · simp (discharger := simp only [List.length_cons, hlen24]; omega) only
        [idxGetG_cons_of_lt, idxGetG_cons_self]
    · intro i hi
      simp (discharger := simp only [List.length_cons, hlen24]; omega) only [idxGetG_cons_of_lt]
  rcases h59 with ⟨acc59, hf59, hlen59, g58, g29_59, g_from59_24⟩
  -- Chunk 2: sqrt node (1 node -> acc60)
  have hf60 : FoldI evalLpFunI [mks 58 (cqrToOxQR sq0) (cqrToOxQR sq1) (cqrToOxQR sq2) (cqrToOxQR sq3)] acc59 =
      some (fsD :: acc59) := by
    simp only [FoldI, evalLpFunI_sqrt, g58]; rfl
  let acc60 := fsD :: acc59
  have hlen60 : acc60.length = 60 := by simp [acc60, hlen59]
  have g_from60_24 : ∀ i < 24, OxI.idxGetG acc60 i =
      OxI.idxGetG acc24 i := fun i hi => by
    rw [idxGetG_cons_of_lt (by omega), g_from59_24 i hi]
  have g0 : OxI.idxGetG acc60 0 = some (fun x => x 0) := by rw [g_from60_24 0 (by omega)]; exact a0
  have g1 : OxI.idxGetG acc60 1 = some (fun x => x 1) := by rw [g_from60_24 1 (by omega)]; exact a1
  have g2 : OxI.idxGetG acc60 2 = some (fun x => x 2) := by rw [g_from60_24 2 (by omega)]; exact a2
  have g3 : OxI.idxGetG acc60 3 = some (fun x => x 1 + x 2) := by rw [g_from60_24 3 (by omega)]; exact a3
  have g8 : OxI.idxGetG acc60 8 = some (fun x => x 0 + x 1) := by rw [g_from60_24 8 (by omega)]; exact a8
  have g13 : OxI.idxGetG acc60 13 = some (fun x => x 0 + x 2) := by rw [g_from60_24 13 (by omega)]; exact a13
  have g18 : OxI.idxGetG acc60 18 = some fx1 := by rw [g_from60_24 18 (by omega)]; exact a18
  have g19 : OxI.idxGetG acc60 19 = some fx2 := by rw [g_from60_24 19 (by omega)]; exact a19
  have g20 : OxI.idxGetG acc60 20 = some fx3 := by rw [g_from60_24 20 (by omega)]; exact a20
  have g21 : OxI.idxGetG acc60 21 = some fx4 := by rw [g_from60_24 21 (by omega)]; exact a21
  have g22 : OxI.idxGetG acc60 22 = some fx5 := by rw [g_from60_24 22 (by omega)]; exact a22
  have g23 : OxI.idxGetG acc60 23 = some fx6 := by rw [g_from60_24 23 (by omega)]; exact a23
  have g29 : OxI.idxGetG acc60 29 = some (fun _ => (2 : ℝ)) := by
    rw [idxGetG_cons_of_lt (by omega)]; exact g29_59
  have g59 : OxI.idxGetG acc60 59 = some fsD :=
    idxGetG_cons_self (by omega) (by omega)
  -- Chunk 3: d4 (15 nodes -> acc75)
  have h75 : ∃ acc75, FoldI evalLpFunI mkD4DagFlat6 acc60 = some acc75 ∧
      acc75.length = 75 ∧ OxI.idxGetG acc75 74 = some fd4 ∧
      (∀ i < 60, OxI.idxGetG acc75 i =
        OxI.idxGetG acc60 i) := by
    unfold mkD4DagFlat6
    simp (discharger := simp only [List.length_cons, hlen60]; omega) only
      [FoldI, evalLpFunI_add, evalLpFunI_sub, evalLpFunI_mul,
       idxGetG_cons_of_lt, idxGetG_cons_self, g18, g19, g20, g21, g22, g23, g29]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen60]
    · rw [idxGetG_cons_self (by simp only [List.length_cons, hlen60]; omega) (by simp only [List.length_cons, hlen60]; omega)]
      congr 1; funext x; dsimp only [fd4, deltaX4]; ring
    · intro i hi; simp (discharger := simp only [List.length_cons, hlen60]; omega) only [idxGetG_cons_of_lt]
  rcases h75 with ⟨acc75, hf75, hlen75, g74, g_from75⟩
  -- Chunk 4: d5 (15 nodes -> acc90)
  have h90 : ∃ acc90, FoldI evalLpFunI mkD5DagFlat6 acc75 = some acc90 ∧
      acc90.length = 90 ∧ OxI.idxGetG acc90 89 = some fd5 ∧
      (∀ i < 75, OxI.idxGetG acc90 i =
        OxI.idxGetG acc75 i) := by
    unfold mkD5DagFlat6
    simp (discharger := first | omega | (simp only [List.length_cons, hlen75]; omega)) only
      [FoldI, evalLpFunI_add, evalLpFunI_sub, evalLpFunI_mul,
       idxGetG_cons_of_lt, idxGetG_cons_self, g_from75, g18, g19, g20, g21, g22, g23, g29]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen75]
    · rw [idxGetG_cons_self (by simp only [List.length_cons, hlen75]; omega) (by simp only [List.length_cons, hlen75]; omega)]
      congr 1; funext x; dsimp only [fd5, deltaX4]; ring
    · intro i hi; simp (discharger := simp only [List.length_cons, hlen75]; omega) only [idxGetG_cons_of_lt]
  rcases h90 with ⟨acc90, hf90, hlen90, g89, g_from90⟩
  -- Chunk 5: d6 (15 nodes -> acc105)
  have h105 : ∃ acc105, FoldI evalLpFunI mkD6DagFlat6 acc90 = some acc105 ∧
      acc105.length = 105 ∧ OxI.idxGetG acc105 104 = some fd6 ∧
      (∀ i < 90, OxI.idxGetG acc105 i =
        OxI.idxGetG acc90 i) := by
    unfold mkD6DagFlat6
    simp (discharger := first | omega | (simp only [List.length_cons, hlen90]; omega)) only
      [FoldI, evalLpFunI_add, evalLpFunI_sub, evalLpFunI_mul,
       idxGetG_cons_of_lt, idxGetG_cons_self, g_from90, g_from75, g18, g19, g20, g21, g22, g23, g29]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen90]
    · rw [idxGetG_cons_self (by simp only [List.length_cons, hlen90]; omega) (by simp only [List.length_cons, hlen90]; omega)]
      congr 1; funext x; dsimp only [fd6, deltaX4]; ring
    · intro i hi; simp (discharger := simp only [List.length_cons, hlen90]; omega) only [idxGetG_cons_of_lt]
  rcases h105 with ⟨acc105, hf105, hlen105, g104, g_from105⟩
  -- Chunk 6: taum (43 nodes -> acc148)
  let ftaum : (Fin 6 → ℝ) → ℝ := fun x =>
    (1 + 25 / 13 * const1 * (x 0 - 2)) * (Real.pi / 2 + Real.arctan ((0 - fd4 x) * (2 * x 0 * fsD x)⁻¹)) +
    (1 + 25 / 13 * const1 * (x 1 - 2)) * (Real.pi / 2 + Real.arctan ((0 - fd5 x) * (2 * x 1 * fsD x)⁻¹)) +
    (1 + 25 / 13 * const1 * (x 2 - 2)) * (Real.pi / 2 + Real.arctan ((0 - fd6 x) * (2 * x 2 * fsD x)⁻¹)) -
    (Real.pi + sol0)
  have h148 : ∃ acc148, FoldI evalLpFunI mkTaumDagFlat6 acc105 = some acc148 ∧
      acc148.length = 148 ∧
      OxI.idxGetG acc148 144 = some (fun _ => sol0) ∧
      OxI.idxGetG acc148 147 = some ftaum ∧
      (∀ i < 105, OxI.idxGetG acc148 i =
        OxI.idxGetG acc105 i) ∧
      (∀ x : Fin 6 → ℝ, 0 < x 0 → 0 < x 1 → 0 < x 2 → 0 < fD x →
        ftaum x = taum (x 0) (x 1) (x 2)
          (slotY p.st234 (x 1) (x 2)) (slotY p.st135 (x 0) (x 2)) (slotY p.st126 (x 0) (x 1))) := by
    unfold mkTaumDagFlat6
    simp (discharger := first | omega | (simp only [List.length_cons, hlen105]; omega)) only
      [FoldI, evalLpFunI_mkc, evalLpFunI_add, evalLpFunI_sub, evalLpFunI_mul,
       evalLpFunI_inv, evalLpFunI_atan, evalLpFunI_mk7_0, evalLpFunI_mk7_2,
       evalLpFunI_mk7_3, evalLpFunI_mk7_5,
       idxGetG_cons_of_lt, idxGetG_cons_self,
       g_from105, g_from90, g_from75, g0, g1, g2, g29, g59, g74, g89, g104,
       tQR_dZero_R, tQR_dOne_R]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hlen105]
    · simp (discharger := simp only [List.length_cons, hlen105]; omega) only
        [idxGetG_cons_of_lt, idxGetG_cons_self]
    · rw [idxGetG_cons_self (by simp only [List.length_cons, hlen105]; omega) (by simp only [List.length_cons, hlen105]; omega)]
    · intro i hi; simp (discharger := simp only [List.length_cons, hlen105]; omega) only [idxGetG_cons_of_lt]
    · intro x hy1 hy2 hy3 hD
      rw [← taumX4Atn_eq_taum hy1 hy2 hy3 hD]
      unfold taumX4Atn
      dsimp only [ftaum, fsD, fD, fd4, fd5, fd6, fx1, fx2, fx3, fx4, fx5, fx6]
      have hsp1 : Real.sqrt (4 * (x 0 * x 0) * fD x) = 2 * x 0 * Real.sqrt (fD x) := by
        have e : (4 : ℝ) * (x 0 * x 0) = (2 * x 0) * (2 * x 0) := by ring
        rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * x 0) * (2 * x 0)),
            Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * x 0)]
      have hsp2 : Real.sqrt (4 * (x 1 * x 1) * fD x) = 2 * x 1 * Real.sqrt (fD x) := by
        have e : (4 : ℝ) * (x 1 * x 1) = (2 * x 1) * (2 * x 1) := by ring
        rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * x 1) * (2 * x 1)),
            Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * x 1)]
      have hsp3 : Real.sqrt (4 * (x 2 * x 2) * fD x) = 2 * x 2 * Real.sqrt (fD x) := by
        have e : (4 : ℝ) * (x 2 * x 2) = (2 * x 2) * (2 * x 2) := by ring
        rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * x 2) * (2 * x 2)),
            Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 2 * x 2)]
      change _ =
        (1 + const1 * (25 / 13) * (x 0 - 2)) * (Real.pi / 2 + Real.arctan (-fd4 x / Real.sqrt (4 * (x 0 * x 0) * fD x))) +
        (1 + const1 * (25 / 13) * (x 1 - 2)) * (Real.pi / 2 + Real.arctan (-fd5 x / Real.sqrt (4 * (x 1 * x 1) * fD x))) +
        (1 + const1 * (25 / 13) * (x 2 - 2)) * (Real.pi / 2 + Real.arctan (-fd6 x / Real.sqrt (4 * (x 2 * x 2) * fD x))) -
        (1 + const1) * Real.pi
      rw [hsp1, hsp2, hsp3, one_add_const1_mul_pi]
      simp only [div_eq_mul_inv, zero_sub]
      ring
  rcases h148 with ⟨acc148, hf148, hlen148, g144, g147, g_from148, hftaum⟩
  have g_from148_60 : ∀ i < 60, OxI.idxGetG acc148 i =
      OxI.idxGetG acc60 i := fun i hi => by
    rw [g_from148 i (by omega), g_from105 i (by omega), g_from90 i (by omega), g_from75 i hi]
  -- Chunk 7: slots + root (37 nodes -> acc185)
  have h185 : ∃ ff fs, FoldI evalLpFunI (mkSlotsRootDagFlat6 p) acc148 = some (ff :: fs) ∧
      ∀ x : Fin 6 → ℝ, ff x =
        ftaum x + slotD p.st234 (x 1) (x 2) + slotD p.st126 (x 0) (x 1) +
          slotD p.st135 (x 0) (x 2) - cqrToR p.thresh := by
    unfold mkSlotsRootDagFlat6
    simp (discharger := first | omega | (simp only [List.length_cons, hlen148]; omega)) only
      [FoldI, evalLpFunI_mkc, evalLpFunI_add, evalLpFunI_sub, evalLpFunI_mul,
       idxGetG_cons_of_lt, idxGetG_cons_self, g_from148_60, g3, g8, g13, g144, g147,
       cqrToR_eq_tQR_toQ, tQR_mu1_R, tQR_mu2_R]
    refine ⟨_, _, rfl, fun x => ?_⟩
    unfold slotD
    rw [muY_t11_eq' (x 1) (x 2), muY_t11_eq' (x 0) (x 1), muY_t11_eq' (x 0) (x 2)]
    ring
  rcases h185 with ⟨ff, fs, hf185, hff⟩
  refine ⟨ff, fs, ?_, fun x hy1 hy2 hy3 hD => ?_⟩
  · unfold mkMainDagFlat6
    have c1 := foldI_append evalLpFunI _ _ [] _ _ h24 hf59
    have c2 := foldI_append evalLpFunI _ _ [] _ _ c1 hf60
    have c3 := foldI_append evalLpFunI _ _ [] _ _ c2 hf75
    have c4 := foldI_append evalLpFunI _ _ [] _ _ c3 hf90
    have c5 := foldI_append evalLpFunI _ _ [] _ _ c4 hf105
    have c6 := foldI_append evalLpFunI _ _ [] _ _ c5 hf148
    exact foldI_append evalLpFunI _ _ [] _ _ c6 hf185
  · rw [hff x, hftaum x hy1 hy2 hy3 hD]

/-! ## 4. Universal `checkTreeRec_sound` and `stripCover_sound` (shared across ALL 35 triples!) -/

private theorem symGuard_contradict {sm : SymMode} {g : SymGuard} {b : CBox3}
    {y1 y2 y3 : ℝ}
    (hall : symGuardAllowed sm g = true)
    (hdisj : symGuardBoxOK b g = true)
    (hsym : symModeHolds sm y1 y2 y3)
    (hmem : boxMemR b y1 y2 y3) : False := by
  have h0 := hmem 0
  have h1 := hmem 1
  have h2 := hmem 2
  simp only [CBox3.loFn, CBox3.hiFn, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  cases g with
  | y2_lt_y1 =>
    have hlt := cqr_lt_iff hdisj
    cases sm <;> simp [symGuardAllowed, symModeHolds] at hall hsym
    · linarith [hsym.1, h0.1, h1.2, hlt]
    · linarith [hsym, h0.1, h1.2, hlt]
  | y3_lt_y2 =>
    have hlt := cqr_lt_iff hdisj
    cases sm <;> simp [symGuardAllowed, symModeHolds] at hall hsym
    · linarith [hsym.2, h1.1, h2.2, hlt]
    · linarith [hsym, h1.1, h2.2, hlt]
  | y3_lt_y1 =>
    have hlt := cqr_lt_iff hdisj
    cases sm <;> simp [symGuardAllowed, symModeHolds] at hall hsym
    linarith [hsym, h0.1, h2.2, hlt]

/-- Public general-box soundness of `Has140Core.checkTreeRec` on `Flat56` (shared by `CloseKit` & `Slot1Kit`). -/
theorem checkTreeRec_sound (p : StripParams) (sm : SymMode) (t : CoverTree3D)
    (hcert : checkTreeRec p sm t = true)
    {y1 y2 y3 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hsym : symModeHolds sm y1 y2 y3)
    (hmem : boxMemR t.box y1 y2 y3)
    (heul : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2))
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2)) :
    taum y1 y2 y3 (slotY p.st234 y2 y3) (slotY p.st135 y1 y3) (slotY p.st126 y1 y2) +
      slotD p.st234 y2 y3 + slotD p.st126 y1 y2 + slotD p.st135 y1 y3 > cqrToR p.thresh := by
  induction t with
  | leaf b cert =>
    dsimp only [checkTreeRec, checkLeaf3D] at hcert
    cases cert with
    | sym g =>
      rw [Bool.and_eq_true] at hcert
      exact False.elim (symGuard_contradict hcert.1 hcert.2 hsym hmem)
    | euler _ _ _ _ _ _ =>
      dsimp only at hcert
      cases hv : boxValidB (cBox3To6 b).lo (cBox3To6 b).hi
      · rw [hv] at hcert; cases hcert
      · rw [hv] at hcert
        change (match sEvalRoot56 false lpLit7S56 (mkSBox56 (cBox3To6 b)) (mkEulerDagFlat6 p) with
          | some root => Bool.casesOn (sSlackOk56 (mkSBox56 (cBox3To6 b)) root)
              (sCheckQuadCert56 (mkSBox56 (cBox3To6 b)) root) true
          | none => false) = true at hcert
        cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 (cBox3To6 b)) (mkEulerDagFlat6 p) with
        | none => rw [hr] at hcert; cases hcert
        | some r =>
          rw [hr] at hcert; dsimp only at hcert
          obtain ⟨ff, fs, hfold, hff⟩ := eval_mkEulerFlat6 p
          rw [foldI_evalLpFunI_eq_foldV2] at hfold
          have hAE := sEvalRoot56_sound (mkSBox56_ok hv) lpLit7S56_sound hfold hr
          have hm6 := mem_cBox3To6 hmem
          have hpos : 0 < ff (pad6 y1 y2 y3) := by
            cases hs : sSlackOk56 (mkSBox56 (cBox3To6 b)) r
            · rw [hs] at hcert; exact sCheckQuadCert56_pos hv hAE hcert _ hm6
            · exact sSlackOk56_pos (mkSBox56_ok hv) hAE hs _ hm6
          have heq := hff (pad6 y1 y2 y3) hy1.le hy2.le hy3.le
          rw [heq] at hpos
          simp only [pad6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpos
          linarith
    | main _ _ _ _ _ _ sq0 sq1 sq2 sq3 =>
      dsimp only at hcert
      cases hv : boxValidB (cBox3To6 b).lo (cBox3To6 b).hi
      · rw [hv] at hcert; cases hcert
      · rw [hv] at hcert
        change (match sEvalRoot56 false lpLit7S56 (mkSBox56 (cBox3To6 b)) (mkMainDagFlat6 p sq0 sq1 sq2 sq3) with
          | some root => Bool.casesOn (sSlackOk56 (mkSBox56 (cBox3To6 b)) root)
              (sCheckQuadCert56 (mkSBox56 (cBox3To6 b)) root) true
          | none => false) = true at hcert
        cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 (cBox3To6 b)) (mkMainDagFlat6 p sq0 sq1 sq2 sq3) with
        | none => rw [hr] at hcert; cases hcert
        | some r =>
          rw [hr] at hcert; dsimp only at hcert
          obtain ⟨ff, fs, hfold, hff⟩ := eval_mkMainFlat6 p sq0 sq1 sq2 sq3
          rw [foldI_evalLpFunI_eq_foldV2] at hfold
          have hAE := sEvalRoot56_sound (mkSBox56_ok hv) lpLit7S56_sound hfold hr
          have hm6 := mem_cBox3To6 hmem
          have hpos : 0 < ff (pad6 y1 y2 y3) := by
            cases hs : sSlackOk56 (mkSBox56 (cBox3To6 b)) r
            · rw [hs] at hcert; exact sCheckQuadCert56_pos hv hAE hcert _ hm6
            · exact sSlackOk56_pos (mkSBox56_ok hv) hAE hs _ hm6
          have heq := hff (pad6 y1 y2 y3) hy1 hy2 hy3 hD
          rw [heq] at hpos
          simp only [pad6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpos
          linarith
    | mainChol sq0 sq1 sq2 sq3 l0 l1 l2 =>
      dsimp only at hcert
      cases hv : boxValidB (cBox3To6 b).lo (cBox3To6 b).hi
      · rw [hv] at hcert; cases hcert
      · rw [hv] at hcert
        change (match sEvalRoot56 false lpLit7S56 (mkSBox56 (cBox3To6 b)) (mkMainDagFlat6 p sq0 sq1 sq2 sq3) with
          | some root => sCheckDualChol56 (mkSBox56 (cBox3To6 b)) root (vec6Nat l0 l1 l2 0 0 0)
          | none => false) = true at hcert
        cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 (cBox3To6 b)) (mkMainDagFlat6 p sq0 sq1 sq2 sq3) with
        | none => rw [hr] at hcert; cases hcert
        | some r =>
          rw [hr] at hcert; dsimp only at hcert
          obtain ⟨ff, fs, hfold, hff⟩ := eval_mkMainFlat6 p sq0 sq1 sq2 sq3
          rw [foldI_evalLpFunI_eq_foldV2] at hfold
          have hAE := sEvalRoot56_sound (mkSBox56_ok hv) lpLit7S56_sound hfold hr
          have hm6 := mem_cBox3To6 hmem
          have hpos := sCheckDualChol56_pos hv hAE (vec6Nat l0 l1 l2 0 0 0) hcert _ hm6
          have heq := hff (pad6 y1 y2 y3) hy1 hy2 hy3 hD
          rw [heq] at hpos
          simp only [pad6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpos
          linarith
  | node b d c l r ihl ihr =>
    dsimp only [checkTreeRec] at hcert
    simp only [Bool.and_eq_true] at hcert
    obtain ⟨⟨hsp, hl⟩, hr⟩ := hcert
    simp only [splitOK3C, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsp
    obtain ⟨hother, haxis⟩ := hsp
    rcases le_total ((![y1, y2, y3] : Fin 3 → ℝ) d) (cqrToR c) with hle | hge
    · refine ihl hl (fun i => ?_)
      by_cases hid : i = d
      · subst hid; rw [haxis.1, haxis.2.1]; exact ⟨(hmem i).1, hle⟩
      · have hi := hother i (List.mem_finRange i) hid
        rw [hi.1, hi.2.1]; exact hmem i
    · refine ihr hr (fun i => ?_)
      by_cases hid : i = d
      · subst hid; rw [haxis.2.2.1, haxis.2.2.2]; exact ⟨hge, (hmem i).2⟩
      · have hi := hother i (List.mem_finRange i) hid
        rw [hi.2.2.1, hi.2.2.2]; exact hmem i

/-- **Universal 3D strip cover soundness theorem (shared across ALL 35 `Has140` triples)**. -/
theorem stripCover_sound (p : StripParams) (sm : SymMode) (t : CoverTree3D)
    (hcert : checkStripTree p sm t = true)
    {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52)
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (hsym : symModeHolds sm y1 y2 y3)
    (heul : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2))
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3)
        (slotY p.st234 y2 y3 * slotY p.st234 y2 y3)
        (slotY p.st135 y1 y3 * slotY p.st135 y1 y3)
        (slotY p.st126 y1 y2 * slotY p.st126 y1 y2)) :
    taum y1 y2 y3 (slotY p.st234 y2 y3) (slotY p.st135 y1 y3) (slotY p.st126 y1 y2) +
      slotD p.st234 y2 y3 + slotD p.st126 y1 y2 + slotD p.st135 y1 y3 > cqrToR p.thresh := by
  simp only [checkStripTree, Bool.and_eq_true, decide_eq_true_eq] at hcert
  have hmem : boxMemR t.box y1 y2 y3 := by
    rw [hcert.1]
    intro i
    fin_cases i
    · constructor <;> { norm_num [rootBox3C, CBox3.loFn, CBox3.hiFn, cqrToR]; linarith }
    · constructor <;> { norm_num [rootBox3C, CBox3.loFn, CBox3.hiFn, cqrToR]; linarith }
    · constructor <;> { norm_num [rootBox3C, CBox3.loFn, CBox3.hiFn, cqrToR]; linarith }
  exact checkTreeRec_sound p sm t hcert.2 (by linarith) (by linarith) (by linarith) hsym hmem heul hD

end Kepler.Nli.Has140
