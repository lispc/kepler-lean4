/-
  Kepler.Text.Local.PentHexDirect.CertSoundFolds56A

  Tag-Guarded DAG Fold & Single-DAG `Flat56` Soundness Wrappers for `JEJTVGB_std5_concl`!
  Contents:
  1. `LpDeltaCondQuad5` (`t0 ∈ {0, 2}`, `t1, t2 ∈ {0, 1}`) and `LpDeltaCondSigLe1` (`t0 ∈ {0, 1}`, `t1 = t2 = 0`).
  2. Compositional `FoldI evalLpFunI` soundness for:
     - `mkEulerTaumNodes` (both `tagsOkEar56` and `sig ≤ 1` variants),
     - `mkLagrangeNum1Nodes`,
     - `mkLagrangeTaumNodes` (`tagsOkEar56`),
     - `mkCornerB3DeltaNodes` (zero-`atan`, zero-`sqrt` polynomial `deltaY` DAG).
  3. Single-DAG `checkLpTreeFlat56_single_sound` wrappers for all 6 certificate families.

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.CertCore56
public import Kepler.Text.Local.PentHexDirect.CertSoundAnalytic56
public import Kepler.Nli.Engines.LpCompact.FlatCoreSound
public import Kepler.Nli.Engines.LpCompact.Bridges
public import Kepler.Nli.Engines.LpCompact.BridgesEulerCos

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6 (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)
open Kepler.OxIslandBridge (tNNode tQR)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 1. Tag-Guarded Preconditions & `lpDihBlock` Fold -/

/-- Guarded dihedral preconditions matching `tagsOkEar56`:
`k = 0`: `tag ∈ {0, 2}` (`shift_hi`: `-1 < t0`); `k = 1, 2`: `tag ∈ {0, 1}` (`shift_lo`: `t1, t2 < 1`). -/
structure LpDeltaCondQuad5 (root : CBox6) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → 0 < deltaXY x
  shift_hi_0 : ∀ x, (tBox root).mem x →
    -1 < -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
      (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹
  shift_lo_1 : ∀ x, (tBox root).mem x →
    -(deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) *
      (x 1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1
  shift_lo_2 : ∀ x, (tBox root).mem x →
    -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) *
      (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1

/-- Guarded dihedral preconditions matching `tags ≤ 1` (`1A_mid`, `5T1_mid`):
`k = 0`: `tag ∈ {0, 1}` (`shift_lo`: `t0 < 1`); `k = 1, 2`: `tag = 0` (plain `arctan`, no shift). -/
structure LpDeltaCondSigLe1 (root : CBox6) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → 0 < deltaXY x
  shift_lo_0 : ∀ x, (tBox root).mem x →
    -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
      (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1

private theorem arctan_shift_lo_5 {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by linarith); rw [Real.arctan_one] at h
  rw [show (t + 1) * (1 - t)⁻¹ = (t + 1) / (1 - t * 1) by rw [div_eq_mul_inv]; congr 1; ring, ← h]; ring
private theorem dX4_S_eq_5 (x1 x2 x3 x4 x5 x6 : ℝ) :
    (x5 - x3) * (x2 - x6) + x1 * ((x1 + x2 + x3 + x4 + x5 + x6) - x1 * 2 - x4 * 3) = deltaX4 x1 x2 x3 x4 x5 x6 := by
  unfold deltaX4; ring
private theorem cycPerm_lt_5 (k : Nat) (hk : k < 3) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k; i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
  match k with | 0 | 1 | 2 => simp [cycPerm] | _ + 3 => omega
private theorem cycPerm_sumX_5 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k; let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    p i1 * p i1 + p i2 * p i2 + p i3 * p i3 + p i4 * p i4 + p i5 * p i5 + p i6 * p i6 = sumX x := by
  match k with
  | 0 => dsimp [cycPerm, sumX]; simp [fin6_2, fin6_3, fin6_4, fin6_5]
  | 1 | 2 => dsimp [cycPerm, sumX]; simp [fin6_2, fin6_3, fin6_4, fin6_5]; ring
  | _ + 3 => omega
private theorem cycPerm_deltaX_5 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k; let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    deltaX (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) = deltaXY x := by
  match k with
  | 0 => dsimp [cycPerm, deltaXY]; simp [fin6_2, fin6_3, fin6_4, fin6_5]
  | 1 | 2 => dsimp [cycPerm, deltaXY]; simp [fin6_2, fin6_3, fin6_4, fin6_5]; unfold deltaX; ring
  | _ + 3 => omega
private theorem cycDihY_eq_5 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k; let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    dihY (p i1) (p i2) (p i3) (p i4) (p i5) (p i6) = cycDihY k x := by
  match k with | 0 | 1 | 2 => rfl | _ + 3 => omega

private inductive SRef | p (i : Nat) | s (k : Nat) | e (k : Nat)
private noncomputable def sGet (ext : List (Nat × ((Fin 6 → ℝ) → ℝ))) (m : List ((Fin 6 → ℝ) → ℝ)) :
    SRef → Option ((Fin 6 → ℝ) → ℝ)
  | .p i => match i with
    | 0 => some (fun x => x 0) | 1 => some (fun x => x 1) | 2 => some (fun x => x 2)
    | 3 => some (fun x => x 3) | 4 => some (fun x => x 4) | 5 => some (fun x => x 5)
    | 6 => some (fun x => x 0 * x 0) | 7 => some (fun x => x 1 * x 1) | 8 => some (fun x => x 2 * x 2)
    | 9 => some (fun x => x 3 * x 3) | 10 => some (fun x => x 4 * x 4) | 11 => some (fun x => x 5 * x 5)
    | 12 => some (fun _ => 0) | 13 => some (fun _ => 1) | 14 => some (fun _ => 2)
    | 15 => some (fun _ => 3) | 16 => some (fun _ => 4) | 17 => some (fun _ => Real.pi / 2)
    | 18 => some (fun _ => Real.pi / 4) | 19 => some (fun _ => Real.pi)
    | 20 => some (fun _ => sol0) | 22 => some (fun _ => (25 / 13 : ℝ) * const1) | _ => none
  | .s k => if k < m.length then idxGetG m k else none
  | .e k => (ext[k]?).map Prod.snd
private def sIdx (b : Nat) (ext : List (Nat × ((Fin 6 → ℝ) → ℝ))) : SRef → Nat
  | .p i => i | .s k => b + k | .e k => ((ext[k]?).map Prod.fst).getD 0
private def sn (op : Nat) (a b : SRef) : Nat × SRef × SRef × OxI.QR := (op, a, b, ⟨0, 0⟩)
private def sc (q : OxI.QR) : Nat × SRef × SRef × OxI.QR := (0, .p 0, .p 0, q)
private def sToN (b : Nat) (ext : List (Nat × ((Fin 6 → ℝ) → ℝ))) : Nat × SRef × SRef × OxI.QR → OxI.NNode 6
  | (0, _, _, q) => mkc q | (op, a, b', _) => mk2 op (sIdx b ext a) (sIdx b ext b')
private noncomputable def pushS (ext : List (Nat × ((Fin 6 → ℝ) → ℝ))) (m : List ((Fin 6 → ℝ) → ℝ)) :
    Nat × SRef × SRef × OxI.QR → Option ((Fin 6 → ℝ) → ℝ)
  | (0, _, _, q) => some (fun _ => (qrToQ q : ℝ))
  | (2, a, b, _) => match sGet ext m a, sGet ext m b with | some A, some B => some (fun x => A x + B x) | _, _ => none
  | (3, a, b, _) => match sGet ext m a, sGet ext m b with | some A, some B => some (fun x => A x - B x) | _, _ => none
  | (4, a, b, _) => match sGet ext m a, sGet ext m b with | some A, some B => some (fun x => A x * B x) | _, _ => none
  | (5, a, _, _) => match sGet ext m a with | some A => some (fun x => (A x)⁻¹) | none => none
  | (6, a, _, _) => match sGet ext m a with | some A => some (fun x => Real.sqrt (A x)) | none => none
  | (11, a, _, _) => match sGet ext m a with | some A => some (fun x => Real.arctan (A x)) | none => none
  | _ => none
private noncomputable def runS (ext : List (Nat × ((Fin 6 → ℝ) → ℝ))) :
    List (Nat × SRef × SRef × OxI.QR) → List ((Fin 6 → ℝ) → ℝ) → Option (List ((Fin 6 → ℝ) → ℝ))
  | [], m => some m
  | nd :: rest, m => match pushS ext m nd with | some f => runS ext rest (f :: m) | none => none
private lemma all_mem_cons {α : Type*} {P : α → Prop} {a : α} {l : List α} : (∀ x ∈ a :: l, P x) ↔ P a ∧ (∀ x ∈ l, P x) := by simp
private lemma all_mem_nil {α : Type*} {P : α → Prop} : (∀ x ∈ ([] : List α), P x) ↔ True := by simp
private lemma all_mem_append {α : Type*} {P : α → Prop} {l₁ l₂ : List α} :
    (∀ x ∈ l₁ ++ l₂, P x) ↔ (∀ x ∈ l₁, P x) ∧ (∀ x ∈ l₂, P x) := by simp [or_imp, forall_and]
private lemma nthOptG_append_left {β : Type} : ∀ (m acc : List β) (k : Nat), k < m.length → nthOptG (m ++ acc) k = nthOptG m k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _) | _ :: _, _, 0, _ => rfl | _ :: ms, acc, k + 1, hk => nthOptG_append_left ms acc k (Nat.lt_of_succ_lt_succ hk)
private lemma sGet_p_ok {acc0 : List ((Fin 6 → ℝ) → ℝ)} (hinv : LpPreludeInv acc0) (hl : 24 ≤ acc0.length) :
    ∀ i f, sGet [] [] (.p i) = some f → i < acc0.length ∧ idxGetG acc0 i = some f := fun i f hf => by
  have ok : ∀ {g}, sGet [] [] (.p i) = some g → idxGetG acc0 i = some g → i < 24 → i < acc0.length ∧ idxGetG acc0 i = some f :=
    fun hpg hg hi => by rw [hpg, Option.some.injEq] at hf; exact ⟨by omega, hf ▸ hg⟩
  match i with
  | 0 => exact ok rfl (hinv.hy 0) (by omega) | 1 => exact ok rfl (hinv.hy 1) (by omega) | 2 => exact ok rfl (hinv.hy 2) (by omega)
  | 3 => exact ok rfl (hinv.hy 3) (by omega) | 4 => exact ok rfl (hinv.hy 4) (by omega) | 5 => exact ok rfl (hinv.hy 5) (by omega)
  | 6 => exact ok rfl (hinv.hx 0) (by omega) | 7 => exact ok rfl (hinv.hx 1) (by omega) | 8 => exact ok rfl (hinv.hx 2) (by omega)
  | 9 => exact ok rfl (hinv.hx 3) (by omega) | 10 => exact ok rfl (hinv.hx 4) (by omega) | 11 => exact ok rfl (hinv.hx 5) (by omega)
  | 12 => exact ok rfl hinv.hc0 (by omega) | 13 => exact ok rfl hinv.hc1 (by omega) | 14 => exact ok rfl hinv.hc2 (by omega)
  | 15 => exact ok rfl hinv.hc3 (by omega) | 16 => exact ok rfl hinv.hc4 (by omega) | 17 => exact ok rfl hinv.hPi2 (by omega)
  | 18 => exact ok rfl hinv.hPi4 (by omega) | 19 => exact ok rfl hinv.hPi (by omega) | 20 => exact ok rfl hinv.hSol0 (by omega)
  | 22 => exact ok rfl hinv.hRhoSlope (by omega) | 21 | 23 | _ + 24 => simp [sGet] at hf
private lemma foldI_eq_runS {b : Nat} {acc0 : List ((Fin 6 → ℝ) → ℝ)} (ext : List (Nat × ((Fin 6 → ℝ) → ℝ)))
    (hb : acc0.length = b) (hinv : LpPreludeInv acc0) (hl24 : 24 ≤ b)
    (hext : ∀ p ∈ ext, p.1 < b ∧ idxGetG acc0 p.1 = some p.2) :
    ∀ (nodes : List (Nat × SRef × SRef × OxI.QR)) (m m' : List ((Fin 6 → ℝ) → ℝ)),
      runS ext nodes m = some m' → FoldI evalLpFunI (nodes.map (sToN b ext)) (m ++ acc0) = some (m' ++ acc0)
  | [], m, m', h => by simp only [runS, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, m, m', h => by
      simp only [runS] at h; cases hp : pushS ext m nd with
      | none => simp [hp] at h
      | some f =>
        simp only [hp] at h
        have hg : ∀ r A, sGet ext m r = some A → idxGetG (m ++ acc0) (sIdx b ext r) = some A := fun r A hA => by
          cases r with
          | p i => obtain ⟨hlt, hidx⟩ := sGet_p_ok hinv (hb ▸ hl24) i A hA; rw [sIdx, idxGetG_append m acc0 i (hb ▸ hlt)]; exact hidx
          | s k =>
            dsimp only [sGet] at hA; split_ifs at hA with hlt; unfold idxGetG sIdx
            rw [show (m ++ acc0).length - 1 - (b + k) = m.length - 1 - k by simp [List.length_append, hb]; omega,
              nthOptG_append_left m acc0 (m.length - 1 - k) (by omega)]; exact hA
          | e k =>
            dsimp only [sGet] at hA
            cases hge : ext[k]? with
            | none => simp [hge] at hA
            | some p =>
              simp only [hge, Option.map_some, Option.some.injEq] at hA
              obtain ⟨hpb, hpidx⟩ := hext p (List.mem_of_getElem? hge)
              simp only [sIdx, hge, Option.map_some, Option.getD_some]; rw [idxGetG_append m acc0 p.1 (hb ▸ hpb), hpidx, hA]
        have hev : evalLpFunI (m ++ acc0) (sToN b ext nd) = some f := by
          rcases nd with ⟨op, a, b0, q⟩
          match op with
          | 0 => simpa [pushS, evalLpFunI, evalLpFun, sToN, mkc] using hp
          | 2 | 3 | 4 =>
            dsimp only [pushS] at hp
            cases ha : sGet ext m a <;> simp [ha] at hp
            cases hb' : sGet ext m b0 <;> simp [hb'] at hp
            subst hp; simp only [sToN, evalLpFunI, evalLpFun, mk2, hg _ _ ha, hg _ _ hb']
          | 5 | 6 | 11 =>
            dsimp only [pushS] at hp
            cases ha : sGet ext m a <;> simp [ha] at hp
            subst hp; simp only [sToN, evalLpFunI, evalLpFun, mk2, hg _ _ ha]
          | 1 | 7 | 8 | 9 | 10 | _ + 12 => simp [pushS] at hp
        exact fold_cons_eq hev (foldI_eq_runS ext hb hinv hl24 hext rest (f :: m) m' h)

/-- Guarded compositional fold of `lpDihBlock`: requires ONLY the shift condition for the actual `tag` used. -/
theorem fold_lpDihBlock_guarded5 {root : CBox6}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdpos : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (k : Nat) (hk : k < 3) (tag : Nat)
    (hlo : (tag == 1) = true → ∀ x, (tBox root).mem x →
      let (i1, i2, i3, i4, i5, i6) := cycPerm k;
      let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
      -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
        (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (hhi : (tag == 0) = false → (tag == 1) = false → ∀ x, (tBox root).mem x →
      let (i1, i2, i3, i4, i5, i6) := cycPerm k;
      let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
      -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
        (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x, (tBox root).mem x → f_dih x = cycDihY k x) := by
  have hlt := cycPerm_lt_5 k hk; unfold lpDihBlock
  generalize hperm : cycPerm k = tup at hlt hlo hhi ⊢
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩; rcases hlt with ⟨h1, h2, h3, h4, h5, h6⟩
  have hbase : 51 ≤ acc.length := hinv.hlen51
  let ext : List (Nat × ((Fin 6 → ℝ) → ℝ)) :=
    [(6 + i5, fun x => x ⟨i5, h5⟩ * x ⟨i5, h5⟩), (6 + i3, fun x => x ⟨i3, h3⟩ * x ⟨i3, h3⟩),
     (6 + i2, fun x => x ⟨i2, h2⟩ * x ⟨i2, h2⟩), (6 + i6, fun x => x ⟨i6, h6⟩ * x ⟨i6, h6⟩),
     (6 + i4, fun x => x ⟨i4, h4⟩ * x ⟨i4, h4⟩), (6 + i1, fun x => x ⟨i1, h1⟩ * x ⟨i1, h1⟩),
     (i1, fun x => x ⟨i1, h1⟩), (49, sumX), (50, fun x => Real.sqrt (deltaXY x) * 2)]
  have hext : ∀ p ∈ ext, p.1 < acc.length ∧ idxGetG acc p.1 = some p.2 := by
    simp only [ext, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      first | exact ⟨by omega, hinv.hx ⟨i5, h5⟩⟩ | exact ⟨by omega, hinv.hx ⟨i3, h3⟩⟩ |
        exact ⟨by omega, hinv.hx ⟨i2, h2⟩⟩ | exact ⟨by omega, hinv.hx ⟨i6, h6⟩⟩ |
        exact ⟨by omega, hinv.hx ⟨i4, h4⟩⟩ | exact ⟨by omega, hinv.hx ⟨i1, h1⟩⟩ |
        exact ⟨by omega, hinv.hy ⟨i1, h1⟩⟩ | exact ⟨by omega, hinv.hS⟩ | exact ⟨by omega, hinv.h2SqrtD⟩
  let coreS := [sn 3 (.e 0) (.e 1), sn 3 (.e 2) (.e 3), sn 4 (.s 0) (.s 1), sn 4 (.e 4) (.p 15), sn 4 (.e 5) (.p 14),
    sn 3 (.e 7) (.s 4), sn 3 (.s 5) (.s 3), sn 4 (.e 5) (.s 6), sn 2 (.s 2) (.s 7), sn 3 (.p 12) (.s 8),
    sn 4 (.e 6) (.e 8), sn 5 (.s 10) (.p 0), sn 4 (.s 9) (.s 11)]
  have hd4_eq : ∀ x, (0 : ℝ) - ((x ⟨i5, h5⟩ * x ⟨i5, h5⟩ - x ⟨i3, h3⟩ * x ⟨i3, h3⟩) * (x ⟨i2, h2⟩ * x ⟨i2, h2⟩ - x ⟨i6, h6⟩ * x ⟨i6, h6⟩) +
      x ⟨i1, h1⟩ * x ⟨i1, h1⟩ * (sumX x - x ⟨i1, h1⟩ * x ⟨i1, h1⟩ * 2 - x ⟨i4, h4⟩ * x ⟨i4, h4⟩ * 3)) =
      -(deltaX4 (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) (x ⟨i2, h2⟩ * x ⟨i2, h2⟩) (x ⟨i3, h3⟩ * x ⟨i3, h3⟩)
        (x ⟨i4, h4⟩ * x ⟨i4, h4⟩) (x ⟨i5, h5⟩ * x ⟨i5, h5⟩) (x ⟨i6, h6⟩ * x ⟨i6, h6⟩)) := fun x => by
    have hS := cycPerm_sumX_5 k hk x; rw [hperm] at hS; dsimp only at hS; simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hS
    rw [← hS]; have := dX4_S_eq_5 (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) (x ⟨i2, h2⟩ * x ⟨i2, h2⟩) (x ⟨i3, h3⟩ * x ⟨i3, h3⟩)
      (x ⟨i4, h4⟩ * x ⟨i4, h4⟩) (x ⟨i5, h5⟩ * x ⟨i5, h5⟩) (x ⟨i6, h6⟩ * x ⟨i6, h6⟩); linarith
  have hplain_eq : ∀ x, (tBox root).mem x →
      Real.pi / 2 + Real.arctan
        ((0 - ((x ⟨i5, h5⟩ * x ⟨i5, h5⟩ - x ⟨i3, h3⟩ * x ⟨i3, h3⟩) * (x ⟨i2, h2⟩ * x ⟨i2, h2⟩ - x ⟨i6, h6⟩ * x ⟨i6, h6⟩) +
          x ⟨i1, h1⟩ * x ⟨i1, h1⟩ * (sumX x - x ⟨i1, h1⟩ * x ⟨i1, h1⟩ * 2 - x ⟨i4, h4⟩ * x ⟨i4, h4⟩ * 3))) *
        (x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2))⁻¹) = cycDihY k x := fun x hx => by
    have hypos := hpos x hx ⟨i1, h1⟩
    have hsym := cycPerm_deltaX_5 k hk x; have hdy := cycDihY_eq_5 k hk x
    rw [hperm] at hsym hdy; dsimp only at hsym hdy; simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hsym hdy
    rw [← hdy, Kepler.Text.OxAtanBridge.dihY_eq_atn hypos (by rw [hsym]; exact hdpos x hx), hsym, hd4_eq x]
    rw [show x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) * deltaXY x) by
      rw [sqrt_4_mul_sq_mul_5 hypos]; ring]
  have run_dih : ∀ tailS m', runS ext (coreS ++ tailS) [] = some m' →
      FoldI evalLpFunI ((coreS ++ tailS).map (sToN acc.length ext)) acc = some (m' ++ acc) := fun tailS m' hr =>
    foldI_eq_runS ext rfl hinv.toLpPreludeInv (by omega) hext (coreS ++ tailS) [] m' hr
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte]
    have hrun := run_dih [sn 11 (.s 12) (.p 0), sn 2 (.p 17) (.s 13)] _ rfl
    dsimp only [coreS, ext] at hrun; simp only [List.map_append, List.map_cons, List.map_nil, sToN, sn, sIdx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some] at hrun
    exact ⟨_, _, hrun, rfl, hplain_eq⟩
  · have ht0f : (tag == 0) = false := Bool.eq_false_iff.mpr ht0; simp only [ht0f, Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte]
      have hrun := run_dih [sn 2 (.s 12) (.p 13), sn 3 (.p 13) (.s 12), sn 5 (.s 14) (.p 0), sn 4 (.s 13) (.s 15), sn 11 (.s 16) (.p 0), sn 2 (.p 18) (.s 17)] _ rfl
      dsimp only [coreS, ext] at hrun; simp only [List.map_append, List.map_cons, List.map_nil, sToN, sn, sIdx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some] at hrun
      exact ⟨_, _, hrun, rfl, fun x hx => by have hsh := hlo ht1 x hx; dsimp only at hsh; simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hsh; rw [arctan_shift_lo_5 (by rw [hd4_eq x]; exact hsh)]; exact hplain_eq x hx⟩
    · have ht1f : (tag == 1) = false := Bool.eq_false_iff.mpr ht1; simp only [ht1f, Bool.false_eq_true, ↓reduceIte]
      have hrun := run_dih [sn 3 (.s 12) (.p 13), sn 2 (.s 12) (.p 13), sn 5 (.s 14) (.p 0), sn 4 (.s 13) (.s 15), sn 11 (.s 16) (.p 0), sn 4 (.p 18) (.p 15), sn 2 (.s 18) (.s 17)] _ rfl
      dsimp only [coreS, ext] at hrun; simp only [List.map_append, List.map_cons, List.map_nil, sToN, sn, sIdx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some] at hrun
      exact ⟨_, _, hrun, rfl, fun x hx => by have hsh := hhi ht0f ht1f x hx; dsimp only at hsh; simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hsh; rw [arctan_shift_hi (by rw [hd4_eq x]; exact hsh)]; exact hplain_eq x hx⟩

private theorem fold_bSol_5 (acc0 : List ((Fin 6 → ℝ) → ℝ)) (hlen0 : acc0.length = 51) (hinv0 : LpDeltaInv acc0) :
    ∃ (n63 : (Fin 6 → ℝ) → ℝ) (mSol : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI
        [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
         mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] acc0 =
        some (n63 :: mSol ++ acc0) ∧ mSol.length = 12 ∧
      (∀ x, n63 x = Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))⁻¹) * 2) := by
  let ext : List (Nat × ((Fin 6 → ℝ) → ℝ)) :=
    [(25, fun x => x 1 * x 1 + x 2 * x 2 - x 3 * x 3), (29, fun x => x 0 * x 0 + x 2 * x 2 - x 4 * x 4),
     (33, fun x => x 0 * x 0 + x 1 * x 1 - x 5 * x 5), (45, fun x => Real.sqrt (deltaXY x))]
  have hf := foldI_eq_runS ext hlen0 hinv0.toLpPreludeInv (by omega)
    (by simp only [ext, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl|rfl|rfl|rfl) <;>
          first | exact ⟨by omega, hinv0.ha1⟩ | exact ⟨by omega, hinv0.ha2⟩ | exact ⟨by omega, hinv0.ha3⟩ | exact ⟨by omega, hinv0.hsqrtD⟩)
    [sn 4 (.p 1) (.p 2), sn 4 (.p 0) (.s 0), sn 4 (.s 1) (.p 14), sn 4 (.p 0) (.e 0),
     sn 4 (.p 1) (.e 1), sn 2 (.s 3) (.s 4), sn 4 (.p 2) (.e 2), sn 2 (.s 5) (.s 6),
     sn 2 (.s 2) (.s 7), sn 5 (.s 8) (.p 0), sn 4 (.e 3) (.s 9), sn 11 (.s 10) (.p 0), sn 4 (.s 11) (.p 14)] [] _ rfl
  dsimp only [ext] at hf
  simp only [List.map_cons, List.map_nil, sToN, sn, sIdx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some] at hf
  refine ⟨_, _, hf, rfl, fun x => by unfold twoEulerAY; ring⟩

private theorem tagsOkEar56_parts {sig : Nat} (h : tagsOkEar56 sig = true) :
    ((sig % 4 == 0) = true ∨ (sig % 4 == 2) = true) ∧
    (((sig / 4) % 4 == 0) = true ∨ ((sig / 4) % 4 == 1) = true) ∧
    (((sig / 16) % 4 == 0) = true ∨ ((sig / 16) % 4 == 1) = true) := by
  unfold tagsOkEar56 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_, ?_⟩
  · have h1 := h.1.2; simp only [beq_iff_eq]; omega
  · have h2 := h.2; simp only [beq_iff_eq]; omega

/-! ## 2. Compositional Folds for `mkEulerTaumNodes` (Both Tag Regimes) -/

/-- Shared tail fold for `mkEulerTaumNodes` given the 3 folded dihedral blocks. -/
private noncomputable def shTerm5 (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  match k with
  | 0 => -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) * (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹
  | 1 => -(deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) * (x 1 * (Real.sqrt (deltaXY x) * 2))⁻¹
  | _ => -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) * (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹

private theorem fold_bSol_and_dih_5 {root : CBox6}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) (hdpos : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (sig : Nat) (s0 s1 s2 s3 : OxI.QR)
    (ht0_lo : (sig % 4 == 1) = true → ∀ x, (tBox root).mem x → shTerm5 0 x < 1)
    (ht0_hi : (sig % 4 == 0) = false → (sig % 4 == 1) = false → ∀ x, (tBox root).mem x → -1 < shTerm5 0 x)
    (ht1_lo : ((sig / 4) % 4 == 1) = true → ∀ x, (tBox root).mem x → shTerm5 1 x < 1)
    (ht1_hi : ((sig / 4) % 4 == 0) = false → ((sig / 4) % 4 == 1) = false → ∀ x, (tBox root).mem x → -1 < shTerm5 1 x)
    (ht2_lo : ((sig / 16) % 4 == 1) = true → ∀ x, (tBox root).mem x → shTerm5 2 x < 1)
    (ht2_hi : ((sig / 16) % 4 == 0) = false → ((sig / 16) % 4 == 1) = false → ∀ x, (tBox root).mem x → -1 < shTerm5 2 x) :
    let t0 := sig % 4; let t1 := (sig / 4) % 4; let t2 := (sig / 16) % 4
    let b0 := 64; let b1 := b0 + (lpDihBlock 0 t0 b0).length; let b2 := b1 + (lpDihBlock 1 t1 b1).length; let b := b2 + (lpDihBlock 2 t2 b2).length
    ∃ (n63 fd0 fd1 fd2 : (Fin 6 → ℝ) → ℝ) (accD2 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI ((lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24) ++
          [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33, mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] ++
          lpDihBlock 0 t0 b0 ++ lpDihBlock 1 t1 b1 ++ lpDihBlock 2 t2 b2) [] = some accD2 ∧
      accD2.length = b ∧ LpDeltaInv accD2 ∧ 64 ≤ b ∧
      b0 + (lpDihBlock 0 t0 b0).length - 1 < b ∧ b1 + (lpDihBlock 1 t1 b1).length - 1 < b ∧ b2 + (lpDihBlock 2 t2 b2).length - 1 < b ∧
      idxGetG accD2 63 = some n63 ∧ idxGetG accD2 (b0 + (lpDihBlock 0 t0 b0).length - 1) = some fd0 ∧
      idxGetG accD2 (b1 + (lpDihBlock 1 t1 b1).length - 1) = some fd1 ∧ idxGetG accD2 (b2 + (lpDihBlock 2 t2 b2).length - 1) = some fd2 ∧
      (∀ x, n63 x = Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))⁻¹) * 2) ∧
      (∀ x, (tBox root).mem x → fd0 x = cycDihY 0 x) ∧ (∀ x, (tBox root).mem x → fd1 x = cycDihY 1 x) ∧ (∀ x, (tBox root).mem x → fd2 x = cycDihY 2 x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3; obtain ⟨n63, mSol, hfoldSol, hlenSol, hn63_eq⟩ := fold_bSol_5 acc0 hlen0 hinv0
  set accS := (n63 :: mSol) ++ acc0; have hinvS : LpDeltaInv accS := hinv0.append (n63 :: mSol); have hlenS : accS.length = 64 := by simp [accS, hlenSol, hlen0]
  have hget63 : idxGetG accS 63 = some n63 := by rw [show (63 : Nat) = acc0.length + mSol.length from by rw [hlen0, hlenSol]]; exact get_head_lp n63 mSol acc0
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64; set b1 := b0 + (lpDihBlock 0 t0 b0).length; set b2 := b1 + (lpDihBlock 1 t1 b1).length; set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock_guarded5 hpos hdpos 0 (by omega) t0 ht0_lo ht0_hi accS hinvS
  rw [hlenS] at hfd0 hld0; set accD0 := (fd0 :: md0) ++ accS; have hinvD0 := hinvS.append (fd0 :: md0)
  have hlenD0 : accD0.length = b1 := by dsimp [accD0, b1]; simp only [List.length_cons, List.length_append] at hld0 ⊢; rw [hlenS]; simp only [b0] at hld0 ⊢; omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock_guarded5 hpos hdpos 1 (by omega) t1 ht1_lo ht1_hi accD0 hinvD0
  rw [hlenD0] at hfd1 hld1; set accD1 := (fd1 :: md1) ++ accD0; have hinvD1 := hinvD0.append (fd1 :: md1)
  have hlenD1 : accD1.length = b2 := by dsimp [accD1, b2]; simp only [List.length_cons, List.length_append] at hld1 ⊢; rw [hlenD0]; omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock_guarded5 hpos hdpos 2 (by omega) t2 ht2_lo ht2_hi accD1 hinvD1
  rw [hlenD1] at hfd2 hld2; set accD2 := (fd2 :: md2) ++ accD1; have hinvD2 := hinvD1.append (fd2 :: md2)
  have hlenD2 : accD2.length = b := by dsimp [accD2, b]; simp only [List.length_cons, List.length_append] at hld2 ⊢; rw [hlenD1]; omega
  have hget_hd : ∀ (mid tl base : List ((Fin 6 → ℝ) → ℝ)) {hd : (Fin 6 → ℝ) → ℝ} {k : Nat},
      accD2 = mid ++ ((hd :: tl) ++ base) → k = base.length + tl.length → idxGetG accD2 k = some hd := fun mid tl base hd k hm hk => by
    subst hk; rw [hm, idxGetG_append _ ((hd :: tl) ++ base) _ (by simp; omega)]; exact get_head_lp _ _ _
  simp only [List.length_cons] at hld0 hld1 hld2
  have hk0 : b0 + (lpDihBlock 0 t0 b0).length - 1 = accS.length + md0.length := by rw [hlenS]; omega
  have hk1 : b1 + (lpDihBlock 1 t1 b1).length - 1 = accD0.length + md1.length := by rw [hlenD0]; omega
  have hk2 : b2 + (lpDihBlock 2 t2 b2).length - 1 = accD1.length + md2.length := by rw [hlenD1]; omega
  refine ⟨n63, fd0, fd1, fd2, accD2, fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hfold0 hfoldSol) hfd0) hfd1) hfd2,
    hlenD2, hinvD2, by dsimp [b, b2, b1, b0]; omega, by dsimp [b, b2, b1, b0]; omega, by dsimp [b, b2, b1, b0]; omega, by omega,
    by rw [show accD2 = ((fd2 :: md2) ++ (fd1 :: md1) ++ (fd0 :: md0)) ++ accS by simp [accD2, accD1, accD0], idxGetG_append _ accS 63 (by rw [hlenS]; omega), hget63],
    hget_hd ((fd2::md2)++(fd1::md1)) md0 accS (by simp [accD2, accD1, accD0]) hk0,
    hget_hd (fd2::md2) md1 accD0 rfl hk1, hget_hd [] md2 accD1 rfl hk2,
    hn63_eq, hfd0_eq, hfd1_eq, hfd2_eq⟩

private theorem ear56_shift_guards {root : CBox6} (hcond : LpDeltaCondQuad5 root) {sig : Nat} (htag : tagsOkEar56 sig = true) :
    ((sig % 4 == 1) = true → ∀ x, (tBox root).mem x → shTerm5 0 x < 1) ∧
    ((sig % 4 == 0) = false → (sig % 4 == 1) = false → ∀ x, (tBox root).mem x → -1 < shTerm5 0 x) ∧
    (((sig / 4) % 4 == 1) = true → ∀ x, (tBox root).mem x → shTerm5 1 x < 1) ∧
    (((sig / 4) % 4 == 0) = false → ((sig / 4) % 4 == 1) = false → ∀ x, (tBox root).mem x → -1 < shTerm5 1 x) ∧
    (((sig / 16) % 4 == 1) = true → ∀ x, (tBox root).mem x → shTerm5 2 x < 1) ∧
    (((sig / 16) % 4 == 0) = false → ((sig / 16) % 4 == 1) = false → ∀ x, (tBox root).mem x → -1 < shTerm5 2 x) := by
  obtain ⟨ht0_ok, ht1_ok, ht2_ok⟩ := tagsOkEar56_parts htag
  exact ⟨fun h1 => by exfalso; rcases ht0_ok with h | h <;> (simp only [beq_iff_eq] at h h1; omega),
    fun _ _ x hx => hcond.shift_hi_0 x hx, fun _ x hx => hcond.shift_lo_1 x hx, fun h0 h1 => by exfalso; rcases ht1_ok with ha | hb <;> simp_all,
    fun _ x hx => hcond.shift_lo_2 x hx, fun h0 h1 => by exfalso; rcases ht2_ok with ha | hb <;> simp_all⟩

private theorem fold_mkEulerTaumNodes_core {root : CBox6}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) (hdpos : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (sig : Nat) (s0 s1 s2 s3 : OxI.QR)
    (ht0_lo : (sig % 4 == 1) = true → ∀ x, (tBox root).mem x → shTerm5 0 x < 1) (ht0_hi : (sig % 4 == 0) = false → (sig % 4 == 1) = false → ∀ x, (tBox root).mem x → -1 < shTerm5 0 x)
    (ht1_lo : ((sig / 4) % 4 == 1) = true → ∀ x, (tBox root).mem x → shTerm5 1 x < 1) (ht1_hi : ((sig / 4) % 4 == 0) = false → ((sig / 4) % 4 == 1) = false → ∀ x, (tBox root).mem x → -1 < shTerm5 1 x)
    (ht2_lo : ((sig / 16) % 4 == 1) = true → ∀ x, (tBox root).mem x → shTerm5 2 x < 1) (ht2_hi : ((sig / 16) % 4 == 0) = false → ((sig / 16) % 4 == 1) = false → ∀ x, (tBox root).mem x → -1 < shTerm5 2 x) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x) := by
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64; set b1 := b0 + (lpDihBlock 0 t0 b0).length; set b2 := b1 + (lpDihBlock 1 t1 b1).length; set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨n63, fd0, fd1, fd2, accD2, hfoldD2, hlenD2, hinvD2, h64b, hd0_lt, hd1_lt, hd2_lt, hget_63, hget_d0, hget_d1, hget_d2, hn63_eq, hfd0_eq, hfd1_eq, hfd2_eq⟩ :=
    fold_bSol_and_dih_5 hpos hdpos sig s0 s1 s2 s3 ht0_lo ht0_hi ht1_lo ht1_hi ht2_lo ht2_hi
  let ext : List (Nat × ((Fin 6 → ℝ) → ℝ)) := [(b0 + (lpDihBlock 0 t0 b0).length - 1, fd0), (b1 + (lpDihBlock 1 t1 b1).length - 1, fd1), (b2 + (lpDihBlock 2 t2 b2).length - 1, fd2), (63, n63)]
  let nodes := [sn 3 (.p 0) (.p 14), sn 4 (.s 0) (.p 22), sc aDih, sn 2 (.s 1) (.s 2), sn 3 (.p 1) (.p 14), sn 4 (.s 4) (.p 22), sn 3 (.p 2) (.p 14), sn 4 (.s 6) (.p 22),
    sn 4 (.e 0) (.s 3), sn 4 (.e 1) (.s 5), sn 2 (.s 8) (.s 9), sn 4 (.e 2) (.s 7), sn 2 (.s 10) (.s 11), sn 2 (.e 3) (.s 12), sn 3 (.s 13) (.p 20), sc c0, sn 2 (.s 14) (.s 15)]
  have hfTail := foldI_eq_runS ext hlenD2 hinvD2.toLpPreludeInv (by omega)
    (by simp only [ext, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl|rfl|rfl|rfl) <;>
          first | exact ⟨hd0_lt, hget_d0⟩ | exact ⟨hd1_lt, hget_d1⟩ | exact ⟨hd2_lt, hget_d2⟩ | exact ⟨h64b, hget_63⟩) nodes [] _ rfl
  dsimp only [nodes, ext] at hfTail; simp only [List.map_cons, List.map_nil, sToN, sn, sc, sIdx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some] at hfTail
  set f16 : (Fin 6 → ℝ) → ℝ := fun x => (n63 x + (fd0 x * ((x 0 - 2) * ((25 / 13 : ℝ) * const1) + (qrToQ aDih : ℝ)) +
    fd1 x * ((x 1 - 2) * ((25 / 13 : ℝ) * const1)) + fd2 x * ((x 2 - 2) * ((25 / 13 : ℝ) * const1)))) - sol0 + (qrToQ c0 : ℝ)
  have hfTail' : ∃ f16' m16, FoldI evalLpFunI _ accD2 = some ((f16' :: m16) ++ accD2) ∧ m16.length = 16 ∧ (∀ x, f16' x = f16 x) := ⟨_, _, hfTail, rfl, fun x => by dsimp only [f16]⟩
  obtain ⟨f16', m16, hfTail, hmLen, hf16_eq⟩ := hfTail'
  set accT := (f16' :: m16) ++ accD2; have hinvT : LpPreludeInv accT := (hinvD2.append (f16' :: m16)).toLpPreludeInv
  have hlenT : accT.length = b + 17 := by simp [accT, hmLen, hlenD2]; dsimp [b, b2, b1, b0, t0, t1, t2]; omega
  have htopT : idxGetG accT (accT.length - 1) = some f16' := by
    rw [hlenT, show b + 17 - 1 = accD2.length + m16.length by rw [hlenD2, hmLen]; dsimp [b, b2, b1, b0, t0, t1, t2]]; exact get_head_lp f16' m16 accD2
  obtain ⟨fOut, mOut, hfAff, _, hfOut_eq⟩ := fold_appendAffineTerms cy 0 accT f16' hinvT htopT
  rw [hlenT, show b + 17 - 1 = b + 16 from by omega] at hfAff
  refine ⟨fOut, mOut, ?_, fun x hx => ?_⟩
  · have hall := fold_append_chain (fold_append_chain hfoldD2 hfTail) hfAff; unfold mkEulerTaumNodes; dsimp only; simp only [List.append_assoc] at hall ⊢; exact hall
  · rw [hfOut_eq x, hf16_eq x, show (∑ i : Fin 6, if 0 ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) = ∑ i : Fin 6, x i * (qrToQ (cy i) : ℝ) from Finset.sum_congr rfl fun i _ => by simp]
    have ht_eq := taumCombo_eq_eulerTaum (qrToQ aDih : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hpos x hx 0) (hpos x hx 1) (hpos x hx 2) (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hdpos x hx)
    simp only [f16, eulerTaumTarget, hn63_eq x, show deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) from rfl, hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx, cycDihY]; linarith

theorem fold_mkEulerTaumNodes_quad5 {root : CBox6} (hcond : LpDeltaCondQuad5 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (sig : Nat) (htag : tagsOkEar56 sig = true) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := ear56_shift_guards hcond htag
  exact fold_mkEulerTaumNodes_core hcond.coord_pos hcond.delta_pos hu1 hu2 hu3 hea aDih c0 cy sig s0 s1 s2 s3 g0 g1 g2 g3 g4 g5

theorem fold_mkEulerTaumNodes_sigLe1 {root : CBox6} (hcond : LpDeltaCondSigLe1 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (sig : Nat) (htag : tagsOkMid5 sig = true) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x) :=
  fold_mkEulerTaumNodes_core hcond.coord_pos hcond.delta_pos hu1 hu2 hu3 hea aDih c0 cy sig s0 s1 s2 s3 (fun _ x hx => hcond.shift_lo_0 x hx)
    (fun h0 h1 => by exfalso; unfold tagsOkMid5 at htag; simp only [decide_eq_true_eq] at htag; simp only [beq_eq_false_iff_ne] at h0 h1; omega)
    (fun h1 => by exfalso; unfold tagsOkMid5 at htag; simp only [decide_eq_true_eq] at htag; simp only [beq_iff_eq] at h1; omega)
    (fun h0 _ => by exfalso; unfold tagsOkMid5 at htag; simp only [decide_eq_true_eq] at htag; simp only [beq_eq_false_iff_ne] at h0; omega)
    (fun h1 => by exfalso; unfold tagsOkMid5 at htag; simp only [decide_eq_true_eq] at htag; simp only [beq_iff_eq] at h1; omega)
    (fun h0 _ => by exfalso; unfold tagsOkMid5 at htag; simp only [decide_eq_true_eq] at htag; simp only [beq_eq_false_iff_ne] at h0; omega)

/-! ## 3. Folds for `mkLagrangeNum1Nodes`, `mkLagrangeTaumNodes`, `mkCornerB3DeltaNodes` -/

/-- Exact `num1` target matching `mkLagrangeNum1Nodes cDih`. -/
noncomputable def lagrangeNum1Target5 (cDih : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  num1 ((1 / 2 : ℝ) * rho (x 0) + cDih) ((1 / 2 : ℝ) * rho (x 1) - cDih)
    ((1 / 2 : ℝ) * rho (x 2) - cDih)
    (xrr (x 1) (x 2) (x 3)) (xrr (x 0) (x 2) (x 4)) (xrr (x 0) (x 1) (x 5))

theorem fold_mkLagrangeNum1Nodes5 (cDih : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkLagrangeNum1Nodes cDih) [] = some (ff :: fs) ∧
      (∀ x, (∀ i : Fin 6, 0 < x i) → ff x = lagrangeNum1Target5 (qrToQ cDih : ℝ) x) := by
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  have hf := foldI_eq_runS [] hl0 hinv0 (by omega) (by simp)
    [sn 3 (.p 1) (.p 2), sn 4 (.s 0) (.s 0), sn 3 (.p 9) (.s 1), sn 4 (.s 2) (.p 16), sn 4 (.p 1) (.p 2), sn 5 (.s 4) (.p 0), sn 4 (.s 3) (.s 5),
     sn 3 (.p 0) (.p 2), sn 4 (.s 7) (.s 7), sn 3 (.p 10) (.s 8), sn 4 (.s 9) (.p 16), sn 4 (.p 0) (.p 2), sn 5 (.s 11) (.p 0), sn 4 (.s 10) (.s 12),
     sn 3 (.p 0) (.p 1), sn 4 (.s 14) (.s 14), sn 3 (.p 11) (.s 15), sn 4 (.s 16) (.p 16), sn 4 (.p 0) (.p 1), sn 5 (.s 18) (.p 0), sn 4 (.s 17) (.s 19),
     sn 3 (.p 0) (.p 14), sn 4 (.s 21) (.p 22), sn 2 (.p 13) (.s 22), sn 3 (.p 1) (.p 14), sn 4 (.s 24) (.p 22), sn 2 (.p 13) (.s 25),
     sn 3 (.p 2) (.p 14), sn 4 (.s 27) (.p 22), sn 2 (.p 13) (.s 28), sc (mkQ 1 2), sc cDih, sn 4 (.s 23) (.s 30), sn 2 (.s 32) (.s 31),
     sn 4 (.s 26) (.s 30), sn 3 (.s 34) (.s 31), sn 4 (.s 29) (.s 30), sn 3 (.s 36) (.s 31), sc (mkQ 8 1), sc (mkQ 16 1), sn 3 (.s 39) (.s 6),
     sn 3 (.s 38) (.s 13), sn 3 (.s 38) (.s 20), sn 4 (.s 40) (.s 33), sn 4 (.s 41) (.s 35), sn 4 (.s 42) (.s 37), sn 3 (.s 43) (.s 44),
     sn 3 (.s 46) (.s 45), sn 4 (.s 6) (.s 47), sn 3 (.s 13) (.s 20), sn 3 (.s 35) (.s 37), sn 4 (.s 49) (.s 50), sn 4 (.s 51) (.s 38),
     sn 3 (.s 48) (.s 52), sn 4 (.s 53) (.p 16)] [] _ rfl
  simp only [List.map_cons, List.map_nil, sToN, sn, sc, sIdx] at hf
  have hall := fold_append_chain hf0 hf
  refine ⟨_, _, by unfold mkLagrangeNum1Nodes; dsimp only; simp only [List.append_assoc] at hall ⊢; exact hall, fun x hx => ?_⟩
  have hhalf : (qrToQ (mkQ 1 2) : ℝ) = 1 / 2 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have h8 : (qrToQ (mkQ 8 1) : ℝ) = 8 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have h16 : (qrToQ (mkQ 16 1) : ℝ) = 16 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simp only [hhalf, h8, h16, lagrangeNum1Target5, num1, xrr, rho_eq]; field_simp [(hx 0).ne', (hx 1).ne', (hx 2).ne']; ring

theorem fold_mkLagrangeTaumNodes_quad5 {root : CBox6} (hcond : LpDeltaCondQuad5 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (cDih r1c c0 : OxI.QR) (sig : Nat) (htag : tagsOkEar56 sig = true) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkLagrangeTaumNodes cDih r1c c0 sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1c : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ)) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := ear56_shift_guards hcond htag
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64; set b1 := b0 + (lpDihBlock 0 t0 b0).length; set b2 := b1 + (lpDihBlock 1 t1 b1).length
  obtain ⟨n63, fd0, fd1, fd2, accD2, hfoldD2, hlenD2, hinvD2, h64b, hd0_lt, hd1_lt, hd2_lt,
    hget_63, hget_d0, hget_d1, hget_d2, hn63_eq, hfd0_eq, hfd1_eq, hfd2_eq⟩ :=
    fold_bSol_and_dih_5 hcond.coord_pos hcond.delta_pos sig s0 s1 s2 s3 g0 g1 g2 g3 g4 g5
  have hhalf : (qrToQ (mkQ 1 2) : ℝ) = 1 / 2 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  let ext : List (Nat × ((Fin 6 → ℝ) → ℝ)) :=
    [(b0 + (lpDihBlock 0 t0 b0).length - 1, fd0), (b1 + (lpDihBlock 1 t1 b1).length - 1, fd1), (b2 + (lpDihBlock 2 t2 b2).length - 1, fd2), (63, n63)]
  have hfTail := foldI_eq_runS ext hlenD2 hinvD2.toLpPreludeInv (by omega)
    (by simp only [ext, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl|rfl|rfl|rfl) <;>
          first | exact ⟨hd0_lt, hget_d0⟩ | exact ⟨hd1_lt, hget_d1⟩ | exact ⟨hd2_lt, hget_d2⟩ | exact ⟨h64b, hget_63⟩)
    [sc (mkQ 1 2), sc cDih, sn 3 (.s 0) (.s 1), sn 4 (.s 1) (.p 14), sn 3 (.p 0) (.p 14), sn 4 (.s 4) (.p 22),
     sn 4 (.s 5) (.s 0), sn 2 (.s 6) (.s 3), sn 3 (.p 1) (.p 14), sn 4 (.s 8) (.p 22), sn 4 (.s 9) (.s 0),
     sn 3 (.p 2) (.p 14), sn 4 (.s 11) (.p 22), sn 4 (.s 12) (.s 0), sn 4 (.e 3) (.s 2), sn 4 (.e 0) (.s 7),
     sn 4 (.e 1) (.s 10), sn 4 (.e 2) (.s 13), sn 2 (.s 15) (.s 16), sn 2 (.s 18) (.s 17), sn 2 (.s 14) (.s 19),
     sn 4 (.p 20) (.s 0), sn 4 (.p 19) (.s 1), sn 3 (.s 20) (.s 21), sn 3 (.s 23) (.s 22), sc c0, sn 2 (.s 24) (.s 25),
     sn 4 (.p 0) (.p 14), sn 2 (.p 1) (.p 2), sn 3 (.s 27) (.s 28), sc r1c, sn 4 (.s 29) (.s 30), sn 2 (.s 26) (.s 31)] [] _ rfl
  dsimp only [ext] at hfTail
  simp only [List.map_cons, List.map_nil, sToN, sn, sc, sIdx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some] at hfTail
  have hall := fold_append_chain hfoldD2 hfTail
  refine ⟨_, _, by unfold mkLagrangeTaumNodes; dsimp only; simp only [List.append_assoc] at hall ⊢; exact hall, fun x hx => ?_⟩
  have hsol := solY_eq_two_arctan_eulerA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (hcond.coord_pos x hx 0) (hcond.coord_pos x hx 1) (hcond.coord_pos x hx 2) (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hcond.delta_pos x hx)
  have hsol_def : solY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) + dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) - Real.pi := by unfold solY; ring
  have hn63_sol : n63 x = solY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by rw [hn63_eq x, hsol]; rfl
  simp only [hhalf, hn63_sol, hsol_def, hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx, cycDihY, lagrangeFGen5, taum_eq_rho_dihY, rho_eq]; ring

/-! ## 4. Single-DAG `Flat56` Soundness Wrappers -/

private theorem vocab_mkCleanDerivNodes5 (slot : Fin 3) (negate : Bool) (aDih : OxI.QR) :
    ∀ nd ∈ mkCleanDerivNodes slot negate aDih, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkCleanDerivNodes; simp only [all_mem_append, all_mem_cons, all_mem_nil, mkc, mk2]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨vocab_lpPrelude, vocab_xrr _ _ _ _⟩, vocab_xrr _ _ _ _⟩, vocab_xrr _ _ _ _⟩,
    vocab_rho _ _⟩, vocab_rho _ _⟩, vocab_rho _ _⟩, by simp⟩, by simp⟩,
    by split_ifs <;> simp⟩

theorem cleanDeriv_pos_flat56_5 (slot : Fin 3) (negate : Bool) (aDih : OxI.QR)
    (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ t s, mk t s = mkCleanDerivNodes slot negate aDih)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivTarget slot negate (qrToQ aDih : ℝ) x := by
  intro x hx hsym
  refine checkLpTreeFlat56_single_sound mk (cleanDerivTarget slot negate (qrToQ aDih : ℝ)) none root
    (fun t s nd h => by rw [hmk] at h; exact vocab_mkCleanDerivNodes5 slot negate aDih nd h)
    (fun t s _ => by
      rw [hmk]; obtain ⟨ff, fs, hf, heq⟩ := fold_mkCleanDerivNodes slot negate aDih
      exact ⟨ff, fs, hf, fun y hy => heq y (hpos y hy)⟩)
    symPairs tree hchk x hx hsym trivial

private theorem vocab_mkEulerTaumNodes5 (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (tags : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkEulerTaumNodes aDih c0 cy tags s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkEulerTaumNodes; simp only [all_mem_append, all_mem_cons, all_mem_nil, mkc, mk2]
  exact ⟨⟨⟨⟨⟨⟨⟨vocab_lpPrelude, vocab_lpDelta _ _ _ _ _⟩, by simp⟩, vocab_lpDih _ _ _⟩, vocab_lpDih _ _ _⟩, vocab_lpDih _ _ _⟩, by simp⟩, vocab_appendAffine cy 6 0 _ _ rfl⟩
def Flat56DagSpec (root : CBox6) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ) : Prop :=
  (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
  (∀ tags sqrts, mk tags sqrts ≠ [] → ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧ (∀ y, (tBox root).mem y → ff y = F y))
private theorem dagSpec_of_tags {root : CBox6} {F : (Fin 6 → ℝ) → ℝ} (p : Nat → Bool) (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (blk : Nat → OxI.QR → OxI.QR → OxI.QR → OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if p tags then match sqrts with | [s0, s1, s2, s3] => blk tags s0 s1 s2 s3 | _ => [] else [])
    (hvoc : ∀ tags s0 s1 s2 s3, ∀ nd ∈ blk tags s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11)
    (hfold : ∀ tags (_ : p tags = true) s0 s1 s2 s3, ∃ ff fs, FoldI evalLpFunI (blk tags s0 s1 s2 s3) [] = some (ff :: fs) ∧ (∀ x, (tBox root).mem x → ff x = F x)) :
    Flat56DagSpec root mk F := by
  refine ⟨fun tags sqrts nd h => ?_, fun tags sqrts hne => ?_⟩
  · rw [hmk] at h; split_ifs at h with htag
    · rcases sqrts with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩ <;> try (simp at h; done)
      exact hvoc tags s0 s1 s2 s3 nd h
    · simp at h
  · rw [hmk] at hne ⊢; split_ifs at hne ⊢ with htag
    · rcases sqrts with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩ <;> try (simp at hne; done)
      exact hfold tags htag s0 s1 s2 s3
    · simp at hne
private theorem eulerTaum_dagSpec_of (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (p : Nat → Bool) (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if p tags then match sqrts with | [s0, s1, s2, s3] => mkEulerTaumNodes aDih c0 cy tags s0 s1 s2 s3 | _ => [] else []) (root : CBox6)
    (hfold : ∀ tags (_ : p tags = true) s0 s1 s2 s3, ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy tags s0 s1 s2 s3) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x)) :
    Flat56DagSpec root mk (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) :=
  dagSpec_of_tags p mk (mkEulerTaumNodes aDih c0 cy) hmk (vocab_mkEulerTaumNodes5 aDih c0 cy) hfold

theorem eulerTaum_pos_flat56_quad5 (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if tagsOkEar56 tags then match sqrts with | [s0, s1, s2, s3] => mkEulerTaumNodes aDih c0 cy tags s0 s1 s2 s3 | _ => [] else [])
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus) (hcond : LpDeltaCondQuad5 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := fun x hx hsym =>
  let hsp := eulerTaum_dagSpec_of aDih c0 cy tagsOkEar56 mk hmk root (fold_mkEulerTaumNodes_quad5 hcond hu1 hu2 hu3 hea aDih c0 cy · ·)
  checkLpTreeFlat56_single_sound mk _ none root hsp.1 hsp.2 symPairs tree hchk x hx hsym trivial

theorem eulerTaum_pos_flat56_sigLe1 (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if tagsOkMid5 tags then match sqrts with | [s0, s1, s2, s3] => mkEulerTaumNodes aDih c0 cy tags s0 s1 s2 s3 | _ => [] else [])
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus) (hcond : LpDeltaCondSigLe1 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := fun x hx hsym =>
  let hsp := eulerTaum_dagSpec_of aDih c0 cy tagsOkMid5 mk hmk root (fold_mkEulerTaumNodes_sigLe1 hcond hu1 hu2 hu3 hea aDih c0 cy · ·)
  checkLpTreeFlat56_single_sound mk _ none root hsp.1 hsp.2 symPairs tree hchk x hx hsym trivial

theorem lagrangeNum1_pos_flat56_5 (cDih : OxI.QR) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (hmk : ∀ t s, mk t s = mkLagrangeNum1Nodes cDih)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus) (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i) (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < lagrangeNum1Target5 (qrToQ cDih : ℝ) x := fun x hx hsym =>
  checkLpTreeFlat56_single_sound mk (lagrangeNum1Target5 (qrToQ cDih : ℝ)) none root
    (fun t s => by rw [hmk]; unfold mkLagrangeNum1Nodes; simp only [all_mem_append, all_mem_cons, all_mem_nil, mkc, mk2]
                   exact ⟨⟨⟨⟨⟨⟨⟨⟨vocab_lpPrelude, vocab_xrr _ _ _ _⟩, vocab_xrr _ _ _ _⟩, vocab_xrr _ _ _ _⟩, vocab_rho _ _⟩, vocab_rho _ _⟩, vocab_rho _ _⟩, by simp⟩, by simp⟩)
    (fun t s _ => by rw [hmk]; obtain ⟨ff, fs, hf, heq⟩ := fold_mkLagrangeNum1Nodes5 cDih; exact ⟨ff, fs, hf, fun y hy => heq y (hpos y hy)⟩) symPairs tree hchk x hx hsym trivial

theorem lagrangeTaum_pos_flat56_quad5 (cDih r1 c0 : OxI.QR) (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if tagsOkEar56 tags then match sqrts with | [s0, s1, s2, s3] => mkLagrangeTaumNodes cDih r1 c0 tags s0 s1 s2 s3 | _ => [] else [])
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus) (hcond : LpDeltaCondQuad5 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ) := fun x hx hsym => by
  have hsp := dagSpec_of_tags tagsOkEar56 mk (mkLagrangeTaumNodes cDih r1 c0) hmk
    (fun tags s0 s1 s2 s3 => by
      unfold mkLagrangeTaumNodes; simp only [all_mem_append, all_mem_cons, all_mem_nil, mkc, mk2]
      exact ⟨⟨⟨⟨⟨⟨vocab_lpPrelude, vocab_lpDelta _ _ _ _ _⟩, by simp⟩, vocab_lpDih _ _ _⟩, vocab_lpDih _ _ _⟩, vocab_lpDih _ _ _⟩, by simp⟩)
    (fun t ht s0 s1 s2 s3 => fold_mkLagrangeTaumNodes_quad5 hcond hu1 hu2 hu3 hea cDih r1 c0 t ht s0 s1 s2 s3)
  exact checkLpTreeFlat56_single_sound mk _ none root hsp.1 hsp.2 symPairs tree hchk x hx hsym trivial

theorem eulerTaum_spec_sigLe1 (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if tagsOkMid5 tags then match sqrts with | [s0, s1, s2, s3] => mkEulerTaumNodes aDih c0 cy tags s0 s1 s2 s3 | _ => [] else [])
    (root : CBox6) (hcond : LpDeltaCondSigLe1 root) (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    Flat56DagSpec root mk (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) :=
  eulerTaum_dagSpec_of aDih c0 cy tagsOkMid5 mk hmk root (fun t ht s0 s1 s2 s3 => fold_mkEulerTaumNodes_sigLe1 hcond hu1 hu2 hu3 hea aDih c0 cy t ht s0 s1 s2 s3)

private theorem list_flat56_sound {root : CBox6} (mks : List (Nat → List OxI.QR → List (OxI.NNode 6))) (Fs : List ((Fin 6 → ℝ) → ℝ))
    (hlen : mks.length = Fs.length) (hspecs : ∀ (idx : Nat) mk G, mks[idx]? = some mk → Fs[idx]? = some G → Flat56DagSpec root mk G)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus) (hchk : checkLpTreeFlat56 mks none symPairs root tree = true)
    (x : Fin 6 → ℝ) (hx : (tBox root).mem x) (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) : ∃ G ∈ Fs, 0 < G x :=
  checkLpTreeFlat56_sound mks Fs none root hlen hspecs tree symPairs root (fun _ h => h) hchk x hx hsym trivial

theorem disj2_flat56_sound {root : CBox6} {mk0 mk1 : Nat → List OxI.QR → List (OxI.NNode 6)} {F0 F1 : (Fin 6 → ℝ) → ℝ}
    (h0 : Flat56DagSpec root mk0 F0) (h1 : Flat56DagSpec root mk1 F1) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mk0, mk1] none symPairs root tree = true) : ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F0 x ∨ 0 < F1 x := fun x hx hsym => by
  obtain ⟨G, hG, hp⟩ := list_flat56_sound [mk0, mk1] [F0, F1] rfl (fun idx mk G hm hF => match idx with | 0 => by simp at hm hF; subst hm hF; exact h0 | 1 => by simp at hm hF; subst hm hF; exact h1 | _ + 2 => by simp at hm) symPairs tree hchk x hx hsym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG; rcases hG with rfl | rfl; exact .inl hp; exact .inr hp

theorem disj3_flat56_sound {root : CBox6} {mk0 mk1 mk2 : Nat → List OxI.QR → List (OxI.NNode 6)} {F0 F1 F2 : (Fin 6 → ℝ) → ℝ}
    (h0 : Flat56DagSpec root mk0 F0) (h1 : Flat56DagSpec root mk1 F1) (h2 : Flat56DagSpec root mk2 F2)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus) (hchk : checkLpTreeFlat56 [mk0, mk1, mk2] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F0 x ∨ 0 < F1 x ∨ 0 < F2 x := fun x hx hsym => by
  obtain ⟨G, hG, hp⟩ := list_flat56_sound [mk0, mk1, mk2] [F0, F1, F2] rfl (fun idx mk G hm hF => match idx with | 0 => by simp at hm hF; subst hm hF; exact h0 | 1 => by simp at hm hF; subst hm hF; exact h1 | 2 => by simp at hm hF; subst hm hF; exact h2 | _ + 3 => by simp at hm) symPairs tree hchk x hx hsym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG; rcases hG with rfl | rfl | rfl; exact .inl hp; exact .inr (.inl hp); exact .inr (.inr hp)

end Kepler.Text.Local.PentHexDirect
