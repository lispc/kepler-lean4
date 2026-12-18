/-
  Kepler.Text.Local.PentHexDirect.CertSoundFolds56B

  Compositional `FoldI evalLpFunI` Soundness & Multi-DAG `Flat56` Specs for the
  4 Zero-Mathlib `Flat56` DAG Builders in `CertCore56`:
  `mkLinearNodes56`, `mkDihRatioPolyNodes`, `lin3DDeltaPrefix`/`mkLin3DDeltaNodes`,
  and `lin3DDihBlock`/`mkLin3DDirectTaumNodes`.

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.CertSoundFolds56A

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

private inductive SRef | p (i : Nat) | s (k : Nat) | e (k : Nat)
private noncomputable def sGet (get0 : Nat → Option ((Fin 6 → ℝ) → ℝ))
    (ext : List (Nat × ((Fin 6 → ℝ) → ℝ))) (m : List ((Fin 6 → ℝ) → ℝ)) : SRef → Option ((Fin 6 → ℝ) → ℝ)
  | .p i => get0 i | .s k => if k < m.length then idxGetG m k else none | .e k => (ext[k]?).map Prod.snd
private def sIdx (b : Nat) (ext : List (Nat × ((Fin 6 → ℝ) → ℝ))) : SRef → Nat
  | .p i => i | .s k => b + k | .e k => ((ext[k]?).map Prod.fst).getD 0
private def sn (op : Nat) (a b : SRef) : Nat × SRef × SRef × OxI.QR := (op, a, b, ⟨0, 0⟩)
private def sc (q : OxI.QR) : Nat × SRef × SRef × OxI.QR := (0, .p 0, .p 0, q)
private def sToN (b : Nat) (ext : List (Nat × ((Fin 6 → ℝ) → ℝ))) : Nat × SRef × SRef × OxI.QR → OxI.NNode 6
  | (0, _, _, q) => mkc q | (op, a, b', _) => mk2 op (sIdx b ext a) (sIdx b ext b')
private noncomputable def pushS (get0 : Nat → Option ((Fin 6 → ℝ) → ℝ))
    (ext : List (Nat × ((Fin 6 → ℝ) → ℝ))) (m : List ((Fin 6 → ℝ) → ℝ)) :
    Nat × SRef × SRef × OxI.QR → Option ((Fin 6 → ℝ) → ℝ)
  | (0, _, _, q) => some (fun _ => (qrToQ q : ℝ))
  | (1, .p a0, _, _) => if h : a0 < 6 then some (fun x => x ⟨a0, h⟩) else none
  | (2, a, b, _) => (sGet get0 ext m a).bind fun A => (sGet get0 ext m b).map fun B x => A x + B x
  | (3, a, b, _) => (sGet get0 ext m a).bind fun A => (sGet get0 ext m b).map fun B x => A x - B x
  | (4, a, b, _) => (sGet get0 ext m a).bind fun A => (sGet get0 ext m b).map fun B x => A x * B x
  | (5, a, _, _) => (sGet get0 ext m a).map fun A x => (A x)⁻¹
  | (6, a, _, _) => (sGet get0 ext m a).map fun A x => Real.sqrt (A x)
  | (11, a, _, _) => (sGet get0 ext m a).map fun A x => Real.arctan (A x)
  | _ => none
private noncomputable def runS (get0 : Nat → Option ((Fin 6 → ℝ) → ℝ)) (ext : List (Nat × ((Fin 6 → ℝ) → ℝ))) :
    List (Nat × SRef × SRef × OxI.QR) → List ((Fin 6 → ℝ) → ℝ) → Option (List ((Fin 6 → ℝ) → ℝ))
  | [], m => some m
  | nd :: rest, m => (pushS get0 ext m nd).bind fun f => runS get0 ext rest (f :: m)
private lemma all_mem_cons {α : Type*} {P : α → Prop} {a : α} {l : List α} : (∀ x ∈ a :: l, P x) ↔ P a ∧ (∀ x ∈ l, P x) := by simp
private lemma all_mem_nil {α : Type*} {P : α → Prop} : (∀ x ∈ ([] : List α), P x) ↔ True := by simp
private lemma all_mem_append {α : Type*} {P : α → Prop} {l₁ l₂ : List α} : (∀ x ∈ l₁ ++ l₂, P x) ↔ (∀ x ∈ l₁, P x) ∧ (∀ x ∈ l₂, P x) := by simp [or_imp, forall_and]
private lemma nthOptG_append_left {β : Type} : ∀ (m acc : List β) (k : Nat), k < m.length → nthOptG (m ++ acc) k = nthOptG m k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _) | _ :: _, _, 0, _ => rfl | _ :: ms, acc, k + 1, hk => nthOptG_append_left ms acc k (Nat.lt_of_succ_lt_succ hk)
private lemma foldI_eq_runS {b : Nat} {acc0 : List ((Fin 6 → ℝ) → ℝ)}
    (get0 : Nat → Option ((Fin 6 → ℝ) → ℝ)) (ext : List (Nat × ((Fin 6 → ℝ) → ℝ)))
    (hb : acc0.length = b) (hget : ∀ i f, get0 i = some f → i < b ∧ idxGetG acc0 i = some f)
    (hext : ∀ p ∈ ext, p.1 < b ∧ idxGetG acc0 p.1 = some p.2) :
    ∀ (nodes : List (Nat × SRef × SRef × OxI.QR)) (m m' : List ((Fin 6 → ℝ) → ℝ)),
      runS get0 ext nodes m = some m' → FoldI evalLpFunI (nodes.map (sToN b ext)) (m ++ acc0) = some (m' ++ acc0)
  | [], m, m', h => by simp only [runS, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, m, m', h => by
      simp only [runS] at h; cases hp : pushS get0 ext m nd with
      | none => simp [hp] at h
      | some f =>
        simp only [hp, Option.bind_some] at h
        have hg : ∀ r A, sGet get0 ext m r = some A → idxGetG (m ++ acc0) (sIdx b ext r) = some A := fun r A hA => by
          cases r with
          | p i => obtain ⟨hlt, hidx⟩ := hget i A hA; rw [sIdx, idxGetG_append m acc0 i (hb ▸ hlt)]; exact hidx
          | s k =>
            dsimp only [sGet] at hA; split_ifs at hA with hlt; unfold idxGetG sIdx
            rw [show (m ++ acc0).length - 1 - (b + k) = m.length - 1 - k by simp [List.length_append, hb]; omega,
              nthOptG_append_left m acc0 (m.length - 1 - k) (by omega)]; exact hA
          | e k =>
            dsimp only [sGet] at hA
            cases hge : ext[k]? <;> simp [hge] at hA
            obtain ⟨hpb, hpidx⟩ := hext _ (List.mem_of_getElem? hge)
            simp only [sIdx, hge, Option.map_some, Option.getD_some]; rw [idxGetG_append m acc0 _ (hb ▸ hpb), hpidx, hA]
        have hev : evalLpFunI (m ++ acc0) (sToN b ext nd) = some f := by
          rcases nd with ⟨op, a, b0, q⟩
          match op with
          | 0 => simpa [pushS, evalLpFunI, evalLpFun, sToN, mkc] using hp
          | 1 =>
            match a with
            | .p a0 => simp only [pushS] at hp; split_ifs at hp with ha; simp only [Option.some.injEq] at hp; subst hp; simp only [sToN, sIdx, evalLpFunI, evalLpFun, mk2, ha, ↓reduceDIte]
            | .s _ | .e _ => simp [pushS] at hp
          | 2 | 3 | 4 =>
            dsimp only [pushS] at hp
            cases ha : sGet get0 ext m a <;> simp [ha] at hp
            cases hb' : sGet get0 ext m b0 <;> simp [hb'] at hp
            subst hp; simp only [sToN, evalLpFunI, evalLpFun, mk2, hg _ _ ha, hg _ _ hb']
          | 5 | 6 | 11 =>
            dsimp only [pushS] at hp
            cases ha : sGet get0 ext m a <;> simp [ha] at hp
            subst hp; simp only [sToN, evalLpFunI, evalLpFun, mk2, hg _ _ ha]
          | 7 | 8 | 9 | 10 | _ + 12 => simp [pushS] at hp
        exact fold_cons_eq hev (foldI_eq_runS get0 ext hb hget hext rest (f :: m) m' h)
private noncomputable def preGet : Nat → Option ((Fin 6 → ℝ) → ℝ)
  | 0 => some (fun x => x 0) | 1 => some (fun x => x 1) | 2 => some (fun x => x 2)
  | 3 => some (fun x => x 3) | 4 => some (fun x => x 4) | 5 => some (fun x => x 5)
  | 6 => some (fun x => x 0 * x 0) | 7 => some (fun x => x 1 * x 1) | 8 => some (fun x => x 2 * x 2)
  | 9 => some (fun x => x 3 * x 3) | 10 => some (fun x => x 4 * x 4) | 11 => some (fun x => x 5 * x 5)
  | 12 => some (fun _ => 0) | 13 => some (fun _ => 1) | 14 => some (fun _ => 2)
  | 15 => some (fun _ => 3) | 16 => some (fun _ => 4) | 17 => some (fun _ => Real.pi / 2)
  | 18 => some (fun _ => Real.pi / 4) | 19 => some (fun _ => Real.pi) | 20 => some (fun _ => sol0)
  | 22 => some (fun _ => (25 / 13 : ℝ) * const1) | _ => none
private lemma preGet_ok {b : Nat} {acc0 : List ((Fin 6 → ℝ) → ℝ)} (hb : acc0.length = b) (hinv : LpPreludeInv acc0) (hl : 24 ≤ b) :
    ∀ i f, preGet i = some f → i < b ∧ idxGetG acc0 i = some f := fun i f hf => by
  subst hb
  have ok : ∀ {g}, preGet i = some g → idxGetG acc0 i = some g → i < 24 → i < acc0.length ∧ idxGetG acc0 i = some f :=
    fun hpg hg hi => by rw [hpg, Option.some.injEq] at hf; exact ⟨by omega, hf ▸ hg⟩
  match i with
  | 0 => exact ok rfl (hinv.hy 0) (by omega) | 1 => exact ok rfl (hinv.hy 1) (by omega) | 2 => exact ok rfl (hinv.hy 2) (by omega)
  | 3 => exact ok rfl (hinv.hy 3) (by omega) | 4 => exact ok rfl (hinv.hy 4) (by omega) | 5 => exact ok rfl (hinv.hy 5) (by omega)
  | 6 => exact ok rfl (hinv.hx 0) (by omega) | 7 => exact ok rfl (hinv.hx 1) (by omega) | 8 => exact ok rfl (hinv.hx 2) (by omega)
  | 9 => exact ok rfl (hinv.hx 3) (by omega) | 10 => exact ok rfl (hinv.hx 4) (by omega) | 11 => exact ok rfl (hinv.hx 5) (by omega)
  | 12 => exact ok rfl hinv.hc0 (by omega) | 13 => exact ok rfl hinv.hc1 (by omega) | 14 => exact ok rfl hinv.hc2 (by omega)
  | 15 => exact ok rfl hinv.hc3 (by omega) | 16 => exact ok rfl hinv.hc4 (by omega) | 17 => exact ok rfl hinv.hPi2 (by omega)
  | 18 => exact ok rfl hinv.hPi4 (by omega) | 19 => exact ok rfl hinv.hPi (by omega) | 20 => exact ok rfl hinv.hSol0 (by omega)
  | 22 => exact ok rfl hinv.hRhoSlope (by omega) | 21 | 23 | _ + 24 => simp [preGet] at hf
private lemma fold_step6_mkc {rest : List (OxI.NNode 6)} {acc out : List ((Fin 6 → ℝ) → ℝ)} (c : OxI.QR) {f : (Fin 6 → ℝ) → ℝ}
    (hf : f = fun _ => (qrToQ c : ℝ)) (h : FoldI evalLpFunI rest (f :: acc) = some out) :
    FoldI evalLpFunI (mkc c :: rest) acc = some out := fold_cons_eq (by subst hf; rfl) h
private lemma fold_step6_op3 {rest : List (OxI.NNode 6)} {acc out : List ((Fin 6 → ℝ) → ℝ)} {i j : Nat} {A B f : (Fin 6 → ℝ) → ℝ}
    (ha : idxGetG acc i = some A) (hb : idxGetG acc j = some B) (hf : f = fun x => A x - B x) (h : FoldI evalLpFunI rest (f :: acc) = some out) :
    FoldI evalLpFunI (mk2 3 i j :: rest) acc = some out := fold_cons_eq (by subst hf; simp only [evalLpFunI, evalLpFun, mk2, ha, hb]) h

/-! ## 1. Pure Linear DAG (`mkLinearNodes56`) -/

noncomputable def linearTarget56 (c0 c1 c2 c3 c4 c5 c6 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  c0 + c1 * x 0 + c2 * x 1 + c3 * x 2 + c4 * x 3 + c5 * x 4 + c6 * x 5

theorem fold_mkLinearNodes56 (c0 c1 c2 c3 c4 c5 c6 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkLinearNodes56 c0 c1 c2 c3 c4 c5 c6) [] = some (ff :: fs) ∧
      (∀ x, ff x = linearTarget56 (qrToQ c0 : ℝ) (qrToQ c1 : ℝ) (qrToQ c2 : ℝ)
        (qrToQ c3 : ℝ) (qrToQ c4 : ℝ) (qrToQ c5 : ℝ) (qrToQ c6 : ℝ) x) := by
  have hf := foldI_eq_runS (acc0 := []) (fun _ => none) [] rfl (fun _ _ h => by simp at h) (by simp)
    [sn 1 (.p 0) (.p 0), sn 1 (.p 1) (.p 0), sn 1 (.p 2) (.p 0), sn 1 (.p 3) (.p 0), sn 1 (.p 4) (.p 0), sn 1 (.p 5) (.p 0),
     sc c0, sc c1, sn 4 (.s 7) (.s 0), sn 2 (.s 6) (.s 8), sc c2, sn 4 (.s 10) (.s 1), sn 2 (.s 9) (.s 11),
     sc c3, sn 4 (.s 13) (.s 2), sn 2 (.s 12) (.s 14), sc c4, sn 4 (.s 16) (.s 3), sn 2 (.s 15) (.s 17),
     sc c5, sn 4 (.s 19) (.s 4), sn 2 (.s 18) (.s 20), sc c6, sn 4 (.s 22) (.s 5), sn 2 (.s 21) (.s 23)] [] _ rfl
  simp only [List.append_nil, List.map_cons, List.map_nil, sToN, sn, sc, sIdx] at hf
  exact ⟨_, _, hf, fun _ => rfl⟩

theorem linear_spec_56 (root : CBox6) (c0 c1 c2 c3 c4 c5 c6 : OxI.QR) :
    Flat56DagSpec root (mkPhLinear c0 c1 c2 c3 c4 c5 c6)
      (linearTarget56 (qrToQ c0 : ℝ) (qrToQ c1 : ℝ) (qrToQ c2 : ℝ)
        (qrToQ c3 : ℝ) (qrToQ c4 : ℝ) (qrToQ c5 : ℝ) (qrToQ c6 : ℝ)) := by
  refine ⟨fun _ _ => ?_, fun _ _ _ => ?_⟩
  · unfold mkPhLinear mkLinearNodes56
    simp only [all_mem_cons, all_mem_nil, mkc, mk2]; decide
  · unfold mkPhLinear
    obtain ⟨ff, fs, hf, heq⟩ := fold_mkLinearNodes56 c0 c1 c2 c3 c4 c5 c6
    exact ⟨ff, fs, hf, fun y _ => heq y⟩

/-! ## 2. Pure Polynomial Dihedral-Ratio DAG (`mkDihRatioPolyNodes`) -/

noncomputable def dihRatioPolyTarget56 (rSq : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) ^ 2 -
    4 * rSq * (x 0 * x 0) * deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem fold_mkDihRatioPolyNodes (rSq : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkDihRatioPolyNodes rSq) [] = some (ff :: fs) ∧
      (∀ x, ff x = dihRatioPolyTarget56 (qrToQ rSq : ℝ) x) := by
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  have hf := foldI_eq_runS preGet [] hl0 (preGet_ok hl0 hinv0 (by omega)) (by simp)
    [sn 2 (.p 7) (.p 8), sn 3 (.s 0) (.p 6), sn 3 (.s 1) (.p 9), sn 2 (.p 10) (.p 11), sn 2 (.s 2) (.s 3),
     sn 3 (.p 6) (.p 7), sn 2 (.s 5) (.p 8), sn 2 (.s 6) (.p 9), sn 3 (.s 7) (.p 10), sn 2 (.s 8) (.p 11),
     sn 2 (.p 6) (.p 7), sn 3 (.s 10) (.p 8), sn 2 (.s 11) (.p 9), sn 2 (.s 12) (.p 10), sn 3 (.s 13) (.p 11),
     sn 4 (.p 6) (.p 9), sn 4 (.s 15) (.s 4), sn 4 (.p 7) (.p 10), sn 4 (.s 17) (.s 9), sn 4 (.p 8) (.p 11),
     sn 4 (.s 19) (.s 14), sn 2 (.s 16) (.s 18), sn 2 (.s 21) (.s 20),
     sn 4 (.p 7) (.p 8), sn 4 (.s 23) (.p 9), sn 4 (.p 6) (.p 8), sn 4 (.s 25) (.p 10), sn 4 (.p 6) (.p 7),
     sn 4 (.s 27) (.p 11), sn 4 (.p 10) (.p 11), sn 4 (.p 9) (.s 29),
     sn 2 (.s 24) (.s 26), sn 2 (.s 28) (.s 30), sn 2 (.s 31) (.s 32), sn 3 (.s 22) (.s 33), sn 4 (.p 6) (.s 4),
     sn 3 (.s 35) (.s 15), sn 3 (.s 36) (.s 23), sn 2 (.s 37) (.s 17), sn 2 (.s 38) (.s 19), sn 3 (.s 39) (.s 29),
     sn 4 (.s 40) (.s 40), sc rSq, sn 4 (.s 42) (.p 16), sn 4 (.s 43) (.p 6), sn 4 (.s 44) (.s 34), sn 3 (.s 41) (.s 45)] [] _ rfl
  simp only [List.map_cons, List.map_nil, sToN, sn, sc, sIdx] at hf
  have hall := fold_append_chain hf0 hf
  refine ⟨_, _, by unfold mkDihRatioPolyNodes; exact hall, fun x => ?_⟩
  simp only [dihRatioPolyTarget56, deltaY, deltaX, deltaX4]; ring

theorem dihRatioPoly_pos_flat56_56 (rSq : OxI.QR)
    (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (hmk : ∀ t s, mk t s = mkDihRatioPolyNodes rSq)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < dihRatioPolyTarget56 (qrToQ rSq : ℝ) x := by
  intro x hx hsym
  refine checkLpTreeFlat56_single_sound mk (dihRatioPolyTarget56 (qrToQ rSq : ℝ)) none root
    (fun t s nd h => by
      rw [hmk] at h; unfold mkDihRatioPolyNodes at h; dsimp only at h
      rcases List.mem_append.mp h with h | h
      · exact vocab_lpPrelude nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact Or.inl (by norm_num))
    (fun t s _ => by rw [hmk]; obtain ⟨ff, fs, hf, heq⟩ := fold_mkDihRatioPolyNodes rSq; exact ⟨ff, fs, hf, fun y _ => heq y⟩)
    symPairs tree hchk x hx hsym trivial

/-! ## 3. Shared 3D Linear-Curve `deltaX` Prefix & `mkLin3DDeltaNodes` -/

noncomputable def lin3Dd3 (d3_0 s3_0 s3_1 : ℝ) (x : Fin 6 → ℝ) : ℝ := d3_0 + s3_0 * x 0 + s3_1 * (x 1 + x 2)
noncomputable def lin3Dd4 (d4_0 s4 : ℝ) (x : Fin 6 → ℝ) : ℝ := d4_0 + s4 * (x 0 + x 2)
noncomputable def lin3Dd5 (d5_0 s5 : ℝ) (x : Fin 6 → ℝ) : ℝ := d5_0 + s5 * (x 0 + x 1)

noncomputable def lin3DDeltaVal (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  deltaY (x 0) (x 1) (x 2) (lin3Dd3 d3_0 s3_0 s3_1 x) (lin3Dd4 d4_0 s4 x) (lin3Dd5 d5_0 s5 x)

noncomputable def lin3DSumX (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + lin3Dd3 d3_0 s3_0 s3_1 x ^ 2 + lin3Dd4 d4_0 s4 x ^ 2 + lin3Dd5 d5_0 s5 x ^ 2

structure Lin3DPrefixInv (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ)
    (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  pre : LpPreludeInv acc
  hlen66 : 66 ≤ acc.length
  hd3 : idxGetG acc 31 = some (lin3Dd3 d3_0 s3_0 s3_1)
  hX3 : idxGetG acc 32 = some (fun x => lin3Dd3 d3_0 s3_0 s3_1 x * lin3Dd3 d3_0 s3_0 s3_1 x)
  hX4 : idxGetG acc 38 = some (fun x => lin3Dd4 d4_0 s4 x * lin3Dd4 d4_0 s4 x)
  hX5 : idxGetG acc 44 = some (fun x => lin3Dd5 d5_0 s5 x * lin3Dd5 d5_0 s5 x)
  hsum12 : idxGetG acc 45 = some (fun x => x 1 * x 1 + x 2 * x 2)
  hD : idxGetG acc 65 = some (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5)

private lemma idxGetG_append_at {b k : Nat} {acc0 m : List ((Fin 6 → ℝ) → ℝ)}
    (hb : acc0.length = b) (hk : k < m.length) :
    idxGetG (m ++ acc0) (b + k) = nthOptG m (m.length - 1 - k) := by
  unfold idxGetG
  rw [show (m ++ acc0).length - 1 - (b + k) = m.length - 1 - k by simp [List.length_append, hb]; omega,
    nthOptG_append_left m acc0 _ (by omega)]

private theorem fold_lin3DDeltaPrefix (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR) :
    ∃ acc, FoldI evalLpFunI (lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5) [] = some acc ∧
      acc.length = 66 ∧
      Lin3DPrefixInv (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) acc := by
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  have hf := foldI_eq_runS preGet [] hl0 (preGet_ok hl0 hinv0 (by omega)) (by simp)
    [sc d3_0, sc s3_0, sn 4 (.s 1) (.p 0), sn 2 (.s 0) (.s 2), sc s3_1, sn 2 (.p 1) (.p 2), sn 4 (.s 4) (.s 5), sn 2 (.s 3) (.s 6), sn 4 (.s 7) (.s 7),
     sc d4_0, sc s4, sn 2 (.p 0) (.p 2), sn 4 (.s 10) (.s 11), sn 2 (.s 9) (.s 12), sn 4 (.s 13) (.s 13),
     sc d5_0, sc s5, sn 2 (.p 0) (.p 1), sn 4 (.s 16) (.s 17), sn 2 (.s 15) (.s 18), sn 4 (.s 19) (.s 19),
     sn 2 (.p 7) (.p 8), sn 3 (.s 21) (.s 8), sn 4 (.s 22) (.s 22), sn 4 (.p 6) (.s 23), sn 2 (.p 6) (.p 8), sn 3 (.s 25) (.s 14),
     sn 4 (.s 26) (.s 26), sn 4 (.p 7) (.s 27), sn 2 (.p 6) (.p 7), sn 3 (.s 29) (.s 20), sn 4 (.s 30) (.s 30), sn 4 (.p 8) (.s 31),
     sn 4 (.p 6) (.p 16), sn 4 (.p 7) (.p 8), sn 4 (.s 33) (.s 34), sn 4 (.s 22) (.s 26), sn 4 (.s 36) (.s 30), sn 2 (.s 35) (.s 37),
     sn 2 (.s 24) (.s 28), sn 2 (.s 39) (.s 32), sn 3 (.s 38) (.s 40)] [] _ rfl
  simp only [List.map_cons, List.map_nil, sToN, sn, sc, sIdx] at hf
  have hall := fold_append_chain hf0 hf
  refine ⟨_, by unfold lin3DDeltaPrefix; dsimp only; simp only [List.append_assoc] at hall ⊢; exact hall,
    by simp [hl0], hinv0.append _, by simp [hl0],
    by rw [show (31 : Nat) = 24 + 7 from rfl, idxGetG_append_at hl0 (by simp only [List.length_cons, List.length_nil]; decide)]; rfl,
    by rw [show (32 : Nat) = 24 + 8 from rfl, idxGetG_append_at hl0 (by simp only [List.length_cons, List.length_nil]; decide)]; rfl,
    by rw [show (38 : Nat) = 24 + 14 from rfl, idxGetG_append_at hl0 (by simp only [List.length_cons, List.length_nil]; decide)]; rfl,
    by rw [show (44 : Nat) = 24 + 20 from rfl, idxGetG_append_at hl0 (by simp only [List.length_cons, List.length_nil]; decide)]; rfl,
    by rw [show (45 : Nat) = 24 + 21 from rfl, idxGetG_append_at hl0 (by simp only [List.length_cons, List.length_nil]; decide)]; rfl,
    by rw [show (65 : Nat) = 24 + 41 from rfl, idxGetG_append_at hl0 (by simp only [List.length_cons, List.length_nil]; decide)]
       apply congrArg some; funext x; simp only [lin3DDeltaVal, deltaY, deltaX, lin3Dd3, lin3Dd4, lin3Dd5]; ring⟩

private theorem vocab_lin3DDeltaPrefix (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR) :
    ∀ nd ∈ lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold lin3DDeltaPrefix
  simp only [all_mem_append, all_mem_cons, all_mem_nil, mkc, mk2]
  exact ⟨⟨vocab_lpPrelude, by decide⟩, by decide⟩

noncomputable def lin3DDeltaTarget (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : ℝ) (neg : Bool)
    (x : Fin 6 → ℝ) : ℝ :=
  if neg then cThr - lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x
  else lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x - cThr

theorem fold_mkLin3DDeltaNodes (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : OxI.QR) (neg : Bool) :
    ∃ ff fs, FoldI evalLpFunI (mkLin3DDeltaNodes d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg) [] = some (ff :: fs) ∧
      (∀ x, ff x = lin3DDeltaTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) (qrToQ cThr : ℝ) neg x) := by
  obtain ⟨acc, hf, hl, hinv⟩ := fold_lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
  set cF : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ cThr : ℝ)
  have hg65 : idxGetG (cF :: acc) 65 = some (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ)
      (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ)) := by
    rw [idxGetG_cons_old _ _ _ (by omega)]; exact hinv.hD
  have hg66 : idxGetG (cF :: acc) 66 = some cF := by rw [← hl]; exact idxGetG_cons_top cF acc
  cases neg
  · refine ⟨_, cF :: acc, ?_, fun _ => rfl⟩
    unfold mkLin3DDeltaNodes
    exact fold_append_chain hf (fold_step6_mkc cThr rfl <| fold_step6_op3 hg65 hg66 rfl rfl)
  · refine ⟨_, cF :: acc, ?_, fun _ => rfl⟩
    unfold mkLin3DDeltaNodes
    exact fold_append_chain hf (fold_step6_mkc cThr rfl <| fold_step6_op3 hg66 hg65 rfl rfl)

theorem lin3DDelta_spec_56 (root : CBox6) (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : OxI.QR) (neg : Bool) :
    Flat56DagSpec root (mkPhLin3DDelta d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg)
      (lin3DDeltaTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) (qrToQ cThr : ℝ) neg) := by
  refine ⟨fun _ _ nd h => ?_, fun _ _ _ => ?_⟩
  · unfold mkPhLin3DDelta mkLin3DDeltaNodes at h
    rcases List.mem_append.mp h with h | h
    · exact vocab_lin3DDeltaPrefix _ _ _ _ _ _ _ nd h
    · simp only [mkc, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | h
      · simp
      · cases neg <;> (simp only [mk2, ↓reduceIte, Bool.false_eq_true] at h; subst h; simp)
  · unfold mkPhLin3DDelta
    obtain ⟨ff, fs, hf, heq⟩ := fold_mkLin3DDeltaNodes d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg
    exact ⟨ff, fs, hf, fun y _ => heq y⟩

theorem lin3DDelta_pos_flat56_56 (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : OxI.QR) (neg : Bool)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mkPhLin3DDelta d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lin3DDeltaTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) (qrToQ cThr : ℝ) neg x := by
  intro x hx hsym
  have hsp := lin3DDelta_spec_56 root d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg
  exact checkLpTreeFlat56_single_sound _ _ none root hsp.1 hsp.2 symPairs tree hchk x hx hsym trivial

/-! ## 4. Unified 3D Direct-`taum` DAG (`mkLin3DDirectTaumNodes`) -/

noncomputable def lin3DDirectTaumTarget
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let d3 := lin3Dd3 d3_0 s3_0 s3_1 x
  let d4 := lin3Dd4 d4_0 s4 x
  let d5 := lin3Dd5 d5_0 s5 x
  (if 0 < deltaY (x 0) (x 1) (x 2) d3 d4 d5 then taum (x 0) (x 1) (x 2) d3 d4 d5
   else (rho (x 0) + rho (x 1) + rho (x 2)) * (Real.pi / 2) - (Real.pi + sol0)) +
    c0 + cy0 * x 0 + cy1 * x 1 + cy2 * x 2 + c3 * d3

private structure Lin3DFullInv (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ)
    (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  pre : LpPreludeInv acc
  hlen72 : 72 ≤ acc.length
  hd3 : idxGetG acc 31 = some (lin3Dd3 d3_0 s3_0 s3_1)
  hX3 : idxGetG acc 32 = some (fun x => lin3Dd3 d3_0 s3_0 s3_1 x * lin3Dd3 d3_0 s3_0 s3_1 x)
  hX4 : idxGetG acc 38 = some (fun x => lin3Dd4 d4_0 s4 x * lin3Dd4 d4_0 s4 x)
  hX5 : idxGetG acc 44 = some (fun x => lin3Dd5 d5_0 s5 x * lin3Dd5 d5_0 s5 x)
  hS : idxGetG acc 70 = some (lin3DSumX d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5)
  h2SqrtD : idxGetG acc 71 = some (fun x => Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2)

private lemma Lin3DFullInv.append {d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (h : Lin3DFullInv d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 acc) (m : List ((Fin 6 → ℝ) → ℝ)) :
    Lin3DFullInv d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 (m ++ acc) :=
  have hl := h.hlen72
  ⟨h.pre.append m, by simp; omega, by rw [idxGetG_append m acc 31 (by omega)]; exact h.hd3, by rw [idxGetG_append m acc 32 (by omega)]; exact h.hX3,
    by rw [idxGetG_append m acc 38 (by omega)]; exact h.hX4, by rw [idxGetG_append m acc 44 (by omega)]; exact h.hX5,
    by rw [idxGetG_append m acc 70 (by omega)]; exact h.hS, by rw [idxGetG_append m acc 71 (by omega)]; exact h.h2SqrtD⟩

private noncomputable def lin3DCycDih (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  if 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x then
    match k with
    | 0 => dihY (x 0) (x 1) (x 2) (lin3Dd3 d3_0 s3_0 s3_1 x) (lin3Dd4 d4_0 s4 x) (lin3Dd5 d5_0 s5 x)
    | 1 => dihY (x 1) (x 2) (x 0) (lin3Dd4 d4_0 s4 x) (lin3Dd5 d5_0 s5 x) (lin3Dd3 d3_0 s3_0 s3_1 x)
    | _ => dihY (x 2) (x 0) (x 1) (lin3Dd5 d5_0 s5 x) (lin3Dd3 d3_0 s3_0 s3_1 x) (lin3Dd4 d4_0 s4 x)
  else Real.pi / 2

noncomputable def lin3DCycDX4 (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  let X0 := x 0 * x 0; let X1 := x 1 * x 1; let X2 := x 2 * x 2
  let X3 := lin3Dd3 d3_0 s3_0 s3_1 x * lin3Dd3 d3_0 s3_0 s3_1 x
  let X4 := lin3Dd4 d4_0 s4 x * lin3Dd4 d4_0 s4 x
  let X5 := lin3Dd5 d5_0 s5 x * lin3Dd5 d5_0 s5 x
  match k with | 0 => deltaX4 X0 X1 X2 X3 X4 X5 | 1 => deltaX4 X1 X2 X0 X4 X5 X3 | _ => deltaX4 X2 X0 X1 X5 X3 X4

private theorem tagsOkEar56_parts_56 {sig : Nat} (h : tagsOkEar56 sig = true) :
    ((sig % 4 == 0) = true ∨ (sig % 4 == 2) = true) ∧
    (((sig / 4) % 4 == 0) = true ∨ ((sig / 4) % 4 == 1) = true) ∧
    (((sig / 16) % 4 == 0) = true ∨ ((sig / 16) % 4 == 1) = true) := by
  unfold tagsOkEar56 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  omega

private lemma arctan_shift_lo_zero : Real.pi / 4 + Real.arctan (((0 : ℝ) + 1) * (1 - 0)⁻¹) = Real.pi / 2 := by
  norm_num [Real.arctan_one]; ring

private lemma arctan_shift_hi_zero : 3 * (Real.pi / 4) + Real.arctan (((0 : ℝ) - 1) * (0 + 1)⁻¹) = Real.pi / 2 := by
  norm_num [Real.arctan_neg, Real.arctan_one]; ring

private noncomputable def lin3DSh (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  -(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) *
    (x ⟨k % 3, Nat.lt_trans (Nat.mod_lt k (by decide : 0 < 3)) (by decide)⟩ * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2))⁻¹

private theorem fold_lin3DDihBlock_56 {root : CBox6} {d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩) (k : Nat) (hk : k < 3) (tag : Nat)
    (hlo : (tag == 1) = true → ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x → lin3DSh d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x < 1)
    (hhi : (tag == 0) = false → (tag == 1) = false → ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x → -1 < lin3DSh d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : Lin3DFullInv d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lin3DDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lin3DDihBlock k tag acc.length).length ∧ (∀ x, (tBox root).mem x → f_dih x = lin3DCycDih d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) := by
  have hbase : 72 ≤ acc.length := hinv.hlen72
  have hslot : ∀ (yIdx x1 x2 x3 x4 x5 x6 : Nat) (fy fX1 fX2 fX3 fX4 fX5 fX6 : (Fin 6 → ℝ) → ℝ),
      idxGetG acc yIdx = some fy → idxGetG acc x1 = some fX1 → idxGetG acc x2 = some fX2 → idxGetG acc x3 = some fX3 →
      idxGetG acc x4 = some fX4 → idxGetG acc x5 = some fX5 → idxGetG acc x6 = some fX6 → (∀ x, fy x = x ⟨k, by omega⟩) →
      (∀ x, (fX5 x - fX3 x) * (fX2 x - fX6 x) + fX1 x * (lin3DSumX d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x - fX1 x * 2 - fX4 x * 3) = lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) →
      (∀ x, (tBox root).mem x → 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x →
        Real.pi / 2 + Real.arctan (-(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) * (fy x * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2))⁻¹) =
        lin3DCycDih d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) →
      yIdx < 72 ∧ x1 < 72 ∧ x2 < 72 ∧ x3 < 72 ∧ x4 < 72 ∧ x5 < 72 ∧ x6 < 72 →
      ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
        FoldI evalLpFunI ([mk2 3 x5 x3, mk2 3 x2 x6, mk2 4 acc.length (acc.length+1), mk2 4 x1 14, mk2 3 70 (acc.length+3),
            mk2 4 x4 15, mk2 3 (acc.length+4) (acc.length+5), mk2 4 x1 (acc.length+6), mk2 2 (acc.length+2) (acc.length+7),
            mk2 3 12 (acc.length+8), mk2 4 yIdx 71, mk2 5 (acc.length+10) 0, mk2 4 (acc.length+9) (acc.length+11)] ++
           if tag == 0 then [mk2 11 (acc.length+12) 0, mk2 2 17 (acc.length+13)]
           else if tag == 1 then [mk2 2 (acc.length+12) 13, mk2 3 13 (acc.length+12), mk2 5 (acc.length+14) 0, mk2 4 (acc.length+13) (acc.length+15), mk2 11 (acc.length+16) 0, mk2 2 18 (acc.length+17)]
           else [mk2 3 (acc.length+12) 13, mk2 2 (acc.length+12) 13, mk2 5 (acc.length+14) 0, mk2 4 (acc.length+13) (acc.length+15), mk2 11 (acc.length+16) 0, mk2 4 15 18, mk2 2 (acc.length+18) (acc.length+17)]) acc =
          some (f_dih :: more ++ acc) ∧ (f_dih :: more).length = (if tag == 0 then 15 else if tag == 1 then 19 else 20) ∧
        (∀ x, (tBox root).mem x → f_dih x = lin3DCycDih d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) := by
    rintro yIdx x1 x2 x3 x4 x5 x6 fy fX1 fX2 fX3 fX4 fX5 fX6 hgy hg1 hg2 hg3 hg4 hg5 hg6 hfy_eq hdx4_eq hplain_pos ⟨hly, hl1, hl2, hl3, hl4, hl5, hl6⟩
    let ext : List (Nat × ((Fin 6 → ℝ) → ℝ)) := [(yIdx, fy), (x1, fX1), (x2, fX2), (x3, fX3), (x4, fX4), (x5, fX5), (x6, fX6),
      (70, lin3DSumX d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5), (71, fun x => Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2)]
    have hext : ∀ p ∈ ext, p.1 < acc.length ∧ idxGetG acc p.1 = some p.2 := by
      simp only [ext, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
        [exact ⟨by omega, hgy⟩; exact ⟨by omega, hg1⟩; exact ⟨by omega, hg2⟩; exact ⟨by omega, hg3⟩;
         exact ⟨by omega, hg4⟩; exact ⟨by omega, hg5⟩; exact ⟨by omega, hg6⟩; exact ⟨by omega, hinv.hS⟩; exact ⟨by omega, hinv.h2SqrtD⟩]
    let coreS := [sn 3 (.e 5) (.e 3), sn 3 (.e 2) (.e 6), sn 4 (.s 0) (.s 1), sn 4 (.e 1) (.p 14), sn 3 (.e 7) (.s 3),
      sn 4 (.e 4) (.p 15), sn 3 (.s 4) (.s 5), sn 4 (.e 1) (.s 6), sn 2 (.s 2) (.s 7), sn 3 (.p 12) (.s 8), sn 4 (.e 0) (.e 8), sn 5 (.s 10) (.p 0), sn 4 (.s 9) (.s 11)]
    have hn12_eq : ∀ x, (0 : ℝ) - ((fX5 x - fX3 x) * (fX2 x - fX6 x) + fX1 x * (lin3DSumX d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x - fX1 x * 2 - fX4 x * 3)) =
        -(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) := fun x => by rw [zero_sub, hdx4_eq x]
    have run_dih : ∀ tailS m', runS preGet ext (coreS ++ tailS) [] = some m' → FoldI evalLpFunI ((coreS ++ tailS).map (sToN acc.length ext)) acc = some (m' ++ acc) :=
      fun tailS m' hr => by simpa only [coreS, ext, List.map_append, List.map_cons, List.map_nil, sToN, sn, sIdx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some, add_zero, List.nil_append] using foldI_eq_runS preGet ext rfl (preGet_ok rfl hinv.pre (by omega)) hext (coreS ++ tailS) [] m' hr
    by_cases ht0 : (tag == 0) = true
    · simp only [ht0, ↓reduceIte]; refine ⟨_, _, run_dih [sn 11 (.s 12) (.p 0), sn 2 (.p 17) (.s 13)] _ rfl, rfl, fun x hx => ?_⟩
      dsimp only; by_cases hD : 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x
      · rw [hn12_eq x]; exact hplain_pos x hx hD
      · simp only [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hD), mul_zero, inv_zero, zero_mul, lin3DCycDih, hD, ↓reduceIte, Real.arctan_zero, add_zero]
    · have ht0f : (tag == 0) = false := Bool.eq_false_iff.mpr ht0; simp only [ht0f, Bool.false_eq_true, ↓reduceIte]
      by_cases ht1 : (tag == 1) = true
      · simp only [ht1, ↓reduceIte]; refine ⟨_, _, run_dih [sn 2 (.s 12) (.p 13), sn 3 (.p 13) (.s 12), sn 5 (.s 14) (.p 0), sn 4 (.s 13) (.s 15), sn 11 (.s 16) (.p 0), sn 2 (.p 18) (.s 17)] _ rfl, rfl, fun x hx => ?_⟩
        dsimp only; by_cases hD : 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x
        · rw [hn12_eq x]; have htlt : -(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) * (fy x * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2))⁻¹ < 1 := by rw [hfy_eq x]; simpa only [lin3DSh, Nat.mod_eq_of_lt hk] using hlo ht1 x hx hD
          set t := -(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) * (fy x * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2))⁻¹
          have h := Real.arctan_add (x := t) (y := 1) (by linarith); rw [Real.arctan_one] at h
          rw [show (t + 1) * (1 - t)⁻¹ = (t + 1) / (1 - t * 1) from by rw [div_eq_mul_inv]; congr 1; ring, ← h, show Real.pi / 4 + (Real.arctan t + Real.pi / 4) = Real.pi / 2 + Real.arctan t from by ring]; exact hplain_pos x hx hD
        · simp only [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hD), mul_zero, inv_zero, zero_mul, lin3DCycDih, hD, ↓reduceIte]; exact arctan_shift_lo_zero
      · have ht1f : (tag == 1) = false := Bool.eq_false_iff.mpr ht1; simp only [ht1f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, run_dih [sn 3 (.s 12) (.p 13), sn 2 (.s 12) (.p 13), sn 5 (.s 14) (.p 0), sn 4 (.s 13) (.s 15), sn 11 (.s 16) (.p 0), sn 4 (.p 15) (.p 18), sn 2 (.s 18) (.s 17)] _ rfl, rfl, fun x hx => ?_⟩
        dsimp only; by_cases hD : 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x
        · rw [hn12_eq x]; have htgt : -1 < -(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) * (fy x * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2))⁻¹ := by rw [hfy_eq x]; simpa only [lin3DSh, Nat.mod_eq_of_lt hk] using hhi ht0f ht1f x hx hD
          set t := -(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) * (fy x * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2))⁻¹
          have := arctan_shift_hi htgt; rw [show 3 * (Real.pi / 4) + Real.arctan ((t - 1) * (t + 1)⁻¹) = Real.pi / 2 + Real.arctan t from by linarith]; exact hplain_pos x hx hD
        · simp only [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hD), mul_zero, inv_zero, zero_mul, lin3DCycDih, hD, ↓reduceIte]; exact arctan_shift_hi_zero
  have hplain_fin : ∀ (y a b c d e f : ℝ) (_hy : 0 < y), (deltaX (y*y) (a*a) (b*b) (c*c) (d*d) (e*e) = f) → 0 < f →
      Real.pi / 2 + Real.arctan (-(deltaX4 (y*y) (a*a) (b*b) (c*c) (d*d) (e*e)) * (y * (Real.sqrt f * 2))⁻¹) = dihY y a b c d e := fun y a b c d e f hy hrot hf => by
    have hD : 0 < deltaY y a b c d e := by unfold deltaY; rwa [hrot]
    rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy hD, hrot, show y * (Real.sqrt f * 2) = Real.sqrt (4 * (y * y) * f) by rw [sqrt_4_mul_sq_mul_5 hy]; ring]
  have hlen_blk : (lin3DDihBlock k tag acc.length).length = if tag == 0 then 15 else if tag == 1 then 19 else 20 := by unfold lin3DDihBlock; split_ifs <;> rfl
  rw [hlen_blk]; unfold lin3DDihBlock
  rcases k with _ | _ | _ | k
  · exact hslot 0 6 7 8 32 38 44 _ _ _ _ _ _ _ (hinv.pre.hy 0) (hinv.pre.hx 0) (hinv.pre.hx 1) (hinv.pre.hx 2) hinv.hX3 hinv.hX4 hinv.hX5 (fun _ => rfl) (fun x => by simp only [lin3DCycDX4, lin3DSumX, deltaX4]; ring) (fun x hx hD => by simp only [lin3DCycDih, hD, ↓reduceIte, lin3DCycDX4]; exact hplain_fin _ _ _ _ _ _ _ (hpos x hx 0) (by unfold lin3DDeltaVal deltaY; rfl) hD) (by omega)
  · exact hslot 1 7 8 6 38 44 32 _ _ _ _ _ _ _ (hinv.pre.hy 1) (hinv.pre.hx 1) (hinv.pre.hx 2) (hinv.pre.hx 0) hinv.hX4 hinv.hX5 hinv.hX3 (fun _ => rfl) (fun x => by simp only [lin3DCycDX4, lin3DSumX, deltaX4]; ring) (fun x hx hD => by simp only [lin3DCycDih, hD, ↓reduceIte, lin3DCycDX4]; exact hplain_fin _ _ _ _ _ _ _ (hpos x hx 1) (by unfold lin3DDeltaVal deltaY deltaX; ring) hD) (by omega)
  · exact hslot 2 8 6 7 44 32 38 _ _ _ _ _ _ _ (hinv.pre.hy 2) (hinv.pre.hx 2) (hinv.pre.hx 0) (hinv.pre.hx 1) hinv.hX5 hinv.hX3 hinv.hX4 (fun _ => rfl) (fun x => by simp only [lin3DCycDX4, lin3DSumX, deltaX4]; ring) (fun x hx hD => by simp only [lin3DCycDih, hD, ↓reduceIte, lin3DCycDX4]; exact hplain_fin _ _ _ _ _ _ _ (hpos x hx 2) (by unfold lin3DDeltaVal deltaY deltaX; ring) hD) (by omega)
  · omega

private theorem vocab_lin3DDih (k tag base : Nat) :
    ∀ nd ∈ lin3DDihBlock k tag base, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold lin3DDihBlock; simp only [all_mem_append, all_mem_cons, all_mem_nil, mk2]
  exact ⟨by decide, by split_ifs <;> simp only [all_mem_cons, all_mem_nil] <;> decide⟩

private theorem vocab_mkLin3DDirectTaum
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : OxI.QR) (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkLin3DDirectTaumNodes d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 sig s0 s1 s2 s3,
      nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkLin3DDirectTaumNodes
  simp only [all_mem_append, all_mem_cons, all_mem_nil, mks, mkc, mk2]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨vocab_lin3DDeltaPrefix _ _ _ _ _ _ _, by decide⟩, vocab_lin3DDih _ _ _⟩,
    vocab_lin3DDih _ _ _⟩, vocab_lin3DDih _ _ _⟩, vocab_rho _ _⟩, vocab_rho _ _⟩, vocab_rho _ _⟩, by decide⟩

private theorem fold_mkLin3DDirectTaumNodes_core {root : CBox6} (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : OxI.QR)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩) (sig : Nat) (s0 s1 s2 s3 : OxI.QR)
    (ht0_lo : (sig % 4 == 1) = true → ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x → lin3DSh (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 0 x < 1)
    (ht0_hi : (sig % 4 == 0) = false → (sig % 4 == 1) = false → ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x → -1 < lin3DSh (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 0 x)
    (ht1_lo : ((sig / 4) % 4 == 1) = true → ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x → lin3DSh (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 1 x < 1)
    (ht1_hi : ((sig / 4) % 4 == 0) = false → ((sig / 4) % 4 == 1) = false → ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x → -1 < lin3DSh (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 1 x)
    (ht2_lo : ((sig / 16) % 4 == 1) = true → ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x → lin3DSh (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 2 x < 1)
    (ht2_hi : ((sig / 16) % 4 == 0) = false → ((sig / 16) % 4 == 1) = false → ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x → -1 < lin3DSh (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 2 x) :
    ∃ ff fs, FoldI evalLpFunI (mkLin3DDirectTaumNodes d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = lin3DDirectTaumTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) (qrToQ c0 : ℝ) (qrToQ cy0 : ℝ) (qrToQ cy1 : ℝ) (qrToQ cy2 : ℝ) (qrToQ c3 : ℝ) x) := by
  obtain ⟨accP, hfP, hlP, hinvP⟩ := fold_lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
  set f66 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x)
  set acc66 := f66 :: accP; have hl66 : acc66.length = 67 := by simp [acc66, hlP]
  have hf66 : FoldI evalLpFunI [mks 65 s0 s1 s2 s3] accP = some acc66 := fold_cons_eq (by simp only [evalLpFunI, evalLpFun, mks, hinvP.hD]; rfl) rfl
  let ext5 : List (Nat × ((Fin 6 → ℝ) → ℝ)) := [(32, fun x => lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x * lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x),
    (38, fun x => lin3Dd4 (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) x * lin3Dd4 (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) x), (44, fun x => lin3Dd5 (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x * lin3Dd5 (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x), (45, fun x => x 1 * x 1 + x 2 * x 2), (66, f66)]
  have hf5 := foldI_eq_runS preGet ext5 hl66 (preGet_ok hl66 (hinvP.pre.append [f66]) (by omega))
    (by simp only [ext5, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl|rfl|rfl|rfl|rfl) <;>
        [exact ⟨by omega, by rw [idxGetG_cons_old _ _ _ (by omega)]; exact hinvP.hX3⟩;
         exact ⟨by omega, by rw [idxGetG_cons_old _ _ _ (by omega)]; exact hinvP.hX4⟩;
         exact ⟨by omega, by rw [idxGetG_cons_old _ _ _ (by omega)]; exact hinvP.hX5⟩;
         exact ⟨by omega, by rw [idxGetG_cons_old _ _ _ (by omega)]; exact hinvP.hsum12⟩;
         exact ⟨by omega, by rw [← hlP]; exact idxGetG_cons_top f66 accP⟩])
    [sn 2 (.e 3) (.p 6), sn 2 (.e 0) (.e 1), sn 2 (.s 1) (.e 2), sn 2 (.s 0) (.s 2), sn 4 (.e 4) (.p 14)] [] _ rfl
  dsimp only [ext5] at hf5; simp only [List.map_cons, List.map_nil, sToN, sn, sIdx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some] at hf5
  have hfS := fold_append_chain hf66 hf5; set accS := _ ++ acc66; have hlS : accS.length = 72 := by simp [accS, hl66]
  have hgP : ∀ i f, i < 66 → idxGetG accP i = some f → idxGetG accS i = some f := fun i f hi hfi => by
    dsimp only [accS]; rw [idxGetG_append _ acc66 i (by rw [hl66]; omega)]; dsimp only [acc66]; rw [← List.singleton_append, idxGetG_append _ accP i (by rw [hlP]; omega)]; exact hfi
  have hinvS : Lin3DFullInv (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) accS :=
    ⟨(hinvP.pre.append [f66]).append _, by omega, hgP 31 _ (by omega) hinvP.hd3, hgP 32 _ (by omega) hinvP.hX3, hgP 38 _ (by omega) hinvP.hX4, hgP 44 _ (by omega) hinvP.hX5,
      by rw [show (70 : Nat) = 67 + 3 from rfl, idxGetG_append_at hl66 (by simp)]; apply congrArg some; funext x; simp only [lin3DSumX]; ring,
      by rw [show (71 : Nat) = 67 + 4 from rfl, idxGetG_append_at hl66 (by simp)]; rfl⟩
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4; set b0 := 72
  set b1 := b0 + (lin3DDihBlock 0 t0 b0).length; set b2 := b1 + (lin3DDihBlock 1 t1 b1).length; set br := b2 + (lin3DDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lin3DDihBlock_56 hpos 0 (by omega) t0 ht0_lo ht0_hi accS hinvS; rw [hlS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS; have hinvD0 := hinvS.append (fd0 :: md0); have hlD0 : accD0.length = b1 := by dsimp [accD0, b1]; simp only [List.length_cons, List.length_append] at hld0 ⊢; rw [hlS]; simp only [b0] at hld0 ⊢; omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lin3DDihBlock_56 hpos 1 (by omega) t1 ht1_lo ht1_hi accD0 hinvD0; rw [hlD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0; have hinvD1 := hinvD0.append (fd1 :: md1); have hlD1 : accD1.length = b2 := by dsimp [accD1, b2]; simp only [List.length_cons, List.length_append] at hld1 ⊢; rw [hlD0]; omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lin3DDihBlock_56 hpos 2 (by omega) t2 ht2_lo ht2_hi accD1 hinvD1; rw [hlD1] at hfd2 hld2
  set accD2 := (fd2 :: md2) ++ accD1; have hinvD2 := hinvD1.append (fd2 :: md2); have hlD2 : accD2.length = br := by dsimp [accD2, br]; simp only [List.length_cons, List.length_append] at hld2 ⊢; rw [hlD1]; omega
  obtain ⟨mr0, hfr0, hlr0⟩ := fold_rhoBlock_pre 0 accD2 hinvD2.pre; rw [hlD2] at hfr0; set fr0 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 0); set accR0 := (fr0 :: mr0) ++ accD2
  have hinvR0 := hinvD2.append (fr0 :: mr0); have hlR0 : accR0.length = br + 3 := by simp [accR0, hlr0, hlD2]; omega
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock_pre 1 accR0 hinvR0.pre; rw [hlR0] at hfr1; set fr1 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 1); set accR1 := (fr1 :: mr1) ++ accR0
  have hinvR1 := hinvR0.append (fr1 :: mr1); have hlR1 : accR1.length = br + 6 := by simp [accR1, hlr1, hlR0]; omega
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock_pre 2 accR1 hinvR1.pre; rw [hlR1] at hfr2; set fr2 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 2); set accR2 := (fr2 :: mr2) ++ accR1
  have hinvR2 := hinvR1.append (fr2 :: mr2); set bt := br + 9; have hlR2 : accR2.length = bt := by simp [accR2, hlr2, hlR1, bt]; omega
  have hget_hd : ∀ (mid tl base : List ((Fin 6 → ℝ) → ℝ)) {hd : (Fin 6 → ℝ) → ℝ} {k : Nat}, accR2 = mid ++ ((hd :: tl) ++ base) → k = base.length + tl.length → idxGetG accR2 k = some hd := fun mid tl base hd k hm hk => by
    subst hk; rw [hm, idxGetG_append _ ((hd :: tl) ++ base) _ (by simp; omega)]; exact get_head_lp _ _ _
  simp only [List.length_cons] at hld0 hld1 hld2
  have hget_d0 : idxGetG accR2 (b0 + (lin3DDihBlock 0 t0 b0).length - 1) = some fd0 :=
    hget_hd ((fr2::mr2)++(fr1::mr1)++(fr0::mr0)++(fd2::md2)++(fd1::md1)) md0 accS (by simp only [accR2, accR1, accR0, accD2, accD1, accD0, List.append_assoc]) (by rw [hlS]; simp only [b0] at hld0 ⊢; omega)
  have hget_d1 : idxGetG accR2 (b1 + (lin3DDihBlock 1 t1 b1).length - 1) = some fd1 :=
    hget_hd ((fr2::mr2)++(fr1::mr1)++(fr0::mr0)++(fd2::md2)) md1 accD0 (by simp only [accR2, accR1, accR0, accD2, accD1, List.append_assoc]) (by rw [hlD0]; omega)
  have hget_d2 : idxGetG accR2 (b2 + (lin3DDihBlock 2 t2 b2).length - 1) = some fd2 :=
    hget_hd ((fr2::mr2)++(fr1::mr1)++(fr0::mr0)) md2 accD1 (by simp only [accR2, accR1, accR0, accD2, List.append_assoc]) (by rw [hlD1]; omega)
  have hget_r0 : idxGetG accR2 (br + 2) = some fr0 := hget_hd ((fr2::mr2)++(fr1::mr1)) mr0 accD2 (by simp only [accR2, accR1, accR0, List.append_assoc]) (by rw [hlD2, hlr0])
  have hget_r1 : idxGetG accR2 (br + 5) = some fr1 := hget_hd (fr2::mr2) mr1 accR0 rfl (by rw [hlR0, hlr1])
  have hget_r2 : idxGetG accR2 (br + 8) = some fr2 := hget_hd [] mr2 accR1 rfl (by rw [hlR1, hlr2])
  have h72bt : 72 ≤ bt := by dsimp [bt, br, b2, b1, b0]; omega
  have hd0_lt : b0 + (lin3DDihBlock 0 t0 b0).length - 1 < bt := by dsimp [bt, br, b2, b1, b0]; omega
  have hd1_lt : b1 + (lin3DDihBlock 1 t1 b1).length - 1 < bt := by dsimp [bt, br, b2, b1, b0]; omega
  have hd2_lt : b2 + (lin3DDihBlock 2 t2 b2).length - 1 < bt := by dsimp [bt, br]; omega
  let ext : List (Nat × ((Fin 6 → ℝ) → ℝ)) := [(br + 2, fr0), (br + 5, fr1), (br + 8, fr2), (b0 + (lin3DDihBlock 0 t0 b0).length - 1, fd0),
     (b1 + (lin3DDihBlock 1 t1 b1).length - 1, fd1), (b2 + (lin3DDihBlock 2 t2 b2).length - 1, fd2), (31, lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ))]
  have hfTail := foldI_eq_runS preGet ext hlR2 (preGet_ok hlR2 hinvR2.pre (by omega))
    (by simp only [ext, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
        [exact ⟨by simp [bt], hget_r0⟩; exact ⟨by simp [bt], hget_r1⟩; exact ⟨by simp [bt], hget_r2⟩;
         exact ⟨hd0_lt, hget_d0⟩; exact ⟨hd1_lt, hget_d1⟩; exact ⟨hd2_lt, hget_d2⟩; exact ⟨by omega, hinvR2.hd3⟩])
    [sn 4 (.e 0) (.e 3), sn 4 (.e 1) (.e 4), sn 4 (.e 2) (.e 5), sn 2 (.s 0) (.s 1), sn 2 (.s 3) (.s 2), sn 2 (.p 19) (.p 20), sn 3 (.s 4) (.s 5),
     sc c0, sn 2 (.s 6) (.s 7), sc cy0, sn 4 (.s 9) (.p 0), sn 2 (.s 8) (.s 10), sc cy1, sn 4 (.s 12) (.p 1), sn 2 (.s 11) (.s 13),
     sc cy2, sn 4 (.s 15) (.p 2), sn 2 (.s 14) (.s 16), sc c3, sn 4 (.s 18) (.e 6), sn 2 (.s 17) (.s 19)] [] _ rfl
  dsimp only [ext] at hfTail; simp only [List.map_cons, List.map_nil, sToN, sn, sc, sIdx, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some] at hfTail
  have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hfP hfS) hfd0) hfd1) hfd2) hfr0) hfr1) hfr2) hfTail
  refine ⟨_, _, by unfold mkLin3DDirectTaumNodes; dsimp only; simp only [List.append_assoc] at hall ⊢; exact hall, fun x hx => ?_⟩
  simp only [fr0, fr1, fr2, hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx, lin3DDirectTaumTarget, lin3DCycDih, lin3DDeltaVal]
  by_cases hD : 0 < deltaY (x 0) (x 1) (x 2) (lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x) (lin3Dd4 (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) x) (lin3Dd5 (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x)
  · simp only [hD, ↓reduceIte, taum_eq_rho_dihY]
  · simp only [hD, ↓reduceIte]; ring

private theorem lin3D_tags_sqrts_sound {root : CBox6} {F : (Fin 6 → ℝ) → ℝ} (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (guard : Nat → Bool)
    (blk : Nat → OxI.QR → OxI.QR → OxI.QR → OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if guard tags then match sqrts with | [s0, s1, s2, s3] => blk tags s0 s1 s2 s3 | _ => [] else [])
    (hvoc : ∀ tags s0 s1 s2 s3, guard tags = true → ∀ nd ∈ blk tags s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11)
    (hfold : ∀ tags s0 s1 s2 s3, guard tags = true → ∃ ff fs, FoldI evalLpFunI (blk tags s0 s1 s2 s3) [] = some (ff :: fs) ∧ (∀ x, (tBox root).mem x → ff x = F x)) :
    Flat56DagSpec root mk F :=
  ⟨fun tags sqrts nd h => by
    rw [hmk] at h; split_ifs at h with htag
    · rcases sqrts with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩ <;> try (simp at h; done)
      exact hvoc tags s0 s1 s2 s3 htag nd h
    · simp at h,
   fun tags sqrts hne => by
    rw [hmk] at hne ⊢; split_ifs at hne ⊢ with htag
    · rcases sqrts with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩ <;> try (simp at hne; done)
      exact hfold tags s0 s1 s2 s3 htag
    · simp at hne⟩

theorem earLin3Taum_spec_56 (root : CBox6) (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : OxI.QR)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (hsh0 : ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -1 < -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 0 x) * (x 0 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹)
    (hsh1 : ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 1 x) * (x 1 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ < 1)
    (hsh2 : ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 2 x) * (x 2 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ < 1) :
    Flat56DagSpec root (mkPhEarLin3Taum d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3)
      (lin3DDirectTaumTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 (qrToQ c0 : ℝ) (qrToQ cy0 : ℝ) (qrToQ cy1 : ℝ) (qrToQ cy2 : ℝ) (qrToQ c3 : ℝ)) := by
  have hq2 : (qrToQ (mkQ 2 1) : ℝ) = 2 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hq0 : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  refine lin3D_tags_sqrts_sound (mkPhEarLin3Taum d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3) tagsOkEar56
    (mkLin3DDirectTaumNodes d3_0 s3_0 s3_1 (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1) c0 cy0 cy1 cy2 c3)
    (fun _ _ => rfl) (fun tags s0 s1 s2 s3 _ => vocab_mkLin3DDirectTaum _ _ _ _ _ _ _ _ _ _ _ _ tags s0 s1 s2 s3)
    (fun tags s0 s1 s2 s3 htag => by
      obtain ⟨ht0_ok, ht1_ok, ht2_ok⟩ := tagsOkEar56_parts_56 htag
      obtain ⟨ff, fs, hf, heq⟩ := fold_mkLin3DDirectTaumNodes_core d3_0 s3_0 s3_1 (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1) c0 cy0 cy1 cy2 c3 hpos tags s0 s1 s2 s3
        (fun h1 => by exfalso; rcases ht0_ok with h | h <;> (simp only [beq_iff_eq] at h h1; omega))
        (fun _ _ x hx hD => by simp only [lin3DSh, hq2, hq0] at hD ⊢; exact hsh0 x hx hD)
        (fun _ x hx hD => by simp only [lin3DSh, hq2, hq0] at hD ⊢; exact hsh1 x hx hD) (fun h0 h1 => by exfalso; rcases ht1_ok with h | h <;> (simp only [beq_iff_eq, beq_eq_false_iff_ne] at h h0 h1; omega))
        (fun _ x hx hD => by simp only [lin3DSh, hq2, hq0] at hD ⊢; exact hsh2 x hx hD) (fun h0 h1 => by exfalso; rcases ht2_ok with h | h <;> (simp only [beq_iff_eq, beq_eq_false_iff_ne] at h h0 h1; omega))
      exact ⟨ff, fs, hf, fun y hy => by rw [heq y hy, hq2, hq0]⟩)

theorem mid6T1_pos_flat56_56 (b0 b1 b2 : Nat) (cGoal : OxI.QR) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩) (hchk : checkLpTreeFlat56 [mkPh6T1Mid b0 b1 b2 cGoal] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lin3DDirectTaumTarget (qrToQ (bk6Spec b0).2.1 : ℝ) 0 (qrToQ (bk6Spec b0).2.2 : ℝ) (qrToQ (bk6Spec b1).2.1 : ℝ) (qrToQ (bk6Spec b1).2.2 : ℝ)
        (qrToQ (bk6Spec b2).2.1 : ℝ) (qrToQ (bk6Spec b2).2.2 : ℝ) (qrToQ cGoal : ℝ) 0 0 0 0 x := by
  have hq0 : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hsp : Flat56DagSpec root (mkPh6T1Mid b0 b1 b2 cGoal)
      (lin3DDirectTaumTarget (qrToQ (bk6Spec b0).2.1 : ℝ) 0 (qrToQ (bk6Spec b0).2.2 : ℝ) (qrToQ (bk6Spec b1).2.1 : ℝ) (qrToQ (bk6Spec b1).2.2 : ℝ)
        (qrToQ (bk6Spec b2).2.1 : ℝ) (qrToQ (bk6Spec b2).2.2 : ℝ) (qrToQ cGoal : ℝ) 0 0 0 0) :=
    lin3D_tags_sqrts_sound (mkPh6T1Mid b0 b1 b2 cGoal) tagsOkZero
      (fun _ => mkLin3DDirectTaumNodes (bk6Spec b0).2.1 (mkQ 0 1) (bk6Spec b0).2.2 (bk6Spec b1).2.1 (bk6Spec b1).2.2 (bk6Spec b2).2.1 (bk6Spec b2).2.2 cGoal (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) 0)
      (fun tags sqrts => by unfold mkPh6T1Mid; split_ifs <;> rfl) (fun tags s0 s1 s2 s3 _ => vocab_mkLin3DDirectTaum _ _ _ _ _ _ _ _ _ _ _ _ 0 s0 s1 s2 s3)
      (fun tags s0 s1 s2 s3 _ => by
        obtain ⟨ff, fs, hf, heq⟩ := fold_mkLin3DDirectTaumNodes_core (bk6Spec b0).2.1 (mkQ 0 1) (bk6Spec b0).2.2 (bk6Spec b1).2.1 (bk6Spec b1).2.2
          (bk6Spec b2).2.1 (bk6Spec b2).2.2 cGoal (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) hpos 0 s0 s1 s2 s3
          (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        exact ⟨ff, fs, hf, fun y hy => by rw [heq y hy, hq0]⟩)
  exact fun x hx hsym => checkLpTreeFlat56_single_sound _ _ none root hsp.1 hsp.2 symPairs tree hchk x hx hsym trivial

theorem earLin3Taum_pos_flat56_56 (root : CBox6) (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : OxI.QR)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (hsh0 : ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -1 < -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 0 x) * (x 0 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹)
    (hsh1 : ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 1 x) * (x 1 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ < 1)
    (hsh2 : ∀ x, (tBox root).mem x → 0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 2 x) * (x 2 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ < 1)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mkPhEarLin3Taum d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lin3DDirectTaumTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 (qrToQ c0 : ℝ) (qrToQ cy0 : ℝ) (qrToQ cy1 : ℝ) (qrToQ cy2 : ℝ) (qrToQ c3 : ℝ) x := by
  intro x hx hsym; have hsp := earLin3Taum_spec_56 root d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 hpos hsh0 hsh1 hsh2
  exact checkLpTreeFlat56_single_sound _ _ none root hsp.1 hsp.2 symPairs tree hchk x hx hsym trivial

end Kepler.Text.Local.PentHexDirect
