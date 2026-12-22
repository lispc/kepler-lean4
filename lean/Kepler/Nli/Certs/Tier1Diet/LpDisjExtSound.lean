/-
Kepler.Nli.Tier1Diet.LpDisjExtSound — Soundness for `mkD234LtNodes`, lax Möbius tag
predicates (`sigLaxOk`, `treeSigsOk`, `LpDeltaCondLax`), and reusable box-condition helpers.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.LpDisjExtCore
public import Kepler.Nli.Engines.LpCompact.BridgesL2Plus
public import Kepler.Nli.Certs.Slim.DeltaXCorners
public import Kepler.LP.StaticBridge.LpIneqProps

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.Tier1Diet.LpDisjExtSound

open OxI (idxGetG)
open Kepler.Text
open Kepler.Assembly (delta234X)
open Kepler.Nli.Slim.DeltaXCorners (deltaXZ deltaX_div_eq_deltaXZ)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI fold_append fold_cons_eq
  fold_append_chain idxGetG_append idxGetG_cons_old idxGetG_cons_top sumX deltaXY mk2 mkc
  )
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Tier1Diet.LpDisjExtCore

/-! ## 1. `mkDeltaLtNodes` and `mkD234LtNodes` Vocabulary & Fold Soundness -/

theorem vocab_mkD234LtNodes (thresh : OxI.QR) :
    ∀ nd ∈ mkD234LtNodes thresh, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; unfold mkD234LtNodes at h
  repeat' (first | rcases List.mem_append.mp h with h | h)
  · exact vocab_lpPrelude nd h
  · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
  · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl <;> simp

private theorem eval_add_step {acc : List ((Fin 6 → ℝ) → ℝ)} {i j : Nat} {fi fj : (Fin 6 → ℝ) → ℝ}
    (hi : idxGetG acc i = some fi) (hj : idxGetG acc j = some fj) :
    evalLpFunI acc (mk2 2 i j) = some (fun x => fi x + fj x) := by
  simp [evalLpFunI, evalLpFun, mk2, hi, hj]

private theorem eval_sub_step {acc : List ((Fin 6 → ℝ) → ℝ)} {i j : Nat} {fi fj : (Fin 6 → ℝ) → ℝ}
    (hi : idxGetG acc i = some fi) (hj : idxGetG acc j = some fj) :
    evalLpFunI acc (mk2 3 i j) = some (fun x => fi x - fj x) := by
  simp [evalLpFunI, evalLpFun, mk2, hi, hj]

private theorem eval_const_step {acc : List ((Fin 6 → ℝ) → ℝ)} (q : OxI.QR) :
    evalLpFunI acc (mkc q) = some (fun _ => (qrToQ q : ℝ)) := by
  simp [evalLpFunI, evalLpFun, mkc, qrToQ_def]


theorem fold_mkD234LtNodes (thresh : OxI.QR) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (mkD234LtNodes thresh) [] = some (f :: fs) ∧
      (∀ x, f x = (qrToQ thresh : ℝ) -
        yOfX (delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  obtain ⟨acc0, hf0, hlen0, hinv0⟩ := fold_lpPreludeNodes
  unfold mkD234LtNodes
  simp only [List.append_assoc]
  rw [fold_append, hf0]
  set fX1s : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ ⟨3969, 624⟩ : ℝ)
  set f4 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ ⟨4, 0⟩ : ℝ)
  have s24 := eval_const_step (acc := acc0) ⟨3969, 624⟩
  set acc24 := fX1s :: acc0
  have hlen24 : acc24.length = 25 := by simp [acc24, hlen0]
  have s25 := eval_const_step (acc := acc24) ⟨4, 0⟩
  set acc25 := f4 :: acc24
  have hlen25 : acc25.length = 26 := by simp [acc25, hlen24]
  have s26 := eval_const_step (acc := acc25) ⟨4, 0⟩
  set acc26 := f4 :: acc25
  have hlen26 : acc26.length = 27 := by simp [acc26, hlen25]
  have hinv26 : LpPreludeInv acc26 := ((hinv0.append [_]).append [_]).append [_]
  have g24_26 : idxGetG acc26 24 = some fX1s := by
    rw [idxGetG_cons_old _ acc25 24 (by omega), idxGetG_cons_old _ acc24 24 (by omega)]
    simpa [hlen0] using idxGetG_cons_top fX1s acc0
  have g25_26 : idxGetG acc26 25 = some f4 := by
    rw [idxGetG_cons_old _ acc25 25 (by omega)]
    simpa [hlen24] using idxGetG_cons_top f4 acc24
  have g26_26 : idxGetG acc26 26 = some f4 := by
    simpa [hlen25] using idxGetG_cons_top f4 acc25
  have s27 := eval_add_step (hinv26.hx 1) (hinv26.hx 2)
  set acc27 := (fun x => x 1 * x 1 + x 2 * x 2) :: acc26
  have hlen27 : acc27.length = 28 := by simp [acc27, hlen26]
  have hinv27 : LpPreludeInv acc27 := hinv26.append [_]
  have g27 : idxGetG acc27 27 = some (fun x => x 1 * x 1 + x 2 * x 2) := by
    simpa [hlen26] using idxGetG_cons_top _ acc26
  have s28 := eval_sub_step g27 (hinv27.hx 3)
  set fA1 : (Fin 6 → ℝ) → ℝ := fun x => (x 1 * x 1 + x 2 * x 2) - x 3 * x 3
  set acc28 := fA1 :: acc27
  have hlen28 : acc28.length = 29 := by simp [acc28, hlen27]
  have hinv28 : LpPreludeInv acc28 := hinv27.append [_]
  have g24_28 : idxGetG acc28 24 = some fX1s := by
    rw [idxGetG_cons_old _ acc27 24 (by omega), idxGetG_cons_old _ acc26 24 (by omega)]; exact g24_26
  have s29 := eval_add_step g24_28 (hinv28.hx 2)
  set acc29 := (fun x => fX1s x + x 2 * x 2) :: acc28
  have hlen29 : acc29.length = 30 := by simp [acc29, hlen28]
  have hinv29 : LpPreludeInv acc29 := hinv28.append [_]
  have g29 : idxGetG acc29 29 = some (fun x => fX1s x + x 2 * x 2) := by
    simpa [hlen28] using idxGetG_cons_top _ acc28
  have g25_29 : idxGetG acc29 25 = some f4 := by
    rw [idxGetG_cons_old _ acc28 25 (by omega), idxGetG_cons_old _ acc27 25 (by omega),
      idxGetG_cons_old _ acc26 25 (by omega)]; exact g25_26
  have s30 := eval_sub_step g29 g25_29
  set fA2 : (Fin 6 → ℝ) → ℝ := fun x => (fX1s x + x 2 * x 2) - f4 x
  set acc30 := fA2 :: acc29
  have hlen30 : acc30.length = 31 := by simp [acc30, hlen29]
  have hinv30 : LpPreludeInv acc30 := hinv29.append [_]
  have g24_30 : idxGetG acc30 24 = some fX1s := by
    rw [idxGetG_cons_old _ acc29 24 (by omega), idxGetG_cons_old _ acc28 24 (by omega)]; exact g24_28
  have s31 := eval_add_step g24_30 (hinv30.hx 1)
  set acc31 := (fun x => fX1s x + x 1 * x 1) :: acc30
  have hlen31 : acc31.length = 32 := by simp [acc31, hlen30]
  have g31 : idxGetG acc31 31 = some (fun x => fX1s x + x 1 * x 1) := by
    simpa [hlen30] using idxGetG_cons_top _ acc30
  have g26_31 : idxGetG acc31 26 = some f4 := by
    rw [idxGetG_cons_old _ acc30 26 (by omega), idxGetG_cons_old _ acc29 26 (by omega),
      idxGetG_cons_old _ acc28 26 (by omega), idxGetG_cons_old _ acc27 26 (by omega),
      idxGetG_cons_old _ acc26 26 (by omega)]; exact g26_26
  have s32 := eval_sub_step g31 g26_31
  set fA3 : (Fin 6 → ℝ) → ℝ := fun x => (fX1s x + x 1 * x 1) - f4 x
  set acc32 := fA3 :: acc31
  have hlen32 : acc32.length = 33 := by simp [acc32, hlen31]
  have hinv32 : LpPreludeInv acc32 := (hinv30.append [_]).append [_]
  have g24_32 : idxGetG acc32 24 = some fX1s := by
    rw [idxGetG_cons_old _ acc31 24 (by omega), idxGetG_cons_old _ acc30 24 (by omega)]; exact g24_30
  have ga1 : idxGetG acc32 28 = some fA1 := by
    rw [idxGetG_cons_old _ acc31 28 (by omega), idxGetG_cons_old _ acc30 28 (by omega),
      idxGetG_cons_old _ acc29 28 (by omega), idxGetG_cons_old _ acc28 28 (by omega)]
    simpa [hlen27] using idxGetG_cons_top fA1 acc27
  have ga2 : idxGetG acc32 30 = some fA2 := by
    rw [idxGetG_cons_old _ acc31 30 (by omega), idxGetG_cons_old _ acc30 30 (by omega)]
    simpa [hlen29] using idxGetG_cons_top fA2 acc29
  have ga3 : idxGetG acc32 32 = some fA3 := by simpa [hlen31] using idxGetG_cons_top fA3 acc31
  have hmid : FoldI evalLpFunI [mkc ⟨3969, 624⟩, mkc ⟨4, 0⟩, mkc ⟨4, 0⟩, mk2 2 7 8, mk2 3 27 9,
      mk2 2 24 8, mk2 3 29 25, mk2 2 24 7, mk2 3 31 26] acc0 = some acc32 :=
    fold_cons_eq s24 (fold_cons_eq s25 (fold_cons_eq s26 (fold_cons_eq s27 (fold_cons_eq s28
      (fold_cons_eq s29 (fold_cons_eq s30 (fold_cons_eq s31 (fold_cons_eq s32 rfl))))))))
  obtain ⟨fDel, more, hfd, hmore, hdel_eq⟩ := fold_deltaFromABlock 24 7 8 28 30 32 acc32
    fX1s (fun x => x 1 * x 1) (fun x => x 2 * x 2) fA1 fA2 fA3 hinv32
    g24_32 (by omega) (hinv32.hx 1) (by omega) (hinv32.hx 2) (by omega)
    ga1 (by omega) ga2 (by omega) ga3 (by omega)
  rw [hlen32] at hfd
  set acc47 := fDel :: more ++ acc32
  have hlen47 : acc47.length = 48 := by simp [acc47, hmore, hlen32]
  have g47 : idxGetG acc47 47 = some fDel := by
    have h1 := idxGetG_cons_top fDel (more ++ acc32)
    have hlenm : (more ++ acc32).length = 47 := by simp [hmore, hlen32]
    simpa [acc47, hlenm] using h1
  have s48 := eval_const_step (acc := acc47) thresh
  set acc48 := (fun _ => (qrToQ thresh : ℝ)) :: acc47
  have g48 : idxGetG acc48 48 = some (fun _ => (qrToQ thresh : ℝ)) := by
    simpa only [acc48, hlen47] using idxGetG_cons_top (fun _ => (qrToQ thresh : ℝ)) acc47
  have g47' : idxGetG acc48 47 = some fDel := by
    rw [idxGetG_cons_old _ acc47 47 (by omega)]; exact g47
  have s49 := eval_sub_step g48 g47'
  have htail : FoldI evalLpFunI [mkc thresh, mk2 3 48 47] acc47 = some ((fun x => (qrToQ thresh : ℝ) - fDel x) :: acc48) :=
    fold_cons_eq s48 (fold_cons_eq s49 rfl)
  refine ⟨fun x => (qrToQ thresh : ℝ) - fDel x, acc48, ?_, fun x => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain hf0 hmid) hfd) htail
    simp only [List.append_assoc] at hall
    rw [fold_append, hf0] at hall
    exact hall
  · dsimp only; rw [hdel_eq x]
    have hx1s : fX1s x = ((2 : ℝ) * h0) ^ (2 : ℕ) := by
      unfold fX1s h0; simp only [qrToQ_def]; norm_num
    have hf4 : f4 x = 4 := by
      unfold f4; simp only [qrToQ_def]; norm_num
    unfold fA1 fA2 fA3 yOfX delta234X deltaX; rw [hx1s, hf4]; ring

/-! ## 2. Lax Möbius Tag Predicate & Restricted-Domain L2+ Tree Soundness -/

/-- Decidable tag filter for wider-box `eulerTaum` trees:
slot 0 never uses tag 1 (`t0 ∈ {0,2}`), slots 1 & 2 only use tags `< 2` (`t1, t2 ∈ {0,1}`). -/
def sigLaxOk (sig : Nat) : Bool :=
  (sig % 4 != 1) && ((sig / 4) % 4 < 2) && ((sig / 16) % 4 < 2)

/-- Decidable check that every `eulerTaum` leaf/pin/concave node in `tree` satisfies `ok`.
When `skipDag0 = true`, `.disj 0 _` leaves (polynomial disjunct) are skipped. -/
def treeSigsOk (skipDag0 : Bool) (ok : Nat → Bool) : LpTreeL2Plus → Bool
  | .k2t tags _ => ok tags
  | .quad tags _ => ok tags
  | .dualChol tags _ _ => ok tags
  | .disj idx leaf => if skipDag0 && idx == 0 then true else treeSigsOk false ok leaf
  | .bisect _ _ l r => treeSigsOk skipDag0 ok l && treeSigsOk skipDag0 ok r
  | .monoPin _ _ tags _ c => ok tags && treeSigsOk skipDag0 ok c
  | .concaveSplit _ tags _ l r => ok tags && treeSigsOk skipDag0 ok l && treeSigsOk skipDag0 ok r
  | .symPrune _ _ => true
  | .guardPrune => true

/-- Lax analytic conditions on `(root, P)` justifying `t0 ≠ 1` and `t1, t2 < 2`. -/
structure LpDeltaCondLax (root : CBox6) (P : (Fin 6 → ℝ) → Prop) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → P x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → P x → 0 < deltaXY x
  shift_hi_0 : ∀ x, (tBox root).mem x → P x →
    -1 < -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
      (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹
  shift_lo_1 : ∀ x, (tBox root).mem x → P x →
    -(deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) *
      (x 1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1
  shift_lo_2 : ∀ x, (tBox root).mem x → P x →
    -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) *
      (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1

/-! ## 4. Reusable Box-Condition Helpers (`upsX`, `deltaX > c`, `LpDeltaCond`, `t_k` bounds) -/

theorem upsX_pos_of_tri {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < a + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
    unfold upsX; ring
  rw [hfac]
  have p0 : 0 < a + b + c := by linarith
  have p1 : 0 < a + b - c := by linarith
  have p2 : 0 < a - b + c := by linarith
  have p3 : 0 < -a + b + c := by linarith
  positivity

/-- 64-corner integer concavity check for `c < deltaX x1..x6` (`c * D^3 < deltaXZ`). -/
def allCornersDeltaXZ_gt (c D l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) : Bool :=
  let cD3 := c * D * D * D
  [false, true].all fun b1 =>
  [false, true].all fun b2 =>
  [false, true].all fun b3 =>
  [false, true].all fun b4 =>
  [false, true].all fun b5 =>
  [false, true].all fun b6 =>
    decide (cD3 < deltaXZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                          (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6))

private theorem all_bool_gt {p : Bool → Bool} (h : [false, true].all p = true) (b : Bool) : p b = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases b <;> [exact h.1; exact h.2]

private theorem quad_gt_of_endpoints {a b k u v t m : ℝ} (ha : a ≤ 0)
    (hut : u ≤ t) (htv : t ≤ v)
    (hu : m < a * u ^ 2 + b * u + k) (hv : m < a * v ^ 2 + b * v + k) :
    m < a * t ^ 2 + b * t + k := by
  rcases eq_or_lt_of_le (le_trans hut htv) with huv | huv
  · have htu : t = u := by linarith
    rw [htu]; exact hu
  · have hvu : 0 < v - u := sub_pos.mpr huv
    have hid : (v - u) * ((a * t ^ 2 + b * t + k) - m) =
        (v - t) * ((a * u ^ 2 + b * u + k) - m) + (t - u) * ((a * v ^ 2 + b * v + k) - m) +
        (-a) * (v - u) * ((t - u) * (v - t)) := by ring
    have hprod : 0 ≤ (t - u) * (v - t) := mul_nonneg (by linarith) (by linarith)
    have hconc : 0 ≤ (-a) * (v - u) * ((t - u) * (v - t)) :=
      mul_nonneg (mul_nonneg (by linarith) hvu.le) hprod
    have hlin : 0 < (v - t) * ((a * u ^ 2 + b * u + k) - m) + (t - u) * ((a * v ^ 2 + b * v + k) - m) := by
      rcases eq_or_lt_of_le hut with rfl | hlt
      · nlinarith
      · have h3 : 0 < (t - u) * ((a * v ^ 2 + b * v + k) - m) := mul_pos (sub_pos.mpr hlt) (by linarith)
        have h4 : 0 ≤ (v - t) * ((a * u ^ 2 + b * u + k) - m) := mul_nonneg (by linarith) (by linarith)
        linarith
    nlinarith

theorem deltaX_gt_of_allCorners (c D l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    (hD : 0 < D) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (hcor : allCornersDeltaXZ_gt c D l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : (l1 : ℝ) / D ≤ x1 ∧ x1 ≤ (h1 : ℝ) / D)
    (hx2 : (l2 : ℝ) / D ≤ x2 ∧ x2 ≤ (h2 : ℝ) / D)
    (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D)
    (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D)
    (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D)
    (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D) :
    (c : ℝ) < deltaX x1 x2 x3 x4 x5 x6 := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDR
  have hD3 : (0 : ℝ) < (D : ℝ) ^ 3 := by positivity
  have hcornR : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      (c : ℝ) < deltaX ((cond b1 h1 l1 : ℤ) / (D : ℝ)) ((cond b2 h2 l2 : ℤ) / (D : ℝ))
        ((cond b3 h3 l3 : ℤ) / (D : ℝ)) ((cond b4 h4 l4 : ℤ) / (D : ℝ))
        ((cond b5 h5 l5 : ℤ) / (D : ℝ)) ((cond b6 h6 l6 : ℤ) / (D : ℝ)) := by
    intro b1 b2 b3 b4 b5 b6
    unfold allCornersDeltaXZ_gt at hcor
    have hz := of_decide_eq_true (all_bool_gt (all_bool_gt (all_bool_gt (all_bool_gt (all_bool_gt (all_bool_gt hcor b1) b2) b3) b4) b5) b6)
    rw [deltaX_div_eq_deltaXZ _ _ _ _ _ _ (D : ℝ) hDne]
    rw [lt_div_iff₀ hD3]
    have hzr : (c * D * D * D : ℝ) < (deltaXZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
        (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℝ) := by exact_mod_cast hz
    linarith [show (c : ℝ) * (D : ℝ) ^ 3 = (c : ℝ) * D * D * D by ring]
  have hnn : ∀ {l : ℤ} {x : ℝ}, 0 ≤ l → (l : ℝ) / D ≤ x → 0 ≤ x := fun hl hx =>
    le_trans (div_nonneg (by exact_mod_cast hl) hDR.le) hx
  have hx1nn := hnn hl1 hx1.1; have hx2nn := hnn hl2 hx2.1; have hx3nn := hnn hl3 hx3.1
  have hx4nn := hnn hl4 hx4.1; have hx5nn := hnn hl5 hx5.1; have hx6nn := hnn hl6 hx6.1
  have step6 : ∀ {a1 a2 a3 a4 a5 : ℝ}, 0 ≤ a3 →
      (c : ℝ) < deltaX a1 a2 a3 a4 a5 ((l6 : ℝ) / D) →
      (c : ℝ) < deltaX a1 a2 a3 a4 a5 ((h6 : ℝ) / D) →
      (c : ℝ) < deltaX a1 a2 a3 a4 a5 x6 := fun {a1 a2 a3 a4 a5} ha3 hlo hhi => by
    have heq : ∀ s : ℝ, deltaX a1 a2 a3 a4 a5 s =
        (-a3) * s ^ 2 +
        (a3 * (a1 + a2 - a3 + a4 + a5) + a1 * a4 + a2 * a5 - a1 * a2 - a4 * a5) * s +
        (a1 * a4 * (-a1 + a2 + a3 - a4 + a5) + a2 * a5 * (a1 - a2 + a3 + a4 - a5) -
          a2 * a3 * a4 - a1 * a3 * a5) := fun s => by unfold deltaX; ring
    rw [heq x6]; rw [heq _] at hlo hhi
    exact quad_gt_of_endpoints (by linarith) hx6.1 hx6.2 hlo hhi
  have step5 : ∀ {a1 a2 a3 a4 a6 : ℝ}, 0 ≤ a2 →
      (c : ℝ) < deltaX a1 a2 a3 a4 ((l5 : ℝ) / D) a6 →
      (c : ℝ) < deltaX a1 a2 a3 a4 ((h5 : ℝ) / D) a6 →
      (c : ℝ) < deltaX a1 a2 a3 a4 x5 a6 := fun {a1 a2 a3 a4 a6} ha2 hlo hhi => by
    have heq : ∀ s : ℝ, deltaX a1 a2 a3 a4 s a6 =
        (-a2) * s ^ 2 +
        (a2 * (a1 - a2 + a3 + a4 + a6) + a1 * a4 + a3 * a6 - a1 * a3 - a4 * a6) * s +
        (a1 * a4 * (-a1 + a2 + a3 - a4 + a6) + a3 * a6 * (a1 + a2 - a3 + a4 - a6) -
          a2 * a3 * a4 - a1 * a2 * a6) := fun s => by unfold deltaX; ring
    rw [heq x5]; rw [heq _] at hlo hhi
    exact quad_gt_of_endpoints (by linarith) hx5.1 hx5.2 hlo hhi
  have step4 : ∀ {a1 a2 a3 a5 a6 : ℝ}, 0 ≤ a1 →
      (c : ℝ) < deltaX a1 a2 a3 ((l4 : ℝ) / D) a5 a6 →
      (c : ℝ) < deltaX a1 a2 a3 ((h4 : ℝ) / D) a5 a6 →
      (c : ℝ) < deltaX a1 a2 a3 x4 a5 a6 := fun {a1 a2 a3 a5 a6} ha1 hlo hhi => by
    have heq : ∀ s : ℝ, deltaX a1 a2 a3 s a5 a6 =
        (-a1) * s ^ 2 +
        (a1 * (-a1 + a2 + a3 + a5 + a6) + a2 * a5 + a3 * a6 - a2 * a3 - a5 * a6) * s +
        (a2 * a5 * (a1 - a2 + a3 - a5 + a6) + a3 * a6 * (a1 + a2 - a3 + a5 - a6) -
          a1 * a3 * a5 - a1 * a2 * a6) := fun s => by unfold deltaX; ring
    rw [heq x4]; rw [heq _] at hlo hhi
    exact quad_gt_of_endpoints (by linarith) hx4.1 hx4.2 hlo hhi
  have step3 : ∀ {a1 a2 a4 a5 a6 : ℝ}, 0 ≤ a6 →
      (c : ℝ) < deltaX a1 a2 ((l3 : ℝ) / D) a4 a5 a6 →
      (c : ℝ) < deltaX a1 a2 ((h3 : ℝ) / D) a4 a5 a6 →
      (c : ℝ) < deltaX a1 a2 x3 a4 a5 a6 := fun {a1 a2 a4 a5 a6} ha6 hlo hhi => by
    have heq : ∀ s : ℝ, deltaX a1 a2 s a4 a5 a6 =
        (-a6) * s ^ 2 +
        (a6 * (a1 + a2 + a4 + a5 - a6) + a1 * a4 + a2 * a5 - a2 * a4 - a1 * a5) * s +
        (a1 * a4 * (-a1 + a2 - a4 + a5 + a6) + a2 * a5 * (a1 - a2 + a4 - a5 + a6) -
          a1 * a2 * a6 - a4 * a5 * a6) := fun s => by unfold deltaX; ring
    rw [heq x3]; rw [heq _] at hlo hhi
    exact quad_gt_of_endpoints (by linarith) hx3.1 hx3.2 hlo hhi
  have step2 : ∀ {a1 a3 a4 a5 a6 : ℝ}, 0 ≤ a5 →
      (c : ℝ) < deltaX a1 ((l2 : ℝ) / D) a3 a4 a5 a6 →
      (c : ℝ) < deltaX a1 ((h2 : ℝ) / D) a3 a4 a5 a6 →
      (c : ℝ) < deltaX a1 x2 a3 a4 a5 a6 := fun {a1 a3 a4 a5 a6} ha5 hlo hhi => by
    have heq : ∀ s : ℝ, deltaX a1 s a3 a4 a5 a6 =
        (-a5) * s ^ 2 +
        (a5 * (a1 + a3 + a4 - a5 + a6) + a1 * a4 + a3 * a6 - a3 * a4 - a1 * a6) * s +
        (a1 * a4 * (-a1 + a3 - a4 + a5 + a6) + a3 * a6 * (a1 - a3 + a4 + a5 - a6) -
          a1 * a3 * a5 - a4 * a5 * a6) := fun s => by unfold deltaX; ring
    rw [heq x2]; rw [heq _] at hlo hhi
    exact quad_gt_of_endpoints (by linarith) hx2.1 hx2.2 hlo hhi
  have step1 : ∀ {a2 a3 a4 a5 a6 : ℝ}, 0 ≤ a4 →
      (c : ℝ) < deltaX ((l1 : ℝ) / D) a2 a3 a4 a5 a6 →
      (c : ℝ) < deltaX ((h1 : ℝ) / D) a2 a3 a4 a5 a6 →
      (c : ℝ) < deltaX x1 a2 a3 a4 a5 a6 := fun {a2 a3 a4 a5 a6} ha4 hlo hhi => by
    have heq : ∀ s : ℝ, deltaX s a2 a3 a4 a5 a6 =
        (-a4) * s ^ 2 +
        (a4 * (a2 + a3 - a4 + a5 + a6) + a2 * a5 + a3 * a6 - a3 * a5 - a2 * a6) * s +
        (a2 * a5 * (-a2 + a3 + a4 - a5 + a6) + a3 * a6 * (a2 - a3 + a4 + a5 - a6) -
          a2 * a3 * a4 - a4 * a5 * a6) := fun s => by unfold deltaX; ring
    rw [heq x1]; rw [heq _] at hlo hhi
    exact quad_gt_of_endpoints (by linarith) hx1.1 hx1.2 hlo hhi
  have s6 : ∀ b1 b2 b3 b4 b5 : Bool,
      (c : ℝ) < deltaX ((cond b1 h1 l1 : ℤ) / D) ((cond b2 h2 l2 : ℤ) / D) ((cond b3 h3 l3 : ℤ) / D)
        ((cond b4 h4 l4 : ℤ) / D) ((cond b5 h5 l5 : ℤ) / D) x6 := fun b1 b2 b3 b4 b5 =>
    step6 (by cases b3 <;> simp only [cond] <;> [exact div_nonneg (by exact_mod_cast hl3) hDR.le; exact le_trans hx3nn hx3.2])
      (by simpa [cond] using hcornR b1 b2 b3 b4 b5 false) (by simpa [cond] using hcornR b1 b2 b3 b4 b5 true)
  have s5 : ∀ b1 b2 b3 b4 : Bool,
      (c : ℝ) < deltaX ((cond b1 h1 l1 : ℤ) / D) ((cond b2 h2 l2 : ℤ) / D) ((cond b3 h3 l3 : ℤ) / D)
        ((cond b4 h4 l4 : ℤ) / D) x5 x6 := fun b1 b2 b3 b4 =>
    step5 (by cases b2 <;> simp only [cond] <;> [exact div_nonneg (by exact_mod_cast hl2) hDR.le; exact le_trans hx2nn hx2.2])
      (by simpa [cond] using s6 b1 b2 b3 b4 false) (by simpa [cond] using s6 b1 b2 b3 b4 true)
  have s4 : ∀ b1 b2 b3 : Bool,
      (c : ℝ) < deltaX ((cond b1 h1 l1 : ℤ) / D) ((cond b2 h2 l2 : ℤ) / D) ((cond b3 h3 l3 : ℤ) / D)
        x4 x5 x6 := fun b1 b2 b3 =>
    step4 (by cases b1 <;> simp only [cond] <;> [exact div_nonneg (by exact_mod_cast hl1) hDR.le; exact le_trans hx1nn hx1.2])
      (by simpa [cond] using s5 b1 b2 b3 false) (by simpa [cond] using s5 b1 b2 b3 true)
  have s3 : ∀ b1 b2 : Bool,
      (c : ℝ) < deltaX ((cond b1 h1 l1 : ℤ) / D) ((cond b2 h2 l2 : ℤ) / D) x3 x4 x5 x6 := fun b1 b2 =>
    step3 hx6nn (by simpa [cond] using s4 b1 b2 false) (by simpa [cond] using s4 b1 b2 true)
  have s2 : ∀ b1 : Bool,
      (c : ℝ) < deltaX ((cond b1 h1 l1 : ℤ) / D) x2 x3 x4 x5 x6 := fun b1 =>
    step2 hx5nn (by simpa [cond] using s3 b1 false) (by simpa [cond] using s3 b1 true)
  exact step1 hx4nn (by simpa [cond] using s2 false) (by simpa [cond] using s2 true)

/-- `-1 < -d4 / (2*y*sqrt(d))` whenever `d4 < 2*y*sqrt(d)` (e.g. `d4 ≤ 0`, or `d4^2 < 4*y^2*d`). -/
theorem neg_one_lt_t_of_d4_lt {y d d4 : ℝ} (hy : 0 < y) (hd : 0 < d)
    (h : d4 < y * (Real.sqrt d * 2)) :
    -1 < -d4 * (y * (Real.sqrt d * 2))⁻¹ := by
  have hden : 0 < y * (Real.sqrt d * 2) := by have := Real.sqrt_pos.mpr hd; positivity
  have hinv : 0 < (y * (Real.sqrt d * 2))⁻¹ := inv_pos.mpr hden
  have hmul : y * (Real.sqrt d * 2) * (y * (Real.sqrt d * 2))⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hden)
  nlinarith

/-- `-d4 / (2*y*sqrt(d)) < 1` whenever `-d4 < 2*y*sqrt(d)` (e.g. `0 ≤ d4`, or `d4^2 < 4*y^2*d`). -/
theorem t_lt_one_of_d4_gt_neg {y d d4 : ℝ} (hy : 0 < y) (hd : 0 < d)
    (h : -(y * (Real.sqrt d * 2)) < d4) :
    -d4 * (y * (Real.sqrt d * 2))⁻¹ < 1 := by
  have hden : 0 < y * (Real.sqrt d * 2) := by have := Real.sqrt_pos.mpr hd; positivity
  have hinv : 0 < (y * (Real.sqrt d * 2))⁻¹ := inv_pos.mpr hden
  have hmul : y * (Real.sqrt d * 2) * (y * (Real.sqrt d * 2))⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hden)
  nlinarith

/-- Universal `[2, 2.52]^6` bound: `0 < deltaY` and `|t_k| < 1` for all `k = 0,1,2`. -/
theorem deltaY_pos_of_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    120 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  simpa using deltaX_gt_of_allCorners 120 10000
    40000 63504 40000 63504 40000 63504 40000 63504 40000 63504 40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := y4 * y4) (x5 := y5 * y5) (x6 := y6 * y6)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩

theorem abs_t_lt_one_of_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    -1 < -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        (y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) * 2))⁻¹ ∧
    -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        (y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) * 2))⁻¹ < 1 := by
  have hd : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    have h120 := deltaY_pos_of_252 h1 h2 h3 h4 h5 h6; unfold deltaY at h120; linarith
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 : 4 ≤ x1 ∧ x1 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : 4 ≤ x2 ∧ x2 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : 4 ≤ x3 ∧ x3 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : 4 ≤ x4 ∧ x4 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : 4 ≤ x5 ∧ x5 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : 4 ≤ x6 ∧ x6 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  set u1 := upsX x1 x2 x6; set u2 := upsX x1 x3 x5; set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  have hu1_eq : u1 = 2 * x1 * (x2 + x6) - x1 * x1 - (x2 - x6) * (x2 - x6) := by unfold u1 upsX; ring
  have hu2_eq : u2 = 2 * x1 * (x3 + x5) - x1 * x1 - (x3 - x5) * (x3 - x5) := by unfold u2 upsX; ring
  have hsq26 : (x2 - x6) * (x2 - x6) ≤ (23504 / 10000 : ℝ) * ((x2 - 4) + (x6 - 4)) := by
    have h1a : -(23504 / 10000 : ℝ) ≤ x2 - x6 := by linarith
    have h1b : x2 - x6 ≤ 23504 / 10000 := by linarith
    have h2a : x2 - x6 ≤ (x2 - 4) + (x6 - 4) := by linarith
    have h2b : -(x2 - x6) ≤ (x2 - 4) + (x6 - 4) := by linarith
    by_cases h : 0 ≤ x2 - x6 <;> nlinarith only [h, h1a, h1b, h2a, h2b]
  have hsq35 : (x3 - x5) * (x3 - x5) ≤ (23504 / 10000 : ℝ) * ((x3 - 4) + (x5 - 4)) := by
    have h1a : -(23504 / 10000 : ℝ) ≤ x3 - x5 := by linarith
    have h1b : x3 - x5 ≤ 23504 / 10000 := by linarith
    have h2a : x3 - x5 ≤ (x3 - 4) + (x5 - 4) := by linarith
    have h2b : -(x3 - x5) ≤ (x3 - 4) + (x5 - 4) := by linarith
    by_cases h : 0 ≤ x3 - x5 <;> nlinarith only [h, h1a, h1b, h2a, h2b]
  have hu1_lo : 16 * x1 - x1 * x1 ≤ u1 := by nlinarith only [hu1_eq, hsq26, hx1.1, hx2.1, hx6.1]
  have hu2_lo : 16 * x1 - x1 * x1 ≤ u2 := by nlinarith only [hu2_eq, hsq35, hx1.1, hx3.1, hx5.1]
  have hu1_hi : u1 ≤ (254016 / 10000 : ℝ) * x1 - x1 * x1 := by nlinarith only [hu1_eq, sq_nonneg (x2 - x6), hx1.1, hx2.2, hx6.2]
  have hu2_hi : u2 ≤ (254016 / 10000 : ℝ) * x1 - x1 * x1 := by nlinarith only [hu2_eq, sq_nonneg (x3 - x5), hx1.1, hx3.2, hx5.2]
  have hdiff_lt1 : 3 * (u1 - u2) < u1 + u2 := by
    have hq : (0 : ℝ) < x1 * (65984 / 10000 - x1) := mul_pos (by linarith) (by linarith)
    linarith [hu1_hi, hu2_lo, show (32 - 254016 / 10000 : ℝ) * x1 - x1 * x1 = x1 * (65984 / 10000 - x1) by ring]
  have hdiff_lt2 : 3 * (u2 - u1) < u1 + u2 := by
    have hq : (0 : ℝ) < x1 * (65984 / 10000 - x1) := mul_pos (by linarith) (by linarith)
    linarith [hu2_hi, hu1_lo, show (32 - 254016 / 10000 : ℝ) * x1 - x1 * x1 = x1 * (65984 / 10000 - x1) by ring]
  have hdiff_sq : 9 * (u1 - u2) ^ 2 < (u1 + u2) ^ 2 := by nlinarith only [hdiff_lt1, hdiff_lt2]
  have hd4_ub : 3 * d4 < u1 + u2 := by
    set s26 : ℝ := (63504 / 10000 - x2) + (63504 / 10000 - x6)
    set s35 : ℝ := (63504 / 10000 - x3) + (63504 / 10000 - x5)
    set a : ℝ := |x2 - x6|; set b : ℝ := |x3 - x5|
    have ha_nn : 0 ≤ a := abs_nonneg _; have hb_nn : 0 ≤ b := abs_nonneg _
    have ha_le : a ≤ 23504 / 10000 := abs_le.mpr ⟨by linarith only [hx2.1, hx6.2], by linarith only [hx2.2, hx6.1]⟩
    have hb_le : b ≤ 23504 / 10000 := abs_le.mpr ⟨by linarith only [hx3.1, hx5.2], by linarith only [hx3.2, hx5.1]⟩
    have ha_s : a ≤ s26 := abs_le.mpr ⟨by dsimp only [s26]; linarith only [hx2.1, hx2.2, hx6.1, hx6.2], by dsimp only [s26]; linarith only [hx2.1, hx2.2, hx6.1, hx6.2]⟩
    have hb_s : b ≤ s35 := abs_le.mpr ⟨by dsimp only [s35]; linarith only [hx3.1, hx3.2, hx5.1, hx5.2], by dsimp only [s35]; linarith only [hx3.1, hx3.2, hx5.1, hx5.2]⟩
    have ha_sq : (x2 - x6) * (x2 - x6) ≤ (23504 / 10000 : ℝ) * a := by
      have haa : (x2 - x6) * (x2 - x6) = a * a := by rw [show a = |x2 - x6| from rfl, ← sq, ← sq, sq_abs]
      rw [haa]; exact mul_le_mul_of_nonneg_right ha_le ha_nn
    have hb_sq : (x3 - x5) * (x3 - x5) ≤ (23504 / 10000 : ℝ) * b := by
      have hbb : (x3 - x5) * (x3 - x5) = b * b := by rw [show b = |x3 - x5| from rfl, ← sq, ← sq, sq_abs]
      rw [hbb]; exact mul_le_mul_of_nonneg_right hb_le hb_nn
    have hcross : 3 * (x5 - x3) * (x2 - x6) ≤ (3 / 2 : ℝ) * ((x3 - x5) * (x3 - x5) + (x2 - x6) * (x2 - x6)) := by
      nlinarith only [sq_nonneg ((x5 - x3) - (x2 - x6))]
    have hid3 : u1 + u2 - 3 * d4 =
        6 * x1 * x4 + x1 * x1 - x1 * (254016 / 10000 - (s26 + s35)) -
          ((x2 - x6) * (x2 - x6) + (x3 - x5) * (x3 - x5) + 3 * (x5 - x3) * (x2 - x6)) := by
      unfold u1 u2 d4 upsX deltaX4 s26 s35; ring
    have hquad_x1 : (103936 / 10000 : ℝ) ≤ 6 * x1 * x4 + x1 * x1 - (254016 / 10000 : ℝ) * x1 := by
      have h14 : (24 : ℝ) * x1 ≤ 6 * x1 * x4 := by
        have : (0 : ℝ) ≤ 6 * x1 * (x4 - 4) := mul_nonneg (by linarith [hx1.1]) (by linarith [hx4.1])
        linarith
      have hsq : (0 : ℝ) ≤ (x1 - 4) * (x1 - 4) := mul_self_nonneg _
      nlinarith only [h14, hsq, hx1.1]
    have hxs : 4 * (s26 + s35) ≤ x1 * (s26 + s35) := by
      have hsnn : 0 ≤ s26 + s35 := by linarith
      exact mul_le_mul_of_nonneg_right hx1.1 hsnn
    linarith
  have hd4_eq : d4 = (x5 - x3) * (x2 - x6) + x1 * (x2 + x3 + x5 + x6 - x1 - 2 * x4) := by
    unfold d4 deltaX4; ring
  have hd4_lb : -25 < d4 := by
    have hcr : -(23504 / 10000 : ℝ) * (23504 / 10000) ≤ (x5 - x3) * (x2 - x6) := by
      have h1a : -(23504 / 10000 : ℝ) ≤ x5 - x3 := by linarith
      have h1b : x5 - x3 ≤ 23504 / 10000 := by linarith
      have h2a : -(23504 / 10000 : ℝ) ≤ x2 - x6 := by linarith
      have h2b : x2 - x6 ≤ 23504 / 10000 := by linarith
      by_cases h : 0 ≤ x5 - x3 <;> nlinarith only [h, h1a, h1b, h2a, h2b]
    nlinarith only [hd4_eq, hcr, hx1.1, hx1.2, hx2.1, hx3.1, hx4.2, hx5.1, hx6.1]
  have hd4_lb2 : -(u1 + u2) < 3 * d4 := by nlinarith only [hu1_lo, hu2_lo, hx1.1, hx1.2, hd4_lb]
  have hd4_sq : 9 * d4 ^ 2 < (u1 + u2) ^ 2 := by nlinarith only [hd4_ub, hd4_lb2]
  have hu12_gt : 2 * d4 ^ 2 < u1 * u2 := by nlinarith only [hdiff_sq, hd4_sq]
  have hid : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + d4 ^ 2 = u1 * u2 := by
    unfold u1 u2 d4 upsX deltaX deltaX4; ring
  have hsq_lt : d4 ^ 2 < (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2 := by
    have hsqrt_sq : Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) ^ 2 = deltaX x1 x2 x3 x4 x5 x6 :=
      Real.sq_sqrt (le_of_lt hd)
    have hrhs : (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2 = 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
      calc (y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2)) ^ 2
          = 4 * (y1 * y1) * Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) ^ 2 := by ring
        _ = 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by rw [hsqrt_sq]
    linarith
  have hden_pos : 0 < y1 * (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * 2) := by
    have hy1_pos : 0 < y1 := by linarith
    have : 0 < Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) := Real.sqrt_pos.mpr hd
    positivity
  exact ⟨neg_one_lt_t_of_d4_lt (by linarith) hd (by nlinarith only [hsq_lt, hden_pos]),
         t_lt_one_of_d4_gt_neg (by linarith) hd (by nlinarith only [hsq_lt, hden_pos])⟩

theorem lpDeltaCond_of_sub252 {root : CBox6}
    (hsub : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25) :
    LpDeltaCond root := by
  refine ⟨fun x hx i => by linarith [(hsub x hx i).1], fun x hx => ?_, fun x hx k hk => ?_, fun x hx k hk => ?_⟩
  · have h120 := deltaY_pos_of_252 (hsub x hx 0) (hsub x hx 1) (hsub x hx 2) (hsub x hx 3) (hsub x hx 4) (hsub x hx 5)
    unfold deltaY at h120; unfold deltaXY; linarith
  · have hb := hsub x hx
    match k with
    | 0 => simpa [cycPerm, deltaXY] using (abs_t_lt_one_of_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5)).2
    | 1 =>
      have hd1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = deltaXY x := by
        unfold deltaXY deltaX; ring
      simpa [cycPerm, hd1] using (abs_t_lt_one_of_252 (hb 1) (hb 2) (hb 0) (hb 4) (hb 5) (hb 3)).2
    | 2 =>
      have hd2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = deltaXY x := by
        unfold deltaXY deltaX; ring
      simpa [cycPerm, hd2] using (abs_t_lt_one_of_252 (hb 2) (hb 0) (hb 1) (hb 5) (hb 3) (hb 4)).2
    | _ + 3 => omega
  · have hb := hsub x hx
    match k with
    | 0 => simpa [cycPerm, deltaXY] using (abs_t_lt_one_of_252 (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5)).1
    | 1 =>
      have hd1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = deltaXY x := by
        unfold deltaXY deltaX; ring
      simpa [cycPerm, hd1] using (abs_t_lt_one_of_252 (hb 1) (hb 2) (hb 0) (hb 4) (hb 5) (hb 3)).1
    | 2 =>
      have hd2 : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = deltaXY x := by
        unfold deltaXY deltaX; ring
      simpa [cycPerm, hd2] using (abs_t_lt_one_of_252 (hb 2) (hb 0) (hb 1) (hb 5) (hb 3) (hb 4)).1
    | _ + 3 => omega

theorem twoEulerAY_pos_of_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  unfold twoEulerAY
  have h12 : 4 ≤ y1 * y2 := by nlinarith
  have h123 : 8 ≤ y1 * (y2 * y3) := by nlinarith
  have ha1 : 1 ≤ y2 * y2 + y3 * y3 - y4 * y4 := by nlinarith
  have ha2 : 1 ≤ y1 * y1 + y3 * y3 - y5 * y5 := by nlinarith
  have ha3 : 1 ≤ y1 * y1 + y2 * y2 - y6 * y6 := by nlinarith
  nlinarith

end Kepler.Nli.Tier1Diet.LpDisjExtSound
