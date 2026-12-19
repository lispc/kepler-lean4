/-
Kepler.Nli.LpCompact.W1.CosElimFastSound — Soundness Bridge for `CosElimFast`.

Proves:
- `negSinPoly5_bound`: `|-sin t - negSinPoly5 t| ≤ |t|^7 / 5040`
- `negSinPoly7_bound`: `|-sin t - negSinPoly7 t| ≤ |t|^9 / 362880`
- `dihY_gt_of_cosElimSymFast`: `L < dihY y1 y2 y3 y4 y5 y6` from `mkCosElimSymFastAdapter`

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Certs.LpCompact.W1.CosElimFast
public import Kepler.Nli.Engines.LpCompact.BridgesEulerCos
public import Kepler.Nli.Engines.LpCompact.FlatCoreSound

@[expose] public section

namespace Kepler.Nli.LpCompact.W1

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY vec6 mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

noncomputable def negSinPoly5 (t : ℝ) : ℝ :=
  t * (-1 + t * t * ((1 / 6 : ℝ) + t * t * (-(1 / 120 : ℝ))))

noncomputable def negSinPoly7 (t : ℝ) : ℝ :=
  t * (-1 + t * t * ((1 / 6 : ℝ) + t * t * (-(1 / 120 : ℝ) + t * t * (1 / 5040 : ℝ))))

private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ s : ℝ, HasDerivAt f (f' s) s) (hpos : ∀ s : ℝ, 0 ≤ s → 0 ≤ f' s) :
    ∀ s : ℝ, 0 ≤ s → 0 ≤ f s := fun s hs => by
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t).deriv]; exact hpos t (le_of_lt (by simpa [interior_Ici] using ht)))
  exact le_trans hf0 (hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs)

theorem negSinPoly5_and_7_bound (t : ℝ) :
    |-Real.sin t - negSinPoly5 t| ≤ |t| ^ 7 / 5040 ∧
    |-Real.sin t - negSinPoly7 t| ≤ |t| ^ 9 / 362880 := by
  have h1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - Real.cos s := fun s _ => by linarith [Real.cos_le_one s]
  have h2 : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - Real.sin s :=
    nonneg_of_deriv_nonneg (by norm_num) (fun s => by
      exact ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h1
  have h3 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2) :=
    nonneg_of_deriv_nonneg (by norm_num) (fun s => by
      exact ((Real.hasDerivAt_cos s).sub ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring)) h2
  have h4 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6) :=
    nonneg_of_deriv_nonneg (by norm_num) (fun s => by
      exact ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring)) h3
  have h5 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s :=
    nonneg_of_deriv_nonneg (by norm_num) (fun s => by
      exact ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h4
  have h5s : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s :=
    nonneg_of_deriv_nonneg (by norm_num) (fun s => by
      exact ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h5
  have h6 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) :=
    nonneg_of_deriv_nonneg (by norm_num) (fun s => by
      exact ((Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s (1 : ℝ)).sub
        ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
        ((hasDerivAt_pow 6 s).div_const 720))).congr_deriv (by ring)) h5s
  have h7 : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040) :=
    nonneg_of_deriv_nonneg (by norm_num) (fun s => by
      exact ((Real.hasDerivAt_sin s).sub ((((hasDerivAt_id s).sub
        ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
        ((hasDerivAt_pow 7 s).div_const 5040))).congr_deriv (by ring)) h6
  have h8 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) - Real.cos s :=
    nonneg_of_deriv_nonneg (by norm_num) (fun s => by
      exact ((((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)).add
        ((hasDerivAt_pow 8 s).div_const 40320)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)) h7
  have h9 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880) - Real.sin s :=
    nonneg_of_deriv_nonneg (by norm_num) (fun s => by
      exact ((((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040)).add
        ((hasDerivAt_pow 9 s).div_const 362880)).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)) h8
  have hp5 : ∀ s : ℝ, 0 ≤ s → |-Real.sin s - negSinPoly5 s| ≤ s ^ 7 / 5040 := fun s hs => by
    have ha := h5s s hs; have hb := h7 s hs
    have heq : negSinPoly5 s = -(s - s ^ 3 / 6 + s ^ 5 / 120) := by unfold negSinPoly5; ring
    rw [heq, abs_le]; have hnn : (0 : ℝ) ≤ s ^ 7 / 5040 := by positivity
    constructor <;> linarith
  have hp7 : ∀ s : ℝ, 0 ≤ s → |-Real.sin s - negSinPoly7 s| ≤ s ^ 9 / 362880 := fun s hs => by
    have ha := h7 s hs; have hb := h9 s hs
    have heq : negSinPoly7 s = -(s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040) := by unfold negSinPoly7; ring
    rw [heq, abs_le]; have hnn : (0 : ℝ) ≤ s ^ 9 / 362880 := by positivity
    constructor <;> linarith
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]; exact ⟨hp5 t ht, hp7 t ht⟩
  · have hnt : 0 ≤ -t := by linarith
    rw [abs_of_neg (lt_of_not_ge ht)]
    have hodd5 : -Real.sin (-t) - negSinPoly5 (-t) = -(-Real.sin t - negSinPoly5 t) := by
      rw [Real.sin_neg]; unfold negSinPoly5; ring
    have hodd7 : -Real.sin (-t) - negSinPoly7 (-t) = -(-Real.sin t - negSinPoly7 t) := by
      rw [Real.sin_neg]; unfold negSinPoly7; ring
    have a5 := hp5 (-t) hnt; rw [hodd5, abs_neg] at a5
    have a7 := hp7 (-t) hnt; rw [hodd7, abs_neg] at a7
    exact ⟨a5, a7⟩

noncomputable def cosElimSymFastTarget (deg5 : Bool) (Lc0 c1 cW rem : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let t := Lc0 + c1 * x 0 + cW * (x 1 + x 2 + x 4 + x 5) + x 3 - Real.pi / 2
  let p := if deg5 then negSinPoly5 t else negSinPoly7 t
  (p - rem) * (Real.sqrt (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) *
    Real.sqrt (upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))) -
    deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)

theorem mkCosElimSymFastAdapter_sound (deg5 : Bool) (Lc0 c1 cW remQ : OxI.QR) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkCosElimSymFastAdapter deg5 Lc0 c1 cW remQ tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkCosElimSymFastAdapter deg5 Lc0 c1 cW remQ tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkCosElimSymFastAdapter deg5 Lc0 c1 cW remQ tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x →
          ff x = cosElimSymFastTarget deg5 (qrToQ Lc0 : ℝ) (qrToQ c1 : ℝ) (qrToQ cW : ℝ) (qrToQ remQ : ℝ) x) := by
  have hbuild : ∀ u0 u1 u2 u3 v0 v1 v2 v3 : OxI.QR,
      let out := mkCosElimSym7Nodes deg5 Lc0 c1 cW remQ u0 u1 u2 u3 v0 v1 v2 v3
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
        ∀ x, ff x = cosElimSymFastTarget deg5 (qrToQ Lc0 : ℝ) (qrToQ c1 : ℝ) (qrToQ cW : ℝ) (qrToQ remQ : ℝ) x := by
    intro u0 u1 u2 u3 v0 v1 v2 v3
    have hvoc : ∀ nd ∈ mkCosElimSym7Nodes deg5 Lc0 c1 cW remQ u0 u1 u2 u3 v0 v1 v2 v3, nd.op ≤ 7 ∨ nd.op = 11 := by
      have hop : ∀ nd : OxI.NNode 6, nd ∈ [mk2 4 35 35, mkc ⟨1, 5039⟩, mk2 4 36 37, mkc ⟨-1, 119⟩, mk2 2 39 38,
          mk2 4 36 40, mkc ⟨1, 5⟩, mk2 2 42 41, mk2 4 36 43, mkc ⟨-1, 0⟩,
          mk2 2 45 44, mk2 4 35 46, mkc remQ, mk2 3 47 48] → nd.op ≤ 7 ∨ nd.op = 11 := by
        intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
      have hop5 : ∀ nd : OxI.NNode 6, nd ∈ [mk2 4 35 35, mkc ⟨-1, 119⟩, mk2 4 36 37, mkc ⟨1, 5⟩, mk2 2 39 38,
          mk2 4 36 40, mkc ⟨-1, 0⟩, mk2 2 42 41, mk2 4 35 43, mkc remQ, mk2 3 44 45] → nd.op ≤ 7 ∨ nd.op = 11 := by
        intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
      have hopPre : ∀ nd : OxI.NNode 6, nd ∈ lpPreludeNodes → nd.op ≤ 7 ∨ nd.op = 11 := by
        intro nd h; unfold lpPreludeNodes at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [mk2, mkc, mk7]
      have hopUps : ∀ a b c o (nd : OxI.NNode 6), nd ∈ upsBlock a b c o → nd.op ≤ 7 ∨ nd.op = 11 := by
        intro a b c o nd h; unfold upsBlock at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]
      have hopD4 : ∀ a b c d e f s o (nd : OxI.NNode 6), nd ∈ d4Block a b c d e f s o → nd.op ≤ 7 ∨ nd.op = 11 := by
        intro a b c d e f s o nd h; unfold d4Block at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]
      intro nd hnd
      unfold mkCosElimSym7Nodes at hnd
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with (((((((h|h)|h)|h)|h)|h)|h)|h)|h
      · exact hopPre nd h
      · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
      · cases deg5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact hop nd h
        · exact hop5 nd h
      · exact hopUps _ _ _ _ nd h
      · exact hopUps _ _ _ _ nd h
      · rcases h with rfl|rfl|rfl <;> simp [mk2, mks]
      · rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [mk2]
      · exact hopD4 _ _ _ _ _ _ _ _ nd h
      · rcases h with rfl|rfl <;> simp [mk2]
    refine ⟨hvoc, ?_⟩
    obtain ⟨acc0, hf0, hlen0, hinv0⟩ := fold_lpPreludeNodes
    -- bT (indices 24..35)
    obtain ⟨n24, h24⟩ := opaque_fn (fun _ => (qrToQ Lc0 : ℝ))
    obtain ⟨n25, h25⟩ := opaque_fn (fun x => n24 x - Real.pi / 2)
    obtain ⟨n26, h26⟩ := opaque_fn (fun x => n25 x + x 3)
    obtain ⟨n27, h27⟩ := opaque_fn (fun _ => (qrToQ c1 : ℝ))
    obtain ⟨n28, h28⟩ := opaque_fn (fun x => x 0 * n27 x)
    obtain ⟨n29, h29⟩ := opaque_fn (fun x => n26 x + n28 x)
    obtain ⟨n30, h30⟩ := opaque_fn (fun x => x 1 + x 2)
    obtain ⟨n31, h31⟩ := opaque_fn (fun x => x 4 + x 5)
    obtain ⟨n32, h32⟩ := opaque_fn (fun x => n30 x + n31 x)
    obtain ⟨n33, h33⟩ := opaque_fn (fun _ => (qrToQ cW : ℝ))
    obtain ⟨n34, h34⟩ := opaque_fn (fun x => n32 x * n33 x)
    obtain ⟨n35, h35⟩ := opaque_fn (fun x => n29 x + n34 x)
    set mT : List ((Fin 6 → ℝ) → ℝ) := [n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24]
    have hfT : FoldI evalLpFunI
        [mkc Lc0, mk2 3 24 17, mk2 2 25 3, mkc c1, mk2 4 0 27, mk2 2 26 28,
         mk2 2 1 2, mk2 2 4 5, mk2 2 30 31, mkc cW, mk2 4 32 33, mk2 2 29 34] acc0 =
        some (mT ++ acc0) := by
      have hgi : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (i : Nat), i < 24 → idxGetG (m ++ acc0) i = idxGetG acc0 i :=
        fun m i hi => idxGetG_append m acc0 i (by rw [hlen0]; exact hi)
      refine fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_
        (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ rfl)))))))))))
      · simp only [evalLpFunI, evalLpFun, mkc]; rw [h24]
      · simp only [evalLpFunI, evalLpFun, mk2, idxGetG_cons_old n24 acc0 17 (by omega), hinv0.hPi2]
        rw [show idxGetG (n24 :: acc0) 24 = some n24 from by simp [idxGetG, nthOptG, hlen0], h25]
      · simp only [evalLpFunI, evalLpFun, mk2, idxGetG_cons_old n25 (n24 :: acc0) 3 (by simp [hlen0]),
          idxGetG_cons_old n24 acc0 3 (by omega), hinv0.hy ⟨3, by decide⟩]
        rw [show idxGetG (n25 :: n24 :: acc0) 25 = some n25 from by simp [idxGetG, nthOptG, hlen0], h26]; rfl
      · simp only [evalLpFunI, evalLpFun, mkc]; rw [h27]
      · simp only [evalLpFunI, evalLpFun, mk2]
        rw [show (n27 :: n26 :: n25 :: n24 :: acc0) = [n27, n26, n25, n24] ++ acc0 from rfl,
          hgi _ 0 (by omega), hinv0.hy ⟨0, by decide⟩,
          show idxGetG ([n27, n26, n25, n24] ++ acc0) 27 = some n27 from by simp [idxGetG, nthOptG, hlen0], h28]; rfl
      · simp only [evalLpFunI, evalLpFun, mk2]
        rw [show idxGetG (n28 :: n27 :: n26 :: n25 :: n24 :: acc0) 26 = some n26 from by simp [idxGetG, nthOptG, hlen0],
          show idxGetG (n28 :: n27 :: n26 :: n25 :: n24 :: acc0) 28 = some n28 from by simp [idxGetG, nthOptG, hlen0], h29]
      · simp only [evalLpFunI, evalLpFun, mk2]
        rw [show (n29 :: n28 :: n27 :: n26 :: n25 :: n24 :: acc0) = [n29, n28, n27, n26, n25, n24] ++ acc0 from rfl,
          hgi _ 1 (by omega), hinv0.hy ⟨1, by decide⟩, hgi _ 2 (by omega), hinv0.hy ⟨2, by decide⟩, h30]; rfl
      · simp only [evalLpFunI, evalLpFun, mk2]
        rw [show (n30 :: n29 :: n28 :: n27 :: n26 :: n25 :: n24 :: acc0) = [n30, n29, n28, n27, n26, n25, n24] ++ acc0 from rfl,
          hgi _ 4 (by omega), hinv0.hy ⟨4, by decide⟩, hgi _ 5 (by omega), hinv0.hy ⟨5, by decide⟩, h31]; rfl
      · simp only [evalLpFunI, evalLpFun, mk2]
        rw [show idxGetG (n31 :: n30 :: n29 :: n28 :: n27 :: n26 :: n25 :: n24 :: acc0) 30 = some n30 from by simp [idxGetG, nthOptG, hlen0],
          show idxGetG (n31 :: n30 :: n29 :: n28 :: n27 :: n26 :: n25 :: n24 :: acc0) 31 = some n31 from by simp [idxGetG, nthOptG, hlen0], h32]
      · simp only [evalLpFunI, evalLpFun, mkc]; rw [h33]
      · simp only [evalLpFunI, evalLpFun, mk2]
        rw [show idxGetG (n33 :: n32 :: n31 :: n30 :: n29 :: n28 :: n27 :: n26 :: n25 :: n24 :: acc0) 32 = some n32 from by simp [idxGetG, nthOptG, hlen0],
          show idxGetG (n33 :: n32 :: n31 :: n30 :: n29 :: n28 :: n27 :: n26 :: n25 :: n24 :: acc0) 33 = some n33 from by simp [idxGetG, nthOptG, hlen0], h34]
      · simp only [evalLpFunI, evalLpFun, mk2]
        rw [show idxGetG (n34 :: n33 :: n32 :: n31 :: n30 :: n29 :: n28 :: n27 :: n26 :: n25 :: n24 :: acc0) 29 = some n29 from by simp [idxGetG, nthOptG, hlen0],
          show idxGetG (n34 :: n33 :: n32 :: n31 :: n30 :: n29 :: n28 :: n27 :: n26 :: n25 :: n24 :: acc0) 34 = some n34 from by simp [idxGetG, nthOptG, hlen0], h35]
    set accT := mT ++ acc0
    have hlenT : accT.length = 36 := by simp [accT, mT, hlen0]
    have hinvT : LpPreludeInv accT := hinv0.append mT
    have hg35 : idxGetG accT 35 = some n35 := by
      rw [show 35 = acc0.length + [n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24].length from by rw [hlen0]; rfl]
      exact get_head_lp n35 _ acc0
    have hn35_eq : ∀ x, n35 x = (qrToQ Lc0 : ℝ) + (qrToQ c1 : ℝ) * x 0 + (qrToQ cW : ℝ) * (x 1 + x 2 + x 4 + x 5) + x 3 - Real.pi / 2 := fun x => by
      simp only [h35, h34, h33, h32, h31, h30, h29, h28, h27, h26, h25, h24]; ring
    have htail : ∀ (bPoly : List (OxI.NNode 6)) (fCos : (Fin 6 → ℝ) → ℝ) (mp : List ((Fin 6 → ℝ) → ℝ)),
        FoldI evalLpFunI bPoly accT = some ((fCos :: mp) ++ accT) →
        bPoly.length = (fCos :: mp).length →
        (∀ x, fCos x = (if deg5 then negSinPoly5 (n35 x) else negSinPoly7 (n35 x)) - (qrToQ remQ : ℝ)) →
        let cosIdx := 35 + bPoly.length
        let b1 := 36 + bPoly.length
        let b2 := b1 + 12; let b3 := b2 + 3; let b4 := b3 + 5; let b5 := b4 + 9
        ∃ ff fs, FoldI evalLpFunI (bPoly ++ upsBlock 6 7 11 b1 ++ upsBlock 6 8 10 (b1 + 6) ++
          [mks (b1 + 5) u0 u1 u2 u3, mks (b1 + 11) v0 v1 v2 v3, mk2 4 b2 (b2 + 1)] ++
          [mk2 2 6 7, mk2 2 b3 8, mk2 2 9 10, mk2 2 (b3+2) 11, mk2 2 (b3+1) (b3+3)] ++
          d4Block 6 7 8 9 10 11 (b3 + 4) b4 ++
          [mk2 4 cosIdx (b2 + 2), mk2 3 b5 (b4 + 8)]) accT = some (ff :: fs) ∧
          ∀ x, ff x = cosElimSymFastTarget deg5 (qrToQ Lc0 : ℝ) (qrToQ c1 : ℝ) (qrToQ cW : ℝ) (qrToQ remQ : ℝ) x := by
      intro bPoly fCos mp hfp hlp hfCos
      set accP := (fCos :: mp) ++ accT
      have hlenP : accP.length = 36 + bPoly.length := by simp [accP, hlenT, hlp]; omega
      have hinvP : LpPreludeInv accP := hinvT.append (fCos :: mp)
      have hgetCos : idxGetG accP (35 + bPoly.length) = some fCos := by
        rw [show 35 + bPoly.length = accT.length + mp.length from by rw [hlenT, hlp]; simp; omega]
        exact get_head_lp fCos mp accT
      set b1 := 36 + bPoly.length; set b2 := b1 + 12; set b3 := b2 + 3; set b4 := b3 + 5; set b5 := b4 + 9
      obtain ⟨mu1, hfu1, hlu1⟩ := fold_upsBlock 0 1 5 accP hinvP
      rw [hlenP] at hfu1
      set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      set accU1 := (fu1 :: mu1) ++ accP
      have hinvU1 : LpPreludeInv accU1 := hinvP.append (fu1 :: mu1)
      have hlenU1 : accU1.length = b1 + 6 := by simp [accU1, hlu1, hlenP, b1]; omega
      obtain ⟨mu2, hfu2, hlu2⟩ := fold_upsBlock 0 2 4 accU1 hinvU1
      rw [hlenU1] at hfu2
      set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
      set accU2 := (fu2 :: mu2) ++ accU1
      have hinvU2 : LpPreludeInv accU2 := hinvU1.append (fu2 :: mu2)
      have hlenU2 : accU2.length = b2 := by simp [accU2, hlu2, hlenU1, b2]; omega
      set fs1 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (fu1 x)
      set fs2 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (fu2 x)
      set fsu : (Fin 6 → ℝ) → ℝ := fun x => fs1 x * fs2 x
      have hgu1 : idxGetG accU2 (b1 + 5) = some fu1 := by
        rw [show accU2 = (fu2 :: mu2) ++ accU1 from rfl, idxGetG_append _ accU1 _ (by rw [hlenU1]; omega),
            show b1 + 5 = accP.length + mu1.length from by rw [hlenP, hlu1]]; exact get_head_lp fu1 mu1 accP
      have hgu2 : idxGetG accU2 (b1 + 11) = some fu2 := by
        rw [show b1 + 11 = accU1.length + mu2.length from by rw [hlenU1, hlu2]]; exact get_head_lp fu2 mu2 accU1
      have hfSu : FoldI evalLpFunI [mks (b1 + 5) u0 u1 u2 u3, mks (b1 + 11) v0 v1 v2 v3, mk2 4 b2 (b2 + 1)] accU2 =
          some ([fsu, fs2, fs1] ++ accU2) := by
        refine fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ rfl))
        · simp only [evalLpFunI, evalLpFun, mks]; rw [hgu1]
        · simp only [evalLpFunI, evalLpFun, mks]; rw [idxGetG_cons_old _ _ _ (by rw [hlenU2]; simp [b2]), hgu2]
        · simp only [evalLpFunI, evalLpFun, mk2]
          rw [show idxGetG (fs2 :: fs1 :: accU2) b2 = some fs1 from by simp [idxGetG, nthOptG, hlenU2, b2],
              show idxGetG (fs2 :: fs1 :: accU2) (b2 + 1) = some fs2 from by simp [idxGetG, nthOptG, hlenU2, b2]]
      set accSu := [fsu, fs2, fs1] ++ accU2
      have hinvSu : LpPreludeInv accSu := hinvU2.append [fsu, fs2, fs1]
      have hlenSu : accSu.length = b3 := by simp [accSu, hlenU2, b3]
      set s0f : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 1 * x 1
      set s1f : (Fin 6 → ℝ) → ℝ := fun x => s0f x + x 2 * x 2
      set s2f : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3 + x 4 * x 4
      set s3f : (Fin 6 → ℝ) → ℝ := fun x => s2f x + x 5 * x 5
      have hs4_eq : (fun x => s1f x + s3f x) = sumX := by funext x; unfold sumX; simp only [s3f, s2f, s1f, s0f]; ring
      have hfS : FoldI evalLpFunI [mk2 2 6 7, mk2 2 b3 8, mk2 2 9 10, mk2 2 (b3+2) 11, mk2 2 (b3+1) (b3+3)] accSu =
          some ([sumX, s3f, s2f, s1f, s0f] ++ accSu) := by
        have hlenSu24 : 24 ≤ accSu.length := hinvSu.hlen
        have hxSu : ∀ (k : Nat) (hk : k < 6), idxGetG accSu (6 + k) = some (fun x => x ⟨k, hk⟩ * x ⟨k, hk⟩) :=
          fun k hk => hinvSu.hx ⟨k, hk⟩
        refine fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ rfl))))
        · simp only [evalLpFunI, evalLpFun, mk2]; rw [hxSu 0 (by decide), hxSu 1 (by decide)]; rfl
        · simp only [evalLpFunI, evalLpFun, mk2]
          rw [show idxGetG (s0f :: accSu) b3 = some s0f from by simp [idxGetG, nthOptG, hlenSu, b3],
              idxGetG_cons_old s0f accSu 8 (by omega), hxSu 2 (by decide)]; rfl
        · simp only [evalLpFunI, evalLpFun, mk2]
          rw [show (s1f :: s0f :: accSu) = [s1f, s0f] ++ accSu from rfl,
              idxGetG_append _ accSu 9 (by omega), hxSu 3 (by decide), idxGetG_append _ accSu 10 (by omega), hxSu 4 (by decide)]; rfl
        · simp only [evalLpFunI, evalLpFun, mk2]
          rw [show idxGetG (s2f :: s1f :: s0f :: accSu) (b3 + 2) = some s2f from by simp [idxGetG, nthOptG, hlenSu, b3],
              show (s2f :: s1f :: s0f :: accSu) = [s2f, s1f, s0f] ++ accSu from rfl,
              idxGetG_append _ accSu 11 (by omega), hxSu 5 (by decide)]; rfl
        · rw [← hs4_eq]; simp only [evalLpFunI, evalLpFun, mk2]
          rw [show idxGetG (s3f :: s2f :: s1f :: s0f :: accSu) (b3 + 1) = some s1f from by simp [idxGetG, nthOptG, hlenSu, b3],
              show idxGetG (s3f :: s2f :: s1f :: s0f :: accSu) (b3 + 3) = some s3f from by simp [idxGetG, nthOptG, hlenSu, b3]]
      set accS := [sumX, s3f, s2f, s1f, s0f] ++ accSu
      have hinvS : LpPreludeInv accS := hinvSu.append [sumX, s3f, s2f, s1f, s0f]
      have hlenS : accS.length = b4 := by simp [accS, hlenSu, b4]
      have hgetS : idxGetG accS (b3 + 4) = some sumX := by
        rw [show b3 + 4 = accSu.length + [s3f, s2f, s1f, s0f].length from by rw [hlenSu]; rfl]
        exact get_head_lp sumX _ accSu
      obtain ⟨md4, hfd4, hld4⟩ := fold_d4Block 0 1 2 3 4 5 (b3 + 4) accS hinvS hgetS (by rw [hlenS]; simp [b4]) (fun _ => by unfold sumX; ring)
      rw [hlenS] at hfd4
      set fd4 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
      set accD4 := (fd4 :: md4) ++ accS
      have hlenD4 : accD4.length = b5 := by simp [accD4, hld4, hlenS, b5]; omega
      set fProd : (Fin 6 → ℝ) → ℝ := fun x => fCos x * fsu x
      set fRoot : (Fin 6 → ℝ) → ℝ := fun x => fProd x - fd4 x
      have hgetCosD4 : idxGetG accD4 (35 + bPoly.length) = some fCos := by
        have hm : accD4 = ((fd4 :: md4) ++ [sumX, s3f, s2f, s1f, s0f] ++ [fsu, fs2, fs1] ++ (fu2 :: mu2) ++ (fu1 :: mu1)) ++ accP := by
          simp [accD4, accS, accSu, accU2, accU1, List.append_assoc]
        rw [hm, idxGetG_append _ accP (35 + bPoly.length) (by rw [hlenP]; omega), hgetCos]
      have hgetSuD4 : idxGetG accD4 (b2 + 2) = some fsu := by
        have hm : accD4 = ((fd4 :: md4) ++ [sumX, s3f, s2f, s1f, s0f]) ++ accSu := by simp [accD4, accS, List.append_assoc]
        rw [hm, idxGetG_append _ accSu (b2 + 2) (by rw [hlenSu]; simp [b3]),
            show b2 + 2 = accU2.length + [fs2, fs1].length from by rw [hlenU2]; rfl]
        exact get_head_lp fsu [fs2, fs1] accU2
      have hgetD4 : idxGetG accD4 (b4 + 8) = some fd4 := by
        rw [show b4 + 8 = accS.length + md4.length from by rw [hlenS, hld4]]
        exact get_head_lp fd4 md4 accS
      have hfRoot : FoldI evalLpFunI [mk2 4 (35 + bPoly.length) (b2 + 2), mk2 3 b5 (b4 + 8)] accD4 = some (fRoot :: fProd :: accD4) := by
        refine fold_cons_eq ?_ (fold_cons_eq ?_ rfl)
        · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgetCosD4, hgetSuD4]
        · simp only [evalLpFunI, evalLpFun, mk2]
          rw [idxGetG_cons_old fProd accD4 (b4 + 8) (by rw [hlenD4]; simp [b5]), hgetD4,
              show b5 = accD4.length from hlenD4.symm, idxGetG_cons_top fProd accD4]
      refine ⟨fRoot, fProd :: accD4, ?_, fun x => ?_⟩
      · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hfp hfu1) hfu2) hfSu) hfS) hfd4) hfRoot
        simp only [List.append_assoc] at hall ⊢; exact hall
      · simp only [fRoot, fProd, hfCos x, hn35_eq x, fsu, fs1, fs2, fu1, fu2, fd4, cosElimSymFastTarget]
    have hq5 : (qrToQ ⟨-1, 119⟩ : ℝ) = -(1 / 120 : ℝ) := by simp only [qrToQ_def]; norm_num
    have hq7 : (qrToQ ⟨1, 5039⟩ : ℝ) = (1 / 5040 : ℝ) := by simp only [qrToQ_def]; norm_num
    have hq3 : (qrToQ ⟨1, 5⟩ : ℝ) = (1 / 6 : ℝ) := by simp only [qrToQ_def]; norm_num
    have hq1 : (qrToQ ⟨-1, 0⟩ : ℝ) = (-1 : ℝ) := by simp only [qrToQ_def]; norm_num
    have goT : ∀ m i, i < 36 → idxGetG (m ++ accT) i = idxGetG accT i := fun m i hi => idxGetG_append m accT i (by rw [hlenT]; exact hi)
    cases hd5 : deg5
    · -- deg5 = false (degree 7)
      obtain ⟨p36, h36⟩ := opaque_fn (fun x => n35 x * n35 x)
      obtain ⟨p37, h37⟩ := opaque_fn (fun _ => (qrToQ ⟨1, 5039⟩ : ℝ))
      obtain ⟨p38, h38⟩ := opaque_fn (fun x => p36 x * p37 x)
      obtain ⟨p39, h39⟩ := opaque_fn (fun _ => (qrToQ ⟨-1, 119⟩ : ℝ))
      obtain ⟨p40, h40⟩ := opaque_fn (fun x => p39 x + p38 x)
      obtain ⟨p41, h41⟩ := opaque_fn (fun x => p36 x * p40 x)
      obtain ⟨p42, h42⟩ := opaque_fn (fun _ => (qrToQ ⟨1, 5⟩ : ℝ))
      obtain ⟨p43, h43⟩ := opaque_fn (fun x => p42 x + p41 x)
      obtain ⟨p44, h44⟩ := opaque_fn (fun x => p36 x * p43 x)
      obtain ⟨p45, h45⟩ := opaque_fn (fun _ => (qrToQ ⟨-1, 0⟩ : ℝ))
      obtain ⟨p46, h46⟩ := opaque_fn (fun x => p45 x + p44 x)
      obtain ⟨p47, h47⟩ := opaque_fn (fun x => n35 x * p46 x)
      obtain ⟨p48, h48⟩ := opaque_fn (fun _ => (qrToQ remQ : ℝ))
      obtain ⟨p49, h49⟩ := opaque_fn (fun x => p47 x - p48 x)
      have hfp : FoldI evalLpFunI
          [mk2 4 35 35, mkc ⟨1, 5039⟩, mk2 4 36 37, mkc ⟨-1, 119⟩, mk2 2 39 38,
           mk2 4 36 40, mkc ⟨1, 5⟩, mk2 2 42 41, mk2 4 36 43, mkc ⟨-1, 0⟩,
           mk2 2 45 44, mk2 4 35 46, mkc remQ, mk2 3 47 48] accT =
          some ((p49 :: [p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36]) ++ accT) := by
        refine fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_
          (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ rfl)))))))))))))
        · simp only [evalLpFunI, evalLpFun, mk2]; rw [hg35, h36]
        · simp only [evalLpFunI, evalLpFun, mkc]; rw [h37]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h38]
        · simp only [evalLpFunI, evalLpFun, mkc]; rw [h39]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h40]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h41]
        · simp only [evalLpFunI, evalLpFun, mkc]; rw [h42]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h43]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h44]
        · simp only [evalLpFunI, evalLpFun, mkc]; rw [h45]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h46]
        · simp only [evalLpFunI, evalLpFun, mk2]
          rw [show (p46 :: p45 :: p44 :: p43 :: p42 :: p41 :: p40 :: p39 :: p38 :: p37 :: p36 :: accT) = [p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36] ++ accT from rfl,
            goT _ 35 (by omega), hg35]
          simp [idxGetG, nthOptG, hlenT, h47]
        · simp only [evalLpFunI, evalLpFun, mkc]; rw [h48]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h49]
      obtain ⟨ff, fs, htl, hff⟩ := htail _ p49 _ hfp rfl (fun x => by
        simp only [h49, h48, h47, h46, h45, h44, h43, h42, h41, h40, h39, h38, h37, h36, hq7, hq5, hq3, hq1, hd5, Bool.false_eq_true, ↓reduceIte]; unfold negSinPoly7; ring)
      refine ⟨ff, fs, ?_, fun x => by rw [← hd5]; exact hff x⟩
      have hall := fold_append_chain (fold_append_chain hf0 hfT) htl
      unfold mkCosElimSym7Nodes; simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc] at hall ⊢; exact hall
    · -- deg5 = true (degree 5)
      obtain ⟨p36, h36⟩ := opaque_fn (fun x => n35 x * n35 x)
      obtain ⟨p37, h37⟩ := opaque_fn (fun _ => (qrToQ ⟨-1, 119⟩ : ℝ))
      obtain ⟨p38, h38⟩ := opaque_fn (fun x => p36 x * p37 x)
      obtain ⟨p39, h39⟩ := opaque_fn (fun _ => (qrToQ ⟨1, 5⟩ : ℝ))
      obtain ⟨p40, h40⟩ := opaque_fn (fun x => p39 x + p38 x)
      obtain ⟨p41, h41⟩ := opaque_fn (fun x => p36 x * p40 x)
      obtain ⟨p42, h42⟩ := opaque_fn (fun _ => (qrToQ ⟨-1, 0⟩ : ℝ))
      obtain ⟨p43, h43⟩ := opaque_fn (fun x => p42 x + p41 x)
      obtain ⟨p44, h44⟩ := opaque_fn (fun x => n35 x * p43 x)
      obtain ⟨p45, h45⟩ := opaque_fn (fun _ => (qrToQ remQ : ℝ))
      obtain ⟨p46, h46⟩ := opaque_fn (fun x => p44 x - p45 x)
      have hfp : FoldI evalLpFunI
          [mk2 4 35 35, mkc ⟨-1, 119⟩, mk2 4 36 37, mkc ⟨1, 5⟩, mk2 2 39 38,
           mk2 4 36 40, mkc ⟨-1, 0⟩, mk2 2 42 41, mk2 4 35 43, mkc remQ, mk2 3 44 45] accT =
          some ((p46 :: [p45, p44, p43, p42, p41, p40, p39, p38, p37, p36]) ++ accT) := by
        refine fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_
          (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ (fold_cons_eq ?_ rfl))))))))))
        · simp only [evalLpFunI, evalLpFun, mk2]; rw [hg35, h36]
        · simp only [evalLpFunI, evalLpFun, mkc]; rw [h37]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h38]
        · simp only [evalLpFunI, evalLpFun, mkc]; rw [h39]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h40]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h41]
        · simp only [evalLpFunI, evalLpFun, mkc]; rw [h42]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h43]
        · simp only [evalLpFunI, evalLpFun, mk2]
          rw [show (p43 :: p42 :: p41 :: p40 :: p39 :: p38 :: p37 :: p36 :: accT) = [p43, p42, p41, p40, p39, p38, p37, p36] ++ accT from rfl,
            goT _ 35 (by omega), hg35]
          simp [idxGetG, nthOptG, hlenT, h44]
        · simp only [evalLpFunI, evalLpFun, mkc]; rw [h45]
        · simp [evalLpFunI, evalLpFun, mk2, idxGetG, nthOptG, hlenT, h46]
      obtain ⟨ff, fs, htl, hff⟩ := htail _ p46 _ hfp rfl (fun x => by
        simp only [h46, h45, h44, h43, h42, h41, h40, h39, h38, h37, h36, hq5, hq3, hq1, hd5, ↓reduceIte]; unfold negSinPoly5; ring)
      refine ⟨ff, fs, ?_, fun x => by rw [← hd5]; exact hff x⟩
      have hall := fold_append_chain (fold_append_chain hf0 hfT) htl
      unfold mkCosElimSym7Nodes; simp only [↓reduceIte, List.append_assoc] at hall ⊢; exact hall
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · unfold mkCosElimSymFastAdapter at hnd
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] => exact (hbuild u0 u1 u2 u3 v0 v1 v2 v3).1 nd hnd
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hnd
  · unfold mkCosElimSymFastAdapter at hne ⊢
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      obtain ⟨ff, fs, hf, heq⟩ := (hbuild u0 u1 u2 u3 v0 v1 v2 v3).2
      exact ⟨ff, fs, hf, fun x _ => heq x⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hne

theorem dihY_gt_of_cosElimSymFast {deg5 : Bool} {y1 y2 y3 y4 y5 y6 L rem : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hL0 : 0 ≤ L) (hLpi : L ≤ Real.pi)
    (hrem : (if deg5 then |L - Real.pi / 2| ^ 7 / 5040 else |L - Real.pi / 2| ^ 9 / 362880) ≤ rem)
    (hcert : 0 < ((if deg5 then negSinPoly5 (L - Real.pi / 2) else negSinPoly7 (L - Real.pi / 2)) - rem) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
       Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5))) -
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    L < dihY y1 y2 y3 y4 y5 y6 := by
  have hcosL : Real.cos L = -Real.sin (L - Real.pi / 2) := by linarith [Real.sin_sub_pi_div_two L]
  obtain ⟨hb5, hb7⟩ := negSinPoly5_and_7_bound (L - Real.pi / 2)
  have hcos_ge : (if deg5 then negSinPoly5 (L - Real.pi / 2) else negSinPoly7 (L - Real.pi / 2)) - rem ≤ Real.cos L := by
    rw [hcosL]
    cases deg5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrem ⊢
    · linarith [(abs_le.mp hb7).1]
    · linarith [(abs_le.mp hb5).1]
  have hsu_pos : 0 < Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) *
      Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5)) :=
    mul_pos (Real.sqrt_pos.mpr hu126) (Real.sqrt_pos.mpr hu135)
  have hcos_dih_lt : Real.cos (dihY y1 y2 y3 y4 y5 y6) < Real.cos L := by
    rw [cos_dihY_eq_d4_div_sqrt_ups y1 y2 y3 y4 y5 y6 hy1 hd hu126 hu135, div_lt_iff₀ hsu_pos]
    nlinarith
  have hdih_mem : dihY y1 y2 y3 y4 y5 y6 ∈ Set.Icc 0 Real.pi := by
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 hd]
    have h1 := Real.neg_pi_div_two_lt_arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹)
    have h2 := Real.arctan_lt_pi_div_two (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
      (Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))⁻¹)
    exact ⟨by linarith, by linarith⟩
  by_contra hle; push Not at hle
  have := Real.strictAntiOn_cos.antitoneOn hdih_mem ⟨hL0, hLpi⟩ hle
  linarith

theorem cosElimSymFast_pos_of_treeOK (deg5 : Bool) (Lc0 c1 cW remQ : OxI.QR)
    (b : CBox6) (sp : List (Fin 6 × Fin 6)) (t : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mkCosElimSymFastAdapter deg5 Lc0 c1 cW remQ] none sp b t = true) :
    ∀ x, (tBox b).mem x → (∀ p ∈ sp, x p.1 ≤ x p.2) →
      0 < cosElimSymFastTarget deg5 (qrToQ Lc0 : ℝ) (qrToQ c1 : ℝ) (qrToQ cW : ℝ) (qrToQ remQ : ℝ) x := by
  have hsound := checkLpTreeFlat56_sound
    [mkCosElimSymFastAdapter deg5 Lc0 c1 cW remQ]
    [cosElimSymFastTarget deg5 (qrToQ Lc0 : ℝ) (qrToQ c1 : ℝ) (qrToQ cW : ℝ) (qrToQ remQ : ℝ)]
    none b rfl
    (by intro idx mk F hmk hF; match idx with
        | 0 => simp at hmk hF; subst hmk; subst hF; exact mkCosElimSymFastAdapter_sound deg5 Lc0 c1 cW remQ b
        | n + 1 => simp at hmk)
    t sp b (fun _ h => h) hchk
  intro x hx hsp
  obtain ⟨F, hFmem, hFpos⟩ := hsound x hx hsp trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rwa [hFmem] at hFpos

end Kepler.Nli.LpCompact.W1
