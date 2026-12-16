/-
Kepler.Text.TaylorSecond.NLI6.BernP1.BernBox — lane `bernpoly-p1-poly-w1`.

Flat (zero-nested-bisection) direct dyadic-subbox Bernstein certificate engine!
Instead of stacking `depth` lazy `ubBisect` thunks on top of `polyToUB`,
`polyToUBBox` converts a power-basis `Poly n` directly on any dyadic subbox
`t_i = (a_i + s_i) / m_i` (`s_i ∈ [0, 1]`) in a single flat `O(d^2)` pass,
and `checkBoxTree` only evaluates the 1-2 disjuncts actually used at each leaf!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.BernPoly.Subbox

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.Engines.BernPoly.Box

open Kepler.Nli.Engines.BernPoly
open Kepler.Nli.Engines.BernPoly.Subbox

/-! ## Single-pass 1D affine multiplication `(a + s) * evalListUB u s` -/

/-- Helper for single-pass multiplication of an unnormalized Bernstein list by
`a*(1 - s) + (a + 1)*s = a + s`. -/
def ubMulAffineGo {α : Type} (add : α → α → α) (scale : ℕ → α → α) (a : ℕ) (prev : α) :
    List α → List α
  | [] => [scale (a + 1) prev]
  | x :: xs => add (scale a x) (scale (a + 1) prev) :: ubMulAffineGo add scale a x xs

/-- Single-pass multiplication of an unnormalized Bernstein list by `(a + s)`. -/
def ubMulAffine {α : Type} (z : α) (add : α → α → α) (scale : ℕ → α → α) (a : ℕ) :
    List α → List α
  | [] => []
  | x :: xs =>
    if a == 0 then z :: x :: xs
    else scale a x :: ubMulAffineGo add scale a x xs

private theorem ubMulAffineGo_length {α : Type} (add : α → α → α) (scale : ℕ → α → α)
    (a : ℕ) (prev : α) (xs : List α) :
    (ubMulAffineGo add scale a prev xs).length = xs.length + 1 := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [ubMulAffineGo, ih]

private theorem ubMulAffine_length {α : Type} (z : α) (add : α → α → α) (scale : ℕ → α → α)
    (a : ℕ) (u : List α) (hne : u ≠ []) :
    (ubMulAffine z add scale a u).length = u.length + 1 := by
  cases u with
  | nil => exact absurd rfl hne
  | cons x xs =>
    unfold ubMulAffine
    split_ifs
    · simp
    · simp [ubMulAffineGo_length]

private theorem evalListUB_ubMulAffineGo {α : Type} (ev : α → ℝ)
    (add : α → α → α) (scale : ℕ → α → α)
    (hadd : ∀ u v, ev (add u v) = ev u + ev v)
    (hscale : ∀ k u, ev (scale k u) = (k : ℝ) * ev u)
    (a : ℕ) (s : ℝ) (prev : α) (xs : List α) :
    evalListUB ev s (ubMulAffineGo add scale a prev xs) =
      ((a : ℝ) + 1) * ev prev * (1 - s) ^ xs.length + ((a : ℝ) + s) * evalListUB ev s xs := by
  induction xs generalizing prev with
  | nil =>
    simp [ubMulAffineGo, evalListUB, hscale]
  | cons x xs ih =>
    simp only [ubMulAffineGo, evalListUB, ubMulAffineGo_length, hadd, hscale, ih,
      List.length_cons, pow_succ]
    push_cast
    ring

private theorem evalListUB_ubMulAffine {α : Type} (ev : α → ℝ) (z : α)
    (add : α → α → α) (scale : ℕ → α → α)
    (hz : ev z = 0)
    (hadd : ∀ u v, ev (add u v) = ev u + ev v)
    (hscale : ∀ k u, ev (scale k u) = (k : ℝ) * ev u)
    (a : ℕ) (s : ℝ) (u : List α) :
    evalListUB ev s (ubMulAffine z add scale a u) = ((a : ℝ) + s) * evalListUB ev s u := by
  cases u with
  | nil => simp [ubMulAffine, evalListUB]
  | cons x xs =>
    unfold ubMulAffine
    split_ifs with ha
    · have ha0 : a = 0 := beq_iff_eq.mp ha
      subst ha0
      simp [evalListUB, hz]
    · simp only [evalListUB, ubMulAffineGo_length, hscale,
        evalListUB_ubMulAffineGo ev add scale hadd hscale, pow_succ]
      ring

/-! ## Direct 1D power-to-Bernstein on dyadic interval `[a / m, (a + 1) / m]` -/

/-- Convert a 1D power-basis list `p` directly into unnormalized Bernstein form
on `[a / m, (a + 1) / m]`, scaled by `m ^ (p.length - 1)`. -/
def listToUBBox {α : Type} (z : α) (add : α → α → α) (scale : ℕ → α → α)
    (conv : α → α) (a m : ℕ) : List α → List α
  | [] => []
  | [c] => [conv c]
  | c :: q =>
    let bq := listToUBBox z add scale conv a m q
    let d := bq.length
    let c' := if m == 1 then conv c else scale (m ^ d) (conv c)
    let bc := ubElevateN z add d [c']
    listUBAdd z add bc (ubMulAffine z add scale a bq)

private theorem ubElevateN_len {α : Type} (z : α) (add : α → α → α) (k : ℕ) (u : List α) :
    (ubElevateN z add k u).length = u.length + k := by
  induction k generalizing u with
  | zero => simp [ubElevateN]
  | succ k ih => simp [ubElevateN, ih, ubElevateStep]; omega

private theorem listUBAdd_len {α : Type} (z : α) (add : α → α → α) (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) :
    (listUBAdd z add u v).length = max u.length v.length := by
  cases u with
  | nil => exact absurd rfl hu
  | cons u0 us =>
    cases v with
    | nil => exact absurd rfl hv
    | cons v0 vs =>
      dsimp only [listUBAdd]
      split_ifs with h1 h2
      · simp only [List.length_zipWith, ubElevateN_len, List.length_cons] at h1 ⊢; omega
      · simp only [List.length_zipWith, ubElevateN_len, List.length_cons] at h1 h2 ⊢; omega
      · simp only [List.length_zipWith, List.length_cons] at h1 h2 ⊢; omega

private theorem listToUBBox_length {α : Type} (z : α) (add : α → α → α) (scale : ℕ → α → α)
    (conv : α → α) (a m : ℕ) (p : List α) :
    (listToUBBox z add scale conv a m p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c q ih =>
    cases q with
    | nil => rfl
    | cons q0 qs =>
      dsimp only [listToUBBox]
      set bq := listToUBBox z add scale conv a m (q0 :: qs)
      have hne_bq : bq ≠ [] := by
        intro h; have := ih; rw [h] at this; simp at this
      have hne_bc : ubElevateN z add bq.length
          [if m == 1 then conv c else scale (m ^ bq.length) (conv c)] ≠ [] := by
        intro h
        have hlen := ubElevateN_len z add bq.length
          [if m == 1 then conv c else scale (m ^ bq.length) (conv c)]
        rw [h] at hlen; simp only [List.length_nil, List.length_singleton] at hlen; omega
      have hne_aff : ubMulAffine z add scale a bq ≠ [] := by
        intro h
        have hlen := ubMulAffine_length z add scale a bq hne_bq
        rw [h] at hlen; simp at hlen
      rw [listUBAdd_len z add _ _ hne_bc hne_aff, ubElevateN_len, ubMulAffine_length z add scale a bq hne_bq]
      simp only [List.length_nil, List.length_cons, ih]; omega

private theorem evalListUB_ubElevateN_box {α : Type} (ev : α → ℝ) (z : α) (add : α → α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b) (s : ℝ) (k : ℕ) (u : List α) :
    evalListUB ev s (ubElevateN z add k u) = evalListUB ev s u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [ubElevateN]
    rw [ih]
    unfold ubElevateStep
    -- Prove zipWith (u ++ [z]) (z :: u) = evalListUB ev s u
    have hzip : ∀ (x y : List α), x.length = y.length →
        evalListUB ev s (List.zipWith add x y) = evalListUB ev s x + evalListUB ev s y := by
      intro x
      induction x with
      | nil => intro y hy; cases y <;> simp_all [evalListUB]
      | cons x0 xs ihx =>
        intro y hy
        cases y with
        | nil => simp at hy
        | cons y0 ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hy
          simp only [List.zipWith_cons_cons, evalListUB, List.length_zipWith, hy, Nat.min_self,
            hadd, ihx ys hy]
          ring
    have hsnoc : ∀ (v : List α), evalListUB ev s (v ++ [z]) = (1 - s) * evalListUB ev s v := by
      intro v
      induction v with
      | nil => simp [evalListUB, hz]
      | cons v0 vs ihv =>
        simp [List.cons_append, evalListUB, ihv, pow_succ]; ring
    rw [hzip _ _ (by simp), hsnoc]
    simp only [evalListUB, hz, zero_mul, zero_add]
    ring

private theorem evalListUB_listUBAdd_box {α : Type} (ev : α → ℝ) (z : α) (add : α → α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b) (s : ℝ) (u v : List α) :
    evalListUB ev s (listUBAdd z add u v) = evalListUB ev s u + evalListUB ev s v := by
  have hzip : ∀ (x y : List α), x.length = y.length →
      evalListUB ev s (List.zipWith add x y) = evalListUB ev s x + evalListUB ev s y := by
    intro x
    induction x with
    | nil => intro y hy; cases y <;> simp_all [evalListUB]
    | cons x0 xs ihx =>
      intro y hy
      cases y with
      | nil => simp at hy
      | cons y0 ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hy
        simp only [List.zipWith_cons_cons, evalListUB, List.length_zipWith, hy, Nat.min_self,
          hadd, ihx ys hy]
        ring
  cases u with
  | nil => simp [listUBAdd, evalListUB]
  | cons u0 us =>
    cases v with
    | nil => simp [listUBAdd, evalListUB]
    | cons v0 vs =>
      dsimp only [listUBAdd]
      split_ifs with h1 h2
      · rw [hzip _ _ (by rw [ubElevateN_len]; omega), evalListUB_ubElevateN_box ev z add hz hadd]
      · rw [hzip _ _ (by rw [ubElevateN_len]; omega), evalListUB_ubElevateN_box ev z add hz hadd]
      · rw [hzip _ _ (by omega)]

private theorem evalListUB_listToUBBox {α : Type} (evP evU : α → ℝ) (z : α)
    (add : α → α → α) (scale : ℕ → α → α) (conv : α → α)
    (hz : evU z = 0)
    (hadd : ∀ u v, evU (add u v) = evU u + evU v)
    (hscale : ∀ k u, evU (scale k u) = (k : ℝ) * evU u)
    (hconv : ∀ c, evU (conv c) = evP c)
    (a m : ℕ) (hm : m ≠ 0) (s : ℝ) (p : List α) :
    evalListUB evU s (listToUBBox z add scale conv a m p) =
      (m : ℝ) ^ (p.length - 1) * evalListPoly evP (((a : ℝ) + s) / (m : ℝ)) p := by
  induction p with
  | nil => simp [listToUBBox, evalListUB, evalListPoly]
  | cons c q ih =>
    cases q with
    | nil => simp [listToUBBox, evalListUB, evalListPoly, hconv]
    | cons q0 qs =>
      dsimp only [listToUBBox]
      set bq := listToUBBox z add scale conv a m (q0 :: qs)
      have hlen : bq.length = (q0 :: qs).length := listToUBBox_length z add scale conv a m (q0 :: qs)
      rw [evalListUB_listUBAdd_box evU z add hz hadd,
        evalListUB_ubElevateN_box evU z add hz hadd,
        evalListUB_ubMulAffine evU z add scale hz hadd hscale, ih]
      simp only [evalListUB, List.length_nil, pow_zero, mul_one, mul_zero, add_zero, evalListPoly,
        List.length_cons, Nat.add_sub_cancel]
      have hcterm : evU (if m == 1 then conv c else scale (m ^ bq.length) (conv c)) =
          (m : ℝ) ^ (q0 :: qs).length * evP c := by
        split_ifs with hm1
        · have h1 : m = 1 := beq_iff_eq.mp hm1
          subst h1; simp [hconv]
        · rw [hscale, hconv, hlen]; push_cast; rfl
      rw [hcterm]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hpow : (m : ℝ) ^ (q0 :: qs).length = (m : ℝ) * (m : ℝ) ^ qs.length := by
        simp only [List.length_cons, pow_succ]; ring
      rw [hpow]
      field_simp [hmR]
      ring

/-- Degree-padded 1D `listToUBBox`: always scales by `m ^ d` (even when `p.length ≤ d`). -/
def listToUBBoxDeg {α : Type} (z : α) (add : α → α → α) (scale : ℕ → α → α)
    (conv : α → α) (a m d : ℕ) : List α → List α
  | [] => []
  | p =>
    let b := listToUBBox z add scale conv a m p
    let gap := d + 1 - p.length
    if m == 1 || gap == 0 then b else b.map (scale (m ^ gap))

private theorem evalListUB_map_scale_box {α : Type} (ev : α → ℝ) (f : α → α) (c : ℝ)
    (hf : ∀ a, ev (f a) = c * ev a) (s : ℝ) (u : List α) :
    evalListUB ev s (u.map f) = c * evalListUB ev s u := by
  induction u with
  | nil => simp [evalListUB]
  | cons a us ih => simp only [List.map_cons, evalListUB, List.length_map, hf, ih]; ring

private theorem evalListUB_listToUBBoxDeg {α : Type} (evP evU : α → ℝ) (z : α)
    (add : α → α → α) (scale : ℕ → α → α) (conv : α → α)
    (hz : evU z = 0)
    (hadd : ∀ u v, evU (add u v) = evU u + evU v)
    (hscale : ∀ k u, evU (scale k u) = (k : ℝ) * evU u)
    (hconv : ∀ c, evU (conv c) = evP c)
    (a m d : ℕ) (hm : m ≠ 0) (s : ℝ) (p : List α) (hdeg : p.length - 1 ≤ d) :
    evalListUB evU s (listToUBBoxDeg z add scale conv a m d p) =
      (m : ℝ) ^ d * evalListPoly evP (((a : ℝ) + s) / (m : ℝ)) p := by
  cases p with
  | nil => simp [listToUBBoxDeg, evalListUB, evalListPoly]
  | cons c q =>
    dsimp only [listToUBBoxDeg]
    split_ifs with hskip
    · rw [evalListUB_listToUBBox evP evU z add scale conv hz hadd hscale hconv a m hm]
      simp only [Bool.or_eq_true, beq_iff_eq] at hskip
      rcases hskip with rfl | hgap
      · simp
      · have hlen : (c :: q).length - 1 = d := by simp only [List.length_cons] at hdeg hgap ⊢; omega
        rw [hlen]
    · rw [evalListUB_map_scale_box evU (scale (m ^ (d + 1 - (c :: q).length)))
        ((m ^ (d + 1 - (c :: q).length) : ℕ) : ℝ) (fun u => hscale _ u)]
      rw [evalListUB_listToUBBox evP evU z add scale conv hz hadd hscale hconv a m hm]
      push_cast
      rw [← mul_assoc, ← pow_add]
      have hsum : (d + 1 - (c :: q).length) + ((c :: q).length - 1) = d := by
        simp only [List.length_cons] at hdeg ⊢; omega
      rw [hsum]

/-! ## Multivariate direct dyadic-subbox Bernstein conversion -/

/-- Check that every nested coefficient list of `p : Poly n` at depth `i` has degree `≤ degs i`. -/
def pDegsOK : {n : ℕ} → (Fin n → ℕ) → Poly n → Bool
  | 0, _, _ => true
  | n + 1, degs, ps =>
    decide (ps.length - 1 ≤ degs 0) &&
    ps.all (pDegsOK (n := n) (fun i => degs i.succ))

/-- Directly convert power-basis `p : Poly n` to unnormalized Bernstein form on the
dyadic subbox `t_i ∈ [a_i / m_i, (a_i + 1) / m_i]`, scaled uniformly by `∏ m_i ^ (degs i)`. -/
def polyToUBBox : {n : ℕ} → (Fin n → ℕ × ℕ) → (Fin n → ℕ) → Poly n → Poly n
  | 0, _, _, c => c
  | n + 1, box, degs, ps =>
    let (a0, m0) := box 0
    listToUBBoxDeg (pZero (n := n)) (ubAdd (n := n)) (pScale (n := n))
      (polyToUBBox (n := n) (fun i => box i.succ) (fun i => degs i.succ))
      a0 m0 (degs 0) ps

/-- Scale factor `∏_{i : Fin n} (box i).2 ^ (degs i)` (always strictly positive when `(box i).2 ≠ 0`). -/
noncomputable def boxScale : {n : ℕ} → (Fin n → ℕ × ℕ) → (Fin n → ℕ) → ℝ
  | 0, _, _ => 1
  | n + 1, box, degs =>
    ((box 0).2 : ℝ) ^ (degs 0) * boxScale (n := n) (fun i => box i.succ) (fun i => degs i.succ)

theorem boxScale_pos {n : ℕ} (box : Fin n → ℕ × ℕ) (degs : Fin n → ℕ)
    (hm : ∀ i, (box i).2 ≠ 0) : 0 < boxScale box degs := by
  induction n with
  | zero => simp [boxScale]
  | succ m ih =>
    simp only [boxScale]
    have h0 : (0 : ℝ) < ((box 0).2 : ℝ) ^ (degs 0) :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hm 0))) _
    exact mul_pos h0 (ih _ _ (fun i => hm i.succ))

private theorem evalListPoly_congr_mem {α : Type} (ev1 ev2 : α → ℝ) (t : ℝ) (ps : List α)
    (h : ∀ p ∈ ps, ev1 p = ev2 p) :
    evalListPoly ev1 t ps = evalListPoly ev2 t ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [evalListPoly]
    rw [h p (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

private theorem evalListPoly_scale {α : Type} (ev : α → ℝ) (c t : ℝ) (ps : List α) :
    evalListPoly (fun p => c * ev p) t ps = c * evalListPoly ev t ps := by
  induction ps with
  | nil => simp [evalListPoly]
  | cons p ps ih => simp only [evalListPoly, ih]; ring

theorem evalUB_polyToUBBox {n : ℕ} (box : Fin n → ℕ × ℕ) (degs : Fin n → ℕ)
    (p : Poly n) (hdeg : pDegsOK degs p = true) (hm : ∀ i, (box i).2 ≠ 0) (s : Fin n → ℝ) :
    evalUB (polyToUBBox box degs p) s =
      boxScale box degs * evalPoly p (fun i => ((box i).1 + s i) / (box i).2) := by
  induction n with
  | zero => simp [polyToUBBox, evalUB, evalPoly, boxScale]
  | succ m ih =>
    simp only [pDegsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdeg
    simp only [polyToUBBox, evalUB, boxScale, evalPoly]
    have hconv : ∀ a, evalUB (polyToUBBox (fun i => box i.succ) (fun i => degs i.succ) a)
        (fun i => s i.succ) =
        evalUB (polyToUBBox (fun i => box i.succ) (fun i => degs i.succ) a)
          (fun i => s i.succ) := fun _ => rfl
    rw [evalListUB_listToUBBoxDeg
      (fun a => evalUB (polyToUBBox (fun i => box i.succ) (fun i => degs i.succ) a) (fun i => s i.succ))
      (fun b => evalUB b (fun i => s i.succ))
      (pZero (n := m)) (ubAdd (n := m)) (pScale (n := m))
      (polyToUBBox (fun i => box i.succ) (fun i => degs i.succ))
      (evalUB_zero _) (fun u v => evalUB_ubAdd u v _) (fun k u => evalUB_pScale k u _) hconv
      (box 0).1 (box 0).2 (degs 0) (hm 0) (s 0) p hdeg.1]
    have hmem : evalListPoly
        (fun a => evalUB (polyToUBBox (fun i => box i.succ) (fun i => degs i.succ) a) (fun i => s i.succ))
        (((box 0).1 + s 0) / (box 0).2) p =
        evalListPoly
        (fun a => boxScale (fun i => box i.succ) (fun i => degs i.succ) *
          evalPoly a (fun i => ((box i.succ).1 + s i.succ) / (box i.succ).2))
        (((box 0).1 + s 0) / (box 0).2) p :=
      evalListPoly_congr_mem _ _ _ p (fun a ha => ih _ _ a (hdeg.2 a ha) (fun i => hm i.succ) _)
    rw [hmem, evalListPoly_scale]
    ring

/-! ## Flat `checkBoxTree` verifier and soundness -/

/-- Conic combination of flat dyadic-subbox Bernstein conversions for a leaf `ws`. -/
def ubBoxComb {n : ℕ} (ps : List (Poly n)) (degs : List (Fin n → ℕ)) (box : Fin n → ℕ × ℕ) :
    List (ℕ × ℕ) → Poly n
  | [] => pZero (n := n)
  | [(idx, w)] =>
    match ps[idx]?, degs[idx]? with
    | some p, some dg =>
      let b := polyToUBBox box dg p
      if w == 1 then b else pScale w b
    | _, _ => pZero (n := n)
  | (idx, w) :: p2 :: rest =>
    let term := match ps[idx]?, degs[idx]? with
      | some p, some dg =>
        let b := polyToUBBox box dg p
        if w == 1 then b else pScale w b
      | _, _ => pZero (n := n)
    ubAdd term (ubBoxComb ps degs box (p2 :: rest))

private theorem ubBoxComb_nonpos {n : ℕ} (ps : List (Poly n)) (degs : List (Fin n → ℕ))
    (box : Fin n → ℕ × ℕ) (ws : List (ℕ × ℕ)) (s : Fin n → ℝ)
    (hm : ∀ i, (box i).2 ≠ 0)
    (hdegs : ∀ (idx : ℕ) (p : Poly n) (dg : Fin n → ℕ), ps[idx]? = some p → degs[idx]? = some dg → pDegsOK dg p = true)
    (hall : ∀ p ∈ ps, evalPoly p (fun i => ((box i).1 + s i) / (box i).2) ≤ 0) :
    evalUB (ubBoxComb ps degs box ws) s ≤ 0 := by
  induction ws with
  | nil => simp [ubBoxComb, evalUB_zero]
  | cons pr rest ih =>
    rcases pr with ⟨idx, w⟩
    have hterm : evalUB (match ps[idx]?, degs[idx]? with
        | some p, some dg =>
          let b := polyToUBBox box dg p
          if w == 1 then b else pScale w b
        | _, _ => pZero (n := n)) s ≤ 0 := by
      cases hp : ps[idx]? with
      | none => simp [evalUB_zero]
      | some p =>
        cases hd : degs[idx]? with
        | none => simp [evalUB_zero]
        | some dg =>
          have hb : evalUB (polyToUBBox box dg p) s ≤ 0 := by
            rw [evalUB_polyToUBBox box dg p (hdegs idx p dg hp hd) hm s]
            exact mul_nonpos_of_nonneg_of_nonpos (boxScale_pos box dg hm).le
              (hall p (List.mem_of_getElem? hp))
          dsimp only
          split_ifs
          · exact hb
          · rw [evalUB_pScale]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hb
    cases rest with
    | nil =>
      simp only [ubBoxComb]
      cases hp : ps[idx]? <;> cases hd : degs[idx]? <;> simp_all
    | cons p2 rest2 =>
      simp only [ubBoxComb, evalUB_ubAdd]
      cases hp : ps[idx]? <;> cases hd : degs[idx]? <;> simp_all <;> linarith

/-- Check that every `(p, dg)` pair in `ps` / `degs` satisfies `pDegsOK dg p = true`. -/
def allDegsOK {n : ℕ} : List (Poly n) → List (Fin n → ℕ) → Bool
  | [], [] => true
  | p :: ps, dg :: dgs => pDegsOK dg p && allDegsOK ps dgs
  | _, _ => false

private theorem allDegsOK_get {n : ℕ} (ps : List (Poly n)) (degs : List (Fin n → ℕ))
    (h : allDegsOK ps degs = true) (idx : ℕ) (p : Poly n) (dg : Fin n → ℕ)
    (hp : ps[idx]? = some p) (hd : degs[idx]? = some dg) :
    pDegsOK dg p = true := by
  induction ps generalizing degs idx with
  | nil => simp at hp
  | cons p0 ps ih =>
    cases degs with
    | nil => simp [allDegsOK] at h
    | cons dg0 dgs =>
      simp only [allDegsOK, Bool.and_eq_true] at h
      cases idx with
      | zero =>
        simp at hp hd; subst hp; subst hd; exact h.1
      | succ k =>
        exact ih dgs h.2 k hp hd

/-- Flat tree verifier: splits update only `(a, m)` integer bounds; leaves run ONE
flat `polyToUBBox` pass on only the 1-2 disjuncts listed in `ws`! -/
def checkBoxTree {n : ℕ} (ps : List (Poly n)) (degs : List (Fin n → ℕ))
    (box : Fin n → ℕ × ℕ) : BernTree n → Bool
  | .leaf ws => allPos (ubBoxComb ps degs box ws)
  | .split axis l r =>
    let (a, m) := box axis
    checkBoxTree ps degs (Function.update box axis (2 * a, 2 * m)) l &&
    checkBoxTree ps degs (Function.update box axis (2 * a + 1, 2 * m)) r

/-- Root unit box `[0/1, 1/1]^n`. -/
def unitBox (n : ℕ) : Fin n → ℕ × ℕ := fun _ => (0, 1)

private theorem checkBoxTree_aux {n : ℕ} (ps : List (Poly n)) (degs : List (Fin n → ℕ))
    (hdegs : allDegsOK ps degs = true) (box : Fin n → ℕ × ℕ) (T : BernTree n)
    (hcert : checkBoxTree ps degs box T = true) (hm : ∀ i, (box i).2 ≠ 0)
    (x : Fin n → ℝ) (hx : ∀ i, ((box i).1 : ℝ) / (box i).2 ≤ x i ∧ x i ≤ ((box i).1 + 1 : ℝ) / (box i).2) :
    ∃ p ∈ ps, 0 < evalPoly p x := by
  induction T generalizing box with
  | leaf ws =>
    simp only [checkBoxTree] at hcert
    let s : Fin n → ℝ := fun i => (box i).2 * x i - (box i).1
    have hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := by
      intro i
      have hmp : (0 : ℝ) < ((box i).2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hm i))
      have h1 := (div_le_iff₀ hmp).mp (hx i).1
      have h2 := (le_div_iff₀ hmp).mp (hx i).2
      exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hpos : 0 < evalUB (ubBoxComb ps degs box ws) s := evalUB_pos _ s hcert hs
    have hxeq : (fun i => (((box i).1 : ℝ) + s i) / ((box i).2 : ℝ)) = x := by
      funext i
      have hmR : ((box i).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i)
      dsimp [s]; field_simp [hmR]; ring
    by_contra hnone
    push Not at hnone
    have hle := ubBoxComb_nonpos ps degs box ws s hm (allDegsOK_get ps degs hdegs) (by rwa [hxeq])
    linarith
  | split axis l r ihl ihr =>
    simp only [checkBoxTree, Bool.and_eq_true] at hcert
    set a := (box axis).1
    set m := (box axis).2
    have hm_ne : m ≠ 0 := hm axis
    have h2m_ne : 2 * m ≠ 0 := by omega
    have hmid_val : ((2 * a + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) =
        (((a : ℝ) / m) + ((a + 1 : ℝ) / m)) / 2 := by
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
      push_cast; field_simp [hmR]; ring
    by_cases hleft : x axis ≤ ((2 * a + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)
    · refine ihl (Function.update box axis (2 * a, 2 * m)) hcert.1 ?_ ?_
      · intro i
        by_cases hi : i = axis
        · subst hi; simp [h2m_ne]
        · simp [Function.update_of_ne hi, hm i]
      · intro i
        by_cases hi : i = axis
        · subst hi
          simp only [Function.update_self]
          have hlo : ((2 * a : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = (a : ℝ) / (m : ℝ) := by
            have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
            push_cast; field_simp [hmR]
          have hhi : ((2 * a : ℕ) + 1 : ℝ) / ((2 * m : ℕ) : ℝ) =
              ((2 * a + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by push_cast; ring
          exact ⟨by rw [hlo]; exact (hx i).1, by rw [hhi]; exact hleft⟩
        · simp only [Function.update_of_ne hi]; exact hx i
    · refine ihr (Function.update box axis (2 * a + 1, 2 * m)) hcert.2 ?_ ?_
      · intro i
        by_cases hi : i = axis
        · subst hi; simp [h2m_ne]
        · simp [Function.update_of_ne hi, hm i]
      · intro i
        by_cases hi : i = axis
        · subst hi
          simp only [Function.update_self]
          have hhi : (((2 * a + 1 : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) =
              ((a : ℝ) + 1) / (m : ℝ) := by
            have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
            push_cast; field_simp [hmR]; ring
          exact ⟨le_of_not_ge hleft, by rw [hhi]; exact (hx i).2⟩
        · simp only [Function.update_of_ne hi]; exact hx i

/-- Master flat-box soundness theorem: if `allDegsOK ps degs = true` and
`checkBoxTree ps degs (unitBox n) T = true`, then for all `x ∈ [0, 1]^n`,
at least one `p ∈ ps` satisfies `0 < evalPoly p x`! -/
theorem checkBoxTree_sound {n : ℕ} (ps : List (Poly n)) (degs : List (Fin n → ℕ)) (T : BernTree n)
    (hdegs : allDegsOK ps degs = true)
    (hcert : checkBoxTree ps degs (unitBox n) T = true)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ p ∈ ps, 0 < evalPoly p x :=
  checkBoxTree_aux ps degs hdegs (unitBox n) T hcert (fun _ => by simp [unitBox]) x
    (fun i => by simp [unitBox, hx i])

end Kepler.Nli.Engines.BernPoly.Box
