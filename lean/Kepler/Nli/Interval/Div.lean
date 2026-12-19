-- Consolidated from: TskPrelude, Basic, Ball, Div
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-! ### Section: `Basic` -/
section
namespace Kepler.Interval

/-! ## Dyadic rationals: the checked data layer -/

/-- Dyadic rational `⟨m, e⟩ = m · 2^e`（`m e : Int`，不要求规范形；相等是语义上的）。
对 `+ - × Neg` 精确封闭，全部算术落在 `Int`（内核经 `Nat`/GMP 可算）。 -/
structure Dyadic where
  m : Int
  e : Int
  deriving Repr, DecidableEq

namespace Dyadic

/-- Semantics over `Rat`: `m · 2^e`. -/
def toRat (d : Dyadic) : Rat := d.m * 2 ^ d.e

/-- Semantics over `ℝ`: the cast of `toRat`. -/
def toReal (d : Dyadic) : ℝ := d.toRat

instance : Neg Dyadic := ⟨fun d => ⟨-d.m, d.e⟩⟩

/-- Addition: align exponents to their `min` and add integer mantissas. -/
def add (a b : Dyadic) : Dyadic :=
  ⟨a.m * 2 ^ (a.e - min a.e b.e).toNat + b.m * 2 ^ (b.e - min a.e b.e).toNat, min a.e b.e⟩

/-- Multiplication: multiply mantissas, add exponents. -/
def mul (a b : Dyadic) : Dyadic := ⟨a.m * b.m, a.e + b.e⟩

/-! ### Correctness of the arithmetic (`toRat` layer) -/

theorem toRat_neg (d : Dyadic) : toRat (-d) = -toRat d := by
  show toRat ⟨-d.m, d.e⟩ = _
  simp [toRat]

theorem toRat_mk_add (p q : Int) (e₀ : ℤ) :
    toRat ⟨p + q, e₀⟩ = toRat ⟨p, e₀⟩ + toRat ⟨q, e₀⟩ := by
  simp [toRat, Int.cast_add, add_mul]

/-- Alignment lemma: lowering the exponent to `e₀ ≤ d.e` (multiplying the
mantissa by `2^(d.e - e₀)`) does not change the semantics. -/
theorem toRat_align (d : Dyadic) (e₀ : ℤ) (h : e₀ ≤ d.e) :
    toRat ⟨d.m * 2 ^ (d.e - e₀).toNat, e₀⟩ = toRat d := by
  have h1 : ((d.e - e₀).toNat : ℤ) = d.e - e₀ := Int.toNat_of_nonneg (by omega)
  simp only [toRat, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc]
  congr 1
  rw [← zpow_natCast, h1, ← zpow_add₀ (by norm_num : (2 : Rat) ≠ 0), sub_add_cancel]

theorem toRat_add (a b : Dyadic) : toRat (a.add b) = toRat a + toRat b := by
  unfold Dyadic.add
  rw [toRat_mk_add, toRat_align a (min a.e b.e) (min_le_left _ _),
    toRat_align b (min a.e b.e) (min_le_right _ _)]

theorem toRat_mul (a b : Dyadic) : toRat (a.mul b) = toRat a * toRat b := by
  show toRat ⟨a.m * b.m, a.e + b.e⟩ = _
  simp only [toRat, Int.cast_mul]
  rw [zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
  ring

/-! ### Comparison, sign, `min`/`max` -/

/-- Boolean `≤`: align exponents and compare integer mantissas (kernel-decidable). -/
def ble (a b : Dyadic) : Bool :=
  decide (a.m * 2 ^ (a.e - min a.e b.e).toNat ≤ b.m * 2 ^ (b.e - min a.e b.e).toNat)

theorem le_toRat_of_aligned {a b : Dyadic}
    (h : a.m * 2 ^ (a.e - min a.e b.e).toNat ≤ b.m * 2 ^ (b.e - min a.e b.e).toNat) :
    toRat a ≤ toRat b := by
  rw [← toRat_align a (min a.e b.e) (min_le_left _ _),
    ← toRat_align b (min a.e b.e) (min_le_right _ _)]
  simp only [toRat]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr h)
    (le_of_lt (zpow_pos (by norm_num) (min a.e b.e)))

theorem aligned_of_le_toRat {a b : Dyadic} (h : toRat a ≤ toRat b) :
    a.m * 2 ^ (a.e - min a.e b.e).toNat ≤ b.m * 2 ^ (b.e - min a.e b.e).toNat := by
  rw [← toRat_align a (min a.e b.e) (min_le_left _ _),
    ← toRat_align b (min a.e b.e) (min_le_right _ _)] at h
  simp only [toRat] at h
  exact Int.cast_le.mp (le_of_mul_le_mul_right h (zpow_pos (by norm_num) _))

theorem ble_iff (a b : Dyadic) : ble a b = true ↔ toRat a ≤ toRat b := by
  rw [ble, decide_eq_true_eq]
  exact ⟨le_toRat_of_aligned, aligned_of_le_toRat⟩

theorem toRat_lt_of_ble_false {a b : Dyadic} (h : ble a b = false) : toRat b < toRat a := by
  have h' : ¬ toRat a ≤ toRat b := by
    intro hb
    have ht : ble a b = true := (ble_iff a b).mpr hb
    rw [h] at ht
    simp at ht
  exact not_le.mp h'

/-- Semantic `min` on representatives. -/
def dmin (a b : Dyadic) : Dyadic := if ble a b then a else b

/-- Semantic `max` on representatives. -/
def dmax (a b : Dyadic) : Dyadic := if ble a b then b else a

theorem toRat_dmin (a b : Dyadic) : toRat (dmin a b) = min (toRat a) (toRat b) := by
  unfold dmin
  split
  · next h => exact (min_eq_left ((ble_iff a b).mp h)).symm
  · next h =>
      have h' : ble a b = false := by
        cases hb : ble a b <;> simp_all
      exact (min_eq_right (le_of_lt (toRat_lt_of_ble_false h'))).symm

theorem toRat_dmax (a b : Dyadic) : toRat (dmax a b) = max (toRat a) (toRat b) := by
  unfold dmax
  split
  · next h => exact (max_eq_right ((ble_iff a b).mp h)).symm
  · next h =>
      have h' : ble a b = false := by
        cases hb : ble a b <;> simp_all
      exact (max_eq_left (le_of_lt (toRat_lt_of_ble_false h'))).symm

/-- Strict positivity (exact: the sign of a dyadic is the sign of its mantissa,
since `2^e > 0`). -/
def isPos (d : Dyadic) : Bool := decide (0 < d.m)

/-! ### `toReal` bridge -/

theorem toReal_neg (d : Dyadic) : toReal (-d) = -toReal d := by
  simp [toReal, toRat_neg]

theorem toReal_add (a b : Dyadic) : toReal (a.add b) = toReal a + toReal b := by
  simp [toReal, toRat_add]

theorem toReal_mul (a b : Dyadic) : toReal (a.mul b) = toReal a * toReal b := by
  simp [toReal, toRat_mul]

theorem toReal_dmin (a b : Dyadic) : toReal (dmin a b) = min (toReal a) (toReal b) := by
  simp [toReal, toRat_dmin]

theorem toReal_dmax (a b : Dyadic) : toReal (dmax a b) = max (toReal a) (toReal b) := by
  simp [toReal, toRat_dmax]

theorem toReal_def (d : Dyadic) : toReal d = (d.m : ℝ) * (2 : ℝ) ^ d.e := by
  simp [toReal, toRat]

/-- 指数为零时语义即尾数（小案例 `decide`/end-to-end 定理里常用）。 -/
@[simp] theorem toReal_int (m : Int) : toReal ⟨m, 0⟩ = (m : ℝ) := by
  simp [toReal, toRat]

theorem isPos_iff (d : Dyadic) : d.isPos = true ↔ 0 < d.toReal := by
  simp only [isPos, decide_eq_true_eq, toReal, toRat, Rat.cast_mul, Rat.cast_intCast,
    Rat.cast_zpow, Rat.cast_ofNat]
  rw [mul_comm]
  exact Int.cast_pos.symm.trans
    (mul_pos_iff_of_pos_left (zpow_pos (by norm_num : (0 : ℝ) < 2) d.e)).symm

theorem toReal_pos_of_isPos {d : Dyadic} (h : d.isPos = true) : 0 < d.toReal :=
  d.isPos_iff.mp h

/-- Strict boolean `<` (mirror of `ble`; kernel-decidable). -/
def blt (a b : Dyadic) : Bool := !ble b a

theorem blt_iff (a b : Dyadic) : blt a b = true ↔ toRat a < toRat b := by
  unfold blt
  constructor
  · intro h
    have h' : ble b a = false := by simp at h; exact h
    exact toRat_lt_of_ble_false h'
  · intro h
    have h' : ble b a = false := by
      cases hb : ble b a with
      | false => rfl
      | true =>
          have hle := (ble_iff b a).mp hb
          exact absurd h (by linarith)
    simp only [Bool.not_eq_true', h']

/-- Boolean `≤` lifted to `ℝ` (semantic bridge used by the interval-level
transcendental wrappers in `Trans.lean`). -/
theorem ble_toReal {a b : Dyadic} (h : ble a b = true) : a.toReal ≤ b.toReal :=
  Rat.cast_le.mpr ((ble_iff a b).mp h)

theorem blt_toReal {a b : Dyadic} (h : blt a b = true) : a.toReal < b.toReal :=
  Rat.cast_lt.mpr ((blt_iff a b).mp h)

/-- Nonnegativity (exact: the sign of a dyadic is the sign of its mantissa). -/
def isNN (d : Dyadic) : Bool := decide (0 ≤ d.m)

theorem isNN_iff (d : Dyadic) : d.isNN = true ↔ 0 ≤ d.toReal := by
  have hp : (0:ℝ) < (2:ℝ)^d.e := zpow_pos (by norm_num) d.e
  simp only [isNN, decide_eq_true_eq, toReal_def]
  constructor
  · intro h
    exact mul_nonneg (by exact_mod_cast h) (le_of_lt hp)
  · intro h
    rcases le_or_gt 0 d.m with hm | hm
    · exact hm
    · exact absurd (mul_neg_of_neg_of_pos (show ((d.m : ℤ):ℝ) < 0 by exact_mod_cast hm) hp)
        (by linarith)

end Dyadic

/-! ## Real helper lemmas for interval multiplication -/

/-- One-variable corner bound (multiplier on the right): for `y ∈ [c,d]`,
`y·m` lies between the corner products `c·m` and `d·m`. -/
theorem mul_bounds_right {c d y : ℝ} (hc : c ≤ y) (hd : y ≤ d) (m : ℝ) :
    min (c * m) (d * m) ≤ y * m ∧ y * m ≤ max (c * m) (d * m) := by
  rcases le_total 0 m with hm | hm
  · have h1 : c * m ≤ y * m := mul_le_mul_of_nonneg_right hc hm
    have h2 : y * m ≤ d * m := mul_le_mul_of_nonneg_right hd hm
    exact ⟨by rwa [min_eq_left (le_trans h1 h2)], by rwa [max_eq_right (le_trans h1 h2)]⟩
  · have h1 : d * m ≤ y * m := mul_le_mul_of_nonpos_right hd hm
    have h2 : y * m ≤ c * m := mul_le_mul_of_nonpos_right hc hm
    exact ⟨by rwa [min_eq_right (le_trans h1 h2)], by rwa [max_eq_left (le_trans h1 h2)]⟩

/-- One-variable corner bound (multiplier on the left). -/
theorem mul_bounds_left {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (m : ℝ) :
    min (m * a) (m * b) ≤ m * x ∧ m * x ≤ max (m * a) (m * b) := by
  have h := mul_bounds_right ha hb m
  rwa [← mul_comm m a, ← mul_comm m b, ← mul_comm m x] at h

/-- Interval multiplication soundness over `ℝ`: for `x ∈ [a,b]`, `y ∈ [c,d]`,
`x·y` lies between the min and the max of the four corner products. -/
theorem mul_mem_Icc {a b c d x y : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y)
    (hyd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨hxy1, hxy2⟩ := mul_bounds_left hcy hyd x
  obtain ⟨hxc1, hxc2⟩ := mul_bounds_right hax hxb c
  obtain ⟨hxd1, hxd2⟩ := mul_bounds_right hax hxb d
  refine ⟨le_trans ?_ hxy1, le_trans hxy2 ?_⟩
  · exact le_min
      (le_trans (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
        (le_trans (min_le_right _ _) (min_le_left _ _))) hxc1)
      (le_trans (le_min (le_trans (min_le_left _ _) (min_le_right _ _))
        (le_trans (min_le_right _ _) (min_le_right _ _))) hxd1)
  · exact max_le
      (le_trans hxc2 (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))))
      (le_trans hxd2 (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))))

/-! ## Intervals with dyadic endpoints -/

/-- Interval with dyadic endpoints. `lo ≤ hi` is *not* required
(`wf` is an optional check; an empty interval is vacuously sound). -/
structure DInterval where
  lo : Dyadic
  hi : Dyadic
  deriving Repr, DecidableEq

namespace DInterval

/-- Real membership: `lo ≤ x ≤ hi`. -/
def mem (I : DInterval) (x : ℝ) : Prop := I.lo.toReal ≤ x ∧ x ≤ I.hi.toReal

/-- Optional well-formedness check: `lo ≤ hi`. -/
def wf (I : DInterval) : Bool := Dyadic.ble I.lo I.hi

theorem le_toReal_of_wf {I : DInterval} (h : I.wf = true) : I.lo.toReal ≤ I.hi.toReal :=
  Rat.cast_le.mpr ((Dyadic.ble_iff I.lo I.hi).mp h)

/-- Interval addition. -/
def add (I J : DInterval) : DInterval := ⟨I.lo.add J.lo, I.hi.add J.hi⟩

/-- Interval negation. -/
def neg (I : DInterval) : DInterval := ⟨-I.hi, -I.lo⟩

/-- Interval subtraction. -/
def sub (I J : DInterval) : DInterval := I.add J.neg

/-- Interval multiplication: min/max of the four corner products. -/
def mul (I J : DInterval) : DInterval where
  lo := Dyadic.dmin (Dyadic.dmin (I.lo.mul J.lo) (I.lo.mul J.hi))
    (Dyadic.dmin (I.hi.mul J.lo) (I.hi.mul J.hi))
  hi := Dyadic.dmax (Dyadic.dmax (I.lo.mul J.lo) (I.lo.mul J.hi))
    (Dyadic.dmax (I.hi.mul J.lo) (I.hi.mul J.hi))

theorem mem_add {I J : DInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.add J).mem (x + y) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  constructor
  · show Dyadic.toReal (I.lo.add J.lo) ≤ x + y
    rw [Dyadic.toReal_add]
    exact add_le_add hx1 hy1
  · show x + y ≤ Dyadic.toReal (I.hi.add J.hi)
    rw [Dyadic.toReal_add]
    exact add_le_add hx2 hy2

theorem mem_neg {I : DInterval} {x : ℝ} (hx : I.mem x) : I.neg.mem (-x) := by
  obtain ⟨hx1, hx2⟩ := hx
  constructor
  · show Dyadic.toReal (-I.hi) ≤ -x
    rw [Dyadic.toReal_neg]
    exact neg_le_neg hx2
  · show -x ≤ Dyadic.toReal (-I.lo)
    rw [Dyadic.toReal_neg]
    exact neg_le_neg hx1

theorem mem_sub {I J : DInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.sub J).mem (x - y) := by
  rw [sub_eq_add_neg]
  exact mem_add hx (mem_neg hy)

theorem mem_mul {I J : DInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.mul J).mem (x * y) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hlo, hhi⟩ := mul_mem_Icc hx1 hx2 hy1 hy2
  constructor
  · show Dyadic.toReal (Dyadic.dmin (Dyadic.dmin (I.lo.mul J.lo) (I.lo.mul J.hi))
        (Dyadic.dmin (I.hi.mul J.lo) (I.hi.mul J.hi))) ≤ x * y
    rw [Dyadic.toReal_dmin, Dyadic.toReal_dmin, Dyadic.toReal_dmin,
      Dyadic.toReal_mul, Dyadic.toReal_mul, Dyadic.toReal_mul, Dyadic.toReal_mul]
    exact hlo
  · show x * y ≤ Dyadic.toReal (Dyadic.dmax (Dyadic.dmax (I.lo.mul J.lo) (I.lo.mul J.hi))
        (Dyadic.dmax (I.hi.mul J.lo) (I.hi.mul J.hi)))
    rw [Dyadic.toReal_dmax, Dyadic.toReal_dmax, Dyadic.toReal_dmax,
      Dyadic.toReal_mul, Dyadic.toReal_mul, Dyadic.toReal_mul, Dyadic.toReal_mul]
    exact hhi

/-- Interval absolute value: lower bound `hi` if `hi ≤ 0`, else `lo` if
`0 ≤ lo`, else `0`; upper bound `max |lo| |hi|`. -/
def abs (I : DInterval) : DInterval where
  lo := if Dyadic.ble I.hi ⟨0, 0⟩ then -I.hi
        else if Dyadic.ble ⟨0, 0⟩ I.lo then I.lo else ⟨0, 0⟩
  hi := Dyadic.dmax (Dyadic.dmax I.lo (-I.lo)) (Dyadic.dmax I.hi (-I.hi))

theorem mem_abs {I : DInterval} {x : ℝ} (hx : I.mem x) : I.abs.mem |x| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hzero : (⟨0, 0⟩ : Dyadic).toReal = 0 := by
    rw [Dyadic.toReal_def]; norm_num
  have hM : I.abs.hi.toReal =
      max (max I.lo.toReal (-I.lo.toReal)) (max I.hi.toReal (-I.hi.toReal)) := by
    unfold DInterval.abs
    rw [Dyadic.toReal_dmax, Dyadic.toReal_dmax, Dyadic.toReal_dmax,
      Dyadic.toReal_neg, Dyadic.toReal_neg]
  constructor
  · show I.abs.lo.toReal ≤ |x|
    unfold DInterval.abs
    split_ifs with h1 h2
    · have h1' : I.hi.toReal ≤ 0 := by
        have := Dyadic.ble_toReal h1; rwa [hzero] at this
      rw [Dyadic.toReal_neg, abs_of_nonpos (le_trans hx2 h1')]
      linarith
    · have h2' : 0 ≤ I.lo.toReal := by
        have := Dyadic.ble_toReal h2; rwa [hzero] at this
      rw [abs_of_nonneg (le_trans h2' hx1)]
      exact hx1
    · rw [hzero]
      exact abs_nonneg x
  · show |x| ≤ I.abs.hi.toReal
    rw [hM]
    apply abs_le.mpr
    constructor
    · have hM1 : -I.lo.toReal ≤
          max (max I.lo.toReal (-I.lo.toReal)) (max I.hi.toReal (-I.hi.toReal)) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    · have hM2 : I.hi.toReal ≤
          max (max I.lo.toReal (-I.lo.toReal)) (max I.hi.toReal (-I.hi.toReal)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith

/-- Hull (interval union): the smallest interval containing both arguments.
Used by the `ite` guard-straddle union fallback in `IExpr.eval` (the bb_arb
`ufall` semantics): the true value lies in one of the two branches. -/
def hull (I J : DInterval) : DInterval := ⟨Dyadic.dmin I.lo J.lo, Dyadic.dmax I.hi J.hi⟩

theorem mem_hull_left {I J : DInterval} {x : ℝ} (hx : I.mem x) : (I.hull J).mem x := by
  obtain ⟨h1, h2⟩ := hx
  constructor
  · show Dyadic.toReal (Dyadic.dmin I.lo J.lo) ≤ x
    rw [Dyadic.toReal_dmin]
    exact le_trans (min_le_left _ _) h1
  · show x ≤ Dyadic.toReal (Dyadic.dmax I.hi J.hi)
    rw [Dyadic.toReal_dmax]
    exact le_trans h2 (le_max_left _ _)

theorem mem_hull_right {I J : DInterval} {x : ℝ} (hx : J.mem x) : (I.hull J).mem x := by
  obtain ⟨h1, h2⟩ := hx
  constructor
  · show Dyadic.toReal (Dyadic.dmin I.lo J.lo) ≤ x
    rw [Dyadic.toReal_dmin]
    exact le_trans (min_le_right _ _) h1
  · show x ≤ Dyadic.toReal (Dyadic.dmax I.hi J.hi)
    rw [Dyadic.toReal_dmax]
    exact le_trans h2 (le_max_right _ _)

end DInterval

end Kepler.Interval
end

/-! ### Section: `Ball` -/
section
namespace Kepler.Interval

/-! ## Dyadic helpers: alignment (ℝ), subtraction, absolute value -/

namespace Dyadic

/-- Lowering the exponent to `e₀ ≤ d.e` does not change the semantics (ℝ
version of `toRat_align`). -/
theorem toReal_align' (d : Dyadic) (e₀ : ℤ) (h : e₀ ≤ d.e) :
    Dyadic.toReal ⟨d.m * 2 ^ (d.e - e₀).toNat, e₀⟩ = d.toReal := by
  have hr := toRat_align d e₀ h
  simp only [Dyadic.toReal]
  rw [hr]

/-- Semantic subtraction on dyadics (via `add`/`Neg`). -/
def dsub (a b : Dyadic) : Dyadic := a.add (-b)

theorem toReal_dsub (a b : Dyadic) : (a.dsub b).toReal = a.toReal - b.toReal := by
  unfold dsub
  rw [toReal_add, toReal_neg]
  ring

/-- Absolute value on dyadics (mantissa sign flip; kernel-decidable). -/
def absD (d : Dyadic) : Dyadic := ⟨if 0 ≤ d.m then d.m else -d.m, d.e⟩

theorem toReal_absD (d : Dyadic) : (d.absD).toReal = |d.toReal| := by
  have hp : (0:ℝ) < (2:ℝ)^d.e := zpow_pos (by norm_num) d.e
  unfold absD
  split
  · next hm =>
    have h0 : (0:ℝ) ≤ d.toReal := by
      rw [toReal_def]
      exact mul_nonneg (by exact_mod_cast hm) (le_of_lt hp)
    rw [abs_of_nonneg h0]
  · next hm =>
    have hlt : d.m < 0 := Int.lt_of_not_ge hm
    have h0 : d.toReal < 0 := by
      rw [toReal_def]
      exact mul_neg_of_neg_of_pos (by exact_mod_cast hlt) hp
    rw [abs_of_neg h0, toReal_def, toReal_def]
    push_cast
    ring

end Dyadic

/-! ## The midpoint-radius wrapper -/

/-- A dyadic midpoint-radius ball: `c` is the (dyadic) center, `r` the
(dyadic) radius; membership `|x - c.toReal| ≤ r.toReal` is a statement over
`ℝ`.  A negative `r` simply makes the ball (vacuously) empty. -/
structure Ball where
  c : Dyadic
  r : Dyadic
  deriving Repr, DecidableEq

namespace Ball

/-- Real membership: `|x − c| ≤ r`. -/
def mem (b : Ball) (x : ℝ) : Prop := |x - b.c.toReal| ≤ b.r.toReal

/-- The endpoint interval `[c − r, c + r]` of a ball. -/
def toInterval (b : Ball) : DInterval := ⟨b.c.dsub b.r, b.c.add b.r⟩

/-- A ball and its endpoint interval have the same real members. -/
theorem toInterval_mem_iff (b : Ball) (x : ℝ) :
    b.toInterval.mem x ↔ b.mem x := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [show b.toInterval.lo = b.c.dsub b.r from rfl] at h1
    rw [show b.toInterval.hi = b.c.add b.r from rfl] at h2
    rw [Dyadic.toReal_dsub] at h1
    rw [Dyadic.toReal_add] at h2
    show |x - b.c.toReal| ≤ b.r.toReal
    rw [abs_le]
    constructor <;> linarith
  · intro h
    have h2 := abs_le.mp h
    constructor
    · show Dyadic.toReal (b.c.dsub b.r) ≤ x
      rw [Dyadic.toReal_dsub]
      linarith
    · show x ≤ Dyadic.toReal (b.c.add b.r)
      rw [Dyadic.toReal_add]
      linarith

/-! ### Sound ball arithmetic -/

/-- Ball addition (centers and radii add exactly). -/
def add (a b : Ball) : Ball := ⟨a.c.add b.c, a.r.add b.r⟩

theorem mem_add {a b : Ball} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  show |x + y - Dyadic.toReal (a.c.add b.c)| ≤ Dyadic.toReal (a.r.add b.r)
  rw [Dyadic.toReal_add, Dyadic.toReal_add]
  have key : x + y - (a.c.toReal + b.c.toReal)
      = (x - a.c.toReal) + (y - b.c.toReal) := by ring
  rw [key]
  calc |x - a.c.toReal + (y - b.c.toReal)|
      ≤ |x - a.c.toReal| + |y - b.c.toReal| := abs_add_le _ _
    _ ≤ a.r.toReal + b.r.toReal := add_le_add hx hy

/-- Ball negation. -/
def neg (a : Ball) : Ball := ⟨-a.c, a.r⟩

theorem mem_neg {a : Ball} {x : ℝ} (hx : a.mem x) : a.neg.mem (-x) := by
  show |-x - Dyadic.toReal (-a.c)| ≤ a.r.toReal
  rw [Dyadic.toReal_neg]
  have key : -x - -(a.c.toReal) = -(x - a.c.toReal) := by ring
  rw [key, abs_neg]
  exact hx

/-- Ball subtraction. -/
def sub (a b : Ball) : Ball := a.add b.neg

theorem mem_sub {a b : Ball} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  have h := mem_add hx (mem_neg hy)
  rwa [sub_eq_add_neg]

/-- Ball multiplication: radius `r₁·(|c₂| + r₂) + |c₁|·r₂`
(truncation of `|x y − c₁ c₂| ≤ |x−c₁|·|y| + |c₁|·|y−c₂|` with
`|y| ≤ |c₂| + r₂`). -/
def mul (a b : Ball) : Ball where
  c := a.c.mul b.c
  r := (a.r.mul (b.c.absD.add b.r)).add (b.r.mul a.c.absD)

theorem mem_mul {a b : Ball} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  have hx' : |x - a.c.toReal| ≤ a.r.toReal := hx
  have hy' : |y - b.c.toReal| ≤ b.r.toReal := hy
  have haR : (0:ℝ) ≤ a.r.toReal := le_trans (abs_nonneg _) hx'
  have hyb : |y| ≤ |b.c.toReal| + b.r.toReal := by
    have h1 : |y| ≤ |b.c.toReal| + |y - b.c.toReal| := by
      calc |y| = |b.c.toReal + (y - b.c.toReal)| := by ring_nf
        _ ≤ |b.c.toReal| + |y - b.c.toReal| := abs_add_le _ _
    linarith
  show |x * y - Dyadic.toReal (a.c.mul b.c)|
    ≤ Dyadic.toReal ((a.r.mul (b.c.absD.add b.r)).add (b.r.mul a.c.absD))
  simp only [Dyadic.toReal_mul, Dyadic.toReal_add, Dyadic.toReal_absD]
  have key : x * y - a.c.toReal * b.c.toReal
      = (x - a.c.toReal) * y + a.c.toReal * (y - b.c.toReal) := by ring
  rw [key]
  calc |(x - a.c.toReal) * y + a.c.toReal * (y - b.c.toReal)|
      ≤ |(x - a.c.toReal) * y| + |a.c.toReal * (y - b.c.toReal)| := abs_add_le _ _
    _ = |x - a.c.toReal| * |y| + |a.c.toReal| * |y - b.c.toReal| := by
        rw [abs_mul, abs_mul]
    _ ≤ a.r.toReal * (|b.c.toReal| + b.r.toReal) + b.r.toReal * |a.c.toReal| := by
        refine add_le_add ?_ ?_
        · calc |x - a.c.toReal| * |y|
              ≤ |x - a.c.toReal| * (|b.c.toReal| + b.r.toReal) :=
                mul_le_mul_of_nonneg_left hyb (abs_nonneg _)
            _ ≤ a.r.toReal * (|b.c.toReal| + b.r.toReal) :=
                mul_le_mul_of_nonneg_right hx' (by linarith [abs_nonneg y, hyb])
        · calc |a.c.toReal| * |y - b.c.toReal|
              ≤ |a.c.toReal| * b.r.toReal := mul_le_mul_of_nonneg_left hy' (abs_nonneg _)
            _ = b.r.toReal * |a.c.toReal| := by ring

end Ball

/-! ## Conversion from endpoint intervals: exact midpoint and halfwidth -/

namespace DInterval

/-- The midpoint-radius form of an interval: the midpoint `(lo + hi)/2` and
halfwidth `(hi − lo)/2` are exact dyadics (align exponents, then halve by
decrementing the exponent). -/
def midRadius (I : DInterval) : Ball where
  c := ⟨I.lo.m * 2 ^ (I.lo.e - min I.lo.e I.hi.e).toNat
      + I.hi.m * 2 ^ (I.hi.e - min I.lo.e I.hi.e).toNat,
    min I.lo.e I.hi.e - 1⟩
  r := ⟨I.hi.m * 2 ^ (I.hi.e - min I.lo.e I.hi.e).toNat
      - I.lo.m * 2 ^ (I.lo.e - min I.lo.e I.hi.e).toNat,
    min I.lo.e I.hi.e - 1⟩

theorem midRadius_center (I : DInterval) :
    I.midRadius.c.toReal * 2 = I.lo.toReal + I.hi.toReal := by
  have h1 := Dyadic.toReal_align' I.lo (min I.lo.e I.hi.e) (min_le_left _ _)
  have h2 := Dyadic.toReal_align' I.hi (min I.lo.e I.hi.e) (min_le_right _ _)
  show Dyadic.toReal ⟨I.lo.m * 2 ^ (I.lo.e - min I.lo.e I.hi.e).toNat
      + I.hi.m * 2 ^ (I.hi.e - min I.lo.e I.hi.e).toNat,
      min I.lo.e I.hi.e - 1⟩ * 2 = _
  rw [← h1, ← h2, Dyadic.toReal_def, Dyadic.toReal_def, Dyadic.toReal_def]
  dsimp only
  have hz : (2:ℝ)^((min I.lo.e I.hi.e : ℤ) - 1) * 2
      = (2:ℝ)^(min I.lo.e I.hi.e : ℤ) := by
    have h := zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) ((min I.lo.e I.hi.e : ℤ) - 1) 1
    rw [sub_add_cancel] at h
    simpa using h.symm
  rw [mul_assoc, hz]
  push_cast
  ring

theorem midRadius_half (I : DInterval) :
    I.midRadius.r.toReal * 2 = I.hi.toReal - I.lo.toReal := by
  have h1 := Dyadic.toReal_align' I.lo (min I.lo.e I.hi.e) (min_le_left _ _)
  have h2 := Dyadic.toReal_align' I.hi (min I.lo.e I.hi.e) (min_le_right _ _)
  show Dyadic.toReal ⟨I.hi.m * 2 ^ (I.hi.e - min I.lo.e I.hi.e).toNat
      - I.lo.m * 2 ^ (I.lo.e - min I.lo.e I.hi.e).toNat,
      min I.lo.e I.hi.e - 1⟩ * 2 = _
  rw [← h1, ← h2, Dyadic.toReal_def, Dyadic.toReal_def, Dyadic.toReal_def]
  dsimp only
  have hz : (2:ℝ)^((min I.lo.e I.hi.e : ℤ) - 1) * 2
      = (2:ℝ)^(min I.lo.e I.hi.e : ℤ) := by
    have h := zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) ((min I.lo.e I.hi.e : ℤ) - 1) 1
    rw [sub_add_cancel] at h
    simpa using h.symm
  rw [mul_assoc, hz]
  push_cast
  ring

/-- Soundness (endpoints → ball): every member of the interval is in its
midpoint-radius form. -/
theorem mem_midRadius {I : DInterval} {x : ℝ} (h : I.mem x) :
    I.midRadius.mem x := by
  obtain ⟨h1, h2⟩ := h
  have hc := I.midRadius_center
  have hr := I.midRadius_half
  show |x - I.midRadius.c.toReal| ≤ I.midRadius.r.toReal
  rw [abs_le]
  constructor <;> linarith

/-- Soundness (ball → endpoints): every member of the midpoint-radius form is
in the interval (holds unconditionally: for a non-well-formed interval the
ball is vacuous, since the identities force `c ± r = lo/hi`). -/
theorem midRadius_mem {I : DInterval} {x : ℝ} (h : I.midRadius.mem x) :
    I.mem x := by
  have hc := I.midRadius_center
  have hr := I.midRadius_half
  have h2 := abs_le.mp h
  constructor <;> linarith

end DInterval

/-! ## Small pilot cases (kernel `decide` only) -/

-- `[1,2]` has exact midpoint `3/2` and halfwidth `1/2` (dyadics `⟨3,-1⟩` and
-- `⟨1,-1⟩`), computed by kernel `decide`.
theorem exMidRadius :
    (⟨⟨1, 0⟩, ⟨2, 0⟩⟩ : DInterval).midRadius = ⟨⟨3, -1⟩, ⟨1, -1⟩⟩ := by
  decide

-- Ball multiplication demo (kernel `decide`): the product of the ball
-- `1 ± 1/8` with itself is `1 ± 17/64`, since the radius formula gives
-- `1/8·(1 + 1/8) + 1/8·1 = 9/64 + 8/64 = 17/64`.
theorem exBallMul :
    (Ball.mul ⟨⟨1, 0⟩, ⟨1, -3⟩⟩ ⟨⟨1, 0⟩, ⟨1, -3⟩⟩)
      = ⟨⟨1, 0⟩, ⟨17, -6⟩⟩ := by
  decide

end Kepler.Interval
end

/-! ### Section: `Div` -/
section
namespace Kepler.Interval

/-! ## Integer division vs. real division

Lean's division on `ℤ` is Euclidean: `a % b ∈ [0, |b|)` and
`b * (a / b) + a % b = a`, hence `a / b` is the floor of the real quotient
when `b > 0` and its ceiling when `b < 0`. -/

/-- Euclidean division never overshoots the product: `(a / b) * b ≤ a`. -/
theorem Int_ediv_mul_le (a : ℤ) {b : ℤ} (hb : b ≠ 0) : ((a / b : ℤ) : ℝ) * b ≤ a := by
  have h' : (a / b : ℤ) * b + a % b = a := by
    rw [mul_comm]
    exact Int.mul_ediv_add_emod a b
  have hnn : (0:ℝ) ≤ ((a % b : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a hb
  have h1 : (a : ℝ) = ((a / b : ℤ) : ℝ) * b + ((a % b : ℤ) : ℝ) := by exact_mod_cast h'.symm
  linarith

/-- For a positive divisor, `(a / b) + 1` rounds up: `a < ((a / b) + 1) * b`. -/
theorem Int_lt_succ_ediv_mul (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) < (((a / b : ℤ) + 1 : ℤ) : ℝ) * b := by
  have h' : (a / b : ℤ) * b + a % b = a := by
    rw [mul_comm]
    exact Int.mul_ediv_add_emod a b
  have hlt : ((a % b : ℤ) : ℝ) < (b : ℝ) := by
    have := Int.emod_lt a (ne_of_gt hb)
    rw [Int.natAbs_of_nonneg (le_of_lt hb)] at this
    exact_mod_cast this
  have h1 : (a : ℝ) = ((a / b : ℤ) : ℝ) * b + ((a % b : ℤ) : ℝ) := by exact_mod_cast h'.symm
  have h2 : ((a / b : ℤ) : ℝ) * b + b = (((a / b : ℤ) + 1 : ℤ) : ℝ) * b := by
    push_cast
    ring
  linarith

/-- For a negative divisor Euclidean division rounds *towards `+∞`*, so the
useful up-rounding is `a ≤ ((a / b) - 1) * b`. -/
theorem Int_le_subOne_ediv_mul (a : ℤ) {b : ℤ} (hb : b < 0) :
    (a : ℝ) ≤ (((a / b : ℤ) - 1 : ℤ) : ℝ) * b := by
  have h' : (a / b : ℤ) * b + a % b = a := by
    rw [mul_comm]
    exact Int.mul_ediv_add_emod a b
  have hlt : ((a % b : ℤ) : ℝ) < -((b : ℝ)) := by
    have hbabs : b.natAbs = -b := by omega
    have := Int.emod_lt a (ne_of_lt hb)
    rw [hbabs] at this
    exact_mod_cast this
  have h1 : (a : ℝ) = ((a / b : ℤ) : ℝ) * b + ((a % b : ℤ) : ℝ) := by exact_mod_cast h'.symm
  have h2 : ((a / b : ℤ) : ℝ) * b - b = (((a / b : ℤ) - 1 : ℤ) : ℝ) * b := by
    push_cast
    ring
  linarith

/-! ## Real helpers: reciprocal is antitone off zero -/

theorem one_div_le_one_div_neg {a b : ℝ} (hb : b < 0) (h : a ≤ b) : 1 / b ≤ 1 / a := by
  have hp : (0:ℝ) < -b := neg_pos.2 hb
  have h' : -b ≤ -a := neg_le_neg h
  have h2 := one_div_le_one_div_of_le hp h'
  rw [div_neg, div_neg] at h2
  linarith

/-! ## Dyadic floor division at a fixed output granularity -/

namespace Dyadic

/-- One ulp at granularity `out` (the explicit error term of `divFloorQ`). -/
def ulp (out : Int) : Dyadic := ⟨1, out⟩

theorem toReal_ulp (out : Int) : (ulp out).toReal = (2 : ℝ) ^ out := by
  simp [ulp, toReal_def]

/-- Strict negativity (sign of a dyadic = sign of its mantissa). -/
def isNeg (d : Dyadic) : Bool := decide (d.m < 0)

theorem isNeg_iff (d : Dyadic) : d.isNeg = true ↔ d.toReal < 0 := by
  have hp : (0:ℝ) < (2:ℝ)^d.e := zpow_pos (by norm_num) d.e
  simp only [isNeg, decide_eq_true_eq, toReal_def]
  constructor
  · intro h
    exact mul_neg_of_neg_of_pos (by exact_mod_cast h) hp
  · intro h
    rcases lt_trichotomy (d.m : ℝ) 0 with hn | h0 | hp2
    · exact_mod_cast hn
    · rw [h0, zero_mul] at h
      linarith
    · exact absurd (mul_pos hp2 hp) (by linarith)

/-- `divFloorQ a b out = some q` where `q` is the floor of `a / b` at output
granularity `2^out` (see `divFloorQ_spec` for the two-sided error bound).
Fails (`none`) only if `b.m = 0`.  When `a.e - b.e - out ≥ 0` the numerator
mantissa is shifted left as before; otherwise the *divisor* is shifted right
by `2^(b.e + out - a.e)` and floored there (the exact big-integer mantissa
keeps full precision — the result is still a one-ulp floor; this is what
lets the Taylor layers absorb the very negative exponents that interval
division produces).  All arithmetic is in `Int` — kernel-checkable by
`decide`. -/
def divFloorQ (a b : Dyadic) (out : Int) : Option Dyadic :=
  if _hb : b.m ≠ 0 then
    if _hk : 0 ≤ a.e - b.e - out then
      if 0 < b.m then some ⟨a.m * 2 ^ (a.e - b.e - out).toNat / b.m, out⟩
      else some ⟨a.m * 2 ^ (a.e - b.e - out).toNat / b.m - 1, out⟩
    else
      if 0 < b.m then some ⟨a.m / (b.m * 2 ^ (b.e + out - a.e).toNat), out⟩
      else some ⟨a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) - 1, out⟩
  else none

/-- Scaling identity: since `(kn : ℤ) = a.e - out`, the semantics factors as
`(a.m * 2^kn) * 2^out`. -/
theorem toReal_scale (a : Dyadic) (kn : ℕ) (out : Int) (hke : ((kn : Int)) = a.e - out) :
    a.toReal = ((a.m * 2 ^ kn : ℤ) : ℝ) * (2 : ℝ) ^ out := by
  have e1 : ((kn : Int)) + out = a.e := by omega
  have h2 : ((2:ℝ)^a.e) = (2:ℝ)^((kn:ℤ)) * (2:ℝ)^out := by
    rw [← e1, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  have h3 : (2:ℝ)^((kn:ℤ)) = ((2:ℤ)^kn : ℝ) := by
    push_cast
    exact zpow_natCast (2:ℝ) kn
  rw [toReal_def, h2, h3]
  push_cast
  ring

/-- Case analysis on a successful `divFloorQ` (used by `divFloorQ_spec`):
four cases — `0 < b.m` / `b.m < 0` (the mantissa compensated by `- 1`),
each with either the left-shift (`a.e - b.e - out ≥ 0`) or the right-shifted
divisor (`a.e - b.e - out < 0`). -/
theorem divFloorQ_cases {a b : Dyadic} {out : Int} {q : Dyadic}
    (h : divFloorQ a b out = some q) :
    (0 < b.m ∧ 0 ≤ a.e - b.e - out ∧ q = ⟨a.m * 2 ^ (a.e - b.e - out).toNat / b.m, out⟩) ∨
    (b.m < 0 ∧ 0 ≤ a.e - b.e - out ∧
      q = ⟨a.m * 2 ^ (a.e - b.e - out).toNat / b.m - 1, out⟩) ∨
    (0 < b.m ∧ a.e - b.e - out < 0 ∧
      q = ⟨a.m / (b.m * 2 ^ (b.e + out - a.e).toNat), out⟩) ∨
    (b.m < 0 ∧ a.e - b.e - out < 0 ∧
      q = ⟨a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) - 1, out⟩) := by
  unfold divFloorQ at h
  split at h
  · next _hb =>
    split at h
    · next hk =>
      split at h
      · next hpos => exact Or.inl ⟨hpos, hk, (Option.some.inj h).symm⟩
      · next hneg => exact Or.inr (Or.inl ⟨by omega, hk, (Option.some.inj h).symm⟩)
    · next hk =>
      split at h
      · next hpos =>
          exact Or.inr (Or.inr (Or.inl ⟨hpos, by omega, (Option.some.inj h).symm⟩))
      · next hneg =>
          exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, (Option.some.inj h).symm⟩))
  · exact absurd h (by simp)

/-- Exponent bookkeeping: `divFloorQ` always returns exponent `out`. -/
theorem divFloorQ_e {a b : Dyadic} {out : Int} {q : Dyadic}
    (h : divFloorQ a b out = some q) : q.e = out := by
  rcases divFloorQ_cases h with ⟨_, _, hq⟩ | ⟨_, _, hq⟩ | ⟨_, _, hq⟩ | ⟨_, _, hq⟩
  · rw [hq]
  · rw [hq]
  · rw [hq]
  · rw [hq]

/-- **Soundness of `divFloorQ`**: the returned dyadic is a floor of `a / b` at
granularity `2^out`, and `⟨q.m + 1, out⟩` is a ceiling — the gap is one ulp. -/
theorem divFloorQ_spec {a b : Dyadic} {out : Int} {q : Dyadic}
    (h : divFloorQ a b out = some q) :
    q.toReal ≤ a.toReal / b.toReal ∧
      a.toReal / b.toReal ≤ Dyadic.toReal ⟨q.m + 1, out⟩ := by
  have hcases := divFloorQ_cases h
  have hb : b.m ≠ 0 := by
    rcases hcases with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
  have hbne : b.toReal ≠ 0 := by
    rw [toReal_def]
    exact mul_ne_zero (by exact_mod_cast hb) (zpow_ne_zero b.e (by norm_num : (2:ℝ) ≠ 0))
  have hp2 : (0:ℝ) < (2:ℝ)^(out + b.e) := zpow_pos (by norm_num) _
  have hz : (2:ℝ)^out * (2:ℝ)^b.e = (2:ℝ)^(out + b.e) :=
    (zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) out b.e).symm
  -- the shared regrouping step as a linear identity
  have hreg : ∀ (r : Int), Dyadic.toReal ⟨r, out⟩ * b.toReal
      = ((r : ℝ) * (b.m : ℝ)) * (2:ℝ)^(out + b.e) := by
    intro r
    simp only [toReal_def]
    linear_combination (r:ℝ) * (b.m:ℝ) * hz
  rcases hcases with ⟨hpos, hk, hq⟩ | ⟨hneg, hk, hq⟩ | ⟨hpos, hk, hq⟩ | ⟨hneg, hk, hq⟩
  · -- positive divisor, left shift: plain floor
    subst hq
    have hkz : (((a.e - b.e - out).toNat : Int)) = a.e - b.e - out :=
      Int.toNat_of_nonneg hk
    have hAsc : a.toReal = ((a.m * 2 ^ (a.e - b.e - out).toNat : ℤ) : ℝ)
        * (2 : ℝ) ^ (out + b.e) :=
      toReal_scale a _ (out + b.e) (by omega)
    have hbpos : (0:ℝ) < b.toReal := by
      rw [toReal_def]
      exact mul_pos (by exact_mod_cast hpos) (zpow_pos (by norm_num) b.e)
    constructor
    · rw [le_div_iff₀ hbpos, hAsc, hreg]
      exact mul_le_mul_of_nonneg_right
        (Int_ediv_mul_le (a.m * 2 ^ (a.e - b.e - out).toNat) hb) (le_of_lt hp2)
    · rw [div_le_iff₀ hbpos, hAsc, hreg]
      exact mul_le_mul_of_nonneg_right
        (le_of_lt (Int_lt_succ_ediv_mul (a.m * 2 ^ (a.e - b.e - out).toNat) hpos)) (le_of_lt hp2)
  · -- negative divisor, left shift: compensate the ceil rounding by `- 1`
    subst hq
    have hkz : (((a.e - b.e - out).toNat : Int)) = a.e - b.e - out :=
      Int.toNat_of_nonneg hk
    have hAsc : a.toReal = ((a.m * 2 ^ (a.e - b.e - out).toNat : ℤ) : ℝ)
        * (2 : ℝ) ^ (out + b.e) :=
      toReal_scale a _ (out + b.e) (by omega)
    have hbneg : b.toReal < 0 := by
      rw [toReal_def]
      exact mul_neg_of_neg_of_pos (by exact_mod_cast hneg) (zpow_pos (by norm_num) b.e)
    constructor
    · rw [le_div_iff_of_neg hbneg, hAsc, hreg]
      exact mul_le_mul_of_nonneg_right
        (Int_le_subOne_ediv_mul (a.m * 2 ^ (a.e - b.e - out).toNat) hneg) (le_of_lt hp2)
    · rw [div_le_iff_of_neg hbneg, hAsc, hreg]
      have hn1 : (⟨a.m * 2 ^ (a.e - b.e - out).toNat / b.m - 1, out⟩ : Dyadic).m + 1
          = a.m * 2 ^ (a.e - b.e - out).toNat / b.m := by
        show (a.m * 2 ^ (a.e - b.e - out).toNat / b.m - 1) + 1
            = a.m * 2 ^ (a.e - b.e - out).toNat / b.m
        ring
      rw [hn1]
      exact mul_le_mul_of_nonneg_right
        (Int_ediv_mul_le (a.m * 2 ^ (a.e - b.e - out).toNat) hb) (le_of_lt hp2)
  · -- positive divisor, right-shifted divisor: floor of `a.m / (b.m · 2^j)`
    subst hq
    have hbpos : (0:ℝ) < b.toReal := by
      rw [toReal_def]
      exact mul_pos (by exact_mod_cast hpos) (zpow_pos (by norm_num) b.e)
    have hDpos : 0 < b.m * 2 ^ (b.e + out - a.e).toNat :=
      Int.mul_pos hpos (pow_pos (by norm_num : (0:ℤ) < 2) _)
    have hDne : b.m * 2 ^ (b.e + out - a.e).toNat ≠ 0 := ne_of_gt hDpos
    have hj : (((b.e + out - a.e).toNat : Int)) = b.e + out - a.e :=
      Int.toNat_of_nonneg (by omega)
    have hcastD : ((b.m * 2 ^ (b.e + out - a.e).toNat : ℤ) : ℝ)
        = (b.m : ℝ) * (2:ℝ)^((b.e + out - a.e).toNat) := by
      push_cast
      ring
    have hpow : (2:ℝ)^(out + b.e)
        = (2:ℝ)^((b.e + out - a.e).toNat) * (2:ℝ)^a.e := by
      rw [← zpow_natCast, hj, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      congr 1
      omega
    have hA : a.toReal = ((a.m : ℤ) : ℝ) * (2:ℝ)^a.e := toReal_def a
    constructor
    · rw [le_div_iff₀ hbpos, hreg, hpow, hA]
      have h2 : ((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) : ℤ) : ℝ)
          * ((b.m * 2 ^ (b.e + out - a.e).toNat : ℤ) : ℝ) ≤ ((a.m : ℤ) : ℝ) := by
        exact_mod_cast Int_ediv_mul_le a.m hDne
      rw [hcastD] at h2
      calc ((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) : ℤ) : ℝ) * (b.m : ℝ)
            * ((2:ℝ)^((b.e + out - a.e).toNat) * (2:ℝ)^a.e)
          = (((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) : ℤ) : ℝ)
              * ((b.m : ℝ) * (2:ℝ)^((b.e + out - a.e).toNat))) * (2:ℝ)^a.e := by ring
        _ ≤ ((a.m : ℤ) : ℝ) * (2:ℝ)^a.e :=
          mul_le_mul_of_nonneg_right h2 (zpow_nonneg (by norm_num) _)
    · rw [div_le_iff₀ hbpos, hreg, hpow, hA]
      have h2 : ((a.m : ℤ) : ℝ)
          < (((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) + 1 : ℤ)) : ℝ)
            * ((b.m * 2 ^ (b.e + out - a.e).toNat : ℤ) : ℝ) := by
        exact_mod_cast Int_lt_succ_ediv_mul a.m hDpos
      rw [hcastD] at h2
      exact le_of_lt (calc ((a.m : ℤ) : ℝ) * (2:ℝ)^a.e
          < ((((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) + 1 : ℤ)) : ℝ)
              * ((b.m : ℝ) * (2:ℝ)^((b.e + out - a.e).toNat))) * (2:ℝ)^a.e :=
          mul_lt_mul_of_pos_right h2 (zpow_pos (by norm_num) _)
        _ = ((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) + 1 : ℤ) : ℝ) * (b.m : ℝ)
            * ((2:ℝ)^((b.e + out - a.e).toNat) * (2:ℝ)^a.e) := by ring)
  · -- negative divisor, right-shifted divisor: compensate by `- 1`
    subst hq
    have hbneg : b.toReal < 0 := by
      rw [toReal_def]
      exact mul_neg_of_neg_of_pos (by exact_mod_cast hneg) (zpow_pos (by norm_num) b.e)
    have hDneg : b.m * 2 ^ (b.e + out - a.e).toNat < 0 :=
      Int.mul_neg_of_neg_of_pos hneg (pow_pos (by norm_num : (0:ℤ) < 2) _)
    have hDne : b.m * 2 ^ (b.e + out - a.e).toNat ≠ 0 := ne_of_lt hDneg
    have hj : (((b.e + out - a.e).toNat : Int)) = b.e + out - a.e :=
      Int.toNat_of_nonneg (by omega)
    have hcastD : ((b.m * 2 ^ (b.e + out - a.e).toNat : ℤ) : ℝ)
        = (b.m : ℝ) * (2:ℝ)^((b.e + out - a.e).toNat) := by
      push_cast
      ring
    have hpow : (2:ℝ)^(out + b.e)
        = (2:ℝ)^((b.e + out - a.e).toNat) * (2:ℝ)^a.e := by
      rw [← zpow_natCast, hj, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      congr 1
      omega
    have hA : a.toReal = ((a.m : ℤ) : ℝ) * (2:ℝ)^a.e := toReal_def a
    constructor
    · rw [le_div_iff_of_neg hbneg, hreg, hpow, hA]
      have h2 : ((a.m : ℤ) : ℝ)
          ≤ ((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) - 1 : ℤ) : ℝ)
            * ((b.m * 2 ^ (b.e + out - a.e).toNat : ℤ) : ℝ) := by
        exact_mod_cast Int_le_subOne_ediv_mul a.m hDneg
      rw [hcastD] at h2
      calc ((a.m : ℤ) : ℝ) * (2:ℝ)^a.e
          ≤ (((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) - 1 : ℤ) : ℝ)
              * ((b.m : ℝ) * (2:ℝ)^((b.e + out - a.e).toNat))) * (2:ℝ)^a.e :=
          mul_le_mul_of_nonneg_right h2 (zpow_nonneg (by norm_num) _)
        _ = ((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) - 1 : ℤ) : ℝ) * (b.m : ℝ)
            * ((2:ℝ)^((b.e + out - a.e).toNat) * (2:ℝ)^a.e) := by ring
    · rw [div_le_iff_of_neg hbneg, hreg, hpow, hA]
      have hn1 : a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) - 1 + 1
          = a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) := by ring
      rw [hn1]
      have h2 : ((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) : ℤ) : ℝ)
          * ((b.m * 2 ^ (b.e + out - a.e).toNat : ℤ) : ℝ) ≤ ((a.m : ℤ) : ℝ) := by
        exact_mod_cast Int_ediv_mul_le a.m hDne
      rw [hcastD] at h2
      calc ((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) : ℤ) : ℝ) * (b.m : ℝ)
            * ((2:ℝ)^((b.e + out - a.e).toNat) * (2:ℝ)^a.e)
          = (((a.m / (b.m * 2 ^ (b.e + out - a.e).toNat) : ℤ) : ℝ)
              * ((b.m : ℝ) * (2:ℝ)^((b.e + out - a.e).toNat))) * (2:ℝ)^a.e := by ring
        _ ≤ ((a.m : ℤ) : ℝ) * (2:ℝ)^a.e :=
          mul_le_mul_of_nonneg_right h2 (zpow_nonneg (by norm_num) _)

/-- Explicit-error version of `divFloorQ_spec.2`: the truncation error is at
most one ulp at the output granularity. -/
theorem divFloorQ_err {a b : Dyadic} {out : Int} {q : Dyadic}
    (h : divFloorQ a b out = some q) :
    a.toReal / b.toReal - q.toReal ≤ (Dyadic.ulp out).toReal := by
  have h2 := (divFloorQ_spec h).2
  have hq : q.e = out := divFloorQ_e h
  have h3 : Dyadic.toReal ⟨q.m + 1, out⟩ = q.toReal + (Dyadic.ulp out).toReal := by
    rw [Dyadic.toReal_ulp]
    simp only [toReal_def]
    rw [hq]
    push_cast
    ring
  rw [h3] at h2
  linarith

/-- Reciprocal floor at granularity `2^out` (`= divFloorQ 1 b out`). -/
def recipFloor (b : Dyadic) (out : Int) : Option Dyadic := divFloorQ ⟨1, 0⟩ b out

theorem recipFloor_spec {b : Dyadic} {out : Int} {q : Dyadic}
    (h : b.recipFloor out = some q) :
    q.toReal ≤ 1 / b.toReal ∧ 1 / b.toReal ≤ Dyadic.toReal ⟨q.m + 1, out⟩ := by
  have hq : divFloorQ ⟨1, 0⟩ b out = some q := h
  have hspec := divFloorQ_spec hq
  have h1 : (⟨1, 0⟩ : Dyadic).toReal = 1 := by
    rw [toReal_def]
    norm_num
  rw [h1] at hspec
  exact hspec

end Dyadic

/-! ## Interval reciprocal and division -/

namespace DInterval

/-- Reciprocal of an interval: `some` iff the interval's closure misses `0`
(`0 < lo` or `hi < 0`); the image of `[lo, hi]` under `x ↦ 1/x` is
`[1/hi, 1/lo]`, so the endpoints are reciprocal floors of `hi` and `lo`. -/
def recip (I : DInterval) (out : Int) : Option DInterval :=
  if I.lo.isPos = true ∨ I.hi.isNeg = true then
    match I.hi.recipFloor out, I.lo.recipFloor out with
    | some fl, some fu => some ⟨fl, ⟨fu.m + 1, out⟩⟩
    | _, _ => none
  else none

/-- **Soundness of interval reciprocal** (over `ℝ`): if the check succeeds,
every real `y` in the input interval has its reciprocal in the output. -/
theorem recip_sound {I : DInterval} {out : Int} {J : DInterval} {y : ℝ}
    (hy : I.mem y) (h : I.recip out = some J) : J.mem ((1:ℝ) / y) := by
  obtain ⟨hy1, hy2⟩ := hy
  unfold recip at h
  split at h
  · next hcond =>
    rcases hcond with hlo | hhi
    · -- 0 < lo ≤ y ≤ hi
      have hlo' : 0 < I.lo.toReal := (Dyadic.isPos_iff I.lo).mp hlo
      have hy0 : 0 < y := lt_of_lt_of_le hlo' hy1
      cases hh : I.hi.recipFloor out with
      | none => rw [hh] at h; simp at h
      | some fl =>
        cases hl : I.lo.recipFloor out with
        | none => rw [hh, hl] at h; simp at h
        | some fu =>
          rw [hh, hl] at h
          have hJ : ⟨fl, ⟨fu.m + 1, out⟩⟩ = J := by simpa using h
          obtain rfl : J = ⟨fl, ⟨fu.m + 1, out⟩⟩ := hJ.symm
          obtain ⟨hspec1, hspec2⟩ := Dyadic.recipFloor_spec hh
          obtain ⟨hspec1', hspec2'⟩ := Dyadic.recipFloor_spec hl
          constructor
          · exact le_trans hspec1 (one_div_le_one_div_of_le hy0 hy2)
          · exact le_trans (one_div_le_one_div_of_le hlo' hy1) hspec2'
    · -- lo ≤ y ≤ hi < 0
      have hhi' : I.hi.toReal < 0 := (Dyadic.isNeg_iff I.hi).mp hhi
      have hy0 : y < 0 := lt_of_le_of_lt hy2 hhi'
      cases hh : I.hi.recipFloor out with
      | none => rw [hh] at h; simp at h
      | some fl =>
        cases hl : I.lo.recipFloor out with
        | none => rw [hh, hl] at h; simp at h
        | some fu =>
          rw [hh, hl] at h
          have hJ : ⟨fl, ⟨fu.m + 1, out⟩⟩ = J := by simpa using h
          obtain rfl : J = ⟨fl, ⟨fu.m + 1, out⟩⟩ := hJ.symm
          obtain ⟨hspec1, hspec2⟩ := Dyadic.recipFloor_spec hh
          obtain ⟨hspec1', hspec2'⟩ := Dyadic.recipFloor_spec hl
          constructor
          · exact le_trans hspec1 (one_div_le_one_div_neg hhi' hy2)
          · exact le_trans (one_div_le_one_div_neg hy0 hy1) hspec2'
  · exact absurd h (by simp)

/-- Division: `I / J = I * (1/J)`, available whenever `J` misses `0`. -/
def div (I J : DInterval) (out : Int) : Option DInterval :=
  match J.recip out with
  | some r => some (I.mul r)
  | none => none

/-- **Soundness of interval division** (over `ℝ`). -/
theorem div_sound {I J : DInterval} {out : Int} {K : DInterval} {x y : ℝ}
    (h : DInterval.div I J out = some K) (hx : I.mem x) (hy : J.mem y) :
    K.mem (x / y) := by
  unfold DInterval.div at h
  cases hr : J.recip out with
  | none => rw [hr] at h; simp at h
  | some r =>
    rw [hr] at h
    have hK : I.mul r = K := by simpa using h
    obtain rfl : K = I.mul r := hK.symm
    have hyr : r.mem ((1:ℝ) / y) := J.recip_sound hy hr
    have hyz : y ≠ 0 := by
      by_contra hy0
      subst hy0
      obtain ⟨hy1, hy2⟩ := hy
      unfold DInterval.recip at hr
      split at hr
      · next hcond =>
        rcases hcond with hlo | hhi
        · have hlo' := (Dyadic.isPos_iff J.lo).mp hlo
          linarith
        · have hhi' := (Dyadic.isNeg_iff J.hi).mp hhi
          linarith
      · exact absurd hr (by simp)
    have hmul := DInterval.mem_mul hx hyr
    have heq : x / y = x * (1 / y) := by field_simp
    rwa [← heq] at hmul

end DInterval

/-! ## Small pilot cases (kernel `decide` only) -/

-- `1/x` on `[2,4]` at granularity `2^-2`: computes `[1/4, 3/4]`.
theorem exRecip_accept :
    DInterval.recip ⟨⟨2, 0⟩, ⟨4, 0⟩⟩ (-2) = some ⟨⟨1, -2⟩, ⟨3, -2⟩⟩ := by
  decide

-- End-to-end: `1/5 < 1/y` for every real `y ∈ [2,4]`.
theorem exRecip_end_to_end (y : ℝ) (hy1 : (2:ℝ) ≤ y) (hy2 : y ≤ 4) :
    (1:ℝ)/5 < 1/y := by
  have hmem : (⟨⟨2, 0⟩, ⟨4, 0⟩⟩ : DInterval).mem y := by
    constructor
    · show Dyadic.toReal ⟨2, 0⟩ ≤ y
      rw [Dyadic.toReal_int]
      exact_mod_cast hy1
    · show y ≤ Dyadic.toReal ⟨4, 0⟩
      rw [Dyadic.toReal_int]
      exact_mod_cast hy2
  obtain ⟨h1, _⟩ := DInterval.recip_sound hmem exRecip_accept
  have hlo : Dyadic.toReal ⟨1, -2⟩ = 1/4 := by
    rw [Dyadic.toReal_def]
    norm_num
  rw [hlo] at h1
  linarith

-- `x/y` on `[1,2] × [2,4]` at granularity `2^-2`:
-- `recip [2,4] = [1/4, 3/4]`, then `[1,2] * [1/4, 3/4] = [1/4, 3/2]`.
theorem exDiv_accept :
    DInterval.div ⟨⟨1, 0⟩, ⟨2, 0⟩⟩ ⟨⟨2, 0⟩, ⟨4, 0⟩⟩ (-2)
      = some ⟨⟨1, -2⟩, ⟨6, -2⟩⟩ := by
  decide

-- End-to-end: `0 < x/y` for every real `x ∈ [1,2]`, `y ∈ [2,4]`.
theorem exDiv_end_to_end (x y : ℝ) (hx1 : (1:ℝ) ≤ x) (hx2 : x ≤ 2)
    (hy1 : (2:ℝ) ≤ y) (hy2 : y ≤ 4) : 0 < x / y := by
  have hmemI : (⟨⟨1, 0⟩, ⟨2, 0⟩⟩ : DInterval).mem x := by
    constructor
    · show Dyadic.toReal ⟨1, 0⟩ ≤ x
      rw [Dyadic.toReal_int]
      exact_mod_cast hx1
    · show x ≤ Dyadic.toReal ⟨2, 0⟩
      rw [Dyadic.toReal_int]
      exact_mod_cast hx2
  have hmemJ : (⟨⟨2, 0⟩, ⟨4, 0⟩⟩ : DInterval).mem y := by
    constructor
    · show Dyadic.toReal ⟨2, 0⟩ ≤ y
      rw [Dyadic.toReal_int]
      exact_mod_cast hy1
    · show y ≤ Dyadic.toReal ⟨4, 0⟩
      rw [Dyadic.toReal_int]
      exact_mod_cast hy2
  obtain ⟨h1, _⟩ := DInterval.div_sound exDiv_accept hmemI hmemJ
  have hlo : Dyadic.toReal ⟨1, -2⟩ = 1/4 := by
    rw [Dyadic.toReal_def]
    norm_num
  rw [hlo] at h1
  linarith

end Kepler.Interval
end
