-- Consolidated from: LPFarkas, LPCert, LPSchema
module

public import Kepler.LP.ColMajor
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-! ### Section: `LPFarkas` -/
section
namespace Kepler.Text.LP

/-! ## §1 Kernel Data Carrier and Checker (Four-Step Path Step 1) -/

/-- **Farkas 证书核**：解析后的缩放整数行系统 + 非负乘子（语义见模块头
「语义定形」；行 = constraints ∪ bounds ∪ targets，列 = 展开侧平坦
变量编号，`nvars` 为列数）。

不变式（checker 合取项）：三表平行（rows/rhs/mults 等长）+ 每行长
= nvars + 每列加权和为零 + rhs 加权和为负。 -/
structure LpFarkasCore where
  /-- 变量数（列数） -/
  nvars : Nat
  /-- 系数行（10^p 缩放整系数；每行长 = nvars） -/
  rows : List (List Int)
  /-- 右端项（10^p 缩放整数值） -/
  rhs : List Int
  /-- Farkas 乘子（非负由类型承担，HOL num 乘子直译） -/
  mults : List Nat

/-- 列和 `∑_j mⱼ · A[j][i]`（越界读 0；结构递归，内核可求值）。 -/
def coreColSum : List (List Int) → List Nat → Nat → Int
  | [], [], _ => 0
  | [], _ :: _, _ => 0
  | _ :: _, [], _ => 0
  | r :: rs, m :: ms, i => r.getD i 0 * (m : Int) + coreColSum rs ms i

/-- rhs 加权和 `∑_j mⱼ · bⱼ`（越界读 0）。 -/
def coreRhsSum : List Int → List Nat → Int
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | b :: bs, m :: ms => b * (m : Int) + coreRhsSum bs ms

/-- 形状检查：三表平行 + 每行长 = nvars。 -/
def coreShape (d : LpFarkasCore) : Bool :=
  d.rows.length == d.rhs.length && d.rhs.length == d.mults.length &&
    d.rows.all (fun r => r.length == d.nvars)

/-- **Farkas checker 内核**：形状良好 + 每列加权和为零（系数恒等式）+
rhs 加权和为负（`0 ≤ 负数` 矛盾形）。纯 Int 结构递归，decide 可求值。 -/
def farkasCheck (d : LpFarkasCore) : Bool :=
  coreShape d &&
    (List.range d.nvars).all (fun i => coreColSum d.rows d.mults i == 0) &&
    coreRhsSum d.rhs d.mults < 0

/-! ## §2 Soundness (Pure `ℤ`/`ℚ` Linear Algebra; `Finset` Summation and Sum Exchange) -/

/-! ### `List.getD` Helpers (Self-Contained, Zero Extra API Dependencies) -/

private theorem getD_cons_zero'.{u} {α : Type u} (a : α) (l : List α) (d : α) :
    (a :: l).getD 0 d = a := rfl

private theorem getD_cons_succ'.{u} {α : Type u} (a : α) (l : List α) (d : α) (k : Nat) :
    (a :: l).getD (k + 1) d = l.getD k d := rfl

/-! ### Bridge Lemmas (Recursive Kernel ↔ `Finset` Sums Over `ℚ`) -/

/-- 列和桥：内核列和 = 非负乘子加权的列 Finset 和。 -/
theorem coreColSum_cast (rows : List (List Int)) (ms : List Nat) (h : rows.length = ms.length)
    (i : Nat) :
    (coreColSum rows ms i : ℚ) =
      ∑ j ∈ Finset.range rows.length, (ms.getD j 0 : ℚ) * ((rows.getD j []).getD i 0 : ℚ) := by
  induction rows generalizing ms with
  | nil =>
    cases ms with
    | nil => rfl
    | cons m ms => simp at h
  | cons r rs ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have hgoal : (coreColSum (r :: rs) (m :: ms) i : ℚ)
          = ((r.getD i 0 : ℚ) * (m : ℚ)) + (coreColSum rs ms i : ℚ) := by
        simp only [coreColSum]
        push_cast
        rfl
      rw [hgoal, ih ms h, List.length_cons, Finset.sum_range_succ']
      simp only [getD_cons_succ', getD_cons_zero']
      ring

/-- rhs 和桥：内核 rhs 和 = 非负乘子加权的 rhs Finset 和。 -/
theorem coreRhsSum_cast (b : List Int) (ms : List Nat) (h : b.length = ms.length) :
    (coreRhsSum b ms : ℚ) =
      ∑ j ∈ Finset.range b.length, (ms.getD j 0 : ℚ) * (b.getD j 0 : ℚ) := by
  induction b generalizing ms with
  | nil =>
    cases ms with
    | nil => rfl
    | cons m ms => simp at h
  | cons c cs ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have hgoal : (coreRhsSum (c :: cs) (m :: ms) : ℚ)
          = ((c : ℚ) * (m : ℚ)) + (coreRhsSum cs ms : ℚ) := by
        simp only [coreRhsSum]
        push_cast
        rfl
      rw [hgoal, ih ms h, List.length_cons, Finset.sum_range_succ']
      simp only [getD_cons_succ', getD_cons_zero']
      ring

/-! ### Main Combination Theorems -/

/-- **Farkas 组合求值**：形状良好的系统（三表平行）在任何 ℚ 赋值与
可行假设（每行 ≤ rhs）下，非负乘子组合的行和 = 加权列和的点积
≤ 加权 rhs 和。这是 HOL `add_step'` 链（乘子缩放 + 逐条相加 + 逐变量
对消）的整体语义。 -/
theorem farkas_combo_eval (d : LpFarkasCore)
    (hlen : d.rows.length = d.rhs.length ∧ d.rhs.length = d.mults.length)
    (w : Nat → ℚ)
    (hsat : ∀ j < d.rows.length,
      (∑ i ∈ Finset.range d.nvars, ((d.rows.getD j []).getD i 0 : ℚ) * w i)
        ≤ ((d.rhs.getD j 0 : ℚ))) :
    (∑ i ∈ Finset.range d.nvars, (coreColSum d.rows d.mults i : ℚ) * w i)
      ≤ (coreRhsSum d.rhs d.mults : ℚ) := by
  have key : ∀ j ∈ Finset.range d.rows.length,
      (d.mults.getD j 0 : ℚ) * (∑ i ∈ Finset.range d.nvars,
        ((d.rows.getD j []).getD i 0 : ℚ) * w i)
        ≤ (d.mults.getD j 0 : ℚ) * ((d.rhs.getD j 0 : ℚ)) := by
    intro j hj
    exact mul_le_mul_of_nonneg_left (hsat j (Finset.mem_range.mp hj)) (Nat.cast_nonneg _)
  have hsum : ∑ j ∈ Finset.range d.rows.length,
      (d.mults.getD j 0 : ℚ) * (∑ i ∈ Finset.range d.nvars,
        ((d.rows.getD j []).getD i 0 : ℚ) * w i)
      ≤ ∑ j ∈ Finset.range d.rows.length, (d.mults.getD j 0 : ℚ) * ((d.rhs.getD j 0 : ℚ)) :=
    Finset.sum_le_sum key
  have hsum2 : (∑ j ∈ Finset.range d.rows.length,
      (d.mults.getD j 0 : ℚ) * (∑ i ∈ Finset.range d.nvars,
        ((d.rows.getD j []).getD i 0 : ℚ) * w i))
      ≤ (∑ j ∈ Finset.range d.rhs.length, (d.mults.getD j 0 : ℚ) * ((d.rhs.getD j 0 : ℚ))) := by
    rw [← hlen.1]
    exact hsum
  have hlhs : ∑ j ∈ Finset.range d.rows.length,
      (d.mults.getD j 0 : ℚ) * (∑ i ∈ Finset.range d.nvars,
        ((d.rows.getD j []).getD i 0 : ℚ) * w i)
      = ∑ i ∈ Finset.range d.nvars, (coreColSum d.rows d.mults i : ℚ) * w i := by
    have step1 : ∑ j ∈ Finset.range d.rows.length,
        (d.mults.getD j 0 : ℚ) * (∑ i ∈ Finset.range d.nvars,
          ((d.rows.getD j []).getD i 0 : ℚ) * w i)
        = ∑ j ∈ Finset.range d.rows.length, ∑ i ∈ Finset.range d.nvars,
          (d.mults.getD j 0 : ℚ) * (((d.rows.getD j []).getD i 0 : ℚ) * w i) :=
      Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    have step2 : ∑ j ∈ Finset.range d.rows.length, ∑ i ∈ Finset.range d.nvars,
        (d.mults.getD j 0 : ℚ) * (((d.rows.getD j []).getD i 0 : ℚ) * w i)
        = ∑ i ∈ Finset.range d.nvars, ∑ j ∈ Finset.range d.rows.length,
          (d.mults.getD j 0 : ℚ) * (((d.rows.getD j []).getD i 0 : ℚ) * w i) :=
      Finset.sum_comm
    refine step1.trans (step2.trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    have step4 : (∑ j ∈ Finset.range d.rows.length,
        (d.mults.getD j 0 : ℚ) * ((d.rows.getD j []).getD i 0 : ℚ)) * w i
        = ∑ j ∈ Finset.range d.rows.length,
          ((d.mults.getD j 0 : ℚ) * ((d.rows.getD j []).getD i 0 : ℚ)) * w i :=
      Finset.sum_mul _ _ _
    calc ∑ j ∈ Finset.range d.rows.length,
        (d.mults.getD j 0 : ℚ) * (((d.rows.getD j []).getD i 0 : ℚ) * w i)
        = ∑ j ∈ Finset.range d.rows.length,
          ((d.mults.getD j 0 : ℚ) * ((d.rows.getD j []).getD i 0 : ℚ)) * w i :=
          Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      _ = (∑ j ∈ Finset.range d.rows.length,
          (d.mults.getD j 0 : ℚ) * ((d.rows.getD j []).getD i 0 : ℚ)) * w i := step4.symm
      _ = (coreColSum d.rows d.mults i : ℚ) * w i := by
          rw [coreColSum_cast d.rows d.mults (hlen.1.trans hlen.2) i]
  rw [← hlhs, coreRhsSum_cast d.rhs d.mults hlen.2]
  exact hsum2

/-- **Farkas 正确性（主定理）**：checker 通过 ⟹ 该行系统在任何 ℚ 赋值下
不可满足（任一满足全行的赋值导出 `0 ≤ Σ mⱼ bⱼ < 0` 矛盾）。 -/
theorem farkasCheck_sound (d : LpFarkasCore) (h : farkasCheck d = true) (w : Nat → ℚ) :
    ¬ ∀ j < d.rows.length,
      (∑ i ∈ Finset.range d.nvars, ((d.rows.getD j []).getD i 0 : ℚ) * w i)
        ≤ ((d.rhs.getD j 0 : ℚ)) := by
  intro hsat
  have h1 : (d.rows.length == d.rhs.length) = true ∧ (d.rhs.length == d.mults.length) = true ∧
      (d.rows.all (fun r => r.length == d.nvars)) = true ∧
      ((List.range d.nvars).all (fun i => coreColSum d.rows d.mults i == 0) = true) ∧
      coreRhsSum d.rhs d.mults < 0 := by
    simp only [farkasCheck, coreShape, Bool.and_assoc, Bool.and_eq_true_iff,
      decide_eq_true_eq] at h
    exact h
  obtain ⟨hab, hbm, -, hall, hrhs⟩ := h1
  have hlen : d.rows.length = d.rhs.length ∧ d.rhs.length = d.mults.length :=
    ⟨beq_iff_eq.mp hab, beq_iff_eq.mp hbm⟩
  have hcolQ : ∀ i < d.nvars, (coreColSum d.rows d.mults i : ℚ) = 0 := by
    intro i hi
    have hi' := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    rw [beq_iff_eq] at hi'
    rw [hi', Int.cast_zero]
  have hrhsQ : (coreRhsSum d.rhs d.mults : ℚ) < 0 := Int.cast_lt.mpr hrhs
  have hcombo := farkas_combo_eval d hlen w hsat
  have hzero : (∑ i ∈ Finset.range d.nvars, (coreColSum d.rows d.mults i : ℚ) * w i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hcolQ i (Finset.mem_range.mp hi), zero_mul]
  rw [hzero] at hcombo
  exact absurd hrhsQ (not_lt.mpr hcombo)

/-! ### Exactness of `10^p` Decimal Scaling -/

/-- **缩放精确性**：DECIMAL 十进制系数系统（系数 `a/10^p`）与缩放整数
系统（系数 `a`）逐不等式等价——两边同乘 `10^p > 0` 保序。HOL 侧对应
`mul_step` 的整体 `precision_constant` 缩放（prove_flyspeck_lp.hl:331）。 -/
theorem decimal_scale_le_iff {p : Nat} {n : Nat} (A : Nat → ℚ) (b : ℚ) (w : Nat → ℚ) :
    (∑ i ∈ Finset.range n, (A i / (10 : ℚ) ^ p) * w i) ≤ b / (10 : ℚ) ^ p
      ↔ (∑ i ∈ Finset.range n, A i * w i) ≤ b := by
  have hp : (0 : ℚ) < (10 : ℚ) ^ p := by positivity
  have hsumdiv : (∑ i ∈ Finset.range n, (A i / (10 : ℚ) ^ p) * w i)
      = (∑ i ∈ Finset.range n, A i * w i) / (10 : ℚ) ^ p := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  constructor
  · intro h
    rw [hsumdiv, div_le_iff₀ hp] at h
    field_simp at h
    exact h
  · intro h
    rw [hsumdiv, div_le_iff₀ hp]
    field_simp
    exact h

/-- 缩放不可行性推论：整数 checker 通过 ⟹ 10^p 十进制缩放系统同样
不可行（与 LpPrecision p3..p7 的缩放口径衔接见 `farkasCheck_scaled_soundP`）。 -/
theorem farkasCheck_scaled_sound (d : LpFarkasCore) (h : farkasCheck d = true) (p : Nat)
    (w : Nat → ℚ) :
    ¬ ∀ j < d.rows.length,
      (∑ i ∈ Finset.range d.nvars, ((d.rows.getD j []).getD i 0 : ℚ) / (10 : ℚ) ^ p * w i)
        ≤ ((d.rhs.getD j 0 : ℚ) / (10 : ℚ) ^ p) :=
  fun hsat =>
    farkasCheck_sound d h w fun j hj => (decimal_scale_le_iff _ _ _).mp (hsat j hj)

end Kepler.Text.LP

/-! ## §3 Column-Major Kernel (C1.7 B087 Fix)

**Motivation**: Row-major `coreColSum` (§1) traverses all rows for each column `i` and walks
within each row via `r.getD i 0`. On dense instances such as B087 (327 rows × 230 columns,
75,210 cells), kernel checking blew up in memory. This section provides a **column-major**
mirror: coefficients are stored by column (`cols`: `nvars` columns of uniform length equal
to the row count), so each column `i` is located once and multiplied-accumulated in a single
pass `∑ⱼ mⱼ · cols[i][j]`, giving `O(cells)` total work. The mathematical values agree
pointwise with §1 (transposition preserves linear algebra), and soundness bridges into the
same `ℚ`-layer theorems of §2 (`farkasCheckCol_sound` mirrors `farkasCheck_sound`, and
`farkasCheckCol_scaled_sound` reuses `decimal_scale_le_iff` for `10^p` scaling).

**Append-only structure**: Existing §1–§2 definitions and theorems remain frozen; this
section appends a column-major mirror in the same namespace with zero impact on existing
consumers, targeting the same pure-kernel axiom audit (`[propext]`). -/

namespace Kepler.Text.LP

/-! ### Column-Major Data Carrier and Checker (Column-Major Variant of Step 1) -/

/-- **Farkas 证书核（列主序）**：`LpFarkasCore`（行主序）的转置存储。
`cols` = 按列存储的系数表（恰 `nvars` 列，每列等长 = 行数）；
`rhs`/`mults` 仍按行平行（与每列等长一致）。

不变式（checker 合取项，见 `coreShapeCol`/`farkasCheckCol`）：cols 恰
nvars 列 + rhs/mults 按行平行 + 每列长 = 行数 + 每列加权和为零 +
rhs 加权和为负。 -/
structure LpFarkasCoreCol where
  /-- 变量数（列数；= cols 长） -/
  nvars : Nat
  /-- 系数列（10^p 缩放整系数；恰 nvars 列，每列长 = 行数） -/
  cols : List (List Int)
  /-- 右端项（10^p 缩放整数值；按行平行） -/
  rhs : List Int
  /-- Farkas 乘子（非负由类型承担；按行平行） -/
  mults : List Nat

/-- 列乘加 `∑_j mⱼ · a[j]`：单列与乘子表的成对直读结构递归
（与 §1 `coreRhsSum` 同构；任一侧越界读 0）。 -/
def coreColDot : List Int → List Nat → Int
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: as, m :: ms => a * (m : Int) + coreColDot as ms

/-- 列主序列和 `∑_j mⱼ · cols[i][j]`（越界读 0；内核可求值）：第 i 列
一次 `getD` 定位后整列一趟乘加——列内 cons 直读、无行内位置游走，
与行主序 `coreColSum` 同一数学量而求值 O(列位 + 列长）。 -/
def coreColSumCol (cols : List (List Int)) (ms : List Nat) (i : Nat) : Int :=
  coreColDot (cols.getD i []) ms

/-- 形状检查（列主序）：cols 恰 nvars 列 + rhs/mults 按行平行 + 每列
等长（等长值 = 行数 = rhs 长）。 -/
def coreShapeCol (d : LpFarkasCoreCol) : Bool :=
  d.cols.length == d.nvars && d.rhs.length == d.mults.length &&
    d.cols.all (fun c => c.length == d.rhs.length)

/-- **Farkas checker 内核（列主序）**：形状良好 + 每列加权和为零（系数
恒等式）+ rhs 加权和为负（复用 §1 `coreRhsSum`——rhs/mults 按行平行，
与列主序无关）。纯 Int 结构递归，decide 可求值，全检查 O(cells)。 -/
def farkasCheckCol (d : LpFarkasCoreCol) : Bool :=
  coreShapeCol d &&
    (List.range d.nvars).all (fun i => coreColSumCol d.cols d.mults i == 0) &&
    coreRhsSum d.rhs d.mults < 0

/-! ### `List.getD` Helpers (Column-Major Variant; Self-Contained) -/

private theorem getD_mem_self'.{u} {α : Type u} :
    ∀ (l : List α) (i : Nat) (d : α), i < l.length → l.getD i d ∈ l
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => List.Mem.head _
  | a :: t, k + 1, d, hi =>
      List.Mem.tail a (getD_mem_self' t k d (Nat.le_of_succ_le_succ hi))

/-! ### Bridge Lemmas (Recursive Kernel ↔ `Finset` Sums Over `ℚ`; Column-Major Mirror of `coreRhsSum_cast` / `coreColSum_cast`) -/

/-- 列乘加桥：内核列乘加 = 非负乘子加权的 Finset 和（无条件成立——
两侧越界读 0 使 range 取列长即精确）。 -/
theorem coreColDot_cast (a : List Int) (ms : List Nat) :
    (coreColDot a ms : ℚ) =
      ∑ j ∈ Finset.range a.length, (ms.getD j 0 : ℚ) * ((a.getD j 0 : ℚ)) := by
  induction a generalizing ms with
  | nil =>
    cases ms with
    | nil => simp [coreColDot]
    | cons m ms => simp [coreColDot]
  | cons x xs ih =>
    cases ms with
    | nil =>
      simp only [coreColDot]
      rw [List.length_cons, Finset.sum_range_succ']
      simp
    | cons m ms =>
      have hgoal : (coreColDot (x :: xs) (m :: ms) : ℚ)
          = ((x : ℚ) * (m : ℚ)) + (coreColDot xs ms : ℚ) := by
        simp only [coreColDot]
        push_cast
        rfl
      rw [hgoal, ih ms, List.length_cons, Finset.sum_range_succ']
      simp only [getD_cons_succ', getD_cons_zero']
      ring

/-- 列主序列和桥：内核列和 = 非负乘子加权的第 i 列 Finset 和
（`coreColSum_cast` 的列主序镜像；range 取第 i 列自身长——形状良好时
= 行数 = rhs 长）。 -/
theorem coreColSumCol_cast (cols : List (List Int)) (ms : List Nat) (i : Nat) :
    (coreColSumCol cols ms i : ℚ) =
      ∑ j ∈ Finset.range (cols.getD i []).length,
        (ms.getD j 0 : ℚ) * ((cols.getD i []).getD j 0 : ℚ) := by
  simp only [coreColSumCol]
  exact coreColDot_cast _ ms

/-! ### Main Combination Theorems (Column-Major) -/

/-- **Farkas 组合求值（列主序）**：`farkas_combo_eval` 的列主序镜像——
形状良好的列主序系统（rhs/mults 平行、每列长 = rhs 长）在任何 ℚ 赋值与
可行假设（每行 ≤ rhs，行为 `cols[i]` 的第 j 个元素）下，非负乘子组合的
行和 = 加权列和的点积 ≤ 加权 rhs 和。 -/
theorem farkas_combo_evalCol (d : LpFarkasCoreCol)
    (hlen : d.rhs.length = d.mults.length)
    (hcols : ∀ i < d.nvars, (d.cols.getD i []).length = d.rhs.length)
    (w : Nat → ℚ)
    (hsat : ∀ j < d.rhs.length,
      (∑ i ∈ Finset.range d.nvars, ((d.cols.getD i []).getD j 0 : ℚ) * w i)
        ≤ ((d.rhs.getD j 0 : ℚ))) :
    (∑ i ∈ Finset.range d.nvars, (coreColSumCol d.cols d.mults i : ℚ) * w i)
      ≤ (coreRhsSum d.rhs d.mults : ℚ) := by
  have key : ∀ j ∈ Finset.range d.rhs.length,
      (d.mults.getD j 0 : ℚ) * (∑ i ∈ Finset.range d.nvars,
        ((d.cols.getD i []).getD j 0 : ℚ) * w i)
        ≤ (d.mults.getD j 0 : ℚ) * ((d.rhs.getD j 0 : ℚ)) := by
    intro j hj
    exact mul_le_mul_of_nonneg_left (hsat j (Finset.mem_range.mp hj)) (Nat.cast_nonneg _)
  have hsum2 : (∑ j ∈ Finset.range d.rhs.length,
      (d.mults.getD j 0 : ℚ) * (∑ i ∈ Finset.range d.nvars,
        ((d.cols.getD i []).getD j 0 : ℚ) * w i))
      ≤ (∑ j ∈ Finset.range d.rhs.length, (d.mults.getD j 0 : ℚ) * ((d.rhs.getD j 0 : ℚ))) :=
    Finset.sum_le_sum key
  have hlhs : ∑ j ∈ Finset.range d.rhs.length,
      (d.mults.getD j 0 : ℚ) * (∑ i ∈ Finset.range d.nvars,
        ((d.cols.getD i []).getD j 0 : ℚ) * w i)
      = ∑ i ∈ Finset.range d.nvars, (coreColSumCol d.cols d.mults i : ℚ) * w i := by
    have step1 : ∑ j ∈ Finset.range d.rhs.length,
        (d.mults.getD j 0 : ℚ) * (∑ i ∈ Finset.range d.nvars,
          ((d.cols.getD i []).getD j 0 : ℚ) * w i)
        = ∑ j ∈ Finset.range d.rhs.length, ∑ i ∈ Finset.range d.nvars,
          (d.mults.getD j 0 : ℚ) * (((d.cols.getD i []).getD j 0 : ℚ) * w i) :=
      Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    have step2 : ∑ j ∈ Finset.range d.rhs.length, ∑ i ∈ Finset.range d.nvars,
        (d.mults.getD j 0 : ℚ) * (((d.cols.getD i []).getD j 0 : ℚ) * w i)
        = ∑ i ∈ Finset.range d.nvars, ∑ j ∈ Finset.range d.rhs.length,
          (d.mults.getD j 0 : ℚ) * (((d.cols.getD i []).getD j 0 : ℚ) * w i) :=
      Finset.sum_comm
    refine step1.trans (step2.trans ?_)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hNi : (d.cols.getD i []).length = d.rhs.length := hcols i (Finset.mem_range.mp hi)
    have step4 : (∑ j ∈ Finset.range d.rhs.length,
        (d.mults.getD j 0 : ℚ) * ((d.cols.getD i []).getD j 0 : ℚ)) * w i
        = ∑ j ∈ Finset.range d.rhs.length,
          ((d.mults.getD j 0 : ℚ) * ((d.cols.getD i []).getD j 0 : ℚ)) * w i :=
      Finset.sum_mul _ _ _
    calc ∑ j ∈ Finset.range d.rhs.length,
        (d.mults.getD j 0 : ℚ) * (((d.cols.getD i []).getD j 0 : ℚ) * w i)
        = ∑ j ∈ Finset.range d.rhs.length,
          ((d.mults.getD j 0 : ℚ) * ((d.cols.getD i []).getD j 0 : ℚ)) * w i :=
          Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      _ = (∑ j ∈ Finset.range d.rhs.length,
          (d.mults.getD j 0 : ℚ) * ((d.cols.getD i []).getD j 0 : ℚ)) * w i := step4.symm
      _ = (coreColSumCol d.cols d.mults i : ℚ) * w i := by
          rw [coreColSumCol_cast, hNi]
  rw [← hlhs, coreRhsSum_cast d.rhs d.mults hlen]
  exact hsum2

/-- **Farkas 正确性（列主序主定理）**：`farkasCheck_sound` 的列主序镜像、
同一 ℚ 层汇合点——列主序 checker 通过 ⟹ 该系统在任何 ℚ 赋值下不可满足
（任一满足全行的赋值导出 `0 ≤ Σ mⱼ bⱼ < 0` 矛盾；行 = 各列第 j 个元素）。 -/
theorem farkasCheckCol_sound (d : LpFarkasCoreCol) (h : farkasCheckCol d = true)
    (w : Nat → ℚ) :
    ¬ ∀ j < d.rhs.length,
      (∑ i ∈ Finset.range d.nvars, ((d.cols.getD i []).getD j 0 : ℚ) * w i)
        ≤ ((d.rhs.getD j 0 : ℚ)) := by
  intro hsat
  have h1 : (d.cols.length == d.nvars) = true ∧ (d.rhs.length == d.mults.length) = true ∧
      (d.cols.all (fun c => c.length == d.rhs.length)) = true ∧
      ((List.range d.nvars).all (fun i => coreColSumCol d.cols d.mults i == 0) = true) ∧
      coreRhsSum d.rhs d.mults < 0 := by
    simp only [farkasCheckCol, coreShapeCol, Bool.and_assoc, Bool.and_eq_true_iff,
      decide_eq_true_eq] at h
    exact h
  obtain ⟨hcn, hbm, hlen, hall, hrhs⟩ := h1
  have hcols : ∀ i < d.nvars, (d.cols.getD i []).length = d.rhs.length := by
    intro i hi
    have hic : i < d.cols.length := by
      rw [beq_iff_eq.mp hcn]
      exact hi
    have hmem := List.all_eq_true.mp hlen _ (getD_mem_self' d.cols i [] hic)
    rw [beq_iff_eq] at hmem
    exact hmem
  have hcolQ : ∀ i < d.nvars, (coreColSumCol d.cols d.mults i : ℚ) = 0 := by
    intro i hi
    have hi' := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    rw [beq_iff_eq] at hi'
    rw [hi', Int.cast_zero]
  have hrhsQ : (coreRhsSum d.rhs d.mults : ℚ) < 0 := Int.cast_lt.mpr hrhs
  have hcombo := farkas_combo_evalCol d (beq_iff_eq.mp hbm) hcols w hsat
  have hzero : (∑ i ∈ Finset.range d.nvars, (coreColSumCol d.cols d.mults i : ℚ) * w i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hcolQ i (Finset.mem_range.mp hi), zero_mul]
  rw [hzero] at hcombo
  exact absurd hrhsQ (not_lt.mpr hcombo)

/-- 缩放不可行性推论（列主序）：`farkasCheck_scaled_sound` 的列主序镜像，
复用 §2 `decimal_scale_le_iff`——整数列主序 checker 通过 ⟹ 10^p 十进制
缩放系统同样不可行（与 LpPrecision p3..p7 缩放口径衔接）。 -/
theorem farkasCheckCol_scaled_sound (d : LpFarkasCoreCol) (h : farkasCheckCol d = true)
    (p : Nat) (w : Nat → ℚ) :
    ¬ ∀ j < d.rhs.length,
      (∑ i ∈ Finset.range d.nvars, ((d.cols.getD i []).getD j 0 : ℚ) / (10 : ℚ) ^ p * w i)
        ≤ ((d.rhs.getD j 0 : ℚ) / (10 : ℚ) ^ p) :=
  fun hsat =>
    farkasCheckCol_sound d h w fun j hj => (decimal_scale_le_iff _ _ _).mp (hsat j hj)

end Kepler.Text.LP
end

/-! ### Section: `LPCert` -/
section
namespace Kepler.Text.LP

open Kepler.LP

/-- **单条 LP 终端记录的证书语义**（P6-D 形诚实最小形；T2 波落定）。
记录 `id`（形如 `"229367313231_t0000"`，图 id + DFS 终端序）拥有一个
通过内核列主序弱对偶 checker 的整数化对偶证书，且终端条件
`γ = G/D < 12` 成立（D > 0 由 checker 合取项 `checkDualCMTBase` 承担）。
见证形状 = 重跑产物模块（`socert.py --col-major`）的 `(lp, d, Y, D, G)`
五元组，PilotCM204880136538.lean 在库样板同构。

保真缺口（在案，随接线波消除）：本谓词对 `id` 不敏感（任何合格证书
见证任何记录）——与 §2a `CertifiedIneqHolds` else-True 回落同型的
静默退化风险。设防 = 闭合纪律：叶闭合只准走该记录自己的重跑产物
模块转发（`Kepler.LP.T<id 消毒>` 的 `bound`），不准跨记录借用见证；
量产接线波落「记录 ↔ 产物模块」恒等钉定后，此缺口收敛为零。
-- NEEDS: ①记录级钉定（id ↔ lp 数据恒等，随重跑发射波）；
②12 阈的 Flyspeck 终端语义（`scriptL > 12`）与 `LpIneqs`/覆盖桥的
接口级语义桥（HOL formal_lp 链，Assembly §2d' 记账）。 -/
def LpTerminalCertified (_id : String) : Prop :=
  ∃ (lp : LPCM) (d : ℕ) (Y : List Int) (D : ℕ) (G : Int),
    checkDualCMTF lp d (ITree.ofList Y d) Y D G = true ∧
      (G : Int) < 12 * (D : Int)

/-- **单条 infeasible 终端记录的证书语义**（PLACEHOLDER(LP-infeas)）。
189 条 infeasible 终端（easy 41 + hard 148）的 Flyspeck 证书支 =
该分支 LP 无可行点（对偶 Farkas 形），现行内核 checker
（`checkDualCMTF`）只验上界形、无不可行性通道，故本波无法给出
非平凡语义而不新造机制——与 §2a `PackIneqDefA := True` 同款占位，
退化防线在案：**不得**经占位平凡闭合为「已证」口径（量产不可行性
证书波落形后逐条真化）。
2026-10-12 DEF-FIX 真语义化（章程 lp-infeas-deffix.md）：体已换
`∃ c : LpFarkasCore, farkasCheck c = true`（内核下沉件
Kepler.Text.LP.LPFarkas），闸 DEF-FIX。
-- NEEDS: 不可行性证书通道（Farkas/对偶不可行形，重跑波定形）。 -/
def LpTerminalInfeasibleCertified (_id : String) : Prop := ∃ c : LpFarkasCore, farkasCheck c = true

/-- 注册表量化：清单中每条记录的 bound 形证书成立（清单 = 定义域，
T1 折算；退化防线同上——不得借 `LpTerminalCertified` 的 id 无关性
跨记录套用见证）。 -/
def AllLpTerminalCertified (ids : List String) : Prop :=
  ∀ id ∈ ids, LpTerminalCertified id

/-- 注册表量化（infeasible 形；退化防线同 `LpTerminalInfeasibleCertified`）。 -/
def AllLpTerminalInfeasibleCertified (ids : List String) : Prop :=
  ∀ id ∈ ids, LpTerminalInfeasibleCertified id

end Kepler.Text.LP
end

/-! ### Section: `LPSchema` -/
section
namespace Kepler.Text.LP

open Kepler.LP

/-! ## §0 Canonical Record Identifiers -/

/-- 左补零到至少 4 位（fuel 版；`ti < 43078 < 2^16`，fuel 8 富余）。 -/
def lpPad4Aux : Nat → String → String
  | 0, s => s
  | k + 1, s => if 4 ≤ s.length then s else lpPad4Aux k ("0" ++ s)

/-- `ti` 的 4 位零填充十进制（`"%04d"` 语义；≥5 位自然溢出不截断）。 -/
def lpPad4 (n : Nat) : String := lpPad4Aux 8 (String.ofList (Nat.toDigits 10 n))

/-- 规范记录 id：`"<graphId>_t<ti:04d>"`，与 `gen_lp_skeleton.py` 的
`f"{hid}_t{ti:04d}"` 逐字符同构。 -/
def lpRecordId (graphId : String) (ti : Nat) : String := graphId ++ "_t" ++ lpPad4 ti

/-- 去掉字符表中全部 `_`（Python `str.replace("_", "")` 的字符表实现，
结构递归内核可求值）。 -/
def lpDropUnderscoreCs : List Char → List Char
  | [] => []
  | '_' :: t => lpDropUnderscoreCs t
  | c :: t => c :: lpDropUnderscoreCs t

/-- 首个单空格 token 的字符表（第一个 `' '` 即止；生成侧不变量：hypermap
串不以空格开头、token 单空格分隔）。 -/
def lpFirstTokenCs : List Char → List Char
  | [] => []
  | ' ' :: _ => []
  | c :: t => c :: lpFirstTokenCs t

/-- 图 id：hypermap 串的首 token 去下划线，与
`gen_lp_skeleton.py :: hypermap_id`（`hs.replace("_", "").split()[0]`）同构
（去 `_` 与分词可交换：`_` ≠ 空格，删 `_` 不动分词位置）。 -/
def lpHypermapId (hs : String) : String :=
  String.ofList (lpDropUnderscoreCs (lpFirstTokenCs hs.toList))

private theorem toDigits10_3 : Nat.toDigits 10 3 = ['3'] := by
  rw [Nat.toDigits_of_lt_base (by omega)]; simp

private theorem toDigits10_42 : Nat.toDigits 10 42 = ['4', '2'] := by
  rw [Nat.toDigits_eq_ite (by omega)]
  simp [Nat.toDigits_of_lt_base (show 4 < 10 by omega)]

private theorem toDigits10_43077 : Nat.toDigits 10 43077 = ['4', '3', '0', '7', '7'] := by
  have h4 : Nat.toDigits 10 4 = ['4'] := by rw [Nat.toDigits_of_lt_base (by omega)]; simp
  have h43 : Nat.toDigits 10 43 = ['4', '3'] := by
    rw [Nat.toDigits_eq_ite (by omega)]; simp [h4]
  have h430 : Nat.toDigits 10 430 = ['4', '3', '0'] := by
    rw [Nat.toDigits_eq_ite (by omega)]; simp [h43]
  have h4307 : Nat.toDigits 10 4307 = ['4', '3', '0', '7'] := by
    rw [Nat.toDigits_eq_ite (by omega)]; simp [h430]
  rw [Nat.toDigits_eq_ite (by omega)]; simp [h4307]

/-- 对账演示：4 位零填充的三个边界（0 / 两位数 / 5 位溢出）。 -/
theorem lpPad4_demo0 : lpPad4 0 = "0000" := by
  simp [lpPad4, Nat.toDigits_zero, lpPad4Aux]; decide
theorem lpPad4_demo42 : lpPad4 42 = "0042" := by
  simp [lpPad4, toDigits10_42, lpPad4Aux]; decide
theorem lpPad4_demo43077 : lpPad4 43077 = "43077" := by
  simp [lpPad4, toDigits10_43077, lpPad4Aux]; decide

/-- 对账演示（真实注册表头两条）：规范 id 复现 LPIds/LPLeaf 的真实 id——
`"229367313231_t0000"` = LPLeafEasy00.lean:18 首叶、
`"234511714565_t0000"` = LPIds.lean:19 首条 infeas。 -/
theorem lpRecordId_demo_easy : lpRecordId "229367313231" 0 = "229367313231_t0000" := by
  simp [lpRecordId, lpPad4_demo0]
theorem lpRecordId_demo_infeas : lpRecordId "234511714565" 0 = "234511714565_t0000" := by
  simp [lpRecordId, lpPad4_demo0]

/-- 对账演示：`lpHypermapId` 的分词与去下划线语义。 -/
theorem lpHypermapId_demo : lpHypermapId "123456789 12_34 5" = "123456789" := rfl

/-! ## §1 Gap (c): Split-Tree Data Schema (Direct Port of HOL `lp_certificate.hl`) -/

/-- 不等式族实例 = HOL `constraint_type = string * int list * int64 list`
的直译：族名 + 实例下标 + int64×10^p 精确整数乘子（`Int` ⊇ int64 无损；
乘子已含 10^precision 缩放，`precision` 在终端级记录）。 -/
structure LpIneqInst where
  /-- 不等式族名（如 `"y1_def"` / `"azim_sum"` / `"ineq107"`；HOL `get_ineqs` 键） -/
  family : String
  /-- 该族的实例下标（HOL `select_all` 选择子） -/
  indices : List Int
  /-- int64 精确整数乘子（HOL `transform_le_ineq` 的系数） -/
  coeffs : List Int

/-- 精度 p ∈ 3..7（HOL `precision_constant = 10^precision`；实测分布
scout §1.2：easy_1 {3:493, 4:488, 5:17, 6:2}、hard_2 {3:1, 4:15, 5:1}）。
若全量扫描发现出域 p，属 schema 修订事件（冻结波裁决），勿私自加构造子。 -/
inductive LpPrecision where
  | p3 | p4 | p5 | p6 | p7

namespace LpPrecision
/-- p 的自然数值。 -/
def toNat : LpPrecision → Nat
  | .p3 => 3 | .p4 => 4 | .p5 => 5 | .p6 => 6 | .p7 => 7
end LpPrecision

/-- 终端 case = HOL `terminal_case` 直译。 -/
structure LpTerminalCase where
  /-- 精度 p（3..7） -/
  precision : LpPrecision
  /-- 该终端 LP 是否不可行（true → Farkas 支，C1b 通道 + infeas 段） -/
  infeasible : Bool
  /-- 主约束（族实例列表） -/
  constraints : List LpIneqInst
  /-- 目标变量（HOL `target_variables`） -/
  targetVariables : List LpIneqInst
  /-- 变量界（HOL `variable_bounds`） -/
  variableBounds : List LpIneqInst

/-- split 型 = HOL `verify_lp_case` 的十支字符串分发表冻结为类型
（prove_flyspeck_lp.hl :880-902：tri/quad/pent/hex/edge/218/236/mid/high/
add_big；`218`/`236` 以 `s` 前缀合法定名）。 -/
inductive LpSplitType where
  | tri | quad | pent | hex | edge | s218 | s236 | mid | high | addBig

namespace LpSplitType
/-- HOL 侧字符串名（往返见 `ofName_name`）。 -/
def name : LpSplitType → String
  | .tri => "tri"     | .quad => "quad"
  | .pent => "pent"   | .hex => "hex"
  | .edge => "edge"   | .s218 => "218"
  | .s236 => "236"    | .mid => "mid"
  | .high => "high"   | .addBig => "add_big"

/-- 字符串 → 型（HOL/parse_lpcert 的 dispatch 键；未知名 `none`——
灌装批遇到即停，不得静默归类）。 -/
def ofName? : String → Option LpSplitType
  | "tri" => some .tri     | "quad" => some .quad
  | "pent" => some .pent   | "hex" => some .hex
  | "edge" => some .edge   | "218" => some .s218
  | "236" => some .s236    | "mid" => some .mid
  | "high" => some .high   | "add_big" => some .addBig
  | _ => none

/-- 往返定理：十型字符串分发表的完备性（每型 `rfl`）。 -/
theorem ofName_name (t : LpSplitType) : ofName? t.name = some t := by
  cases t <;> rfl
end LpSplitType

/-- split 节点 = HOL `split_case` 直译。 -/
structure LpSplitNode where
  /-- split 型 -/
  splitType : LpSplitType
  /-- split 面（顶点/边 id；HOL `split_face : int list`） -/
  splitFace : List Int

/-- 证书树 = HOL `lp_certificate_case` 直译：终端叶，或 split 节点 +
子 case 列表。非空性为生成侧纪律（HOL/本类型均不强制，与 Marshal 同形）；
灌装批生成器须断言 split 子列表非空。 -/
inductive LpCaseTree where
  /-- 终端叶 -/
  | terminal : LpTerminalCase → LpCaseTree
  /-- split 节点 + 子 case 列表（HOL `Lp_split of split_case * list`） -/
  | split : LpSplitNode → List LpCaseTree → LpCaseTree

namespace LpCaseTree

/-- DFS 终端序枚举：`(ti, 终端载荷)` 表，`ti` = 全树 DFS 前序的终端序号
（与 `gen_lp_skeleton.py :: collect_flags` 的枚举序一致——记录 id 的
`t%04d` 分量由此定义）。**单一 DFS 同源枚举**：旗标/计数/取载全部由本表
定义性派生（见 `flags`/`countTerminals`/`terminalAt`），天然对齐无漂移。 -/
def dfsTerminals (t : LpCaseTree) : List (Nat × LpTerminalCase) :=
  go t 0
where
  /-- 单棵子树的 DFS（`i` = 进入时的终端计数起点） -/
  go : LpCaseTree → Nat → List (Nat × LpTerminalCase)
    | .terminal c, i => [(i, c)]
    | .split _ cs, i => goList cs i
  /-- 兄弟列表的 DFS（ti 随已枚举终端数推进） -/
  goList : List LpCaseTree → Nat → List (Nat × LpTerminalCase)
    | [], _ => []
    | c :: rest, i => go c i ++ goList rest (i + (go c i).length)

/-- infeasible 旗标表（= `collect_flags` 直译；第 i 项即 `ti = i` 的旗标）。 -/
def flags (t : LpCaseTree) : List Bool :=
  t.dfsTerminals.map (fun p => p.2.infeasible)

/-- 终端计数（HOL `count_terminals` 对应量；定义性 = `flags.length`）。 -/
def countTerminals (t : LpCaseTree) : Nat := t.flags.length

/-- 不可行终端计数（G1/G7 的 189 对账口径）。 -/
def countInfeasible (t : LpCaseTree) : Nat := t.flags.countP (fun b => b)

/-- `ti` → 终端载荷（越界 `none`；记录 id ↔ 树位的对账接口）。 -/
def terminalAt (t : LpCaseTree) (i : Nat) : Option LpTerminalCase :=
  (t.dfsTerminals[i]?).map (fun p => p.2)

/-- `ti` → 规范记录 id（越界 `none`；图 × DFS 序 ↔ id 的对账函数）。 -/
def recordIdAt (graphId : String) (t : LpCaseTree) (i : Nat) : Option String :=
  if i < t.countTerminals then some (lpRecordId graphId i) else none

/-- 单一 DFS 派生的对账不变量：旗标表长度 = 终端计数（定义性成立；
本定理名供灌装批审计引用）。 -/
theorem flags_length (t : LpCaseTree) : t.flags.length = t.countTerminals := rfl

end LpCaseTree

/-- 每图证书 = HOL `lp_certificate` 直译。 -/
structure LpGraphCert where
  /-- hypermap 串（图 L 的编码；首空白 token 去 `_` = 图 id，
  `lpHypermapId` 同构） -/
  hypermapString : String
  /-- 根 case（终端或 split 树） -/
  rootCase : LpCaseTree

/-! ### §1 Tree Schema Demo (All `rfl`; Toy Quad, Not a Real Graph)

Five-way disjunction form of HOL `split4_lemma`: a quad node with five terminal branches
(branch `ti = 3` infeasible), checking counts, flags, indexed access, and canonical IDs. -/

section TreeSchemaDemo

def toyQuadChildren : List LpCaseTree :=
  [.terminal ⟨.p4, false, [], [], []⟩,
   .terminal ⟨.p4, false, [], [], []⟩,
   .terminal ⟨.p4, false, [], [], []⟩,
   .terminal ⟨.p4, true, [], [], []⟩,
   .terminal ⟨.p4, false, [], [], []⟩]

def toyQuad : LpCaseTree := .split ⟨.quad, [1, 2, 3, 4]⟩ toyQuadChildren

theorem toyQuad_count : toyQuad.countTerminals = 5 := rfl
theorem toyQuad_infeas : toyQuad.countInfeasible = 1 := rfl
theorem toyQuad_flags : toyQuad.flags = [false, false, false, true, false] := rfl
theorem toyQuad_at3 : toyQuad.terminalAt 3 = some ⟨LpPrecision.p4, true, [], [], []⟩ := rfl
theorem toyQuad_at9 : toyQuad.terminalAt 9 = none := rfl
theorem toyQuad_idAt3 : toyQuad.recordIdAt "toygraph" 3 = some "toygraph_t0003" := by
  simp [LpCaseTree.recordIdAt, toyQuad_count, lpRecordId, lpPad4, toDigits10_3, lpPad4Aux]
  decide
theorem toyQuad_idAt9 : toyQuad.recordIdAt "toygraph" 9 = none := rfl
theorem toyQuad_flags_length : toyQuad.flags.length = toyQuad.countTerminals := rfl

end TreeSchemaDemo

/-! ## §2 Gap (b): Record-Level Pinning (ID-Indexed Certified Wrapper) -/

/-- **单条 bound 终端记录的认证包装**（缺口 (b) 钉定机制；LPCert :52-59
在案缺口的 schema 消解）。记录 id 是类型的索引位：跨记录借见证 = 产物
模块发射时的类型错误，id 不再是可自由套用的谓词参数。

对账字段：`graphId`/`ti`（图 id × DFS 终端序）+ `idCanonical`（id = 规范
推导值，decide 闭合）把记录钉到「图 × 树位」，与 §1 `recordIdAt` 同一口径。
载荷字段 = socert `--col-major` 产物五元组 `(lp, d, Y, D, G)` 原样
（PilotCM204880136538 字段名）+ 两个已证合取项（`check` = 产物
`dual_check`、`bound` = 产物 `gamma_lt`）。 -/
structure LpTerminalPin (id : String) where
  /-- 图 id（hypermap 首 token 去 `_`，`lpHypermapId` 同构） -/
  graphId : String
  /-- DFS 终端序（记录 id 的 `t%04d` 分量） -/
  ti : Nat
  /-- id 规范性钉定：id = `"<graphId>_t<ti:04d>"`（产物模块发射时
  decide 闭合；id 与 graph/ti 任一写错即拒） -/
  idCanonical : id = lpRecordId graphId ti
  /-- 终端 LP（列主序；socert `--col-major` 的 `lp : LPCM`） -/
  lp : LPCM
  /-- 对偶树深（`2^d ≥ b.length`） -/
  d : Nat
  /-- 整数化对偶向量（`y = Y/D`） -/
  Y : List Int
  /-- 整数化分母 -/
  D : Nat
  /-- 上界分子（`γ = G/D`） -/
  G : Int
  /-- 内核列主序弱对偶 checker 合取项（产物模块 `dual_check`） -/
  check : checkDualCMTF lp d (ITree.ofList Y d) Y D G = true
  /-- 终端条件 `γ < 12`（产物模块 `gamma_lt`） -/
  bound : (G : Int) < 12 * (D : Int)

/-- **钉定形单条语义谓词**（灌装波的叶闭合目标形；冻结陈述
`LpTerminalCertified` 的钉定升级）。 -/
def LpTerminalCertifiedPinned (id : String) : Prop := Nonempty (LpTerminalPin id)

/-- 钉定形 → 冻结陈述的转发（叶闭合单行；43,078 叶的机械改写目标，
模板见模块头手册第 3 步）。 -/
theorem LpTerminalPin.toCertified {id : String} (p : LpTerminalPin id) :
    LpTerminalCertified id :=
  ⟨p.lp, p.d, p.Y, p.D, p.G, p.check, p.bound⟩

/-- 谓词形转发（`LpTerminalCertifiedPinned` 的消费位，LPAll 级升级用）。 -/
theorem LpTerminalCertifiedPinned.toCertified {id : String}
    (h : LpTerminalCertifiedPinned id) : LpTerminalCertified id := by
  obtain ⟨p⟩ := h
  exact p.toCertified

/-- 注册表量化（钉定形；镜像 `LPCert.AllLpTerminalCertified`）。 -/
def AllLpTerminalCertifiedPinned (ids : List String) : Prop :=
  ∀ id ∈ ids, LpTerminalCertifiedPinned id

/-- 量化转发：钉定形注册表 → 冻结注册表（灌装批的验收面）。 -/
theorem AllLpTerminalCertifiedPinned.toCertified {ids : List String}
    (h : AllLpTerminalCertifiedPinned ids) : AllLpTerminalCertified ids :=
  fun id hid => (h id hid).toCertified

/-! ### §2 Pin-Template Demo (Single-Leaf Toy Example)

Exercises the full pin-construction to leaf-forwarding pipeline on the small column-major
toy LP `exCM` (9 rows + kernel checker). `"toy_t0000"` is an explicit toy identifier not
corresponding to any real archive record; real records supply `check` and `bound` from
their generated `dual_check` / `gamma_lt` proofs. -/

section PinSchemaDemo

def toyPin : LpTerminalPin "toy_t0000" where
  graphId := "toy"
  ti := 0
  idCanonical := by simp [lpRecordId, lpPad4_demo0]
  lp := exCM
  d := 2
  Y := [1, 1]
  D := 3
  G := 9
  check := exCM_flat_check
  bound := by decide

/-- 全链演示：钉定包装 → 冻结陈述的单行转发（= 真实叶的闭合形）。 -/
theorem toyPin_demo : LpTerminalCertified "toy_t0000" := toyPin.toCertified

end PinSchemaDemo

/-! ## §3 Gap (b): Infeasible-Branch Shell (189 Records) -/

/-- **infeasible 记录的钉定外壳**（C1b 波 = scout G1 通道的 id 机制
预制件）。Farkas 形 checker 在 Lean 侧是新机制，其谓词形状由 C1b 定形后
作 `check` 参数注入；钉定机制（id 类型索引 + graph/ti 对账 + 字面量
decide）与 bound 支（§2）完全同构，避免 C1b 另造第二套 id 机制。

用法（C1b 收口路径，四步）：
1. 定义内核 Farkas checker 与数据载体（`data` 形如 §2 五元组 + 射线载荷）；
2. 别名定形：`def LpTerminalInfeasiblePin (id : String) :=
     LpInfeasPin id <data> <checker谓词>`；
3. 真语义替换 `LPCert.LpTerminalInfeasibleCertified` 的平凡占位
  （改动落在 LPCert 冻结文件，须编排者拍板——陈述面不动、只换定义体）；
4. 转发/量化件照 §2 镜像（`toCertified` 两枚 + 注册表量化两枚）。 -/
structure LpInfeasPin (id : String) (data : Type) (check : data → Prop) where
  /-- 图 id -/
  graphId : String
  /-- DFS 终端序 -/
  ti : Nat
  /-- id 规范性钉定（同 `LpTerminalPin.idCanonical`） -/
  idCanonical : id = lpRecordId graphId ti
  /-- Farkas 证书数据（C1b 定形；预计为整数化对偶射线 + 线性条件组
  载体，具体形状 C1b 定） -/
  cert : data
  /-- C1b 定形的内核 checker 合取项 -/
  hcheck : check cert

/-- 钉定形 infeasible 语义谓词（C1b 定形 `data`/`check` 后即用；
到冻结陈述 `LpTerminalInfeasibleCertified` 的升级件待真语义落地后镜像
§2——占位是平凡的，升级件的验收口径 = 非平凡性，见 LPCert 退化防线）。 -/
def LpTerminalInfeasibleCertifiedPinned (id : String) (data : Type)
    (check : data → Prop) : Prop := Nonempty (LpInfeasPin id data check)

end Kepler.Text.LP
end
