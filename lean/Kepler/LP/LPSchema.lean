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

/-! ## §2 Soundness (Pure `ℤ`/`ℚ` Linear Algebra; `Finset` Summation and Sum Exchange) -/

/-! ### `List.getD` Helpers (Self-Contained, Zero Extra API Dependencies) -/

private theorem getD_cons_zero'.{u} {α : Type u} (a : α) (l : List α) (d : α) :
    (a :: l).getD 0 d = a := rfl

private theorem getD_cons_succ'.{u} {α : Type u} (a : α) (l : List α) (d : α) (k : Nat) :
    (a :: l).getD (k + 1) d = l.getD k d := rfl

/-! ### Bridge Lemmas (Recursive Kernel ↔ `Finset` Sums Over `ℚ`) -/

/-! ### Main Combination Theorems -/

/-! ### Exactness of `10^p` Decimal Scaling -/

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

/-! ### `List.getD` Helpers (Column-Major Variant; Self-Contained) -/

/-! ### Bridge Lemmas (Recursive Kernel ↔ `Finset` Sums Over `ℚ`; Column-Major Mirror of `coreRhsSum_cast` / `coreColSum_cast`) -/

/-! ### Main Combination Theorems (Column-Major) -/

end Kepler.Text.LP
end

/-! ### Section: `LPCert` -/
section
namespace Kepler.Text.LP

open Kepler.LP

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

end LpCaseTree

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

/-! ### §2 Pin-Template Demo (Single-Leaf Toy Example)

Exercises the full pin-construction to leaf-forwarding pipeline on the small column-major
toy LP `exCM` (9 rows + kernel checker). `"toy_t0000"` is an explicit toy identifier not
corresponding to any real archive record; real records supply `check` and `bound` from
their generated `dual_check` / `gamma_lt` proofs. -/

section PinSchemaDemo

end PinSchemaDemo

/-! ## §3 Gap (b): Infeasible-Branch Shell (189 Records) -/

end Kepler.Text.LP
end
