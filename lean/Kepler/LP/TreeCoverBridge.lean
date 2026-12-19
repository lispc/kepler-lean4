-- Consolidated from: LPCoverBridge, FamIndex, TreeCoverBridge
module

public import Kepler.Graphs.GoodList.GoodListDefs
public import Kepler.LP.Farkas.TermBound
public import Kepler.LP.LPRecipeG5Bridge
public import Kepler.LP.LPSchema
public import Kepler.Text.Capstone
public import Kepler.Text.Local.Scs.MainEstimate

@[expose] public section

/-! ### Section: `LPCoverBridge` -/
section
namespace Kepler.Text.LP.Cover

open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

/-! ## §1 Real Semantic Layer -/

/-- LP 变量的实数赋值（几何点；HOL 侧 = lp_cond 的 g,h 诱导赋值，
lp_ineqs_proofs-compiled.hl:14-22）。 -/
abbrev LpPoint := LpVar → ℝ

/-- 非负赋值（Farkas/弱对偶论证的原始可行性半边）。 -/
def Nonneg (P : LpPoint) : Prop := ∀ v, 0 ≤ P v

/-- 实数列表左结合和（与 G5 `lsum` 同构，ℝ 版）。 -/
def lsumR : List ℝ → ℝ
  | [] => 0
  | x :: t => x + lsumR t

/-- 模型行在实点处的满足（`Σ aᵢ·Pᵢ ≤ b`，系数与右端为精确有理模型常量）。 -/
def mSatR (P : LpPoint) (m : ModelRow) : Prop :=
  lsumR (m.lc.map (fun t => (t.2 : ℝ) * P t.1)) ≤ (m.rhs : ℝ)

/-! ## §2 Model Instance Set and Full Model Satisfaction -/

/-- 节点族实例集（`list_of_elements` 序；HOL `list_of_elements` 的
keep-last 语义已在 G5 W1 层钉死）。 -/
def nodeIdx (g : GraphData) : List Nat := List.range g.elements.length

/-- 面族实例集。 -/
def faceIdx (g : GraphData) : List Nat := List.range g.faces.length

/-- k 边面族实例集（tau_sumk/sol_sumk 只挂在 k 边面上）。 -/
def faceKIdx (g : GraphData) (k : Nat) : List Nat :=
  (List.range g.faces.length).filter (fun i => (g.faces.getD i []).length == k)

/-- dart 族实例集。 -/
def dartIdx (g : GraphData) : List Nat := List.range g.darts.length

/-- k 边面 dart 族实例集（ineq107–115 挂 3-dart，ineq119/120/tau4 挂
4-dart，tau5 挂 5-dart）。 -/
def dartKIdx (g : GraphData) (k : Nat) : List Nat := List.range (g.dartsK k).length

/-- 族 → 合法实例下标集（GLPK 模型生成规则；与 G5 样例 recipe 逐项对账，
见模块头注记）。 -/
def famIndices (g : GraphData) : Fam → List Nat
  | .azim_sum | .azim_sum_neg | .rhazim_sum | .rhazim_sum_neg
  | .rho_def | .ln_def | .ln_def_neg | .ln_hi | .ln_lo
  | .rho_hi | .rho_lo | .yn_lo | .yn_hi => nodeIdx g
  | .tau_sum3 | .tau_sum3_neg | .sol_sum3 | .sol_sum3_neg => faceKIdx g 3
  | .tau_sum4 | .tau_sum4_neg | .sol_sum4 | .sol_sum4_neg => faceKIdx g 4
  | .tau_sum5 | .tau_sum5_neg | .sol_sum5 | .sol_sum5_neg => faceKIdx g 5
  | .tau_sum6 | .tau_sum6_neg | .sol_sum6 | .sol_sum6_neg => faceKIdx g 6
  | .tau_hi | .tau_lo => faceIdx g
  | .tau4 | .ineq119 | .ineq120 => dartKIdx g 4
  | .tau5 => dartKIdx g 5
  | .ineq107 | .ineq108 | .ineq109 | .ineq110 | .ineq111 | .ineq112
  | .ineq113 | .ineq114 | .ineq115 => dartKIdx g 3
  | _ => dartIdx g

/-- **全模型行满足**：模型的每个族在每个合法实例处的模型行都成立
（HOL `lp_cond` 语境下逐族引理库的合并读法；上集性质——逐终端证书
的行集是模型行集的子集，故全模型满足蕴含任一终端 LP 的行满足）。 -/
def ModelSat (g : GraphData) (P : LpPoint) : Prop :=
  ∀ f : Fam, ∀ i ∈ famIndices g f, mSatR P (modelOf g f i)

/-- 主行左端：Σ ln（HOL `list_sum (list_of_elements L) (ln_list h)`）。 -/
def LnSum (g : GraphData) (P : LpPoint) : ℝ :=
  lsumR (g.elements.map (fun x => P (.ln x)))

/-- **主行**：`12 ≤ Σ ln`（HOL `lnsum_ineq`，contravening 的
`scriptL V > 12` 经 BIJ h 的折算；每个终端 LP 由生成器追加该行）。 -/
def MainSat (g : GraphData) (P : LpPoint) : Prop := 12 ≤ LnSum g P

/-! ## §3 Terminal Tree Walk -/

/-- **树证书谓词**：证书树在每个 split 节点有子支覆盖、在每个终端叶
有反驳。`bc n i` = 节点 n 第 i 子的分支条件（HOL split 引理的析取支
语义），`cg n i g` = 该子的子图（HOL `split_list_hyp` 延拓；tri/edge/
218/236/mid/high/add_big 七型为恒等，quad/pent/hex 延拓面表）。
两者是参数而非本层定义——桥定理对任意取值成立；供给方按 HOL 规格
实例化后，覆盖义务与终端反驳义务都是不可伪造的真实数学义务。 -/
inductive TreeOK (bc : LpSplitNode → Nat → LpPoint → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData) :
    GraphData → (LpPoint → Prop) → LpCaseTree → Prop where
  /-- 终端叶：当前图模型行 + 路径条件 ⟹ 矛盾。 -/
  | terminal {g acc term} :
      (∀ P, Nonneg P → ModelSat g P → acc P → False) →
      TreeOK bc cg g acc (.terminal term)
  /-- split 节点：①在路径条件之下必有一子，其分支条件与该子图的模型行
  同时成立（HOL：split 引理析取 + lp_cond_trans 的子图 lp_cond 输运）；
  ②每个子树在加强的路径条件下递归成立。 -/
  | split {g acc n cs} :
      (∀ P, Nonneg P → ModelSat g P → acc P →
        ∃ i, ∃ _h : i < cs.length,
          bc n i P ∧ ModelSat (cg n i g) P) →
      (∀ (i : Nat) (h : i < cs.length),
        TreeOK bc cg (cg n i g)
          (fun P => acc P ∧ bc n i P ∧ ModelSat (cg n i g) P)
          (cs.get ⟨i, h⟩)) →
      TreeOK bc cg g acc (.split n cs)

/-- **树行走定理**：树证书 ⟹ 根处「模型行 + 路径条件」不可同时满足。
对 `TreeOK` 推导作归纳；split 步用覆盖取子支，把分支条件与子图模型行
并入路径条件后应用归纳假设。 -/
theorem treeWalk (bc cg) {g acc t} (h : TreeOK bc cg g acc t) :
    ∀ P, Nonneg P → ModelSat g P → acc P → False := by
  induction h with
  | terminal hleaf => exact hleaf
  | split hcover _ ih =>
      intro P hP hM hA
      obtain ⟨i, hi, hb, hMc⟩ := hcover P hP hM hA
      exact ih i hi P hP hMc ⟨hA, hb, hMc⟩

/-- 单终端供给目标形（M-05 记录证书的桥接口谓词；`TreeOK` 的叶义务）。 -/
def TerminalRefuted (g : GraphData) (acc : LpPoint → Prop) : Prop :=
  ∀ P, Nonneg P → ModelSat g P → acc P → False

/-- 叶构造器别名（供给方按记录逐叶闭合时的入口）。 -/
theorem TreeOK.terminalRefuted {bc cg g acc term}
    (h : TerminalRefuted g acc) : TreeOK bc cg g acc (.terminal term) :=
  TreeOK.terminal h

/-! ## §4 Per-Graph Certificate Semantics and Root-Form Assembly -/

/-- **逐图 LP 证书语义**：不存在同时满足全模型行与主行的非负实点。
这是 W6Data 一张证书树（经 TreeOK 行走）最终供给的命题形，
也是几何核结论的消费形。 -/
def LpGraphCertified (g : GraphData) : Prop :=
  ∀ P : LpPoint, Nonneg P → ModelSat g P → MainSat g P → False

/-- 根形装配：根路径条件取主行的树证书 ⟹ 逐图证书语义。 -/
theorem lpGraphCertified_of_treeOK (bc cg) (g t)
    (h : TreeOK bc cg g (fun P => MainSat g P) t) : LpGraphCertified g :=
  fun P hP hM hMn => treeWalk bc cg h P hP hM hMn

/-! ## §5 Toy Demo (Two-Level Tree Verifying `TreeOK`/`treeWalk`, Not a Real Graph) -/

section Demo

def demoGraph : GraphData := { faces := [] }

def demoTC : LpTerminalCase := ⟨.p3, false, [], [], []⟩

def demoTree : LpCaseTree :=
  .split ⟨.edge, []⟩ [.terminal demoTC, .terminal demoTC]

def demoBc : LpSplitNode → Nat → LpPoint → Prop := fun _ i _ => i = 0 ∨ i = 1

/-- 玩具树证书：覆盖取第 0 子（bc 是恒真析取），叶由 Nonneg 与
根条件 `P dummy < 0` 矛盾闭合。 -/
theorem demoTreeOK :
    TreeOK demoBc (fun _ _ g => g) demoGraph (fun P => P .dummy < 0) demoTree := by
  refine TreeOK.split ?_ ?_
  · intro P _ hM _
    exact ⟨0, by decide, Or.inl rfl, hM⟩
  · intro i hi
    have hget : ([LpCaseTree.terminal demoTC, LpCaseTree.terminal demoTC].get
        ⟨i, hi⟩) = .terminal demoTC := by
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [hget]
    refine TreeOK.terminal ?_
    intro P hP _ hacc
    exact absurd hacc.1 (not_lt.mpr (hP .dummy))

/-- 玩具根形：treeWalk 端到端走通。 -/
theorem demo_certified :
    ∀ P, Nonneg P → ModelSat demoGraph P → P .dummy < 0 → False :=
  treeWalk demoBc (fun _ _ g => g) demoTreeOK

end Demo

/-! ## §6 Frozen Statement Bridge -/

/-- **几何核**（供给前提 ①；HOL 移植目标 =
`Lp_ineqs_proofs.contravening_lp_cond_alt`（lp_ineqs_proofs-compiled.hl:
407-416：good_list + Euler 计数 + iso ⟹ ∃ g h, lp_cond）+
`lnsum_ineq`（:427-431：主行）+ 逐族不等式引理库（lp_ineqs_proofs/
lp_ineqs_proofs2/lp_main_estimate 三件的对应物）在 Lean 侧的合并形。
消费冻结假设 `LpIneqs`（127 条 LP 非线性界）与 `lp_main_estimate`
（JEJTVGB）。结论中的图数据取 archive 条目 L 的面表（fgraph ℕ 定义性
= List (List ℕ)），与 HOL `hypermap_of_list L` 的模型行同源。 -/
def LpGeoCore : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPoint, Nonneg P ∧ ModelSat ⟨L⟩ P ∧ MainSat ⟨L⟩ P

/-- **逐图证书总库**（供给前提 ②；HOL `Verify_all.verify_all` 的
Lean 桥接口形）：每张 archive 图都有一棵证书树，其树证书义务
（逐节点覆盖 + 逐终端反驳）全部成立，根路径条件 = 主行。
供给 = M-05 逐记录钉定证书（W6Data 树 + LPSchema 钉定 + §6 头注
的 ①–④ 引理链）。 -/
def LpArchiveCertified : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPoint → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOK bc cg ⟨L⟩ (fun P => MainSat ⟨L⟩ P) t

/-- **LpCoverBridge 主定理**：几何核 + 逐图证书总库 ⟹ 冻结债务语句
（逐字形；`lpArchiveCertificatesDebt` 的替换证明项 =
`lpCoverBridge geoSupply certSupply`，供给落地后一行接线）。 -/
theorem lpCoverBridge (hgeo : LpGeoCore) (hcert : LpArchiveCertified)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert L hL
  exact treeWalk bc cg htree P hP0 hMs hMn

/-- 接线形（冻结签名逐字，`Assembly.lean:222-226` 的 hlpineq/hmain
前提序）：供给落地后 `lpArchiveCertificatesDebt` 的证明体 =
`lpArchiveCertificates_of_cover geo cert`。 -/
theorem lpArchiveCertificates_of_cover (hgeo : LpGeoCore)
    (hcert : LpArchiveCertified) (hlpineq : Kepler.Assembly.LpIneqs)
    (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridge hgeo hcert hlpineq hmain

end Kepler.Text.LP.Cover
end

/-! ### Section: `FamIndex` -/
section
namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 The X point type and instance index sets -/

/-- The real point of the X bridge (all 20 quantities; WO-3 consumes it). -/
abbrev LpPointX := LpVarX → ℝ

/-- Nonnegativity on the X point (mirror of `LPCoverBridge.Nonneg`). -/
def NonnegX (P : LpPointX) : Prop := ∀ v, 0 ≤ P v

/-- Node family instance set (`nodeIdx`, mirror of
`LPCoverBridge.lean:94`; HOL `list_of_elements` keep-last order). -/
def nodeIdx (g : GraphData) : List Nat := List.range g.elements.length

/-- Face family instance set (mirror of `LPCoverBridge.lean:97`). -/
def faceIdx (g : GraphData) : List Nat := List.range g.faces.length

/-- `k`-edge face family instance set (mirror of `LPCoverBridge.lean:100`;
`tau_sumk`/`sol_sumk` only on `k`-edge faces). -/
def faceKIdx (g : GraphData) (k : Nat) : List Nat :=
  (List.range g.faces.length).filter (fun i => (g.faces.getD i []).length == k)

/-- Dart family instance set (mirror of `LPCoverBridge.lean:104`). -/
def dartIdx (g : GraphData) : List Nat := List.range g.darts.length

/-- `k`-dart face family instance set (mirror of `LPCoverBridge.lean:108`). -/
def dartKIdx (g : GraphData) (k : Nat) : List Nat := List.range (g.dartsK k).length

/-! ## §2 The landed 79-family rule, transcribed explicitly -/

/-- The instance universe of the landed 79 `Fam` families: the exact rule of
`Kepler.Text.LP.Cover.famIndices` (`Kepler/Text/LP/LPCoverBridge.lean:112-125`),
transcribed with all 79 names listed (no catch-all, so any inventory drift is
a compile error rather than a silent empty set). -/
def famIdxInl (g : GraphData) : Fam → List Nat
  | .azim_sum | .azim_sum_neg | .rhazim_sum | .rhazim_sum_neg
  | .rho_def | .ln_def | .ln_def_neg | .ln_hi | .ln_lo
  | .rho_hi | .rho_lo | .yn_lo | .yn_hi => nodeIdx g
  | .tau_sum3 | .tau_sum3_neg | .sol_sum3 | .sol_sum3_neg => faceKIdx g 3
  | .tau_sum4 | .tau_sum4_neg | .sol_sum4 | .sol_sum4_neg => faceKIdx g 4
  | .tau_sum5 | .tau_sum5_neg | .sol_sum5 | .sol_sum5_neg => faceKIdx g 5
  | .tau_sum6 | .tau_sum6_neg | .sol_sum6 | .sol_sum6_neg => faceKIdx g 6
  | .tau_hi | .tau_lo => faceIdx g
  | .tau4 | .ineq119 | .ineq120 => dartKIdx g 4
  | .tau5 => dartKIdx g 5
  | .ineq107 | .ineq108 | .ineq109 | .ineq110 | .ineq111 | .ineq112
  | .ineq113 | .ineq114 | .ineq115 => dartKIdx g 3
  | .ineq106 | .azim_hi | .azim_lo | .rhazim_hi | .rhazim_lo
  | .ye_lo | .ye_hi
  | .y1_def | .y1_def_neg | .y2_def | .y2_def_neg | .y3_def | .y3_def_neg
  | .y4_def | .y4_def_neg | .y5_def | .y5_def_neg | .y6_def | .y6_def_neg
  | .y1_lo | .y1_hi | .y2_lo | .y2_hi | .y3_lo | .y3_hi
  | .y4_lo | .y4_hi | .y5_lo | .y5_hi | .y6_lo | .y6_hi
  | .RHA | .RHB | .edge_sym | .edge_sym_neg => dartIdx g

/-! ## §3 The full `FamX` instance universe -/

/-- **The instance universe of every `FamX` family** (148 constructor
classes; 226 expanded values).  Rules are the `semOfX` index use points
(`LpSemFamX.lean:214-362`), with the `inl` arm deferred to the landed
79-family rule.  `main` has the empty universe (the `lnsum` row is the root
path condition `MainSatX`, not a model row). -/
def famIndicesX (g : GraphData) : FamX → List Nat
  | .inl f => famIdxInl g f
  | .main => []
  -- nodeIdx (6)
  | .rho_def_neg | .yy3 | .yy4 | .yy5 | .yy6 | .yy7 => nodeIdx g
  -- faceIdx (2)
  | .sol_hi | .sol_lo => faceIdx g
  -- dartIdx (20)
  | .RHBHI | .RHBLO | .azim2_hi | .azim2_lo | .azim2c | .azim2c_neg
  | .azim3_hi | .azim3_lo | .azim3c | .azim3c_neg | .rhazim2c | .rhazim3c
  | .y8_def_neg | .y8_hi | .y9_def_neg | .y9_hi | .yy8 | .yy9 | .yy10
  | .ineq105 => dartIdx g
  -- dartKIdx 4 (6)
  | .perimZ | .tauB4h | .ineq73 | .ineq74 | .ineq104 | .ineq118 => dartKIdx g 4
  -- dartKIdx 5 (1)
  | .tau5h => dartKIdx g 5
  -- dartKIdx 6 (1)
  | .tau6 => dartKIdx g 6
  -- dartKIdx 3 (110)
  | .crossdiag | .yapex_sup_flat
  | .yy1 | .yy2 | .yy11 | .yy12 | .yy13 | .yy14 | .yy15
  | .ineq0 | .ineq1 | .ineq2 | .ineq3 | .ineq4 | .ineq5 | .ineq6 | .ineq7
  | .ineq8 | .ineq9 | .ineq10 | .ineq11 | .ineq12 | .ineq13 | .ineq14
  | .ineq15 | .ineq16 | .ineq17 | .ineq18 | .ineq19 | .ineq20 | .ineq21
  | .ineq22 | .ineq23 | .ineq24 | .ineq25 | .ineq26 | .ineq27 | .ineq28
  | .ineq29 | .ineq30 | .ineq31 | .ineq32 | .ineq33 | .ineq34 | .ineq35
  | .ineq36 | .ineq37 | .ineq38 | .ineq39 | .ineq40 | .ineq41 | .ineq42
  | .ineq43 | .ineq44 | .ineq45 | .ineq46 | .ineq47 | .ineq48 | .ineq49
  | .ineq50 | .ineq51 | .ineq52 | .ineq53 | .ineq54 | .ineq55 | .ineq56
  | .ineq57 | .ineq58 | .ineq59 | .ineq60 | .ineq61 | .ineq62 | .ineq63
  | .ineq64 | .ineq65 | .ineq66 | .ineq67 | .ineq68 | .ineq69 | .ineq70
  | .ineq75 | .ineq76 | .ineq77 | .ineq78 | .ineq79 | .ineq80 | .ineq81
  | .ineq82 | .ineq83 | .ineq84 | .ineq85 | .ineq86
  | .ineq88 | .ineq89 | .ineq90 | .ineq91 | .ineq92 | .ineq93 | .ineq94
  | .ineq95 | .ineq96 | .ineq97 | .ineq98 | .ineq99 | .ineq100 | .ineq101
  | .ineq102 | .ineq103
  | .ineq116 | .ineq117 => dartKIdx g 3

/-- `main` has no model instances. -/
theorem famIndicesX_main (g : GraphData) : famIndicesX g .main = [] := rfl

/-- The `inl` arm is the landed 79-family rule. -/
theorem famIndicesX_inl (g : GraphData) (f : Fam) :
    famIndicesX g (.inl f) = famIdxInl g f := rfl

/-! ## §4 The global model predicate and its terminal bridge -/

/-- Sum of `ln` over the elements (mirror of `LPCoverBridge.LnSum`). -/
noncomputable def LnSumX (g : GraphData) (P : LpPointX) : ℝ :=
  lsumR (g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))

/-- The `lnsum` main row at a real point (mirror of `LPCoverBridge.MainSat`;
the tree root path condition, not a model row). -/
def MainSatX (g : GraphData) (P : LpPointX) : Prop := 12 ≤ LnSumX g P

/-- **Global model satisfaction over the X family space**: every family
instance in its legal universe satisfies its model row.  The `main` arm is
vacuous (`famIndicesX g .main = []`), so this is exactly the 225 non-`main`
expanded families — the 79 landed `Fam` values (deferred to the landed rule)
plus all 146 `.dat`-only families. -/
def ModelSatX (g : GraphData) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f, semOfXR g P f i

/-- `ModelSatX` in the "225 expanded families, `main` excluded" form
(the scope/charter statement form). -/
theorem modelSatX_iff (g : GraphData) (P : LpPointX) :
    ModelSatX g P ↔
      ∀ f : FamX, f ≠ .main → ∀ i ∈ famIndicesX g f, semOfXR g P f i := by
  constructor
  · intro h f _ i hi
    exact h f i hi
  · intro h f i hi
    by_cases hf : f = .main
    · subst hf
      rw [famIndicesX_main] at hi
      simp at hi
    · exact h f hf i hi

/-- **The global-to-terminal bridge**: an archived instance whose index lies
in the family's `famIndicesX` universe satisfies its semantic statement
(`semOfXR`, the `hpre` assumption shape of `TermB.sound`,
`LpTermBBound.lean:427`).  `_he` keeps the `hpre` membership shape. -/
theorem ModelSatX.toSem {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    {insts : List (FamX × Nat)} {e : FamX × Nat} (_he : e ∈ insts)
    (hi : e.2 ∈ famIndicesX g e.1) : semOfXR g P e.1 e.2 :=
  h e.1 e.2 hi

/-- **`hpre` production**: if every archived instance's index is in the
family's legal universe, the global model supplies the whole terminal-level
`hpre`. -/
theorem ModelSatX.hpre {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    (insts : List (FamX × Nat))
    (hi : ∀ e ∈ insts, e.2 ∈ famIndicesX g e.1) :
    ∀ e ∈ insts, semOfXR g P e.1 e.2 :=
  fun e he => h.toSem he (hi e he)

/-! ## §5 The 79-family projection (WO-3 interface) -/

/-- Real satisfaction of a landed (rational) `ModelRow` at a real point on
the landed 14 quantities.  This is definitionally the landed
`LPCoverBridge.mSatR` (same body, same `lsumR` recursion), so WO-3 can use
it as the `ModelSat` row without importing `LPCoverBridge` here. -/
def mSatRXModel (P : LpVar → ℝ) (m : ModelRow) : Prop :=
  lsumR (m.lc.map (fun t => ((t.2 : ℚ) : ℝ) * P t.1)) ≤ ((m.rhs : ℚ) : ℝ)

/-- Real satisfaction of the lifted model row is the projected real
satisfaction of the landed row (cast bridge for `ModelSatX.inl`). -/
theorem mSatRX_castModelXR_liftModel (P : LpPointX) (m : ModelRow) :
    mSatRX P (castModelXR (liftModel m)) ↔
      mSatRXModel (fun v => P (LpVarX.inl v)) m := by
  unfold mSatRX mSatRXModel castModelXR liftModel
  simp only [List.map_map, Function.comp_def]

/-- **The 79-family projection of `ModelSatX`**: at any landed-family
instance in the legal universe, the projected real point satisfies the
landed rational model row `modelOf` (in the `mSatRXModel` form, definitionally
`LPCoverBridge.mSatR`).  WO-3 uses `famIndicesX g (.inl f) = famIdxInl g f =
Cover.famIndices g f` to assemble `LPCoverBridge.ModelSat` from `ModelSatX`. -/
theorem ModelSatX.inl {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    (f : Fam) (i : Nat) (hi : i ∈ famIdxInl g f) :
    mSatRXModel (fun v => P (LpVarX.inl v)) (modelOf g f i) := by
  have h1 : semOfXR g P (.inl f) i :=
    h (.inl f) i (by simpa only [famIndicesX_inl] using hi)
  have h2 : mSatRX P (castModelXR (liftModel (modelOf g f i))) := h1
  exact (mSatRX_castModelXR_liftModel P (modelOf g f i)).mp h2

/-! ## Reconciliation with `LPCoverBridge` (`LpFamIdxRecon`) -/

/-- The transcribed 79-family rule equals the landed one (all 79 names,
kernel `rfl`; the two `nodeIdx`/`faceIdx`/... helper families are
definitionally equal). -/
theorem famIdxInl_eq_cover (g : GraphData) (f : Fam) :
    famIdxInl g f = Kepler.Text.LP.Cover.famIndices g f := by
  cases f <;> rfl

/-- Corollary at the `FamX` interface (the form WO-3 consumes). -/
theorem famIndicesX_inl_eq_cover (g : GraphData) (f : Fam) :
    famIndicesX g (.inl f) = Kepler.Text.LP.Cover.famIndices g f :=
  famIdxInl_eq_cover g f

/-- The two `lsumR` recursions (g5 bridge / landed cover bridge) are the
same function. -/
theorem lsumR_eq_cover_lsumR (l : List ℝ) :
    lsumR l = Kepler.Text.LP.Cover.lsumR l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [lsumR, Kepler.Text.LP.Cover.lsumR, ih]

/-- The WO-4 real row satisfaction is the landed `LPCoverBridge.mSatR`
(same body after the `lsumR` identification). -/
theorem mSatRXModel_iff_cover (P : LpVar → ℝ) (m : ModelRow) :
    mSatRXModel P m ↔ Kepler.Text.LP.Cover.mSatR P m := by
  unfold mSatRXModel Kepler.Text.LP.Cover.mSatR
  rw [lsumR_eq_cover_lsumR]

/-- **The 79-family projection end-to-end**: `ModelSatX` at a real X point
implies the landed `LPCoverBridge.ModelSat` at the projected point.  This is
the WO-3 strengthening component (`LpGeoCoreX ⇒ LpGeoCore`). -/
theorem modelSatX_to_coverModelSat (g : GraphData) (P : LpPointX)
    (h : ModelSatX g P) :
    Kepler.Text.LP.Cover.ModelSat g (fun v => P (LpVarX.inl v)) := by
  intro f i hi
  have hi' : i ∈ famIdxInl g f := by
    rwa [famIdxInl_eq_cover]
  exact (mSatRXModel_iff_cover _ _).mp (h.inl f i hi')

end Kepler.Text.LP.G5
end

/-! ### Section: `TreeCoverBridge` -/
section
namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

/-! ## §1 The X tree walk (mirror of `Kepler.Text.LP.Cover` §3) -/

/-- **X 树证书谓词**（`Kepler.Text.LP.Cover.TreeOK` 的逐点镜像，
模型行谓词换成 225 族 `ModelSatX`；`bc`/`cg` 仍是参数——桥的正确性
不依赖其取值，供给方按 HOL split 语义实例化后覆盖/反驳义务照旧是
真实数学义务）。 -/
inductive TreeOKX (bc : LpSplitNode → Nat → LpPointX → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData) :
    GraphData → (LpPointX → Prop) → LpCaseTree → Prop where
  /-- 终端叶：当前图的全模型行 + 路径条件 ⟹ 矛盾。 -/
  | terminal {g acc term} :
      (∀ P, NonnegX P → ModelSatX g P → acc P → False) →
      TreeOKX bc cg g acc (.terminal term)
  /-- split 节点：①在路径条件之下必有一子，其分支条件与该子图的
  全模型行同时成立；②每个子树在加强的路径条件下递归成立。 -/
  | split {g acc n cs} :
      (∀ P, NonnegX P → ModelSatX g P → acc P →
        ∃ i, ∃ _h : i < cs.length,
          bc n i P ∧ ModelSatX (cg n i g) P) →
      (∀ (i : Nat) (h : i < cs.length),
        TreeOKX bc cg (cg n i g)
          (fun P => acc P ∧ bc n i P ∧ ModelSatX (cg n i g) P)
          (cs.get ⟨i, h⟩)) →
      TreeOKX bc cg g acc (.split n cs)

/-- **X 树行走定理**（`Kepler.Text.LP.Cover.treeWalk` 的镜像）。 -/
theorem treeWalkX (bc cg) {g acc t} (h : TreeOKX bc cg g acc t) :
    ∀ P, NonnegX P → ModelSatX g P → acc P → False := by
  induction h with
  | terminal hleaf => exact hleaf
  | split hcover _ ih =>
      intro P hP hM hA
      obtain ⟨i, hi, hb, hMc⟩ := hcover P hP hM hA
      exact ih i hi P hP hMc ⟨hA, hb, hMc⟩

/-- 单终端供给目标形（`Kepler.Text.LP.Cover.TerminalRefuted` 的镜像；
WO-2 逐记录 `refuted` 的 X 桥接口谓词）。 -/
def TerminalRefutedX (g : GraphData) (acc : LpPointX → Prop) : Prop :=
  ∀ P, NonnegX P → ModelSatX g P → acc P → False

/-- 叶构造器别名（供给方按记录逐叶闭合时的入口）。 -/
theorem TreeOKX.terminalRefutedX {bc cg g acc term}
    (h : TerminalRefutedX g acc) : TreeOKX bc cg g acc (.terminal term) :=
  TreeOKX.terminal h

/-! ## §2 The X per-graph certificate (mirror of `Kepler.Text.LP.Cover` §4) -/

/-- **逐图 LP 证书语义（X 版）**：不存在同时满足全模型行与主行的
非负 X 点。 -/
def LpGraphCertifiedX (g : GraphData) : Prop :=
  ∀ P : LpPointX, NonnegX P → ModelSatX g P → MainSatX g P → False

/-- 根形装配（`Kepler.Text.LP.Cover.lpGraphCertified_of_treeOK` 的镜像）。 -/
theorem lpGraphCertifiedX_of_treeOKX (bc cg) (g t)
    (h : TreeOKX bc cg g (fun P => MainSatX g P) t) : LpGraphCertifiedX g :=
  fun P hP hM hMn => treeWalkX bc cg h P hP hM hMn

/-! ## §3 The X geo core, archive certificate and bridge (mirror of
`Kepler.Text.LP.Cover` §6, same shape per charter §1) -/

/-- **几何核（X 版）**：`Kepler.Text.LP.Cover.LpGeoCore` 的镜像，
结论中的点与全模型行换成 X 版（225 族）。消费冻结假设
`Kepler.Assembly.LpIneqs` 与 `lp_main_estimate` 不变。 -/
def LpGeoCoreX : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ ModelSatX ⟨L⟩ P ∧ MainSatX ⟨L⟩ P

/-- **逐图证书总库（X 版）**：`Kepler.Text.LP.Cover.LpArchiveCertified`
的镜像，树证书谓词换成 `TreeOKX`。 -/
def LpArchiveCertifiedX : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOKX bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t

/-- **X 桥主定理**（`Kepler.Text.LP.Cover.lpCoverBridge` 的镜像，同形）：
几何核 + 逐图证书总库（X 版）⟹ 冻结债务语句逐字形。 -/
theorem lpCoverBridgeX (hgeo : LpGeoCoreX) (hcert : LpArchiveCertifiedX)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert L hL
  exact treeWalkX bc cg htree P hP0 hMs hMn

/-- **接线形**（`Kepler.Text.LP.Cover.lpArchiveCertificates_of_cover` 的
镜像）：供给落地后 `Kepler.Assembly.lpArchiveCertificatesDebt`
（`Kepler/Assembly.lean:222-225`）的证明体 =
`lpArchiveCertificates_of_coverX geo cert hlpineq hmain`。 -/
theorem lpArchiveCertificates_of_coverX (hgeo : LpGeoCoreX)
    (hcert : LpArchiveCertifiedX) (hlpineq : Kepler.Assembly.LpIneqs)
    (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeX hgeo hcert hlpineq hmain

/-! ## §4 The 79-family compatibility layer (old defs untouched) -/

/-- X 点到已落库 14 量的投影（`LpFamIdxRecon.modelSatX_to_coverModelSat`
所用的同一投影）。 -/
def projPointX (P : LpPointX) : LpVar → ℝ := fun v => P (LpVarX.inl v)

/-- 非负性沿投影保留。 -/
theorem nonnegX_of_proj {P : LpPointX} (h : NonnegX P) :
    Kepler.Text.LP.Cover.Nonneg (projPointX P) :=
  fun v => h (LpVarX.inl v)

/-- 主行和沿投影逐字一致（两个 `lsumR` 递归经已落库恒等式接回）。 -/
theorem lnSumX_eq_coverLnSum (g : GraphData) (P : LpPointX) :
    LnSumX g P = Kepler.Text.LP.Cover.LnSum g (projPointX P) := by
  unfold LnSumX Kepler.Text.LP.Cover.LnSum projPointX
  rw [lsumR_eq_cover_lsumR]

/-- 主行满足沿投影互推。 -/
theorem mainSatX_iff_coverMainSat (g : GraphData) (P : LpPointX) :
    MainSatX g P ↔ Kepler.Text.LP.Cover.MainSat g (projPointX P) := by
  unfold MainSatX Kepler.Text.LP.Cover.MainSat
  rw [lnSumX_eq_coverLnSum]

/-- **单向加强（章程 §1）**：`LpGeoCoreX ⇒ LpGeoCore`——X 几何核给出
的见证点投影后满足已落库 79 族全模型行
（`LpFamIdxRecon.modelSatX_to_coverModelSat`）与主行。 -/
theorem lpGeoCoreX_lift (h : LpGeoCoreX) : Kepler.Text.LP.Cover.LpGeoCore := by
  intro hlp hmain V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := h hlp hmain V hfan L hL hiso hC
  exact ⟨projPointX P, nonnegX_of_proj hP0,
    modelSatX_to_coverModelSat ⟨L⟩ P hMs,
    (mainSatX_iff_coverMainSat ⟨L⟩ P).mp hMn⟩

/-- **79 族兼容层（证书侧）**：X 几何核 + 已落库 79 族逐图证书总库
（零改动）⟹ 冻结债务语句逐字形——旧证书供给在 X 几何核之下照常可用。 -/
theorem lpCoverBridgeX_of_oldCert (hgeo : LpGeoCoreX)
    (hcert : Kepler.Text.LP.Cover.LpArchiveCertified)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert L hL
  exact Kepler.Text.LP.Cover.treeWalk bc cg htree (projPointX P)
    (nonnegX_of_proj hP0)
    (modelSatX_to_coverModelSat ⟨L⟩ P hMs)
    ((mainSatX_iff_coverMainSat ⟨L⟩ P).mp hMn)

/-! ## §5 The frozen-signature wiring shape (S2 evidence; Assembly untouched) -/

/-- **冻结签名接线形探针**：把两个供给孔 (`geo`/`cert`) 作显式前提，
`lpArchiveCertificates_of_coverX geo cert hlpineq hmain` 恰好填满
`Kepler.Assembly.lpArchiveCertificatesDebt`（`Kepler/Assembly.lean:222-225`，
签名逐字节冻结）的陈述。本定理全真证、零 sorry；`Assembly.lean` 本身
本道零改动（供给定理缺位：U1 几何移植件、U2 WO-2 逐记录装配，
见车道报告），落地 = 供给落库后 `Assembly.lean` 加
`import LpBridgeFix` 并把 :225 的 `sorry` 换成该一行。 -/
theorem wiringShape_of_coverX (geo : LpGeoCoreX) (cert : LpArchiveCertifiedX)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpArchiveCertificates_of_coverX geo cert hlpineq hmain

/-! ## §6 Axiom probes (all main theorems; orchestrator re-runs) -/


end Kepler.Text.LP.G5
end
