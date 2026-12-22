# architecture.md — 五支柱证书架构与可信计算基（TCB）

> **LIVE** — 反映 `Lean + Mathlib v4.37.0` + `module` 系统下的现行五支柱证明架构。

---

## 1. 可信计算基（TCB）

- **唯一核验内核**：单一 `Lean 4 (v4.37.0)` 内核。
- **公理基座（真·标准三）**：`Kepler.Final` 与 `Kepler.Spec` 全部导出定理严格依赖 **`[propext, Classical.choice, Quot.sound]`**，**零 `sorryAx`**、**零 `native_decide`（`Lean.ofReduceBool`）**、**零自定义或跨证明器公理**、**零 `unsafe` / `implemented_by` / `@[extern]`**。
- **外部工具不在 TCB 内**：`codegen/` 下的 Python / C / C++17 / GLPK 求解器与证书发射器只负责搜索与格式化见证；Lean 4 内核通过纯函数式 checker + soundness 定理在 `decide +kernel` / `rfl` 中从头核验每一条计算断言。

---

## 2. 顶层入口与五支柱布局（`lean/Kepler/`）

1. **顶层入口与桥接（Apex）**：
   - `Statement.lean`：与 Flyspeck 逐字同形的球堆积计数上界 `the_kepler_conjecture`。
   - `DensityBridge.lean`：连接 Flyspeck 上界与无条件 FCC 格点密度下界 `fcc_density_ge`，导出 SAIR P15（`SpherePackingConstant 3`）与 `lean-eval`（`Δ 3`）三合一结论。
   - `Assembly.lean` / `Final.lean` / `Spec.lean`：总装证明与单页可独立审计入口。
2. **`Geom/`**：三维欧氏空间、立体角、二面角、球面月牙/楔形、Cayley–Menger 单纯形体积等基础几何库。
3. **`Text/`**：纯数学证明章节（`Hypermap/`、`Fan/`、`Trig/`、`Packing/`、`Reduction/`）与局部最优 `Local/`（`LocalFan/`、`TameLp/`、`QuadDirect/`、`PentHexDirect/`）。
4. **`Graphs/`**：
   - `StaticPeel/`：在 `fgraph` 上结合 `RXOKSKC` 与平面 Jordan 曲线定理完成构造性剥皮归约（绕开传统 `PlaneGraphs` / `JCAJYDU` 巨型枚举）。
   - `StaticCert/`：零-Mathlib 位打包内核 `CheckerS7A` + `AzD4`（`closed_only` `azim_tau`）重放 `Tri/Quad/Pent/Hex` 紧化图档的同构 DAG 剪枝见证，彻底消除历史 `585` 条 `native_decide`。
5. **`LP/`**：
   - `DenseCore/` + `StaticBridge/`：零-Mathlib limb 对齐 `BigNat` 精确整数 Farkas 对偶校验器，直接核验全部 `576` 张 `S2b` 存活紧化图（`7,125` 强分支叶）。
   - `Model/`、`Tables/`、`Farkas/`、`GeoCore/`、`M25/`、`M3/`：从超图几何条件到 LP 矩阵语义的端到端健全性证明。
6. **`Nli/`**：按数学结构分治的多范式纯内核证书引擎栈（旧代 signed-`Int` `FQI` 引擎已全面清零）：
   - `Engines/AnalyticBase56/` 与 `Engines/LpCompact/`（`FlatCoreV2` + `FlatCoreNatLeaf` + `FlatCoreNatLeafSound` + `AnalyticLp*` + `AnalyticTetra56*`）：带符号纯 `Nat` 区间 `SI`、三层稀疏二阶射流 `SJet56`、四叉/八叉基数树与解析 `2^56` 引擎。
   - `Engines/FermatPoly/`、`Engines/BernPoly/`：精确整数稀疏多项式与多元 Bernstein 正定性认证。
   - `Engines/OxCompact/`、`Engines/RestCompact/`（`Analytic56*`、`Gamma3fAnalytic56*`、`CornerGuard*`、`RestBridge`）、`Engines/FlatJet56/`（入库分片兼容 shim）：局部单调降维与参数化母定理（`Masters/`、`Banks/`、`Certs/`、`Assembly/`）。

---

## 3. Hales 原书与形式化结构的稳定差异

《*Dense Sphere Packings*》的书版叙事与本形式化（同源于 Flyspeck 架构）之间存在 4 项稳定结构选择：

- **星（star）拆为扇与超图**：形式化通过 `FAN` 与 `Hypermap` 两层结构承载，不设单一 `Star` 类型。
- **得分上界使用 `sol0` 形式**：实际不等式以 `4π − 20·sol0 < tgt` 表达，而非书版的“8 pt”近似记法。
- **全部 tame 图统一进 LP / 非线性排除管线**：不在顶层证明中单列 FCC/HCP 取等分支；FCC 达到 `π/√18` 的下界由 `DensityBridge.lean` 无条件补齐。
- **Voronoi 体积界带修正项**：正确形式为 `vol Ω + A ≥ √32`（`A` 为截断修正项），朴素无修正版本不成立。
