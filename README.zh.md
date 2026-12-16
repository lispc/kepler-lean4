# 开普勒猜想：Lean 4 形式化重证

[English README](README.md) · **完整研发历史归档仓**：[`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)

在 **Lean 4 + Mathlib（`v4.37.0`）** 中基于**内核认证证书（certificate-based computation）**范式从零重造的**开普勒猜想**端到端无条件形式化证明：

> 三维欧氏空间 $\mathbb{R}^3$ 中全等球堆积的密度上确界为 **$\pi / \sqrt{18} \approx 0.74048$**。

[`lean/Kepler/Final.lean`](lean/Kepler/Final.lean) 与单页独立规范入口 [`lean/Kepler/Spec.lean`](lean/Kepler/Spec.lean) 导出的全部顶层定理均严格仅依赖 **Lean 4 标准三公理**——**零 `sorryAx`**、**零 `native_decide`（`Lean.ofReduceBool`）**、**零自定义或跨系统公理**：

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Kepler.spherePackingConstant_three_eq
-- 'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Kepler.leanEval_delta_three_eq
-- 'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

数学蓝图来自 Hales《*Dense Sphere Packings*》（Cambridge, 2012），原版 Flyspeck（HOL Light / Isabelle, 2014）仅作只读参考。全部计算支柱——tame 平面图分类、线性规划与非线性不等式——均在**单一 Lean 4 内核**内由小型可信 checker 核验，任何外部求解器、证书生成器或第二证明助手都不进入可信计算基（TCB）。

---

## 原版 Flyspeck vs. 本项目 Lean 4 重证对比

| 维度 | 原版 Flyspeck（Hales 等, 2014 / *Forum Math. Pi* 2017） | 本项目 Lean 4 重证（`kepler-lean4`, 2026） |
|---|---|---|
| **证明助手与系统架构** | 拆分为**两个**证明助手：**HOL Light**（文字证明、LP、NLI）+ **Isabelle/HOL**（tame 图枚举 `Flyspeck-Tame`） | **单一统一证明助手（Lean 4 + Mathlib、`module` 系统、五支柱目录架构）**，四大支柱（Text、Graphs、LP、NLI）与三合一外部陈述桥全部同核闭环 |
| **可靠性（Soundness）/ TCB** | • HOL Light OCaml 内核 + Isabelle/HOL 内核<br>• **跨系统接口假设**（`import_tame_classification`）将 Isabelle 结论导入 HOL Light<br>• Isabelle 图档核验依赖反射 / SML 代码求值 | • **单一 Lean 4 内核（`v4.37.0`）**：`[propext, Classical.choice, Quot.sound]`<br>• **零 `sorryAx`**、**零 `native_decide`**、**零自定义或跨系统公理**<br>• **全库 `2,848 / 2,848`（100%）裸 C++ `leanchecker` 重验全绿（`0` FAIL）**：6 并发 `2h 14m`（`13.34 CPU·h`；`Kepler.Final` 与 `Kepler.Spec` 仅 `~4.1s / 1.71 GiB`） |
| **代码行数（LOC）** | • **~70.16 万行**手写形式化代码（HOL Light 核心 `.hl` `403` 文件共 **68.64 万行**：`text_formalization` `62.00 万` + `formal_ineqs` `4.33 万` + `formal_lp` `2.12 万` + `formal_graph` `0.19 万`；另含 Isabelle/HOL `Flyspeck-Tame` `.thy` `35` 文件共 **1.51 万行**）<br>• 另含 **~58.67 万行** `.ml` 图档/云端胶水（`formal_graph` `40.48 万`、`azure` `17.84 万`）及外部 C++/GLPK 脚本 | • **49.98 万行**入库 Lean 4 证明代码（`708` 文件：`Text` `19.99 万`、`Nli` `16.54 万`、`LP` `7.53 万`、`Graphs` `5.22 万`、`Geom` `0.56 万`、`Apex` `0.13 万`——比原版手写形式化代码**缩减 ~29%**）<br>• **`0`** 个 `*Auto*` / `LP/Legacy` / `*Dirty*` 文件、**`0`** 处裸 `import Mathlib`、**`0`** 个非数据表文件 `> 2,000` 行<br>• 全新克隆 `< 2 分钟` 从 **`41.3 MiB`** 入库 `codegen/`（去重种子 `39.3 MiB`）物化 **93.54 万行**（`2,152` 个 `.gitignore` 零 Mathlib 分片，`2,170/2,170` 清单 SHA-256 校验通过） |
| **全量冷编译验证速度** | **~5,000+ CPU·小时**（主要为非线性不等式，依赖 Microsoft Azure 云集群） | **正式版 `Lean + Mathlib v4.37.0` 实测 `13.40 CPU·小时`** *(不含预编译 Mathlib；5 槽约 `2h 50m` 墙钟——**提速 >370×**；较本项目初期 `v4.36.0` 基线 `45.24 CPU·h` 再**提速 `3.38×`**)* |
| **单文件峰值内存与 `.olean`** | 数 GB HOL Light / Isabelle 镜像 | **全库 `2,848` 模块单文件编译峰值 RSS `≤ 3.35 GiB`**（`2,842/2,848 < 3.0 GiB`，从 `17.9 GiB` 压降，16–32 GB 笔记本即可从容复现）；公有 `.olean` 仅 **`530.7 MiB`**（较 `module` 化前 `3.70 GiB` **瘦身 `7.0×`**） |
| **Phase 2：tame 平面图枚举** | Isabelle/HOL 中运行 Bauer–Nipkow `PlaneGraphs` 生成器（`19,715` 张 tame 图；去对称前 `23,509` 张） | 纯内核 Route B2 **`StaticPeel`** Iso-DAG + **`TameTight S7`** 紧化筛（**`19,715 → 3,129` 图，缩减 `6.3×`**；O(1) `minVertexWeight` 查表 + 融合剪枝，`529` 个零 Mathlib 分片在 `v4.37.0` 上仅需 **`3.29 CPU·h`**），零 `native_decide`，零 `PlaneGraphs`/`JCAJYDU` 导入 |
| **Phase 3：线性规划（`hLP`）** | ~50,000 道 GLPK 线性规划在 HOL Light 中逐一核验，覆盖 `19,715` 张图（~30–100+ CPU·h） | 零-Mathlib **`DenseCore`** limb 对齐 `BigNat` 精确整数 Farkas 对偶检查器 + Strong Branching（`Mixed16` Track 2A）：全部 **`3,129` 张 `S7` 图 / `8,603` 叶**（`282` 分片）仅需 **`0.82 CPU·h`**（`LP` 支柱总计 `1.06 CPU·h`，峰值 `≤ 1.02 GiB`，零 `native_decide`） |
| **Phase 4：非线性不等式（`NLI`）** | HOL Light 统一采用**一阶仿射 Taylor 区间**（`m_taylor_interval` + 全箱 Hessian 界），~985 道不等式、数百万细分叶、~5,000 CPU·h | 按数学结构分治的**多范式证书引擎栈**（`Nli` 支柱在 `v4.37.0` 上总计 **`7.18 CPU·h`**）：<br>• **`FlatCoreV2`**：带符号纯 `Nat` 区间 `SI` + 三层稀疏 `SJet56` + 四叉基数树 `Tree4` + 半区间 `atan`（较 v1 快 `3.27×`）<br>• **`FermatPoly` v2**：预平移稀疏 `Int` 多项式引擎（`26` 分片，快 `6.24×`，峰值 `1.00 GiB`）<br>• **`BernPoly` + `CertTaud687Core`**：精确整数多元 Bernstein 张量正性（`0.033 CPU·h`）<br>• **参数化母定理（Masters）**：`230` 道 `OXLZLEZ` 坍缩为 **`4` 条母定理**，`31` 道 `Rest+T11` 坍缩为 `7` 条母定理；直连 `SJet56` 的 **`QuadDirect` / `PentHexDirect`**（`405` 分片 **`1.44 CPU·h`**，彻底退役 ~19 万行传统变分框架） |
| **代表性 NLI 单题实测对比** | • `8293089898`：`598.3 CPU·h` / `279 万` 叶<br>• `WKGUESB`：`383.3 CPU·h` / `636,861` 叶<br>• `OXLZLEZ`（230 题）：`160 万` 叶<br>• `QITNPEA3725403817`：`117 万` 叶 | • `8293089898`：**`~7 分钟`** / `1,356` 叶（**快 `>5,000×`**）<br>• `WKGUESB`：**`< 15 秒`** / `330` 叶（**快 `>90,000×`**）<br>• `OXLZLEZ`：**4 条参数化母定理**（全部 `M2D_*` 与 `Wing_*` 均跑在 `FlatCoreV2`）<br>• `QITNPEA3725403817` + `FWGKMBZ`：**`2` 张 `BernPoly` 叶** |
| **顶层定理陈述覆盖** | Flyspeck 计数形式（`the_kepler_conjecture`） | **三合一**（[`lean/Kepler/Spec.lean`](lean/Kepler/Spec.lean)）：Flyspeck `the_kepler_conjecture_e2e` + **SAIR / `Sphere-Packing-Lean`**（`SpherePackingConstant 3 = ENNReal.ofReal (π / √18)`，含无条件 FCC 下界）+ **`lean-eval`**（`Δ 3 = π / √18`） |

---

## 证明架构与五支柱状态

| 支柱 | 范围 | 已验收实现（`main`，`2,848` 模块） |
|---|---|---|
| **顶层入口与外部桥** | 核心定理与主流基准对齐 | [`Kepler/Statement.lean`](lean/Kepler/Statement.lean)（与 Flyspeck 逐条对齐，审计见 [`docs/statement-fidelity.md`](docs/statement-fidelity.md)）、[`Kepler/DensityBridge.lean`](lean/Kepler/DensityBridge.lean)（SAIR + `lean-eval` + 无条件 FCC 下界）、[`Kepler/Assembly.lean`](lean/Kepler/Assembly.lean)、[`Kepler/Final.lean`](lean/Kepler/Final.lean) 及单页 [`Kepler/Spec.lean`](lean/Kepler/Spec.lean)（`rfl` 精确对齐） |
| **1. `Kepler/Geom/`** | 三维欧氏与球面几何基础 | `10` 模块（`5.6k` 行）：体积、立体角、二面角、球面月牙/楔形、Cayley–Menger 单纯形 |
| **2. `Kepler/Text/`** | 超图、Fan、三角、堆积、局部最优 | `211` 追踪模块（`199.9k` 行）：按数学主题分章（`Hypermap/`、`Fan/GaussBonnet/`、`Trig/`、`Packing/`、`Local/{LocalFan,TameLp,QuadDirect,PentHexDirect}/`），`0` 个 `*Auto*`/`*Part*` 文件，`0` 个超 `2,000` 行文件 |
| **3. `Kepler/Graphs/`** | tame 平面图分类 | 纯内核 Route B2 `StaticPeel` Jordan 剥皮 + `StaticCert` Iso-DAG（`529` 分片、`v4.37.0` `3.29 CPU·h`）+ 零 Mathlib `GoodList`（`19` 分片、`0.049 CPU·h`），0 `native_decide` |
| **4. `Kepler/LP/`** | 线性规划（hLP）矛盾证书 | 零 Mathlib `DenseCore` 精确整数 Farkas 对偶检查器（`282` 分片、`v4.37.0` `0.82 CPU·h`、`≤ 1.02 GiB`）+ 整洁的 `Model/`、`Tables/`、`Farkas/`、`GeoCore/`、`StaticBridge/`（`0` `LP/Legacy/`） |
| **5. `Kepler/Nli/`** | 非线性不等式 | 统一零 Mathlib 认证引擎栈（`FlatCoreV2`、`FermatPoly` v2、`BernPoly`、`FlatJet56`、`Has140`）、参数化母定理与证书分片（`v4.37.0` 共 `7.18 CPU·h`；`0` 旧 `2^-96` 尾数、`0` `Taylor*` 引擎） |

---

## 仓库结构

```text
kepler-lean4/
├── README.md / README.zh.md
├── LICENSE / CITATION.cff           # MIT 许可证与学术引用元数据
├── AGENTS.md                        # 工程规范与编译验收硬规则
├── codegen/                         # 证书生成器 + 39.3 MiB 去重种子 + SHA-256 清单
├── scripts/
│   ├── materialize_certs.py         # 一键生成并校验全部 24 个活跃证书分片族
│   ├── verify.py                    # 内存受控 DAG 编译与公理审计脚本
│   ├── run_leanchecker.py           # 3 档装箱内存受护裸 C++ `leanchecker` 重验器
│   ├── check_acceptance_targets.py  # 验收闭包静态自检（2,847 Final / 2,848 Spec）
│   ├── check_antipatterns.py        # 可信卫生静态闸（0 sorry/axiom/native_decide）
│   └── check_codegen.py             # codegen 登记表与清单校验
├── lean/
│   ├── lean-toolchain               # 锁定 Lean 正式版（leanprover/lean4:v4.37.0）
│   ├── lakefile.toml / lake-manifest.json
│   ├── Kepler/
│   │   ├── Statement.lean           # Flyspeck 计数形式陈述
│   │   ├── DensityBridge.lean       # 三合一桥（SAIR / lean-eval / FCC 下界）
│   │   ├── Spec.lean                # 单页人类可审计规范入口
│   │   ├── Assembly.lean / Final.lean
│   │   ├── Geom/                    # 三维欧氏与球面几何基础
│   │   ├── Text/                    # Hypermap、Fan、Trig、Packing、Local（QuadDirect/PentHexDirect）
│   │   ├── Graphs/                  # StaticPeel Jordan 剥皮、StaticCert Iso-DAG、GoodList
│   │   ├── LP/                      # DenseCore Farkas 对偶检查器、Model、Tables、GeoCore、StaticBridge
│   │   └── Nli/                     # 引擎（FlatCoreV2/FermatPoly/BernPoly/Has140）、母定理、证书、Bank
│   └── scripts/AxiomAudit.lean      # 标准三 `#print axioms` 审计脚本
└── docs/
    ├── AUDIT.md                     # 全新克隆审计档案与可复现证据
    ├── statement-fidelity.md        # Flyspeck 逐行陈述保真审计
    └── tools.md                     # 验证与编译操作规范
```

---

## 全新克隆复现与验证

前置环境：[elan](https://github.com/leanprover/elan)（自动读取 `lean/lean-toolchain`）与 Python 3。

> **请勿在 ≤ 36 GB 内存工作站上裸跑 `lake build`。** `lake` 默认无并发上限；`make build` / `make check` 已刻意加闸保护，请使用下方带内存护栏的 DAG 脚本。

```sh
# 1. 从 41.3 MiB 入库种子一键物化全部 24 个活跃证书族（< 2 分钟）
#    并校验 2,170 / 2,170 SHA-256 摘要
python3 scripts/materialize_certs.py --all --verify

# 2. 运行全部静态治理与可信卫生门禁（0 Lean）
python3 scripts/check_codegen.py
python3 scripts/check_acceptance_targets.py
python3 scripts/check_antipatterns.py

# 3. 内存受控 DAG 编译（v4.37.0 实测 13.40 CPU·h，单进程峰值 ≤ 3.35 GiB）+ 标准三 `#print axioms` 验收
python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms

# 4. 独立裸 C++ 内核全库重验（全部 2,848 模块；6 并发 2h 14m，2,848/2,848 PASS）
python3 scripts/run_leanchecker.py --root Kepler.Spec --max-workers 6 --max-ram-gb 22 --resume --state-file /tmp/lc_final.json
```

完整审计档案见 [`docs/AUDIT.md`](docs/AUDIT.md)，槽位与内存护栏协议见 [`AGENTS.md`](AGENTS.md) §4–5。

---

## 工具链与验收状态（`Lean + Mathlib v4.37.0`）

- **已验收 `main`（`Lean v4.37.0` + `mathlib4 v4.37.0` + `module` 系统 + 五支柱目录架构）**：
  - **100% 全量冷编译实测通过**：全部 **`2,848 / 2,848`** 模块（`Kepler.Final` `2,847` + `Kepler.Spec`）在正式版 `v4.37.0` 上从零冷编耗时 **`13.40 CPU·h`**（5 槽约 `2h 50m` 墙钟），全库单文件编译峰值内存 **`≤ 3.35 GiB`**（`2,842 / 2,848 < 3.0 GiB`，从 `17.9 GiB` 压降），公有 `.olean` **`530.7 MiB`**（`.olean.private` `2.65 GiB`）。
  - **100% 独立内核与防篡改校验通过**：裸 C++ **`leanchecker`（`v4.37.0`）**全库 **`2,848 / 2,848` PASS（`0` FAIL）**（6 并发 `2h 13m 53s`，`13.34 CPU·h`；`Kepler.Final` / `Kepler.Spec` 各自 `~4.1s / 1.71 GiB`；`leanchecker-paranoid Kepler.Spec` PASS）；**`SafeVerify`**（`--disallow-partial`）在 4 定理目标与**零 `Kepler.*` 导入纯 Mathlib 目标**上双双 **PASS**；Rust **`nanoda_bin 0.4.31` + `leanexport 3.1.0`**（`v4.37.0` 内置）流水线已验证（`Kepler.Statement` `19,863` 条声明 0 错误）。
  - **零泄漏可信卫生与开源元数据**：`9 / 9` 导出顶层定理均满足真·标准三（`[propext, Classical.choice, Quot.sound]`），`2,170 / 2,170` 清单 SHA-256 校验通过，`6 / 6` 静态反模式闸门零违规，已配齐 MIT [`LICENSE`](LICENSE)、[`CITATION.cff`](CITATION.cff) 与零 Lean 静态门禁 CI。
- **完整研发历史归档**：
  - 本仓库（`lispc/kepler-lean4`）为精简自洽的正式发布版，仅保留已验收证明代码、证书生成器与审计脚本；完整提交历史、分阶段战役日志与工程演进记录归档于 [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)。

---

## 参考资料

- T. Hales,《*Dense Sphere Packings: A Blueprint for Formal Proofs*》, Cambridge University Press, 2012
- T. Hales et al.,《*A Formal Proof of the Kepler Conjecture*》, Forum of Mathematics, Pi, 2017
- 原版 Flyspeck（`flyspeck/flyspeck`、`flyspeck/kepler98`）、Isabelle AFP `Flyspeck-Tame` 与 `mathlib4`
