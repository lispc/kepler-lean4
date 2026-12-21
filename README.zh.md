# 开普勒猜想：Lean 4 形式化重证

[English README](README.md) · **官方 `lean-eval`**：[已通过（`kepler_conjecture`）](https://lean-lang.org/eval/problems/kepler_conjecture/) · **技术论文**：[`paper/kepler_lean4.pdf`](paper/kepler_lean4.pdf) · **研发历史归档仓**：[`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)（已归档）

在 **Lean 4 + Mathlib**（`v4.37.0`）中基于**内核认证证书**范式从零重造的**开普勒猜想**端到端无条件形式化证明：

> 三维欧氏空间 $\mathbb{R}^3$ 中全等球堆积的密度上确界为 **$\pi / \sqrt{18} \approx 0.74048$**。

[`lean/Kepler/Final.lean`](lean/Kepler/Final.lean) 与单页独立规范入口 [`lean/Kepler/Spec.lean`](lean/Kepler/Spec.lean) 导出的全部顶层定理均严格仅依赖 **Lean 4 标准三公理**（`[propext, Classical.choice, Quot.sound]`）——**零 `sorryAx`**、**零 `native_decide`**、**零自定义或跨系统公理**：

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Kepler.spherePackingConstant_three_eq
-- 'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Kepler.leanEval_delta_three_eq
-- 'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

数学蓝图来自 Hales《*Dense Sphere Packings*》（Cambridge, 2012），原版 Flyspeck 仅作只读参考。全部外部生成器与求解器均不进入可信计算基（TCB）。

---

## 原版 Flyspeck vs. 本项目 Lean 4 重证

| 指标 | 原版 Flyspeck (2014) | 本项目 (`v2.4`) |
|---|---|---|
| **证明助手** | HOL Light + Isabelle/HOL | Lean 4 + Mathlib |
| **公理 / TCB** | 跨系统导入 + `by eval` | 仅标准三公理 |
| **独立重验** | OCaml + SML 内核 | `FastReplay`（`15m 19s` / `1.26 h`） |
| **手写代码量** | ~701.6k | 345.6k（`441` 文件；`+ 252.0k` 入库生成 `358` 文件 = `597.6k`） |
| **全量冷编译 (`CPU·h`)** | ~5,000+ | 2.63（`19m 33s` `-j6` / `17m 07s` `-j9`） |
| **峰值内存** | 数 GB | 2.95 GiB 编译（`-j6` 总和 `9.07 GiB`）/ 1.99 GiB 重放 |
| **Phase 2：tame 图** | 19,715 张 | 576 张 |
| **Phase 3：线性规划** | ~50,000 道 | 7,125 叶 |
| **Phase 4：非线性** | ~985 题（数百万叶） | 0.93 h 编译 / 0.59 h 重放 |
| **顶层陈述** | Flyspeck 上界 | Flyspeck + SAIR + [`lean-eval`（已通过）](https://lean-lang.org/eval/problems/kepler_conjecture/) |

---

## 五支柱架构（`v2.4` / `b3f15c8`，`Kepler.Spec` 共 `788` 模块）

| 支柱 | 职责范围 | 入库规模 (`799`f / `597.6k`：手写 + 生成) | Lake 模块墙钟 | `FastReplay` |
|---|---|---:|---:|---:|
| **顶层入口与桥** | `Statement`、`DensityBridge`、`Assembly`、`Final`、`Spec` | `5` / `1.3k`（`5` 手写 + `0` 生成） | `0.002 h` | `0.003 h` |
| **1. `Kepler/Geom/`** | 体积、立体角、二面角、Cayley–Menger | `5` / `2.8k`（`5` 手写 + `0` 生成） | `0.003 h` | `0.003 h` |
| **2. `Kepler/Text/`** | 超图、Fan、三角、堆积、`Quad/PentHexDirect` | `132` / `123.0k`（`109` 手写 `105.0k` + `23` 生成 `18.0k`） | `0.273 h` | `0.153 h` |
| **3. `Kepler/Graphs/`** | `StaticPeel` Jordan 剥皮 + `StaticCert` Iso-DAG | `182` / `157.6k`（`50` 手写 `50.1k` + `132` 生成 `107.5k`） | `0.477 h` | `0.397 h` |
| **4. `Kepler/LP/`** | `DenseCore` Farkas 对偶 + `GeoCore` + `Tables` + `Model` | `88` / `63.0k`（`49` 手写 `42.1k` + `39` 生成 `20.9k`） | `0.175 h` | `0.113 h` |
| **5. `Kepler/Nli/`** | `Analytic56/Lp/Tetra/Ext`、`Fermat5D`、`BernPoly`、母定理 | `387` / `249.9k`（`223` 手写 `144.3k` + `164` 生成 `105.6k`） | `0.928 h` | `0.588 h` |

按 2026-12-20 裁决（已在 `8facb18` 落地），全部 `358` 个活跃 `Kepler.Spec` 生成证书 `.lean` 文件（`252.0k` LOC / `56.94 MB`）直接显式纳入 git 追踪，普通验证者无需执行任何 codegen 步骤；`codegen/` 种子（`34.90 MiB` 压缩包）与 `manifest*.sha256`（`21` 份清单）退居为**开发者/维护者再生与哈希审计工具**（`materialize_certs.py --all --verify` 实测 `358 / 358` 比特精确复现）。

---

## 仓库结构

```text
kepler-lean4/
├── README.md / README.zh.md
├── LICENSE / CITATION.cff           # MIT 许可证与学术引用元数据
├── AGENTS.md                        # 编译护栏、代码卫生与验收硬规则
├── DECISIONS.md                     # 架构裁决日志（ADRs）
├── paper/kepler_lean4.pdf           # arXiv 格式技术论文与 LaTeX 源码
├── codegen/                         # 开发者证书生成器 + 种子 + SHA-256 清单
├── scripts/
│   ├── materialize_certs.py         # 开发者工具：再生并校验活跃证书分片族
│   ├── verify.py                    # 内存受控 DAG 编译与标准三公理审计
│   ├── run_leanchecker.py           # 内存受护裸 C++ `leanchecker` 重验器
│   ├── check_acceptance_targets.py  # 验收闭包与入口静态自检
│   ├── check_antipatterns.py        # 可信卫生静态闸（0 sorry/axiom/native_decide）
│   └── check_codegen.py             # codegen 登记表与清单校验
├── lean/
│   ├── lean-toolchain               # 锁定 Lean 正式版（leanprover/lean4:v4.37.0）
│   ├── lakefile.toml / lake-manifest.json
│   ├── Kepler/{Statement,DensityBridge,Spec,Assembly,Final}.lean
│   ├── Kepler/{Geom,Text,Graphs,LP,Nli}/
│   └── scripts/{AxiomAudit,FastReplay}.lean # 标准三审计与零 `unsafe` 裸内核重放器
└── docs/
    ├── AUDIT.md                     # 可复现证据与独立审计档案
    ├── priority-queue.md            # 实时工程账本与 v2.4 总结
    ├── architecture.md              # 五支柱证书架构与 TCB 设计
    ├── statement-fidelity.md        # Flyspeck 与三合一顶层陈述审计
    ├── submission-readiness.md        # 外部评测平台与 Mathlib/OSS 外溢清单
    └── tools.md                     # 编译、验收与重放工具手册
```

---

## 全新克隆复现与验证

前置环境：[elan](https://github.com/leanprover/elan)（自动读取 `lean/lean-toolchain` `v4.37.0`）；静态闸与 `verify.py`/`run_leanchecker.py` 可选依赖 Python `≥ 3.12`。**普通验证者无需 C/C++17、GLPK 或运行任何 codegen 脚本**——全部 `358` 个活跃生成证书 `.lean` 文件均直接追踪在 git 中。

> `defaultTargets = ["KeplerSpec"]` 已覆盖完整证明；`≤ 36 GB` 内存机器请设 `LEAN_NUM_THREADS=6`（12 核 36 GiB 机器可设 `9`），勿运行 `lake build Kepler`（通配全树）。

```sh
# 1. 标准 Lake 编译（默认构建 KeplerSpec，涵盖 Kepler.Final）+ 标准三 `#print axioms`
(cd lean && lake exe cache get && LEAN_NUM_THREADS=6 lake build && lake env lean scripts/AxiomAudit.lean)
# （可选：带实时 RSS 护栏与逐模块耗时 TSV 的构建脚本：）
# python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms

# 2. （可选）静态治理与可信卫生门禁（0 Lean）
python3 scripts/check_acceptance_targets.py
python3 scripts/check_antipatterns.py
python3 scripts/check_codegen.py

# 3. 独立裸 C++ 内核全库重验 Kepler.Spec 闭包（FastReplay，约 15m 19s）
python3 scripts/run_leanchecker.py --root Kepler.Spec --fast-replay --max-workers 5 --max-ram-gb 24 --resume --state-file /tmp/lc_final.json
```

### 开发者维护：证书再生与哈希校验（`codegen/`）

仅维护者改动生成器或种子时才需要 C/C++17 与 GLPK：

```sh
# 快速校验已入库生成证书的 SHA-256 清单（< 0.2s，无需 GLPK）
python3 scripts/materialize_certs.py --all --verify-only

# 离线全量再生并比特精确校验（需要 C/C++17 + GLPK）
python3 scripts/materialize_certs.py --all --verify
```

最新 `v2.3` 终验锚点（`8facb18` / `c483c8b`：`1,019` 模块、**`3.065 CPU·h`**、**`24m 17s`** 0-cache 冷编译、`1,019 / 1,019` `FastReplay` `20m 18s` / `1.675 CPU·h`、`599 / 599` 入库生成证书比特精确复现、`0/0` 超 `2,000` LOC 豁免）、前版 `v2.2.0`（`0248033`：`3.510 CPU·h`、`26m 59s`、`1,303 / 1,303` `FastReplay` `22m 34s` / `1.864 CPU·h`，并于 `2026-12-19` 在标准 6h 评测机上用 `5h 19m` 一次通过官方 [`lean-eval`](https://lean-lang.org/eval/problems/kepler_conjecture/) 验收）、历史 `v2.1.0`（`45m 42s`、`1,656 / 1,656` `leanchecker`）及 `v2.0.0` 审计档案（`2,848 / 2,848` + `SafeVerify`）见 [`docs/AUDIT.md`](docs/AUDIT.md)，实时推进清单见 [`docs/priority-queue.md`](docs/priority-queue.md)，技术论文见 [`paper/kepler_lean4.pdf`](paper/kepler_lean4.pdf)，槽位与内存协议见 [`AGENTS.md`](AGENTS.md) §4–5。

---

## 参考资料

- T. Hales,《*Dense Sphere Packings: A Blueprint for Formal Proofs*》, Cambridge University Press, 2012
- T. Hales et al.,《*A Formal Proof of the Kepler Conjecture*》, Forum of Mathematics, Pi, 2017
- 原版 Flyspeck（`flyspeck/flyspeck`、`flyspeck/kepler98`）、Isabelle AFP `Flyspeck-Tame` 与 `mathlib4`
