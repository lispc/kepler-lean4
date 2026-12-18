# 开普勒猜想：Lean 4 形式化重证

[English README](README.md) · **技术论文**：[`paper/kepler_lean4.pdf`](paper/kepler_lean4.pdf) · **研发历史归档仓**：[`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)（已归档）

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

| 指标 | 原版 Flyspeck (2014) | 本项目 (`v2.1.0`) |
|---|---|---|
| **证明助手** | `HOL Light + Isabelle/HOL` | `单一 Lean 4 + Mathlib` |
| **公理 / TCB** | `跨系统导入 + by eval` | `仅标准三公理` |
| **独立重验** | `OCaml + Isabelle SML` | `1,656/1,656 leanchecker (48m)` |
| **手写代码量** | `~701.6k (.hl + .thy)` | `382.9k 入库 (v2.0: 499.8k)` |
| **全量冷编译 (`CPU·h`)** | `~5,000+ (Azure)` | `5.40 (45m 42s, 3.7×)` |
| **峰值内存 / `.olean`** | `数 GB 镜像` | `3.36 GiB / 321 MiB 公有` |
| **Phase 2：tame 图** | `19,715 张` | `3,129 张 S7 图 (StaticPeel)` |
| **Phase 3：线性规划** | `~50,000 道 (30–100+ h)` | `11,347 叶 (DenseCore Tier-3)` |
| **Phase 4：非线性** | `~985 题，数百万叶` | `多引擎证书栈 (2.81 h)` |
| **顶层陈述** | `Flyspeck 计数上界` | `三合一 (Flyspeck + SAIR + lean-eval)` |

---

## 五支柱架构（`v2.1.0` / `ee4c5bd`，`Kepler.Spec` 共 `1,656` 模块）

| 支柱 | 职责范围 | 入库规模 (`708` / `382.9k`) | 冷编耗时 (`fa663d4`) |
|---|---|---:|---:|
| **顶层入口与桥** | `Statement`、`DensityBridge`、`Assembly`、`Final`、`Spec` | `5` / `1.3k` | `0.003 h` |
| **1. `Kepler/Geom/`** | 体积、立体角、二面角、Cayley–Menger | `10` / `4.1k` | `0.009 h` |
| **2. `Kepler/Text/`** | 超图、Fan、三角、堆积、`Quad/PentHexDirect` | `211` / `109.4k` | `0.986 h` |
| **3. `Kepler/Graphs/`** | `StaticPeel` Jordan 剥皮 + `StaticCert` Iso-DAG | `95` / `63.6k` | `0.914 h` |
| **4. `Kepler/LP/`** | `DenseCore` Farkas 对偶 + `GeoCore` + `Tables` + `Model` | `126` / `59.4k` | `0.649 h` |
| **5. `Kepler/Nli/`** | `FlatCoreV2`、`FermatPoly`、`BernPoly`、`FlatJet56`、母定理 | `261` / `145.1k` | `2.810 h` |

全部 `1,022` 个 `.gitignore` 证书分片均可从 `42.7 MiB` 入库 `codegen/` 种子确定性物化（`1,022 / 1,022` SHA-256 校验通过）。

---

## 仓库结构

```text
kepler-lean4/
├── README.md / README.zh.md
├── LICENSE / CITATION.cff           # MIT 许可证与学术引用元数据
├── AGENTS.md                        # 编译护栏、代码卫生与验收硬规则
├── DECISIONS.md                     # 架构裁决日志（ADRs）
├── paper/kepler_lean4.pdf           # arXiv 格式技术论文与 LaTeX 源码
├── codegen/                         # 证书生成器 + 种子 + SHA-256 清单
├── scripts/
│   ├── materialize_certs.py         # 一键生成并校验全部 24 个活跃证书分片族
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
│   └── scripts/AxiomAudit.lean      # 标准三 `#print axioms` 审计脚本
└── docs/
    ├── AUDIT.md                     # 可复现证据与独立审计档案
    ├── priority-queue.md            # 实时工程账本与 v2.1 推进路线
    ├── architecture.md              # 五支柱证书架构与 TCB 设计
    ├── statement-fidelity.md        # Flyspeck 与三合一顶层陈述审计
    ├── submission-readiness.md        # 外部评测平台与 Mathlib/OSS 外溢清单
    └── tools.md                     # 编译、验收与重放工具手册
```

---

## 全新克隆复现与验证

前置环境：[elan](https://github.com/leanprover/elan)（自动读取 `lean/lean-toolchain` `v4.37.0`）与 Python `≥ 3.12`。

> `defaultTargets = ["KeplerSpec"]` 已覆盖完整证明；`≤ 36 GB` 内存机器请设 `LEAN_NUM_THREADS=6`，勿运行 `lake build Kepler`（通配全树）。

```sh
# 1. 从入库种子物化全部 24 个活跃证书族（< 2 分钟）
python3 scripts/materialize_certs.py --all --verify

# 2. 运行全部静态治理与可信卫生门禁（0 Lean）
python3 scripts/check_codegen.py
python3 scripts/check_acceptance_targets.py
python3 scripts/check_antipatterns.py

# 3. 标准 Lake 编译（默认构建 KeplerSpec，涵盖 Kepler.Final）+ 标准三 `#print axioms`
(cd lean && lake exe cache get && LEAN_NUM_THREADS=6 lake build && lake env lean scripts/AxiomAudit.lean)
# （可选：带实时 RSS 护栏与逐模块耗时 TSV 的构建脚本：）
# python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms

# 4. 独立裸 C++ 内核全库重验 Kepler.Spec 闭包
python3 scripts/run_leanchecker.py --root Kepler.Spec --max-workers 6 --max-ram-gb 22 --resume --state-file /tmp/lc_final.json
```

完整 `v2.1.0` 冷编译与全图重验实测（`45m 42s`、`1,656 / 1,656` `leanchecker`）及 `v2.0.0` 审计档案（`2,848 / 2,848` + `SafeVerify`）见 [`docs/AUDIT.md`](docs/AUDIT.md)，实时推进清单见 [`docs/priority-queue.md`](docs/priority-queue.md)，技术论文见 [`paper/kepler_lean4.pdf`](paper/kepler_lean4.pdf)，槽位与内存协议见 [`AGENTS.md`](AGENTS.md) §4–5。

---

## 参考资料

- T. Hales,《*Dense Sphere Packings: A Blueprint for Formal Proofs*》, Cambridge University Press, 2012
- T. Hales et al.,《*A Formal Proof of the Kepler Conjecture*》, Forum of Mathematics, Pi, 2017
- 原版 Flyspeck（`flyspeck/flyspeck`、`flyspeck/kepler98`）、Isabelle AFP `Flyspeck-Tame` 与 `mathlib4`
