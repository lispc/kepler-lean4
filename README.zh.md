# 开普勒猜想：Lean 4 形式化重证

[English](README.md) · [`lean-eval` 已通过](https://lean-lang.org/eval/problems/kepler_conjecture/) · [论文 (`PDF`)](paper/kepler_lean4.pdf) · [审计档案 (`docs/AUDIT.md`)](docs/AUDIT.md)

基于 **Lean 4 + Mathlib**（`v4.37.0`）单内核重证的**开普勒猜想**端到端无条件形式化证明：$\mathbb{R}^3$ 中全等球堆积的密度上确界为 **$\pi / \sqrt{18} \approx 0.74048$**。

[`lean/Kepler/Final.lean`](lean/Kepler/Final.lean) 与 [`lean/Kepler/Spec.lean`](lean/Kepler/Spec.lean) 导出的全部顶层定理均严格仅依赖**标准三公理**——零 `sorryAx`、零 `native_decide`、零自定义或跨系统公理：

```lean
#print axioms Kepler.the_kepler_conjecture_e2e        -- [propext, Classical.choice, Quot.sound]
#print axioms Kepler.spherePackingConstant_three_eq   -- [propext, Classical.choice, Quot.sound]
#print axioms Kepler.leanEval_delta_three_eq          -- [propext, Classical.choice, Quot.sound]
```

## 原版 Flyspeck vs. `kepler-lean4` (`v2.4.0`)

| 指标 | Flyspeck (2014/2017) | `kepler-lean4` | 优势 / 倍数 |
|---|---|---|---:|
| **证明器 / TCB** | HOL Light + Isabelle + `by eval` | 单一 Lean 4 (`v4.37.0`)，标准三 | 单内核 |
| **顶层陈述** | 仅计数上界 | Flyspeck + SAIR P15 + `lean-eval` | 含无条件 FCC 下界 |
| **手写代码量** | ~701.6k (`.hl` + `.thy`) | **345.6k**（`441` 文件；+ `252.0k` 入库生成） | **小 2.03×** |
| **Phase 2：tame 图** | 19,715（`by eval`） | **576**（`StaticPeel` + `StaticCert`） | **少 34.2×** |
| **Phase 3：线性规划** | ~50,000 道（30–100+ h） | **7,125** 叶（`DenseCore`，`0.113 h` 重放） | **快 >260×** |
| **Phase 4：非线性** | ~985 题（数百万叶） | **0.928 h** 编译 / **0.588 h** 重放 | 纯 `Nat` / Bernstein |
| **冷编译 (`CPU·h`)** | ~5,000+（Azure 集群） | **2.631**（`19m 33s` `-j6` / `17m 07s` `-j9`） | **省 ~1,900×** |
| **峰值内存** | 数 GB 镜像 | **2.95 GiB** 编译（总和 `9.07 GiB`）/ **1.99 GiB** 重放 | 16 GiB 可跑 |
| **多内核交叉验证** | OCaml + SML 双内核 | **`FastReplay`**（`15m 19s`）+ **`con-ron`**（`7m 12s`）+ **`con-leche`**（`11m 02s`）+ **`nanoda`**（`13m 16s`） | **4 套独立内核** |

## 五支柱架构（`Kepler.Spec` 共 `788` 模块）

| 支柱 | 职责范围 | 入库规模 (`799`f / `597.6k`) | 模块墙钟 | `FastReplay` |
|---|---|---:|---:|---:|
| **顶层与桥** | `Statement`、`DensityBridge`、`Assembly`、`Final`、`Spec` | `5` / `1.3k` | `0.002 h` | `0.003 h` |
| **`Kepler/Geom/`** | 体积、立体角、二面角、Cayley–Menger | `5` / `2.8k` | `0.003 h` | `0.003 h` |
| **`Kepler/Text/`** | 超图、Fan、堆积、`Quad/PentHexDirect` | `132` / `123.0k` | `0.273 h` | `0.153 h` |
| **`Kepler/Graphs/`** | `StaticPeel` Jordan 剥皮 + `StaticCert` Iso-DAG | `182` / `157.6k` | `0.477 h` | `0.397 h` |
| **`Kepler/LP/`** | `DenseCore` Farkas 对偶 + `GeoCore` + `Model` | `88` / `63.0k` | `0.175 h` | `0.113 h` |
| **`Kepler/Nli/`** | `Analytic56/Lp/Ext`、`Fermat5D`、`BernPoly`、母定理 | `387` / `249.9k` | `0.928 h` | `0.588 h` |

全部 `358` 个活跃生成证书 `.lean` 文件（`252.0k` LOC / `56.94 MB`）已直接纳入 git 追踪，**普通验证者无需 C/C++17、GLPK 或任何 codegen 步骤**。全部外部生成器均在 TCB 之外。

## 全新克隆验证

只需 [elan](https://github.com/leanprover/elan)（自动选中 `leanprover/lean4:v4.37.0`）；可选脚本依赖 Python `≥ 3.12`。请勿运行 `lake build Kepler`（通配全树）。

```sh
# 全量编译（defaultTargets = ["KeplerSpec"]）+ 标准三审计（~19m 33s -j6 / ~17m 07s -j9）
(cd lean && lake exe cache get && LEAN_NUM_THREADS=6 lake build && lake env lean scripts/AxiomAudit.lean)

# 可选静态治理与卫生闸（0 Lean）
python3 scripts/check_acceptance_targets.py && python3 scripts/check_antipatterns.py && python3 scripts/check_codegen.py

# 独立裸内核重放全部 788 模块（~15m 19s，峰值 ~2 GiB RSS）
python3 scripts/run_leanchecker.py --root Kepler.Spec --fast-replay --max-workers 5 --max-ram-gb 24 --state-file /tmp/lc_final.json

# 外部 NDJSON 内核交叉验证（con-leche 11m 02s、con-ron 7m 12s、nanoda_bin 13m 16s；严格标准三）
(cd lean && lake env leanexport Kepler.Spec -- Kepler.Spec.the_kepler_conjecture_e2e Kepler.Spec.the_kepler_conjecture Kepler.Spec.spherePackingConstant_three_eq Kepler.Spec.leanEval_delta_three_eq > /tmp/spec.ndjson)
con-leche --verified --jobs=6 /tmp/spec.ndjson && con-ron --verified --jobs=6 /tmp/spec.ndjson
# nanoda_bin：设置 permitted_axioms=["propext","Classical.choice","Quot.sound"], unpermitted_axiom_hard_error=true
```

维护者改动生成器后可运行 `python3 scripts/materialize_certs.py --all --verify` 从 `codegen/` 下 `34.90 MiB` 种子比特精确再生校验（需 C/C++17 + GLPK；`--verify-only` `< 0.2s` 校验 SHA-256）。

## 文档与参考

- **文档**：[`docs/AUDIT.md`](docs/AUDIT.md) · [`docs/architecture.md`](docs/architecture.md) · [`docs/statement-fidelity.md`](docs/statement-fidelity.md) · [`docs/tools.md`](docs/tools.md) · [`AGENTS.md`](AGENTS.md) · [`LICENSE`](LICENSE)
- **归档**：[`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)（只读开发历史）
- **参考**：T. Hales,《*Dense Sphere Packings*》(2012)；T. Hales et al.,《*A Formal Proof of the Kepler Conjecture*》(2017)；`mathlib4`
