# 工具与操作手册（`tools.md`）

> **LIVE** — `Lean + Mathlib v4.37.0` + 五支柱架构下的核心脚本与验收入口。规则以 [`../AGENTS.md`](../AGENTS.md) 为准，实时指标以 [`priority-queue.md`](priority-queue.md) 为准。

---

## 1. 标准 `lake build` 与内存受控编译

按 2026-12-20 裁决，全部活跃 `Kepler.Spec` 生成证书 `.lean` 文件直接显式追踪在 git 中；**普通验证者无需安装 C/C++、GLPK 或运行 `materialize_certs.py`**。`lean/lakefile.toml` 的 `defaultTargets = ["KeplerSpec"]` 已覆盖完整证明（禁运行 `lake build Kepler` 全树通配构建）。

```bash
# 标准构建（<= 36 GB 内存机器用 LEAN_NUM_THREADS=6 限流；>= 64 GB 可直接 lake build）
cd lean && lake exe cache get
LEAN_NUM_THREADS=6 lake build

# 可选：带实时 RSS 护栏与逐模块耗时 TSV 的构建 + 公理审计
python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms --log-tsv verify.tsv
```

**单模块受护编译（Lean 4.37.0 `module` 系统）**：
- 通过共享五槽锁脚本 `lean --threads=1`（`nice -n 19`，原子锁 `/tmp/lean_slot{1..5}.d`，总 `lean` 进程 `≤ 5` ∧ 总 RSS `≤ 24 GiB` ∧ `kern.memorystatus_vm_pressure_level < 2`）。
- 若输出至临时路径 `<stem>.tmp.<pid>.olean`，必须同时原子替换存在的伴生文件（`.olean`、`.olean.server`、`.olean.private`，若启用 IR 则含 `.ir`、`.ir.sig`），否则会出现 `region_reader` 地址重叠错误。

---

## 2. 静态治理与卫生门禁（0 Lean）

提交或合入任何改动前，必须三闸全绿：

```bash
python3 scripts/check_codegen.py             # REGISTRY.tsv + emit.py 自检 + 无硬编码路径
python3 scripts/check_acceptance_targets.py  # lakefile 目标 + Final/Spec 闭包 + 入口对齐
python3 scripts/check_antipatterns.py        # 0 sorry/native_decide/axiom、0 stray -/、LOC/all_goals 守卫
```

---

## 3. 独立裸 C++ 内核重放（`FastReplay` / `leanchecker`）

```bash
# 全库 100% 裸核重放（默认 --fast-replay 走零 unsafe FastReplay；去掉则用原版 C++ leanchecker）
python3 scripts/run_leanchecker.py --root Kepler.Spec --fast-replay --max-workers 5 --max-ram-gb 24 --resume --state-file /tmp/lc_final.json
```

单模块手工重放时：设置 `LEAN_PATH="<pool>:$TC/lib/lean:<pkg_paths>"` 并向 `$TC/bin/leanchecker` 传入精确模块名（禁止传目录前缀名，以免触发子树全扫引发 OOM）。

---

## 4. 唯一验收入口与 `#print axioms` 探针

- 命名验收 target 为 **`KeplerAcceptance`**（`roots = ["Kepler.Final"]`）与 **`KeplerSpec`**（`roots = ["Kepler.Spec"]`，即 `defaultTargets`）。
- 唯一验收语言为编排者亲跑 `#print axioms`（`lean/scripts/AxiomAudit.lean` / `lean/Kepler/Spec.lean`），确认 `Kepler.the_kepler_conjecture_e2e`、`Kepler.the_kepler_conjecture`、`Kepler.spherePackingConstant_three_eq`、`Kepler.leanEval_delta_three_eq` 严格仅依赖 `[propext, Classical.choice, Quot.sound]`。

---

## 5. 开发者证书再生与哈希校验（普通验证者无需运行）

`codegen/`、种子文件与 `scripts/materialize_certs.py` 现为**开发者/维护者工具**（改动生成器或做比特精确复现审计时使用）：

```bash
# 仅校验磁盘现有生成证书 SHA-256 清单（< 0.2s，无需 C/C++ 或 GLPK）
python3 scripts/materialize_certs.py --all --verify-only

# 从种子离线全量再生并校验全部活跃族清单（需要 C/C++17 + GLPK）
python3 scripts/materialize_certs.py --all --verify
```
