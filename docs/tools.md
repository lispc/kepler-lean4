# 工具与操作手册（`tools.md`）

> **LIVE** — `Lean + Mathlib v4.37.0` + 五支柱架构下的核心脚本与验收入口。规则以 [`../AGENTS.md`](../AGENTS.md) 为准，实时指标以 [`priority-queue.md`](priority-queue.md) 为准。

---

## 1. 证书分片物化（Clean-Clone）

`Kepler.Spec` 中全部 `.gitignore` 证书分片（`24` 族 `1,697` 个条目）均由 `codegen/` 种子确定性生成：

```bash
# 生成缺失/改动分片并校验全部 24 族 SHA-256 清单
python3 scripts/materialize_certs.py --all --verify

# 仅校验磁盘现有分片哈希（< 0.2s）
python3 scripts/materialize_certs.py --all --verify-only
```

---

## 2. 静态治理与卫生门禁（0 Lean）

提交或合入任何改动前，必须三闸全绿：

```bash
python3 scripts/check_codegen.py             # 58 族 REGISTRY.tsv + emit.py 自检 + 无硬编码路径
python3 scripts/check_acceptance_targets.py  # lakefile 目标 + Final/Spec 闭包 + 入口对齐
python3 scripts/check_antipatterns.py        # 0 sorry/native_decide/axiom、0 stray -/、LOC/all_goals 守卫
```

---

## 3. 内存受控 DAG 编译与五槽单模块编译

**永久禁止裸跑 `lake build`**（`lake` 无并发内存上限，易触发 OOM）。

```bash
# 全量或增量内存受控构建 + 根定理 #print axioms 审计
python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms
```

**单模块受护编译（Lean 4.37.0 `module` 系统）**：
- 通过共享五槽锁脚本 `lean --threads=1`（`nice -n 19`，原子锁 `/tmp/lean_slot{1..5}.d`，总 `lean` 进程 `≤ 5` ∧ 总 RSS `≤ 24 GiB` ∧ `kern.memorystatus_vm_pressure_level < 2`）。
- 若输出至临时路径 `<stem>.tmp.<pid>.olean`，必须同时原子替换存在的 **5 个伴生文件**（`.olean`、`.olean.server`、`.olean.private`、`.ir`、`.ir.sig`），否则会出现 `region_reader` 地址重叠错误。

---

## 4. 唯一验收入口与 `#print axioms` 探针

- 命名验收 target 为 **`KeplerAcceptance`**（`roots = ["Kepler.Final"]`）与 **`KeplerSpec`**（`roots = ["Kepler.Spec"]`）。
- `lean/lakefile.toml` 中的 `defaultTargets = ["KeplerText"]`（`Kepler.Text.Capstone`）仅覆盖 Text 锥，**不是全库验收**。
- 唯一验收语言为编排者亲跑 `#print axioms`（`lean/scripts/AxiomAudit.lean` / `lean/Kepler/Spec.lean`），确认 `Kepler.the_kepler_conjecture_e2e`、`Kepler.the_kepler_conjecture`、`Kepler.spherePackingConstant_three_eq`、`Kepler.leanEval_delta_three_eq` 严格仅依赖 `[propext, Classical.choice, Quot.sound]`。

---

## 5. 独立裸 C++ 内核重放（`leanchecker`）

```bash
# 全库 100% 裸核重放（自动独占调度前缀碰撞模块，支持断点续跑）
python3 scripts/run_leanchecker.py --root Kepler.Spec --max-workers 6 --max-ram-gb 22 --resume --state-file /tmp/lc_final.json
```

单模块手工重放时：设置 `LEAN_PATH="<pool>:$TC/lib/lean:<pkg_paths>"` 并向 `$TC/bin/leanchecker` 传入精确模块名（禁止传目录前缀名，以免触发子树全扫引发 OOM）。
