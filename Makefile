# Kepler 猜想 Lean 4 形式化项目 — Makefile
#
# ⚠ 全树构建被 AGENTS §4 永久禁止（lake 全核扇出实测 12 路并发 → 内存枯竭 →
#   内核事故；且默认 target 闭包不含根定理，build 成功不构成验收）。
#   工具链默认（2026-12-01 用户裁决，Lean 4.32.2）：`.lake` = 4.32 池，
#   `lean/lean-toolchain` = v4.32.2；4.36 世界整体存档于 `.lake-436`（保留不删）。
#   默认构建 = Text-only target `KeplerText`（roots = ["Kepler.TextCapstone"]，
#   闭包 885 模块），见 lean/lakefile.toml 的 defaultTargets 与
#   docs/MIGRATION-436.md。
#   legacy lib `Kepler`（glob 全部 Kepler/** ⇒ 11k 模块 + lean/Kepler.lean
#   聚合器）永远不要构建；它保留仅为让单模块 target 有 glob 成员资格。
#   下方 build/check/reprove 是闸门：打印指引并 exit 1（P0-2，
#   eng-acceptance-gate-w1，2026-11-23 用户明批）。旧全树入口只保留
#   build-legacy-unsafe / check-legacy-unsafe 作考古对照——其语义已是
#   defaultTargets（KeplerText），不是 legacy 全树；会清空 .lake/build 的
#   旧 reprove 配方已删除。
#
# 验收 root = Kepler.Final（P0-1，2026-11-23 用户明批）：
#   唯一验收语言 = `#print axioms Kepler.the_kepler_conjecture_e2e`
#   （lean/Kepler/Final.lean 文末；lean/scripts/AxiomAudit.lean 含同一探针）。
#   lakefile 命名验收 target = KeplerAcceptance（roots = ["Kepler.Final"]），
#   声明入口见 lean/lakefile.toml；迁移口径见 docs/MIGRATION-436.md。
#   静态自检（零编译、零 lake）：make acceptance-check
#
# 常用目标：
#   make build / check / reprove   —— 全树构建闸（打印指引并 exit 1，见上）
#   make acceptance-check          —— 静态验收自检：lakefile 断言 + sorry census 对账
#   make gen-wt1                   —— 生成 221 个 wt1 模块（幂等；干净 checkout 先跑这条）
#   make check-wt1                 —— 只校验那 221 个文件的 sha256（零生成、零编译）
#   make compute                   —— 重跑不受信任的生成器/求解器（Phase 2+ 填充）

.PHONY: build check reprove compute cache acceptance-check gen-wt1 check-wt1 \
	check-codegen check-antipatterns materialize \
	build-legacy-unsafe check-legacy-unsafe

export PATH := $(HOME)/.elan/bin:$(PATH)

# P0-2：遗留全树入口隔离（AGENTS §4）。多目标共用同一配方。
# 先跑 gen-wt1：221 个 W1DC_*.lean 是生成物（tracked 数据 + 生成器在
# lean/scripts/wt1emit/），干净 checkout 里不存在，任何编译前都必须先物化。
build check reprove: gen-wt1
	@echo "ERROR: 禁止全树构建（lake build）—— AGENTS.md §4。"
	@echo "  默认构建只有 defaultTargets = KeplerText（Text 锥 885 模块）；验收 root = Kepler.Final，"
	@echo "  验收走编排者岛协议（单文件 lean -o）+ #print axioms。"
	@echo "  零编译静态自检：make acceptance-check；考古对照：build/check-legacy-unsafe（勿跑）。"
	@exit 1

# 考古入口：只构建 defaultTargets（KeplerText，885 模块），不是 legacy 全树。
# legacy lib `Kepler` 的 glob 全树（11k 模块 + Kepler.lean 聚合器）被 AGENTS §4
# 永久禁止；本目标仅为历史命令保留，勿当作验收（验收 = 岛协议 + 编排者亲跑
# #print axioms）。
build-legacy-unsafe:
	@echo "WARNING: 只构建 defaultTargets（KeplerText），不是 legacy 全树。"
	@echo "  legacy 全树（lib Kepler 的 glob，11k 模块）被 AGENTS §4 禁止；"
	@echo "  验收请用岛协议直编单文件 + 编排者亲跑 #print axioms（AGENTS §4/§5）。"
	cd lean && lake build

# 旧公理审计（2026-09 旧口径 4 探针 + 现已并入的根面探针，见 lean/scripts/AxiomAudit.lean）。
# 该脚本依赖完整 4.32 池的 olean 面：在 Text-only 默认 target 之外缺
# Kepler.Assembly olean 时会失败，仅供考古；现行验收语言 =
# `#print axioms Kepler.the_kepler_conjecture_e2e`
# （见 lean/Kepler/Final.lean 与 docs/MIGRATION-436.md）。
check-legacy-unsafe: build-legacy-unsafe
	cd lean && lake env lean scripts/AxiomAudit.lean

# P0-1/P0-3 静态验收自检：不触发任何编译与 lake。
# 依赖 gen-wt1：干净 checkout 里 221 个生成物不存在，census 的 token pin 需要它们。
acceptance-check: gen-wt1
	python3 scripts/check_acceptance_targets.py
	python3 scripts/sorry_census.py --check --no-tsv

# wt1 生成物：数据 lean/scripts/wt1emit/boxes221.json + 生成器 → 221 个
# Kepler/Text/TaylorSecond/W1DC_*.lean（git-ignored；见 lean/scripts/wt1emit/README.md）。
# gen-wt1 幂等：文件已与 manifest.sha256 一致时不动（mtime 不变 ⇒ 不触发重编）。
gen-wt1:
	python3 -I lean/scripts/wt1emit/gen_all.py

check-wt1:
	python3 -I lean/scripts/check_wt1_generated.py

# Codegen 静态治理闸（零编译）：校验 codegen/REGISTRY.tsv 与 codegen/lib/emit.py 自检。
check-codegen:
	python3 scripts/check_codegen.py

# 静态反模式与信任卫生闸（零编译）：零 sorry/axiom/native_decide/unsafe、零 -/ 雷区、基线守卫。
check-antipatterns:
	python3 scripts/check_antipatterns.py

# 从紧凑入仓种子一键物化全部 24 族 Kepler.Final 证书分片并做 100% SHA-256 校验。
materialize:
	python3 scripts/materialize_certs.py --all --verify

cache:
	cd lean && lake exe cache get

compute:
	@echo "TODO: pipeline 生成器尚未实现（Phase 2+）"
