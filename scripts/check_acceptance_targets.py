#!/usr/bin/env python3
"""验收 target 静态自检（P0-1，eng-acceptance-gate-w1，2026-11-23 用户明批）。

零编译、零 lake、只读。断言：
1. `lean/lakefile.toml` 存在一个 `[[lean_lib]]`，其 `roots` 含 `"Kepler.Final"`
   （即命名验收 target `KeplerAcceptance`）；
2. `defaultTargets` 是 4.36 的 Text-only 入口 `["KeplerText"]`
   （2026-11-27 用户裁决：默认只编 Text，其余为 legacy；验收 root 仍不进默认）；
3. `lean/Kepler/Final.lean` 存在且含根定理探针
   `#print axioms ... the_kepler_conjecture_e2e`（唯一验收语言，AGENTS §1/§5）；
4. 验收文档三处注明验收 root：`AGENTS.md` §5、`docs/tools.md` §4、`Makefile`；
5. 遗留入口隔离（P0-2）：`Makefile` 的 build/check/reprove 是闸门（exit 1），
   `*.legacy-unsafe` 仅考古；`.github/workflows/ci.yml` 无 `lake build` 且只在
   `workflow_dispatch` 触发；`lean/scripts/AxiomAudit.lean` 含根面探针；
6. import 图（纯静态）：报告 `Kepler.Final` 的 import 闭包规模，并断言它不在
   defaultTargets 闭包内（这正是 P0-1 的问题证据：default build 成功 ≠ 验收）。

退出码：0 = 全部断言通过；1 = 任一失败。CI 静态闸直接调用本脚本。
"""
from __future__ import annotations

import os
import re
import sys

try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    sys.exit("ERROR: 需要 Python >= 3.11（tomllib）")

BLOCK_COMMENT = re.compile(r"/-.*?-/", re.S)
LINE_COMMENT = re.compile(r"--[^\n]*")
IMPORT_RE = re.compile(
    r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.'«»]+)",
    re.M,
)
EXTERNAL_TOP = {
    "Mathlib", "Init", "Std", "Lean", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "Cli",
}
EXPECTED_FINAL_CLOSURE = 1691
EXPECTED_SPEC_CLOSURE = 1692
ROOT_PROBE = "the_kepler_conjecture_e2e"

FAILS: list[str] = []


def read(path: str) -> str:
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        return f.read()


def check(name: str, ok: bool, detail: str = "") -> None:
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f" —— {detail}" if detail else ""))
    if not ok:
        FAILS.append(name)


def main() -> int:
    repo = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

    # ---- 1/2 lakefile ----
    lf_path = os.path.join(repo, "lean", "lakefile.toml")
    with open(lf_path, "rb") as f:
        lf = tomllib.load(f)
    libs = lf.get("lean_lib", [])
    acc = [lib for lib in libs if "Kepler.Final" in (lib.get("roots") or [])]
    check("lakefile 存在 roots 含 Kepler.Final 的 lean_lib（KeplerAcceptance）",
          bool(acc), "; ".join(lib.get("name", "?") for lib in acc) or "无")
    default_targets = lf.get("defaultTargets")
    check("defaultTargets == [\"KeplerText\"]（4.36 Text-only 默认）",
          default_targets == ["KeplerText"],
          f"当前 = {default_targets}")
    text_lib = [lib for lib in libs
                if lib.get("name") == "KeplerText"
                and (lib.get("roots") or []) == ["Kepler.Text.Capstone"]]
    check("Text-only target 名为 KeplerText 且 roots = [Kepler.Text.Capstone]",
          len(text_lib) == 1, f"当前 = {text_lib or '无'}")
    acc_names = [lib.get("name") for lib in acc]
    check("验收 target 名为 KeplerAcceptance", acc_names == ["KeplerAcceptance"],
          f"当前 = {acc_names}")
    spec_lib = [lib for lib in libs
                if lib.get("name") == "KeplerSpec"
                and (lib.get("roots") or []) == ["Kepler.Spec"]]
    check("Spec target 名为 KeplerSpec 且 roots = [Kepler.Spec]",
          len(spec_lib) == 1, f"当前 = {spec_lib or '无'}")
    legacy_lib = [lib for lib in libs if lib.get("name") == "KeplerLegacyRoots"]
    legacy_dir = os.path.join(repo, "lean", "Kepler", "LP", "Legacy")
    check("KeplerLegacyRoots 与 Kepler/LP/Legacy/ 已完全退役（零 legacy 根）",
          len(legacy_lib) == 0 and not os.path.exists(legacy_dir),
          f"legacy_lib={len(legacy_lib)}, legacy_dir_exists={os.path.exists(legacy_dir)}")

    # ---- 3 根文件与探针 ----
    final_path = os.path.join(repo, "lean", "Kepler", "Final.lean")
    ok_final = os.path.isfile(final_path)
    check("lean/Kepler/Final.lean 存在", ok_final)
    if ok_final:
        final_text = read(final_path)
        probe_ok = re.search(r"#print\s+axioms\s+(?:\w+\.)?%s\b" % ROOT_PROBE,
                             final_text) is not None
        check("Final.lean 含根定理 #print axioms 探针", probe_ok, ROOT_PROBE)

    # ---- 4 验收文档三处注明 ----
    agents = read(os.path.join(repo, "AGENTS.md"))
    tools = read(os.path.join(repo, "docs", "tools.md"))
    makefile = read(os.path.join(repo, "Makefile"))
    sec5 = agents.split("## 5.", 1)[-1].split("## 6.", 1)[0]
    check("AGENTS.md §5 注明验收 root = Kepler.Final",
          "Kepler.Final" in sec5 and "KeplerAcceptance" in sec5)
    tools_s4 = tools.split("## 4.", 1)[-1].split("## 5.", 1)[0]
    check("docs/tools.md §4 注明验收 root = Kepler.Final",
          "Kepler.Final" in tools_s4 and "KeplerAcceptance" in tools_s4)
    check("Makefile 注明验收 root = Kepler.Final",
          "Kepler.Final" in makefile and "KeplerAcceptance" in makefile)

    # ---- 5 遗留入口隔离（P0-2） ----
    # 2026-11-28 refactor-a3：拆除全树误触扳机后的强化断言。
    # (a) build/check/reprove 仍是闸门（exit 1）；
    # (b) Makefile 不再含任何 rm -rf（旧 reprove 配方会清空 .lake/build，已删除）；
    # (c) legacy-unsafe 目标只允许 defaultTargets（KeplerText）语义，唯一裸
    #     `lake build` 必须伴随「不是 legacy 全树」警告。
    gate = re.search(r"^build check reprove:.*?(?=^\S)", makefile, re.M | re.S)
    check("Makefile build/check/reprove 为闸门（exit 1）",
          gate is not None and "exit 1" in gate.group(0))
    check("Makefile 保留 legacy-unsafe 考古入口且含「禁止全树构建」",
          "legacy-unsafe" in makefile and "禁止全树构建" in makefile)
    check("Makefile 不再含 rm -rf（禁止清空 .lake/build）",
          re.search(r"rm\s+-rf", makefile) is None)
    check("Makefile 已删除 reprove-legacy-unsafe 目标",
          "reprove-legacy-unsafe" not in makefile)
    build_legacy = re.search(r"^build-legacy-unsafe:.*?(?=^\S)",
                             makefile, re.M | re.S)
    check("build-legacy-unsafe 明示只构建 defaultTargets（非 legacy 全树）",
          build_legacy is not None
          and "defaultTargets" in build_legacy.group(0)
          and "不是 legacy 全树" in build_legacy.group(0))
    recipe_builds = [ln.strip() for ln in makefile.splitlines()
                     if "lake build" in ln
                     and not ln.lstrip().startswith(("#", "@echo"))]
    check("Makefile 仅允许一条裸 lake build（legacy-unsafe 的 defaultTargets 语义）",
          recipe_builds == ["cd lean && lake build"], f"当前 = {recipe_builds}")
    check("Makefile 无显式 lake build <target>（不得点名 legacy/验收 lib）",
          re.search(r"lake\s+build\s+\S", "\n".join(recipe_builds)) is None)
    ci_path = os.path.join(repo, ".github", "workflows", "ci.yml")
    ci = read(ci_path)
    check("ci.yml 不再包含 lake build", "lake build" not in ci)
    on_block = ci.split("on:", 1)[1].split("jobs:", 1)[0]
    check("ci.yml 仅 workflow_dispatch 触发",
          "workflow_dispatch" in on_block and "push:" not in on_block
          and "pull_request:" not in on_block)
    audit_path = os.path.join(repo, "lean", "scripts", "AxiomAudit.lean")
    audit = read(audit_path)
    check("AxiomAudit.lean 含根面探针",
          re.search(r"#print\s+axioms\s+(?:\w+\.)?%s\b" % ROOT_PROBE, audit)
          is not None, audit_path)

    # ---- 6 import 图 ----
    lean_dir = os.path.join(repo, "lean")
    mod2raw_imports: dict[str, list[str]] = {}
    mods: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(lean_dir):
        dirnames[:] = [d for d in dirnames
                       if not d.startswith(".lake") and d not in (".git", "_distfiles", "legacy")]
        for fn in filenames:
            if not fn.endswith(".lean"):
                continue
            rel = os.path.relpath(os.path.join(dirpath, fn), lean_dir)
            mod = rel[:-5].replace(os.sep, ".")
            mods.add(mod)
            cleaned = LINE_COMMENT.sub("", BLOCK_COMMENT.sub("", read(os.path.join(dirpath, fn))))
            mod2raw_imports[mod] = IMPORT_RE.findall(cleaned)

    def closure_with_missing(start: str) -> tuple[set[str], list[tuple[str, str]]]:
        seen: set[str] = set()
        missing: list[tuple[str, str]] = []
        stack = [start]
        while stack:
            m = stack.pop()
            if m in seen:
                continue
            seen.add(m)
            for imp in mod2raw_imports.get(m, []):
                if imp.split(".")[0] in EXTERNAL_TOP:
                    continue
                if imp not in mods:
                    missing.append((m, imp))
                elif imp not in seen:
                    stack.append(imp)
        return seen, missing

    final_mod = "Kepler.Final"
    spec_mod = "Kepler.Spec"
    check("import 图中存在模块 Kepler.Final", final_mod in mods)
    check("import 图中存在模块 Kepler.Spec", spec_mod in mods)
    cone, final_missing = closure_with_missing(final_mod)
    spec_cone, spec_missing = closure_with_missing(spec_mod)
    check(f"Kepler.Final import 闭包规模 == {EXPECTED_FINAL_CLOSURE} 模块（v4.36.0 + 5-pillar）",
          len(cone) == EXPECTED_FINAL_CLOSURE and not final_missing,
          f"closure = {len(cone)}, missing = {len(final_missing)}")
    check(f"Kepler.Spec import 闭包规模 == {EXPECTED_SPEC_CLOSURE} 模块（v4.36.0 + 5-pillar）",
          len(spec_cone) == EXPECTED_SPEC_CLOSURE and not spec_missing,
          f"closure = {len(spec_cone)}, missing = {len(spec_missing)}")
    bare_legacy_in_final = sorted(m for m in cone if "." not in m)
    check("Kepler.Final 闭包零顶层裸模块（0 legacy root）",
          not bare_legacy_in_final,
          f"bare = {bare_legacy_in_final}")
    default_cone, default_missing = (
        closure_with_missing("Kepler.Text.Capstone")
        if "Kepler.Text.Capstone" in mods else (set(), [])
    )
    check("Kepler.Final 不在 defaultTargets（KeplerText/Kepler.Text.Capstone）闭包内 —— default build ≠ 验收",
          final_mod not in default_cone and len(default_cone) > 0 and not default_missing,
          f"default closure = {len(default_cone)}, Final closure = {len(cone)}")

    rc = 1 if FAILS else 0
    print(f"CHECK {'FAIL' if FAILS else 'PASS'}（{len(FAILS)} 条 FAIL）")
    return rc


if __name__ == "__main__":
    sys.exit(main())
