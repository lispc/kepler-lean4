#!/usr/bin/env python3
"""验收 target 静态自检（`Lean + Mathlib v4.37.0`）。

零编译、零 lake、只读。断言：
1. `lean/lakefile.toml` 存在 `KeplerAcceptance`（`roots = ["Kepler.Final"]`）、
   `KeplerSpec`（`roots = ["Kepler.Spec"]`）、`KeplerText`（`roots = ["Kepler.Text.Capstone"]`），
   且 `defaultTargets = ["KeplerSpec"]`（默认 `lake build` 即编全证）；
2. `lean/Kepler/Final.lean` 与 `lean/scripts/AxiomAudit.lean` 含根定理探针
   `#print axioms ... the_kepler_conjecture_e2e`；
3. `AGENTS.md` §5、`docs/tools.md` §4、`Makefile` 均注明验收 root `Kepler.Final` / `KeplerAcceptance`；
4. `Makefile` 不含 `rm -rf`、不含危险全树 `lake build Kepler`；`.github/workflows/ci.yml` 无 `lake build`
   且只在 `workflow_dispatch` 触发；
5. import 图（纯静态）：`Kepler.Final`（1,656）与 `Kepler.Spec`（1,657）闭包完整、`Kepler.Final ∈ Kepler.Spec`、
   零 legacy 顶层模块。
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
EXPECTED_FINAL_CLOSURE = 1161
EXPECTED_SPEC_CLOSURE = 1162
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
    check("defaultTargets == [\"KeplerSpec\"]（默认 lake build 覆盖全证）",
          default_targets == ["KeplerSpec"],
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

    # ---- 5 构建入口安全检查 ----
    check("Makefile 不含 rm -rf（禁止清空 .lake/build）",
          re.search(r"rm\s+-rf", makefile) is None)
    recipe_builds = [ln.strip() for ln in makefile.splitlines()
                     if "lake build" in ln
                     and not ln.lstrip().startswith(("#", "@echo"))]
    check("Makefile 无显式 lake build Kepler 全树 glob 构建",
          all(re.search(r"lake\s+build\s+Kepler\b", ln) is None for ln in recipe_builds),
          f"当前 = {recipe_builds}")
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
    check("Kepler.Final 在 defaultTargets（KeplerSpec）闭包内",
          final_mod in spec_cone,
          f"Spec closure = {len(spec_cone)}, Final closure = {len(cone)}")
    text_cone, text_missing = (
        closure_with_missing("Kepler.Text.Capstone")
        if "Kepler.Text.Capstone" in mods else (set(), [])
    )
    check("KeplerText（Kepler.Text.Capstone）是纯净 Text 子集且不含 Kepler.Final",
          final_mod not in text_cone and len(text_cone) > 0 and not text_missing,
          f"Text closure = {len(text_cone)}, Final closure = {len(cone)}")

    rc = 1 if FAILS else 0
    print(f"CHECK {'FAIL' if FAILS else 'PASS'}（{len(FAILS)} 条 FAIL）")
    return rc


if __name__ == "__main__":
    sys.exit(main())
