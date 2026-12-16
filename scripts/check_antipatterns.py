#!/usr/bin/env python3
"""Static Antipattern & Trust-Hygiene Guard for `kepler-conjecture-lean4`.

Pure Python (zero Lean/Lake invocation). Scans all git-tracked `lean/Kepler/**/*.lean`
(and active `codegen/` / `scripts/` files) to enforce:
  1. ZERO forbidden trust tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`,
     `implemented_by`, `@[extern`) in live Lean code (comments & string literals stripped).
  2. ZERO stray `-/` inside line comments or string literals (Lean 4 lexer hazard PR-1/5).
  3. Chained `all_goals` blowup guard (`>= 3` `all_goals` in a single proof block):
     frozen baseline allowlist only; any new file or count increase FAILS.
  4. Large computable literal `def` guard (missing `noncomputable def` on `>= 80`-line
     literal list defs) and `> 2,000` LOC file ceiling outside frozen grandfathered list.
  5. ZERO author-local paths (`/Us`+`ers/`, `c17_`+`backup`) in `lean/Kepler/**/*.lean`,
     `codegen/**/*.{py,cc,c}`, and live `scripts/*.py` (excluding legacy allowlist).

Exit code: 0 = PASS, 1 = FAIL.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent

FORBIDDEN_TOK_RE = re.compile(
    r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b|@\[extern\b"
)
DECL_SPLIT_RE = re.compile(
    r"^(?:private\s+|protected\s+|noncomputable\s+|local\s+|scoped\s+)?"
    r"(?:theorem|lemma|def|instance|example)\s+",
    re.M,
)
COMP_DEF_LIST_RE = re.compile(r"^(?:private\s+|protected\s+)?def\s+\S+.*:=\s*\[")

# Built via concatenation so this guard does not self-trigger on literal path tokens
LOCAL_PATH_NEEDLES = ("/Us" + "ers/", "c17_" + "backup")

# Frozen post-extinction baseline allowlists (shrink-only; never grow!)
GRANDFATHERED_OVER_2000_LOC: frozenset[str] = frozenset({
    "lean/Kepler/Graphs/ArchiveData/Hex.lean",
    # Consolidated from Kepler/LP/Legacy/LpLitP*.lean into Kepler/LP/Tables/LitRowsP*.lean
    "lean/Kepler/LP/Tables/LitRowsP3.lean",
    "lean/Kepler/LP/Tables/LitRowsP4.lean",
    "lean/Kepler/LP/Tables/LitRowsP5.lean",
    "lean/Kepler/LP/Tables/LitRowsP6.lean",
    "lean/Kepler/LP/Tables/LitRowsP7.lean",
})

# Max count of proof blocks with >=3 `all_goals` per grandfathered file (baseline: 24 blocks across 14 files)
GRANDFATHERED_ALL_GOALS: dict[str, int] = {
    "lean/Kepler/Nli/Banks/Rest/NliBanks.lean": 1,
    "lean/Kepler/Nli/Banks/Rest/NliBanks5.lean": 1,
    "lean/Kepler/Nli/Banks/Rest/NliHminus.lean": 1,
    "lean/Kepler/Nli/Masters/RM1_RestQ6.lean": 1,
    "lean/Kepler/Nli/Certs/RestCompact/CloseW1BPartE.lean": 1,
    # Consolidated from Kepler/LP/Legacy/LpLitP*.lean into Kepler/LP/Tables/LitRowsP*.lean
    "lean/Kepler/LP/Tables/LitRowsP3.lean": 2,
    "lean/Kepler/LP/Tables/LitRowsP4.lean": 2,
    "lean/Kepler/LP/Tables/LitRowsP5.lean": 2,
    "lean/Kepler/LP/Tables/LitRowsP6.lean": 2,
    "lean/Kepler/LP/Tables/LitRowsP7.lean": 2,
}

# Grandfathered computable literal archive lists (>= 80 lines without `noncomputable def`)
GRANDFATHERED_COMP_LIST_DEFS: frozenset[str] = frozenset({
    "lean/Kepler/Graphs/ArchiveData/Hex.lean",
    "lean/Kepler/Graphs/ArchiveData/Quad.lean",
})

# Historical scripts/files exempt from author-local path scan (read-only historical tools & check_codegen pattern literal)
LEGACY_LOCAL_PATH_EXEMPT: frozenset[str] = frozenset({
    "scripts/check_codegen.py",
    "scripts/graphs/gen_isodag_cert.cc",
    "scripts/nli_debt_atlas.py",
    "scripts/sorry_census.py",
})


def strip_lean_comments_and_strings(text: str) -> tuple[str, list[tuple[int, str]]]:
    """Strip nested `/- ... -/`, `--` comments, and string literals; detect stray `-/` inside them."""
    out: list[str] = []
    stray: list[tuple[int, str]] = []
    i = 0
    n = len(text)
    line = 1
    depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    line += 1
                    out.append("\n")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                j = text.find("\n", i)
                if j == -1:
                    j = n
                if "-/" in text[i:j]:
                    stray.append((line, "line-comment"))
                i = j
            elif ch == '"':
                start_line = line
                j = i + 1
                buf: list[str] = []
                while j < n:
                    c2 = text[j]
                    if c2 == "\\" and j + 1 < n:
                        buf.append(c2)
                        buf.append(text[j + 1])
                        if text[j + 1] == "\n":
                            line += 1
                        j += 2
                        continue
                    if c2 == '"':
                        j += 1
                        break
                    if c2 == "\n":
                        line += 1
                    buf.append(c2)
                    j += 1
                if "-/" in "".join(buf):
                    stray.append((start_line, "string-literal"))
                out.append('""')
                i = j
            else:
                if ch == "\n":
                    line += 1
                out.append(ch)
                i += 1
    return "".join(out), stray


def git_tracked_files(repo_root: Path) -> list[str]:
    out = subprocess.check_output(
        ["git", "-C", str(repo_root), "ls-files"], text=True
    )
    return [line for line in out.splitlines() if line]


def main() -> int:
    ap = argparse.ArgumentParser(description="Static antipattern & trust-hygiene guard for Kepler Lean 4.")
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT, help="Repository root")
    ap.add_argument("--strict-baseline", action="store_true", help="Fail even on grandfathered >2k LOC / all_goals entries")
    args = ap.parse_args()

    repo = args.repo_root.resolve()
    tracked = git_tracked_files(repo)
    kepler_lean = [f for f in tracked if f.startswith("lean/Kepler/") and f.endswith(".lean")]

    trust_hits: list[str] = []
    stray_hits: list[str] = []
    new_all_goals: list[str] = []
    baseline_all_goals_blocks = 0
    new_over2k: list[str] = []
    baseline_over2k_files = 0
    new_comp_defs: list[str] = []
    baseline_comp_defs = 0
    local_path_hits: list[str] = []

    for rel in kepler_lean:
        p = repo / rel
        if not p.is_file():
            continue
        txt = p.read_text(encoding="utf-8", errors="replace")
        lines = txt.splitlines()

        # 1. File LOC ceiling (> 2,000 LOC)
        if len(lines) > 2000:
            if not args.strict_baseline and rel in GRANDFATHERED_OVER_2000_LOC:
                baseline_over2k_files += 1
            else:
                new_over2k.append(f"{rel} ({len(lines)} LOC)")

        # 2. Author-local paths in Lean source
        for ln_no, ln in enumerate(lines, 1):
            if any(nd in ln for nd in LOCAL_PATH_NEEDLES):
                local_path_hits.append(f"{rel}:{ln_no}")

        # 3. Missing `noncomputable def` on large (>=80-line) literal list defs
        for idx, ln in enumerate(lines):
            if COMP_DEF_LIST_RE.match(ln) and "noncomputable" not in ln:
                end = idx
                depth = ln.count("[") - ln.count("]")
                while depth > 0 and end + 1 < len(lines):
                    end += 1
                    depth += lines[end].count("[") - lines[end].count("]")
                span = end - idx + 1
                if span >= 80:
                    if not args.strict_baseline and rel in GRANDFATHERED_COMP_LIST_DEFS:
                        baseline_comp_defs += 1
                    else:
                        new_comp_defs.append(f"{rel}:{idx + 1} (span={span}L)")

        # 4. Forbidden trust tokens & stray `-/`
        clean, stray = strip_lean_comments_and_strings(txt)
        for ln_no, kind in stray:
            stray_hits.append(f"{rel}:{ln_no} ({kind})")
        for ln_no, ln in enumerate(clean.splitlines(), 1):
            for m in FORBIDDEN_TOK_RE.finditer(ln):
                trust_hits.append(f"{rel}:{ln_no} [{m.group(0)}]: {ln.strip()[:80]}")

        # 5. >= 3 `all_goals` in a single proof block
        starts = [m.start() for m in DECL_SPLIT_RE.finditer(clean)] + [len(clean)]
        file_ag_blocks: list[tuple[int, str]] = []
        for k in range(len(starts) - 1):
            blk = clean[starts[k]:starts[k + 1]]
            cnt = len(re.findall(r"\ball_goals\b", blk))
            if cnt >= 3:
                hdr = blk.splitlines()[0].strip()[:72]
                file_ag_blocks.append((cnt, hdr))
        if file_ag_blocks:
            allowed = 0 if args.strict_baseline else GRANDFATHERED_ALL_GOALS.get(rel, 0)
            if len(file_ag_blocks) <= allowed:
                baseline_all_goals_blocks += len(file_ag_blocks)
            else:
                for cnt, hdr in file_ag_blocks:
                    new_all_goals.append(f"{rel} ({cnt}x all_goals): {hdr}")

    # Also scan tracked `codegen/**/*.{py,cc,c}` and `scripts/**/*.{py,cc,c,sh}` for author-local paths
    for rel in tracked:
        if not rel.startswith(("codegen/", "scripts/")):
            continue
        if not rel.endswith((".py", ".cc", ".c", ".sh")):
            continue
        if rel in LEGACY_LOCAL_PATH_EXEMPT:
            continue
        p = repo / rel
        if not p.is_file():
            continue
        for ln_no, ln in enumerate(p.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
            if any(nd in ln for nd in LOCAL_PATH_NEEDLES):
                local_path_hits.append(f"{rel}:{ln_no}")

    fails = 0

    def report(label: str, bad: list[str], note: str = "") -> None:
        nonlocal fails
        ok = len(bad) == 0
        if not ok:
            fails += 1
        tag = "PASS" if ok else "FAIL"
        suffix = f" ({note})" if note else ""
        print(f"[{tag}] {label}: {len(bad)} violations{suffix}")
        for item in bad[:15]:
            print(f"       {item}")
        if len(bad) > 15:
            print(f"       ... and {len(bad) - 15} more")

    print(f"=== Kepler Static Antipattern Guard ({len(kepler_lean)} tracked lean/Kepler/**/*.lean files) ===")
    report("Zero forbidden trust tokens (sorry/admit/native_decide/axiom/unsafe/implemented_by/@[extern)", trust_hits)
    report("Zero stray `-/` inside line comments or string literals", stray_hits)
    report(
        "No new proof blocks with >=3 `all_goals`",
        new_all_goals,
        f"grandfathered baseline: {baseline_all_goals_blocks} blocks across {len(GRANDFATHERED_ALL_GOALS)} files",
    )
    report(
        "No new large computable list defs (>=80L without `noncomputable def`)",
        new_comp_defs,
        f"grandfathered baseline: {baseline_comp_defs} archive files",
    )
    report(
        "No new tracked files > 2,000 LOC",
        new_over2k,
        f"grandfathered baseline: {baseline_over2k_files} / {len(GRANDFATHERED_OVER_2000_LOC)} files",
    )
    report("Zero author-local paths in lean/Kepler, codegen, and live scripts", local_path_hits)

    if fails:
        print(f"\nANTIPATTERN GUARD FAIL ({fails} check(s) failed)", file=sys.stderr)
        return 1
    print("\nANTIPATTERN GUARD PASS (0 violations across all 6 static checks)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
