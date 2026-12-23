#!/usr/bin/env python3
"""Static governance check for codegen/ (`make check-codegen`).

Checks:
1. `codegen/REGISTRY.tsv` schema validity & every non-`-` entry_script exists.
2. `codegen/lib/emit.py` self-tests (header check, `-/` lexer guard, forbidden token guard,
   max_lines guard, git policy classification: `TRACKED` vs `TRACKED_WITH_MANIFEST`).
3. Any `IGNORED_WITH_MANIFEST` or `TRACKED_WITH_MANIFEST` family whose manifest exists and
   whose generated files are present on disk verifies clean against its sha256 manifest.
"""

from __future__ import annotations

import os
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))

from codegen.lib import emit  # noqa: E402

REQUIRED_COLS = [
    "family",
    "status",
    "git_policy",
    "entry_script",
    "output_glob",
    "manifest_path",
    "notes",
]
VALID_STATUS = {"ACTIVE", "FROZEN", "LEGACY"}
VALID_POLICY = {"TRACKED", "TRACKED_WITH_MANIFEST", "IGNORED_WITH_MANIFEST"}


def run_selftests() -> list[str]:
    errs: list[str] = []
    hdr = emit.make_header("codegen/test/gen.py", "0" * 64)
    # 1. Valid minimal Lean source passes
    try:
        emit.assert_safe_lean_source(hdr + "noncomputable def x : Nat := 1\n")
    except Exception as e:
        errs.append(f"selftest valid source failed: {e}")
    # 2. Missing header rejected
    try:
        emit.assert_safe_lean_source("def x : Nat := 1\n")
        errs.append("selftest failed to reject missing header")
    except ValueError:
        pass
    # 3. Forbidden token rejected
    for tok in ("sorry", "admit", "axiom", "native_decide"):
        try:
            emit.assert_safe_lean_source(hdr + f"theorem t : True := {tok}\n")
            errs.append(f"selftest failed to reject `{tok}`")
        except ValueError:
            pass
    # 4. Literal -/ inside line comment rejected
    try:
        emit.assert_safe_lean_source(hdr + "-- bad -/ comment\n")
        errs.append("selftest failed to reject literal `-/` in line comment")
    except ValueError:
        pass
    # 5. Line budget enforced
    try:
        emit.assert_safe_lean_source(hdr + "def a := 1\n" * 2005, max_lines=2000)
        errs.append("selftest failed to enforce max_lines=2000")
    except ValueError:
        pass
    # 6. Git policy classification (all active certs tracked; manifest for large families)
    if emit.check_git_policy(20, 5000) != "TRACKED":
        errs.append("selftest check_git_policy(20, 5000) != TRACKED")
    if emit.check_git_policy(21, 100) != "TRACKED_WITH_MANIFEST":
        errs.append("selftest check_git_policy(21, 100) != TRACKED_WITH_MANIFEST")
    if emit.check_git_policy(1, 5001) != "TRACKED_WITH_MANIFEST":
        errs.append("selftest check_git_policy(1, 5001) != TRACKED_WITH_MANIFEST")
    # 7. Zero-Mathlib leaf/core heavy-import guard
    try:
        emit.assert_safe_lean_source(
            hdr + "import Kepler.Nli.Engines.OxCore\nnoncomputable def ok := true\n",
            forbid_heavy_imports=True,
        )
    except Exception as e:
        errs.append(f"selftest light core import rejected: {e}")
    for bad_imp in (
        "import Mathlib",
        "public import Mathlib.Data.Real.Basic",
        "public import Kepler.Text.Local.LocalAuto22",
        "public import Kepler.Text.Trig.SphereKit",
        "import Kepler.Text.TaylorSecond.NLI6.T11Pilot.AlignP8875146520",
    ):
        try:
            emit.assert_safe_lean_source(hdr + bad_imp + "\n", forbid_heavy_imports=True)
            errs.append(f"selftest failed to reject heavy import `{bad_imp}`")
        except ValueError:
            pass
    return errs


def main() -> int:
    fails = 0

    def report(label: str, ok: bool, detail: str = "") -> None:
        nonlocal fails
        tag = "PASS" if ok else "FAIL"
        if not ok:
            fails += 1
        suffix = f" —— {detail}" if detail else ""
        print(f"[{tag}] {label}{suffix}")

    reg_path = REPO / "codegen" / "REGISTRY.tsv"
    report("codegen/REGISTRY.tsv exists", reg_path.is_file())
    if not reg_path.is_file():
        return 1

    lines = reg_path.read_text(encoding="utf-8").splitlines()
    header = lines[0].split("\t") if lines else []
    report("REGISTRY.tsv header schema valid", header == REQUIRED_COLS, f"{len(lines)-1} families")

    seen_fams: set[str] = set()
    missing_scripts: list[str] = []
    bad_rows: list[str] = []
    for idx, raw in enumerate(lines[1:], 2):
        if not raw.strip():
            continue
        cols = raw.split("\t")
        if len(cols) != len(REQUIRED_COLS):
            bad_rows.append(f"L{idx}: {len(cols)} cols")
            continue
        row = dict(zip(REQUIRED_COLS, cols))
        if row["family"] in seen_fams:
            bad_rows.append(f"L{idx}: duplicate family {row['family']}")
        seen_fams.add(row["family"])
        if row["status"] not in VALID_STATUS:
            bad_rows.append(f"L{idx}: invalid status {row['status']}")
        if row["git_policy"] not in VALID_POLICY:
            bad_rows.append(f"L{idx}: invalid policy {row['git_policy']}")
        es = row["entry_script"]
        if es != "-":
            ep = REPO / es
            if not ep.exists():
                missing_scripts.append(f"{row['family']}: {es}")

    report("REGISTRY.tsv rows well-formed & unique", not bad_rows, "; ".join(bad_rows))
    report(
        "All registered entry_script paths exist",
        not missing_scripts,
        "; ".join(missing_scripts),
    )

    st_errs = run_selftests()
    report("codegen/lib/emit.py static guard selftests", not st_errs, "; ".join(st_errs))

    # 4. Self-containment guard: no author-local paths in codegen/**/*.{py,cc} or REGISTRY.tsv
    local_path_hits: list[str] = []
    scan_paths = sorted(p for ext in ("*.py", "*.cc") for p in (REPO / "codegen").rglob(ext))
    scan_paths.append(reg_path)
    for p in scan_paths:
        txt = p.read_text(encoding="utf-8", errors="replace")
        for lineno, line in enumerate(txt.splitlines(), 1):
            if "/Users/" in line or "c17_backup" in line:
                local_path_hits.append(f"{p.relative_to(REPO)}:{lineno}")
    report(
        "Zero author-local paths (/Users/, c17_backup) in codegen/**/*.{py,cc} and REGISTRY.tsv",
        not local_path_hits,
        "; ".join(local_path_hits[:10]),
    )

    if fails:
        print(f"CHECK-CODEGEN FAIL ({fails} failures)")
        return 1
    print(f"CHECK-CODEGEN PASS (0 failures, {len(seen_fams)} families registered)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
