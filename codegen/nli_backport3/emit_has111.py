#!/usr/bin/env python3
"""Zero-Mathlib Has140 Emitter for `T11_7550003505_1_1_1` (`codegen/nli_backport3/emit_has111.py`).

Reuses `codegen/nli_has140/emit_has140_has1.py` and `codegen/lib/emit.py` to generate
`Kepler/Nli/Backport3/Cert111.lean` (zero-Mathlib, 48 main + 5 sym = 53 leaves total:
16 main + 2 sym on `(1lo, 1lo, 1lo)` `FULL_BOX` `ord123`, plus 32 main + 3 sym on
`(1hi, 1lo, 1lo)` `C4_BOX` `ord23`), completing 35/35 `7550003505` triples on `Has140`
and retiring `TaylorSecond.NLI6.Has1Family.*` (`21.52 MiB`, `22` files, `8,395` LOC).
"""
from __future__ import annotations

import argparse
import sys
from fractions import Fraction as F
from pathlib import Path

GENERATOR_ID = "codegen/nli_backport3/emit_has111.py"


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit zero-Mathlib Has140 Cert111.lean for T11 7550003505_1_1_1.")
    ap.add_argument("--repo-root", type=Path, required=True)
    ap.add_argument("--out-dir", type=Path, required=True)
    args = ap.parse_args()

    sys.path.insert(0, str(args.repo_root))
    sys.path.insert(0, str(args.repo_root / "codegen" / "nli_has140"))
    from codegen.lib import emit  # type: ignore
    import emit_has140 as base  # type: ignore
    import emit_has140_has1 as h1  # type: ignore

    st_lo = h1.STRIP_SLOTS["1lo"]
    st_hi = h1.STRIP_SLOTS["1hi"]
    t0, c0, ms0 = h1.build_guillotine_tree_box(st_lo, st_lo, st_lo, "ord123", h1.FULL_BOX)
    thi, chi, mshi = h1.build_guillotine_tree_box(st_hi, st_lo, st_lo, "ord23", h1.C4_BOX)

    input_sha = emit.sha256_bytes(b"has140_1_1_1:1lo_1lo_1lo_ord123_full+1hi_1lo_1lo_ord23_c4")
    header = emit.make_header(
        GENERATOR_ID,
        input_sha,
        note="Zero-Mathlib 48-main-leaf Has140 cert for T11 7550003505_1_1_1 (retires Has1Family)",
    )

    lines = [
        header,
        "import Kepler.Nli.Has140.Has140Core",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 8000000",
        "",
        "namespace Kepler.Nli.Backport3.Cert111",
        "",
        "open Kepler.Nli.Has140.Core",
        "",
        f"/-- Strip 0 (`1lo_1lo_1lo`, box=`full`, sym=`.ord123`, {c0['main'] + c0['sym']} leaves: "
        f"{c0['main']} main / {c0['euler']} euler / {c0['sym']} sym). -/",
        "def params111_0 : StripParams :=",
        f"  ⟨{base.fmt_slot(st_lo)},",
        f"   {base.fmt_slot(st_lo)},",
        f"   {base.fmt_slot(st_lo)},",
        "   ⟨89, 124⟩⟩",
        "",
        "noncomputable def tree111_0 : CoverTree3D :=",
        base.fmt_tree_compact(t0, 2),
        "",
        "theorem cert111_0 : checkStripTree params111_0 .ord123 tree111_0 = true := by",
        "  decide +kernel",
        "",
        f"/-- Strip 1 (`1hi_1lo_1lo`, box=`c4`, sym=`.ord23`, {chi['main'] + chi['sym']} leaves: "
        f"{chi['main']} main / {chi['euler']} euler / {chi['sym']} sym). -/",
        "def params111_hi : StripParams :=",
        f"  ⟨{base.fmt_slot(st_hi)},",
        f"   {base.fmt_slot(st_lo)},",
        f"   {base.fmt_slot(st_lo)},",
        "   ⟨89, 124⟩⟩",
        "",
        "noncomputable def tree111_hi : CoverTree3D :=",
        base.fmt_tree_compact(thi, 2),
        "",
        "theorem cert111_hi : checkTreeRec params111_hi .ord23 tree111_hi = true := by",
        "  decide +kernel",
        "",
        "end Kepler.Nli.Backport3.Cert111",
        "",
    ]
    src = "\n".join(lines)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    emit.write_lean_file(
        args.out_dir / "Cert111.lean",
        src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=True,
    )
    print(
        f"Emitted Cert111.lean ({len(src.splitlines())} lines; "
        f"strip0={c0}, min_slack={float(ms0):.6f}; striphi={chi}, min_slack={float(mshi):.6f})"
    )


if __name__ == "__main__":
    main()
