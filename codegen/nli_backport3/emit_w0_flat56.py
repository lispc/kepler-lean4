#!/usr/bin/env python3
"""Zero-Mathlib FlatCore (flat56) W0 LP Certificate Emitter (`codegen/nli_backport3/emit_w0_flat56.py`).

Emits all 9 Wave W0 LP certificate shards on `Kepler.Nli.Engines.LpCompact.FlatCore`
(`checkLpTreeFlat56`), with zero Mathlib imports and full `codegen/lib/emit.py` safety checks.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path


def load_emit_lib(repo_root: Path):
    sys.path.insert(0, str(repo_root))
    from codegen.lib import emit  # type: ignore
    return emit


GENERATOR_ID = "codegen/nli_backport3/emit_w0_flat56.py"


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit W0 FlatCore (flat56) zero-Mathlib shards.")
    ap.add_argument("--repo-root", type=Path, required=True, help="Path to repository root (for codegen.lib.emit)")
    ap.add_argument("--seed-json", type=Path, default=Path(__file__).resolve().parent / "seeds/w0_flat56_seeds.json")
    ap.add_argument("--out-dir", type=Path, required=True, help="Output dir for lean/Kepler/Nli/Backport3/W0")
    args = ap.parse_args()

    emit = load_emit_lib(args.repo_root)
    seed_sha = emit.sha256_file(args.seed_json)
    seeds = json.loads(args.seed_json.read_text(encoding="utf-8"))

    args.out_dir.mkdir(parents=True, exist_ok=True)
    header = emit.make_header(
        GENERATOR_ID,
        seed_sha,
        note="Zero-Mathlib FlatCore (flat56) Wave W0 LP certificates",
    )

    for name, body in seeds.items():
        if name.startswith("Cert181212899"):
            imp_block = "import Kepler.Nli.Engines.LpCompact.AnalyticLpCore\n\n"
            extra_open = ""
        else:
            imp_block = "import Kepler.Nli.Certs.Tier1Diet.AnalyticExtCore\n\n"
            extra_open = "open Kepler.Nli.Tier1Diet.AnalyticExt\n"
        mod_src = (
            header
            + imp_block
            + "namespace Kepler.Nli.Backport3.W0\n\n"
            + "open OxI\n"
            + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
            + "open Kepler.Nli.Engines.LpCompact\n"
            + extra_open
            + "\nset_option autoImplicit false\n"
            + "set_option maxRecDepth 200000\n"
            + "set_option maxHeartbeats 8000000\n\n"
            + body
            + "\n\nend Kepler.Nli.Backport3.W0\n"
        )
        out_path = args.out_dir / f"{name}.lean"
        emit.write_lean_file(
            out_path,
            mod_src,
            max_lines=2000,
            require_header=True,
            forbid_heavy_imports=True,
        )
        print(f"Emitted {out_path.name} ({len(mod_src.splitlines())} lines)")


if __name__ == "__main__":
    main()
