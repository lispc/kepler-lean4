#!/usr/bin/env python3
"""Zero-Mathlib FlatJet56 3D Corner/Face Emitter for NextWave `#10 3296257235` & `#31 1611600345x`.

Ingests compact JSON seed `codegen/nli_tier1_diet/seeds/nextwave_3296_1611_3d.json`
and emits strictly zero-Mathlib `FlatJet56` shards (`<= 70` leaves/shard) under
`lean/Kepler/Nli/Tier1Diet/L2Lp_{3296,1611}/`, reusing `codegen/lib/emit.py` and
`codegen/nli_tier1_diet/emit_lp_l2plus_diet.py`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
DEFAULT_SEEDS = SCRIPT_DIR / "seeds" / "nextwave_3296_1611_3d.json"

sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "codegen" / "nli_lp_compact"))
sys.path.insert(0, str(SCRIPT_DIR))

from codegen.lib import emit  # noqa: E402
import emit_lp_l2plus as elp  # noqa: E402
import emit_lp_l2plus_diet as ediet  # noqa: E402

GENERATOR_ID = "codegen/nli_tier1_diet/emit_nextwave_3d.py"
PKG_ROOT = "Kepler.Nli.Tier1Diet"


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit NextWave 3D FlatJet56 shards for 3296 & 1611.")
    ap.add_argument("--seeds", type=Path, default=DEFAULT_SEEDS)
    ap.add_argument("--max-evals", type=int, default=200)
    ap.add_argument("--max-batch-evals", type=int, default=16)
    args = ap.parse_args()

    in_sha = emit.sha256_file(args.seeds)
    data = json.loads(args.seeds.read_text(encoding="utf-8"))
    ediet.GENERATOR_ID = GENERATOR_ID

    all_mods: list[str] = []
    packed_3296_llhh: list[dict] = []
    for t in data["targets"]:
        subpkg = t["subpkg"]
        stage = t["stage"]
        a_dih = F(t["aDih"])
        c0 = F(t["c0"])
        cy = [F(x) for x in t["cy"]]
        box = [(F(a), F(b)) for a, b in t["box"]]
        sp = [(int(a), int(b)) for a, b in t["symPairs"]]
        cy_lit = elp.vec6_lit(cy)
        euler_expr = f"ExtAnalyticSpec.eulerTaum {elp.qr_lit(a_dih)} {elp.qr_lit(c0)} ({cy_lit})"
        dags_name = f"{stage}_dags"
        ddecls = [f"abbrev {dags_name} : List ExtAnalyticSpec := [{euler_expr}]"]
        ns = f"{PKG_ROOT}.{subpkg}"
        if subpkg == "L2Lp_3296" and stage in ("CornerLL", "CornerHH"):
            packed_3296_llhh.append({
                "ns": ns, "stage": stage, "dag_decls": ddecls, "dags_name": dags_name,
                "box": box, "sym_pairs": sp, "tree": t["tree"],
                "max_batch_evals": args.max_batch_evals, "use_flat56": False, "use_ext": True,
                "extra_imports": [], "extra_opens": [],
            })
            continue
        out_dir = ediet.OUT_SRC / subpkg
        mods = ediet.emit_stage_sharded(
            out_dir, ns, stage, in_sha, ddecls, dags_name, box, sp, t["tree"],
            max_evals=args.max_evals, max_batch_evals=args.max_batch_evals,
            use_flat56=False, use_ext=True, note_tag="AnalyticExt",
        )
        all_mods.extend(mods)
        print(f"Emitted {subpkg}.{stage}: {len(mods)} module(s): {', '.join(mods)}")

    if packed_3296_llhh:
        mod_llhh = ediet.emit_packed_stages(
            ediet.OUT_SRC / "L2Lp_3296" / "CornerLLHH.lean",
            f"{PKG_ROOT}.L2Lp_3296.CornerLLHH",
            in_sha, packed_3296_llhh, note_tag="AnalyticExt",
        )
        all_mods.append(mod_llhh)
        print(f"Emitted packed L2Lp_3296.CornerLLHH: {mod_llhh}")

    print(f"Done: emitted {len(all_mods)} zero-Mathlib FlatJet56 modules.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
