#!/usr/bin/env python3
"""Zero-Mathlib FlatJet56 Emitter for `#20 nliLp_5429228381` (Pin2 0-sqrt/0-atan + 3D MainCert).

Ingests compact JSON seed `codegen/nli_tier1_diet/seeds/nextwave_5429_3d.json` and emits
two tiny strictly zero-Mathlib `FlatJet56` modules under `lean/Kepler/Nli/Tier1Diet/L2Lp_5429/`:
  - `Pin2.lean` (`47` leaves, 0-sqrt 0-atan `d1Alg_nodelta`, pins `y1 ↓ 2`)
  - `MainCert.lean` (`28` leaves, 3D at `y1 = 2, y5 = 2, y6 = 2`)
retiring all 6 heavy 4D `MainCertS00..S05.lean` shards (`973 → 28` MainCert leaves, `34.8×`).
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
DEFAULT_SEED = SCRIPT_DIR / "seeds" / "nextwave_5429_3d.json"

sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "codegen" / "nli_lp_compact"))
sys.path.insert(0, str(SCRIPT_DIR))

from codegen.lib import emit  # noqa: E402
import emit_lp_l2plus as elp  # noqa: E402
import emit_lp_l2plus_diet as ediet  # noqa: E402

GENERATOR_ID = "codegen/nli_tier1_diet/emit_nextwave_5429.py"
PKG_ROOT = "Kepler.Nli.Tier1Diet"


def mk_d1_nodelta_decl(c_const: F, c_d41: F) -> list[str]:
    return [
        "def mkD1NoDelta5429Nodes : List (NNode 6) :=",
        "  let bS : List (NNode 6) := [",
        "    mk2 2 6 7, mk2 2 24 8, mk2 2 9 10, mk2 2 26 11, mk2 2 25 27",
        "  ]",
        "  let bu1 := upsBlock 6 7 11 29",
        "  let bu2 := upsBlock 6 8 10 35",
        "  let bInvU : List (NNode 6) := [mk2 5 34 0, mk2 5 40 0]",
        "  let bd41 := d4Block 6 7 8 9 10 11 28 43",
        "  let bd42 := d4Block 7 8 6 10 11 9 28 52",
        "  let bd43 := d4Block 8 6 7 11 9 10 28 61",
        "  let bG : List (NNode 6) := [",
        "    mk2 4 6 15, mk2 4 9 15, mk2 3 28 70, mk2 3 72 71, mk2 3 12 73,",
        "    mk2 2 7 11, mk2 3 75 6, mk2 4 76 41,",
        "    mk2 2 8 10, mk2 3 78 6, mk2 4 79 42,",
        "    mk2 2 77 80, mk2 4 51 81, mk2 2 74 82,",
        "    mk2 5 1 0, mk2 4 0 84, mk2 3 7 8, mk2 2 86 9, mk2 3 12 87,",
        "    mk2 4 60 77, mk2 2 88 89, mk2 4 85 90,",
        "    mk2 5 2 0, mk2 4 0 92, mk2 3 8 7, mk2 2 94 9, mk2 3 12 95,",
        "    mk2 4 69 80, mk2 2 96 97, mk2 4 93 98",
        "  ]",
        "  let br1 := rhoBlock 0 100",
        "  let br2 := rhoBlock 1 103",
        "  let br3 := rhoBlock 2 106",
        "  let bFin : List (NNode 6) := [",
        "    mk2 4 102 83, mk2 4 105 91, mk2 2 109 110,",
        "    mk2 4 108 99, mk2 2 111 112,",
        f"    mkc {elp.qr_lit(c_const)}, mk2 2 113 114,",
        "    mk2 4 0 14, mk2 5 116 0,",
        f"    mkc {elp.qr_lit(c_d41)}, mk2 3 12 51,",
        "    mk2 4 119 118, mk2 4 120 117,",
        "    mk2 2 115 121",
        "  ]",
        "  lpPreludeNodes ++ bS ++ bu1 ++ bu2 ++ bInvU ++ bd41 ++ bd42 ++ bd43 ++ bG ++ br1 ++ br2 ++ br3 ++ bFin",
        "",
        "noncomputable def Pin2_dags : List (Nat → List QR → List (NNode 6)) := [fun _ _ => mkD1NoDelta5429Nodes]",
    ]


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit FlatJet56 Pin2 + 3D MainCert for LP 5429228381.")
    ap.add_argument("--seed", type=Path, default=DEFAULT_SEED)
    ap.add_argument("--max-evals", type=int, default=65)
    ap.add_argument("--max-batch-evals", type=int, default=6)
    args = ap.parse_args()

    in_sha = emit.sha256_file(args.seed)
    data = json.loads(args.seed.read_text(encoding="utf-8"))
    ediet.GENERATOR_ID = GENERATOR_ID
    out_dir = ediet.OUT_SRC / "L2Lp_5429"
    ns = f"{PKG_ROOT}.L2Lp_5429"

    # Pack Pin2 (0-sqrt/0-atan FlatJet56) + MainCert (3D AnalyticExt) into ONE zero-Mathlib module `L2Lp_5429/Certs.lean`!
    p2 = data["pin2"]
    box_p2 = [(F(a), F(b)) for a, b in p2["box"]]
    sp_p2 = [(int(a), int(b)) for a, b in p2["symPairs"]]
    ddecls_p2 = mk_d1_nodelta_decl(F(p2["cConst"]), F(p2["cD41"]))

    m3 = data["main3d"]
    box_m3 = [(F(a), F(b)) for a, b in m3["box"]]
    sp_m3 = [(int(a), int(b)) for a, b in m3["symPairs"]]
    cy_lit = elp.vec6_lit([F(x) for x in m3["cy"]])
    ddecls_m3 = [
        f"abbrev Main_dags : List ExtAnalyticSpec := "
        f"[ExtAnalyticSpec.d234Lt {elp.qr_lit(F(m3['d234Thresh']))}, "
        f"ExtAnalyticSpec.eulerTaum {elp.qr_lit(F(m3['aDih']))} {elp.qr_lit(F(m3['c0']))} ({cy_lit})]"
    ]

    mod_5429 = ediet.emit_packed_stages(
        out_dir / "Certs.lean",
        f"{ns}.Certs",
        in_sha,
        [
            {
                "ns": ns, "stage": "Pin2", "dag_decls": ddecls_p2, "dags_name": "Pin2_dags",
                "box": box_p2, "sym_pairs": sp_p2, "tree": p2["tree"],
                "max_batch_evals": args.max_batch_evals, "use_flat56": True, "use_ext": False,
                "extra_imports": [], "extra_opens": ["Kepler.Nli.Engines.OxCompact (mk2 mkc)"],
            },
            {
                "ns": ns, "stage": "MainCert", "dag_decls": ddecls_m3, "dags_name": "Main_dags",
                "box": box_m3, "sym_pairs": sp_m3, "tree": m3["tree"],
                "max_batch_evals": 16, "use_flat56": False, "use_ext": True,
                "extra_imports": [], "extra_opens": [],
            },
        ],
        note_tag="FlatJet56+AnalyticExt",
    )
    print(f"Emitted packed L2Lp_5429.Certs: {mod_5429}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
