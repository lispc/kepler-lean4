#!/usr/bin/env python3
"""Zero-Mathlib Flat56 Emitter for `lpW3_7863247282@y4=3` (`F54_pos_at_3`).

Ingests compact JSON seed `codegen/nli_lp_compact/seeds/w3_7863_y4_3_flat56.json`
and emits strictly zero-Mathlib `FlatCore` certificate shards (`<= 65` leaves/shard)
under `lean/Kepler/Nli/LpCompact/W3/Cert_nliLp_7863_y4_3_*.lean`, retiring all 21
legacy `Cert_nliLp_5451229371_*.lean` shards.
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
DEFAULT_SEEDS = SCRIPT_DIR / "seeds" / "w3_7863_y4_3_flat56.json"
DEFAULT_MANIFEST = SCRIPT_DIR / "manifest_lp_w3_7863_flat56.sha256"

sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(SCRIPT_DIR))

from codegen.lib import emit  # noqa: E402
import emit_lp_l2plus as elp  # noqa: E402

GENERATOR_ID = "codegen/nli_lp_compact/emit_w3_7863_y4_3.py"
NS = "Kepler.Nli.LpCompact.W3"
MOD_NS = "Kepler.Nli.Certs.LpCompact.W3"
CORE_IMPORT = "Kepler.Nli.Engines.LpCompact.AnalyticLpCore"


def emit_stage_flat56(
    out_dir: Path,
    stage: str,
    in_sha: str,
    box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    max_evals: int = 65,
    max_batch_evals: int = 6,
) -> list[Path]:
    dag_expr = (
        "LpAnalyticSpec.eulerTaum0 ⟨(24691 : Int), 12499⟩ "
        "(vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ "
        "⟨(0 : Int), 0⟩ ⟨(-19 : Int), 49⟩ ⟨(-19 : Int), 49⟩)"
    )
    dags_name = f"dags_7863_y4_3_{stage}"
    dag_decls = [f"noncomputable def {dags_name} : List LpAnalyticSpec := [{dag_expr}]"]

    dispatch, shards = elp.split_tree_into_shards(box, sym_pairs, tree, max_evals)
    emitted: list[Path] = []
    sub_mods: list[str] = []

    for sh in shards:
        sid = sh["id"]
        mod_leaf = f"Cert_nliLp_7863_y4_3_{stage}" if len(shards) == 1 else f"Cert_nliLp_7863_y4_3_{stage}_S{sid}"
        sym_suffix = f"7863_y4_3_{stage}" if len(shards) == 1 else f"7863_y4_3_{stage}_S{sid}"
        sub_mods.append(mod_leaf)

        body_lines = [
            f"/-! ### `7863@y4=3` stage `{stage}` shard {sid}/{len(shards)} ({sh['leaves']}L/{sh['evals']}ev) -/",
            "",
        ]
        if sid == 0:
            body_lines.extend(dag_decls)
            body_lines.append("")
        sec = elp.emit_batched_tree_section(
            prefix=f"s7863_{stage}_s{sid}",
            dags_expr=dags_name,
            guard_expr="none",
            root_box_name=f"box_{sym_suffix}",
            root_tree_name=f"tree_{sym_suffix}",
            cert_thm_name=f"cert_{sym_suffix}",
            root_box=sh["box"],
            sym_pairs=sh["sym_pairs"],
            tree=sh["tree"],
            max_batch_evals=max_batch_evals,
        )
        sec = (
            sec.replace("checkLpTreeL2Plus_bisect_eq", "checkLpTreeAnalytic_bisect_eq")
            .replace("checkLpTreeL2Plus_monoPin_eq", "checkLpTreeAnalytic_monoPin_eq")
            .replace("checkLpTreeL2Plus_concaveSplit_eq", "checkLpTreeAnalytic_concaveSplit_eq")
            .replace("checkLpTreeL2Plus", "checkLpTreeAnalytic")
        )
        body_lines.append(sec)

        imps = [CORE_IMPORT] + ([f"{MOD_NS}.Cert_nliLp_7863_y4_3_{stage}_S0"] if sid > 0 else [])
        hdr = emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib Flat56 cert 7863@y4=3/{stage} (shard {sid}, {sh['leaves']}L/{sh['evals']}ev)")
        src = (
            hdr
            + "module\n\n"
            + "\n".join(f"public import {m}" for m in imps)
            + f"\n\n@[expose] public section\n\nnamespace {NS}\n\n"
            + "open OxI\n"
            + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
            + "open Kepler.Nli.Engines.LpCompact\n\n"
            + "set_option autoImplicit false\n"
            + "set_option maxRecDepth 200000\n"
            + "set_option maxHeartbeats 8000000\n\n"
            + "\n".join(body_lines)
            + f"\nend {NS}\n"
        )
        p = out_dir / f"{mod_leaf}.lean"
        emit.write_lean_file(p, src, forbid_heavy_imports=True)
        emitted.append(p)

    if len(shards) > 1:
        sp_s = elp.sym_pairs_lit(sym_pairs)
        agg_decls: list[str] = []
        cnt = [0]

        def glue(cur_box: list[tuple[F, F]], dnode: dict, is_root: bool) -> tuple[str, str, str]:
            if dnode["k"] == "shard":
                sid = dnode["id"]
                sfx = f"7863_y4_3_{stage}_S{sid}"
                return f"box_{sfx}", f"tree_{sfx}", f"cert_{sfx}"
            dim = dnode["dim"]
            cut = elp.parse_q(dnode["cut"])
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            xL, tL, hL = glue(bL, dnode["l"], False)
            xR, tR, hR = glue(bR, dnode["r"], False)
            idx = cnt[0]; cnt[0] += 1
            sfx = f"7863_y4_3_{stage}"
            xname = f"box_{sfx}" if is_root else f"gx_{sfx}_{idx}"
            tname = f"tree_{sfx}" if is_root else f"gt_{sfx}_{idx}"
            hname = f"cert_{sfx}" if is_root else f"gh_{sfx}_{idx}"
            vis = "" if is_root else "private "
            agg_decls.append(f"noncomputable def {xname} : CBox6 := {elp.box_lit(cur_box)}")
            agg_decls.append(f"noncomputable def {tname} : LpTreeL2Plus := .bisect {dim} {elp.qr_lit(cut)} {tL} {tR}")
            agg_decls.append(
                f"{vis}theorem {hname} : checkLpTreeAnalytic {dags_name} none {sp_s} {xname} {tname} = true :=\n"
                f"  checkLpTreeAnalytic_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname

        glue(box, dispatch, True)
        hdr = emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib Flat56 aggregator 7863@y4=3/{stage} ({len(shards)} shards)")
        imps = [CORE_IMPORT] + [f"{MOD_NS}.{m}" for m in sub_mods]
        agg_src = (
            hdr
            + "module\n\n"
            + "\n".join(f"public import {m}" for m in imps)
            + f"\n\n@[expose] public section\n\nnamespace {NS}\n\n"
            + "open OxI\n"
            + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
            + "open Kepler.Nli.Engines.LpCompact\n\n"
            + "set_option autoImplicit false\n"
            + "set_option maxRecDepth 200000\n"
            + "set_option maxHeartbeats 8000000\n\n"
            + "\n".join(agg_decls)
            + f"\n\nend {NS}\n"
        )
        p = out_dir / f"Cert_nliLp_7863_y4_3_{stage}.lean"
        emit.write_lean_file(p, agg_src, forbid_heavy_imports=True)
        emitted.append(p)

    return emitted


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit Flat56 shards for 7863@y4=3.")
    ap.add_argument("--seeds", type=Path, default=DEFAULT_SEEDS)
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    ap.add_argument("--max-evals", type=int, default=65)
    ap.add_argument("--max-batch-evals", type=int, default=6)
    args = ap.parse_args()

    in_sha = emit.sha256_file(args.seeds)
    data = json.loads(args.seeds.read_text(encoding="utf-8"))
    out_dir = REPO_ROOT / "lean" / "Kepler" / "Nli" / "Certs" / "LpCompact" / "W3"
    rows: list[str] = []
    for t in data["targets"]:
        box = [(F(a), F(b)) for a, b in t["box"]]
        sp = [(int(a), int(b)) for a, b in t["symPairs"]]
        paths = emit_stage_flat56(
            out_dir, t["stage"], in_sha, box, sp, t["tree"],
            max_evals=args.max_evals, max_batch_evals=args.max_batch_evals,
        )
        for p in paths:
            sha = hashlib.sha256(p.read_bytes()).hexdigest()
            rel = p.relative_to(REPO_ROOT).as_posix()
            rows.append(f"{sha}  {rel}")
            print(f"[WROTE] {rel} ({len(p.read_text().splitlines())} lines)")

    args.manifest.write_text("\n".join(rows) + "\n", encoding="utf-8")
    print(f"Wrote {args.manifest} ({len(rows)} entries)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
