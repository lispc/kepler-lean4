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


DAG_EXPR = (
    "LpAnalyticSpec.eulerTaum0 ⟨(24691 : Int), 12499⟩ "
    "(vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩ "
    "⟨(0 : Int), 0⟩ ⟨(-19 : Int), 49⟩ ⟨(-19 : Int), 49⟩)"
)


def _to_analytic(sec: str) -> str:
    return (
        sec.replace("checkLpTreeL2Plus_bisect_eq", "checkLpTreeAnalytic_bisect_eq")
        .replace("checkLpTreeL2Plus_monoPin_eq", "checkLpTreeAnalytic_monoPin_eq")
        .replace("checkLpTreeL2Plus_concaveSplit_eq", "checkLpTreeAnalytic_concaveSplit_eq")
        .replace("checkLpTreeL2Plus", "checkLpTreeAnalytic")
    )


def _wrap_w3_module(imps: list[str], in_sha: str, note: str, body_lines: list[str]) -> str:
    hdr = emit.make_header(GENERATOR_ID, in_sha, note=note)
    return (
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


def _stage_section(
    stage: str,
    box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    max_batch_evals: int = 6,
) -> list[str]:
    dags_name = f"dags_7863_y4_3_{stage}"
    sym_suffix = f"7863_y4_3_{stage}"
    leaves = elp.tree_leaf_count(tree)
    evals = elp.tree_eval_count(tree)
    sec = _to_analytic(
        elp.emit_batched_tree_section(
            prefix=f"s7863_{stage}_s0",
            dags_expr=dags_name,
            guard_expr="none",
            root_box_name=f"box_{sym_suffix}",
            root_tree_name=f"tree_{sym_suffix}",
            cert_thm_name=f"cert_{sym_suffix}",
            root_box=box,
            sym_pairs=sym_pairs,
            tree=tree,
            max_batch_evals=max_batch_evals,
        )
    )
    return [
        f"/-! ### `7863@y4=3` stage `{stage}` ({leaves}L/{evals}ev) -/",
        "",
        f"noncomputable def {dags_name} : List LpAnalyticSpec := [{DAG_EXPR}]",
        "",
        sec,
    ]


def emit_consolidated_flat56(
    out_dir: Path,
    in_sha: str,
    targets_by_stage: dict[str, dict],
    max_batch_evals: int = 6,
) -> list[Path]:
    """Emit all 5 `7863@y4=3` Flat56 stages into 5 balanced shards (19 -> 5, -14 mods)."""
    emitted: list[Path] = []

    def parse_t(stage: str) -> tuple[list[tuple[F, F]], list[tuple[int, int]], dict]:
        t = targets_by_stage[stage]
        box = [(F(a), F(b)) for a, b in t["box"]]
        sp = [(int(a), int(b)) for a, b in t["symPairs"]]
        return box, sp, t["tree"]

    # P0: corner5d + face3d_HH (133 evals)
    b0, sp0, tr0 = parse_t("corner5d")
    b1, sp1, tr1 = parse_t("face3d_HH")
    body_p0 = _stage_section("corner5d", b0, sp0, tr0, max_batch_evals) + [""] + _stage_section("face3d_HH", b1, sp1, tr1, max_batch_evals)
    p0 = out_dir / "Cert_nliLp_7863_y4_3_P0.lean"
    emit.write_lean_file(
        p0,
        _wrap_w3_module([CORE_IMPORT], in_sha, "Zero-Mathlib Flat56 consolidated shard 7863@y4=3/P0 (corner5d + face3d_HH)", body_p0),
        forbid_heavy_imports=True,
    )
    emitted.append(p0)

    # P1: face3d_LL (160 evals)
    b_ll, sp_ll, tr_ll = parse_t("face3d_LL")
    body_p1 = _stage_section("face3d_LL", b_ll, sp_ll, tr_ll, max_batch_evals)
    p1 = out_dir / "Cert_nliLp_7863_y4_3_P1.lean"
    emit.write_lean_file(
        p1,
        _wrap_w3_module([CORE_IMPORT], in_sha, "Zero-Mathlib Flat56 consolidated shard 7863@y4=3/P1 (face3d_LL)", body_p1),
        forbid_heavy_imports=True,
    )
    emitted.append(p1)

    # y5hi4d split at root bisect into 2 independent parallel subshards S0 (108ev) and S1 (92ev)
    b_y5, sp_y5, tr_y5 = parse_t("y5hi4d")
    assert tr_y5["k"] == "bisect"
    dim = tr_y5["dim"]
    cut = elp.parse_q(tr_y5["cut"])
    bL = list(b_y5); bL[dim] = (b_y5[dim][0], cut)
    bR = list(b_y5); bR[dim] = (cut, b_y5[dim][1])
    dags_y5 = "dags_7863_y4_3_y5hi4d"

    sec_s0 = _to_analytic(
        elp.emit_batched_tree_section(
            prefix="s7863_y5hi4d_s0",
            dags_expr=dags_y5,
            guard_expr="none",
            root_box_name="box_7863_y4_3_y5hi4d_S0",
            root_tree_name="tree_7863_y4_3_y5hi4d_S0",
            cert_thm_name="cert_7863_y4_3_y5hi4d_S0",
            root_box=bL,
            sym_pairs=sp_y5,
            tree=tr_y5["l"],
            max_batch_evals=max_batch_evals,
        )
    )
    body_s0 = [
        f"/-! ### `7863@y4=3` stage `y5hi4d` shard 0/2 ({elp.tree_leaf_count(tr_y5['l'])}L/{elp.tree_eval_count(tr_y5['l'])}ev) -/",
        "",
        f"noncomputable def {dags_y5} : List LpAnalyticSpec := [{DAG_EXPR}]",
        "",
        sec_s0,
    ]
    p_s0 = out_dir / "Cert_nliLp_7863_y4_3_y5hi4d_S0.lean"
    emit.write_lean_file(
        p_s0,
        _wrap_w3_module([CORE_IMPORT], in_sha, "Zero-Mathlib Flat56 cert 7863@y4=3/y5hi4d (shard 0/2)", body_s0),
        forbid_heavy_imports=True,
    )
    emitted.append(p_s0)

    # S1 uses its own local dags defeq to dags_7863_y4_3_y5hi4d so S0 and S1 compile in parallel
    dags_y5_s1 = "dags_7863_y4_3_y5hi4d_S1"
    sec_s1 = _to_analytic(
        elp.emit_batched_tree_section(
            prefix="s7863_y5hi4d_s1",
            dags_expr=dags_y5_s1,
            guard_expr="none",
            root_box_name="box_7863_y4_3_y5hi4d_S1",
            root_tree_name="tree_7863_y4_3_y5hi4d_S1",
            cert_thm_name="cert_7863_y4_3_y5hi4d_S1",
            root_box=bR,
            sym_pairs=sp_y5,
            tree=tr_y5["r"],
            max_batch_evals=max_batch_evals,
        )
    )
    body_s1 = [
        f"/-! ### `7863@y4=3` stage `y5hi4d` shard 1/2 ({elp.tree_leaf_count(tr_y5['r'])}L/{elp.tree_eval_count(tr_y5['r'])}ev) -/",
        "",
        f"noncomputable def {dags_y5_s1} : List LpAnalyticSpec := [{DAG_EXPR}]",
        "",
        sec_s1,
    ]
    p_s1 = out_dir / "Cert_nliLp_7863_y4_3_y5hi4d_S1.lean"
    emit.write_lean_file(
        p_s1,
        _wrap_w3_module([CORE_IMPORT], in_sha, "Zero-Mathlib Flat56 cert 7863@y4=3/y5hi4d (shard 1/2)", body_s1),
        forbid_heavy_imports=True,
    )
    emitted.append(p_s1)

    # P2: face3d_LH (75 evals) + y5hi4d root bisect glue
    b_lh, sp_lh, tr_lh = parse_t("face3d_LH")
    sp_y5_s = elp.sym_pairs_lit(sp_y5)
    body_p2 = _stage_section("face3d_LH", b_lh, sp_lh, tr_lh, max_batch_evals) + [
        "",
        "/-! ### `7863@y4=3` stage `y5hi4d` aggregator (2 parallel shards) -/",
        "",
        f"noncomputable def box_7863_y4_3_y5hi4d : CBox6 := {elp.box_lit(b_y5)}",
        f"noncomputable def tree_7863_y4_3_y5hi4d : LpTreeL2Plus := .bisect {dim} {elp.qr_lit(cut)} tree_7863_y4_3_y5hi4d_S0 tree_7863_y4_3_y5hi4d_S1",
        f"theorem cert_7863_y4_3_y5hi4d : checkLpTreeAnalytic {dags_y5} none {sp_y5_s} box_7863_y4_3_y5hi4d tree_7863_y4_3_y5hi4d = true :=",
        "  checkLpTreeAnalytic_bisect_eq box_7863_y4_3_y5hi4d_S0 box_7863_y4_3_y5hi4d_S1 (by decide +kernel) cert_7863_y4_3_y5hi4d_S0 cert_7863_y4_3_y5hi4d_S1",
    ]
    p2 = out_dir / "Cert_nliLp_7863_y4_3_P2.lean"
    emit.write_lean_file(
        p2,
        _wrap_w3_module(
            [CORE_IMPORT, f"{MOD_NS}.Cert_nliLp_7863_y4_3_y5hi4d_S0", f"{MOD_NS}.Cert_nliLp_7863_y4_3_y5hi4d_S1"],
            in_sha,
            "Zero-Mathlib Flat56 consolidated shard 7863@y4=3/P2 (face3d_LH + y5hi4d glue)",
            body_p2,
        ),
        forbid_heavy_imports=True,
    )
    emitted.append(p2)

    return emitted


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit Flat56 shards for 7863@y4=3.")
    ap.add_argument("--seeds", type=Path, default=DEFAULT_SEEDS)
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    ap.add_argument("--max-batch-evals", type=int, default=6)
    args = ap.parse_args()

    in_sha = emit.sha256_file(args.seeds)
    data = json.loads(args.seeds.read_text(encoding="utf-8"))
    out_dir = REPO_ROOT / "lean" / "Kepler" / "Nli" / "Certs" / "LpCompact" / "W3"
    targets_by_stage = {t["stage"]: t for t in data["targets"]}
    paths = emit_consolidated_flat56(out_dir, in_sha, targets_by_stage, max_batch_evals=args.max_batch_evals)
    rows: list[str] = []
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
