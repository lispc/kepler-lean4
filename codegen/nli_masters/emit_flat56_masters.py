#!/usr/bin/env python3
"""Portable Zero-Mathlib `Flat56` Master Shard Emitter (`codegen/nli_masters/emit_flat56_masters.py`).

Emits zero-Mathlib `FlatCore` certificate shards under `lean/Kepler/Nli/Masters/Shards/`
from compact JSON seeds in `codegen/nli_masters/seeds/`:
  - `rm2_5400b_extra.json` -> `RM2_5400b_G3fL`, `RM2_5400b_G3fH`
  - `rm3b_mq1_sub.json`    -> `RM3b_Bands`, `RM3b_Core`
  - `rm5_glf_supercrit.json` -> `RM5_M0`, `RM5_M1_D3`, `RM5_M1_Rest`
  - `tm1_boxb13_3d.json` + `tm1_boxb13_sec.json` ->
      `TM1_Cfg`, `TM1_3D_3665`, `TM1_3D_P3D_S*` + `Tree`,
      `TM1_Q5Slope_S*` + `Tree`, `TM1_SecA`, `TM1_SecB`

Strictly portable: ZERO hardcoded user/machine paths, enforces `forbid_heavy_imports=True`,
3-line provenance header, `noncomputable def`, and `by decide +kernel` micro-batches.
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
GENERATOR_ID = "codegen/nli_masters/emit_flat56_masters.py"
SCALE_SQRT = 10**12


def _load_emit_lib(repo_root: Path):
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))
    from codegen.lib import emit as emit_mod
    return emit_mod


def _write_lean(emit_mod, path: Path, body: str, source_desc: str) -> None:
    hdr = emit_mod.make_header(GENERATOR_ID, source_desc)
    emit_mod.write_lean_file(path, hdr + body, max_lines=2000, allow_exceed_max_lines=True, forbid_heavy_imports=True)


def parse_q(s: str) -> F:
    return F(s)


def parse_box(b_json: list[list[str]]) -> list[tuple[F, F]]:
    return [(parse_q(a), parse_q(b)) for a, b in b_json]


def qr_lit(q: F) -> str:
    q = F(q)
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


def sqrt_list_lit(raw_list: list[str]) -> str:
    if not raw_list:
        return "[]"
    return "[" + ", ".join(qr_lit(F(int(s), SCALE_SQRT)) for s in raw_list) + "]"


def vec6_lit(qs: list[F]) -> str:
    assert len(qs) == 6
    return "vec6 " + " ".join(qr_lit(q) for q in qs)


def box_lit(box: list[tuple[F, F]]) -> str:
    lo = vec6_lit([a for a, _ in box])
    hi = vec6_lit([b for _, b in box])
    return f"⟨{lo}, {hi}⟩"


def sym_pairs_lit(sp: list[list[int]] | list[tuple[int, int]]) -> str:
    if not sp:
        return "[]"
    return "[" + ", ".join(f"({a}, {b})" for a, b in sp) + "]"


def bool_lit(v: bool) -> str:
    return "true" if v else "false"


def bool_vec6_lit(bs: tuple[bool, ...]) -> str:
    return "(vec6 " + " ".join(bool_lit(b) for b in bs) + ")"


def tree_eval_count(node: dict) -> int:
    k = node["k"]
    if k in ("k2t", "quad", "dualChol"):
        return 1
    if k == "disj":
        return tree_eval_count(node["c"])
    if k in ("symPrune", "guardPrune"):
        return 0
    if k == "monoPin":
        return 1 + tree_eval_count(node["ch"])
    if k == "concaveSplit":
        return 1 + tree_eval_count(node["lo"]) + tree_eval_count(node["hi"])
    if k == "bisect":
        return tree_eval_count(node["l"]) + tree_eval_count(node["r"])
    raise ValueError(f"Unknown node kind: {k}")


def format_tree(node: dict, indent: int = 2) -> str:
    pad = " " * indent
    k = node["k"]
    if k == "k2t":
        return f"{pad}.k2t {node['t']} {sqrt_list_lit(node['s'])}"
    if k == "quad":
        return f"{pad}.quad {node['t']} {sqrt_list_lit(node['s'])}"
    if k == "dualChol":
        lam = node["lam"]
        assert len(lam) == 6
        lam_s = "vec6Nat " + " ".join(str(int(v)) for v in lam)
        return f"{pad}.dualChol {node['t']} {sqrt_list_lit(node['s'])} ({lam_s})"
    if k == "disj":
        inner = format_tree(node["c"], 0).lstrip()
        return f"{pad}.disj {node['d']} ({inner})"
    if k == "symPrune":
        return f"{pad}.symPrune {node['a']} {node['b']}"
    if k == "guardPrune":
        return f"{pad}.guardPrune"
    if k == "monoPin":
        th = bool_lit(node["hi"])
        ch = format_tree(node["ch"], indent + 1)
        return f"{pad}.monoPin {node['dim']} {th} {node['t']} {sqrt_list_lit(node['s'])} (\n{ch})"
    if k == "concaveSplit":
        lo_s = format_tree(node["lo"], indent + 1)
        hi_s = format_tree(node["hi"], indent + 1)
        return f"{pad}.concaveSplit {node['dim']} {node['t']} {sqrt_list_lit(node['s'])} (\n{lo_s}) (\n{hi_s})"
    if k == "bisect":
        l_s = format_tree(node["l"], indent + 1)
        r_s = format_tree(node["r"], indent + 1)
        return f"{pad}.bisect {node['dim']} {qr_lit(parse_q(node['cut']))} (\n{l_s}) (\n{r_s})"
    raise ValueError(f"Unknown node kind: {k}")


def split_tree_into_shards(box: list[tuple[F, F]], sp: list[tuple[int, int]], tree: dict, max_evals: int):
    shards = []

    def rec(cur_box, cur_sp, node):
        ev = tree_eval_count(node)
        if node["k"] == "bisect" and ev > max_evals:
            dim = node["dim"]
            cut = parse_q(node["cut"])
            b1 = list(cur_box); b1[dim] = (cur_box[dim][0], cut)
            b2 = list(cur_box); b2[dim] = (cut, cur_box[dim][1])
            return {"k": "bisect", "dim": dim, "cut": node["cut"],
                    "l": rec(b1, cur_sp, node["l"]), "r": rec(b2, cur_sp, node["r"])}
        sid = len(shards)
        shards.append({"id": sid, "box": cur_box, "sym_pairs": cur_sp, "tree": node, "evals": ev})
        return {"k": "shard", "id": sid}

    return rec(box, sp, tree), shards


def emit_batched_section(
    prefix: str,
    dags_expr: str,
    root_box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    max_batch_evals: int = 8,
) -> str:
    decls: list[str] = []
    ctr = [0]

    def fresh() -> int:
        i = ctr[0]; ctr[0] += 1; return i

    def rec(cur_box, cur_sp, node, is_root: bool):
        ev = tree_eval_count(node)
        sp_s = sym_pairs_lit(cur_sp)
        k = node["k"]
        if ev <= max_batch_evals or k in ("k2t", "quad", "dualChol", "disj", "symPrune", "guardPrune"):
            idx = fresh()
            xname = f"{prefix}_box" if is_root else f"{prefix}_x{idx}"
            tname = f"{prefix}_tree" if is_root else f"{prefix}_t{idx}"
            hname = f"{prefix}_ok" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{vis}noncomputable def {tname} : LpTreeL2Plus :=\n{format_tree(node)}")
            decls.append(
                f"{vis}theorem {hname} : checkLpTreeFlat56 {dags_expr} none {sp_s} {xname} {tname} = true := by decide +kernel"
            )
            return xname, tname, hname

        if k == "bisect":
            dim = node["dim"]
            cut = parse_q(node["cut"])
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            xL, tL, hL = rec(bL, cur_sp, node["l"], False)
            xR, tR, hR = rec(bR, cur_sp, node["r"], False)
            idx = fresh()
            xname = f"{prefix}_box" if is_root else f"{prefix}_x{idx}"
            tname = f"{prefix}_tree" if is_root else f"{prefix}_t{idx}"
            hname = f"{prefix}_ok" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{vis}noncomputable def {tname} : LpTreeL2Plus := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : checkLpTreeFlat56 {dags_expr} none {sp_s} {xname} {tname} = true :=\n"
                f"  checkLpTreeFlat56_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname

        if k == "monoPin":
            dim, to_hi = node["dim"], node["hi"]
            th = bool_lit(to_hi)
            bC = list(cur_box)
            v = cur_box[dim][1] if to_hi else cur_box[dim][0]
            bC[dim] = (v, v)
            nsp = [p for p in cur_sp if (p[0] != dim if to_hi else p[1] != dim)]
            xC, tC, hC = rec(bC, nsp, node["ch"], False)
            idx = fresh()
            xname = f"{prefix}_box" if is_root else f"{prefix}_x{idx}"
            tname = f"{prefix}_tree" if is_root else f"{prefix}_t{idx}"
            hname = f"{prefix}_ok" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"{vis}noncomputable def {tname} : LpTreeL2Plus := .monoPin {dim} {th} {node['t']} {sqrt_list_lit(node['s'])} {tC}"
            )
            decls.append(
                f"{vis}theorem {hname} : checkLpTreeFlat56 {dags_expr} none {sp_s} {xname} {tname} = true :=\n"
                f"  checkLpTreeFlat56_monoPin_eq {xC} {sym_pairs_lit(nsp)} (by decide +kernel) {hC}"
            )
            return xname, tname, hname

        if k == "concaveSplit":
            dim = node["dim"]
            bLo = list(cur_box); bLo[dim] = (cur_box[dim][0], cur_box[dim][0])
            bHi = list(cur_box); bHi[dim] = (cur_box[dim][1], cur_box[dim][1])
            nspLo = [p for p in cur_sp if p[1] != dim]
            nspHi = [p for p in cur_sp if p[0] != dim]
            xLo, tLo, hLo = rec(bLo, nspLo, node["lo"], False)
            xHi, tHi, hHi = rec(bHi, nspHi, node["hi"], False)
            idx = fresh()
            xname = f"{prefix}_box" if is_root else f"{prefix}_x{idx}"
            tname = f"{prefix}_tree" if is_root else f"{prefix}_t{idx}"
            hname = f"{prefix}_ok" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"{vis}noncomputable def {tname} : LpTreeL2Plus := .concaveSplit {dim} {node['t']} {sqrt_list_lit(node['s'])} {tLo} {tHi}"
            )
            decls.append(
                f"{vis}theorem {hname} : checkLpTreeFlat56 {dags_expr} none {sp_s} {xname} {tname} = true :=\n"
                f"  checkLpTreeFlat56_concaveSplit_eq {xLo} {xHi} {sym_pairs_lit(nspLo)} {sym_pairs_lit(nspHi)} (by decide +kernel) {hLo} {hHi}"
            )
            return xname, tname, hname

        raise ValueError(f"Unsupported node kind: {k}")

    rec(root_box, sym_pairs, tree, True)
    return "\n\n".join(decls)


def emit_sharded_tree(
    emit_mod,
    out_dir: Path,
    mod_base: str,
    prefix: str,
    imports: list[str],
    dags_expr: str,
    root_box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    source_desc: str,
    max_evals: int = 260,
    max_batch_evals: int = 8,
) -> list[str]:
    dispatch, shards = split_tree_into_shards(root_box, sym_pairs, tree, max_evals)
    emitted: list[str] = []
    shard_mods: list[str] = []
    for sh in shards:
        sid = sh["id"]
        mname = f"{mod_base}_S{sid:02d}"
        shard_mods.append(mname)
        sec = emit_batched_section(
            f"{prefix}_s{sid:02d}", dags_expr, sh["box"], sh["sym_pairs"], sh["tree"], max_batch_evals
        )
        body = (
            "\n".join(f"import {imp}" for imp in imports) + "\n\n"
            "namespace Kepler.Nli.Masters.Shards\n\n"
            "open OxI\n"
            "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
            "open Kepler.Nli.Engines.LpCompact (LpTreeL2Plus vec6Nat checkLpTreeFlat56 cbox_ext\n"
            "  checkLpTreeFlat56_bisect_eq checkLpTreeFlat56_monoPin_eq checkLpTreeFlat56_concaveSplit_eq)\n"
            "open Kepler.Nli.Masters\n\n"
            "set_option autoImplicit false\n"
            "set_option maxRecDepth 200000\n"
            "set_option maxHeartbeats 4000000\n\n"
            f"{sec}\n\n"
            "end Kepler.Nli.Masters.Shards\n"
        )
        out_path = out_dir / f"{mname}.lean"
        _write_lean(emit_mod, out_path, body, source_desc)
        emitted.append(mname)

    # Emit Tree combiner module
    decls: list[str] = []
    ctr = [0]

    def fresh():
        i = ctr[0]; ctr[0] += 1; return i

    sp_s = sym_pairs_lit(sym_pairs)

    def combine(cur_box, node, is_root: bool):
        if node["k"] == "shard":
            sid = node["id"]
            p = f"{prefix}_s{sid:02d}"
            if is_root:
                decls.append(f"noncomputable def {prefix}_box : CBox6 := {p}_box")
                decls.append(f"noncomputable def {prefix}_tree : LpTreeL2Plus := {p}_tree")
                decls.append(
                    f"theorem {prefix}_ok : checkLpTreeFlat56 {dags_expr} none {sp_s} {prefix}_box {prefix}_tree = true := {p}_ok"
                )
                return f"{prefix}_box", f"{prefix}_tree", f"{prefix}_ok"
            return f"{p}_box", f"{p}_tree", f"{p}_ok"
        dim = node["dim"]
        cut = parse_q(node["cut"])
        bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
        bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
        xL, tL, hL = combine(bL, node["l"], False)
        xR, tR, hR = combine(bR, node["r"], False)
        idx = fresh()
        xname = f"{prefix}_box" if is_root else f"{prefix}_cx{idx}"
        tname = f"{prefix}_tree" if is_root else f"{prefix}_ct{idx}"
        hname = f"{prefix}_ok" if is_root else f"{prefix}_ch{idx}"
        vis = "" if is_root else "private "
        decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
        decls.append(f"{vis}noncomputable def {tname} : LpTreeL2Plus := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
        decls.append(
            f"{vis}theorem {hname} : checkLpTreeFlat56 {dags_expr} none {sp_s} {xname} {tname} = true :=\n"
            f"  checkLpTreeFlat56_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
        )
        return xname, tname, hname

    combine(root_box, dispatch, True)
    tmod = f"{mod_base}_Tree"
    tree_imports = imports + [f"Kepler.Nli.Masters.Shards.{m}" for m in shard_mods]
    tbody = (
        "\n".join(f"import {imp}" for imp in tree_imports) + "\n\n"
        "namespace Kepler.Nli.Masters.Shards\n\n"
        "open OxI\n"
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        "open Kepler.Nli.Engines.LpCompact (LpTreeL2Plus checkLpTreeFlat56 checkLpTreeFlat56_bisect_eq cbox_ext)\n"
        "open Kepler.Nli.Masters\n\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 200000\n"
        "set_option maxHeartbeats 2000000\n\n"
        + "\n\n".join(decls)
        + "\n\nend Kepler.Nli.Masters.Shards\n"
    )
    _write_lean(emit_mod, out_dir / f"{tmod}.lean", tbody, source_desc)
    emitted.append(tmod)
    return emitted


def emit_bundle_file(
    emit_mod,
    out_dir: Path,
    mod_name: str,
    imports: list[str],
    entries: list[tuple[str, str, list[tuple[F, F]], list[tuple[int, int]], dict]],
    source_desc: str,
    max_batch_evals: int = 8,
) -> str:
    sections = [
        emit_batched_section(prefix, dags_expr, box, sp, tr, max_batch_evals)
        for prefix, dags_expr, box, sp, tr in entries
    ]
    body = (
        "\n".join(f"import {imp}" for imp in imports) + "\n\n"
        "namespace Kepler.Nli.Masters.Shards\n\n"
        "open OxI\n"
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        "open Kepler.Nli.Engines.LpCompact (LpTreeL2Plus vec6Nat checkLpTreeFlat56 cbox_ext\n"
        "  checkLpTreeFlat56_bisect_eq checkLpTreeFlat56_monoPin_eq checkLpTreeFlat56_concaveSplit_eq)\n"
        "open Kepler.Nli.Masters\n\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 200000\n"
        "set_option maxHeartbeats 4000000\n\n"
        + "\n\n".join(sections)
        + "\n\nend Kepler.Nli.Masters.Shards\n"
    )
    _write_lean(emit_mod, out_dir / f"{mod_name}.lean", body, source_desc)
    return mod_name


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds-dir", type=Path, default=HERE / "seeds")
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--repo-root", type=Path, default=HERE.parent.parent)
    args = ap.parse_args()

    emit_mod = _load_emit_lib(args.repo_root)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    emitted: list[str] = []

    # ------------------------------------------------------------------
    # 1. RM2_5400b_extra (3D gamma3f: g3f_L and g3f_H)
    # ------------------------------------------------------------------
    s_54 = json.loads((args.seeds_dir / "rm2_5400b_extra.json").read_text())
    for key, mod, lm1 in [("g3f_L", "RM2_5400b_G3fL", True), ("g3f_H", "RM2_5400b_G3fH", False)]:
        item = s_54[key]
        dags = f"[mkEta126GtFastAdapter, mkGamma3fFastAdapter {bool_lit(lm1)} (mkQR (-9) 1000)]"
        emitted.append(emit_bundle_file(
            emit_mod, args.out_dir, mod,
            ["Kepler.Nli.Masters.RestDagGamma3fFast"],
            [(f"rm2_5400b_{key}", dags, parse_box(item["box"]), [tuple(p) for p in item["sym"]], item["tree"])],
            "codegen/nli_masters/seeds/rm2_5400b_extra.json",
        ))

    # ------------------------------------------------------------------
    # 2. RM3b (M_Q1_SUB: 3 -> 1)
    # ------------------------------------------------------------------
    s_3b = json.loads((args.seeds_dir / "rm3b_mq1_sub.json").read_text())
    lm_00 = bool_vec6_lit((False, True, False, True, True, True))
    lm_01 = bool_vec6_lit((False, True, True, True, True, True))
    lm_10 = bool_vec6_lit((True, True, False, True, True, True))
    lm_11 = bool_vec6_lit((True, True, True, True, True, True))
    hi_3b = bool_vec6_lit((False, False, False, False, False, False))
    rm3b_bands = [
        ("rm3b_delta_pos", "[mkDeltaPosAdapter]", s_3b["delta_pos"]),
        ("rm3b_m0_m0L_d1", f"[mkRad2Gt2FastAdapter, mkSchlafliFastAdapter 0 2 {lm_00}, mkGamma4Adapter {hi_3b} 2 {lm_00} (mkQR (-57) 10000)]", s_3b["m0_m0L_d1"]),
        ("rm3b_m0_m1_d1",  f"[mkRad2Gt2FastAdapter, mkSchlafliFastAdapter 0 2 {lm_01}, mkGamma4Adapter {hi_3b} 2 {lm_01} (mkQR (-57) 10000)]", s_3b["m0_m1_d1"]),
        ("rm3b_m1_m0L_d3", f"[mkRad2Gt2FastAdapter, mkSchlafliFastAdapter 2 2 {lm_10}, mkGamma4Adapter {hi_3b} 2 {lm_10} (mkQR (-57) 10000)]", s_3b["m1_m0L_d3"]),
    ]
    emitted.append(emit_bundle_file(
        emit_mod, args.out_dir, "RM3b_Bands",
        ["Kepler.Nli.Masters.RestDagFast"],
        [(p, d, parse_box(it["box"]), [tuple(q) for q in it["sym"]], it["tree"]) for p, d, it in rm3b_bands],
        "codegen/nli_masters/seeds/rm3b_mq1_sub.json",
    ))
    rm3b_core = [
        (f"rm3b_m1_m1_d{ax+1}", f"[mkRad2Gt2FastAdapter, mkSchlafliFastAdapter {ax} 2 {lm_11}, mkGamma4Adapter {hi_3b} 2 {lm_11} (mkQR (-57) 10000)]", s_3b[f"m1_m1_d{ax+1}"])
        for ax in (3, 1, 4, 5)
    ] + [
        ("rm3b_m1_m1_2D", f"[mkRad2Gt2FastAdapter, mkGamma4Adapter {hi_3b} 2 {lm_11} (mkQR (-57) 10000)]", s_3b["m1_m1_2D"]),
    ]
    emitted.append(emit_bundle_file(
        emit_mod, args.out_dir, "RM3b_Core",
        ["Kepler.Nli.Masters.RestDagFast"],
        [(p, d, parse_box(it["box"]), [tuple(q) for q in it["sym"]], it["tree"]) for p, d, it in rm3b_core],
        "codegen/nli_masters/seeds/rm3b_mq1_sub.json",
    ))

    # ------------------------------------------------------------------
    # 3. RM5 (GLFVCVK4y4supercrit)
    # ------------------------------------------------------------------
    s_5 = json.loads((args.seeds_dir / "rm5_glf_supercrit.json").read_text())
    lm_r5_0 = bool_vec6_lit((False, True, True, False, True, True))
    lm_r5_1 = bool_vec6_lit((True, True, True, False, True, True))
    hi_r5 = bool_vec6_lit((True, False, False, True, False, False))
    emitted.append(emit_bundle_file(
        emit_mod, args.out_dir, "RM5_M0",
        ["Kepler.Nli.Masters.RestDagFast"],
        [
            ("rm5_delta_pos", "[mkDeltaPosAdapter]", parse_box(s_5["delta_pos"]["box"]), [], s_5["delta_pos"]["tree"]),
            ("rm5_m0_d1", f"[mkRad2Gt2FastAdapter, mkSchlafliFastAdapter 0 2 {lm_r5_0}, mkGamma4Adapter {hi_r5} 2 {lm_r5_0} (mkQR (-57) 10000)]",
             parse_box(s_5["m0_d1"]["box"]), [], s_5["m0_d1"]["tree"]),
        ],
        "codegen/nli_masters/seeds/rm5_glf_supercrit.json",
    ))
    emitted.extend(emit_sharded_tree(
        emit_mod, args.out_dir, "RM5_M1_D3", "rm5_m1_d3",
        ["Kepler.Nli.Masters.RestDagFast"],
        f"[mkRad2Gt2FastAdapter, mkSchlafliFastAdapter 2 2 {lm_r5_1}, mkGamma4Adapter {hi_r5} 2 {lm_r5_1} (mkQR (-57) 10000)]",
        parse_box(s_5["m1_d3"]["box"]), [], s_5["m1_d3"]["tree"],
        "codegen/nli_masters/seeds/rm5_glf_supercrit.json",
        max_evals=200,
    ))
    rm5_rest = [
        (f"rm5_m1_d{ax+1}", f"[mkRad2Gt2FastAdapter, mkSchlafliFastAdapter {ax} 2 {lm_r5_1}, mkGamma4Adapter {hi_r5} 2 {lm_r5_1} (mkQR (-57) 10000)]", s_5[f"m1_d{ax+1}"])
        for ax in (4, 5, 1, 3)
    ] + [
        ("rm5_m1_1D", f"[mkRad2Gt2FastAdapter, mkGamma4Adapter {hi_r5} 2 {lm_r5_1} (mkQR (-57) 10000)]", s_5["m1_1D"]),
    ]
    emitted.append(emit_bundle_file(
        emit_mod, args.out_dir, "RM5_M1_Rest",
        ["Kepler.Nli.Masters.RestDagFast"],
        [(p, d, parse_box(it["box"]), [], it["tree"]) for p, d, it in rm5_rest],
        "codegen/nli_masters/seeds/rm5_glf_supercrit.json",
    ))

    # ------------------------------------------------------------------
    # 4. TM1 (M_T11_BOXB13: 13 -> 1)
    # ------------------------------------------------------------------
    s_t3 = json.loads((args.seeds_dir / "tm1_boxb13_3d.json").read_text())
    s_ts = json.loads((args.seeds_dir / "tm1_boxb13_sec.json").read_text())

    # 4a. TM1_Cfg (exact mono3 & q5 tables)
    mono_lines = []
    for k, v in sorted(s_t3["mono3"].items()):
        a, b, c = [int(x) for x in k.split(",")]
        mono_lines.append(f"  ({a}, {b}, {c}, {qr_lit(parse_q(v))})")
    q5_lines = []
    for cf_s, mon in zip(s_t3["q5_coeffs"], s_t3["q5_monoms"]):
        e1, e2, e3, e5, e6 = mon
        q5_lines.append(f"  ({e1}, {e2}, {e3}, {e5}, {e6}, {qr_lit(parse_q(cf_s))})")
    cfg_body = (
        "import Kepler.Nli.Masters.TM1DagCore\n\n"
        "namespace Kepler.Nli.Masters.Shards\n\n"
        "open OxI\nopen Kepler.Nli.Masters\n\n"
        "set_option autoImplicit false\n\n"
        "noncomputable def tm1Mono3 : List Mono3Entry := [\n" + ",\n".join(mono_lines) + "\n]\n\n"
        "noncomputable def tm1Q5 : List Q5Entry := [\n" + ",\n".join(q5_lines) + "\n]\n\n"
        "end Kepler.Nli.Masters.Shards\n"
    )
    _write_lean(emit_mod, args.out_dir / "TM1_Cfg.lean", cfg_body, "codegen/nli_masters/seeds/tm1_boxb13_3d.json")
    emitted.append("TM1_Cfg")

    box3 = parse_box(s_t3["box_3d"])
    sp3 = [tuple(p) for p in s_t3["sym_pairs"]]
    boxB = [(F(2), F(63, 25)), (F(2), F(63, 25)), (F(2), F(63, 25)),
            (F(2), F(2)), (F(301, 100), F(3237, 1000)), (F(301, 100), F(3237, 1000))]
    boxB_y5_301 = [(F(2), F(63, 25)), (F(2), F(63, 25)), (F(2), F(63, 25)),
                   (F(2), F(2)), (F(301, 100), F(301, 100)), (F(301, 100), F(3237, 1000))]

    # 4b. TM1_3D_3665
    emitted.append(emit_bundle_file(
        emit_mod, args.out_dir, "TM1_3D_3665",
        ["Kepler.Nli.Masters.Shards.TM1_Cfg"],
        [("tm1_3665", "[mkTm1_3665Adapter]", box3, sp3, s_t3["tree_3665"])],
        "codegen/nli_masters/seeds/tm1_boxb13_3d.json",
    ))

    # 4c. TM1_3D_P3D (sharded at 260 leaves)
    emitted.extend(emit_sharded_tree(
        emit_mod, args.out_dir, "TM1_3D_P3D", "tm1_p3d",
        ["Kepler.Nli.Masters.Shards.TM1_Cfg"],
        "[mkTm1_TaumMinusP3DAdapter tm1Mono3]",
        box3, sp3, s_t3["tree_3d"],
        "codegen/nli_masters/seeds/tm1_boxb13_3d.json",
        max_evals=260,
    ))

    # 4d. TM1_Q5Slope (sharded at 260 leaves)
    emitted.extend(emit_sharded_tree(
        emit_mod, args.out_dir, "TM1_Q5Slope", "tm1_q5_slope",
        ["Kepler.Nli.Masters.Shards.TM1_Cfg"],
        "[mkTm1_Q5SlopeAdapter tm1Q5]",
        boxB, [], s_ts["Q5_slope"]["tree"],
        "codegen/nli_masters/seeds/tm1_boxb13_sec.json",
        max_evals=260,
    ))

    # 4e. TM1_SecA & TM1_SecB
    secA = [
        ("tm1_q5_pos", "[mkTm1_Q5PosAdapter tm1Q5]", boxB, [], s_ts["Q5_pos"]["tree"]),
        ("tm1_d135_lt260", "[mkTm1_D135Lt260Adapter]", boxB, [], s_ts["D135_lt260"]["tree"]),
        ("tm1_b5708", "[mkTm1_D126Gt20Adapter, mkTm1_5708MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_5708641738"]["tree"]),
        ("tm1_b5546", "[mkTm1_D126Gt0Adapter, mkTm1_5546MainAdapter]", boxB_y5_301, [], s_ts["B_5546286427"]["tree"]),
        ("tm1_b7903", "[mkTm1_7903MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_7903347843"]["tree"]),
        ("tm1_b2320", "[mkTm1_2320MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_2320951108"]["tree"]),
        ("tm1_b7997", "[mkTm1_7997MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_7997589055"]["tree"]),
    ]
    emitted.append(emit_bundle_file(
        emit_mod, args.out_dir, "TM1_SecA",
        ["Kepler.Nli.Masters.Shards.TM1_Cfg"],
        secA,
        "codegen/nli_masters/seeds/tm1_boxb13_sec.json",
    ))

    secB = [
        ("tm1_b5429", "[mkTm1_D126Gt20Adapter, mkTm1_5429MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_5429238960"]["tree"]),
        ("tm1_b2565", "[mkTm1_D126Gt0Adapter, mkTm1_2565MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_2565248885"]["tree"]),
        ("tm1_b1948", "[mkTm1_D135Lt20Adapter, mkTm1_D126Gt0Adapter, mkTm1_1948MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_1948775510"]["tree"]),
        ("tm1_b8875", "[mkTm1_D135Gt20Adapter, mkTm1_D126Lt20Adapter, mkTm1_8875MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_8875146520"]["tree"]),
        ("tm1_b1586", "[mkTm1_D135Gt20Adapter, mkTm1_D126Lt0Adapter, mkTm1_D126Gt20Adapter, mkTm1_1586LbAdapter tm1Mono3 tm1Q5, mkTm1_1586ExactAdapter]", boxB, [], s_ts["B_1586903463"]["tree"]),
        ("tm1_b1008", "[mkTm1_D135Gt20Adapter, mkTm1_D126Gt0Adapter, mkTm1_1008MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_1008824382"]["tree"]),
    ]
    emitted.append(emit_bundle_file(
        emit_mod, args.out_dir, "TM1_SecB",
        ["Kepler.Nli.Masters.Shards.TM1_Cfg"],
        secB,
        "codegen/nli_masters/seeds/tm1_boxb13_sec.json",
    ))

    print(f"Emitted {len(emitted)} zero-Mathlib Flat56 shard modules: {', '.join(emitted)}")


if __name__ == "__main__":
    main()
