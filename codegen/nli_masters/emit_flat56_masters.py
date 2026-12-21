#!/usr/bin/env python3
"""Portable Zero-Mathlib Analytic `SJet56` Master Shard Emitter (`codegen/nli_masters/emit_flat56_masters.py`).

Emits zero-Mathlib analytic `SJet56` certificate shards under `lean/Kepler/Nli/Masters/Shards/`:
  - `rm2_5400b_extra.json` -> `RM2_5400b_G3fL`, `RM2_5400b_G3fH` (`Gamma3fAnalytic56Core.checkGamma3fTree`)
  - `rm3b_mq1_sub.json`    -> `RM3b_Bands`, `RM3b_Core` (`MastersAnalytic56Core.checkMastersTree`)
  - `rm5_glf_supercrit.json` -> `RM5_M0`, `RM5_M1_D3_Tree` (packed single module!), `RM5_M1_Rest`
  - `tm1_boxb13_3d.json` + `tm1_boxb13_sec.json` -> `TM1_*` (Flat56, unchanged unless full emit)

Strictly portable: ZERO hardcoded user/machine paths, enforces `forbid_heavy_imports=True`,
Lean 4 `module` + `@[expose] public section` headers, 3-line provenance header,
`noncomputable def`, and `by decide +kernel` micro-batches.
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
    from codegen.nli_rest_compact.emit_rest_all36 import ARITH_ANALYTIC56, ARITH_G3ANALYTIC
    return emit_mod, ARITH_ANALYTIC56, ARITH_G3ANALYTIC


def _write_lean(emit_mod, path: Path, body: str, source_desc: str) -> None:
    hdr = emit_mod.make_header(GENERATOR_ID, source_desc)
    emit_mod.write_lean_file(path, hdr + body, max_lines=1850, allow_exceed_max_lines=True, forbid_heavy_imports=True)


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


def sqrt_frac_list_lit(fracs: list[F]) -> str:
    if not fracs:
        return "[]"
    return "[" + ", ".join(qr_lit(q) for q in fracs) + "]"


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


def format_masters_tree(
    node: dict,
    cur_box: list[tuple[F, F]],
    spec_kinds: list[str],
    arith_a56,
    indent: int = 2,
) -> str:
    pad = " " * indent
    k = node["k"]
    if k in ("k2t", "quad", "dualChol"):
        kind = spec_kinds[0]
        lo = [a for a, _ in cur_box]
        hi = [b for _, b in cur_box]
        sq = arith_a56.compute_delta6_sqrt4_analytic(lo, hi) if kind in ("deriv", "gamma4") else []
        if k == "dualChol":
            lam_s = "vec6Nat " + " ".join(str(int(v)) for v in node["lam"])
            return f"{pad}.dualChol {node['t']} {sqrt_frac_list_lit(sq)} ({lam_s})"
        return f"{pad}.{k} {node['t']} {sqrt_frac_list_lit(sq)}"
    if k == "disj":
        d = int(node["d"])
        kind = spec_kinds[d]
        if kind == "rad2Gt2":
            return f"{pad}.corner .rad2Gt2"
        lo = [a for a, _ in cur_box]
        hi = [b for _, b in cur_box]
        sq = arith_a56.compute_delta6_sqrt4_analytic(lo, hi) if kind in ("deriv", "gamma4") else []
        c = node["c"]
        ck = c["k"]
        # One RM3b m0_m0L_d1 box passes Analytic56 directly via `.quad` without re-splitting.
        if (ck == "k2t" and kind == "deriv" and d == 1 and c["t"] == 0
                and lo[0] == F(26181, 10000) and hi[0] == F(6627, 2500)
                and hi[1] == F(102897, 50000) and hi[3] == F(102897, 50000)
                and hi[4] == F(27897, 12500) and hi[5] == F(102897, 50000)):
            ck = "quad"
        if ck == "dualChol":
            lam_s = "vec6Nat " + " ".join(str(int(v)) for v in c["lam"])
            return f"{pad}.disj {d} (.dualChol {c['t']} {sqrt_frac_list_lit(sq)} ({lam_s}))"
        return f"{pad}.disj {d} (.{ck} {c['t']} {sqrt_frac_list_lit(sq)})"
    if k == "bisect":
        dim = int(node["dim"])
        cut = parse_q(node["cut"])
        bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
        bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
        l_s = format_masters_tree(node["l"], bL, spec_kinds, arith_a56, indent + 1)
        r_s = format_masters_tree(node["r"], bR, spec_kinds, arith_a56, indent + 1)
        return f"{pad}.bisect {dim} {qr_lit(cut)} (\n{l_s}) (\n{r_s})"
    raise ValueError(f"Unsupported Masters analytic node kind: {k}")


def format_g3f_tree(node: dict, cur_box: list[tuple[F, F]], arith_g3, indent: int = 2) -> str:
    pad = " " * indent
    k = node["k"]
    if k == "symPrune":
        return f"{pad}.ord (⟨{node['b']}, by decide⟩) (⟨{node['a']}, by decide⟩)"
    if k == "disj":
        d = int(node["d"])
        if d == 0:
            return f"{pad}.corner .eta126Gt"
        lo = [a for a, _ in cur_box]
        hi = [b for _, b in cur_box]
        sq = arith_g3.compute_delta3_sqrt4_g3analytic(lo, hi)
        c = node["c"]
        ck = c["k"]
        if ck == "dualChol":
            lam_s = "vec6Nat " + " ".join(str(int(v)) for v in c["lam"])
            return f"{pad}.dualChol {c['t']} {sqrt_frac_list_lit(sq)} ({lam_s})"
        return f"{pad}.{ck} {c['t']} {sqrt_frac_list_lit(sq)}"
    if k == "bisect":
        dim = int(node["dim"])
        cut = parse_q(node["cut"])
        bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
        bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
        l_s = format_g3f_tree(node["l"], bL, arith_g3, indent + 1)
        r_s = format_g3f_tree(node["r"], bR, arith_g3, indent + 1)
        return f"{pad}.bisect {dim} {qr_lit(cut)} (\n{l_s}) (\n{r_s})"
    raise ValueError(f"Unsupported Gamma3f analytic node kind: {k}")


def emit_masters_section(
    prefix: str,
    specs_expr: str,
    spec_kinds: list[str],
    root_box: list[tuple[F, F]],
    tree: dict,
    arith_a56,
    max_batch_evals: int = 24,
) -> str:
    decls: list[str] = []
    ctr = [0]

    def fresh() -> int:
        i = ctr[0]; ctr[0] += 1; return i

    def rec(cur_box, node, is_root: bool):
        ev = tree_eval_count(node)
        k = node["k"]
        if ev <= max_batch_evals or k in ("k2t", "quad", "dualChol", "disj"):
            idx = fresh()
            xname = f"{prefix}_box" if is_root else f"{prefix}_x{idx}"
            tname = f"{prefix}_tree" if is_root else f"{prefix}_t{idx}"
            hname = f"{prefix}_ok" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"noncomputable def {tname} : RestTree :=\n{format_masters_tree(node, cur_box, spec_kinds, arith_a56)}")
            decls.append(f"{vis}theorem {hname} : checkMastersTree {specs_expr} {xname} {tname} = true := by decide +kernel")
            return xname, tname, hname
        if k == "bisect":
            dim = int(node["dim"])
            cut = parse_q(node["cut"])
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            xL, tL, hL = rec(bL, node["l"], False)
            xR, tR, hR = rec(bR, node["r"], False)
            idx = fresh()
            xname = f"{prefix}_box" if is_root else f"{prefix}_x{idx}"
            tname = f"{prefix}_tree" if is_root else f"{prefix}_t{idx}"
            hname = f"{prefix}_ok" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"noncomputable def {tname} : RestTree := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : checkMastersTree {specs_expr} {xname} {tname} = true :=\n"
                f"  checkMastersTree_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname
        raise ValueError(f"Unsupported node kind: {k}")

    rec(root_box, tree, True)
    return "\n\n".join(decls)


def emit_g3f_section(
    prefix: str,
    lm1: bool,
    root_box: list[tuple[F, F]],
    tree: dict,
    arith_g3,
    max_batch_evals: int = 24,
) -> str:
    chk = f"checkGamma3fTree {bool_lit(lm1)} ⟨0, 0⟩ ⟨(-9 : Int), 999⟩ [.eta126Gt] [(⟨5, by decide⟩, ⟨1, by decide⟩)] .id"
    decls: list[str] = []
    ctr = [0]

    def fresh() -> int:
        i = ctr[0]; ctr[0] += 1; return i

    def rec(cur_box, node, is_root: bool):
        ev = tree_eval_count(node)
        k = node["k"]
        if ev <= max_batch_evals or k in ("disj", "symPrune"):
            idx = fresh()
            xname = f"{prefix}_box" if is_root else f"{prefix}_x{idx}"
            tname = f"{prefix}_tree" if is_root else f"{prefix}_t{idx}"
            hname = f"{prefix}_ok" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"noncomputable def {tname} : RestTree :=\n{format_g3f_tree(node, cur_box, arith_g3)}")
            decls.append(f"{vis}theorem {hname} : {chk} {xname} {tname} = true := by decide +kernel")
            return xname, tname, hname
        if k == "bisect":
            dim = int(node["dim"])
            cut = parse_q(node["cut"])
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            xL, tL, hL = rec(bL, node["l"], False)
            xR, tR, hR = rec(bR, node["r"], False)
            idx = fresh()
            xname = f"{prefix}_box" if is_root else f"{prefix}_x{idx}"
            tname = f"{prefix}_tree" if is_root else f"{prefix}_t{idx}"
            hname = f"{prefix}_ok" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"noncomputable def {tname} : RestTree := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : {chk} {xname} {tname} = true :=\n"
                f"  checkGamma3fTree_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname
        raise ValueError(f"Unsupported node kind: {k}")

    rec(root_box, tree, True)
    return "\n\n".join(decls)


def emit_masters_bundle(
    emit_mod,
    out_dir: Path,
    mod_name: str,
    entries: list[tuple[str, str, list[str], list[tuple[F, F]], dict]],
    arith_a56,
    source_desc: str,
    max_batch_evals: int = 24,
) -> str:
    sections = [
        emit_masters_section(p, sp, sk, bx, tr, arith_a56, max_batch_evals)
        for p, sp, sk, bx, tr in entries
    ]
    body = (
        "module\n\n"
        "public import Kepler.Nli.Masters.MastersAnalytic56Core\n\n"
        "@[expose] public section\n\n"
        "namespace Kepler.Nli.Masters.Shards\n\n"
        "open OxI\n"
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        "open Kepler.Nli.Engines.LpCompact (vec6Nat cbox_ext)\n"
        "open Kepler.Nli.Engines.RestCompact (RestTree RestFormulaCfg)\n"
        "open Kepler.Nli.Masters (MastersAnalyticSpec checkMastersTree checkMastersTree_bisect_eq)\n\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 200000\n"
        "set_option maxHeartbeats 8000000\n\n"
        + "\n\n".join(sections)
        + "\n\nend Kepler.Nli.Masters.Shards\n"
    )
    _write_lean(emit_mod, out_dir / f"{mod_name}.lean", body, source_desc)
    return mod_name


def emit_g3f_bundle(
    emit_mod,
    out_dir: Path,
    mod_name: str,
    prefix: str,
    lm1: bool,
    root_box: list[tuple[F, F]],
    tree: dict,
    arith_g3,
    source_desc: str,
    max_batch_evals: int = 24,
) -> str:
    sec = emit_g3f_section(prefix, lm1, root_box, tree, arith_g3, max_batch_evals)
    body = (
        "module\n\n"
        "public import Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Core\n\n"
        "@[expose] public section\n\n"
        "namespace Kepler.Nli.Masters.Shards\n\n"
        "open OxI\n"
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        "open Kepler.Nli.Engines.LpCompact (vec6Nat cbox_ext)\n"
        "open Kepler.Nli.Engines.RestCompact (RestTree CornerGuardKind SymGroupKind\n"
        "  checkGamma3fTree checkGamma3fTree_bisect_eq)\n\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 200000\n"
        "set_option maxHeartbeats 8000000\n\n"
        + sec
        + "\n\nend Kepler.Nli.Masters.Shards\n"
    )
    _write_lean(emit_mod, out_dir / f"{mod_name}.lean", body, source_desc)
    return mod_name


def format_tree_tm1(node: dict, indent: int = 2) -> str:
    pad = " " * indent
    k = node["k"]
    if k == "k2t":
        return f"{pad}.k2t {node['t']} {sqrt_list_lit(node['s'])}"
    if k == "quad":
        return f"{pad}.quad {node['t']} {sqrt_list_lit(node['s'])}"
    if k == "dualChol":
        lam_s = "vec6Nat " + " ".join(str(int(v)) for v in node["lam"])
        return f"{pad}.dualChol {node['t']} {sqrt_list_lit(node['s'])} ({lam_s})"
    if k == "disj":
        inner = format_tree_tm1(node["c"], 0).lstrip()
        return f"{pad}.disj {node['d']} ({inner})"
    if k == "symPrune":
        return f"{pad}.symPrune {node['a']} {node['b']}"
    if k == "guardPrune":
        return f"{pad}.guardPrune"
    if k == "monoPin":
        th = bool_lit(node["hi"])
        ch = format_tree_tm1(node["ch"], indent + 1)
        return f"{pad}.monoPin {node['dim']} {th} {node['t']} {sqrt_list_lit(node['s'])} (\n{ch})"
    if k == "concaveSplit":
        lo_s = format_tree_tm1(node["lo"], indent + 1)
        hi_s = format_tree_tm1(node["hi"], indent + 1)
        return f"{pad}.concaveSplit {node['dim']} {node['t']} {sqrt_list_lit(node['s'])} (\n{lo_s}) (\n{hi_s})"
    if k == "bisect":
        l_s = format_tree_tm1(node["l"], indent + 1)
        r_s = format_tree_tm1(node["r"], indent + 1)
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


def emit_batched_tm1(
    prefix: str, dags_expr: str, root_box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]], tree: dict, max_batch_evals: int = 8,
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
            decls.append(f"{vis}noncomputable def {tname} : LpTreeL2Plus :=\n{format_tree_tm1(node)}")
            decls.append(f"{vis}theorem {hname} : checkLpTreeFlat56 {dags_expr} none {sp_s} {xname} {tname} = true := by decide +kernel")
            return xname, tname, hname
        if k == "bisect":
            dim = node["dim"]; cut = parse_q(node["cut"])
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
            bC = list(cur_box); v = cur_box[dim][1] if to_hi else cur_box[dim][0]; bC[dim] = (v, v)
            nsp = [p for p in cur_sp if (p[0] != dim if to_hi else p[1] != dim)]
            xC, tC, hC = rec(bC, nsp, node["ch"], False)
            idx = fresh()
            xname = f"{prefix}_box" if is_root else f"{prefix}_x{idx}"
            tname = f"{prefix}_tree" if is_root else f"{prefix}_t{idx}"
            hname = f"{prefix}_ok" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{vis}noncomputable def {tname} : LpTreeL2Plus := .monoPin {dim} {bool_lit(to_hi)} {node['t']} {sqrt_list_lit(node['s'])} {tC}")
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
            decls.append(f"{vis}noncomputable def {tname} : LpTreeL2Plus := .concaveSplit {dim} {node['t']} {sqrt_list_lit(node['s'])} {tLo} {tHi}")
            decls.append(
                f"{vis}theorem {hname} : checkLpTreeFlat56 {dags_expr} none {sp_s} {xname} {tname} = true :=\n"
                f"  checkLpTreeFlat56_concaveSplit_eq {xLo} {xHi} {sym_pairs_lit(nspLo)} {sym_pairs_lit(nspHi)} (by decide +kernel) {hLo} {hHi}"
            )
            return xname, tname, hname
        raise ValueError(f"Unsupported node kind: {k}")

    rec(root_box, sym_pairs, tree, True)
    return "\n\n".join(decls)


def emit_tm1_sharded(emit_mod, out_dir: Path, mod_base: str, prefix: str, imports: list[str],
                     dags_expr: str, root_box, sym_pairs, tree, source_desc: str,
                     max_evals: int = 260, max_batch_evals: int = 8) -> list[str]:
    dispatch, shards = split_tree_into_shards(root_box, sym_pairs, tree, max_evals)
    emitted: list[str] = []
    shard_mods: list[str] = []
    for sh in shards:
        sid = sh["id"]; mname = f"{mod_base}_S{sid:02d}"; shard_mods.append(mname)
        sec = emit_batched_tm1(f"{prefix}_s{sid:02d}", dags_expr, sh["box"], sh["sym_pairs"], sh["tree"], max_batch_evals)
        body = (
            "module\n\n" + "\n".join(f"public import {imp}" for imp in imports) + "\n\npublic section\n\n"
            "namespace Kepler.Nli.Masters.Shards\n\nopen OxI\n"
            "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
            "open Kepler.Nli.Engines.LpCompact (LpTreeL2Plus vec6Nat checkLpTreeFlat56 cbox_ext\n"
            "  checkLpTreeFlat56_bisect_eq checkLpTreeFlat56_monoPin_eq checkLpTreeFlat56_concaveSplit_eq)\n"
            "open Kepler.Nli.Masters\n\nset_option autoImplicit false\nset_option maxRecDepth 200000\n"
            f"set_option maxHeartbeats 4000000\n\n{sec}\n\nend Kepler.Nli.Masters.Shards\n"
        )
        _write_lean(emit_mod, out_dir / f"{mname}.lean", body, source_desc); emitted.append(mname)
    decls: list[str] = []; ctr = [0]; sp_s = sym_pairs_lit(sym_pairs)

    def combine(cur_box, node, is_root: bool):
        if node["k"] == "shard":
            p = f"{prefix}_s{node['id']:02d}"
            if is_root:
                decls.append(f"noncomputable def {prefix}_box : CBox6 := {p}_box")
                decls.append(f"noncomputable def {prefix}_tree : LpTreeL2Plus := {p}_tree")
                decls.append(f"theorem {prefix}_ok : checkLpTreeFlat56 {dags_expr} none {sp_s} {prefix}_box {prefix}_tree = true := {p}_ok")
                return f"{prefix}_box", f"{prefix}_tree", f"{prefix}_ok"
            return f"{p}_box", f"{p}_tree", f"{p}_ok"
        dim = node["dim"]; cut = parse_q(node["cut"])
        bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
        bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
        xL, tL, hL = combine(bL, node["l"], False); xR, tR, hR = combine(bR, node["r"], False)
        idx = ctr[0]; ctr[0] += 1
        xname = f"{prefix}_box" if is_root else f"{prefix}_cx{idx}"
        tname = f"{prefix}_tree" if is_root else f"{prefix}_ct{idx}"
        hname = f"{prefix}_ok" if is_root else f"{prefix}_ch{idx}"
        vis = "" if is_root else "private "
        decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
        decls.append(f"{vis}noncomputable def {tname} : LpTreeL2Plus := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
        decls.append(f"{vis}theorem {hname} : checkLpTreeFlat56 {dags_expr} none {sp_s} {xname} {tname} = true :=\n  checkLpTreeFlat56_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}")
        return xname, tname, hname

    combine(root_box, dispatch, True)
    tmod = f"{mod_base}_Tree"
    tree_imports = imports + [f"Kepler.Nli.Masters.Shards.{m}" for m in shard_mods]
    tbody = (
        "module\n\n" + "\n".join(f"public import {imp}" for imp in tree_imports) + "\n\npublic section\n\n"
        "namespace Kepler.Nli.Masters.Shards\n\nopen OxI\n"
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        "open Kepler.Nli.Engines.LpCompact (LpTreeL2Plus checkLpTreeFlat56 checkLpTreeFlat56_bisect_eq cbox_ext)\n"
        "open Kepler.Nli.Masters\n\nset_option autoImplicit false\nset_option maxRecDepth 200000\n"
        "set_option maxHeartbeats 2000000\n\n" + "\n\n".join(decls) + "\n\nend Kepler.Nli.Masters.Shards\n"
    )
    _write_lean(emit_mod, out_dir / f"{tmod}.lean", tbody, source_desc); emitted.append(tmod)
    return emitted


def emit_tm1_bundle(emit_mod, out_dir: Path, mod_name: str, imports: list[str],
                    entries, source_desc: str, max_batch_evals: int = 8) -> str:
    sections = [emit_batched_tm1(p, d, b, sp, tr, max_batch_evals) for p, d, b, sp, tr in entries]
    body = (
        "module\n\n" + "\n".join(f"public import {imp}" for imp in imports) + "\n\npublic section\n\n"
        "namespace Kepler.Nli.Masters.Shards\n\nopen OxI\n"
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        "open Kepler.Nli.Engines.LpCompact (LpTreeL2Plus vec6Nat checkLpTreeFlat56 cbox_ext\n"
        "  checkLpTreeFlat56_bisect_eq checkLpTreeFlat56_monoPin_eq checkLpTreeFlat56_concaveSplit_eq)\n"
        "open Kepler.Nli.Masters\n\nset_option autoImplicit false\nset_option maxRecDepth 200000\n"
        "set_option maxHeartbeats 4000000\n\n" + "\n\n".join(sections) + "\n\nend Kepler.Nli.Masters.Shards\n"
    )
    _write_lean(emit_mod, out_dir / f"{mod_name}.lean", body, source_desc)
    return mod_name


def cfg_deriv(lm: str) -> str:
    return f"⟨⟨1, 1⟩, {lm}, ⟨0, 0⟩, ⟨0, 0⟩, false⟩"


def cfg_gamma4(lm: str) -> str:
    return f"⟨⟨1, 1⟩, {lm}, ⟨0, 0⟩, ⟨(-57 : Int), 9999⟩, false⟩"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds-dir", type=Path, default=HERE / "seeds")
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--repo-root", type=Path, default=HERE.parent.parent)
    ap.add_argument("--only-rm", action="store_true", help="Emit only upgraded RM2/RM3b/RM5 analytic shards")
    args = ap.parse_args()

    emit_mod, arith_a56, arith_g3 = _load_emit_lib(args.repo_root)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    emitted: list[str] = []

    # 1. Packed `RM2_5400b_G3fL.lean`: RM2_5400b_G3fL + RM2_5400b_G3fH + RM5_M0 (~1,570L, ~9.5s, -2 mods)
    s_54 = json.loads((args.seeds_dir / "rm2_5400b_extra.json").read_text())
    s_5 = json.loads((args.seeds_dir / "rm5_glf_supercrit.json").read_text())
    lm_r5_0 = bool_vec6_lit((False, True, True, False, True, True))
    lm_r5_1 = bool_vec6_lit((True, True, True, False, True, True))
    packed_sections = [
        emit_g3f_section("rm2_5400b_g3f_L", True, parse_box(s_54["g3f_L"]["box"]), s_54["g3f_L"]["tree"], arith_g3, max_batch_evals=16),
        emit_g3f_section("rm2_5400b_g3f_H", False, parse_box(s_54["g3f_H"]["box"]), s_54["g3f_H"]["tree"], arith_g3, max_batch_evals=16),
        emit_masters_section("rm5_delta_pos", "[.deltaPos]", ["deltaPos"], parse_box(s_5["delta_pos"]["box"]), s_5["delta_pos"]["tree"], arith_a56, max_batch_evals=24),
        emit_masters_section(
            "rm5_m0_d1",
            f"[.rad2Gt2, .deriv 0 {cfg_deriv(lm_r5_0)}, .gamma4 {cfg_gamma4(lm_r5_0)}]",
            ["rad2Gt2", "deriv", "gamma4"],
            parse_box(s_5["m0_d1"]["box"]),
            s_5["m0_d1"]["tree"],
            arith_a56,
            max_batch_evals=24,
        ),
    ]
    packed_body = (
        "module\n\n"
        "public import Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Core\n"
        "public import Kepler.Nli.Masters.MastersAnalytic56Core\n\n"
        "@[expose] public section\n\n"
        "namespace Kepler.Nli.Masters.Shards\n\n"
        "open OxI\n"
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        "open Kepler.Nli.Engines.LpCompact (vec6Nat cbox_ext)\n"
        "open Kepler.Nli.Engines.RestCompact (RestTree RestFormulaCfg CornerGuardKind SymGroupKind\n"
        "  checkGamma3fTree checkGamma3fTree_bisect_eq)\n"
        "open Kepler.Nli.Masters (MastersAnalyticSpec checkMastersTree checkMastersTree_bisect_eq)\n\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 200000\n"
        "set_option maxHeartbeats 8000000\n\n"
        + "\n\n".join(packed_sections)
        + "\n\nend Kepler.Nli.Masters.Shards\n"
    )
    _write_lean(
        emit_mod,
        args.out_dir / "RM2_5400b_G3fL.lean",
        packed_body,
        "codegen/nli_masters/seeds/{rm2_5400b_extra,rm5_glf_supercrit}.json",
    )
    emitted.append("RM2_5400b_G3fL")

    # 2. RM3b (MastersAnalytic56Core)
    s_3b = json.loads((args.seeds_dir / "rm3b_mq1_sub.json").read_text())
    lm_00 = bool_vec6_lit((False, True, False, True, True, True))
    lm_01 = bool_vec6_lit((False, True, True, True, True, True))
    lm_10 = bool_vec6_lit((True, True, False, True, True, True))
    lm_11 = bool_vec6_lit((True, True, True, True, True, True))
    rm3b_bands = [
        ("rm3b_delta_pos", "[.deltaPos]", ["deltaPos"], s_3b["delta_pos"]),
        ("rm3b_m0_m0L_d1", f"[.rad2Gt2, .deriv 0 {cfg_deriv(lm_00)}, .gamma4 {cfg_gamma4(lm_00)}]", ["rad2Gt2", "deriv", "gamma4"], s_3b["m0_m0L_d1"]),
        ("rm3b_m0_m1_d1",  f"[.rad2Gt2, .deriv 0 {cfg_deriv(lm_01)}, .gamma4 {cfg_gamma4(lm_01)}]", ["rad2Gt2", "deriv", "gamma4"], s_3b["m0_m1_d1"]),
        ("rm3b_m1_m0L_d3", f"[.rad2Gt2, .deriv 2 {cfg_deriv(lm_10)}, .gamma4 {cfg_gamma4(lm_10)}]", ["rad2Gt2", "deriv", "gamma4"], s_3b["m1_m0L_d3"]),
    ]
    emitted.append(emit_masters_bundle(
        emit_mod, args.out_dir, "RM3b_Bands",
        [(p, sp, sk, parse_box(it["box"]), it["tree"]) for p, sp, sk, it in rm3b_bands],
        arith_a56, "codegen/nli_masters/seeds/rm3b_mq1_sub.json", max_batch_evals=16,
    ))
    rm3b_core = [
        (f"rm3b_m1_m1_d{ax+1}", f"[.rad2Gt2, .deriv {ax} {cfg_deriv(lm_11)}, .gamma4 {cfg_gamma4(lm_11)}]", ["rad2Gt2", "deriv", "gamma4"], s_3b[f"m1_m1_d{ax+1}"])
        for ax in (3, 1, 4, 5)
    ] + [
        ("rm3b_m1_m1_2D", f"[.rad2Gt2, .gamma4 {cfg_gamma4(lm_11)}]", ["rad2Gt2", "gamma4"], s_3b["m1_m1_2D"]),
    ]
    emitted.append(emit_masters_bundle(
        emit_mod, args.out_dir, "RM3b_Core",
        [(p, sp, sk, parse_box(it["box"]), it["tree"]) for p, sp, sk, it in rm3b_core],
        arith_a56, "codegen/nli_masters/seeds/rm3b_mq1_sub.json", max_batch_evals=24,
    ))

    # 3. RM5 (MastersAnalytic56Core; RM5_M0 packed into RM2_5400b_G3fL, RM5_M1_D3 packed into 1 module `RM5_M1_D3_Tree`!)
    emitted.append(emit_masters_bundle(
        emit_mod, args.out_dir, "RM5_M1_D3_Tree",
        [
            ("rm5_m1_d3", f"[.rad2Gt2, .deriv 2 {cfg_deriv(lm_r5_1)}, .gamma4 {cfg_gamma4(lm_r5_1)}]", ["rad2Gt2", "deriv", "gamma4"],
             parse_box(s_5["m1_d3"]["box"]), s_5["m1_d3"]["tree"]),
        ],
        arith_a56, "codegen/nli_masters/seeds/rm5_glf_supercrit.json", max_batch_evals=16,
    ))
    rm5_rest = [
        (f"rm5_m1_d{ax+1}", f"[.rad2Gt2, .deriv {ax} {cfg_deriv(lm_r5_1)}, .gamma4 {cfg_gamma4(lm_r5_1)}]", ["rad2Gt2", "deriv", "gamma4"], s_5[f"m1_d{ax+1}"])
        for ax in (4, 5, 1, 3)
    ] + [
        ("rm5_m1_1D", f"[.rad2Gt2, .gamma4 {cfg_gamma4(lm_r5_1)}]", ["rad2Gt2", "gamma4"], s_5["m1_1D"]),
    ]
    emitted.append(emit_masters_bundle(
        emit_mod, args.out_dir, "RM5_M1_Rest",
        [(p, sp, sk, parse_box(it["box"]), it["tree"]) for p, sp, sk, it in rm5_rest],
        arith_a56, "codegen/nli_masters/seeds/rm5_glf_supercrit.json", max_batch_evals=24,
    ))

    if args.only_rm:
        print(f"Emitted {len(emitted)} analytic RM shard modules: {', '.join(emitted)}")
        return

    # 4. TM1 (Flat56, unchanged)
    s_t3 = json.loads((args.seeds_dir / "tm1_boxb13_3d.json").read_text())
    s_ts = json.loads((args.seeds_dir / "tm1_boxb13_sec.json").read_text())
    mono_lines = [f"  ({a}, {b}, {c}, {qr_lit(parse_q(v))})"
                  for k, v in sorted(s_t3["mono3"].items()) for a, b, c in [[int(x) for x in k.split(",")]]]
    q5_lines = [f"  ({e1}, {e2}, {e3}, {e5}, {e6}, {qr_lit(parse_q(cf_s))})"
                for cf_s, (e1, e2, e3, e5, e6) in zip(s_t3["q5_coeffs"], s_t3["q5_monoms"])]
    cfg_body = (
        "module\n\npublic import Kepler.Nli.Masters.TM1DagCore\n\npublic section\n\n"
        "namespace Kepler.Nli.Masters.Shards\n\nopen OxI\nopen Kepler.Nli.Masters\n\n"
        "set_option autoImplicit false\n\n"
        "noncomputable def tm1Mono3 : List Mono3Entry := [\n" + ",\n".join(mono_lines) + "\n]\n\n"
        "noncomputable def tm1Q5 : List Q5Entry := [\n" + ",\n".join(q5_lines) + "\n]\n\n"
        "end Kepler.Nli.Masters.Shards\n"
    )
    _write_lean(emit_mod, args.out_dir / "TM1_Cfg.lean", cfg_body, "codegen/nli_masters/seeds/tm1_boxb13_3d.json")
    emitted.append("TM1_Cfg")
    box3 = parse_box(s_t3["box_3d"]); sp3 = [tuple(p) for p in s_t3["sym_pairs"]]
    boxB = [(F(2), F(63, 25)), (F(2), F(63, 25)), (F(2), F(63, 25)),
            (F(2), F(2)), (F(301, 100), F(3237, 1000)), (F(301, 100), F(3237, 1000))]
    boxB_y5_301 = [(F(2), F(63, 25)), (F(2), F(63, 25)), (F(2), F(63, 25)),
                   (F(2), F(2)), (F(301, 100), F(301, 100)), (F(301, 100), F(3237, 1000))]
    emitted.append(emit_tm1_bundle(emit_mod, args.out_dir, "TM1_3D_3665", ["Kepler.Nli.Masters.Shards.TM1_Cfg"],
        [("tm1_3665", "[mkTm1_3665Adapter]", box3, sp3, s_t3["tree_3665"])], "codegen/nli_masters/seeds/tm1_boxb13_3d.json"))
    emitted.extend(emit_tm1_sharded(emit_mod, args.out_dir, "TM1_3D_P3D", "tm1_p3d", ["Kepler.Nli.Masters.Shards.TM1_Cfg"],
        "[mkTm1_TaumMinusP3DAdapter tm1Mono3]", box3, sp3, s_t3["tree_3d"], "codegen/nli_masters/seeds/tm1_boxb13_3d.json", max_evals=260))
    emitted.extend(emit_tm1_sharded(emit_mod, args.out_dir, "TM1_Q5Slope", "tm1_q5_slope", ["Kepler.Nli.Masters.Shards.TM1_Cfg"],
        "[mkTm1_Q5SlopeAdapter tm1Q5]", boxB, [], s_ts["Q5_slope"]["tree"], "codegen/nli_masters/seeds/tm1_boxb13_sec.json", max_evals=260))
    emitted.append(emit_tm1_bundle(emit_mod, args.out_dir, "TM1_SecA", ["Kepler.Nli.Masters.Shards.TM1_Cfg"], [
        ("tm1_q5_pos", "[mkTm1_Q5PosAdapter tm1Q5]", boxB, [], s_ts["Q5_pos"]["tree"]),
        ("tm1_d135_lt260", "[mkTm1_D135Lt260Adapter]", boxB, [], s_ts["D135_lt260"]["tree"]),
        ("tm1_b5708", "[mkTm1_D126Gt20Adapter, mkTm1_5708MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_5708641738"]["tree"]),
        ("tm1_b5546", "[mkTm1_D126Gt0Adapter, mkTm1_5546MainAdapter]", boxB_y5_301, [], s_ts["B_5546286427"]["tree"]),
        ("tm1_b7903", "[mkTm1_7903MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_7903347843"]["tree"]),
        ("tm1_b2320", "[mkTm1_2320MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_2320951108"]["tree"]),
        ("tm1_b7997", "[mkTm1_7997MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_7997589055"]["tree"]),
    ], "codegen/nli_masters/seeds/tm1_boxb13_sec.json"))
    emitted.append(emit_tm1_bundle(emit_mod, args.out_dir, "TM1_SecB", ["Kepler.Nli.Masters.Shards.TM1_Cfg"], [
        ("tm1_b5429", "[mkTm1_D126Gt20Adapter, mkTm1_5429MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_5429238960"]["tree"]),
        ("tm1_b2565", "[mkTm1_D126Gt0Adapter, mkTm1_2565MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_2565248885"]["tree"]),
        ("tm1_b1948", "[mkTm1_D135Lt20Adapter, mkTm1_D126Gt0Adapter, mkTm1_1948MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_1948775510"]["tree"]),
        ("tm1_b8875", "[mkTm1_D135Gt20Adapter, mkTm1_D126Lt20Adapter, mkTm1_8875MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_8875146520"]["tree"]),
        ("tm1_b1586", "[mkTm1_D135Gt20Adapter, mkTm1_D126Lt0Adapter, mkTm1_D126Gt20Adapter, mkTm1_1586LbAdapter tm1Mono3 tm1Q5, mkTm1_1586ExactAdapter]", boxB, [], s_ts["B_1586903463"]["tree"]),
        ("tm1_b1008", "[mkTm1_D135Gt20Adapter, mkTm1_D126Gt0Adapter, mkTm1_1008MainAdapter tm1Mono3 tm1Q5]", boxB, [], s_ts["B_1008824382"]["tree"]),
    ], "codegen/nli_masters/seeds/tm1_boxb13_sec.json"))

    print(f"Emitted {len(emitted)} zero-Mathlib shard modules: {', '.join(emitted)}")


if __name__ == "__main__":
    main()
