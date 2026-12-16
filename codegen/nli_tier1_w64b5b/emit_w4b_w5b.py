#!/usr/bin/env python3
"""Self-contained zero-Mathlib emitter for Waves W4b (5 targets) & W5b (shared d4 + 7 targets).

Ingests compact enriched JSON seeds from `codegen/nli_tier1_w64b5b/seeds/` and emits strictly
zero-Mathlib Lean 4 certificate shards under `lean/Kepler/Nli/Tier1Diet/W64b5b/Shards/`.
Every emitted file passes `codegen/lib/emit.py`'s `forbid_heavy_imports=True` and `max_lines<=2000`
static guards, uses pure-kernel `by decide +kernel` with micro-batching, and has ZERO local paths.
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
if (REPO_ROOT / "codegen" / "lib" / "emit.py").is_file():
    sys.path.insert(0, str(REPO_ROOT))
    from codegen.lib import emit
else:
    emit = None

GENERATOR_ID = "codegen/nli_tier1_w64b5b/emit_w4b_w5b.py"

SEED_ORDER = [
    # Wave W4b (5 targets — 1.93 GiB -> ~8 MiB)
    "w4b_2320951108",
    "w4b_7903347843",
    "w4b_7997589055",
    "w4b_2565248885",
    "w4b_1008824382",
    # Wave W5b (shared d4 + 7 targets — 279 MiB -> ~29.6 MiB)
    "w5b_shared_d4",
    "w5b_8293089898",
    "w5b_2513405547",
    "w5b_6404645741",
    "w5b_1968758929",
    "w5b_6723997360",
    "w5b_2608321088x",
    "w5b_3508342905",
]


def parse_q(s) -> F:
    return F(str(s))


def qr_lit(q: F) -> str:
    q = F(q)
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


SCALE_SQRT = 10**12


def qr_list_lit(qs: list) -> str:
    if not qs:
        return "[]"
    return "[" + ", ".join(qr_lit(F(int(x), SCALE_SQRT)) for x in qs) + "]"


def vec6_lit(qs: list[F]) -> str:
    assert len(qs) == 6
    return "vec6 " + " ".join(qr_lit(q) for q in qs)


def box_lit(box: list[tuple[F, F]]) -> str:
    return f"⟨{vec6_lit([a for a, _ in box])}, {vec6_lit([b for _, b in box])}⟩"


def bool_lit(v: bool) -> str:
    return "true" if v else "false"


def sym_pairs_lit(sp: list[tuple[int, int]]) -> str:
    if not sp:
        return "[]"
    return "[" + ", ".join(f"({a}, {b})" for a, b in sp) + "]"


def filter_sym_pairs(sp: list[tuple[int, int]], dim: int, to_hi: bool) -> list[tuple[int, int]]:
    if to_hi:
        return [(a, b) for (a, b) in sp if a != dim]
    return [(a, b) for (a, b) in sp if b != dim]


def dag_expr(d: dict) -> str:
    k = d["kind"]
    if k == "cleanDeriv":
        return f"mkCleanDerivAdapter {d['idx']} {bool_lit(d['neg'])} {qr_lit(parse_q(d['c']))}"
    if k == "dirtyDeriv":
        return f"mkDirtyDerivAdapter {d['idx']} {bool_lit(d['neg'])} {qr_lit(parse_q(d['c']))}"
    if k == "eulerTaum":
        cy = [parse_q(x) for x in d["cy"]]
        return f"mkEulerTaumAdapter {qr_lit(parse_q(d['cDih']))} {qr_lit(parse_q(d['c0']))} ({vec6_lit(cy)})"
    if k == "deltaGt":
        return f"mkDeltaGtNodes {qr_lit(parse_q(d['sVal']))} {qr_lit(parse_q(d['thresh']))} {d['ia']} {d['ib']} {d['ic']}"
    if k == "w4b2320":
        return "mkW4b2320Nodes"
    if k == "w4b7903":
        return "mkW4b7903Nodes"
    if k == "w4b7997":
        return "mkW4b7997Nodes"
    if k == "w4b2565":
        return "mkW4b2565Nodes"
    if k == "w4b1008":
        return "mkW4b1008Nodes"
    if k == "x4StarGt":
        return f"mkX4StarGtNodes {qr_lit(parse_q(d['inv1pCtan']))} {qr_lit(parse_q(d['lbSq']))}"
    if k == "x4StarLt":
        return f"mkX4StarLtNodes {qr_lit(parse_q(d['inv1pCtan']))} {qr_lit(parse_q(d['ubSq']))}"
    if k == "scoutTaum":
        return f"mkScoutTaumNodes {qr_lit(parse_q(d['cTan']))} {qr_lit(parse_q(d['cTau']))} {d['dih1Mode']}"
    if k == "d234Lt":
        return f"mkD234LtNodes {qr_lit(parse_q(d['thresh']))}"
    if k == "d1AlgQuad":
        return (
            f"mkD1AlgQuadAdapter {qr_lit(parse_q(d['aDih']))} {qr_lit(parse_q(d['c0']))} "
            f"{qr_lit(parse_q(d['c1']))} {qr_lit(parse_q(d['c2']))} {qr_lit(parse_q(d['cSlope']))}"
        )
    raise ValueError(f"Unknown DAG kind: {k}")


def d1_alg_quad_dag_body() -> str:
    return (
        "import Kepler.Nli.Tier1Diet.W64b5b.LpExtCore\n\n"
        "namespace Kepler.Nli.Tier1Diet.W64b5b.Shards\n\n"
        "open Kepler.Nli.Engines.OxCompact (mk2 mkc)\n"
        "open Kepler.Nli.Engines.LpCompact (lpPreludeNodes deltaFromABlock upsBlock d4Block rhoBlock)\n\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 200000\n\n"
        "def mkD1AlgQuadNodes (aDih c0 c1 c2 cSlope : OxI.QR) : List (OxI.NNode 6) :=\n"
        "  let bHead : List (OxI.NNode 6) := [\n"
        "    mk2 2 7 8, mk2 3 24 9,\n"
        "    mk2 2 6 8, mk2 3 26 10,\n"
        "    mk2 2 6 7, mk2 3 28 11,\n"
        "    mk2 2 6 7, mk2 2 30 8,\n"
        "    mk2 2 9 10, mk2 2 32 11,\n"
        "    mk2 2 31 33\n"
        "  ]\n"
        "  let bDel := deltaFromABlock 6 7 8 25 27 29 35\n"
        "  let bu1 := upsBlock 6 7 11 50\n"
        "  let bu2 := upsBlock 6 8 10 56\n"
        "  let bInvU : List (OxI.NNode 6) := [mk2 5 55 0, mk2 5 61 0]\n"
        "  let bd41 := d4Block 6 7 8 9 10 11 34 64\n"
        "  let bd42 := d4Block 7 8 6 10 11 9 34 73\n"
        "  let bd43 := d4Block 8 6 7 11 9 10 34 82\n"
        "  let bG : List (OxI.NNode 6) := [\n"
        "    mk2 4 6 15, mk2 4 9 15, mk2 3 34 91, mk2 3 93 92, mk2 3 12 94,\n"
        "    mk2 2 7 11, mk2 3 96 6, mk2 4 97 62,\n"
        "    mk2 2 8 10, mk2 3 99 6, mk2 4 100 63,\n"
        "    mk2 2 98 101, mk2 4 72 102, mk2 2 95 103,\n"
        "    mk2 5 1 0, mk2 4 0 105, mk2 3 7 8, mk2 2 107 9, mk2 3 12 108,\n"
        "    mk2 4 81 98, mk2 2 109 110, mk2 4 106 111,\n"
        "    mk2 5 2 0, mk2 4 0 113, mk2 3 8 7, mk2 2 115 9, mk2 3 12 116,\n"
        "    mk2 4 90 101, mk2 2 117 118, mk2 4 114 119\n"
        "  ]\n"
        "  let br1 := rhoBlock 0 121\n"
        "  let br2 := rhoBlock 1 124\n"
        "  let br3 := rhoBlock 2 127\n"
        "  let ba : List (OxI.NNode 6) := [mkc aDih, mk2 2 123 130]\n"
        "  let bFin : List (OxI.NNode 6) := [\n"
        "    mk2 4 131 104, mk2 4 126 112, mk2 2 132 133,\n"
        "    mk2 4 129 120, mk2 2 134 135,\n"
        "    mkc c0, mkc c1, mkc c2,\n"
        "    mk2 4 49 139, mk2 3 138 140,\n"
        "    mk2 4 49 141, mk2 2 137 142,\n"
        "    mk2 2 136 143,\n"
        "    mk2 4 0 14, mk2 5 145 0,\n"
        "    mkc cSlope, mk2 4 22 147,\n"
        "    mk2 3 12 72,\n"
        "    mk2 4 149 148, mk2 4 150 146,\n"
        "    mk2 2 144 151\n"
        "  ]\n"
        "  lpPreludeNodes ++ bHead ++ bDel ++ bu1 ++ bu2 ++ bInvU ++ bd41 ++ bd42 ++ bd43 ++ bG ++ br1 ++ br2 ++ br3 ++ ba ++ bFin\n\n"
        "def mkD1AlgQuadAdapter (aDih c0 c1 c2 cSlope : OxI.QR) : Nat → List OxI.QR → List (OxI.NNode 6) :=\n"
        "  fun _ _ => mkD1AlgQuadNodes aDih c0 c1 c2 cSlope\n\n"
        "end Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
    )


def dags_list_expr(dags: list[dict]) -> str:
    return "[" + ", ".join(dag_expr(d) for d in dags) + "]"


def eval_count(node: dict) -> int:
    k = node["k"]
    if k in ("k2t", "quad", "dualChol", "disj"):
        return 1
    if k == "symPrune":
        return 0
    if k == "bisect":
        return eval_count(node["l"]) + eval_count(node["r"])
    if k == "monoPin":
        return 1 + eval_count(node["ch"])
    if k == "simMonoPin":
        return len(node["tags"]) + eval_count(node["child"])
    if k == "concaveSplit":
        return 1 + eval_count(node["lo"]) + eval_count(node["hi"])
    raise ValueError(f"Unknown node kind: {k}")


def format_lp_leaf(node: dict) -> str:
    k = node["k"]
    if k == "k2t":
        return f".k2t {node['t']} {qr_list_lit(node.get('s', []))}"
    if k == "quad":
        return f".quad {node['t']} {qr_list_lit(node.get('s', []))}"
    if k == "dualChol":
        lam = " ".join(str(int(v)) for v in node["lam"])
        return f".dualChol {node['t']} {qr_list_lit(node.get('s', []))} (vec6Nat {lam})"
    raise ValueError(f"Unknown LpTreeL2Plus leaf kind: {k}")


def format_sim_tree(node: dict, indent: int = 2) -> str:
    pad = " " * indent
    k = node["k"]
    if k in ("k2t", "quad", "dualChol"):
        return f"{pad}{format_lp_leaf(node)}"
    if k == "disj":
        return f"{pad}.disj {node['d']} ({format_lp_leaf(node['c'])})"
    if k == "symPrune":
        return f"{pad}.symPrune {node['a']} {node['b']}"
    if k == "bisect":
        ls = format_sim_tree(node["l"], indent + 1)
        rs = format_sim_tree(node["r"], indent + 1)
        return f"{pad}.bisect {node['dim']} {qr_lit(parse_q(node['cut']))} (\n{ls}) (\n{rs})"
    if k == "monoPin":
        ch = format_sim_tree(node["ch"], indent + 1)
        return f"{pad}.monoPin {node['dim']} {bool_lit(bool(node['hi']))} {node['t']} {qr_list_lit(node.get('s', []))} (\n{ch})"
    if k == "simMonoPin":
        tags_s = "[" + ", ".join(str(int(t)) for t in node["tags"]) + "]"
        sq_s = "[" + ", ".join(qr_list_lit(sq) for sq in node["sqrts"]) + "]"
        ch = format_sim_tree(node["child"], indent + 1)
        return f"{pad}.simMonoPin {node['dim']} {bool_lit(node['side'] == 'hi')} {tags_s} {sq_s} (\n{ch})"
    if k == "concaveSplit":
        lo_s = format_sim_tree(node["lo"], indent + 1)
        hi_s = format_sim_tree(node["hi"], indent + 1)
        return f"{pad}.concaveSplit {node['dim']} {node['t']} {qr_list_lit(node.get('s', []))} (\n{lo_s}) (\n{hi_s})"
    raise ValueError(f"Unknown SimTreeL2Plus kind: {k}")


def emit_batched_sim_section(
    prefix: str,
    dags_name: str,
    root_box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    *,
    max_batch_evals: int = 6,
    use_flat56: bool = False,
) -> list[str]:
    chk_fn = "checkSimTreeFlat56" if use_flat56 else "checkSimTreeL2Plus"
    chk_pfx = "checkSimTreeFlat56" if use_flat56 else "checkSimTree"
    decls: list[str] = []
    counter = [0]

    def fresh() -> int:
        i = counter[0]
        counter[0] += 1
        return i

    def rec(cur_box: list[tuple[F, F]], cur_sp: list[tuple[int, int]], node: dict, is_root: bool):
        ev = eval_count(node)
        sp_s = sym_pairs_lit(cur_sp)
        k = node["k"]
        if ev <= max_batch_evals or k in ("k2t", "quad", "dualChol", "disj", "symPrune"):
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{vis}noncomputable def {tname} : SimTreeL2Plus :=\n{format_sim_tree(node)}")
            decls.append(
                f"{vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true := by decide +kernel"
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
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{vis}noncomputable def {tname} : SimTreeL2Plus := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true :=\n"
                f"  {chk_pfx}_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname

        if k == "monoPin":
            dim = node["dim"]
            to_hi = bool(node["hi"])
            bC = list(cur_box)
            bC[dim] = (cur_box[dim][1], cur_box[dim][1]) if to_hi else (cur_box[dim][0], cur_box[dim][0])
            nsp = filter_sym_pairs(cur_sp, dim, to_hi)
            xC, tC, hC = rec(bC, nsp, node["ch"], False)
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"{vis}noncomputable def {tname} : SimTreeL2Plus := "
                f".monoPin {dim} {bool_lit(to_hi)} {node['t']} {qr_list_lit(node.get('s', []))} {tC}"
            )
            decls.append(
                f"{vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true :=\n"
                f"  {chk_pfx}_monoPin_eq {xC} (by decide +kernel) {hC}"
            )
            return xname, tname, hname

        if k == "simMonoPin":
            dim = node["dim"]
            to_hi = node["side"] == "hi"
            bC = list(cur_box)
            bC[dim] = (cur_box[dim][1], cur_box[dim][1]) if to_hi else (cur_box[dim][0], cur_box[dim][0])
            nsp = filter_sym_pairs(cur_sp, dim, to_hi)
            xC, tC, hC = rec(bC, nsp, node["child"], False)
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            tags_s = "[" + ", ".join(str(int(t)) for t in node["tags"]) + "]"
            sq_s = "[" + ", ".join(qr_list_lit(sq) for sq in node["sqrts"]) + "]"
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"{vis}noncomputable def {tname} : SimTreeL2Plus := "
                f".simMonoPin {dim} {bool_lit(to_hi)} {tags_s} {sq_s} {tC}"
            )
            decls.append(
                f"{vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true :=\n"
                f"  {chk_pfx}_simMonoPin_eq {xC} (by decide +kernel) {hC}"
            )
            return xname, tname, hname

        if k == "concaveSplit":
            dim = node["dim"]
            bLo = list(cur_box); bLo[dim] = (cur_box[dim][0], cur_box[dim][0])
            bHi = list(cur_box); bHi[dim] = (cur_box[dim][1], cur_box[dim][1])
            nspLo = filter_sym_pairs(cur_sp, dim, False)
            nspHi = filter_sym_pairs(cur_sp, dim, True)
            xLo, tLo, hLo = rec(bLo, nspLo, node["lo"], False)
            xHi, tHi, hHi = rec(bHi, nspHi, node["hi"], False)
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"{vis}noncomputable def {tname} : SimTreeL2Plus := "
                f".concaveSplit {dim} {node['t']} {qr_list_lit(node.get('s', []))} {tLo} {tHi}"
            )
            decls.append(
                f"{vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true :=\n"
                f"  {chk_pfx}_concaveSplit_eq {xLo} {xHi} (by decide +kernel) {hLo} {hHi}"
            )
            return xname, tname, hname

        raise ValueError(f"Unknown node kind: {k}")

    rec(root_box, sym_pairs, tree, True)
    return decls


def write_checked(path: Path, body: str, seed_sha: str, max_lines: int = 2000) -> str:
    if emit is not None:
        hdr = emit.make_header(GENERATOR_ID, seed_sha)
        src = hdr + body
        emit.write_lean_file(path, src, max_lines=max_lines, forbid_heavy_imports=True)
        return hashlib.sha256(src.encode("utf-8")).hexdigest()
    hdr = (
        f"-- GENERATED BY: {GENERATOR_ID}\n"
        f"-- INPUT_SHA256: {seed_sha}\n"
        "-- DO NOT HAND-EDIT (modify the generator and re-emit instead)\n\n"
    )
    src = hdr + body
    lines = src.splitlines()
    assert len(lines) <= max_lines, f"{path.name}: {len(lines)} lines > {max_lines}"
    assert "-/" not in src, f"{path.name}: forbidden block-comment closer"
    for bad in ("sorry", "admit", "axiom", "native_decide", "import Mathlib"):
        assert bad not in src, f"{path.name}: forbidden token {bad}"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(src, encoding="utf-8")
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


def shard_header(imports: list[str], extra_open: str = "") -> str:
    imp_lines = "\n".join(f"import {m}" for m in imports)
    return (
        f"{imp_lines}\n\n"
        "namespace Kepler.Nli.Tier1Diet.W64b5b.Shards\n\n"
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        "open Kepler.Nli.Engines.LpCompact (vec6Nat cbox_ext mkCleanDerivAdapter mkDirtyDerivAdapter mkEulerTaumAdapter)\n"
        "open Kepler.Nli.Tier1Diet.W64b5b\n"
        f"{extra_open}"
        "\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 200000\n"
        "set_option maxHeartbeats 8000000\n\n"
    )


def emit_target(
    seed_path: Path,
    out_dir: Path,
    max_shard_evals: int,
    max_batch_evals: int,
    inline_evals: int = 30,
) -> list[str]:
    raw = seed_path.read_bytes()
    seed_sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    tid = data["id"]  # e.g. W4b_2320951108, W5b_8293089898
    use_flat56 = tid.startswith("W5b_")
    chk_fn = "checkSimTreeFlat56" if use_flat56 else "checkSimTreeL2Plus"
    chk_pfx = "checkSimTreeFlat56" if use_flat56 else "checkSimTree"
    base_imps = (
        ["Kepler.Nli.Tier1Diet.W64b5b.LpExtCore", "Kepler.Nli.Engines.FlatJet56.Core"]
        if use_flat56
        else ["Kepler.Nli.Tier1Diet.W64b5b.LpExtCore"]
    )
    extra_open = "open Kepler.Nli.Engines.FlatJet56\n" if use_flat56 else ""
    written_modules: list[str] = []

    trees = data["trees"]
    has_d1_alg_quad = any(d["kind"] == "d1AlgQuad" for t in trees for d in t["dags"])
    if has_d1_alg_quad:
        dag_mod = f"{tid}_D1Dag"
        dag_path = out_dir / f"{dag_mod}.lean"
        sha = write_checked(dag_path, d1_alg_quad_dag_body(), seed_sha, max_lines=2000)
        print(f"  wrote {dag_path.name}: {len(dag_path.read_text().splitlines())} lines (sha256={sha[:12]})")
        written_modules.append(dag_mod)
        base_imps = base_imps + [f"Kepler.Nli.Tier1Diet.W64b5b.Shards.{dag_mod}"]
    total_ev = sum(eval_count(t["tree"]) for t in trees)

    if total_ev <= max_shard_evals:
        # Emit all trees for this target in a single zero-Mathlib shard file!
        parts = [shard_header(base_imps, extra_open=extra_open)]
        for t in trees:
            t_prefix = f"{tid}_{t['name']}"
            dname = f"dags_{t_prefix}"
            box = [(parse_q(a), parse_q(b)) for a, b in t["box"]]
            sp = [(int(a), int(b)) for a, b in t["symPairs"]]
            parts.append(f"abbrev {dname} : List (Nat → List OxI.QR → List (OxI.NNode 6)) :=\n  {dags_list_expr(t['dags'])}\n")
            decls = emit_batched_sim_section(t_prefix, dname, box, sp, t["tree"], max_batch_evals=max_batch_evals, use_flat56=use_flat56)
            parts.append("\n\n".join(decls) + "\n\n")
        parts.append("end Kepler.Nli.Tier1Diet.W64b5b.Shards\n")
        out_path = out_dir / f"{tid}.lean"
        sha = write_checked(out_path, "".join(parts), seed_sha, max_lines=2000)
        nlines = len(out_path.read_text().splitlines())
        print(f"  wrote {out_path.name}: {nlines} lines, {total_ev} evals (sha256={sha[:12]})")
        written_modules.append(tid)
        return written_modules

    # Auto-shard large target: split any tree exceeding max_shard_evals into S0, S1, ... sub-shards!
    sub_idx = [0]
    sub_imports: list[str] = []
    root_parts: list[str] = []

    for t in trees:
        t_prefix = f"{tid}_{t['name']}"
        dname = f"dags_{t_prefix}"
        dags_expr_s = dags_list_expr(t["dags"])
        box = [(parse_q(a), parse_q(b)) for a, b in t["box"]]
        sp = [(int(a), int(b)) for a, b in t["symPairs"]]
        ev = eval_count(t["tree"])

        if ev <= max_shard_evals:
            # Emit this smaller companion tree (e.g. x4StarLb, d4Pin) in a dedicated sub-shard or directly in root!
            if ev <= inline_evals:
                root_parts.append(f"abbrev {dname} : List (Nat → List OxI.QR → List (OxI.NNode 6)) :=\n  {dags_expr_s}\n\n")
                decls = emit_batched_sim_section(t_prefix, dname, box, sp, t["tree"], max_batch_evals=max_batch_evals, use_flat56=use_flat56)
                root_parts.append("\n\n".join(decls) + "\n\n")
            else:
                smod = f"{tid}_S{sub_idx[0]}"
                sub_idx[0] += 1
                sub_imports.append(f"Kepler.Nli.Tier1Diet.W64b5b.Shards.{smod}")
                sbody = (
                    shard_header(base_imps, extra_open=extra_open)
                    + f"abbrev {dname} : List (Nat → List OxI.QR → List (OxI.NNode 6)) :=\n  {dags_expr_s}\n\n"
                    + "\n\n".join(emit_batched_sim_section(t_prefix, dname, box, sp, t["tree"], max_batch_evals=max_batch_evals, use_flat56=use_flat56))
                    + "\n\nend Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
                )
                sp_path = out_dir / f"{smod}.lean"
                sha = write_checked(sp_path, sbody, seed_sha, max_lines=2000)
                print(f"  wrote {sp_path.name}: {len(sp_path.read_text().splitlines())} lines, {ev} evals (sha256={sha[:12]})")
                written_modules.append(smod)
            continue

        # Split large tree at bisect / monoPin / simMonoPin / concaveSplit into sub-shards of <= max_shard_evals!
        root_decls: list[str] = []
        root_decls.append(f"abbrev {dname} : List (Nat → List OxI.QR → List (OxI.NNode 6)) :=\n  {dags_expr_s}")
        rcnt = [0]

        def rf() -> int:
            i = rcnt[0]
            rcnt[0] += 1
            return i

        def split_rec(cur_box: list[tuple[F, F]], cur_sp: list[tuple[int, int]], node: dict, is_root: bool):
            nev = eval_count(node)
            sp_s = sym_pairs_lit(cur_sp)
            k = node["k"]
            if nev <= max_shard_evals or k in ("k2t", "quad", "dualChol", "disj", "symPrune"):
                si = sub_idx[0]
                sub_idx[0] += 1
                smod = f"{tid}_S{si}"
                sub_pref = f"{t_prefix}_S{si}"
                sub_dname = f"dags_{sub_pref}"
                sub_imports.append(f"Kepler.Nli.Tier1Diet.W64b5b.Shards.{smod}")
                sbody = (
                    shard_header(base_imps, extra_open=extra_open)
                    + f"abbrev {sub_dname} : List (Nat → List OxI.QR → List (OxI.NNode 6)) :=\n  {dags_expr_s}\n\n"
                    + "\n\n".join(emit_batched_sim_section(sub_pref, sub_dname, cur_box, cur_sp, node, max_batch_evals=max_batch_evals, use_flat56=use_flat56))
                    + "\n\nend Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
                )
                sp_path = out_dir / f"{smod}.lean"
                sha = write_checked(sp_path, sbody, seed_sha, max_lines=2000)
                print(f"  wrote {sp_path.name}: {len(sp_path.read_text().splitlines())} lines, {nev} evals (sha256={sha[:12]})")
                written_modules.append(smod)
                return f"box_{sub_pref}", f"tree_{sub_pref}", f"cert_{sub_pref}"

            if k == "bisect":
                dim = node["dim"]
                cut = parse_q(node["cut"])
                bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
                bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
                xL, tL, hL = split_rec(bL, cur_sp, node["l"], False)
                xR, tR, hR = split_rec(bR, cur_sp, node["r"], False)
                i = rf()
                xname = f"box_{t_prefix}" if is_root else f"{t_prefix}_rx{i}"
                tname = f"tree_{t_prefix}" if is_root else f"{t_prefix}_rt{i}"
                hname = f"cert_{t_prefix}" if is_root else f"{t_prefix}_rh{i}"
                vis = "" if is_root else "private "
                root_decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
                root_decls.append(f"{vis}noncomputable def {tname} : SimTreeL2Plus := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
                root_decls.append(
                    f"{vis}theorem {hname} : {chk_fn} {dname} none {sp_s} {xname} {tname} = true :=\n"
                    f"  {chk_pfx}_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
                )
                return xname, tname, hname

            if k == "monoPin":
                dim = node["dim"]
                to_hi = bool(node["hi"])
                bC = list(cur_box)
                bC[dim] = (cur_box[dim][1], cur_box[dim][1]) if to_hi else (cur_box[dim][0], cur_box[dim][0])
                nsp = filter_sym_pairs(cur_sp, dim, to_hi)
                xC, tC, hC = split_rec(bC, nsp, node["ch"], False)
                i = rf()
                xname = f"box_{t_prefix}" if is_root else f"{t_prefix}_rx{i}"
                tname = f"tree_{t_prefix}" if is_root else f"{t_prefix}_rt{i}"
                hname = f"cert_{t_prefix}" if is_root else f"{t_prefix}_rh{i}"
                vis = "" if is_root else "private "
                root_decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
                root_decls.append(
                    f"{vis}noncomputable def {tname} : SimTreeL2Plus := "
                    f".monoPin {dim} {bool_lit(to_hi)} {node['t']} {qr_list_lit(node.get('s', []))} {tC}"
                )
                root_decls.append(
                    f"{vis}theorem {hname} : {chk_fn} {dname} none {sp_s} {xname} {tname} = true :=\n"
                    f"  {chk_pfx}_monoPin_eq {xC} (by decide +kernel) {hC}"
                )
                return xname, tname, hname

            if k == "simMonoPin":
                dim = node["dim"]
                to_hi = node["side"] == "hi"
                bC = list(cur_box)
                bC[dim] = (cur_box[dim][1], cur_box[dim][1]) if to_hi else (cur_box[dim][0], cur_box[dim][0])
                nsp = filter_sym_pairs(cur_sp, dim, to_hi)
                xC, tC, hC = split_rec(bC, nsp, node["child"], False)
                i = rf()
                xname = f"box_{t_prefix}" if is_root else f"{t_prefix}_rx{i}"
                tname = f"tree_{t_prefix}" if is_root else f"{t_prefix}_rt{i}"
                hname = f"cert_{t_prefix}" if is_root else f"{t_prefix}_rh{i}"
                vis = "" if is_root else "private "
                tags_s = "[" + ", ".join(str(int(t)) for t in node["tags"]) + "]"
                sq_s = "[" + ", ".join(qr_list_lit(sq) for sq in node["sqrts"]) + "]"
                root_decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
                root_decls.append(
                    f"{vis}noncomputable def {tname} : SimTreeL2Plus := "
                    f".simMonoPin {dim} {bool_lit(to_hi)} {tags_s} {sq_s} {tC}"
                )
                root_decls.append(
                    f"{vis}theorem {hname} : {chk_fn} {dname} none {sp_s} {xname} {tname} = true :=\n"
                    f"  {chk_pfx}_simMonoPin_eq {xC} (by decide +kernel) {hC}"
                )
                return xname, tname, hname

            if k == "concaveSplit":
                dim = node["dim"]
                bLo = list(cur_box); bLo[dim] = (cur_box[dim][0], cur_box[dim][0])
                bHi = list(cur_box); bHi[dim] = (cur_box[dim][1], cur_box[dim][1])
                nspLo = filter_sym_pairs(cur_sp, dim, False)
                nspHi = filter_sym_pairs(cur_sp, dim, True)
                xLo, tLo, hLo = split_rec(bLo, nspLo, node["lo"], False)
                xHi, tHi, hHi = split_rec(bHi, nspHi, node["hi"], False)
                i = rf()
                xname = f"box_{t_prefix}" if is_root else f"{t_prefix}_rx{i}"
                tname = f"tree_{t_prefix}" if is_root else f"{t_prefix}_rt{i}"
                hname = f"cert_{t_prefix}" if is_root else f"{t_prefix}_rh{i}"
                vis = "" if is_root else "private "
                root_decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
                root_decls.append(
                    f"{vis}noncomputable def {tname} : SimTreeL2Plus := "
                    f".concaveSplit {dim} {node['t']} {qr_list_lit(node.get('s', []))} {tLo} {tHi}"
                )
                root_decls.append(
                    f"{vis}theorem {hname} : {chk_fn} {dname} none {sp_s} {xname} {tname} = true :=\n"
                    f"  {chk_pfx}_concaveSplit_eq {xLo} {xHi} (by decide +kernel) {hLo} {hHi}"
                )
                return xname, tname, hname

            raise ValueError(f"Unknown node kind: {k}")

        split_rec(box, sp, t["tree"], True)
        root_parts.append("\n\n".join(root_decls) + "\n\n")

    root_body = (
        shard_header(base_imps + sub_imports, extra_open=extra_open)
        + "".join(root_parts)
        + "end Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
    )
    out_path = out_dir / f"{tid}.lean"
    sha = write_checked(out_path, root_body, seed_sha, max_lines=2000)
    print(f"  wrote {out_path.name} (root aggregator, {len(sub_imports)} sub-shards): {len(out_path.read_text().splitlines())} lines (sha256={sha[:12]})")
    written_modules.append(tid)
    return written_modules


# Exact per-target sharding/batching defaults matching `manifest_tier1_w64b5b.sha256`
TARGET_SHARD_DEFAULTS: dict[str, tuple[int, int, int]] = {
    "w5b_2608321088x": (70, 15, 30),
    "w5b_3508342905": (220, 6, 100),
}
DEFAULT_SHARD_PARAMS: tuple[int, int, int] = (65, 6, 30)


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit Waves W4b & W5b zero-Mathlib Lean 4 shards.")
    ap.add_argument("--seeds-dir", type=Path, default=SCRIPT_DIR / "seeds")
    ap.add_argument("--out-dir", type=Path, default=REPO_ROOT / "lean/Kepler/Nli/Tier1Diet/W64b5b/Shards")
    ap.add_argument("--max-shard-evals", type=int, default=None)
    ap.add_argument("--max-batch-evals", type=int, default=None)
    ap.add_argument("--inline-evals", type=int, default=None)
    ap.add_argument("--targets", nargs="*", default=None, help="Subset of seed basenames (default: all 13)")
    args = ap.parse_args()

    targets = args.targets if args.targets else SEED_ORDER
    all_mods: list[str] = []
    for name in targets:
        sp = args.seeds_dir / f"{name}.json"
        if not sp.is_file():
            raise FileNotFoundError(f"Missing seed file: {sp}")
        d_mse, d_mbe, d_inl = TARGET_SHARD_DEFAULTS.get(name, DEFAULT_SHARD_PARAMS)
        mse = args.max_shard_evals if args.max_shard_evals is not None else d_mse
        mbe = args.max_batch_evals if args.max_batch_evals is not None else d_mbe
        inl = args.inline_evals if args.inline_evals is not None else d_inl
        print(f"=== Emitting {name} ===")
        mods = emit_target(sp, args.out_dir, mse, mbe, inline_evals=inl)
        all_mods.extend(mods)
    print(f"\nDone: emitted {len(all_mods)} zero-Mathlib shard modules for {len(targets)} targets.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
