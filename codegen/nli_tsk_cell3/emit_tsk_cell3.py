#!/usr/bin/env python3
"""Zero-Mathlib certificate emitter for `Kepler.Nli.TskCell3.Shards.*`.

Reads the compact verified JSON seeds:
  - `codegen/nli_tsk_cell3/seeds/cell3_trees.json` (`wt0sqrt8` 10L + `wt2A_{11,10,01,00}` 27L)
  - `codegen/nli_tsk_cell3/seeds/xll_wkg_trees.json` (`qpade_6d` 327L + `xll_2d` 143L + `wkg_2d` 208L)

Emits zero-Mathlib `by decide +kernel` shards (each <= 75 leaves, `forbid_heavy_imports=True`)
under `lean/Kepler/Nli/TskCell3/Shards/` and writes `codegen/nli_tsk_cell3/manifest_tsk_cell3.sha256`.
"""

from __future__ import annotations

import hashlib
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from codegen.lib.emit import make_header, write_lean_file, write_manifest  # noqa: E402
from codegen.nli_rest_compact.emit_rest_all36 import (  # noqa: E402
    ARITH_FLAT56,
    choose_gamma4_sig,
)

SEEDS_DIR = ROOT / "codegen/nli_tsk_cell3/seeds"
OUT_DIR = ROOT / "lean/Kepler/Nli/TskCell3/Shards"
MANIFEST_PATH = ROOT / "codegen/nli_tsk_cell3/manifest_tsk_cell3.sha256"
GEN_NAME = "codegen/nli_tsk_cell3/emit_tsk_cell3.py"
MAX_SHARD_LEAVES = 72
MAX_DECIDE_LEAVES_QPADE = 5
MAX_DECIDE_LEAVES_G4 = 8


def f_of(pair: list[int]) -> F:
    return F(int(pair[0]), int(pair[1]))


def qr_lit(q: F) -> str:
    return f"⟨{q.numerator}, {q.denominator - 1}⟩"


def box_lit(lo: list[F], hi: list[F]) -> str:
    los = " ".join(qr_lit(q) for q in lo)
    his = " ".join(qr_lit(q) for q in hi)
    return f"⟨vec6 {los}, vec6 {his}⟩"


def sqrt_list_lit(sqrts: list[F]) -> str:
    if not sqrts:
        return "[]"
    return "[" + ", ".join(qr_lit(q) for q in sqrts) + "]"


def count_leaves(node: dict) -> int:
    k = node["k"]
    if k in ("k2t", "quad", "ord", "symPrune"):
        return 1
    if k == "bisect":
        return count_leaves(node["l"]) + count_leaves(node["r"])
    if k == "monoPin":
        return 1 + count_leaves(node["c"])
    if k == "concaveSplit":
        return 1 + count_leaves(node["l"]) + count_leaves(node["r"])
    raise ValueError(f"Unknown node kind: {k}")


def format_matan_tree(node: dict, indent: int = 2) -> str:
    pad = " " * indent
    k = node["k"]
    if k == "k2t":
        return f"{pad}.k2t"
    if k == "symPrune":
        return f"{pad}(.symPrune {node['a']} {node['b']})"
    if k == "bisect":
        cut = f_of(node["cut"])
        ls = format_matan_tree(node["l"], indent + 2)
        rs = format_matan_tree(node["r"], indent + 2)
        return f"{pad}(.bisect {node['dim']} {qr_lit(cut)}\n{ls}\n{rs})"
    raise ValueError(f"Unknown MatanTree kind: {k}")


def emit_cell3_certs(seed_path: Path, input_sha: str) -> str:
    items = json.loads(seed_path.read_text(encoding="utf-8"))
    lines = [
        make_header(GEN_NAME, input_sha, "Cell3 wt0sqrt8 (10L) + wt2A (27L) MatanCore certs (1-leaf micro-batched)").rstrip(),
        "import Kepler.Nli.TskCell3.Cell3Core",
        "",
        "namespace Kepler.Nli.TskCell3.Shards",
        "",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (CBox6 vec6)",
        "open Kepler.Nli.Engines.LpCompact (cbox_ext)",
        "open Kepler.Nli.Tier1Diet.W64b5b (MatanTree checkMatanTree checkMatanTree_bisect_eq)",
        "open Kepler.Nli.TskCell3 (mkWt2ADivSqrtDeltaNodes)",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000",
        "",
    ]
    for it in items:
        nm = it["name"]
        m4 = "true" if it["m4"] else "false"
        m5 = "true" if it["m5"] else "false"
        sub016 = "true" if it["sub016"] else "false"
        sym_pairs = "[(⟨4, by decide⟩, ⟨5, by decide⟩)]" if it["sym45"] else "[]"
        lo = [F(1), F(1), F(1)] + [f_of(p) for p in it["lo"]]
        hi = [F(1), F(1), F(1)] + [f_of(p) for p in it["hi"]]
        dag_s = f"(mkWt2ADivSqrtDeltaNodes {m4} {m5} {sub016})"
        lines.append(f"noncomputable def box_{nm} : CBox6 :=")
        lines.append(f"  {box_lit(lo, hi)}")
        lines.append(f"noncomputable def tree_{nm} : MatanTree :=")
        lines.append(format_matan_tree(it["tree"], indent=2))

        leaf_ctr = [0]

        def emit_matan_rec(nd: dict, nlo: list[F], nhi: list[F]) -> str:
            k = nd["k"]
            if k in ("k2t", "symPrune"):
                li = leaf_ctr[0]
                leaf_ctr[0] += 1
                leaf_tree = ".k2t" if k == "k2t" else f"(.symPrune {nd['a']} {nd['b']})"
                lines.append(
                    f"private theorem ok_{nm}_L{li:02d} : checkMatanTree {dag_s} "
                    f"{sym_pairs} {box_lit(nlo, nhi)} {leaf_tree} = true := by"
                )
                lines.append("  decide +kernel")
                return f"ok_{nm}_L{li:02d}"
            if k == "bisect":
                d = int(nd["dim"])
                cut = f_of(nd["cut"])
                loL, hiL = list(nlo), list(nhi)
                hiL[d] = cut
                loR, hiR = list(nlo), list(nhi)
                loR[d] = cut
                pL = emit_matan_rec(nd["l"], loL, hiL)
                pR = emit_matan_rec(nd["r"], loR, hiR)
                return (
                    f"(checkMatanTree_bisect_eq (cur := {box_lit(nlo, nhi)}) "
                    f"(dim := {d}) (cut := {qr_lit(cut)}) "
                    f"{box_lit(loL, hiL)} {box_lit(loR, hiR)} "
                    f"(by decide +kernel) {pL} {pR})"
                )
            raise ValueError(f"Unknown MatanTree kind: {k}")

        proof_e = emit_matan_rec(it["tree"], lo, hi)
        lines.append(
            f"theorem ok_{nm} : checkMatanTree {dag_s} "
            f"{sym_pairs} box_{nm} tree_{nm} = true :="
        )
        lines.append(f"  {proof_e}")
        lines.append("")
    lines.append("end Kepler.Nli.TskCell3.Shards")
    lines.append("")
    rel = "lean/Kepler/Nli/TskCell3/Shards/Cell3Certs.lean"
    write_lean_file(ROOT / rel, "\n".join(lines), forbid_heavy_imports=True)
    return rel


def annotate_boxes(node: dict, lo: list[F], hi: list[F]) -> dict:
    k = node["k"]
    out = dict(node)
    out["box"] = (list(lo), list(hi))
    if k == "bisect":
        d = int(node["d"])
        cut = f_of(node["cut"])
        loL, hiL = list(lo), list(hi)
        hiL[d] = cut
        loR, hiR = list(lo), list(hi)
        loR[d] = cut
        out["l"] = annotate_boxes(node["l"], loL, hiL)
        out["r"] = annotate_boxes(node["r"], loR, hiR)
    elif k == "monoPin":
        d = int(node["d"])
        nlo, nhi = list(lo), list(hi)
        if node["hi"]:
            nlo[d] = hi[d]
        else:
            nhi[d] = lo[d]
        out["c"] = annotate_boxes(node["c"], nlo, nhi)
    elif k == "concaveSplit":
        d = int(node["d"])
        loA, hiA = list(lo), list(hi)
        hiA[d] = lo[d]
        loB, hiB = list(lo), list(hi)
        loB[d] = hi[d]
        out["l"] = annotate_boxes(node["l"], loA, hiA)
        out["r"] = annotate_boxes(node["r"], loB, hiB)
    return out


def split_for_shards(node: dict, max_leaves: int) -> tuple[dict, list[dict]]:
    shards: list[dict] = []

    def rec(n: dict) -> dict:
        if count_leaves(n) <= max_leaves or n["k"] in ("k2t", "quad", "ord"):
            idx = len(shards)
            shards.append(n)
            return {"k": "ref", "idx": idx, "box": n["box"]}
        k = n["k"]
        if k == "bisect":
            return {
                "k": "bisect",
                "d": n["d"],
                "cut": n["cut"],
                "box": n["box"],
                "l": rec(n["l"]),
                "r": rec(n["r"]),
            }
        if k == "monoPin":
            return {
                "k": "monoPin",
                "d": n["d"],
                "hi": n["hi"],
                "t": n["t"],
                "box": n["box"],
                "c": rec(n["c"]),
            }
        if k == "concaveSplit":
            return {
                "k": "concaveSplit",
                "d": n["d"],
                "t": n["t"],
                "box": n["box"],
                "l": rec(n["l"]),
                "r": rec(n["r"]),
            }
        raise ValueError(f"Unknown kind: {k}")

    disp = rec(node)
    return disp, shards


def step_tags_sqrts(kind: str, lo: list[F], hi: list[F]) -> tuple[int, list[F]]:
    if kind == "qpade":
        return 0, []
    if kind == "g4":
        return choose_gamma4_sig(lo, hi), ARITH_FLAT56.compute_sqrt4("delta6", lo, hi)
    raise ValueError(f"Unknown kind: {kind}")


def format_rest_tree(node: dict, kind: str, indent: int = 2) -> str:
    pad = " " * indent
    k = node["k"]
    lo, hi = node["box"]
    if k in ("k2t", "quad"):
        tags, sqrts = step_tags_sqrts(kind, lo, hi)
        return f"{pad}(.{k} {tags} {sqrt_list_lit(sqrts)})"
    if k == "ord":
        return f"{pad}(.ord {node['a']} {node['b']})"
    if k == "bisect":
        cut = f_of(node["cut"])
        ls = format_rest_tree(node["l"], kind, indent + 2)
        rs = format_rest_tree(node["r"], kind, indent + 2)
        return f"{pad}(.bisect {node['d']} {qr_lit(cut)}\n{ls}\n{rs})"
    if k == "monoPin":
        tags, sqrts = step_tags_sqrts(kind, lo, hi)
        th = "true" if node["hi"] else "false"
        cs = format_rest_tree(node["c"], kind, indent + 2)
        return f"{pad}(.monoPin {node['d']} {th} {tags} {sqrt_list_lit(sqrts)}\n{cs})"
    if k == "concaveSplit":
        tags, sqrts = step_tags_sqrts(kind, lo, hi)
        ls = format_rest_tree(node["l"], kind, indent + 2)
        rs = format_rest_tree(node["r"], kind, indent + 2)
        return f"{pad}(.concaveSplit {node['d']} {tags} {sqrt_list_lit(sqrts)}\n{ls}\n{rs})"
    raise ValueError(f"Unknown RestTree kind: {k}")


def emit_rest_family(
    item: dict,
    mod_prefix: str,
    umb_name: str,
    input_sha: str,
) -> list[str]:
    kind = item["kind"]
    lo = [f_of(p) for p in item["lo"]]
    hi = [f_of(p) for p in item["hi"]]
    ords = item["ords"]
    ords_s = "[" + ", ".join(f"(⟨{a}, by decide⟩, ⟨{b}, by decide⟩)" for a, b in ords) + "]"
    dag_expr = "mkQPadeCFNodes" if kind == "qpade" else "mkRestGamma4Nodes cfgXll"
    ann = annotate_boxes(item["tree"], lo, hi)
    disp, shards = split_for_shards(ann, MAX_SHARD_LEAVES)

    max_decide = MAX_DECIDE_LEAVES_QPADE if kind == "qpade" else MAX_DECIDE_LEAVES_G4
    emitted: list[str] = []
    shard_mods: list[str] = []
    for idx, sh in enumerate(shards):
        sh_mod = f"{mod_prefix}S{idx:02d}"
        shard_mods.append(sh_mod)
        slo, shi = sh["box"]
        nleaves = count_leaves(sh)
        if nleaves <= max_decide:
            lines = [
                make_header(GEN_NAME, input_sha, f"{item['name']} shard {idx} ({nleaves} leaves)").rstrip(),
                "import Kepler.Nli.TskCell3.WkgXllCore",
                "",
                "namespace Kepler.Nli.TskCell3.Shards",
                "",
                "open OxI",
                "open Kepler.Nli.Engines.OxCompact (CBox6 vec6)",
                "open Kepler.Nli.Engines.RestCompact (RestTree mkRestGamma4Nodes checkRestTreeFlat56)",
                "open Kepler.Nli.TskCell3 (cfgXll mkQPadeCFNodes)",
                "",
                "set_option autoImplicit false",
                "set_option maxRecDepth 200000",
                "set_option maxHeartbeats 8000000",
                "",
                f"noncomputable def box_{sh_mod} : CBox6 :=",
                f"  {box_lit(slo, shi)}",
                f"noncomputable def tree_{sh_mod} : RestTree :=",
                format_rest_tree(sh, kind, indent=2),
                f"theorem ok_{sh_mod} : checkRestTreeFlat56 [{dag_expr}] [] {ords_s} .id box_{sh_mod} tree_{sh_mod} = true := by",
                "  decide +kernel",
                "",
                "end Kepler.Nli.TskCell3.Shards",
                "",
            ]
        else:
            sub_disp, sub_chunks = split_for_shards(sh, max_decide)
            lines = [
                make_header(
                    GEN_NAME,
                    input_sha,
                    f"{item['name']} shard {idx} ({nleaves} leaves, {len(sub_chunks)} micro-batches <= {max_decide}L)",
                ).rstrip(),
                "import Kepler.Nli.TskCell3.WkgXllCore",
                "",
                "namespace Kepler.Nli.TskCell3.Shards",
                "",
                "open OxI",
                "open Kepler.Nli.Engines.OxCompact (CBox6 vec6)",
                "open Kepler.Nli.Engines.RestCompact (RestTree mkRestGamma4Nodes checkRestTreeFlat56",
                "  checkRestTreeFlat56_bisect_eq checkRestTreeFlat56_monoPin_eq checkRestTreeFlat56_concaveSplit_eq)",
                "open Kepler.Nli.TskCell3 (cfgXll mkQPadeCFNodes)",
                "",
                "set_option autoImplicit false",
                "set_option maxRecDepth 200000",
                "set_option maxHeartbeats 8000000",
                "",
            ]
            for cidx, ch in enumerate(sub_chunks):
                clo, chi = ch["box"]
                c_tag = f"{sh_mod}_c{cidx:02d}"
                lines.extend([
                    f"noncomputable def box_{c_tag} : CBox6 :=",
                    f"  {box_lit(clo, chi)}",
                    f"noncomputable def tree_{c_tag} : RestTree :=",
                    format_rest_tree(ch, kind, indent=2),
                    f"private theorem ok_{c_tag} : checkRestTreeFlat56 [{dag_expr}] [] {ords_s} .id box_{c_tag} tree_{c_tag} = true := by",
                    "  decide +kernel",
                    "",
                ])
            sctr = [0]

            def emit_sub_disp(n: dict) -> tuple[str, str, str]:
                if n["k"] == "ref":
                    c_tag = f"{sh_mod}_c{n['idx']:02d}"
                    return f"box_{c_tag}", f"tree_{c_tag}", f"ok_{c_tag}"
                cid = sctr[0]
                sctr[0] += 1
                b_nm = f"box_{sh_mod}_n{cid}"
                t_nm = f"tree_{sh_mod}_n{cid}"
                h_nm = f"ok_{sh_mod}_n{cid}"
                nlo, nhi = n["box"]
                lines.append(f"noncomputable def {b_nm} : CBox6 := {box_lit(nlo, nhi)}")
                k = n["k"]
                if k == "bisect":
                    cut = f_of(n["cut"])
                    bL, tL, hL = emit_sub_disp(n["l"])
                    bR, tR, hR = emit_sub_disp(n["r"])
                    lines.append(f"noncomputable def {t_nm} : RestTree := .bisect {n['d']} {qr_lit(cut)} {tL} {tR}")
                    lines.append(
                        f"private theorem {h_nm} : checkRestTreeFlat56 [{dag_expr}] [] {ords_s} .id {b_nm} {t_nm} = true :=\n"
                        f"  checkRestTreeFlat56_bisect_eq {bL} {bR} (by decide +kernel) {hL} {hR}"
                    )
                    return b_nm, t_nm, h_nm
                if k == "monoPin":
                    tags, sqrts = step_tags_sqrts(kind, nlo, nhi)
                    th = "true" if n["hi"] else "false"
                    bC, tC, hC = emit_sub_disp(n["c"])
                    lines.append(
                        f"noncomputable def {t_nm} : RestTree := .monoPin {n['d']} {th} {tags} {sqrt_list_lit(sqrts)} {tC}"
                    )
                    lines.append(
                        f"private theorem {h_nm} : checkRestTreeFlat56 [{dag_expr}] [] {ords_s} .id {b_nm} {t_nm} = true :=\n"
                        f"  checkRestTreeFlat56_monoPin_eq {bC} (by decide +kernel) {hC}"
                    )
                    return b_nm, t_nm, h_nm
                if k == "concaveSplit":
                    tags, sqrts = step_tags_sqrts(kind, nlo, nhi)
                    bL, tL, hL = emit_sub_disp(n["l"])
                    bR, tR, hR = emit_sub_disp(n["r"])
                    lines.append(
                        f"noncomputable def {t_nm} : RestTree := .concaveSplit {n['d']} {tags} {sqrt_list_lit(sqrts)} {tL} {tR}"
                    )
                    lines.append(
                        f"private theorem {h_nm} : checkRestTreeFlat56 [{dag_expr}] [] {ords_s} .id {b_nm} {t_nm} = true :=\n"
                        f"  checkRestTreeFlat56_concaveSplit_eq {bL} {bR} (by decide +kernel) {hL} {hR}"
                    )
                    return b_nm, t_nm, h_nm
                raise ValueError(f"Unknown sub_disp kind: {k}")

            sb_top, st_top, sh_top = emit_sub_disp(sub_disp)
            lines.extend([
                f"noncomputable def box_{sh_mod} : CBox6 := {sb_top}",
                f"noncomputable def tree_{sh_mod} : RestTree := {st_top}",
                f"theorem ok_{sh_mod} : checkRestTreeFlat56 [{dag_expr}] [] {ords_s} .id box_{sh_mod} tree_{sh_mod} = true :=",
                f"  {sh_top}",
                "",
                "end Kepler.Nli.TskCell3.Shards",
                "",
            ])
        rel = f"lean/Kepler/Nli/TskCell3/Shards/{sh_mod}.lean"
        write_lean_file(ROOT / rel, "\n".join(lines), forbid_heavy_imports=True)
        emitted.append(rel)

    # Umbrella module composing shards via zero-Mathlib Flat56Core composition lemmas
    ulines = [
        make_header(GEN_NAME, input_sha, f"{item['name']} umbrella ({len(shards)} shards)").rstrip(),
        "import Kepler.Nli.TskCell3.WkgXllCore",
    ]
    for sh_mod in shard_mods:
        ulines.append(f"import Kepler.Nli.TskCell3.Shards.{sh_mod}")
    ulines.extend([
        "",
        "namespace Kepler.Nli.TskCell3.Shards",
        "",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (CBox6 vec6)",
        "open Kepler.Nli.Engines.RestCompact (RestTree mkRestGamma4Nodes checkRestTreeFlat56",
        "  checkRestTreeFlat56_bisect_eq checkRestTreeFlat56_monoPin_eq checkRestTreeFlat56_concaveSplit_eq)",
        "open Kepler.Nli.TskCell3 (cfgXll mkQPadeCFNodes)",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 8000000",
        "",
    ])

    ctr = [0]

    def emit_disp(n: dict) -> tuple[str, str, str]:
        if n["k"] == "ref":
            sh_mod = shard_mods[n["idx"]]
            return f"box_{sh_mod}", f"tree_{sh_mod}", f"ok_{sh_mod}"
        cid = ctr[0]
        ctr[0] += 1
        b_nm = f"box_{umb_name}_n{cid}"
        t_nm = f"tree_{umb_name}_n{cid}"
        h_nm = f"ok_{umb_name}_n{cid}"
        nlo, nhi = n["box"]
        ulines.append(f"noncomputable def {b_nm} : CBox6 := {box_lit(nlo, nhi)}")
        k = n["k"]
        if k == "bisect":
            cut = f_of(n["cut"])
            bL, tL, hL = emit_disp(n["l"])
            bR, tR, hR = emit_disp(n["r"])
            ulines.append(f"noncomputable def {t_nm} : RestTree := .bisect {n['d']} {qr_lit(cut)} {tL} {tR}")
            ulines.append(
                f"theorem {h_nm} : checkRestTreeFlat56 [{dag_expr}] [] {ords_s} .id {b_nm} {t_nm} = true :=\n"
                f"  checkRestTreeFlat56_bisect_eq {bL} {bR} (by decide +kernel) {hL} {hR}"
            )
            return b_nm, t_nm, h_nm
        if k == "monoPin":
            tags, sqrts = step_tags_sqrts(kind, nlo, nhi)
            th = "true" if n["hi"] else "false"
            bC, tC, hC = emit_disp(n["c"])
            ulines.append(
                f"noncomputable def {t_nm} : RestTree := .monoPin {n['d']} {th} {tags} {sqrt_list_lit(sqrts)} {tC}"
            )
            ulines.append(
                f"theorem {h_nm} : checkRestTreeFlat56 [{dag_expr}] [] {ords_s} .id {b_nm} {t_nm} = true :=\n"
                f"  checkRestTreeFlat56_monoPin_eq {bC} (by decide +kernel) {hC}"
            )
            return b_nm, t_nm, h_nm
        if k == "concaveSplit":
            tags, sqrts = step_tags_sqrts(kind, nlo, nhi)
            bL, tL, hL = emit_disp(n["l"])
            bR, tR, hR = emit_disp(n["r"])
            ulines.append(
                f"noncomputable def {t_nm} : RestTree := .concaveSplit {n['d']} {tags} {sqrt_list_lit(sqrts)} {tL} {tR}"
            )
            ulines.append(
                f"theorem {h_nm} : checkRestTreeFlat56 [{dag_expr}] [] {ords_s} .id {b_nm} {t_nm} = true :=\n"
                f"  checkRestTreeFlat56_concaveSplit_eq {bL} {bR} (by decide +kernel) {hL} {hR}"
            )
            return b_nm, t_nm, h_nm
        raise ValueError(f"Unknown disp kind: {k}")

    b_top, t_top, h_top = emit_disp(disp)
    ulines.extend([
        f"noncomputable def box_{umb_name} : CBox6 := {b_top}",
        f"noncomputable def tree_{umb_name} : RestTree := {t_top}",
        f"theorem ok_{umb_name} : checkRestTreeFlat56 [{dag_expr}] [] {ords_s} .id box_{umb_name} tree_{umb_name} = true :=",
        f"  {h_top}",
        "",
        "end Kepler.Nli.TskCell3.Shards",
        "",
    ])
    rel = f"lean/Kepler/Nli/TskCell3/Shards/{umb_name}.lean"
    write_lean_file(ROOT / rel, "\n".join(ulines), forbid_heavy_imports=True)
    emitted.append(rel)
    return emitted


def main() -> None:
    s_cell3 = SEEDS_DIR / "cell3_trees.json"
    s_xll = SEEDS_DIR / "xll_wkg_trees.json"
    h = hashlib.sha256()
    h.update(s_cell3.read_bytes())
    h.update(s_xll.read_bytes())
    input_sha = h.hexdigest()

    emitted: list[str] = []
    emitted.append(emit_cell3_certs(s_cell3, input_sha))

    xll_items = json.loads(s_xll.read_text(encoding="utf-8"))
    by_name = {it["name"]: it for it in xll_items}
    emitted.extend(emit_rest_family(by_name["qpade_6d"], "QPade", "QPadeAll", input_sha))
    emitted.extend(emit_rest_family(by_name["xll_2d"], "Xll2D", "Xll2DAll", input_sha))
    emitted.extend(emit_rest_family(by_name["wkg_2d"], "Wkg2D", "Wkg2DAll", input_sha))

    n = write_manifest(MANIFEST_PATH, emitted, ROOT)
    tot_lines = sum((ROOT / r).read_text(encoding="utf-8").count("\n") for r in emitted)
    print(f"Emitted {n} shards ({tot_lines} lines total) -> {MANIFEST_PATH.relative_to(ROOT)}")
    for r in emitted:
        lc = (ROOT / r).read_text(encoding="utf-8").count("\n")
        print(f"  {r} ({lc} L)")


if __name__ == "__main__":
    main()
