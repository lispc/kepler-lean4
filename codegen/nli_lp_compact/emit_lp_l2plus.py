#!/usr/bin/env python3
"""Zero-Mathlib L2+ Compact LP Certificate Emitter (`codegen/nli_lp_compact/emit_lp_l2plus.py`).

Directly ingests bit-exact L2+ JSON certificate files (`certs_json/*.json`, schema
`lp-compact-l2plus-v1`) and emits strictly zero-Mathlib Lean 4 certificate shards
importing ONLY `Kepler.Nli.Engines.LpCompact.CoreL2Plus` (zero Mathlib, zero SphereKit;
enforced by `codegen/lib/emit.py`'s `forbid_heavy_imports=True` static guard).

Supports:
- ALL 12 parametric LP DAG builders (`mkCleanDerivNodes`, `mkDirtyDerivNodes`,
  `mkEulerTaumNodes`, `mkCosElimNodes`, `mkRhazimCosNodes`, `mkSolTanNodes`,
  `mkMOnlyNodes`, `mkMuNodes`, `mkUy2Nodes`, `mkCleanDerivLinNodes`,
  `mkPureConcNodes`, `mkSimplexConcNodes`).
- ALL 9 `LpTreeL2Plus` node kinds (`k2t`, `quad`, `dualChol`, `disj`, `bisect`,
  `monoPin`, `concaveSplit`, `symPrune`, `guardPrune`), WLOG `sym_pairs`, and
  optional affine `guard`.
- Automatic sharding (`--max-evals`, default 350) + micro-batching (`--max-batch-evals`,
  default 8) with materialized `CBox6` boxes (`< 600 MB` peak RSS per `lean` process).
- All emitted definitions use `noncomputable def` + 3-line provenance header.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import tarfile
import tempfile
from fractions import Fraction as F
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
DEFAULT_SEEDS_TAR = SCRIPT_DIR / "seeds" / "lp_certs_json_all80.tar.gz"
sys.path.insert(0, str(REPO_ROOT))

from codegen.lib import emit  # noqa: E402

GENERATOR_ID = "codegen/nli_lp_compact/emit_lp_l2plus.py"
CORE_L2PLUS_IMPORT = "Kepler.Nli.Engines.LpCompact.CoreL2Plus"
CORE_FLAT56_IMPORT = "Kepler.Nli.Engines.LpCompact.FlatCore"
SCALE_SQRT = 10**12

RETIRED_TIER3_IDS = frozenset({
    "9185711902", "1248932983", "1836408787", "2923748598", "3425739813",
    "4222324842", "8384511215", "4002562507", "3139693500", "4041673283",
    "6619134733", "7743522046", "5298513205", "3566713650", "7718591733",
    "9756015945", "7726998381", "7931207804", "2763799127",
})


# =========================================================================
# Rational & Lean Literal Formatting Helpers
# =========================================================================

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


def sym_pairs_lit(sp: list[tuple[int, int]]) -> str:
    if not sp:
        return "[]"
    return "[" + ", ".join(f"({a}, {b})" for a, b in sp) + "]"


def bool_lit(v: bool) -> str:
    return "true" if v else "false"


def guard_lit(guard: dict | None) -> str:
    if guard is None:
        return "none"
    c0 = qr_lit(parse_q(guard["c0"]))
    cy = vec6_lit([parse_q(x) for x in guard["cy"]])
    return f"some ⟨{c0}, {cy}⟩"


def safe_ident(s: str) -> str:
    out = re.sub(r"[^A-Za-z0-9_]", "_", s)
    if not out or out[0].isdigit():
        out = "d_" + out
    return out


# =========================================================================
# DAG Spec -> Lean Adapter Expression (All 12 Builders)
# =========================================================================

def emit_dag_adapter_decls(prefix: str, dags: list[dict]) -> tuple[list[str], str]:
    """Emit `noncomputable def` bindings for a stage's DAG list and return `(decls, list_expr)`."""
    decls: list[str] = []
    names: list[str] = []
    for idx, spec in enumerate(dags):
        b = spec["builder"]
        p = spec["params"]
        nm = f"{prefix}_dag{idx}"
        names.append(nm)
        if b == "mkCleanDerivNodes":
            expr = f"mkCleanDerivAdapter {p['slot']} {bool_lit(p['negate'])} {qr_lit(parse_q(p['aDih']))}"
        elif b == "mkDirtyDerivNodes":
            expr = f"mkDirtyDerivAdapter {p['kDirty']} {bool_lit(p['negate'])} {qr_lit(parse_q(p['aDih']))}"
        elif b == "mkEulerTaumNodes":
            cy = vec6_lit([parse_q(x) for x in p["cy"]])
            expr = f"mkEulerTaumAdapter {qr_lit(parse_q(p['aDih']))} {qr_lit(parse_q(p['c0']))} ({cy})"
        elif b == "mkCosElimNodes":
            ly = vec6_lit([parse_q(x) for x in p["Ly"]])
            expr = (
                f"mkCosElimAdapter {p['dihSlot']} {bool_lit(p['negSign'])} "
                f"{qr_lit(parse_q(p['Lc0']))} ({ly}) {qr_lit(parse_q(p['remQ']))}"
            )
        elif b == "mkRhazimCosNodes":
            ly = vec6_lit([parse_q(x) for x in p["Ly"]])
            expr = (
                f"mkRhazimCosAdapter {p['rhSlot']} {bool_lit(p['negSign'])} "
                f"{qr_lit(parse_q(p['Lc0']))} ({ly}) {qr_lit(parse_q(p['remQ']))}"
            )
        elif b == "mkSolTanNodes":
            uy = vec6_lit([parse_q(x) for x in p["uy"]])
            expr = (
                f"mkSolTanAdapter {bool_lit(p['negSign'])} {bool_lit(p['useSq'])} "
                f"{qr_lit(parse_q(p['uc0']))} ({uy}) {qr_lit(parse_q(p['remQ']))}"
            )
        elif b == "mkMOnlyNodes":
            expr = f"mkMOnlyAdapter {p['slot']}"
        elif b == "mkMuNodes":
            expr = f"mkMuAdapter {p['slot']} {qr_lit(parse_q(p['cLin']))}"
        elif b == "mkUy2Nodes":
            expr = f"mkUy2Adapter {p['slot']} {qr_lit(parse_q(p['cLin']))}"
        elif b == "mkCleanDerivLinNodes":
            expr = (
                f"mkCleanDerivLinAdapter {p['slot']} {bool_lit(p['negate'])} "
                f"{qr_lit(parse_q(p['cLin']))} {qr_lit(parse_q(p['aDih']))}"
            )
        elif b == "mkPureConcNodes":
            expr = f"mkPureConcAdapter {p['slot']}"
        elif b == "mkSimplexConcNodes":
            expr = "mkSimplexConcAdapter"
        else:
            raise ValueError(f"Unknown DAG builder: {b}")
        decls.append(f"noncomputable def {nm} : Nat → List QR → List (NNode 6) := {expr}")
    list_name = f"{prefix}_dags"
    decls.append(
        f"noncomputable def {list_name} : List (Nat → List QR → List (NNode 6)) := ["
        + ", ".join(names) + "]"
    )
    return decls, list_name


# =========================================================================
# Tree Counting, Sharding, and Formatting (`LpTreeL2Plus`)
# =========================================================================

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
    raise ValueError(f"Unknown tree node kind: {k}")


def tree_leaf_count(node: dict) -> int:
    k = node["k"]
    if k in ("k2t", "quad", "dualChol"):
        return 1
    if k == "disj":
        return tree_leaf_count(node["c"])
    if k in ("symPrune", "guardPrune"):
        return 0
    if k == "monoPin":
        return tree_leaf_count(node["ch"])
    if k == "concaveSplit":
        return tree_leaf_count(node["lo"]) + tree_leaf_count(node["hi"])
    if k == "bisect":
        return tree_leaf_count(node["l"]) + tree_leaf_count(node["r"])
    raise ValueError(f"Unknown tree node kind: {k}")


def format_lp_tree_l2plus(node: dict, indent: int = 2) -> str:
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
        inner = format_lp_tree_l2plus(node["c"], 0).lstrip()
        return f"{pad}.disj {node['d']} ({inner})"
    if k == "symPrune":
        return f"{pad}.symPrune {node['a']} {node['b']}"
    if k == "guardPrune":
        return f"{pad}.guardPrune"
    if k == "monoPin":
        th = bool_lit(node["hi"])
        ch = format_lp_tree_l2plus(node["ch"], indent + 1)
        return f"{pad}.monoPin {node['dim']} {th} {node['t']} {sqrt_list_lit(node['s'])} (\n{ch})"
    if k == "concaveSplit":
        lo_s = format_lp_tree_l2plus(node["lo"], indent + 1)
        hi_s = format_lp_tree_l2plus(node["hi"], indent + 1)
        return (
            f"{pad}.concaveSplit {node['dim']} {node['t']} {sqrt_list_lit(node['s'])} (\n"
            f"{lo_s}) (\n{hi_s})"
        )
    if k == "bisect":
        l_s = format_lp_tree_l2plus(node["l"], indent + 1)
        r_s = format_lp_tree_l2plus(node["r"], indent + 1)
        return f"{pad}.bisect {node['dim']} {qr_lit(parse_q(node['cut']))} (\n{l_s}) (\n{r_s})"
    raise ValueError(f"Unknown node kind: {k}")


def split_tree_into_shards(
    box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    max_evals: int,
) -> tuple[dict, list[dict]]:
    """Split a large `LpTreeL2Plus` along top-level `bisect` nodes into shards each
    having `<= max_evals` evaluations."""
    shards: list[dict] = []

    def rec(cur_box: list[tuple[F, F]], sp: list[tuple[int, int]], node: dict) -> dict:
        ev = tree_eval_count(node)
        if node["k"] == "bisect" and ev > max_evals:
            dim = node["dim"]
            cut = parse_q(node["cut"])
            b1 = list(cur_box); b1[dim] = (cur_box[dim][0], cut)
            b2 = list(cur_box); b2[dim] = (cut, cur_box[dim][1])
            dl = rec(b1, sp, node["l"])
            dr = rec(b2, sp, node["r"])
            return {"k": "bisect", "dim": dim, "cut": node["cut"], "l": dl, "r": dr}
        sid = len(shards)
        shards.append({
            "id": sid,
            "box": cur_box,
            "sym_pairs": sp,
            "tree": node,
            "leaves": tree_leaf_count(node),
            "evals": ev,
        })
        return {"k": "shard", "id": sid}

    dispatch = rec(box, sym_pairs, tree)
    return dispatch, shards


def emit_batched_tree_section(
    prefix: str,
    dags_expr: str,
    guard_expr: str,
    root_box_name: str,
    root_tree_name: str,
    cert_thm_name: str,
    root_box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    *,
    max_batch_evals: int = 8,
    engine: str = "l2plus",
) -> str:
    """Emit a tree + proof decomposed into `<= max_batch_evals` `by decide` micro-batches
    with materialized `CBox6` boxes (zero nested closures, < 600 MB peak RSS)."""
    checker = "checkLpTreeFlat56" if engine == "flat56" else "checkLpTreeL2Plus"
    decls: list[str] = []
    counter = [0]

    def fresh() -> int:
        i = counter[0]
        counter[0] += 1
        return i

    def rec(
        cur_box: list[tuple[F, F]],
        cur_sp: list[tuple[int, int]],
        node: dict,
        is_root: bool,
    ) -> tuple[str, str, str]:
        ev = tree_eval_count(node)
        sp_s = sym_pairs_lit(cur_sp)
        k = node["k"]
        if ev <= max_batch_evals or k in ("k2t", "quad", "dualChol", "disj", "symPrune", "guardPrune"):
            idx = fresh()
            xname = root_box_name if is_root else f"{prefix}_x{idx}"
            tname = root_tree_name if is_root else f"{prefix}_t{idx}"
            hname = cert_thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"noncomputable def {tname} : LpTreeL2Plus :=\n{format_lp_tree_l2plus(node)}")
            decls.append(
                f"{vis}theorem {hname} : {checker} {dags_expr} ({guard_expr}) {sp_s} {xname} {tname} = true := by decide +kernel"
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
            xname = root_box_name if is_root else f"{prefix}_x{idx}"
            tname = root_tree_name if is_root else f"{prefix}_t{idx}"
            hname = cert_thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"noncomputable def {tname} : LpTreeL2Plus := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : {checker} {dags_expr} ({guard_expr}) {sp_s} {xname} {tname} = true :=\n"
                f"  {checker}_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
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
            xname = root_box_name if is_root else f"{prefix}_x{idx}"
            tname = root_tree_name if is_root else f"{prefix}_t{idx}"
            hname = cert_thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"noncomputable def {tname} : LpTreeL2Plus := .monoPin {dim} {th} {node['t']} {sqrt_list_lit(node['s'])} {tC}"
            )
            decls.append(
                f"{vis}theorem {hname} : {checker} {dags_expr} ({guard_expr}) {sp_s} {xname} {tname} = true :=\n"
                f"  {checker}_monoPin_eq {xC} (by decide +kernel) {hC}"
            )
            return xname, tname, hname

        if k == "concaveSplit":
            dim = node["dim"]
            bLo = list(cur_box); bLo[dim] = (cur_box[dim][0], cur_box[dim][0])
            bHi = list(cur_box); bHi[dim] = (cur_box[dim][1], cur_box[dim][1])
            nsp_lo = [p for p in cur_sp if p[1] != dim]
            nsp_hi = [p for p in cur_sp if p[0] != dim]
            xLo, tLo, hLo = rec(bLo, nsp_lo, node["lo"], False)
            xHi, tHi, hHi = rec(bHi, nsp_hi, node["hi"], False)
            idx = fresh()
            xname = root_box_name if is_root else f"{prefix}_x{idx}"
            tname = root_tree_name if is_root else f"{prefix}_t{idx}"
            hname = cert_thm_name if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(
                f"noncomputable def {tname} : LpTreeL2Plus := .concaveSplit {dim} {node['t']} {sqrt_list_lit(node['s'])} {tLo} {tHi}"
            )
            decls.append(
                f"{vis}theorem {hname} : {checker} {dags_expr} ({guard_expr}) {sp_s} {xname} {tname} = true :=\n"
                f"  {checker}_concaveSplit_eq {xLo} {xHi} (by decide +kernel) {hLo} {hHi}"
            )
            return xname, tname, hname

        raise ValueError(f"Unknown tree node kind: {k}")

    rec(root_box, sym_pairs, tree, True)
    return "\n".join(decls) + "\n"


def wrap_zero_mathlib_module(
    namespace: str,
    input_sha256: str,
    note: str,
    body: str,
    extra_imports: list[str] | None = None,
    engine: str = "l2plus",
) -> str:
    hdr = emit.make_header(GENERATOR_ID, input_sha256, note=note)
    base_imp = CORE_FLAT56_IMPORT if engine == "flat56" else CORE_L2PLUS_IMPORT
    imps = [base_imp] + (extra_imports or [])
    imp_block = "\n".join(f"public import {m}" for m in imps)
    return (
        hdr
        + "module\n\n"
        + imp_block
        + "\n\n@[expose] public section\n\n"
        + f"namespace {namespace}\n\n"
        + "open OxI\n"
        + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        + "open Kepler.Nli.Engines.LpCompact\n\n"
        + "set_option autoImplicit false\n"
        + "set_option maxRecDepth 200000\n"
        + "set_option maxHeartbeats 8000000\n\n"
        + body
        + f"\nend {namespace}\n"
    )


def emit_cert_json_sharded(
    json_path: Path,
    out_dir: Path,
    namespace: str,
    *,
    max_evals: int = 350,
    max_batch_evals: int = 8,
    max_lines: int = 2000,
    engine: str = "l2plus",
) -> dict:
    """Emit zero-Mathlib Lean 4 shard file(s) from one L2+ JSON certificate file."""
    raw_bytes = json_path.read_bytes()
    in_sha = emit.sha256_bytes(raw_bytes)
    data = json.loads(raw_bytes.decode("utf-8"))
    decl = data["decl"]
    decl_id = safe_ident(decl)
    out_dir.mkdir(parents=True, exist_ok=True)

    summary = {"decl": decl, "json": str(json_path), "input_sha256": in_sha, "stages": [], "files": []}

    for st_idx, st in enumerate(data.get("stages", [])):
        st_id = safe_ident(st["stage_id"])
        box = parse_box(st["box"])
        sym_pairs = [tuple(x) for x in st["sym_pairs"]]
        guard = st["guard"]
        dags = st["dags"]
        tree = st["tree"]

        cur_max_evals = max_evals
        while True:
            dispatch, shards = split_tree_into_shards(box, sym_pairs, tree, cur_max_evals)
            stage_files: list[tuple[Path, str, dict]] = []
            oversized = False
            for sh in shards:
                sid = sh["id"]
                pfx = f"{decl_id}_{st_id}_s{sid}" if len(shards) > 1 else f"{decl_id}_{st_id}"
                dag_decls, dags_name = emit_dag_adapter_decls(pfx, dags)
                guard_name = f"{pfx}_guard"
                guard_decl = f"noncomputable def {guard_name} : Option LpGuard := {guard_lit(guard)}"
                body = (
                    "\n".join(dag_decls) + "\n"
                    + guard_decl + "\n\n"
                    + emit_batched_tree_section(
                        pfx, dags_name, guard_name,
                        f"box_{pfx}", f"tree_{pfx}", f"cert_{pfx}",
                        sh["box"], sh["sym_pairs"], sh["tree"],
                        max_batch_evals=max_batch_evals,
                        engine=engine,
                    )
                )
                fname = (
                    f"Cert_{decl_id}_{st_id}_S{sid}.lean"
                    if len(shards) > 1
                    else f"Cert_{decl_id}_{st_id}.lean"
                )
                src = wrap_zero_mathlib_module(
                    namespace, in_sha,
                    note=(
                        f"Zero-Mathlib L2+ cert for {decl} / {st['stage_id']} (shard {sid}, {sh['leaves']}L/{sh['evals']}ev)"
                        if engine == "l2plus"
                        else f"Zero-Mathlib Flat56 cert for {decl} / {st['stage_id']} (shard {sid}, {sh['leaves']}L/{sh['evals']}ev)"
                    ),
                    body=body,
                    engine=engine,
                )
                if len(src.splitlines()) > max_lines and cur_max_evals > 40:
                    oversized = True
                    break
                stage_files.append((out_dir / fname, src, sh))
            if not oversized:
                break
            cur_max_evals = max(40, cur_max_evals // 2)

        written_shards = []
        for fpath, src, sh in stage_files:
            sha = emit.write_lean_file(fpath, src, max_lines=max_lines, forbid_heavy_imports=True)
            nlines = len(src.splitlines())
            rec = {
                "file": str(fpath),
                "lines": nlines,
                "sha256": sha,
                "shard_id": sh["id"],
                "leaves": sh["leaves"],
                "evals": sh["evals"],
            }
            summary["files"].append(rec)
            written_shards.append(rec)
        summary["stages"].append({
            "stage_id": st["stage_id"],
            "n_shards": len(written_shards),
            "dispatch": dispatch,
            "shards": written_shards,
        })
    return summary


def emit_combined_pilot_file(
    json_paths: list[Path],
    out_file: Path,
    namespace: str,
    *,
    max_batch_evals: int = 8,
    max_lines: int = 2000,
    engine: str = "l2plus",
) -> dict:
    """Emit all stages of one or more small JSON cert files into a single zero-Mathlib `.lean` file."""
    h = hashlib.sha256()
    sections: list[str] = []
    meta_entries: list[dict] = []

    for jp in json_paths:
        raw = jp.read_bytes()
        h.update(raw)
        data = json.loads(raw.decode("utf-8"))
        decl = data["decl"]
        decl_id = safe_ident(decl)
        for st in data.get("stages", []):
            st_id = safe_ident(st["stage_id"])
            pfx = f"{decl_id}_{st_id}"
            box = parse_box(st["box"])
            sym_pairs = [tuple(x) for x in st["sym_pairs"]]
            guard = st["guard"]
            dags = st["dags"]
            tree = st["tree"]
            dag_decls, dags_name = emit_dag_adapter_decls(pfx, dags)
            guard_name = f"{pfx}_guard"
            guard_decl = f"noncomputable def {guard_name} : Option LpGuard := {guard_lit(guard)}"
            sec = (
                f"/-! ### Pilot Certificate: `{decl}` / `{st['stage_id']}` "
                f"({st['stats']['leaves']} leaves, {st['stats']['dualChol']} dualChol) -/\n\n"
                + "\n".join(dag_decls) + "\n"
                + guard_decl + "\n\n"
                + emit_batched_tree_section(
                    pfx, dags_name, guard_name,
                    f"box_{pfx}", f"tree_{pfx}", f"cert_{pfx}",
                    box, sym_pairs, tree,
                    max_batch_evals=max_batch_evals,
                    engine=engine,
                )
            )
            sections.append(sec)
            meta_entries.append({
                "decl": decl,
                "stage_id": st["stage_id"],
                "prefix": pfx,
                "leaves": st["stats"]["leaves"],
                "dualChol": st["stats"]["dualChol"],
                "evals": st["stats"]["evals"],
            })

    in_sha = h.hexdigest()
    src = wrap_zero_mathlib_module(
        namespace, in_sha,
        note=(
            "Zero-Mathlib L2+ end-to-end JSON pilot certificates"
            if engine == "l2plus"
            else "Zero-Mathlib Flat56 end-to-end JSON pilot certificates"
        ),
        body="\n".join(sections),
        engine=engine,
    )
    sha = emit.write_lean_file(out_file, src, max_lines=max_lines, forbid_heavy_imports=True)
    return {
        "file": str(out_file),
        "lines": len(src.splitlines()),
        "sha256": sha,
        "input_sha256": in_sha,
        "entries": meta_entries,
    }


_COS1085_OLD_IMP = "Kepler.Nli.Engines.LpCompact.FlatCore"
_S8_LO = "⟨(1414213562373 : Int), 499999999999⟩"
_S8_HI = "⟨(2828427124747 : Int), 999999999999⟩"
_S8_MONO_PAT = re.compile(r"\.monoPin ([45]) (true|false) \d+ \[[^\]]*\] \(")


def _strip_s8_monopin(text: str, dims: set[int]) -> str:
    while True:
        found = None
        for m in _S8_MONO_PAT.finditer(text):
            if int(m.group(1)) in dims:
                found = m
                break
        if found is None:
            break
        open_idx = found.end() - 1
        depth = 0
        close_idx = -1
        for i in range(open_idx, len(text)):
            if text[i] == "(":
                depth += 1
            elif text[i] == ")":
                depth -= 1
                if depth == 0:
                    close_idx = i
                    break
        assert close_idx != -1, "Unbalanced parens in monoPin"
        text = text[: found.start()] + text[open_idx + 1 : close_idx] + text[close_idx + 1 :]
    return text


_ANALYTIC_RULES: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"^mkCosElimAdapter (\d+ (?:true|false) .*)$"), r"LpAnalyticSpec.cosElim \1"),
    (re.compile(r"^mkRhazimCosAdapter 0 false (.*)$"), r"LpAnalyticSpec.rhazimCos0 \1"),
    (re.compile(r"^mkSolTanAdapter false false (.*)$"), r"LpAnalyticSpec.solTan0 \1"),
    (re.compile(r"^mkEulerTaumAdapter ⟨\(0 : Int\), 0⟩ (.*)$"), r"LpAnalyticSpec.eulerTaum0 \1"),
    (re.compile(r"^mkCleanDerivLinAdapter (\d+ (?:true|false) ⟨\((?!0 :)-?\d+ : Int\), \d+⟩) ⟨\(0 : Int\), 0⟩$"),
     r"LpAnalyticSpec.cleanDerivLin \1"),
    (re.compile(r"^mkMuAdapter (\d+ ⟨\((?!0 :)-?\d+ : Int\), \d+⟩)$"), r"LpAnalyticSpec.mu \1"),
    (re.compile(r"^mkUy2Adapter (\d+ ⟨\((?!0 :)-?\d+ : Int\), \d+⟩)$"), r"LpAnalyticSpec.uy2 \1"),
]


def _convert_analytic_expr(expr: str) -> str | None:
    expr = expr.strip()
    for pat, repl in _ANALYTIC_RULES:
        if pat.match(expr):
            return pat.sub(repl, expr)
    return None


def _apply_analytic_lp_speedup(text: str) -> str | None:
    if "Kepler.Nli.Engines.LpCompact.FlatCore" not in text:
        return None
    if "checkLpTreeFlat56" not in text:
        return None
    dag_re = re.compile(r"^((?:@\[expose\] )?noncomputable def \S+_dag\d+ : )Nat → List QR → List \(NNode 6\)( := )(.+)$", re.M)
    matches = list(dag_re.finditer(text))
    if not matches:
        return None
    repls: list[tuple[int, int, str]] = []
    for m in matches:
        conv = _convert_analytic_expr(m.group(3))
        if conv is None:
            return None
        repls.append((m.start(), m.end(), f"{m.group(1)}LpAnalyticSpec{m.group(2)}{conv}"))
    out = text
    for s, e, r in reversed(repls):
        out = out[:s] + r + out[e:]
    out = out.replace("Kepler.Nli.Engines.LpCompact.FlatCore", "Kepler.Nli.Engines.LpCompact.AnalyticLpCore")
    out = out.replace("List (Nat → List QR → List (NNode 6))", "List LpAnalyticSpec")
    out = out.replace("checkLpTreeFlat56", "checkLpTreeAnalytic")
    return out


_EXT_RULES: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"^mkCleanDerivLinAdapter (\d+ (?:true|false) ⟨\((?!0 :)-?\d+ : Int\), \d+⟩) ⟨\(0 : Int\), 0⟩$"),
     r"ExtAnalyticSpec.base (LpAnalyticSpec.cleanDerivLin \1)"),
    (re.compile(r"^mkCleanDerivAdapter (\d+ (?:true|false) ⟨-?\d+, \d+⟩)$"),
     r"ExtAnalyticSpec.cleanDeriv \1"),
    (re.compile(r"^mkCleanDerivAdapter (\d+ (?:true|false) ⟨\(-?\d+ : Int\), \d+⟩)$"),
     r"ExtAnalyticSpec.cleanDeriv \1"),
    (re.compile(r"^mkDirtyDerivAdapter (\d+ (?:true|false) ⟨-?\d+, \d+⟩)$"),
     r"ExtAnalyticSpec.dirtyDeriv \1"),
    (re.compile(r"^mkDirtyDerivAdapter (\d+ (?:true|false) ⟨\(-?\d+ : Int\), \d+⟩)$"),
     r"ExtAnalyticSpec.dirtyDeriv \1"),
    (re.compile(r"^mkMuAdapter (\d+) ⟨\(0 : Int\), 0⟩$"),
     r"ExtAnalyticSpec.mu0 \1"),
    (re.compile(r"^mkMuAdapter (\d+) ⟨0, 0⟩$"),
     r"ExtAnalyticSpec.mu0 \1"),
]


def _convert_ext_expr(expr: str) -> str | None:
    expr = expr.strip()
    for pat, repl in _EXT_RULES:
        if pat.match(expr):
            return pat.sub(repl, expr)
    return None


def _apply_ext_analytic_speedup(text: str) -> str | None:
    if "Kepler.Nli.Engines.LpCompact.FlatCore" not in text:
        return None
    if "checkLpTreeFlat56" not in text:
        return None
    dag_re = re.compile(r"^((?:@\[expose\] )?noncomputable def \S+_dag\d+ : )Nat → List QR → List \(NNode 6\)( := )(.+)$", re.M)
    matches = list(dag_re.finditer(text))
    if not matches:
        return None
    repls: list[tuple[int, int, str]] = []
    for m in matches:
        conv = _convert_ext_expr(m.group(3))
        if conv is None:
            return None
        repls.append((m.start(), m.end(), f"{m.group(1)}ExtAnalyticSpec{m.group(2)}{conv}"))
    out = text
    for s, e, r in reversed(repls):
        out = out[:s] + r + out[e:]
    out = out.replace(
        "Kepler.Nli.Engines.LpCompact.FlatCore",
        "Kepler.Nli.Certs.Tier1Diet.AnalyticExtCore",
    )
    out = out.replace(
        "open Kepler.Nli.Engines.LpCompact",
        "open Kepler.Nli.Engines.LpCompact\nopen Kepler.Nli.Tier1Diet.AnalyticExt",
    )
    out = out.replace("List (Nat → List QR → List (NNode 6))", "List ExtAnalyticSpec")
    out = out.replace("checkLpTreeFlat56", "checkLpTreeExt")
    return out


_COS8_OVERRIDES_PATH = SCRIPT_DIR / "seeds" / "cos8_analytic_overrides.json"
_COS8_OVERRIDES_CACHE: dict[str, list[tuple[str, str]]] | None = None


def _load_cos8_overrides() -> dict[str, list[tuple[str, str]]]:
    global _COS8_OVERRIDES_CACHE
    if _COS8_OVERRIDES_CACHE is None:
        raw = json.loads(_COS8_OVERRIDES_PATH.read_text(encoding="utf-8"))
        grouped: dict[str, list[tuple[str, str]]] = {}
        for k, v in raw.items():
            fname = k.split("::", 1)[0]
            grouped.setdefault(fname, []).append((v["old"], v["new"]))
        _COS8_OVERRIDES_CACHE = grouped
    return _COS8_OVERRIDES_CACHE


_ANALYTIC_SKIP_SHARDS: frozenset[str] = frozenset()


def _apply_shard_speedups(fp: Path) -> None:
    name = fp.name
    if name in _ANALYTIC_SKIP_SHARDS:
        return
    if name.startswith("Cert_nliLp_1085358243_cos_elim_S") and name.endswith(".lean"):
        txt = fp.read_text(encoding="utf-8")
        upgraded = _apply_analytic_lp_speedup(txt)
        if upgraded is not None:
            fp.write_text(upgraded, encoding="utf-8")
        return
    if name.startswith("Cert_nliLp_7931207804_") and name.endswith(".lean"):
        if "_252_s8_" in name:
            pin_y5, pin_y6 = False, True
        elif "_s8_s8_" in name:
            pin_y5, pin_y6 = True, True
        else:
            return
        txt = fp.read_text(encoding="utf-8")
        if "patchS8Adapter" in txt:
            return
        txt = txt.replace(_COS1085_OLD_IMP, "Kepler.Nli.Certs.LpCompact.W2.S8Fast")
        py5 = "true" if pin_y5 else "false"
        py6 = "true" if pin_y6 else "false"
        txt = re.sub(
            r"(dag\d+ : Nat → List QR → List \(NNode 6\) := )((?:mkCleanDerivLinAdapter|mkMuAdapter|mkUy2Adapter|mkEulerTaumAdapter)[^\n]+)",
            lambda m: f"{m.group(1)}patchS8Adapter {py5} {py6} ({m.group(2)})",
            txt,
        )
        txt = txt.replace(_S8_LO, "⟨(2 : Int), 0⟩").replace(_S8_HI, "⟨(2 : Int), 0⟩")
        def _zero_lam(m: re.Match[str]) -> str:
            vals = m.group(1).split()
            if pin_y5:
                vals[4] = "0"
            if pin_y6:
                vals[5] = "0"
            return "vec6Nat " + " ".join(vals)
        txt = re.sub(r"vec6Nat (\d+ \d+ \d+ \d+ \d+ \d+)", _zero_lam, txt)
        dims = ({4} if pin_y5 else set()) | ({5} if pin_y6 else set())
        txt = _strip_s8_monopin(txt, dims)
        fp.write_text(txt, encoding="utf-8")
        return
    if (name.startswith("Cert_nliLp_") or name == "Cert_C3_s8_30_y4_c3_mu0.lean") and name.endswith(".lean"):
        txt = fp.read_text(encoding="utf-8")
        overrides = _load_cos8_overrides().get(name, ())
        for old_s, new_s in overrides:
            if old_s in txt:
                txt = txt.replace(old_s, new_s, 1)
        upgraded = _apply_analytic_lp_speedup(txt)
        if upgraded is None:
            upgraded = _apply_ext_analytic_speedup(txt)
        if upgraded is not None:
            fp.write_text(upgraded, encoding="utf-8")


WAVE_CONSOLIDATION_GROUPS: dict[str, list[tuple[str, list[str]]]] = {
    "W1": [
        ("Cert_W1Cos_B0.lean", [
            "Cert_nliLp_1085358243_cos_elim_S4.lean",
            "Cert_nliLp_5835568093_cos_elim.lean",
        ]),
        ("Cert_W1Cos_B1.lean", [
            "Cert_nliLp_3318775219_cos_elim_S1.lean",
            "Cert_nliLp_3318775219_cos_elim_S3.lean",
            "Cert_nliLp_4750199435_cos_elim_S1.lean",
        ]),
        ("Cert_W1Cos_B2.lean", [
            "Cert_nliLp_1085358243_cos_elim_S2.lean",
            "Cert_nliLp_1085358243_cos_elim_S3.lean",
            "Cert_nliLp_3020140039_cos_elim.lean",
        ]),
        ("Cert_W1Cos_B3.lean", [
            "Cert_nliLp_3318775219_cos_elim_S2.lean",
            "Cert_nliLp_4750199435_cos_elim_S2.lean",
            "Cert_nliLp_9995621667_cos_elim_S0.lean",
        ]),
        ("Cert_W1Cos_B4.lean", [
            "Cert_nliLp_1085358243_cos_elim_S1.lean",
            "Cert_nliLp_9995621667_cos_elim_S1.lean",
        ]),
        ("Cert_W1Cos_B5.lean", [
            "Cert_nliLp_1085358243_cos_elim_S0.lean",
            "Cert_nliLp_9922699028_cos_elim.lean",
        ]),
        ("Cert_W1Cos_B6.lean", [
            "Cert_nliLp_3318775219_cos_elim_S0.lean",
            "Cert_nliLp_5756588587_cos_elim.lean",
        ]),
        ("Cert_W1Cos_B7.lean", [
            "Cert_nliLp_5943578801_cos_elim.lean",
            "Cert_nliLp_9229542852_cos_elim.lean",
        ]),
        ("Cert_W1Cos_B8.lean", [
            "Cert_nliLp_4750199435_cos_elim_S0.lean",
            "Cert_nliLp_7291663656_cos_elim.lean",
        ]),
        ("Cert_W1Shared_B0.lean", [
            "Cert_nliLp_3636849632_face_3d_HHH.lean",
            "Cert_nliLp_3636849632_face_3d_HLH.lean",
            "Cert_nliLp_3636849632_face_3d_HLL.lean",
            "Cert_nliLp_3636849632_face_3d_LHH.lean",
            "Cert_nliLp_3636849632_face_3d_LLH.lean",
            "Cert_nliLp_3636849632_face_3d_LLL.lean",
            "Cert_nliLp_4491491732_face_3d_HHH.lean",
            "Cert_nliLp_4491491732_face_3d_LHH.lean",
            "Cert_nliLp_4491491732_face_3d_LLH.lean",
            "Cert_nliLp_4491491732_face_3d_LLL.lean",
        ]),
        ("Cert_W1Simplex_B0.lean", [
            "Cert_nliLp_1395142356_face_3d_LLH.lean",
            "Cert_nliLp_7761782916_face_3d_HHH.lean",
        ]),
        ("Cert_W1Simplex_B1.lean", [
            "Cert_nliLp_1395142356_face_3d_LHH.lean",
            "Cert_nliLp_1395142356_face_3d_LLL.lean",
        ]),
        ("Cert_W1TaumA_B0.lean", [
            "Cert_nliLp_1642527039_s1_clean_y5.lean",
            "Cert_nliLp_1642527039_s3_dirty_y2.lean",
            "Cert_nliLp_1642527039_s4_euler_1d.lean",
        ]),
        ("Cert_W1TaumB_B0.lean", [
            "Cert_nliLp_8082208587_s1_clean_y4.lean",
            "Cert_nliLp_8082208587_s2_clean_y5.lean",
            "Cert_nliLp_8082208587_s3_dirty_y2.lean",
            "Cert_nliLp_8082208587_s4_euler_1d.lean",
        ]),
    ],
    "W2": [
        ("Cert_W2Cos_B0.lean", [
            "Cert_nliLp_1550635295_cos_elim.lean",
            "Cert_nliLp_4306175952_cos_elim.lean",
            "Cert_nliLp_6410081357_cos_elim.lean",
            "Cert_nliLp_6987934000_cos_elim.lean",
            "Cert_nliLp_7409690040_cos_elim.lean",
        ]),
        ("Cert_W2Rhazim_B0.lean", [
            "Cert_nliLp_5957966880_rhazim_cos_S0.lean",
            "Cert_nliLp_5957966880_rhazim_cos_S6.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S0.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S8.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S9.lean",
        ]),
        ("Cert_W2Rhazim_B1.lean", [
            "Cert_nliLp_5957966880_rhazim_cos_S1.lean",
            "Cert_nliLp_5957966880_rhazim_cos_S4.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S1.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S11.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S12.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S7.lean",
        ]),
        ("Cert_W2Rhazim_B2.lean", [
            "Cert_nliLp_5957966880_rhazim_cos_S2.lean",
            "Cert_nliLp_5957966880_rhazim_cos_S5.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S10.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S13.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S4.lean",
        ]),
        ("Cert_W2Rhazim_B3.lean", [
            "Cert_nliLp_5957966880_rhazim_cos_S3.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S2.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S3.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S5.lean",
            "Cert_nliLp_9251360200_rhazim_cos_S6.lean",
        ]),
        ("Cert_W2Sol_B0.lean", [
            "Cert_nliLp_7394240696_sol_tan_S0.lean",
            "Cert_nliLp_7394240696_sol_tan_S1.lean",
            "Cert_nliLp_7394240696_sol_tan_S3.lean",
            "Cert_nliLp_7394240696_sol_tan_S6.lean",
        ]),
        ("Cert_W2Sol_B1.lean", [
            "Cert_nliLp_7394240696_sol_tan_S2.lean",
            "Cert_nliLp_7394240696_sol_tan_S4.lean",
            "Cert_nliLp_7394240696_sol_tan_S5.lean",
            "Cert_nliLp_7394240696_sol_tan_S7.lean",
        ]),
        ("Cert_W2Taum82_B0.lean", [
            "Cert_nliLp_8248508703_face_3d_252_LL.lean",
            "Cert_nliLp_8248508703_face_3d_s8_HH.lean",
        ]),
        ("Cert_W2Taum82_B1.lean", [
            "Cert_nliLp_8248508703_face_3d_252_LH_S0.lean",
            "Cert_nliLp_8248508703_face_3d_s8_LL_S2.lean",
        ]),
        ("Cert_W2Taum82_B2.lean", [
            "Cert_nliLp_8248508703_face_3d_252_HH.lean",
            "Cert_nliLp_8248508703_face_3d_s8_LH.lean",
        ]),
        ("Cert_W2Taum82_B3.lean", [
            "Cert_nliLp_8248508703_face_3d_252_LH_S1.lean",
            "Cert_nliLp_8248508703_face_3d_s8_LL_S1.lean",
        ]),
    ],
    "W3": [
        ("Cert_W3Cos_B0.lean", [
            "Cert_nliLp_3526497018_cos_elim_S1.lean",
            "Cert_nliLp_4047599236_cos_elim_S4.lean",
            "Cert_nliLp_5760733457_cos_elim_S1.lean",
            "Cert_nliLp_7316455966_cos_elim.lean",
        ]),
        ("Cert_W3Cos_B1.lean", [
            "Cert_nliLp_4047599236_cos_elim_S5.lean",
            "Cert_nliLp_5000076558_cos_elim_S1.lean",
            "Cert_nliLp_6725783616_cos_elim_S1.lean",
            "Cert_nliLp_6725783616_cos_elim_S2.lean",
        ]),
        ("Cert_W3Cos_B2.lean", [
            "Cert_nliLp_1894886027_cos_elim.lean",
            "Cert_nliLp_3526497018_cos_elim_S2.lean",
            "Cert_nliLp_5000076558_cos_elim_S3.lean",
            "Cert_nliLp_6836427086_cos_elim.lean",
        ]),
        ("Cert_W3Cos_B3.lean", [
            "Cert_nliLp_3137600529_cos_elim.lean",
            "Cert_nliLp_3526497018_cos_elim_S0.lean",
            "Cert_nliLp_4047599236_cos_elim_S1.lean",
        ]),
        ("Cert_W3Cos_B4.lean", [
            "Cert_nliLp_4047599236_cos_elim_S0.lean",
            "Cert_nliLp_4047599236_cos_elim_S2.lean",
            "Cert_nliLp_6284721194_cos_elim.lean",
            "Cert_nliLp_9641946727_cos_elim.lean",
        ]),
        ("Cert_W3Cos_B5.lean", [
            "Cert_nliLp_3872614111_cos_elim.lean",
            "Cert_nliLp_5000076558_cos_elim_S0.lean",
            "Cert_nliLp_5000076558_cos_elim_S4.lean",
            "Cert_nliLp_5760733457_cos_elim_S0.lean",
        ]),
        ("Cert_W3Cos_B6.lean", [
            "Cert_nliLp_1284543870_cos_elim.lean",
            "Cert_nliLp_4047599236_cos_elim_S3.lean",
            "Cert_nliLp_5000076558_cos_elim_S2.lean",
            "Cert_nliLp_6725783616_cos_elim_S0.lean",
        ]),
    ],
}

WAVE_RETAINED_SINGLETONS: dict[str, frozenset[str]] = {
    "W1": frozenset({
        "Cert_nliLp_1642527039_s2_dirty_y1.lean",
    }),
    "W2": frozenset({
        "Cert_nliLp_8248508703_face_3d_s8_LL_S0.lean",
    }),
    "W3": frozenset({
        "Cert_C3_s8_30_y4_c3_mu0.lean",
        "Cert_nliLp_7863247282_face_3d_HH.lean",
        "Cert_nliLp_7863247282_face_3d_LH.lean",
        "Cert_nliLp_7863247282_face_3d_LL.lean",
        "Cert_nliLp_7863247282_fermat_4d_y5hi_S0.lean",
        "Cert_nliLp_7863247282_fermat_4d_y5hi_S1.lean",
        "Cert_nliLp_7863247282_fermat_4d_y5hi_S2.lean",
        "Cert_nliLp_7863247282_fermat_4d_y5hi_S3.lean",
        "Cert_nliLp_7863247282_fermat_4d_y5hi_S4.lean",
        "Cert_nliLp_7863247282_fermat_5d_y56_S11.lean",
        "Cert_nliLp_7863247282_fermat_5d_y56_S3.lean",
        "Cert_nliLp_9414951439_cos_elim.lean",
    }),
}

_DECL_NAME_RE = re.compile(
    r"^(?:private\s+)?(?:noncomputable\s+)?(?:def|theorem|lemma|abbrev)\s+([A-Za-z0-9_']+)",
    re.M,
)


def _merge_shard_files(
    stage_dir: Path,
    members: list[str],
    out_path: Path,
    namespace: str,
    wave: str,
) -> int:
    """Merge staged zero-Mathlib shards into one balanced `.lean` file preserving exact decls."""
    imps: list[str] = []
    opens: list[str] = []
    sections: list[str] = []
    sha_inputs: list[str] = []
    seen_decls: set[str] = set()

    hb_marker = "set_option maxHeartbeats 8000000\n"
    end_marker = f"\nend {namespace}\n"

    for mname in members:
        mp = stage_dir / mname
        if not mp.is_file():
            raise FileNotFoundError(f"Expected staged shard {mname} in {stage_dir}")
        txt = mp.read_text(encoding="utf-8")
        m_sha = re.search(r"^-- INPUT_SHA256:\s*([0-9a-f]+)", txt, re.M)
        sha_inputs.append(f"{mname}:{m_sha.group(1) if m_sha else emit.sha256_bytes(txt.encode('utf-8'))}")
        for imp in re.findall(r"^public import (\S+)", txt, re.M):
            if imp not in imps:
                imps.append(imp)
        for op in re.findall(r"^open .+$", txt, re.M):
            if op not in opens:
                opens.append(op)
        hi = txt.find(hb_marker)
        ei = txt.rfind(end_marker)
        if hi == -1 or ei == -1:
            raise ValueError(f"Unexpected shard layout in {mname}")
        body = txt[hi + len(hb_marker) : ei].strip("\n")
        for dname in _DECL_NAME_RE.findall(body):
            if dname in seen_decls:
                raise ValueError(f"Duplicate declaration `{dname}` merging {mname} into {out_path.name}")
            seen_decls.add(dname)
        sections.append(f"/-! ### Consolidated member: `{mname[:-5]}` -/\n\n{body}")

    in_sha = emit.sha256_bytes(("\n".join(sha_inputs) + "\n").encode("utf-8"))
    hdr = emit.make_header(
        GENERATOR_ID,
        in_sha,
        note=f"Consolidated {wave} shard {out_path.stem} ({len(members)} shards)",
    )
    src = (
        hdr
        + "module\n\n"
        + "\n".join(f"public import {m}" for m in imps)
        + "\n\n@[expose] public section\n\n"
        + f"namespace {namespace}\n\n"
        + "\n".join(opens)
        + "\n\nset_option autoImplicit false\n"
        + "set_option maxRecDepth 200000\n"
        + "set_option maxHeartbeats 8000000\n\n"
        + "\n\n".join(sections)
        + f"\n\nend {namespace}\n"
    )
    emit.assert_safe_lean_source(src, max_lines=2000, forbid_heavy_imports=True)
    data = src.encode("utf-8")
    if not out_path.is_file() or out_path.read_bytes() != data:
        emit.write_lean_file(out_path, src, max_lines=2000, forbid_heavy_imports=True)
    return len(src.splitlines())


def emit_wave_from_seeds(
    wave: str,
    seeds_tar: Path,
    out_root: Path,
    *,
    engine: str = "flat56",
    manifest_dir: Path | None = None,
) -> dict:
    """Materialize an entire wave (W1/W2/W3) directly from the bundled seed tarball."""
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        with tarfile.open(seeds_tar, "r:gz") as tf:
            tf.extractall(td_path)
        idx = json.loads((td_path / "seed_index.json").read_text(encoding="utf-8"))
        cfg = idx["waves"][wave]
        out_dir = out_root / wave
        out_dir.mkdir(parents=True, exist_ok=True)
        stage_dir = td_path / "stage" / wave
        stage_dir.mkdir(parents=True, exist_ok=True)
        skip = set(cfg.get("skip_files", []))
        staged_names: list[str] = []
        summaries = []
        for cert_name in cfg["certs"]:
            if any(tid in cert_name for tid in RETIRED_TIER3_IDS):
                continue
            jp = td_path / "certs_json" / cert_name
            s = emit_cert_json_sharded(
                jp, stage_dir, cfg["namespace"],
                max_evals=cfg["max_evals"],
                max_batch_evals=cfg.get("max_batch_evals", 8),
                engine=engine,
            )
            kept = []
            for f in s["files"]:
                fp = Path(f["file"])
                if fp.name in skip:
                    fp.unlink(missing_ok=True)
                    continue
                _apply_shard_speedups(fp)
                kept.append(f)
                staged_names.append(fp.name)
            s["files"] = kept
            summaries.append(s)

        rel_paths: list[str] = []
        total_lines = 0
        groups = WAVE_CONSOLIDATION_GROUPS.get(wave, []) if engine == "flat56" else []
        merged_members: set[str] = set()
        for merged_name, members in groups:
            for m in members:
                if m in merged_members:
                    raise ValueError(f"Shard {m} assigned to multiple consolidation groups in {wave}")
                merged_members.add(m)
            nlines = _merge_shard_files(stage_dir, members, out_dir / merged_name, cfg["namespace"], wave)
            total_lines += nlines
            rel_paths.append(merged_name)

        retained_singletons = WAVE_RETAINED_SINGLETONS.get(wave) if engine == "flat56" else None
        for fname in sorted(staged_names):
            if fname in merged_members:
                continue
            if retained_singletons is not None and fname not in retained_singletons:
                continue
            src_bytes = (stage_dir / fname).read_bytes()
            dst = out_dir / fname
            if not dst.is_file() or dst.read_bytes() != src_bytes:
                dst.write_bytes(src_bytes)
            total_lines += src_bytes.decode("utf-8").count("\n")
            rel_paths.append(fname)

        rel_paths.sort()
        if manifest_dir is not None:
            mpath = manifest_dir / f"manifest_lp_{wave.lower()}.sha256"
            lines = []
            for rp in rel_paths:
                fp = out_dir / rp
                digest = emit.sha256_file(fp)
                lines.append(f"{digest}  lean/Kepler/Nli/Certs/LpCompact/{wave}/{rp}")
            mpath.parent.mkdir(parents=True, exist_ok=True)
            mpath.write_text("\n".join(lines) + "\n", encoding="utf-8")
            print(f"[{wave}] Wrote manifest {mpath} ({len(rel_paths)} entries)")
        print(f"[{wave}] Emitted {len(rel_paths)} shards ({total_lines} lines) -> {out_dir}")
        return {"wave": wave, "files": len(rel_paths), "lines": total_lines, "debts": summaries}


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit zero-Mathlib LpCompact Flat56/L2+ Lean 4 shards from JSON certs.")
    ap.add_argument("--cert-json", type=Path, action="append", default=None, help="Path to L2+ JSON cert file (repeatable).")
    ap.add_argument("--wave", choices=("W1", "W2", "W3", "all"), default=None, help="Emit full wave(s) directly from bundled --seeds-tar archive.")
    ap.add_argument("--seeds-tar", type=Path, default=DEFAULT_SEEDS_TAR, help="Path to bundled lp_certs_json_all80.tar.gz seed archive.")
    ap.add_argument("--out-dir", type=Path, default=None, help="Output directory for sharded Lean files (or parent dir of W1/W2/W3 when --wave is used).")
    ap.add_argument("--single-file", type=Path, default=None, help="Emit all inputs into one combined zero-Mathlib Lean file.")
    ap.add_argument("--namespace", type=str, default="Kepler.Nli.LpCompact.L2Plus", help="Target Lean namespace.")
    ap.add_argument("--max-evals", type=int, default=350, help="Max evaluations per shard (default: 350).")
    ap.add_argument("--max-batch-evals", type=int, default=8, help="Max evaluations per `by decide` micro-batch (default: 8).")
    ap.add_argument("--engine", choices=("l2plus", "flat56"), default="flat56", help="Target LP engine: flat56 (2^-56 FlatCore, default) or l2plus (legacy 2^-96 PJet).")
    ap.add_argument("--manifest", type=Path, default=None, help="Optional output path for sha256 manifest (or manifest dir when --wave is used).")
    ap.add_argument("--summary-json", type=Path, default=None, help="Optional summary JSON output path.")
    args = ap.parse_args()

    if args.wave is not None:
        out_root = args.out_dir or (REPO_ROOT / "lean" / "Kepler" / "Nli" / "LpCompact")
        waves = ("W1", "W2", "W3") if args.wave == "all" else (args.wave,)
        res_list = [
            emit_wave_from_seeds(w, args.seeds_tar, out_root, engine=args.engine, manifest_dir=args.manifest)
            for w in waves
        ]
        if args.summary_json is not None:
            args.summary_json.write_text(json.dumps({"waves": res_list}, indent=2), encoding="utf-8")
        return 0

    if not args.cert_json:
        ap.error("Specify either --wave or at least one --cert-json")

    if args.single_file is not None:
        res = emit_combined_pilot_file(
            args.cert_json, args.single_file, args.namespace,
            max_batch_evals=args.max_batch_evals,
            engine=args.engine,
        )
        print(f"Wrote {res['file']}: {res['lines']} lines (sha256={res['sha256'][:12]}...)")
        if args.summary_json is not None:
            args.summary_json.write_text(json.dumps(res, indent=2), encoding="utf-8")
        return 0

    if args.out_dir is None:
        ap.error("Specify either --out-dir or --single-file")

    all_summaries = []
    rel_paths: list[str] = []
    total_lines = 0
    for jp in args.cert_json:
        s = emit_cert_json_sharded(
            jp, args.out_dir, args.namespace,
            max_evals=args.max_evals,
            max_batch_evals=args.max_batch_evals,
            engine=args.engine,
        )
        all_summaries.append(s)
        for f in s["files"]:
            total_lines += f["lines"]
            rel_paths.append(str(Path(f["file"]).relative_to(args.out_dir)))
            print(f"  wrote {Path(f['file']).name}: {f['lines']} lines ({f['leaves']}L/{f['evals']}ev)")

    policy = emit.check_git_policy(len(rel_paths), total_lines)
    print(f"Total: {len(rel_paths)} files, {total_lines} lines -> git_policy={policy}")
    if args.manifest is not None:
        emit.write_manifest(args.manifest, rel_paths, args.out_dir)
        print(f"Wrote manifest {args.manifest} ({len(rel_paths)} entries)")
    if args.summary_json is not None:
        args.summary_json.write_text(
            json.dumps({"git_policy": policy, "total_files": len(rel_paths), "total_lines": total_lines, "debts": all_summaries}, indent=2),
            encoding="utf-8",
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
