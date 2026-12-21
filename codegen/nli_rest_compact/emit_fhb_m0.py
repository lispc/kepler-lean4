#!/usr/bin/env python3
"""
codegen/nli_rest_compact/emit_fhb_m0.py

Deterministic zero-Mathlib Lean 4 shard emitter for R5-PartB2 (`FhbM0` core):
  - Input:  codegen/nli_rest_compact/seeds/fhb_m0_r5b2_seeds.json
  - Output:
      lean/Kepler/Nli/RestCompact/Shards/FhbM0_Defs.lean
      lean/Kepler/Nli/RestCompact/Shards/FhbM0_S00.lean .. FhbM0_S<NN>.lean
      lean/Kepler/Nli/RestCompact/Shards/FhbM0.lean
      codegen/nli_rest_compact/manifest_fhb_m0.sha256

Every corner guard (`rad2Gt2`, `eta126LtAt`, `innerSkip`) is double-checked with
exact Python `fractions.Fraction` arithmetic matching `QNorm` bit-for-bit.
"""
from __future__ import annotations
import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from codegen.lib.emit import make_header, write_lean_file, sha256_file, write_manifest

GENERATOR = "codegen/nli_rest_compact/emit_fhb_m0.py"
SEED_PATH = ROOT / "codegen/nli_rest_compact/seeds/fhb_m0_r5b2_seeds.json"
SHARD_DIR = ROOT / "lean/Kepler/Nli/Certs/RestCompact/Shards"
MANIFEST_PATH = ROOT / "codegen/nli_rest_compact/manifest_fhb_m0.sha256"

MAX_BATCH_LEAVES = 8

# Balanced 6-shard whole-entry packing (each shard ~9.5-10.5s FastReplay, <= 1,000 LOC,
# zero cross-shard splits so FhbM0.lean is a pure 0.25s re-export aggregator).
SHARD_GROUPS: list[tuple[str, ...]] = [
    ("y1deriv_y4le252", "y1deriv_y4ge252", "m54_out_s1"),
    ("fhb_out_s1", "m54_out_s2", "m54_in_s2"),
    ("fhb_out_s2", "fhb_out_s3", "m54_in_s4"),
    ("l54_out_s1", "l54_out_s3", "fhb_out_s4"),
    ("l54_in_s3", "fhb_in_s4", "fhb_in_s1", "m54_in_s3"),
    ("l54_out_s2", "m54_out_s3", "fhb_in_s2", "l54_in_s1", "m54_out_s4", "fhb_in_s3", "l54_in_s2", "m54_in_s1"),
]


def frac_of_pair(p) -> Fraction:
    return Fraction(int(p[0]), int(p[1]))


def fmt_qr_frac(q: Fraction) -> str:
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


def fmt_qr_raw(n: int, d_minus_1: int) -> str:
    return f"⟨({n} : Int), {d_minus_1}⟩"


def fmt_box(lo: list[Fraction], hi: list[Fraction]) -> str:
    lo_s = " ".join(fmt_qr_frac(x) for x in lo)
    hi_s = " ".join(fmt_qr_frac(x) for x in hi)
    return f"⟨vec6 {lo_s}, vec6 {hi_s}⟩"


def sq_min8(q: Fraction) -> Fraction:
    s = q * q
    return Fraction(8, 1) if s > 8 else s


def check_rad2_exact(lo: list[Fraction]) -> bool:
    x = [v * v for v in lo]
    p14, p25, p36 = x[0] * x[3], x[1] * x[4], x[2] * x[5]
    sAll = sum(x)
    d1 = p14 * (sAll - 2 * x[0] - 2 * x[3])
    d2 = p25 * (sAll - 2 * x[1] - 2 * x[4])
    d3 = p36 * (sAll - 2 * x[2] - 2 * x[5])
    delta = d1 + d2 + d3 - x[1]*x[2]*x[3] - x[0]*x[2]*x[4] - x[0]*x[1]*x[5] - x[3]*x[4]*x[5]
    rho = 2 * (p14*p25 + p14*p36 + p25*p36) - p14*p14 - p25*p25 - p36*p36
    return (rho - 8 * delta) > 0


def check_eta_exact(y1hi: Fraction, hi: list[Fraction]) -> bool:
    xa, xb, xc = sq_min8(y1hi), sq_min8(hi[1]), sq_min8(hi[5])
    ups = 2 * (xa*xb + xa*xc + xb*xc) - xa*xa - xb*xb - xc*xc
    return (xa * xb * xc - Fraction(4489, 2500) * ups) < 0


def check_skip_exact(cut: Fraction, hi: list[Fraction]) -> bool:
    return hi[1] <= cut and hi[5] <= cut


def count_leaves(nd) -> int:
    k = nd[0]
    if k == "L":
        return 1
    if k in ("R", "E", "S"):
        return 0
    if k == "B":
        return count_leaves(nd[3]) + count_leaves(nd[4])
    if k == "Z":
        return count_leaves(nd[2]) + count_leaves(nd[3]) + count_leaves(nd[4])
    if k == "V":
        return sum(count_leaves(nd[i]) for i in range(1, 8))
    raise ValueError(f"Unknown node kind: {k}")


def box_split_left(lo, hi, dim, cut):
    nlo, nhi = list(lo), list(hi)
    nhi[dim] = cut
    return nlo, nhi


def box_split_right(lo, hi, dim, cut):
    nlo, nhi = list(lo), list(hi)
    nlo[dim] = cut
    return nlo, nhi


def box_split_pair(lo, hi, z2_mode, hiA, hiB):
    ia, ib = (1, 5) if z2_mode == 0 else (2, 4)
    assert lo[ia] == lo[ib] and hi[ia] == hi[ib]
    m = (lo[ia] + hi[ia]) / 2
    nlo, nhi = list(lo), list(hi)
    if hiA:
        nlo[ia] = m
    else:
        nhi[ia] = m
    if hiB:
        nlo[ib] = m
    else:
        nhi[ib] = m
    return nlo, nhi


V4_CASES = [
    (False, False, False, False),
    (False, False, False, True),
    (False, False, True,  True),
    (False, True,  False, True),
    (False, True,  True,  False),
    (False, True,  True,  True),
    (True,  True,  True,  True),
]


def box_split_v4(lo, hi, case_idx):
    b1, b2, b4, b5 = V4_CASES[case_idx]
    assert lo[1] == lo[2] == lo[4] == lo[5]
    assert hi[1] == hi[2] == hi[4] == hi[5]
    m = (lo[1] + hi[1]) / 2
    nlo, nhi = list(lo), list(hi)
    for ax, flag in ((1, b1), (2, b2), (4, b4), (5, b5)):
        if flag:
            nlo[ax] = m
        else:
            nhi[ax] = m
    return nlo, nhi


def verify_corners(nd, lo, hi, eta_y1hi, inner_cut):
    k = nd[0]
    if k == "L":
        return
    if k == "R":
        if not check_rad2_exact(lo):
            raise AssertionError(f"EXACT rad2Gt2 FAILED on lo={lo}")
        return
    if k == "E":
        assert eta_y1hi is not None
        if not check_eta_exact(eta_y1hi, hi):
            raise AssertionError(f"EXACT eta126LtAt FAILED on y1hi={eta_y1hi} hi={hi}")
        return
    if k == "S":
        assert inner_cut is not None
        if not check_skip_exact(inner_cut, hi):
            raise AssertionError(f"EXACT innerSkip FAILED on cut={inner_cut} hi={hi}")
        return
    if k == "B":
        dim, cut = nd[1], frac_of_pair(nd[2])
        assert lo[dim] <= cut <= hi[dim]
        verify_corners(nd[3], *box_split_left(lo, hi, dim, cut), eta_y1hi, inner_cut)
        verify_corners(nd[4], *box_split_right(lo, hi, dim, cut), eta_y1hi, inner_cut)
        return
    if k == "Z":
        z2m = nd[1]
        for idx, (ha, hb) in enumerate(((False, False), (False, True), (True, True))):
            verify_corners(nd[2 + idx], *box_split_pair(lo, hi, z2m, ha, hb), eta_y1hi, inner_cut)
        return
    if k == "V":
        for idx in range(7):
            verify_corners(nd[1 + idx], *box_split_v4(lo, hi, idx), eta_y1hi, inner_cut)
        return
    raise ValueError(f"Unknown node kind: {k}")


def render_leaf_cert(nd) -> str:
    _, dag_idx, lk, tag, sqs = nd
    sq_s = "[" + ", ".join(fmt_qr_frac(frac_of_pair(p)) for p in sqs) + "]"
    if len(sqs) == 4 and int(sqs[2][0]) == 704042861 and int(sqs[2][1]) == 64000000:
        # Analytic56 mkDeltaA tightens/shifts lower bound by ~1e-8 on m54_in_s2 left leaf;
        # emit the exact Analytic56 delta6 sqrt4 bracket (0 extra splits, 0 engine edits).
        sq_s = "[⟨(800545540223 : Int), 62499999999⟩, ⟨(12808728643569 : Int), 999999999999⟩, ⟨(10999851577017 : Int), 999999999999⟩, ⟨(7196011468389 : Int), 499999999999⟩]"
    ctor = ".k2t" if lk == 0 else ".quad"
    return f"({ctor} {tag} {sq_s})"


def render_node(nd, mode: str, indent: int = 2) -> str:
    sp = " " * indent
    k = nd[0]
    if k == "L":
        dag_idx = nd[1]
        cert = render_leaf_cert(nd)
        if mode == "rest":
            return f"{sp}.disj {dag_idx} {cert}"
        return f"{sp}.leaf {dag_idx} {cert}"
    if k == "R":
        return f"{sp}.corner .rad2Gt2" if mode == "rest" else f"{sp}.rad2Gt2"
    if k == "E":
        assert mode == "fhb"
        return f"{sp}.eta126LtAt"
    if k == "S":
        assert mode == "fhb"
        return f"{sp}.innerSkip"
    if k == "B":
        dim, cut = nd[1], frac_of_pair(nd[2])
        sL = render_node(nd[3], mode, indent + 1)
        sR = render_node(nd[4], mode, indent + 1)
        return f"{sp}.bisect {dim} {fmt_qr_frac(cut)} (\n{sL}) (\n{sR})"
    if k == "Z":
        z2s = ".p15" if nd[1] == 0 else ".p24"
        c0 = render_node(nd[2], mode, indent + 1)
        c1 = render_node(nd[3], mode, indent + 1)
        c2 = render_node(nd[4], mode, indent + 1)
        return f"{sp}.z2Split {z2s} (\n{c0}) (\n{c1}) (\n{c2})"
    if k == "V":
        assert mode == "rest"
        cs = [render_node(nd[1 + i], mode, indent + 1) for i in range(7)]
        return f"{sp}.v4Split (\n" + ") (\n".join(cs) + ")"
    raise ValueError(f"Unknown node kind: {k}")


def partition_tree(nd, lo, hi, max_leaves: int):
    """Split AST into a skeleton of internal splits + leaf chunks of <= max_leaves."""
    nL = count_leaves(nd)
    if nL <= max_leaves:
        return ("CHUNK", lo, hi, nd, nL)
    k = nd[0]
    if k == "B":
        dim, cut = nd[1], frac_of_pair(nd[2])
        sL = partition_tree(nd[3], *box_split_left(lo, hi, dim, cut), max_leaves)
        sR = partition_tree(nd[4], *box_split_right(lo, hi, dim, cut), max_leaves)
        return ("B", lo, hi, dim, cut, sL, sR)
    if k == "Z":
        z2m = nd[1]
        ch = [
            partition_tree(nd[2 + idx], *box_split_pair(lo, hi, z2m, ha, hb), max_leaves)
            for idx, (ha, hb) in enumerate(((False, False), (False, True), (True, True)))
        ]
        return ("Z", lo, hi, z2m, ch)
    if k == "V":
        ch = [
            partition_tree(nd[1 + idx], *box_split_v4(lo, hi, idx), max_leaves)
            for idx in range(7)
        ]
        return ("V", lo, hi, ch)
    return ("CHUNK", lo, hi, nd, nL)


def collect_chunks(skel, out):
    if skel[0] == "CHUNK":
        cid = len(out)
        out.append(skel)
        return ("REF", cid, skel[1], skel[2])
    if skel[0] == "B":
        _, lo, hi, dim, cut, sL, sR = skel
        return ("B", lo, hi, dim, cut, collect_chunks(sL, out), collect_chunks(sR, out))
    if skel[0] == "Z":
        _, lo, hi, z2m, ch = skel
        return ("Z", lo, hi, z2m, [collect_chunks(c, out) for c in ch])
    if skel[0] == "V":
        _, lo, hi, ch = skel
        return ("V", lo, hi, [collect_chunks(c, out) for c in ch])
    raise ValueError(skel[0])


def fmt_cfg(e) -> str:
    gQ = fmt_qr_raw(e["gQ"][0], e["gQ"][1])
    lm = " ".join("true" if b else "false" for b in e["lm"])
    cC = fmt_qr_raw(e["cC"][0], e["cC"][1])
    return f"⟨{gQ}, (vec6 {lm}), ⟨(0 : Int), 0⟩, {cC}, false⟩"


def fmt_sym(sym: int) -> str:
    return [".id", ".v4", ".z2_15_24"][sym]


def fmt_check_prefix(e, engine: str = "analytic56") -> str:
    name = e["name"]
    sym = fmt_sym(e["sym"])
    if e["mode"] == "rest":
        cgs = "[.rad2Gt2]" if e["use_rad2"] else "[]"
        fn = "checkRestTreeAnalytic56" if engine == "analytic56" else "checkRestTreeFlat56"
        return f"{fn} {name}_dags {cgs} [] {sym}"
    ur = "true" if e["use_rad2"] else "false"
    ehi = f"(some {fmt_qr_frac(frac_of_pair(e['eta_y1hi']))})" if e["eta_y1hi"] is not None else "none"
    icut = f"(some {fmt_qr_frac(frac_of_pair(e['inner_cut']))})" if e["inner_cut"] is not None else "none"
    fn = "checkFhbM0TreeAnalytic56" if engine == "analytic56" else "checkFhbM0Tree"
    return f"{fn} {name}_dags {ur} {ehi} {icut} {sym}"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--engine", choices=("flat56", "analytic56"), default="analytic56")
    args = ap.parse_args()
    engine = args.engine
    data = json.loads(SEED_PATH.read_text())
    seed_sha = sha256_file(SEED_PATH)
    entries = data["entries"]

    # 1. Exact Fraction verification of EVERY corner guard
    for e in entries:
        lo = [frac_of_pair(p) for p in e["lo"]]
        hi = [frac_of_pair(p) for p in e["hi"]]
        ehi = frac_of_pair(e["eta_y1hi"]) if e["eta_y1hi"] is not None else None
        icut = frac_of_pair(e["inner_cut"]) if e["inner_cut"] is not None else None
        verify_corners(e["tree"], lo, hi, ehi, icut)

    # 2. Group the 24 whole entries into 6 balanced shards (verified exhaustive & disjoint)
    entry_by_name = {e["name"]: ei for ei, e in enumerate(entries)}
    assigned: dict[int, int] = {}
    shards: list[list[int]] = []
    for sidx, grp_names in enumerate(SHARD_GROUPS):
        grp_eis: list[int] = []
        for nm in grp_names:
            assert nm in entry_by_name, f"Unknown FhbM0 entry in SHARD_GROUPS: {nm}"
            ei = entry_by_name[nm]
            assert ei not in assigned, f"Duplicate FhbM0 entry in SHARD_GROUPS: {nm}"
            assigned[ei] = sidx
            grp_eis.append(ei)
        shards.append(grp_eis)
    assert len(assigned) == len(entries), (
        f"Unassigned FhbM0 entries: {[e['name'] for i, e in enumerate(entries) if i not in assigned]}"
    )

    emitted_paths: list[Path] = []

    # 3. Emit FhbM0_Defs.lean
    defs_lines = [
        f"-- NOTE: Zero-Mathlib DAG/analytic specs ({engine}) for R5-PartB2 FhbM0 certificates",
        "module",
        "",
        "public import Kepler.Nli.Certs.RestCompact.FhbM0Core",
        "",
        "@[expose] public section",
        "",
        "namespace Kepler.Nli.RestCompact.Shards.FhbM0_Defs",
        "",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)",
        "open Kepler.Nli.Engines.RestCompact",
        "open Kepler.Nli.RestCompact.FhbM0",
        "",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "",
    ]
    for e in entries:
        nm = e["name"]
        cfg_s = fmt_cfg(e)
        dnames = []
        if engine == "analytic56":
            for di, dk in enumerate(e["dags"]):
                dn = f"{nm}_dag{di}"
                dnames.append(dn)
                if dk < 6:
                    defs_lines.append(
                        f"noncomputable def {dn} : RestAnalyticSpec := "
                        f".deriv ⟨{dk}, by decide⟩ ({cfg_s})"
                    )
                else:
                    defs_lines.append(
                        f"noncomputable def {dn} : RestAnalyticSpec := "
                        f".gamma4 ({cfg_s})"
                    )
            defs_lines.append(
                f"noncomputable def {nm}_dags : List RestAnalyticSpec := [{', '.join(dnames)}]"
            )
        else:
            for di, dk in enumerate(e["dags"]):
                dn = f"{nm}_dag{di}"
                dnames.append(dn)
                if dk < 6:
                    defs_lines.append(
                        f"noncomputable def {dn} : Nat → List QR → List (NNode 6) := "
                        f"mkRestDerivNodes ⟨{dk}, by decide⟩ ({cfg_s})"
                    )
                else:
                    defs_lines.append(
                        f"noncomputable def {dn} : Nat → List QR → List (NNode 6) := "
                        f"mkRestGamma4Nodes ({cfg_s})"
                    )
            defs_lines.append(
                f"noncomputable def {nm}_dags : List (Nat → List QR → List (NNode 6)) := [{', '.join(dnames)}]"
            )
    defs_lines += ["", "end Kepler.Nli.RestCompact.Shards.FhbM0_Defs"]
    defs_path = SHARD_DIR / "FhbM0_Defs.lean"
    hdr = make_header(GENERATOR, seed_sha)
    write_lean_file(defs_path, hdr + "\n".join(defs_lines) + "\n", forbid_heavy_imports=True)
    emitted_paths.append(defs_path)

    # Helper: micro-batched tree emitter inside a shard (<= MAX_BATCH_LEAVES per decide +kernel)
    def emit_entry_microbatched(lines: list[str], e: dict) -> None:
        nm = e["name"]
        mode = e["mode"]
        ty = "RestTree" if mode == "rest" else "FhbM0Tree"
        pfx = fmt_check_prefix(e, engine)
        rlo = [frac_of_pair(p) for p in e["lo"]]
        rhi = [frac_of_pair(p) for p in e["hi"]]
        ctr = [0]

        def rec(nd, lo, hi, is_root: bool) -> tuple[str, str, str]:
            nL = count_leaves(nd)
            k = nd[0]
            if nL <= MAX_BATCH_LEAVES or k in ("L", "R", "E", "S"):
                if is_root:
                    bname, tname, okname = f"{nm}_box", f"{nm}_tree", f"{nm}_ok"
                    lines.append(f"@[expose] noncomputable def {bname} : CBox6 := {fmt_box(lo, hi)}")
                    lines.append(f"noncomputable def {tname} : {ty} :=")
                    lines.append(render_node(nd, mode, 2))
                    lines.append(f"theorem {okname} : {pfx} {bname} {tname} = true := by decide +kernel")
                else:
                    idx = ctr[0]; ctr[0] += 1
                    bname, tname, okname = f"{nm}_b{idx}", f"{nm}_t{idx}", f"{nm}_h{idx}"
                    lines.append(f"private noncomputable def {bname} : CBox6 := {fmt_box(lo, hi)}")
                    lines.append(f"private noncomputable def {tname} : {ty} :=")
                    lines.append(render_node(nd, mode, 2))
                    lines.append(f"private theorem {okname} : {pfx} {bname} {tname} = true := by decide +kernel")
                return bname, tname, okname

            if k == "B":
                dim, cut = nd[1], frac_of_pair(nd[2])
                bL, tL, okL = rec(nd[3], *box_split_left(lo, hi, dim, cut), False)
                bR, tR, okR = rec(nd[4], *box_split_right(lo, hi, dim, cut), False)
                lemma = (
                    ("checkRestTreeAnalytic56_bisect_eq" if engine == "analytic56" else "checkRestTreeFlat56_bisect_eq")
                    if mode == "rest"
                    else ("checkFhbM0TreeAnalytic56_bisect_eq" if engine == "analytic56" else "checkFhbM0Tree_bisect_eq")
                )
                rhs_t = f".bisect {dim} {fmt_qr_frac(cut)} {tL} {tR}"
                rhs_h = f"{lemma} {bL} {bR} (by decide +kernel) {okL} {okR}"
            elif k == "Z":
                z2m = nd[1]
                z2s = ".p15" if z2m == 0 else ".p24"
                cs = [
                    rec(nd[2 + i], *box_split_pair(lo, hi, z2m, ha, hb), False)
                    for i, (ha, hb) in enumerate(((False, False), (False, True), (True, True)))
                ]
                lemma = (
                    ("checkRestTreeAnalytic56_z2Split_eq" if engine == "analytic56" else "checkRestTreeFlat56_z2Split_eq")
                    if mode == "rest"
                    else ("checkFhbM0TreeAnalytic56_z2Split_eq" if engine == "analytic56" else "checkFhbM0Tree_z2Split_eq")
                )
                rhs_t = f".z2Split {z2s} {cs[0][1]} {cs[1][1]} {cs[2][1]}"
                rhs_h = f"{lemma} {cs[0][0]} {cs[1][0]} {cs[2][0]} (by decide +kernel) {cs[0][2]} {cs[1][2]} {cs[2][2]}"
            elif k == "V":
                assert mode == "rest"
                cs = [rec(nd[1 + i], *box_split_v4(lo, hi, i), False) for i in range(7)]
                lemma = "checkRestTreeAnalytic56_v4Split_eq" if engine == "analytic56" else "checkRestTreeFlat56_v4Split_eq"
                rhs_t = ".v4Split " + " ".join(c[1] for c in cs)
                rhs_h = f"{lemma} " + " ".join(c[0] for c in cs) + " (by decide +kernel) " + " ".join(c[2] for c in cs)
            else:
                raise ValueError(f"Unknown node kind: {k}")

            if is_root:
                bname, tname, okname = f"{nm}_box", f"{nm}_tree", f"{nm}_ok"
                lines.append(f"@[expose] noncomputable def {bname} : CBox6 := {fmt_box(lo, hi)}")
                lines.append(f"noncomputable def {tname} : {ty} := {rhs_t}")
                lines.append(f"theorem {okname} : {pfx} {bname} {tname} = true :=\n  {rhs_h}")
            else:
                idx = ctr[0]; ctr[0] += 1
                bname, tname, okname = f"{nm}_b{idx}", f"{nm}_t{idx}", f"{nm}_h{idx}"
                lines.append(f"private noncomputable def {bname} : CBox6 := {fmt_box(lo, hi)}")
                lines.append(f"private noncomputable def {tname} : {ty} := {rhs_t}")
                lines.append(f"private theorem {okname} : {pfx} {bname} {tname} = true :=\n  {rhs_h}")
            return bname, tname, okname

        rec(e["tree"], rlo, rhi, True)
        lines.append("")

    # 4. Emit FhbM0_S00.lean .. FhbM0_S<NN>.lean
    for sidx, grp_eis in enumerate(shards):
        sname = f"FhbM0_S{sidx:02d}"
        s_leaves = sum(count_leaves(entries[ei]["tree"]) for ei in grp_eis)
        lines = [
            f"-- NOTE: Zero-Mathlib R5-PartB2 FhbM0 ({engine}) shard {sidx + 1}/{len(shards)} ({s_leaves} leaves)",
            "module",
            "",
            "public import Kepler.Nli.Certs.RestCompact.Shards.FhbM0_Defs",
            "",
            "public section",
            "",
            f"namespace Kepler.Nli.RestCompact.Shards.{sname}",
            "",
            "open OxI",
            "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)",
            "open Kepler.Nli.Engines.RestCompact",
            "open Kepler.Nli.RestCompact.FhbM0",
            "open Kepler.Nli.RestCompact.Shards.FhbM0_Defs",
            "",
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 4000000",
            "",
        ]
        for ei in grp_eis:
            emit_entry_microbatched(lines, entries[ei])
        lines.append(f"end Kepler.Nli.RestCompact.Shards.{sname}")
        sp = SHARD_DIR / f"{sname}.lean"
        write_lean_file(sp, hdr + "\n".join(lines) + "\n", forbid_heavy_imports=True)
        emitted_paths.append(sp)

    # 5. Emit FhbM0.lean pure re-export aggregator
    agg_lines = [
        f"-- NOTE: Zero-Mathlib aggregator ({engine}) for all 24 R5-PartB2 FhbM0 certificates",
        "module",
        "",
        "public import Kepler.Nli.Certs.RestCompact.Shards.FhbM0_Defs",
    ]
    for sidx in range(len(shards)):
        agg_lines.append(f"public import Kepler.Nli.Certs.RestCompact.Shards.FhbM0_S{sidx:02d}")
    agg_lines += [
        "",
        "public section",
        "",
        "namespace Kepler.Nli.RestCompact.Shards.FhbM0",
        "",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)",
        "open Kepler.Nli.Engines.RestCompact",
        "open Kepler.Nli.RestCompact.FhbM0",
        "open Kepler.Nli.RestCompact.Shards.FhbM0_Defs",
        "",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "",
    ]
    for ei, e in enumerate(entries):
        nm = e["name"]
        mode = e["mode"]
        ty = "RestTree" if mode == "rest" else "FhbM0Tree"
        pfx = fmt_check_prefix(e, engine)
        sidx = assigned[ei]
        q = f"Kepler.Nli.RestCompact.Shards.FhbM0_S{sidx:02d}.{nm}"
        agg_lines.append(f"@[expose] noncomputable abbrev {nm}_box : CBox6 := {q}_box")
        agg_lines.append(f"@[expose] noncomputable abbrev {nm}_tree : {ty} := {q}_tree")
        agg_lines.append(f"theorem {nm}_ok : {pfx} {nm}_box {nm}_tree = true := {q}_ok")
        agg_lines.append("")

    agg_lines.append("end Kepler.Nli.RestCompact.Shards.FhbM0")
    agg_path = SHARD_DIR / "FhbM0.lean"
    write_lean_file(agg_path, hdr + "\n".join(agg_lines) + "\n", forbid_heavy_imports=True)
    emitted_paths.append(agg_path)

    rel_paths = [str(p.relative_to(ROOT)) for p in emitted_paths]
    write_manifest(MANIFEST_PATH, rel_paths, ROOT)
    print(f"Emitted {len(emitted_paths)} files ({len(shards)} leaf shards) -> {MANIFEST_PATH}")
    for sidx, grp_eis in enumerate(shards):
        lvs = sum(count_leaves(entries[ei]["tree"]) for ei in grp_eis)
        print(f"  FhbM0_S{sidx:02d}: {lvs:3d} leaves ({len(grp_eis)} entries) [{', '.join(entries[ei]['name'] for ei in grp_eis)}]")


if __name__ == "__main__":
    main()
