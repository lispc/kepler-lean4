#!/usr/bin/env python3
"""Self-contained zero-Mathlib shard emitter for RM1 (6 M x S^5 Rest debts) and RM2 (B=0 HQ wing + 2D).

Reads compact JSON seeds from `./seeds/` relative to this script (ZERO hardcoded local paths!)
and deterministically emits zero-Mathlib shards under:
  `<out-lean>/Kepler/Nli/Masters/Shards/`

All emitted shards pass `codegen/lib/emit.py`'s strict safety gates:
- 3-line provenance header
- `forbid_heavy_imports=True` (ZERO Mathlib / SphereKit / LocalAuto* / Align* imports)
- `max_lines=2000`, zero forbidden tokens, balanced comments.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
SEEDS_DIR = SCRIPT_DIR / "seeds"

CORNER_NAMES = ["c0_0000", "c1_1000", "c2_face", "c2_vtx", "c2_opp", "c3_1110", "c4_1111"]
CORNER_WINGS = [
    (F(2), F(2), F(2), F(2)),
    (F(15397, 6250), F(2), F(2), F(2)),
    (F(15397, 6250), F(2), F(2), F(15397, 6250)),
    (F(15397, 6250), F(15397, 6250), F(2), F(2)),
    (F(15397, 6250), F(2), F(15397, 6250), F(2)),
    (F(15397, 6250), F(15397, 6250), F(15397, 6250), F(2)),
    (F(15397, 6250), F(15397, 6250), F(15397, 6250), F(15397, 6250)),
]

RM1_SEED_FILES = [
    "rm1_c0_hi_Q_L.json",
    "rm1_c0_hi_Q_H.json",
    "rm1_3848_c0.json",
    "rm2_wing_H_LH_B0.json",
    "rm2_wing_H_HH_B0.json",
    "rm2_8328_2d.json",
    "rm2_5400b_2d.json",
]

RM1_LO_SEED_FILES = [
    "rm1_c0_lo_Q_L.json",
    "rm1_c0_lo_Q_H.json",
]


def load_emit_lib(repo_root: Path):
    sys.path.insert(0, str(repo_root))
    from codegen.lib import emit as emit_lib
    return emit_lib


def compute_seeds_sha256(files: list[str] | None = None) -> str:
    h = hashlib.sha256()
    for fn in sorted(files if files is not None else RM1_SEED_FILES):
        p = SEEDS_DIR / fn
        h.update(p.name.encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes())
        h.update(b"\0")
    return h.hexdigest()


def qr_lit(val: F | str) -> str:
    f = val if isinstance(val, F) else F(val)
    return f"⟨({f.numerator} : Int), {f.denominator - 1}⟩"


def qr_sqrt_lit(s: str) -> str:
    f = F(int(s), 10**12)
    return f"⟨({f.numerator} : Int), {f.denominator - 1}⟩"


def vec6_qr(xs: list[str | F]) -> str:
    return "vec6 " + " ".join(qr_lit(x) for x in xs)


def vec6_bool(bs: list[bool]) -> str:
    return "vec6 " + " ".join("true" if b else "false" for b in bs)


def poly2d_lit(m1: str | F, m4: str | F, coeffs: list[str | F]) -> str:
    cs = list(coeffs)
    while len(cs) < 21:
        cs.append("0")
    return f"⟨{qr_lit(m1)}, {qr_lit(m4)}, " + ", ".join(qr_lit(x) for x in cs) + "⟩"


def build_tree(leaves_boxes: list[tuple[list[F], list[F]]], root_lo: list[F], root_hi: list[F], dims: list[int]):
    idxs = list(range(len(leaves_boxes)))

    def rec(cur_lo: list[F], cur_hi: list[F], cur_idxs: list[int]):
        if len(cur_idxs) == 1:
            idx = cur_idxs[0]
            lo, hi = leaves_boxes[idx]
            assert all(lo[k] <= cur_lo[k] and cur_hi[k] <= hi[k] for k in dims)
            return ("cert", idx)
        for k in dims:
            if cur_lo[k] == cur_hi[k]:
                continue
            cuts = set()
            for idx in cur_idxs:
                lo, hi = leaves_boxes[idx]
                if cur_lo[k] < hi[k] < cur_hi[k]:
                    cuts.add(hi[k])
            for c in sorted(cuts):
                left, right = [], []
                ok = True
                for idx in cur_idxs:
                    lo, hi = leaves_boxes[idx]
                    if hi[k] <= c:
                        left.append(idx)
                    elif lo[k] >= c:
                        right.append(idx)
                    else:
                        ok = False
                        break
                if ok and left and right:
                    l_hi = list(cur_hi); l_hi[k] = c
                    r_lo = list(cur_lo); r_lo[k] = c
                    return ("node", k, c, rec(cur_lo, l_hi, left), rec(r_lo, cur_hi, right))
        raise RuntimeError(f"Failed to split {len(cur_idxs)} leaves on {cur_lo}..{cur_hi}")

    return rec(root_lo, root_hi, idxs)


def fmt_tree(tr, indent: int = 0) -> str:
    if tr[0] == "cert":
        return f"(.cert {tr[1]})"
    _, dim, cut, l, r = tr
    if indent < 6:
        pad = "  " * (indent + 1)
        return (
            f"(.node {dim} {qr_lit(cut)}\n"
            f"{pad}{fmt_tree(l, indent + 1)}\n"
            f"{pad}{fmt_tree(r, indent + 1)})"
        )
    return f"(.node {dim} {qr_lit(cut)} {fmt_tree(l, indent + 1)} {fmt_tree(r, indent + 1)})"


def preorder_tree2ds(tr, lvs: list[dict]):
    order: list[dict] = []

    def walk(node):
        if node[0] == "cert":
            order.append(lvs[node[1]])
            return ("cert",)
        _, dim, cut, l, r = node
        return ("node", dim, cut, walk(l), walk(r))

    t2ds = walk(tr)
    assert len(order) == len(lvs)
    return t2ds, order


def fmt_tree2ds(tr, indent: int = 0) -> str:
    if tr[0] == "cert":
        return ".cert"
    _, dim, cut, l, r = tr
    if indent < 6:
        pad = "  " * (indent + 1)
        return (
            f"(.node {dim} {qr_lit(cut)}\n"
            f"{pad}{fmt_tree2ds(l, indent + 1)}\n"
            f"{pad}{fmt_tree2ds(r, indent + 1)})"
        )
    return f"(.node {dim} {qr_lit(cut)} {fmt_tree2ds(l, indent + 1)} {fmt_tree2ds(r, indent + 1)})"


def fold_app(names: list[str]) -> str:
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"({fold_app(names[:mid])} ++ {fold_app(names[mid:])})"


def fold_ok(lemma: str, names: list[str]) -> str:
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"{lemma} ({fold_ok(lemma, names[:mid])}) ({fold_ok(lemma, names[mid:])})"


def emit_rm1_rm2(out_lean_dir: Path, repo_root: Path) -> list[str]:
    emit_lib = load_emit_lib(repo_root)
    input_sha = compute_seeds_sha256()
    gen_name = "codegen/nli_masters/emit_rm1_rm2.py"
    shards_dir = out_lean_dir / "Kepler/Nli/Masters/Shards"
    shards_dir.mkdir(parents=True, exist_ok=True)
    mods: list[str] = []

    def write_shard(rel_name: str, body: str, note: str, sha: str | None = None) -> None:
        src = emit_lib.make_header(gen_name, sha if sha is not None else input_sha, note) + body
        emit_lib.assert_safe_lean_source(src, max_lines=2000, require_header=True, forbid_heavy_imports=True)
        (shards_dir / rel_name).write_text(src)
        mods.append("Kepler.Nli.Masters.Shards." + rel_name.removesuffix(".lean"))

    # =========================================================================
    # PART A: RM1 + RM2 Unified Config (`RM1_Cfg.lean`: RM1_Cfg + RM1_Lo_Cfg + RM2_Cfg)
    # =========================================================================
    rm1_ql = json.loads((SEEDS_DIR / "rm1_c0_hi_Q_L.json").read_text())
    rm1_qh = json.loads((SEEDS_DIR / "rm1_c0_hi_Q_H.json").read_text())
    rm1_38 = json.loads((SEEDS_DIR / "rm1_3848_c0.json").read_text())
    lo_sha = compute_seeds_sha256(RM1_SEED_FILES + RM1_LO_SEED_FILES)
    rm1_lo_ql = json.loads((SEEDS_DIR / "rm1_c0_lo_Q_L.json").read_text())
    rm1_lo_qh = json.loads((SEEDS_DIR / "rm1_c0_lo_Q_H.json").read_text())
    w_lh = json.loads((SEEDS_DIR / "rm2_wing_H_LH_B0.json").read_text())
    w_hh = json.loads((SEEDS_DIR / "rm2_wing_H_HH_B0.json").read_text())
    j_8328 = json.loads((SEEDS_DIR / "rm2_8328_2d.json").read_text())
    j_5400b = json.loads((SEEDS_DIR / "rm2_5400b_2d.json").read_text())

    cfg_lines = [
        "/- Zero-Mathlib unified configuration for RM1 (`RM1_Cfg`, `RM1_Lo_Cfg`) and RM2 (`RM2_Cfg`). -/",
        "import Kepler.Nli.OxCompact.Masters.WingConcavCore",
        "import Kepler.Nli.OxCompact.Masters.PJet2Core",
        "import Kepler.Nli.OxCompact.Masters.Bern2DCore",
        "import Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
        "",
        "namespace Kepler.Nli.Masters.Shards.RM1_Cfg",
        "",
        "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
        "open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
        "",
        "set_option autoImplicit false",
        "",
        f"noncomputable def polyHi_RM1_Q_L_0 : Poly2D := {poly2d_lit(rm1_ql['hi']['m1'], rm1_ql['hi']['m4'], rm1_ql['hi']['poly_coeffs'])}",
        f"noncomputable def cfgHi_RM1_Q_L_0 : Poly2DCfg := ⟨false, true, true, cdHi_Q_L, wLoQR, wLoQR, wLoQR, wLoQR, polyHi_RM1_Q_L_0⟩",
        f"noncomputable def polyHi_RM1_Q_H_0 : Poly2D := {poly2d_lit(rm1_qh['hi']['m1'], rm1_qh['hi']['m4'], rm1_qh['hi']['poly_coeffs'])}",
        f"noncomputable def cfgHi_RM1_Q_H_0 : Poly2DCfg := ⟨false, false, true, cdHi_Q_H, wLoQR, wLoQR, wLoQR, wLoQR, polyHi_RM1_Q_H_0⟩",
        "",
        "noncomputable def pHi_RM1_Q_L : Fin 7 → Poly2D",
        "  | ⟨0, _⟩ => polyHi_RM1_Q_L_0",
        "  | k => pHi_Q_L k",
        "",
        "noncomputable def pHi_RM1_Q_H : Fin 7 → Poly2D",
        "  | ⟨0, _⟩ => polyHi_RM1_Q_H_0",
        "  | k => pHi_Q_H k",
        "",
        f"noncomputable def poly_3848_0 : Poly2D := {poly2d_lit(rm1_38['m1'], rm1_38['m4'], rm1_38['poly_coeffs'])}",
        f"noncomputable def cfg_3848_Q_L_0 : Poly2DCfg := ⟨false, true, true, {qr_lit(rm1_38['cB'])}, wLoQR, wLoQR, wLoQR, wLoQR, poly_3848_0⟩",
        f"noncomputable def cfg_3848_Q_H_0 : Poly2DCfg := ⟨false, false, true, {qr_lit(rm1_38['cB'])}, wLoQR, wLoQR, wLoQR, wLoQR, poly_3848_0⟩",
        "",
        "/-- Check the 6 non-`c0` corners (`k = 1..6`) via exact rational 2D Bernstein positivity. -/",
        "def checkSliceNon0Corners (cdLo cdHi : QR) (pLo pHi : Fin 7 → Poly2D)",
        "    (hasBump : Bool) (cB cA cBb cC a1 b1 a4 b4 : QR) : Bool :=",
        "  let rLo := RatQ.ofQR cdLo; let rHi := RatQ.ofQR cdHi",
        "  let rB := RatQ.ofQR cB; let rA := RatQ.ofQR cA; let rBb := RatQ.ofQR cBb; let rC := RatQ.ofQR cC",
        "  let ra1 := RatQ.ofQR a1; let rb1 := RatQ.ofQR b1; let ra4 := RatQ.ofQR a4; let rb4 := RatQ.ofQR b4",
        "  let inB := rLo.leB rB && rB.leB rHi",
        "  let t : RatQ := if rLo.eqB rHi then RatQ.zero else RatQ.div (RatQ.sub rB rLo) (RatQ.sub rHi rLo)",
        "  inB && ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] : List (Fin 7)).all fun k =>",
        "    let pl := RPoly2D.ofPoly2D (pLo k); let ph := RPoly2D.ofPoly2D (pHi k)",
        "    pl.m1.eqB ph.m1 && pl.m4.eqB ph.m4 &&",
        "    checkRPoly2DBern ((RPoly2D.comb t pl ph).addSliceTerms hasBump rA rBb (cornerWSum k) rC) ra1 rb1 ra4 rb4",
        "",
        "end Kepler.Nli.Masters.Shards.RM1_Cfg",
        "",
        "namespace Kepler.Nli.Masters.Shards.RM1_Lo_Cfg",
        "",
        "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
        "open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
        "open Kepler.Nli.Masters.Shards.RM1_Cfg",
        "",
        "set_option autoImplicit false",
        "",
        f"noncomputable def polyLo_RM1_Q_L_0 : Poly2D := {poly2d_lit(rm1_lo_ql['lo']['m1'], rm1_lo_ql['lo']['m4'], rm1_lo_ql['lo']['poly_coeffs'])}",
        "noncomputable def cfgLo_RM1_Q_L_0 : Poly2DCfg := ⟨false, true, true, cdLo_Q_L, wLoQR, wLoQR, wLoQR, wLoQR, polyLo_RM1_Q_L_0⟩",
        f"noncomputable def polyLo_RM1_Q_H_0 : Poly2D := {poly2d_lit(rm1_lo_qh['lo']['m1'], rm1_lo_qh['lo']['m4'], rm1_lo_qh['lo']['poly_coeffs'])}",
        "noncomputable def cfgLo_RM1_Q_H_0 : Poly2DCfg := ⟨false, false, true, cdLo_Q_H, wLoQR, wLoQR, wLoQR, wLoQR, polyLo_RM1_Q_H_0⟩",
        "",
        "noncomputable def pLo_RM1_Q_L : Fin 7 → Poly2D",
        "  | ⟨0, _⟩ => polyLo_RM1_Q_L_0",
        "  | k => pLo_Q_L k",
        "",
        "noncomputable def pLo_RM1_Q_H : Fin 7 → Poly2D",
        "  | ⟨0, _⟩ => polyLo_RM1_Q_H_0",
        "  | k => pLo_Q_H k",
        "",
        "end Kepler.Nli.Masters.Shards.RM1_Lo_Cfg",
        "",
        "namespace Kepler.Nli.Masters.Shards.RM2_Cfg",
        "",
        "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
        "open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
        "",
        "set_option autoImplicit false",
        "",
    ]
    for wn, jw in [("H_LH_B0", w_lh), ("H_HH_B0", w_hh)]:
        cfg_lines.append(f"noncomputable def cfg_{wn} : OxDebtCfg := ⟨true, false, {vec6_bool(jw['lm_mask'])}, dZero, dZero, dZero, dZero⟩")
        cfg_lines.append(f"noncomputable def root_{wn} : CBox6 := ⟨{vec6_qr(jw['root_lo'])}, {vec6_qr(jw['root_hi'])}⟩")
    cfg_lines.append("")
    cfg_lines.append(f"noncomputable def poly_8328 : Poly2D := {poly2d_lit(j_8328['m1'], j_8328['m4'], j_8328['poly_coeffs'])}")
    cfg_lines.append(f"noncomputable def poly_5400b : Poly2D := {poly2d_lit(j_5400b['m1'], j_5400b['m4'], j_5400b['poly_coeffs'])}")
    cfg_lines.append("")
    for rname, lm1, lm4 in [("H_LH", "true", "false"), ("H_HH", "false", "false")]:
        for ci, w in enumerate(CORNER_WINGS):
            cfg_lines.append(
                f"noncomputable def cfg_8328_{rname}_{ci} : Poly2DCfg := "
                f"⟨true, {lm1}, {lm4}, dZero, {qr_lit(w[0])}, {qr_lit(w[1])}, {qr_lit(w[2])}, {qr_lit(w[3])}, poly_8328⟩"
            )
    cfg_lines.append("")
    for rname, lm1, lm4 in [
        ("H_LL", "true", "true"),
        ("H_HL", "false", "true"),
        ("H_LH", "true", "false"),
        ("H_HH", "false", "false"),
    ]:
        for ci, w in enumerate(CORNER_WINGS):
            cfg_lines.append(
                f"noncomputable def cfg_5400b_{rname}_{ci} : Poly2DCfg := "
                f"⟨true, {lm1}, {lm4}, dZero, {qr_lit(w[0])}, {qr_lit(w[1])}, {qr_lit(w[2])}, {qr_lit(w[3])}, poly_5400b⟩"
            )
    cfg_lines += ["", "end Kepler.Nli.Masters.Shards.RM2_Cfg", ""]
    write_shard("RM1_Cfg.lean", "\n".join(cfg_lines), "Zero-Mathlib unified RM1_Cfg + RM1_Lo_Cfg + RM2_Cfg", sha=lo_sha)

    # Helper to emit analytic `M2DAnalytic56Core` leaf shards + build O(N) stream tree namespace lines
    def emit_m2d_group(
        prefix: str,
        cfg_ns: str,
        items: list[tuple[str, str, str, list[F], list[F], list[dict]]],
        max_shard: int = 390,
        sub_sz: int = 30,
        inline_into_tree: bool = False,
        emit_hbatches: bool = True,
        sha: str | None = None,
        write_tree_file: bool = True,
    ) -> tuple[list[str], list[str]]:
        prepared: list[tuple[str, str, str, object, list[dict]]] = []
        for key, cfg_e, root_e, lo2, hi2, lvs in items:
            boxes = [([F(lf["lo"][0]), F(lf["lo"][1])], [F(lf["hi"][0]), F(lf["hi"][1])]) for lf in lvs]
            tr = build_tree(boxes, lo2, hi2, [0, 1])
            t2ds, ord_lvs = preorder_tree2ds(tr, lvs)
            prepared.append((key, cfg_e, root_e, t2ds, ord_lvs))

        def emit_batch_lines(lines: list[str], bname: str, okname: str, cfg_e: str, root_e: str, batch: list[dict]) -> None:
            subs = [batch[i : i + sub_sz] for i in range(0, len(batch), sub_sz)]
            if len(subs) == 1:
                lines.append(f"noncomputable def {bname} : List Leaf2D := [")
                for li, lf in enumerate(batch):
                    sep = "," if li + 1 < len(batch) else ""
                    sq = ", ".join(qr_sqrt_lit(x) for x in lf["sqrt"])
                    lines.append(
                        f"  ⟨{qr_lit(lf['lo'][0])}, {qr_lit(lf['lo'][1])}, "
                        f"{qr_lit(lf['hi'][0])}, {qr_lit(lf['hi'][1])}, {lf['sig']}, {sq}⟩{sep}"
                    )
                lines.append("]")
                lines.append(f"theorem {okname} : checkLeaf2DBatchAnalytic56 {cfg_e} {root_e} {bname} = true := by decide +kernel")
            else:
                for si, sub in enumerate(subs):
                    lines.append(f"private noncomputable def {bname}_p{si} : List Leaf2D := [")
                    for li, lf in enumerate(sub):
                        sep = "," if li + 1 < len(sub) else ""
                        sq = ", ".join(qr_sqrt_lit(x) for x in lf["sqrt"])
                        lines.append(
                            f"  ⟨{qr_lit(lf['lo'][0])}, {qr_lit(lf['lo'][1])}, "
                            f"{qr_lit(lf['hi'][0])}, {qr_lit(lf['hi'][1])}, {lf['sig']}, {sq}⟩{sep}"
                        )
                    lines.append("]")
                    lines.append(f"private theorem {okname}_p{si} : checkLeaf2DBatchAnalytic56 {cfg_e} {root_e} {bname}_p{si} = true := by decide +kernel")
                lines.append(f"noncomputable def {bname} : List Leaf2D := {fold_app([f'{bname}_p{i}' for i in range(len(subs))])}")
                lines.append(f"theorem {okname} : checkLeaf2DBatchAnalytic56 {cfg_e} {root_e} {bname} = true := {fold_ok('checkLeaf2DBatchAnalytic56_append', [f'{okname}_p{i}' for i in range(len(subs))])}")

        tname = f"{prefix}_Tree"
        shard_names: list[str] = []
        cert_chunks: dict[str, list[tuple[str | None, str, str]]] = {}

        if not inline_into_tree:
            all_chunks: list[tuple[str, str, str, int, list[dict]]] = []
            for key, cfg_e, root_e, _, ord_lvs in prepared:
                k = max(1, (len(ord_lvs) + max_shard - 1) // max_shard)
                csz = (len(ord_lvs) + k - 1) // k
                for bidx, off in enumerate(range(0, len(ord_lvs), csz)):
                    all_chunks.append((key, cfg_e, root_e, bidx, ord_lvs[off : off + csz]))
            packed: list[list[tuple[str, str, str, int, list[dict]]]] = []
            cur: list[tuple[str, str, str, int, list[dict]]] = []
            cur_n = 0
            for ch in all_chunks:
                n = len(ch[4])
                if cur and cur_n + n > max_shard:
                    packed.append(cur); cur = []; cur_n = 0
                cur.append(ch); cur_n += n
            if cur:
                packed.append(cur)

            for sk, group in enumerate(packed):
                sname = f"{prefix}_S{sk:02d}"
                shard_names.append(sname)
                tot_n = sum(len(x[4]) for x in group)
                lines = [
                    f"/- Zero-Mathlib `M2DAnalytic56` `SJet2` shard `{sname}` ({tot_n} leaves). -/",
                    "import Kepler.Nli.Masters.Shards.RM1_Cfg",
                    "import Kepler.Nli.OxCompact.Masters.M2DAnalytic56Core",
                    "",
                    f"namespace Kepler.Nli.Masters.Shards.{sname}",
                    "",
                    "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
                    "open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
                    f"open Kepler.Nli.Masters.Shards.{cfg_ns}",
                    "",
                    "set_option autoImplicit false",
                    "set_option maxRecDepth 500000",
                    "set_option maxHeartbeats 0",
                    "",
                ]
                for key, cfg_e, root_e, bidx, batch in group:
                    bname = f"b_{key}_{bidx}"
                    okname = f"ok_{key}_{bidx}"
                    cert_chunks.setdefault(key, []).append((sname, bname, okname))
                    emit_batch_lines(lines, bname, okname, cfg_e, root_e, batch)
                lines += ["", f"end Kepler.Nli.Masters.Shards.{sname}", ""]
                write_shard(f"{sname}.lean", "\n".join(lines), f"{sname} ({tot_n} analytic 2D leaves)", sha=sha)

        ns_lines = [
            f"namespace Kepler.Nli.Masters.Shards.{tname}",
            "",
            "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
            "open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
            f"open Kepler.Nli.Masters.Shards.{cfg_ns}",
            "",
            "set_option autoImplicit false",
            "set_option maxRecDepth 500000",
            "set_option maxHeartbeats 0",
            "",
        ]
        if inline_into_tree:
            for key, cfg_e, root_e, _, ord_lvs in prepared:
                bname = f"b_{key}_0"
                okname = f"ok_{key}_0"
                cert_chunks.setdefault(key, []).append((None, bname, okname))
                emit_batch_lines(ns_lines, bname, okname, cfg_e, root_e, ord_lvs)
            ns_lines.append("")
        for key, cfg_e, root_e, t2ds, _ in prepared:
            b_expr = "[" + ", ".join(
                (f"Kepler.Nli.Masters.Shards.{sn}.{bn}" if sn else bn)
                for sn, bn, _ in cert_chunks[key]
            ) + "]"
            ns_lines.append(f"noncomputable def batches_{key} : List (List Leaf2D) := {b_expr}")
            ns_lines.append(f"theorem hroot_{key} : checkCornerRoot2DB {cfg_e} {root_e} = true := by decide +kernel")
            ns_lines.append(f"noncomputable def tree_{key} : Tree2DS :=")
            ns_lines.append("  " + fmt_tree2ds(t2ds, 0))
            ns_lines.append(f"theorem htree_{key} : checkTree2DStream batches_{key} {root_e} tree_{key} = true := by decide +kernel")
            if emit_hbatches:
                hb_proof = "oxForallMem_nil"
                for sn, _, okn in reversed(cert_chunks[key]):
                    ref = f"Kepler.Nli.Masters.Shards.{sn}.{okn}" if sn else okn
                    hb_proof = f"(oxForallMem_cons {ref} {hb_proof})"
                ns_lines.append(
                    f"theorem hbatches_{key} : ∀ b ∈ batches_{key}, checkLeaf2DBatchAnalytic56 {cfg_e} {root_e} b = true := {hb_proof}"
                )
            ns_lines.append("")
        ns_lines += [f"end Kepler.Nli.Masters.Shards.{tname}", ""]
        if write_tree_file:
            tlines = [
                f"/- Zero-Mathlib `O(N)` preorder stream 2D cover trees for `{prefix}`. -/",
                "import Kepler.Nli.Masters.Shards.RM1_Cfg",
                "import Kepler.Nli.OxCompact.Masters.M2DAnalytic56Core",
            ] + [f"import Kepler.Nli.Masters.Shards.{sn}" for sn in shard_names] + [""] + ns_lines
            write_shard(f"{tname}.lean", "\n".join(tlines), f"{tname} O(N) stream cover trees", sha=sha)
        return shard_names, ns_lines

    rm1_items = [
        ("QL_c0_hi", "cfgHi_RM1_Q_L_0", "root2_Q_L",
         [F(rm1_ql["y1_lo"]), F(rm1_ql["y4_lo"])], [F(rm1_ql["y1_hi"]), F(rm1_ql["y4_hi"])],
         rm1_ql["hi"]["leaves"]),
        ("QH_c0_hi", "cfgHi_RM1_Q_H_0", "root2_Q_H",
         [F(rm1_qh["y1_lo"]), F(rm1_qh["y4_lo"])], [F(rm1_qh["y1_hi"]), F(rm1_qh["y4_hi"])],
         rm1_qh["hi"]["leaves"]),
        ("3848_QL", "cfg_3848_Q_L_0", "root2_Q_L",
         [F(rm1_38["regimes"]["Q_L"]["y1_lo"]), F(rm1_38["regimes"]["Q_L"]["y4_lo"])],
         [F(rm1_38["regimes"]["Q_L"]["y1_hi"]), F(rm1_38["regimes"]["Q_L"]["y4_hi"])],
         rm1_38["regimes"]["Q_L"]["leaves"]),
        ("3848_QH", "cfg_3848_Q_H_0", "root2_Q_H",
         [F(rm1_38["regimes"]["Q_H"]["y1_lo"]), F(rm1_38["regimes"]["Q_H"]["y4_lo"])],
         [F(rm1_38["regimes"]["Q_H"]["y1_hi"]), F(rm1_38["regimes"]["Q_H"]["y4_hi"])],
         rm1_38["regimes"]["Q_H"]["leaves"]),
    ]
    rm1_hi_shards, rm1_hi_ns = emit_m2d_group("RM1_M2D", "RM1_Cfg", rm1_items, max_shard=390, emit_hbatches=True, write_tree_file=False)

    rm1_lo_items = [
        ("QL_c0_lo", "cfgLo_RM1_Q_L_0", "root2_Q_L",
         [F(rm1_lo_ql["y1_lo"]), F(rm1_lo_ql["y4_lo"])], [F(rm1_lo_ql["y1_hi"]), F(rm1_lo_ql["y4_hi"])],
         rm1_lo_ql["lo"]["leaves"]),
        ("QH_c0_lo", "cfgLo_RM1_Q_H_0", "root2_Q_H",
         [F(rm1_lo_qh["y1_lo"]), F(rm1_lo_qh["y4_lo"])], [F(rm1_lo_qh["y1_hi"]), F(rm1_lo_qh["y4_hi"])],
         rm1_lo_qh["lo"]["leaves"]),
    ]
    rm1_lo_shards, rm1_lo_ns = emit_m2d_group("RM1_M2D_Lo", "RM1_Lo_Cfg", rm1_lo_items, max_shard=390, emit_hbatches=True, sha=lo_sha, write_tree_file=False)

    # RM1_M2D_Tree.lean: packed RM1_M2D_Tree + RM1_M2D_Lo_Tree + RM1_Bern
    rest5 = [
        ("BIX9455898160", F(0, 1), F(569, 100000)),
        ("6206775865", F(-609451, 100000000), F(142852, 10000000)),
        ("5653753305", F(-42, 1000), F(659, 10000)),
        ("ZTGIJCF4_0000", F(445813, 10000000), F(-560305, 10000000)),
    ]
    a1_l, b1_l = F(rm1_ql["y1_lo"]), F(rm1_ql["y1_hi"])
    a1_h, b1_h = F(rm1_qh["y1_lo"]), F(rm1_qh["y1_hi"])
    a4_q, b4_q = F(rm1_ql["y4_lo"]), F(rm1_ql["y4_hi"])
    rm1_bern_ns = [
        "namespace Kepler.Nli.Masters.Shards.RM1_Bern",
        "",
        "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
        "open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
        "open Kepler.Nli.Masters.Shards.RM1_Cfg",
        "open Kepler.Nli.Masters.Shards.RM1_Lo_Cfg",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "",
    ]
    for nm, cB, cC in rest5:
        rm1_bern_ns.append(
            f"theorem bern_{nm}_QL : checkSlice7Corners cdLo_Q_L cdHi_Q_L pLo_RM1_Q_L pHi_RM1_Q_L false "
            f"{qr_lit(cB)} dZero dZero {qr_lit(cC)} {qr_lit(a1_l)} {qr_lit(b1_l)} {qr_lit(a4_q)} {qr_lit(b4_q)} = true := by decide +kernel"
        )
        rm1_bern_ns.append(
            f"theorem bern_{nm}_QH : checkSlice7Corners cdLo_Q_H cdHi_Q_H pLo_RM1_Q_H pHi_RM1_Q_H false "
            f"{qr_lit(cB)} dZero dZero {qr_lit(cC)} {qr_lit(a1_h)} {qr_lit(b1_h)} {qr_lit(a4_q)} {qr_lit(b4_q)} = true := by decide +kernel"
        )
    cB_38, cC_38 = F(119482, 1000000), F(-161517, 1000000)
    rm1_bern_ns.append(
        f"theorem bern_3848804089_non0_QL : checkSliceNon0Corners cdLo_Q_L cdHi_Q_L pLo_Q_L pHi_Q_L false "
        f"{qr_lit(cB_38)} dZero dZero {qr_lit(cC_38)} {qr_lit(a1_l)} {qr_lit(b1_l)} {qr_lit(a4_q)} {qr_lit(b4_q)} = true := by decide +kernel"
    )
    rm1_bern_ns.append(
        f"theorem bern_3848804089_non0_QH : checkSliceNon0Corners cdLo_Q_H cdHi_Q_H pLo_Q_H pHi_Q_H false "
        f"{qr_lit(cB_38)} dZero dZero {qr_lit(cC_38)} {qr_lit(a1_h)} {qr_lit(b1_h)} {qr_lit(a4_q)} {qr_lit(b4_q)} = true := by decide +kernel"
    )
    rm1_bern_ns += ["", "end Kepler.Nli.Masters.Shards.RM1_Bern", ""]

    rm1_tree_lines = [
        "/- Zero-Mathlib packed RM1 cover trees (`RM1_M2D_Tree`, `RM1_M2D_Lo_Tree`) + exact 2D `RM1_Bern`. -/",
        "import Kepler.Nli.Masters.Shards.RM1_Cfg",
        "import Kepler.Nli.OxCompact.Masters.M2DAnalytic56Core",
    ] + [f"import Kepler.Nli.Masters.Shards.{sn}" for sn in rm1_hi_shards + rm1_lo_shards] + [""] + rm1_hi_ns + rm1_lo_ns + rm1_bern_ns
    write_shard("RM1_M2D_Tree.lean", "\n".join(rm1_tree_lines), "Packed RM1_M2D_Tree + RM1_M2D_Lo_Tree + RM1_Bern", sha=lo_sha)

    # =========================================================================
    # PART B: RM2 (H_HH_B0 1 packed leaf shard + Tree; H_LH_B0 + RM2_M2D + RM2_Bern packed!)
    # =========================================================================
    def emit_wing_batch_lines(lines: list[str], wn: str, batch: list[dict]) -> None:
        subs = [batch[i : i + 4] for i in range(0, len(batch), 4)]
        for si, sub in enumerate(subs):
            lines.append(f"private noncomputable def b{si} : List LeafD2 := [")
            for li, lf in enumerate(sub):
                sep = "," if li + 1 < len(sub) else ""
                lines.append(f"  ⟨{vec6_qr(lf['lo'])}, {vec6_qr(lf['hi'])}⟩{sep}")
            lines.append("]")
            lines.append(f"private theorem ok{si} : checkD2WingBatchAA1 cfg_{wn} root_{wn} b{si} = true := by decide +kernel")
        if len(subs) == 1:
            lines.append("noncomputable def leaves : List LeafD2 := b0")
            lines.append(f"theorem ok : checkD2WingBatchAA1 cfg_{wn} root_{wn} leaves = true := ok0")
        else:
            lines.append(f"noncomputable def leaves : List LeafD2 := {fold_app([f'b{i}' for i in range(len(subs))])}")
            lines.append(f"theorem ok : checkD2WingBatchAA1 cfg_{wn} root_{wn} leaves = true := {fold_ok('checkD2WingBatchAA1_append', [f'ok{i}' for i in range(len(subs))])}")

    # B1. H_HH_B0: all 377 leaves in 1 balanced shard (`RM2_Wing_H_HH_B0_S00`) + `RM2_Wing_H_HH_B0_Tree`
    wn_hh = "H_HH_B0"
    hh_leaves = w_hh["leaves"]
    hh_sname = f"RM2_Wing_{wn_hh}_S00"
    hh_slines = [
        f"/- Zero-Mathlib `FlatJet56` RM2 wing shard `{hh_sname}` ({len(hh_leaves)} 0-atan d2 leaves). -/",
        "import Kepler.Nli.Masters.Shards.RM1_Cfg",
        "import Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core",
        "",
        f"namespace Kepler.Nli.Masters.Shards.{hh_sname}",
        "",
        "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
        "open Kepler.Nli.Masters.Shards.RM2_Cfg",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 500000",
        "set_option maxHeartbeats 0",
        "",
    ]
    emit_wing_batch_lines(hh_slines, wn_hh, hh_leaves)
    hh_slines += ["", f"end Kepler.Nli.Masters.Shards.{hh_sname}", ""]
    write_shard(f"{hh_sname}.lean", "\n".join(hh_slines), f"RM2 wing {wn_hh} consolidated shard ({len(hh_leaves)} leaves)")

    hh_tname = f"RM2_Wing_{wn_hh}_Tree"
    rlo = [F(x) for x in w_hh["root_lo"]]
    rhi = [F(x) for x in w_hh["root_hi"]]
    boxes = [([F(x) for x in lf["lo"]], [F(x) for x in lf["hi"]]) for lf in hh_leaves]
    tr_hh = build_tree(boxes, rlo, rhi, list(range(6)))
    hh_tlines = [
        f"/- Zero-Mathlib cover tree for RM2 wing `{wn_hh}` ({len(hh_leaves)} leaves). -/",
        "import Kepler.Nli.Masters.Shards.RM1_Cfg",
        "import Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core",
        "import Kepler.Nli.Engines.FlatJet56.Core",
        "import Kepler.Nli.OxCompact.Masters.PlainTreeBatch",
        f"import Kepler.Nli.Masters.Shards.{hh_sname}",
        "",
        f"namespace Kepler.Nli.Masters.Shards.{hh_tname}",
        "",
        "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
        "open Kepler.Nli.Engines.FlatJet56",
        "open Kepler.Nli.Masters.Shards.RM2_Cfg",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 500000",
        "set_option maxHeartbeats 0",
        "",
        f"noncomputable def batches : List (List LeafD2) := [Kepler.Nli.Masters.Shards.{hh_sname}.leaves]",
    ]
    def tree_size_rm2(node) -> int:
        return 1 if node[0] == "cert" else tree_size_rm2(node[3]) + tree_size_rm2(node[4])
    sub_defs_r: list[str] = []
    sub_thms_r: list[str] = []
    sub_cnt_r = [0]
    def split_tree_rm2(node, cur_lo: list[F], cur_hi: list[F], depth: int = 0) -> tuple[str, str]:
        if node[0] == "cert" or tree_size_rm2(node) <= 220:
            idx = sub_cnt_r[0]
            sub_cnt_r[0] += 1
            sub_defs_r.append(f"private noncomputable def subT_{idx} : CompactTree :=")
            sub_defs_r.append("  " + fmt_tree(node, 4))
            bexpr = f"⟨{vec6_qr(cur_lo)}, {vec6_qr(cur_hi)}⟩"
            sub_thms_r.append(
                f"private theorem hsub_{idx} : checkPlainTree boxArr {bexpr} subT_{idx} = true := by decide +kernel"
            )
            return f"subT_{idx}", f"hsub_{idx}"
        _, dim, cut, l, r = node
        l_hi = list(cur_hi); l_hi[dim] = cut
        r_lo = list(cur_lo); r_lo[dim] = cut
        tl, hl = split_tree_rm2(l, cur_lo, l_hi, depth + 1)
        tr_s, hr = split_tree_rm2(r, r_lo, cur_hi, depth + 1)
        bl_e = f"⟨{vec6_qr(cur_lo)}, {vec6_qr(l_hi)}⟩"
        br_e = f"⟨{vec6_qr(r_lo)}, {vec6_qr(cur_hi)}⟩"
        pad = "  " * (depth + 1)
        t_expr = f"(.node {dim} {qr_lit(cut)}\n{pad}{tl}\n{pad}{tr_s})"
        h_expr = f"(checkPlainTree_node_eq {bl_e} {br_e}\n{pad}{hl}\n{pad}{hr})"
        return t_expr, h_expr
    hh_tlines.append("private noncomputable def boxArr : Array CBox6 := (batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray")
    tree_expr, htree_expr = split_tree_rm2(tr_hh, rlo, rhi, 0)
    hh_tlines.extend(sub_defs_r)
    hh_tlines.append("noncomputable def tree : CompactTree :=")
    hh_tlines.append("  " + tree_expr)
    hh_tlines.extend(sub_thms_r)
    hh_tlines.append(f"theorem htree : checkPlainTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root_{wn_hh} tree = true :=")
    hh_tlines.append("  " + htree_expr)
    hh_tlines += [
        f"theorem hbatches : ∀ b ∈ batches, checkD2WingBatchAA1 cfg_{wn_hh} root_{wn_hh} b = true := (fj56ForallMem_cons Kepler.Nli.Masters.Shards.{hh_sname}.ok fj56ForallMem_nil)",
        f"theorem hrootB : checkD2WingRootB cfg_{wn_hh} root_{wn_hh} = true := by decide +kernel",
        "",
        f"end Kepler.Nli.Masters.Shards.{hh_tname}",
        "",
    ]
    write_shard(f"{hh_tname}.lean", "\n".join(hh_tlines), f"RM2 wing {wn_hh} cover tree")

    # B2. Packed `RM2_Wing_H_LH_B0_Tree.lean`: inlined H_LH_B0 wing + RM2_M2D_Tree + RM2_Bern
    wn_lh = "H_LH_B0"
    lh_leaves = w_lh["leaves"]
    lh_rlo = [F(x) for x in w_lh["root_lo"]]
    lh_rhi = [F(x) for x in w_lh["root_hi"]]
    lh_boxes = [([F(x) for x in lf["lo"]], [F(x) for x in lf["hi"]]) for lf in lh_leaves]
    tr_lh = build_tree(lh_boxes, lh_rlo, lh_rhi, list(range(6)))

    rm2_m2d_items = []
    for rname, root2_e in [("H_LH", "root2_H_LH_neg"), ("H_HH", "root2_H_HH_neg")]:
        reg = j_8328["regimes"][rname]
        lo2 = [F(reg["y1_lo"]), F(reg["y4_lo"])]
        hi2 = [F(reg["y1_hi"]), F(reg["y4_hi"])]
        for ci, cname in enumerate(CORNER_NAMES):
            rm2_m2d_items.append((f"8328_{rname}_{ci}", f"cfg_8328_{rname}_{ci}", root2_e, lo2, hi2, reg["corners"][cname]["leaves"]))
    for rname, root2_e in [
        ("H_LL", "root2_H_LL"), ("H_HL", "root2_H_HL"),
        ("H_LH", "root2_H_LH_neg"), ("H_HH", "root2_H_HH_neg"),
    ]:
        reg = j_5400b["regimes"][rname]
        lo2 = [F(reg["y1_lo"]), F(reg["y4_lo"])]
        hi2 = [F(reg["y1_hi"]), F(reg["y4_hi"])]
        for ci, cname in enumerate(CORNER_NAMES):
            rm2_m2d_items.append((f"5400b_{rname}_{ci}", f"cfg_5400b_{rname}_{ci}", root2_e, lo2, hi2, reg["corners"][cname]["leaves"]))
    _, rm2_m2d_ns = emit_m2d_group("RM2_M2D", "RM2_Cfg", rm2_m2d_items, inline_into_tree=True, emit_hbatches=True, write_tree_file=False)

    lh_tname = f"RM2_Wing_{wn_lh}_Tree"
    lh_lines = [
        f"/- Zero-Mathlib packed RM2 fast shard: inlined `{wn_lh}` wing ({len(lh_leaves)}L) + `RM2_M2D_Tree` + `RM2_Bern`. -/",
        "import Kepler.Nli.Masters.Shards.RM1_Cfg",
        "import Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core",
        "import Kepler.Nli.Engines.FlatJet56.Core",
        "import Kepler.Nli.OxCompact.Masters.M2DAnalytic56Core",
        "",
        f"namespace Kepler.Nli.Masters.Shards.{lh_tname}",
        "",
        "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
        "open Kepler.Nli.Engines.FlatJet56",
        "open Kepler.Nli.Masters.Shards.RM2_Cfg",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 500000",
        "set_option maxHeartbeats 0",
        "",
    ]
    emit_wing_batch_lines(lh_lines, wn_lh, lh_leaves)
    lh_lines += [
        "",
        "noncomputable def batches : List (List LeafD2) := [leaves]",
        "noncomputable def tree : CompactTree :=",
        "  " + fmt_tree(tr_lh, 0),
        f"theorem htree : checkPlainTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root_{wn_lh} tree = true := by decide +kernel",
        f"theorem hbatches : ∀ b ∈ batches, checkD2WingBatchAA1 cfg_{wn_lh} root_{wn_lh} b = true := (fj56ForallMem_cons ok fj56ForallMem_nil)",
        f"theorem hrootB : checkD2WingRootB cfg_{wn_lh} root_{wn_lh} = true := by decide +kernel",
        "",
        f"end Kepler.Nli.Masters.Shards.{lh_tname}",
        "",
    ] + rm2_m2d_ns + [
        "namespace Kepler.Nli.Masters.Shards.RM2_Bern",
        "",
        "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
        "open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "",
        f"theorem bern_8328_H_LL : checkSlice7Corners cdLo_H_LL cdHi_H_LL pLo_H_LL pHi_H_LL true dZero dZero dZero dZero {qr_lit(a1_l)} {qr_lit(b1_l)} {qr_lit(a1_l)} {qr_lit(b1_l)} = true := by decide +kernel",
        f"theorem bern_8328_H_HL : checkSlice7Corners cdLo_H_HL cdHi_H_HL pLo_H_HL pHi_H_HL true dZero dZero dZero dZero {qr_lit(a1_h)} {qr_lit(b1_h)} {qr_lit(a1_l)} {qr_lit(b1_l)} = true := by decide +kernel",
        "",
        "end Kepler.Nli.Masters.Shards.RM2_Bern",
        "",
    ]
    write_shard(f"{lh_tname}.lean", "\n".join(lh_lines), f"Packed RM2 {wn_lh} wing + RM2_M2D_Tree + RM2_Bern")

    return mods


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-lean", type=Path, required=True)
    ap.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    args = ap.parse_args()
    mods = emit_rm1_rm2(args.out_lean, args.repo_root)
    print(f"Emitted {len(mods)} RM1+RM2 zero-Mathlib shard modules:")
    for m in mods:
        print(" ", m)
    return 0


if __name__ == "__main__":
    sys.exit(main())
