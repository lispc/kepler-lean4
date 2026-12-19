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


def fold_app(names: list[str]) -> str:
    if len(names) == 1:
        return names[0]
    return f"({names[0]} ++ {fold_app(names[1:])})"


def fold_ok(lemma: str, names: list[str]) -> str:
    if len(names) == 1:
        return names[0]
    return f"{lemma} {names[0]} ({fold_ok(lemma, names[1:])})"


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
    # PART A: RM1 (Joint c0_0000.hi on Q_L & Q_H + 3848804089 2D c0_0000)
    # =========================================================================
    rm1_ql = json.loads((SEEDS_DIR / "rm1_c0_hi_Q_L.json").read_text())
    rm1_qh = json.loads((SEEDS_DIR / "rm1_c0_hi_Q_H.json").read_text())
    rm1_38 = json.loads((SEEDS_DIR / "rm1_3848_c0.json").read_text())

    cfg_lines = [
        "/- Zero-Mathlib configuration for RM1 (joint Pilot-1 Q_L/Q_H c0_hi + 3848804089 c0). -/",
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
    ]
    write_shard("RM1_Cfg.lean", "\n".join(cfg_lines), "Zero-Mathlib RM1_Cfg")

    # Helper to emit PJet 2 leaf shards + tree for a list of (cert_key, cfg_expr, root_expr, lo2, hi2, leaves)
    def emit_m2d_group(
        prefix: str,
        cfg_mod: str,
        items: list[tuple[str, str, str, list[F], list[F], list[dict]]],
        bsize: int = 50,
        emit_hbatches: bool = False,
        sha: str | None = None,
    ):
        all_chunks: list[tuple[str, str, str, int, list[dict]]] = []
        cert_chunks: dict[str, list[tuple[str, str, str]]] = {}
        for key, cfg_e, root_e, _, _, lvs in items:
            for bidx, off in enumerate(range(0, len(lvs), bsize)):
                all_chunks.append((key, cfg_e, root_e, bidx, lvs[off : off + bsize]))
        packed: list[list[tuple[str, str, str, int, list[dict]]]] = []
        cur: list[tuple[str, str, str, int, list[dict]]] = []
        cur_n = 0
        for ch in all_chunks:
            n = len(ch[4])
            if cur and cur_n + n > 55:
                packed.append(cur); cur = []; cur_n = 0
            cur.append(ch); cur_n += n
        if cur:
            packed.append(cur)

        shard_names: list[str] = []
        for sk, group in enumerate(packed):
            sname = f"{prefix}_S{sk:02d}"
            shard_names.append(sname)
            tot_n = sum(len(x[4]) for x in group)
            lines = [
                f"/- Zero-Mathlib `FlatCoreV2` `SJet2` shard `{sname}` ({tot_n} leaves). -/",
                f"import Kepler.Nli.Masters.Shards.{cfg_mod}",
                "import Kepler.Nli.OxCompact.Masters.PJet2Flat56Core",
                "",
                f"namespace Kepler.Nli.Masters.Shards.{sname}",
                "",
                "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
                "open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
                f"open Kepler.Nli.Masters.Shards.{cfg_mod}",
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
                sub_sz = 10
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
                    lines.append(f"theorem {okname} : checkLeaf2DBatchFlat56 {cfg_e} {root_e} {bname} = true := by decide +kernel")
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
                        lines.append(f"private theorem {okname}_p{si} : checkLeaf2DBatchFlat56 {cfg_e} {root_e} {bname}_p{si} = true := by decide +kernel")
                    lines.append(f"noncomputable def {bname} : List Leaf2D := {fold_app([f'{bname}_p{i}' for i in range(len(subs))])}")
                    lines.append(f"theorem {okname} : checkLeaf2DBatchFlat56 {cfg_e} {root_e} {bname} = true := {fold_ok('checkLeaf2DBatchFlat56_append', [f'{okname}_p{i}' for i in range(len(subs))])}")
            lines += ["", f"end Kepler.Nli.Masters.Shards.{sname}", ""]
            write_shard(f"{sname}.lean", "\n".join(lines), f"{sname} ({tot_n} 2D leaves)", sha=sha)

        # Tree shard
        tname = f"{prefix}_Tree"
        tlines = [
            f"/- Zero-Mathlib 2D cover trees for `{prefix}`. -/",
            f"import Kepler.Nli.Masters.Shards.{cfg_mod}",
            "import Kepler.Nli.OxCompact.Masters.PJet2Flat56Core",
        ]
        for sn in shard_names:
            tlines.append(f"import Kepler.Nli.Masters.Shards.{sn}")
        tlines += [
            "",
            f"namespace Kepler.Nli.Masters.Shards.{tname}",
            "",
            "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
            "open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
            f"open Kepler.Nli.Masters.Shards.{cfg_mod}",
            "",
            "set_option autoImplicit false",
            "set_option maxRecDepth 500000",
            "set_option maxHeartbeats 0",
            "",
        ]
        need_tree2d_batch = any(len(lvs) > 250 for _, _, _, _, _, lvs in items)
        if need_tree2d_batch:
            tlines += [
                "private theorem cbox2_ext {a b : CBox2}",
                "    (h : ((a.lo 0 == b.lo 0) && (a.lo 1 == b.lo 1) && (a.hi 0 == b.hi 0) && (a.hi 1 == b.hi 1)) = true) :",
                "    a = b := by",
                "  cases a with | mk al ah =>",
                "  cases b with | mk bl bh =>",
                "  simp only [Bool.and_eq_true, beq_iff_eq] at h",
                "  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h",
                "  congr 1",
                "  · funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1",
                "  · funext i; match i with | ⟨0, _⟩ => exact h2 | ⟨1, _⟩ => exact h3",
                "",
                "private theorem checkTree2D_node_eq {certBoxes : Array CBox2} {cur bL bR : CBox2}",
                "    {d : Fin 2} {c : QR} {l r : Tree2D}",
                "    (hL : box2SplitLeft cur d c = bL) (hR : box2SplitRight cur d c = bR)",
                "    (hl : checkTree2D certBoxes bL l = true) (hr : checkTree2D certBoxes bR r = true) :",
                "    checkTree2D certBoxes cur (.node d c l r) = true := by",
                "  unfold checkTree2D; rw [hL, hR, hl, hr]; rfl",
                "",
            ]
        def _t2_size(node) -> int:
            return 1 if node[0] == "cert" else _t2_size(node[3]) + _t2_size(node[4])
        def _cbox2_lit(lo2: list[F], hi2: list[F]) -> str:
            return f"⟨vec2 {qr_lit(lo2[0])} {qr_lit(lo2[1])}, vec2 {qr_lit(hi2[0])} {qr_lit(hi2[1])}⟩"
        for key, cfg_e, root_e, lo2, hi2, lvs in items:
            boxes = [([F(lf["lo"][0]), F(lf["lo"][1])], [F(lf["hi"][0]), F(lf["hi"][1])]) for lf in lvs]
            tr = build_tree(boxes, lo2, hi2, [0, 1])
            b_expr = "[" + ", ".join(f"Kepler.Nli.Masters.Shards.{sn}.{bn}" for sn, bn, _ in cert_chunks[key]) + "]"
            tlines.append(f"noncomputable def batches_{key} : List (List Leaf2D) := {b_expr}")
            tlines.append(f"theorem hroot_{key} : checkCornerRoot2DB {cfg_e} {root_e} = true := by decide +kernel")
            if len(lvs) <= 250:
                tlines.append(f"noncomputable def tree_{key} : Tree2D :=")
                tlines.append("  " + fmt_tree(tr, 0))
                tlines.append(f"theorem htree_{key} : checkTree2D ((batches_{key}.flatten.map leaf2DBox).toArray) {root_e} tree_{key} = true := by decide +kernel")
            else:
                arr_nm = f"boxArr_{key}"
                tlines.append(f"private noncomputable def {arr_nm} : Array CBox2 := (batches_{key}.flatten.map leaf2DBox).toArray")
                sub_idx = [0]
                def _emit_t2_rec(node, cur_lo: list[F], cur_hi: list[F], is_root: bool) -> tuple[str, str, str]:
                    cur_lit = root_e if is_root else _cbox2_lit(cur_lo, cur_hi)
                    if _t2_size(node) <= 220 or node[0] == "cert":
                        k = sub_idx[0]; sub_idx[0] += 1
                        tnm = f"tree_{key}" if is_root else f"tree_{key}_s{k}"
                        hnm = f"htree_{key}" if is_root else f"htree_{key}_s{k}"
                        vis = "" if is_root else "private "
                        tlines.append(f"{vis}noncomputable def {tnm} : Tree2D :=")
                        tlines.append("  " + fmt_tree(node, 0))
                        tlines.append(f"{vis}theorem {hnm} : checkTree2D {arr_nm} {cur_lit} {tnm} = true := by decide +kernel")
                        return cur_lit, tnm, hnm
                    _, dim, cut, l_node, r_node = node
                    lo_l, hi_l = list(cur_lo), list(cur_hi); hi_l[dim] = cut
                    lo_r, hi_r = list(cur_lo), list(cur_hi); lo_r[dim] = cut
                    bL_lit, tL, hL = _emit_t2_rec(l_node, lo_l, hi_l, False)
                    bR_lit, tR, hR = _emit_t2_rec(r_node, lo_r, hi_r, False)
                    k = sub_idx[0]; sub_idx[0] += 1
                    tnm = f"tree_{key}" if is_root else f"tree_{key}_s{k}"
                    hnm = f"htree_{key}" if is_root else f"htree_{key}_s{k}"
                    vis = "" if is_root else "private "
                    tlines.append(f"{vis}noncomputable def {tnm} : Tree2D := .node {dim} {qr_lit(cut)} {tL} {tR}")
                    arr_ty = f"((batches_{key}.flatten.map leaf2DBox).toArray)" if is_root else arr_nm
                    tlines.append(f"{vis}theorem {hnm} : checkTree2D {arr_ty} {cur_lit} {tnm} = true :=")
                    tlines.append(f"  checkTree2D_node_eq (bL := {bL_lit}) (bR := {bR_lit}) (cbox2_ext (by decide +kernel)) (cbox2_ext (by decide +kernel)) {hL} {hR}")
                    return cur_lit, tnm, hnm
                _emit_t2_rec(tr, lo2, hi2, True)
            if emit_hbatches:
                oks = [f"Kepler.Nli.Masters.Shards.{sn}.{okn}" for sn, _, okn in cert_chunks[key]]
                tlines.append(f"theorem hbatches_{key} : ∀ b ∈ batches_{key}, checkLeaf2DBatchFlat56 {cfg_e} {root_e} b = true := by")
                tlines.append(f"  intro b hb; simp only [batches_{key}, List.mem_cons, List.not_mem_nil, or_false] at hb")
                if len(oks) == 1:
                    tlines.append(f"  subst hb; exact {oks[0]}")
                else:
                    pats = " | ".join(["rfl"] * len(oks))
                    tlines.append(f"  rcases hb with {pats}")
                    for okn in oks:
                        tlines.append(f"  · exact {okn}")
            tlines.append("")
        tlines += [f"end Kepler.Nli.Masters.Shards.{tname}", ""]
        write_shard(f"{tname}.lean", "\n".join(tlines), f"{tname} cover trees", sha=sha)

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
    emit_m2d_group("RM1_M2D", "RM1_Cfg", rm1_items, bsize=50)

    # RM1 c0_0000.lo dedicated polynomial + PJet2 shards (independent of M2DCfg's OXLZLEZ corridor)
    lo_sha = compute_seeds_sha256(RM1_SEED_FILES + RM1_LO_SEED_FILES)
    rm1_lo_ql = json.loads((SEEDS_DIR / "rm1_c0_lo_Q_L.json").read_text())
    rm1_lo_qh = json.loads((SEEDS_DIR / "rm1_c0_lo_Q_H.json").read_text())
    lo_cfg_lines = [
        "/- Zero-Mathlib c0_0000.lo configuration for RM1 (decoupled from M2DCfg OXLZLEZ corridor). -/",
        "import Kepler.Nli.Masters.Shards.RM1_Cfg",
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
    ]
    write_shard("RM1_Lo_Cfg.lean", "\n".join(lo_cfg_lines), "Zero-Mathlib RM1_Lo_Cfg", sha=lo_sha)

    rm1_lo_items = [
        ("QL_c0_lo", "cfgLo_RM1_Q_L_0", "root2_Q_L",
         [F(rm1_lo_ql["y1_lo"]), F(rm1_lo_ql["y4_lo"])], [F(rm1_lo_ql["y1_hi"]), F(rm1_lo_ql["y4_hi"])],
         rm1_lo_ql["lo"]["leaves"]),
        ("QH_c0_lo", "cfgLo_RM1_Q_H_0", "root2_Q_H",
         [F(rm1_lo_qh["y1_lo"]), F(rm1_lo_qh["y4_lo"])], [F(rm1_lo_qh["y1_hi"]), F(rm1_lo_qh["y4_hi"])],
         rm1_lo_qh["lo"]["leaves"]),
    ]
    emit_m2d_group("RM1_M2D_Lo", "RM1_Lo_Cfg", rm1_lo_items, bsize=50, emit_hbatches=True, sha=lo_sha)

    # RM1_Bern.lean: all 5 Rest debts' 7-corner checks + 3848 non-0 6-corner checks on Q_L & Q_H
    rest5 = [
        ("5814748276", F(522841, 100000000), F(-127562, 100000000)),
        ("BIX9455898160", F(0, 1), F(569, 100000)),
        ("6206775865", F(-609451, 100000000), F(142852, 10000000)),
        ("5653753305", F(-42, 1000), F(659, 10000)),
        ("ZTGIJCF4_0000", F(445813, 10000000), F(-560305, 10000000)),
    ]
    a1_l, b1_l = F(rm1_ql["y1_lo"]), F(rm1_ql["y1_hi"])
    a1_h, b1_h = F(rm1_qh["y1_lo"]), F(rm1_qh["y1_hi"])
    a4_q, b4_q = F(rm1_ql["y4_lo"]), F(rm1_ql["y4_hi"])
    blines = [
        "/- Zero-Mathlib exact rational 2D Bernstein checks for all 6 RM1 Rest debts. -/",
        "import Kepler.Nli.Masters.Shards.RM1_Lo_Cfg",
        "",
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
        blines.append(
            f"theorem bern_{nm}_QL : checkSlice7Corners cdLo_Q_L cdHi_Q_L pLo_RM1_Q_L pHi_RM1_Q_L false "
            f"{qr_lit(cB)} dZero dZero {qr_lit(cC)} {qr_lit(a1_l)} {qr_lit(b1_l)} {qr_lit(a4_q)} {qr_lit(b4_q)} = true := by decide +kernel"
        )
        blines.append(
            f"theorem bern_{nm}_QH : checkSlice7Corners cdLo_Q_H cdHi_Q_H pLo_RM1_Q_H pHi_RM1_Q_H false "
            f"{qr_lit(cB)} dZero dZero {qr_lit(cC)} {qr_lit(a1_h)} {qr_lit(b1_h)} {qr_lit(a4_q)} {qr_lit(b4_q)} = true := by decide +kernel"
        )
    cB_38, cC_38 = F(119482, 1000000), F(-161517, 1000000)
    blines.append(
        f"theorem bern_3848804089_non0_QL : checkSliceNon0Corners cdLo_Q_L cdHi_Q_L pLo_Q_L pHi_Q_L false "
        f"{qr_lit(cB_38)} dZero dZero {qr_lit(cC_38)} {qr_lit(a1_l)} {qr_lit(b1_l)} {qr_lit(a4_q)} {qr_lit(b4_q)} = true := by decide +kernel"
    )
    blines.append(
        f"theorem bern_3848804089_non0_QH : checkSliceNon0Corners cdLo_Q_H cdHi_Q_H pLo_Q_H pHi_Q_H false "
        f"{qr_lit(cB_38)} dZero dZero {qr_lit(cC_38)} {qr_lit(a1_h)} {qr_lit(b1_h)} {qr_lit(a4_q)} {qr_lit(b4_q)} = true := by decide +kernel"
    )
    blines += ["", "end Kepler.Nli.Masters.Shards.RM1_Bern", ""]
    write_shard("RM1_Bern.lean", "\n".join(blines), "RM1 exact 2D BernPoly checks", sha=lo_sha)

    # =========================================================================
    # PART B: RM2 (H_LH_B0 + H_HH_B0 wing concavity + 8328 & 5400b 2D corners)
    # =========================================================================
    w_lh = json.loads((SEEDS_DIR / "rm2_wing_H_LH_B0.json").read_text())
    w_hh = json.loads((SEEDS_DIR / "rm2_wing_H_HH_B0.json").read_text())
    j_8328 = json.loads((SEEDS_DIR / "rm2_8328_2d.json").read_text())
    j_5400b = json.loads((SEEDS_DIR / "rm2_5400b_2d.json").read_text())

    r2cfg = [
        "/- Zero-Mathlib configuration for RM2 (B=0 wing concavity + GLFVCVK4a8328 + QITNPEA5400790175b). -/",
        "import Kepler.Nli.OxCompact.Masters.WingConcavCore",
        "import Kepler.Nli.OxCompact.Masters.PJet2Core",
        "import Kepler.Nli.OxCompact.Masters.Bern2DCore",
        "import Kepler.Nli.OxCompact.Masters.Shards.M2DCfg",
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
        r2cfg.append(f"noncomputable def cfg_{wn} : OxDebtCfg := ⟨true, false, {vec6_bool(jw['lm_mask'])}, dZero, dZero, dZero, dZero⟩")
        r2cfg.append(f"noncomputable def root_{wn} : CBox6 := ⟨{vec6_qr(jw['root_lo'])}, {vec6_qr(jw['root_hi'])}⟩")
    r2cfg.append("")
    r2cfg.append(f"noncomputable def poly_8328 : Poly2D := {poly2d_lit(j_8328['m1'], j_8328['m4'], j_8328['poly_coeffs'])}")
    r2cfg.append(f"noncomputable def poly_5400b : Poly2D := {poly2d_lit(j_5400b['m1'], j_5400b['m4'], j_5400b['poly_coeffs'])}")
    r2cfg.append("")
    for rname, lm1, lm4, root2_e in [
        ("H_LH", "true", "false", "root2_H_LH_neg"),
        ("H_HH", "false", "false", "root2_H_HH_neg"),
    ]:
        for ci, w in enumerate(CORNER_WINGS):
            r2cfg.append(
                f"noncomputable def cfg_8328_{rname}_{ci} : Poly2DCfg := "
                f"⟨true, {lm1}, {lm4}, dZero, {qr_lit(w[0])}, {qr_lit(w[1])}, {qr_lit(w[2])}, {qr_lit(w[3])}, poly_8328⟩"
            )
    r2cfg.append("")
    for rname, lm1, lm4 in [
        ("H_LL", "true", "true"),
        ("H_HL", "false", "true"),
        ("H_LH", "true", "false"),
        ("H_HH", "false", "false"),
    ]:
        for ci, w in enumerate(CORNER_WINGS):
            r2cfg.append(
                f"noncomputable def cfg_5400b_{rname}_{ci} : Poly2DCfg := "
                f"⟨true, {lm1}, {lm4}, dZero, {qr_lit(w[0])}, {qr_lit(w[1])}, {qr_lit(w[2])}, {qr_lit(w[3])}, poly_5400b⟩"
            )
    r2cfg += ["", "end Kepler.Nli.Masters.Shards.RM2_Cfg", ""]
    write_shard("RM2_Cfg.lean", "\n".join(r2cfg), "Zero-Mathlib RM2_Cfg")

    # Emit RM2 wing shards (H_LH_B0: 136 L, H_HH_B0: 377 L) via FlatJet56 (FlatCoreV2)!
    for wn, jw in [("H_LH_B0", w_lh), ("H_HH_B0", w_hh)]:
        leaves = jw["leaves"]
        bsize = 40
        shard_names = []
        for sidx in range(0, len(leaves), bsize):
            batch = leaves[sidx : sidx + bsize]
            sk = sidx // bsize
            sname = f"RM2_Wing_{wn}_S{sk:02d}"
            shard_names.append(sname)
            lines = [
                f"/- Zero-Mathlib `FlatJet56` RM2 wing shard `{sname}` ({len(batch)} 0-atan d2 leaves). -/",
                "import Kepler.Nli.Masters.Shards.RM2_Cfg",
                "import Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core",
                "",
                f"namespace Kepler.Nli.Masters.Shards.{sname}",
                "",
                "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
                "open Kepler.Nli.Masters.Shards.RM2_Cfg",
                "",
                "set_option autoImplicit false",
                "set_option maxRecDepth 500000",
                "set_option maxHeartbeats 0",
                "",
            ]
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
            lines += ["", f"end Kepler.Nli.Masters.Shards.{sname}", ""]
            write_shard(f"{sname}.lean", "\n".join(lines), f"RM2 wing {wn} shard {sk:02d}")

        tname = f"RM2_Wing_{wn}_Tree"
        rlo = [F(x) for x in jw["root_lo"]]
        rhi = [F(x) for x in jw["root_hi"]]
        boxes = [([F(x) for x in lf["lo"]], [F(x) for x in lf["hi"]]) for lf in leaves]
        tr = build_tree(boxes, rlo, rhi, list(range(6)))
        use_batch_tree = len(leaves) > 250
        tlines = [
            f"/- Zero-Mathlib cover tree for RM2 wing `{wn}` ({len(leaves)} leaves). -/",
            "import Kepler.Nli.Masters.Shards.RM2_Cfg",
            "import Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core",
            "import Kepler.Nli.Engines.FlatJet56.Core",
        ] + (["import Kepler.Nli.OxCompact.Masters.PlainTreeBatch"] if use_batch_tree else []) + [
            f"import Kepler.Nli.Masters.Shards.{sn}" for sn in shard_names
        ] + [
            "",
            f"namespace Kepler.Nli.Masters.Shards.{tname}",
            "",
            "open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters",
            "open Kepler.Nli.Engines.FlatJet56",
            "open Kepler.Nli.Masters.Shards.RM2_Cfg",
            "",
            "set_option autoImplicit false",
            "set_option maxRecDepth 500000",
            "set_option maxHeartbeats 0",
            "",
            "noncomputable def batches : List (List LeafD2) := [" + ", ".join(f"Kepler.Nli.Masters.Shards.{sn}.leaves" for sn in shard_names) + "]",
        ]
        if use_batch_tree:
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
            tlines.append("private noncomputable def boxArr : Array CBox6 := (batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray")
            tree_expr, htree_expr = split_tree_rm2(tr, rlo, rhi, 0)
            tlines.extend(sub_defs_r)
            tlines.append("noncomputable def tree : CompactTree :=")
            tlines.append("  " + tree_expr)
            tlines.extend(sub_thms_r)
            tlines.append(f"theorem htree : checkPlainTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root_{wn} tree = true :=")
            tlines.append("  " + htree_expr)
        else:
            tlines.append("noncomputable def tree : CompactTree :=")
            tlines.append("  " + fmt_tree(tr, 0))
            tlines.append(f"theorem htree : checkPlainTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root_{wn} tree = true := by decide +kernel")
        hbatch_proof = "fj56ForallMem_nil"
        for sn in reversed(shard_names):
            hbatch_proof = f"(fj56ForallMem_cons Kepler.Nli.Masters.Shards.{sn}.ok {hbatch_proof})"
        tlines += [
            f"theorem hbatches : ∀ b ∈ batches, checkD2WingBatchAA1 cfg_{wn} root_{wn} b = true := {hbatch_proof}",
            f"theorem hrootB : checkD2WingRootB cfg_{wn} root_{wn} = true := by decide +kernel",
            "",
            f"end Kepler.Nli.Masters.Shards.{tname}",
            "",
        ]
        write_shard(f"{tname}.lean", "\n".join(tlines), f"RM2 wing {wn} cover tree")

    # Emit RM2 2D corner shards (8328: 32 L + 5400b: 57 L = 89 L!)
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
    emit_m2d_group("RM2_M2D", "RM2_Cfg", rm2_m2d_items, bsize=50)

    # RM2_Bern.lean: GLFVCVK4a8328676778 on H_LL & H_HL via unmodified MasterM2!
    r2b = [
        "/- Zero-Mathlib exact rational 2D Bernstein checks for GLFVCVK4a8328676778 on H_LL & H_HL. -/",
        "import Kepler.Nli.Masters.Shards.RM2_Cfg",
        "",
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
    write_shard("RM2_Bern.lean", "\n".join(r2b), "RM2 exact 2D BernPoly checks for 8328 on H_LL/H_HL")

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
