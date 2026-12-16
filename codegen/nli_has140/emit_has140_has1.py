#!/usr/bin/env python3
"""emit_has140_has1.py — Reproducible ADR-10 code generator for ALL 14 `T11-has1` debts + `2_2_2` bonus.

Reuses `codegen/nli_has140/emit_has140.py` and `codegen/lib/emit.py`:
- Emits zero-Mathlib batched `Cert<tag>.lean` files (`import Kepler.Nli.Has140.Has140Core` ONLY),
  using `noncomputable def` for certificate trees and W0 RSS chunking (`<= 8` main leaves/decide).
- Covers ALL 14 open `T11-has1` debts (`1_4_4`, `1_3_4`, `1_3_3`, `1_2_4`, `1_2_3`, `1_2_2`,
  `1_1_4`, `1_1_3`, `1_1_2`, `0_1_4`, `0_1_3`, `0_1_2`, `0_1_1`, `0_0_1`) in 1,448 total 3D leaves
  (1,393 main / 0 euler / 55 sym), plus the 29-leaf `2_2_2` (`T11Pilot755`) replacement cert.
- Emits 6 kernel-checked negative controls across `1_4_4`, `1_2_2` (including `1hi` corner), and `0_0_1`.
- Writes & verifies `codegen/nli_has140/manifest_has140_has1.sha256` without touching `manifest_has140.sha256`.
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from codegen.lib.emit import (
    check_git_policy,
    make_header,
    sha256_bytes,
    verify_manifest,
    write_lean_file,
    write_manifest,
)
import emit_has140 as base

# Extend canonical StripSlots with exact Fraction definitions matching Has140Slot1Kit.lean (rfl!)
STRIP_SLOTS = dict(base.STRIP_SLOTS)
STRIP_SLOTS.update({
    "1lo": (F(301, 100),  F(0),       F(0),        F(0), F(0)),
    "1hi": (F(3915, 1000), F(0),      F(0),        F(0), F(0)),
    "0a1": (F(156, 100),  F(46, 100), F(-1),       F(0), F(0)),
    "0a2": (F(147, 100),  F(47, 100), F(-11, 13),  F(0), F(0)),
})

FULL_BOX = ((F(2), F(252, 100)), (F(2), F(252, 100)), (F(2), F(252, 100)))
C4_BOX = ((F(234, 100), F(252, 100)), (F(2), F(226, 100)), (F(2), F(226, 100)))

# Ordered easiest -> hardest (all 14 open T11-has1 debts)
HAS1_14_SPECS = [
    # (debt_key, (m0, m3, m2), 1hi_strip_or_None)
    ("1_1_3", (1, 1, 1), None),
    ("1_2_3", (1, 1, 1), None),
    ("1_3_3", (1, 1, 1), None),
    ("1_1_2", (1, 1, 1), ("1hi", "1lo", "2", "none")),
    ("1_1_4", (1, 1, 1), None),
    ("1_4_4", (1, 1, 1), None),
    ("1_3_4", (1, 1, 1), None),
    ("1_2_4", (1, 1, 2), None),
    ("1_2_2", (1, 1, 2), ("1hi", "2", "2", "ord23")),
    ("0_1_1", (2, 1, 1), None),
    ("0_1_2", (1, 1, 2), None),
    ("0_1_3", (2, 2, 1), None),
    ("0_1_4", (3, 1, 1), None),
    ("0_0_1", (4, 1, 1), None),
]

BONUS_222_SPEC = ("2_2_2", (1, 1, 1), None)
NEGCTL_DEBTS = {"1_4_4", "1_2_2", "0_0_1"}


def slot_keys_for(slot_id: int, cfg: tuple[int, int, int]) -> list[str]:
    m0, m3, m2 = cfg
    if slot_id == 4:
        return ["4"]
    if slot_id == 3:
        return ["3"] if m3 == 1 else ["3a", "3b"]
    if slot_id == 2:
        return ["2"] if m2 == 1 else (["2hi", "2lo"] if m2 == 2 else ["2hi3", "2mid", "2lo3"])
    if slot_id == 1:
        return ["1lo"]
    if slot_id == 0:
        if m0 == 1:
            return ["0"]
        if m0 == 2:
            return ["0lo", "0hi"]
        if m0 == 3:
            return ["0a", "0b", "0c"]
        if m0 == 4:
            return ["0a1", "0a2", "0b", "0c"]
    raise ValueError(f"Unsupported slot {slot_id} with cfg {cfg}")


def build_guillotine_tree_box(st_i, st_j, st_k, sym_mode: str, root_box, thresh: F = F(712, 1000)):
    """Exact recursive guillotine search over an arbitrary `root_box` (FULL_BOX or C4_BOX)."""
    env = base.PJetEnv(3)
    ea_dag = base.build_unified_euler(st_i, st_j, st_k)
    main_dag = base.build_unified_main(st_i, st_j, st_k, thresh=thresh)

    sym_checks = []
    if sym_mode == "ord123":
        sym_checks = [("y2_lt_y1", 0, 1), ("y3_lt_y2", 1, 2)]
    elif sym_mode == "ord13":
        sym_checks = [("y3_lt_y1", 0, 2)]
    elif sym_mode == "ord23":
        sym_checks = [("y3_lt_y2", 1, 2)]
    elif sym_mode == "ord12":
        sym_checks = [("y2_lt_y1", 0, 1)]

    counts = {"main": 0, "euler": 0, "sym": 0}
    min_slack = [None]
    vol_sum = [F(0)]
    target_vol = (root_box[0][1] - root_box[0][0]) * (root_box[1][1] - root_box[1][0]) * (root_box[2][1] - root_box[2][0])

    def rec(box, depth):
        for lo, hi in box:
            assert lo < hi
        for gname, a_idx, b_idx in sym_checks:
            if box[b_idx][1] < box[a_idx][0]:
                counts["sym"] += 1
                vol_sum[0] += (box[0][1] - box[0][0]) * (box[1][1] - box[1][0]) * (box[2][1] - box[2][0])
                return ("leaf", box, ("sym", gname))
        ok, slack, _, _, _, _, _ = env.eval_dag(ea_dag, base.LIT7_140, list(box))
        if ok:
            counts["euler"] += 1
            vol_sum[0] += (box[0][1] - box[0][0]) * (box[1][1] - box[1][0]) * (box[2][1] - box[2][0])
            cq = [(lo + hi) / 2 for lo, hi in box]
            wq = [(hi - lo) / 2 for lo, hi in box]
            return ("leaf", box, ("euler", cq, wq))
        ok, slack, _, _, sq_info, _, _ = env.eval_dag(main_dag, base.LIT7_140, list(box), allow_tag12=False)
        if ok:
            counts["main"] += 1
            vol_sum[0] += (box[0][1] - box[0][0]) * (box[1][1] - box[1][0]) * (box[2][1] - box[2][0])
            sl = slack / base.PS
            if min_slack[0] is None or sl < min_slack[0]:
                min_slack[0] = sl
            cq = [(lo + hi) / 2 for lo, hi in box]
            wq = [(hi - lo) / 2 for lo, hi in box]
            assert 59 in sq_info, f"Missing sqrt node 59 in {sq_info}"
            v1_lo, v1_hi, v2_lo, v2_hi = sq_info[59]
            return ("leaf", box, ("main", cq, wq, [v1_lo, v1_hi, v2_lo, v2_hi]))
        widths = [hi - lo for lo, hi in box]
        ax = max(range(3), key=lambda k: widths[k])
        lo, hi = box[ax]
        mid = (lo + hi) / 2
        assert lo < mid < hi
        b1 = list(box); b1[ax] = (lo, mid)
        b2 = list(box); b2[ax] = (mid, hi)
        return ("node", box, ax, mid, rec(tuple(b1), depth + 1), rec(tuple(b2), depth + 1))

    tree = rec(root_box, 0)
    assert vol_sum[0] == target_vol, f"Volume mismatch: {vol_sum[0]} != {target_vol}"
    return tree, counts, min_slack[0]


def compute_unsplit_box_sqrt(st_i, st_j, st_k, root_box):
    env = base.PJetEnv(3)
    main_dag = base.build_unified_main(st_i, st_j, st_k)
    ok, _, _, _, sq_info, _, _ = env.eval_dag(main_dag, base.LIT7_140, list(root_box), allow_tag12=False)
    assert not ok, "Unsplit root unexpectedly passed!"
    if sq_info and 59 in sq_info:
        v1_lo, v1_hi, v2_lo, v2_hi = sq_info[59]
        return [v1_lo, v1_hi, v2_lo, v2_hi]
    return [F(1), F(100), F(1), F(100)]


def emit_debt_cert(
    debt_key: str,
    cfg: tuple[int, int, int],
    hi_spec: tuple[str, str, str, str] | None,
    out_path: Path,
    *,
    with_neg_controls: bool = False,
    max_chunk_main: int = 8,
):
    assert 1 <= max_chunk_main <= 45
    tag = debt_key.replace("_", "")
    si, sj, sk = [int(x) for x in debt_key.split("_")]

    input_digest = sha256_bytes(
        json.dumps(
            {"debt": debt_key, "cfg": list(cfg), "hi_spec": hi_spec, "lit7": base.LIT7_140, "max_chunk_main": max_chunk_main},
            sort_keys=True,
        ).encode()
    )
    header = make_header(
        generator="codegen/nli_has140/emit_has140_has1.py",
        input_sha256=input_digest,
        note=f"Zero-Mathlib chunked (<= {max_chunk_main} main/decide) 3D K2 cert for T11 7550003505_{debt_key}",
    )

    # Enumerate canonical 1lo strips on FULL_BOX
    ki_l, kj_l, kk_l = slot_keys_for(si, cfg), slot_keys_for(sj, cfg), slot_keys_for(sk, cfg)
    seen = set()
    strip_specs = []
    for a in ki_l:
        for b in kj_l:
            for c in kk_l:
                kl = [a, b, c]
                if si == sj == sk:
                    kl.sort()
                elif si == sj:
                    kl[0], kl[1] = sorted([kl[0], kl[1]])
                elif sj == sk:
                    kl[1], kl[2] = sorted([kl[1], kl[2]])
                elif si == sk:
                    kl[0], kl[2] = sorted([kl[0], kl[2]])
                ck = tuple(kl)
                if ck in seen:
                    continue
                seen.add(ck)
                if ck[0] == ck[1] == ck[2]:
                    sm = "ord123"
                elif ck[0] == ck[1]:
                    sm = "ord13"
                elif ck[1] == ck[2]:
                    sm = "ord23"
                elif ck[0] == ck[2]:
                    sm = "ord12"
                else:
                    sm = "none"
                strip_specs.append(("full", ck[0], ck[1], ck[2], sm, FULL_BOX))

    # Optional 1hi corner strip on C4_BOX (only 1_2_2 and 1_1_2)
    if hi_spec is not None:
        h0, h1, h2, hsm = hi_spec
        strip_specs.append(("c4", h0, h1, h2, hsm, C4_BOX))

    built_strips = []
    any_chunked = False
    any_full_chunked = False
    for s_idx, (box_kind, k0, k1, k2, sm, rbox) in enumerate(strip_specs):
        st_i, st_j, st_k = STRIP_SLOTS[k0], STRIP_SLOTS[k1], STRIP_SLOTS[k2]
        tree, counts, msl = build_guillotine_tree_box(st_i, st_j, st_k, sm, rbox)
        if counts["main"] > max_chunk_main:
            skel, chunks = base.chunk_tree(tree, max_chunk_main)
            any_chunked = True
            if box_kind == "full":
                any_full_chunked = True
        else:
            skel, chunks = None, [(0, tree, counts["main"])]
        built_strips.append({
            "s_idx": s_idx,
            "box_kind": box_kind,
            "slot_keys": [k0, k1, k2],
            "slots": (st_i, st_j, st_k),
            "sm": sm,
            "rbox": rbox,
            "tree": tree,
            "counts": counts,
            "min_slack": msl,
            "skel": skel,
            "chunks": chunks,
        })

    lines = [
        header,
        "import Kepler.Nli.Has140.Has140Core",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 8000000",
        "",
        f"namespace Kepler.Nli.Has140.Cert{tag}",
        "",
        "open Kepler.Nli.Has140.Core",
        "",
    ]

    if any_chunked:
        lines.extend([
            "private theorem checkTreeRec_node_eq (p : StripParams) (sm : SymMode)",
            "    (b : CBox3) (d : Fin 3) (c : CQR) (l r : CoverTree3D)",
            "    (hs : splitOK3C b l.box r.box d c = true)",
            "    (hl : checkTreeRec p sm l = true)",
            "    (hr : checkTreeRec p sm r = true) :",
            "    checkTreeRec p sm (.node b d c l r) = true := by",
            "  unfold checkTreeRec; rw [hs, hl, hr]; rfl",
            "",
        ])
    if any_full_chunked:
        lines.extend([
            "private theorem checkStripTree_of_rec (p : StripParams) (sm : SymMode) (t : CoverTree3D)",
            "    (hb : decide (t.box = rootBox3C) = true)",
            "    (hr : checkTreeRec p sm t = true) :",
            "    checkStripTree p sm t = true := by",
            "  unfold checkStripTree; rw [hb, hr]; rfl",
            "",
        ])

    meta_strips = []
    max_chunk_seen = 0
    total_chunks = 0
    for bs in built_strips:
        s_idx = bs["s_idx"]
        box_kind = bs["box_kind"]
        k0, k1, k2 = bs["slot_keys"]
        st_i, st_j, st_k = bs["slots"]
        sm = bs["sm"]
        counts = bs["counts"]
        tot = counts["main"] + counts["euler"] + counts["sym"]
        suf = "" if len(built_strips) == 1 else (f"_hi" if box_kind == "c4" else f"_{s_idx}")
        chunks = bs["chunks"]
        skel = bs["skel"]
        max_cm = max(c[2] for c in chunks)
        max_chunk_seen = max(max_chunk_seen, max_cm)
        total_chunks += len(chunks)

        lines.append(
            f"/-- Strip {s_idx} (`{k0}_{k1}_{k2}`, box=`{box_kind}`, sym=`.{sm}`, {tot} leaves: "
            f"{counts['main']} main / {counts['euler']} euler / {counts['sym']} sym; "
            f"{len(chunks)} chunk(s), max {max_cm} main/decide). -/"
        )
        lines.append(f"def params{tag}{suf} : StripParams :=")
        lines.append(f"  ⟨{base.fmt_slot(st_i)},")
        lines.append(f"   {base.fmt_slot(st_j)},")
        lines.append(f"   {base.fmt_slot(st_k)},")
        lines.append(f"   {base.fmt_cqr(F(712, 1000))}⟩")
        lines.append("")

        chk_fn = "checkStripTree" if box_kind == "full" else "checkTreeRec"

        if skel is None:
            lines.append(f"noncomputable def tree{tag}{suf} : CoverTree3D :=")
            lines.append(base.fmt_tree_compact(bs["tree"], indent=2))
            lines.append("")
            lines.append(f"theorem cert{tag}{suf} : {chk_fn} params{tag}{suf} .{sm} tree{tag}{suf} = true := by")
            lines.append("  decide +kernel")
            lines.append("")
        else:
            for c_idx, c_node, _ in chunks:
                lines.append(f"noncomputable def tree{tag}{suf}_c{c_idx} : CoverTree3D :=")
                lines.append(base.fmt_tree_compact(c_node, indent=2))
                lines.append("")
                lines.append(
                    f"private theorem chunk{tag}{suf}_c{c_idx} : "
                    f"checkTreeRec params{tag}{suf} .{sm} tree{tag}{suf}_c{c_idx} = true := by"
                )
                lines.append("  decide +kernel")
                lines.append("")
            lines.append(f"noncomputable def tree{tag}{suf} : CoverTree3D :=")
            lines.append(base.fmt_skel_expr(skel, f"tree{tag}{suf}", indent=2))
            lines.append("")
            if box_kind == "full":
                lines.append(f"theorem cert{tag}{suf} : checkStripTree params{tag}{suf} .{sm} tree{tag}{suf} = true :=")
                lines.append("  checkStripTree_of_rec _ _ _ (by decide) (")
                lines.append(base.fmt_skel_proof(skel, f"chunk{tag}{suf}", indent=4))
                lines.append("  )")
            else:
                lines.append(f"theorem cert{tag}{suf} : checkTreeRec params{tag}{suf} .{sm} tree{tag}{suf} = true :=")
                lines.append(base.fmt_skel_proof(skel, f"chunk{tag}{suf}", indent=2))
            lines.append("")

        if with_neg_controls and (s_idx == 0 or box_kind == "c4"):
            nc_suf = "_hi" if box_kind == "c4" else ""
            lines.append(f"/-- Negative control NC1{nc_suf}: corrupted threshold (`3212/1000`) rejected by kernel. -/")
            lines.append(f"def params{tag}BadThresh{nc_suf} : StripParams :=")
            lines.append(f"  {{ params{tag}{suf} with thresh := {base.fmt_cqr(F(3212, 1000))} }}")
            lines.append("")
            lines.append(
                f"theorem nc_bad_thresh_{tag}{nc_suf} : "
                f"{chk_fn} params{tag}BadThresh{nc_suf} .{sm} tree{tag}{suf} = false := by"
            )
            lines.append("  decide +kernel")
            lines.append("")
            sq_root = compute_unsplit_box_sqrt(st_i, st_j, st_k, bs["rbox"])
            cq_r = [(lo + hi) / 2 for lo, hi in bs["rbox"]]
            wq_r = [(hi - lo) / 2 for lo, hi in bs["rbox"]]
            rargs = " ".join(base.fmt_cqr(q) for q in cq_r + wq_r + sq_root)
            lines.append(f"/-- Negative control NC2{nc_suf}: unsplit root box rejected by kernel. -/")
            lines.append(f"noncomputable def unsplitRoot{tag}{nc_suf} : CoverTree3D :=")
            lines.append(f"  .leaf {base.fmt_box(bs['rbox'])} (.main {rargs})")
            lines.append("")
            lines.append(
                f"theorem nc_unsplit_root_{tag}{nc_suf} : "
                f"{chk_fn} params{tag}{suf} .{sm} unsplitRoot{tag}{nc_suf} = false := by"
            )
            lines.append("  decide +kernel")
            lines.append("")

        meta_strips.append({
            "s_idx": s_idx,
            "suf": suf,
            "box_kind": box_kind,
            "slot_keys": [k0, k1, k2],
            "sm": sm,
            "counts": counts,
            "total_leaves": tot,
            "n_chunks": len(chunks),
            "max_chunk_main": max_cm,
            "min_slack": bs["min_slack"],
        })

    lines.append(f"end Kepler.Nli.Has140.Cert{tag}")
    lines.append("")
    source = "\n".join(lines)
    digest = write_lean_file(out_path, source, max_lines=2000, forbid_heavy_imports=True)
    nlines = source.count("\n")
    tot_main = sum(m["counts"]["main"] for m in meta_strips)
    tot_euler = sum(m["counts"]["euler"] for m in meta_strips)
    tot_sym = sum(m["counts"]["sym"] for m in meta_strips)
    tot_all = tot_main + tot_euler + tot_sym
    print(
        f"[EMIT OK] {out_path.name:14s} | strips={len(meta_strips):2d} | chunks={total_chunks:2d} "
        f"| max_cm={max_chunk_seen:2d} | leaves={tot_all:3d} ({tot_main:3d}m/{tot_euler}e/{tot_sym:2d}s) "
        f"| lines={nlines:4d} | sha256={digest[:12]}"
    )
    return {
        "debt": debt_key,
        "tag": tag,
        "cfg": list(cfg),
        "has_1hi": hi_spec is not None,
        "file": out_path.name,
        "lines": nlines,
        "sha256": digest,
        "total_main": tot_main,
        "total_euler": tot_euler,
        "total_sym": tot_sym,
        "total_leaves": tot_all,
        "total_chunks": total_chunks,
        "max_chunk_main": max_chunk_seen,
        "has_neg_controls": with_neg_controls,
        "strips": meta_strips,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", default=str(REPO_ROOT / "lean" / "Kepler" / "Nli" / "Has140"), help="Output directory for Cert*.lean")
    ap.add_argument("--manifest", help="Optional manifest_has140_has1.sha256 output path")
    ap.add_argument("--meta-json", help="Optional cert_meta_has1.json output path")
    ap.add_argument("--max-chunk-main", type=int, default=8)
    ap.add_argument("--include-222", action="store_true", default=True)
    args = ap.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    specs = list(HAS1_14_SPECS) + ([BONUS_222_SPEC] if args.include_222 else [])
    all_meta = []
    total_lines = 0
    for debt, cfg, hi_spec in specs:
        tag = debt.replace("_", "")
        out_path = out_dir / f"Cert{tag}.lean"
        m = emit_debt_cert(
            debt, cfg, hi_spec, out_path,
            with_neg_controls=(debt in NEGCTL_DEBTS),
            max_chunk_main=args.max_chunk_main,
        )
        all_meta.append(m)
        total_lines += m["lines"]

    print(
        f"[SUMMARY] {len(all_meta)} files | total_lines={total_lines} | "
        f"total_main={sum(m['total_main'] for m in all_meta)} | "
        f"total_leaves={sum(m['total_leaves'] for m in all_meta)} | "
        f"max_lines={max(m['lines'] for m in all_meta)} | "
        f"max_chunk_main={max(m['max_chunk_main'] for m in all_meta)} | "
        f"git_policy={check_git_policy(len(all_meta), total_lines)}"
    )
    if args.manifest:
        canon_rels = [f"Kepler/Nli/Has140/Cert{m['tag']}.lean" for m in all_meta]
        src_root = out_dir.parent.parent.parent
        n_ent = write_manifest(args.manifest, canon_rels, src_root)
        chk, errs = verify_manifest(args.manifest, src_root)
        assert not errs and chk == n_ent, f"Manifest verify failed: {errs}"
        print(f"[MANIFEST OK] {args.manifest} ({n_ent} entries verified)")
    if args.meta_json:
        Path(args.meta_json).write_text(json.dumps(all_meta, indent=2), encoding="utf-8")
        print(f"[META OK] {args.meta_json}")


if __name__ == "__main__":
    main()
