#!/usr/bin/env python3
"""emit_has140.py — Reproducible ADR-10 code generator for the 19-debt `Has140` campaign.

Ready to land in `codegen/nli_has140/emit_has140.py`!
Features:
- Uses `codegen/lib/emit.py` (`make_header`, `write_lean_file(..., forbid_heavy_imports=True)`,
  `write_manifest`, `verify_manifest`, `check_git_policy`).
- Emits zero-Mathlib batched `Cert<ijk>.lean` files (`import Kepler.Nli.Has140.Has140Core` ONLY),
  using `noncomputable def` for certificate trees.
- **W0 RSS Chunking Rule**: any strip with `> max_chunk_main` (default `8`, strictly `<= 45`)
  main leaves is recursively split into `<= max_chunk_main`-main-leaf subtree `by decide +kernel`
  theorems (`chunk<tag><suf>_c<m>`) recombined via `checkTreeRec_node_eq` + `checkStripTree_of_rec`
  in O(1) time, keeping every `Cert*.lean` at `< 2.5 GiB` Peak RSS and `<= 2,000` lines/file.
- Re-runs exact bit-identical 2^-96 PackedFuseSymK2 verification on our unified 184-node
  `mkMainDag3D` / 44-node `mkEulerDag3D` using the 4 formally-proved `Has140Core` LIT7
  constants (`litPi2`, `litSol0`, `litCLy`, `litOnePlusC1Pi`) and exact `Fraction` guillotine
  tree cover before writing any `.lean` file.
- Supports kernel-checked negative controls (`--neg-controls` or representative W1/W2/W3 debts).
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
DEFAULT_SEEDS_JSON = HERE / "seeds_all19.json"

sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(HERE))
from codegen.lib.emit import (
    check_git_policy,
    make_header,
    sha256_bytes,
    verify_manifest,
    write_lean_file,
    write_manifest,
)

from packed_k2_mirror import (
    PJetEnv, PS, pqi_from_frac,
)

# Exact 4 formally-proved 2^-96 LIT7 intervals matching Has140Core.lean verbatim!
LIT7_140 = {
    "pi2":            (124451306656115542615156257110, 124451306656115542615552397924),
    "sol0":           (43677344954778520580263482021,  43677344987731328789693642903),
    "cLy":            (26736405194934066541048525517,  26736405215105613907633625110),
    "one_plus_c1_pi": (292579958267009605810575996243, 292579958299962414020798438751),
}

# Canonical StripSlot parameters matching Has140MonoKit routers (all exact Fractions!)
STRIP_SLOTS = {
    # label -> (c0, c1, dSol, s0, s1)
    "4":    (F(161, 100), F(45, 100), F(-1),       F(0),          F(0)),
    "3":    (F(69, 100),  F(59, 100), F(-1),       F(4),          F(0)),
    "3a":   (F(126, 100), F(50, 100), F(-1),       F(4),          F(0)),
    "3b":   (F(69, 100),  F(59, 100), F(-1),       F(7),          F(0)),
    "2":    (F(301, 100), F(0),       F(-1),       F(10),         F(0)),
    "2hi":  (F(165, 100), F(34, 100), F(-1),       F(10),         F(0)),
    "2lo":  (F(301, 100), F(0),       F(-1),       F(-180, 100),  F(300, 100)),
    "2hi3": (F(125, 100), F(44, 100), F(-1),       F(10),         F(0)),
    "2mid": (F(205, 100), F(24, 100), F(-1),       F(155, 100),   F(218, 100)),
    "2lo3": (F(301, 100), F(0),       F(-1),       F(-440, 100),  F(366, 100)),
    "0":    (F(94, 100),  F(54, 100), F(-1),       F(0),          F(0)),
    "0lo":  (F(133, 100), F(49, 100), F(-1),       F(0),          F(0)),
    "0hi":  (F(94, 100),  F(54, 100), F(-1, 2),    F(0),          F(0)),
    "0a":   (F(147, 100), F(47, 100), F(-1),       F(0),          F(0)),
    "0b":   (F(119, 100), F(51, 100), F(-35, 52),  F(0),          F(0)),
    "0c":   (F(94, 100),  F(54, 100), F(-17, 52),  F(0),          F(0)),
}

# Ordered wave lists for the 18 remaining W1-W3 debts (easiest -> hardest within each wave)
W1_DEBTS = ["2_2_3", "2_3_3", "3_3_4", "3_4_4", "2_3_4", "2_4_4", "0_4_4", "0_3_4"]
W2_DEBTS = ["0_2_2", "2_2_4", "3_3_3", "0_3_3", "0_2_3", "0_0_4", "0_2_4"]
W3_DEBTS = ["0_0_3", "0_0_2", "0_0_0"]
ALL18_DEBTS = W1_DEBTS + W2_DEBTS + W3_DEBTS
NEGCTL_DEBTS = {"2_2_3", "0_2_2", "0_0_3"}


def resolve_slot_key(label: str, mode2: int) -> str:
    if mode2 == 3:
        if label == "2hi":
            return "2hi3"
        if label == "2lo":
            return "2lo3"
    return label


def resolve_slot_params(label: str, mode2: int):
    return STRIP_SLOTS[resolve_slot_key(label, mode2)]


def fmt_cqr(q: F) -> str:
    return f"⟨{q.numerator}, {q.denominator - 1}⟩"


def fmt_slot(s) -> str:
    c0, c1, dSol, s0, s1 = s
    return f"⟨{fmt_cqr(c0)}, {fmt_cqr(c1)}, {fmt_cqr(dSol)}, {fmt_cqr(s0)}, {fmt_cqr(s1)}⟩"


def build_unified_prefix(st_i, st_j, st_k):
    """Exact 24-node prefix matching Has140Core.mkPrefixDag3D."""
    dag = [
        (1, 0, 0, None),
        (1, 1, 0, None),
        (1, 2, 0, None),
        (2, 1, 2, None),
        (0, 0, 0, pqi_from_frac(st_i[0], st_i[0])),
        (0, 0, 0, pqi_from_frac(st_i[1], st_i[1])),
        (4, 5, 3, None),
        (2, 4, 6, None),
        (2, 0, 1, None),
        (0, 0, 0, pqi_from_frac(st_j[0], st_j[0])),
        (0, 0, 0, pqi_from_frac(st_j[1], st_j[1])),
        (4, 10, 8, None),
        (2, 9, 11, None),
        (2, 0, 2, None),
        (0, 0, 0, pqi_from_frac(st_k[0], st_k[0])),
        (0, 0, 0, pqi_from_frac(st_k[1], st_k[1])),
        (4, 15, 13, None),
        (2, 14, 16, None),
        (4, 0, 0, None),
        (4, 1, 1, None),
        (4, 2, 2, None),
        (4, 7, 7, None),
        (4, 17, 17, None),
        (4, 12, 12, None),
    ]
    assert len(dag) == 24
    return dag


def build_unified_euler(st_i, st_j, st_k):
    """Exact 44-node DAG matching Has140Core.mkEulerDag3D."""
    dag = build_unified_prefix(st_i, st_j, st_k) + [
        (0, 0, 0, pqi_from_frac(F(1, 2), F(1, 2))),
        (4, 0, 1, None),
        (4, 25, 2, None),
        (2, 19, 20, None),
        (3, 27, 21, None),
        (4, 0, 28, None),
        (4, 24, 29, None),
        (2, 18, 20, None),
        (3, 31, 22, None),
        (4, 1, 32, None),
        (4, 24, 33, None),
        (2, 18, 19, None),
        (3, 35, 23, None),
        (4, 2, 36, None),
        (4, 24, 37, None),
        (2, 26, 30, None),
        (2, 34, 38, None),
        (2, 39, 40, None),
        (0, 0, 0, pqi_from_frac(F(0), F(0))),
        (3, 42, 41, None),
    ]
    assert len(dag) == 44
    return dag


def build_unified_main(st_i, st_j, st_k, thresh=F(712, 1000)):
    """Exact 184-node DAG matching Has140Core.mkMainDag3D."""
    dag = build_unified_prefix(st_i, st_j, st_k) + [
        (2, 18, 19, None), (2, 24, 20, None), (2, 21, 22, None), (2, 26, 23, None),
        (2, 25, 27, None), (0, 0, 0, pqi_from_frac(F(2), F(2))),
        (4, 18, 21, None), (2, 18, 21, None), (4, 29, 31, None), (3, 28, 32, None), (4, 30, 33, None),
        (4, 19, 22, None), (2, 19, 22, None), (4, 29, 36, None), (3, 28, 37, None), (4, 35, 38, None),
        (4, 20, 23, None), (2, 20, 23, None), (4, 29, 41, None), (3, 28, 42, None), (4, 40, 43, None),
        (4, 19, 20, None), (4, 45, 21, None), (4, 18, 20, None), (4, 47, 22, None),
        (4, 18, 19, None), (4, 49, 23, None), (4, 21, 22, None), (4, 51, 23, None),
        (2, 34, 39, None), (2, 53, 44, None), (2, 46, 48, None), (2, 50, 52, None),
        (2, 55, 56, None), (3, 54, 57, None),
        (6, 58, 0, None),  # 59: sqrt(D)
        # d4 [60..74]
        (2, 19, 20, None), (2, 60, 22, None), (2, 61, 23, None), (4, 29, 21, None),
        (2, 18, 63, None), (3, 62, 64, None), (4, 18, 65, None), (4, 19, 22, None),
        (2, 66, 67, None), (4, 20, 23, None), (2, 68, 69, None), (4, 19, 20, None),
        (4, 22, 23, None), (2, 71, 72, None), (3, 70, 73, None),
        # d5 [75..89]
        (2, 20, 18, None), (2, 75, 23, None), (2, 76, 21, None), (4, 29, 22, None),
        (2, 19, 78, None), (3, 77, 79, None), (4, 19, 80, None), (4, 20, 23, None),
        (2, 81, 82, None), (4, 18, 21, None), (2, 83, 84, None), (4, 20, 18, None),
        (4, 23, 21, None), (2, 86, 87, None), (3, 85, 88, None),
        # d6 [90..104]
        (2, 18, 19, None), (2, 90, 21, None), (2, 91, 22, None), (4, 29, 23, None),
        (2, 20, 93, None), (3, 92, 94, None), (4, 20, 95, None), (4, 18, 21, None),
        (2, 96, 97, None), (4, 19, 22, None), (2, 98, 99, None), (4, 18, 19, None),
        (4, 21, 22, None), (2, 101, 102, None), (3, 100, 103, None),
        # dih1..3 [105..127]
        (0, 0, 0, pqi_from_frac(F(0), F(0))), (7, 0, 0, "pi2"),
        (4, 29, 0, None), (4, 107, 59, None), (3, 105, 74, None), (5, 108, 0, None),
        (4, 109, 110, None), (11, 111, 0, None), (2, 106, 112, None),
        (4, 29, 1, None), (4, 114, 59, None), (3, 105, 89, None), (5, 115, 0, None),
        (4, 116, 117, None), (11, 118, 0, None), (2, 106, 119, None),
        (4, 29, 2, None), (4, 121, 59, None), (3, 105, 104, None), (5, 122, 0, None),
        (4, 123, 124, None), (11, 125, 0, None), (2, 106, 126, None),
        # taum [128..145]
        (0, 0, 0, pqi_from_frac(F(1), F(1))), (7, 2, 0, "cLy"),
        (3, 0, 29, None), (4, 129, 130, None), (2, 128, 131, None),
        (3, 1, 29, None), (4, 129, 133, None), (2, 128, 134, None),
        (3, 2, 29, None), (4, 129, 136, None), (2, 128, 137, None),
        (4, 132, 113, None), (4, 135, 120, None), (2, 139, 140, None),
        (4, 138, 127, None), (2, 141, 142, None), (7, 3, 0, "one_plus_c1_pi"), (3, 143, 144, None),
        # slots [146..178]
        (7, 1, 0, "sol0"),
        (0, 0, 0, pqi_from_frac(F(247, 2500), F(247, 2500))),
        (0, 0, 0, pqi_from_frac(F(1, 100), F(1, 100))),
        # st234 (sum = 3) [149..158]
        (0, 0, 0, pqi_from_frac(st_i[2], st_i[2])), (4, 149, 146, None),
        (4, 148, 3, None), (3, 147, 151, None),
        (0, 0, 0, pqi_from_frac(st_i[3], st_i[3])), (0, 0, 0, pqi_from_frac(st_i[4], st_i[4])),
        (4, 154, 3, None), (2, 153, 155, None), (4, 152, 156, None), (2, 150, 157, None),
        # st126 (sum = 8) [159..168]
        (0, 0, 0, pqi_from_frac(st_j[2], st_j[2])), (4, 159, 146, None),
        (4, 148, 8, None), (3, 147, 161, None),
        (0, 0, 0, pqi_from_frac(st_j[3], st_j[3])), (0, 0, 0, pqi_from_frac(st_j[4], st_j[4])),
        (4, 164, 8, None), (2, 163, 165, None), (4, 162, 166, None), (2, 160, 167, None),
        # st135 (sum = 13) [169..178]
        (0, 0, 0, pqi_from_frac(st_k[2], st_k[2])), (4, 169, 146, None),
        (4, 148, 13, None), (3, 147, 171, None),
        (0, 0, 0, pqi_from_frac(st_k[3], st_k[3])), (0, 0, 0, pqi_from_frac(st_k[4], st_k[4])),
        (4, 174, 13, None), (2, 173, 175, None), (4, 172, 176, None), (2, 170, 177, None),
        # root [179..183]
        (2, 145, 158, None), (2, 168, 178, None), (2, 179, 180, None),
        (0, 0, 0, pqi_from_frac(thresh, thresh)), (3, 181, 182, None),
    ]
    assert len(dag) == 184
    return dag


def build_guillotine_tree(st_i, st_j, st_k, sym_mode: str, thresh: F = F(712, 1000)):
    """Exact recursive guillotine search producing a CoverTree3D certified against
    the unified 184-node DAG and formally-proved LIT7_140 constants."""
    env = PJetEnv(3)
    ea_dag = build_unified_euler(st_i, st_j, st_k)
    main_dag = build_unified_main(st_i, st_j, st_k, thresh=thresh)

    Y_LO, Y_HI = F(2, 1), F(252, 100)
    root_box = ((Y_LO, Y_HI), (Y_LO, Y_HI), (Y_LO, Y_HI))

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

    def rec(box, depth):
        for lo, hi in box:
            assert lo < hi
        # 1. Sym guard
        for gname, a_idx, b_idx in sym_checks:
            if box[b_idx][1] < box[a_idx][0]:
                counts["sym"] += 1
                vol_sum[0] += (box[0][1]-box[0][0])*(box[1][1]-box[1][0])*(box[2][1]-box[2][0])
                return ("leaf", box, ("sym", gname))
        # 2. Euler branch
        ok, slack, _, _, _, _, _ = env.eval_dag(ea_dag, LIT7_140, list(box))
        if ok:
            counts["euler"] += 1
            vol_sum[0] += (box[0][1]-box[0][0])*(box[1][1]-box[1][0])*(box[2][1]-box[2][0])
            cq = [(lo + hi) / 2 for lo, hi in box]
            wq = [(hi - lo) / 2 for lo, hi in box]
            return ("leaf", box, ("euler", cq, wq))
        # 3. Main branch (capture exact sqrt brackets V1, V2 from the mirror!)
        ok, slack, _, _, sq_info, _, _ = env.eval_dag(main_dag, LIT7_140, list(box), allow_tag12=False)
        if ok:
            counts["main"] += 1
            vol_sum[0] += (box[0][1]-box[0][0])*(box[1][1]-box[1][0])*(box[2][1]-box[2][0])
            sl = slack / PS
            if min_slack[0] is None or sl < min_slack[0]:
                min_slack[0] = sl
            cq = [(lo + hi) / 2 for lo, hi in box]
            wq = [(hi - lo) / 2 for lo, hi in box]
            assert 59 in sq_info, f"Missing sqrt node 59 in {sq_info}"
            v1_lo, v1_hi, v2_lo, v2_hi = sq_info[59]
            return ("leaf", box, ("main", cq, wq, [v1_lo, v1_hi, v2_lo, v2_hi]))
        # 4. Split widest axis at exact midpoint
        widths = [hi - lo for lo, hi in box]
        ax = max(range(3), key=lambda k: widths[k])
        lo, hi = box[ax]
        mid = (lo + hi) / 2
        assert lo < mid < hi
        b1 = list(box); b1[ax] = (lo, mid)
        b2 = list(box); b2[ax] = (mid, hi)
        left = rec(tuple(b1), depth + 1)
        right = rec(tuple(b2), depth + 1)
        return ("node", box, ax, mid, left, right)

    tree = rec(root_box, 0)
    assert vol_sum[0] == (Y_HI - Y_LO) ** 3, f"Volume mismatch: {vol_sum[0]}"
    return tree, counts, min_slack[0]


def count_main_leaves(node) -> int:
    if node[0] == "leaf":
        return 1 if node[2][0] == "main" else 0
    return count_main_leaves(node[4]) + count_main_leaves(node[5])


def chunk_tree(node, max_main: int):
    """Decompose `node` into maximal subtrees each having <= max_main main leaves.

    Returns (skeleton, chunks) where:
    - chunks is a list of `(chunk_idx, subtree_node, n_main)`
    - skeleton is either `("ref", chunk_idx)` or `("snode", box, ax, cut, sk_l, sk_r)`.
    """
    chunks = []

    def split_rec(u):
        nm = count_main_leaves(u)
        if nm <= max_main or u[0] == "leaf":
            idx = len(chunks)
            chunks.append((idx, u, nm))
            return ("ref", idx)
        _, box, ax, cut, l, r = u
        return ("snode", box, ax, cut, split_rec(l), split_rec(r))

    skel = split_rec(node)
    return skel, chunks


def fmt_box(box) -> str:
    (l0, h0), (l1, h1), (l2, h2) = box
    return f"⟨{fmt_cqr(l0)}, {fmt_cqr(l1)}, {fmt_cqr(l2)}, {fmt_cqr(h0)}, {fmt_cqr(h1)}, {fmt_cqr(h2)}⟩"


def fmt_tree_compact(node, indent=2, close_parens=0) -> str:
    """Compact 1-line-per-node + 1-line-per-leaf formatter (total lines = 2*L - 1)."""
    sp = " " * indent
    cp = ")" * close_parens
    if node[0] == "leaf":
        _, box, cert = node
        if cert[0] == "sym":
            return f"{sp}.leaf {fmt_box(box)} (.sym .{cert[1]}){cp}"
        elif cert[0] == "euler":
            _, cq, wq = cert
            args = " ".join(fmt_cqr(q) for q in cq + wq)
            return f"{sp}.leaf {fmt_box(box)} (.euler {args}){cp}"
        elif cert[0] == "main":
            _, cq, wq, sq = cert
            args = " ".join(fmt_cqr(q) for q in cq + wq + sq)
            return f"{sp}.leaf {fmt_box(box)} (.main {args}){cp}"
        raise ValueError(f"Unknown cert kind: {cert[0]}")
    else:
        _, box, ax, cut, left, right = node
        # Wrap left and right in parens; attach closing ')' to end of each child's last line!
        l_str = fmt_tree_compact(left, indent + 2, close_parens=1)
        r_str = fmt_tree_compact(right, indent + 2, close_parens=close_parens + 1)
        # Put leading '(' on the first line of left and right
        l_first_idx = len(l_str) - len(l_str.lstrip(" "))
        l_str = l_str[:l_first_idx] + "(" + l_str[l_first_idx:]
        r_first_idx = len(r_str) - len(r_str.lstrip(" "))
        r_str = r_str[:r_first_idx] + "(" + r_str[r_first_idx:]
        return f"{sp}.node {fmt_box(box)} {ax} {fmt_cqr(cut)}\n{l_str}\n{r_str}"


def fmt_skel_expr(skel, prefix: str, indent=2) -> str:
    sp = " " * indent
    if skel[0] == "ref":
        return f"{sp}{prefix}_c{skel[1]}"
    _, box, ax, cut, sl, sr = skel
    l_expr = fmt_skel_expr(sl, prefix, indent + 2)
    r_expr = fmt_skel_expr(sr, prefix, indent + 2)
    return (
        f"{sp}.node {fmt_box(box)} {ax} {fmt_cqr(cut)}\n"
        f"{sp}  ({l_expr.lstrip()})\n"
        f"{sp}  ({r_expr.lstrip()})"
    )


def fmt_skel_proof(skel, chunk_prefix: str, indent=4) -> str:
    sp = " " * indent
    if skel[0] == "ref":
        return f"{sp}{chunk_prefix}_c{skel[1]}"
    _, _box, _ax, _cut, sl, sr = skel
    lp = fmt_skel_proof(sl, chunk_prefix, indent + 2)
    rp = fmt_skel_proof(sr, chunk_prefix, indent + 2)
    return (
        f"{sp}checkTreeRec_node_eq _ _ _ _ _ _ _ (by decide)\n"
        f"{sp}  ({lp.lstrip()})\n"
        f"{sp}  ({rp.lstrip()})"
    )


def compute_unsplit_root_sqrt(st_i, st_j, st_k):
    """Compute valid sqrt brackets on the unsplit root box for NC2."""
    env = PJetEnv(3)
    main_dag = build_unified_main(st_i, st_j, st_k)
    Y_LO, Y_HI = F(2, 1), F(252, 100)
    box = [(Y_LO, Y_HI)] * 3
    ok, _, _, _, sq_info, _, _ = env.eval_dag(main_dag, LIT7_140, box, allow_tag12=False)
    assert not ok, "Unsplit root unexpectedly passed!"
    if sq_info and 59 in sq_info:
        v1_lo, v1_hi, v2_lo, v2_hi = sq_info[59]
        return [v1_lo, v1_hi, v2_lo, v2_hi]
    return [F(1), F(100), F(1), F(100)]


def emit_debt_cert(
    debt_key: str,
    out_path: Path,
    *,
    with_neg_controls: bool = False,
    max_chunk_main: int = 8,
    results_cache: dict | None = None,
):
    assert 1 <= max_chunk_main <= 45, f"max_chunk_main must be <= 45, got {max_chunk_main}"
    results = results_cache if results_cache is not None else json.loads(DEFAULT_SEEDS_JSON.read_text())
    info = results[debt_key]
    m0, m3, m2 = info["cfg"]
    tag = debt_key.replace("_", "")

    input_digest = sha256_bytes(
        json.dumps(
            {"debt": debt_key, "cfg": info["cfg"], "lit7": LIT7_140, "max_chunk_main": max_chunk_main},
            sort_keys=True,
        ).encode()
    )
    header = make_header(
        generator="codegen/nli_has140/emit_has140.py",
        input_sha256=input_digest,
        note=f"Zero-Mathlib chunked (<= {max_chunk_main} main/decide) 3D K2 cert for T11 7550003505_{debt_key}",
    )

    # First build all strip trees so we know whether chunking helpers are needed
    built_strips = []
    any_chunked = False
    for s_idx, st in enumerate(info["strips"]):
        li, lj, lk = st["strip"]
        ki, kj, kk = resolve_slot_key(li, m2), resolve_slot_key(lj, m2), resolve_slot_key(lk, m2)
        st_i, st_j, st_k = STRIP_SLOTS[ki], STRIP_SLOTS[kj], STRIP_SLOTS[kk]
        if li == lj == lk:
            sm = "ord123"
        elif li == lj:
            sm = "ord13"
        elif lj == lk:
            sm = "ord23"
        elif li == lk:
            sm = "ord12"
        else:
            sm = "none"

        tree, counts, msl = build_guillotine_tree(st_i, st_j, st_k, sm)
        if counts["main"] > max_chunk_main:
            skel, chunks = chunk_tree(tree, max_chunk_main)
            any_chunked = True
        else:
            skel, chunks = None, [(0, tree, counts["main"])]
        built_strips.append({
            "s_idx": s_idx,
            "raw_labels": [li, lj, lk],
            "slot_keys": [ki, kj, kk],
            "slots": (st_i, st_j, st_k),
            "sm": sm,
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
        li, lj, lk = bs["raw_labels"]
        st_i, st_j, st_k = bs["slots"]
        sm = bs["sm"]
        counts = bs["counts"]
        tot = counts["main"] + counts["euler"] + counts["sym"]
        suf = "" if len(built_strips) == 1 else f"_{s_idx}"
        chunks = bs["chunks"]
        skel = bs["skel"]
        max_cm = max(c[2] for c in chunks)
        max_chunk_seen = max(max_chunk_seen, max_cm)
        total_chunks += len(chunks)

        lines.append(
            f"/-- Strip {s_idx} (`{li}_{lj}_{lk}`, sym=`.{sm}`, {tot} leaves: "
            f"{counts['main']} main / {counts['euler']} euler / {counts['sym']} sym; "
            f"{len(chunks)} chunk(s), max {max_cm} main/decide). -/"
        )
        lines.append(f"def params{tag}{suf} : StripParams :=")
        lines.append(f"  ⟨{fmt_slot(st_i)},")
        lines.append(f"   {fmt_slot(st_j)},")
        lines.append(f"   {fmt_slot(st_k)},")
        lines.append(f"   {fmt_cqr(F(712, 1000))}⟩")
        lines.append("")

        if skel is None:
            lines.append(f"noncomputable def tree{tag}{suf} : CoverTree3D :=")
            lines.append(fmt_tree_compact(bs["tree"], indent=2))
            lines.append("")
            lines.append(f"theorem cert{tag}{suf} : checkStripTree params{tag}{suf} .{sm} tree{tag}{suf} = true := by")
            lines.append("  decide +kernel")
            lines.append("")
        else:
            for c_idx, c_node, c_nm in chunks:
                lines.append(f"noncomputable def tree{tag}{suf}_c{c_idx} : CoverTree3D :=")
                lines.append(fmt_tree_compact(c_node, indent=2))
                lines.append("")
                lines.append(
                    f"private theorem chunk{tag}{suf}_c{c_idx} : "
                    f"checkTreeRec params{tag}{suf} .{sm} tree{tag}{suf}_c{c_idx} = true := by"
                )
                lines.append("  decide +kernel")
                lines.append("")
            lines.append(f"noncomputable def tree{tag}{suf} : CoverTree3D :=")
            lines.append(fmt_skel_expr(skel, f"tree{tag}{suf}", indent=2))
            lines.append("")
            lines.append(f"theorem cert{tag}{suf} : checkStripTree params{tag}{suf} .{sm} tree{tag}{suf} = true :=")
            lines.append("  checkStripTree_of_rec _ _ _ (by decide) (")
            lines.append(fmt_skel_proof(skel, f"chunk{tag}{suf}", indent=4))
            lines.append("  )")
            lines.append("")

        if with_neg_controls and s_idx == 0:
            lines.append("/-- Negative control NC1: corrupted threshold (`712/1000 + 25/10 = 3212/1000`) rejected by kernel. -/")
            lines.append(f"def params{tag}BadThresh : StripParams :=")
            lines.append(f"  {{ params{tag}{suf} with thresh := {fmt_cqr(F(3212, 1000))} }}")
            lines.append("")
            lines.append(f"theorem nc_bad_thresh_{tag} : checkStripTree params{tag}BadThresh .{sm} tree{tag}{suf} = false := by")
            lines.append("  decide +kernel")
            lines.append("")
            sq_root = compute_unsplit_root_sqrt(st_i, st_j, st_k)
            cq_r = [F(226, 100)] * 3
            wq_r = [F(26, 100)] * 3
            rargs = " ".join(fmt_cqr(q) for q in cq_r + wq_r + sq_root)
            lines.append("/-- Negative control NC2: unsplit root box `[2, 2.52]^3` rejected by kernel. -/")
            lines.append(f"noncomputable def unsplitRoot{tag} : CoverTree3D :=")
            lines.append(f"  .leaf rootBox3C (.main {rargs})")
            lines.append("")
            lines.append(f"theorem nc_unsplit_root_{tag} : checkStripTree params{tag}{suf} .{sm} unsplitRoot{tag} = false := by")
            lines.append("  decide +kernel")
            lines.append("")

        meta_strips.append({
            "s_idx": s_idx,
            "suf": suf,
            "raw_labels": bs["raw_labels"],
            "slot_keys": bs["slot_keys"],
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
        "cfg": info["cfg"],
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
    ap.add_argument("--debt", help="Single debt key, e.g. 4_4_4")
    ap.add_argument("--out", help="Output .lean path (for --debt)")
    ap.add_argument("--all18", action="store_true", help="Emit all 18 W1-W3 Cert<tag>.lean files")
    ap.add_argument("--out-dir", default=str(REPO_ROOT / "lean" / "Kepler" / "Nli" / "Has140"), help="Output directory (for --all18)")
    ap.add_argument("--seeds-json", type=Path, default=DEFAULT_SEEDS_JSON, help="Compact seeds JSON (default codegen/nli_has140/seeds_all19.json)")
    ap.add_argument("--manifest", help="Optional manifest_has140.sha256 output path (for --all18)")
    ap.add_argument("--meta-json", help="Optional metadata JSON output path (for --all18)")
    ap.add_argument("--max-chunk-main", type=int, default=8, help="Max main leaves per decide (<=45)")
    ap.add_argument("--neg-controls", action="store_true")
    args = ap.parse_args()

    if args.all18:
        out_dir = Path(args.out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        results_cache = json.loads(args.seeds_json.read_text())
        all_meta = []
        rel_paths = []
        total_lines = 0
        for debt in ALL18_DEBTS:
            tag = debt.replace("_", "")
            out_path = out_dir / f"Cert{tag}.lean"
            m = emit_debt_cert(
                debt,
                out_path,
                with_neg_controls=(debt in NEGCTL_DEBTS),
                max_chunk_main=args.max_chunk_main,
                results_cache=results_cache,
            )
            all_meta.append(m)
            rel_paths.append(f"lean/Kepler/Nli/Has140/Cert{tag}.lean")
            total_lines += m["lines"]

        print(
            f"[SUMMARY] 18 files | total_lines={total_lines} | "
            f"total_main={sum(m['total_main'] for m in all_meta)} | "
            f"total_leaves={sum(m['total_leaves'] for m in all_meta)} | "
            f"max_lines={max(m['lines'] for m in all_meta)} | "
            f"max_chunk_main={max(m['max_chunk_main'] for m in all_meta)} | "
            f"git_policy={check_git_policy(len(all_meta) + 1, total_lines + 421)}"
        )
        if args.manifest:
            # Write manifest relative to out_dir's repo-like parent (lean/Kepler/Nli/Has140/Cert*.lean)
            # We compute base_dir such that base_dir / "lean/Kepler/Nli/Has140/..." == out_path
            # Here out_dir is .../src/Kepler/Nli/Has140, so we write paths relative to out_dir's grandparent src/
            # using canonical `Kepler/Nli/Has140/Cert<tag>.lean` so it matches both src/ and lean/!
            canon_rels = [f"Kepler/Nli/Has140/Cert{d.replace('_', '')}.lean" for d in ALL18_DEBTS]
            src_root = out_dir.parent.parent.parent
            n_ent = write_manifest(args.manifest, canon_rels, src_root)
            chk, errs = verify_manifest(args.manifest, src_root)
            assert not errs and chk == n_ent, f"Manifest verify failed: {errs}"
            print(f"[MANIFEST OK] {args.manifest} ({n_ent} entries verified)")
        if args.meta_json:
            Path(args.meta_json).write_text(json.dumps(all_meta, indent=2), encoding="utf-8")
            print(f"[META OK] {args.meta_json}")
    else:
        assert args.debt and args.out, "Provide either --all18 or both --debt and --out"
        emit_debt_cert(
            args.debt,
            Path(args.out),
            with_neg_controls=args.neg_controls,
            max_chunk_main=args.max_chunk_main,
        )


if __name__ == "__main__":
    main()
