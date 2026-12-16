#!/usr/bin/env python3
"""emit_close_has1.py — Emit CloseHas1.lean (all 14 T11-has1 debts), Close222.lean (bonus),
and ProbeHas1.lean (verbatim `#print axioms` + negative controls) from `cert_meta_has1.json`."""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT_DIR = Path(__file__).resolve().parent

sys.path.insert(0, str(REPO_ROOT))
from codegen.lib.emit import make_header, sha256_bytes, write_lean_file


def slot_branches(slot_id: int, cfg: list[int]) -> list[str]:
    m0, m3, m2 = cfg
    if slot_id == 4: return ["4"]
    if slot_id == 3: return ["3"] if m3 == 1 else ["3a", "3b"]
    if slot_id == 2: return ["2"] if m2 == 1 else (["2hi", "2lo"] if m2 == 2 else ["2hi3", "2mid", "2lo3"])
    if slot_id == 1: return ["1lo"]
    if slot_id == 0:
        if m0 == 1: return ["0"]
        if m0 == 2: return ["0lo", "0hi"]
        if m0 == 3: return ["0a", "0b", "0c"]
        if m0 == 4: return ["0a1", "0a2", "0b", "0c"]
    raise ValueError(slot_id)


def find_perm_expr(target: tuple[str, str, str], certified: dict[tuple[str, str, str], str]) -> str:
    a, b, c = target
    candidates = [
        ((a, b, c), []),
        ((b, a, c), ["StripHolds.all_swap13"]),
        ((a, c, b), ["StripHolds.all_swap23"]),
        ((c, b, a), ["StripHolds.all_swap12"]),
        ((c, a, b), ["StripHolds.all_swap13", "StripHolds.all_swap23"]),
        ((b, c, a), ["StripHolds.all_swap23", "StripHolds.all_swap13"]),
    ]
    for src, wrappers in candidates:
        if src in certified:
            expr = certified[src]
            for w in wrappers:
                expr = f"{w} ({expr})"
            return expr
    raise KeyError(f"No certified permutation found for {target} in {list(certified.keys())}")


def emit_ear_setup(pos: str, slot_id: int, cfg: list[int]) -> tuple[list[str], str, list[str]]:
    m0, m3, m2 = cfg
    if pos == "234":
        a_lo, a_hi, b_lo, b_hi, y_lo, y_hi = "h3", "h4", "h5", "h6", "h7", "h8"
        hc, de_name = "hc4", "hde4"
        de_expr = "deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4"
        a_ge0, b_ge0 = "(by linarith : (0 : ℝ) ≤ y2)", "(by linarith : (0 : ℝ) ≤ y3)"
        d_eq_fn = lambda k: f"r755D234_eq_{k}"
        act_fn = lambda k: f"active234_{k}"
    elif pos == "126":
        a_lo, a_hi, b_lo, b_hi, y_lo, y_hi = "h1", "h2", "h3", "h4", "h11", "h12"
        hc, de_name = "hc6", "hde6"
        de_expr = "deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4"
        a_ge0, b_ge0 = "(by linarith : (0 : ℝ) ≤ y1)", "(by linarith : (0 : ℝ) ≤ y2)"
        d_eq_fn = lambda k: f"r755D126_eq_{k}"
        act_fn = lambda k: f"active126_{k}"
    elif pos == "135":
        a_lo, a_hi, b_lo, b_hi, y_lo, y_hi = "h1", "h2", "h5", "h6", "h9", "h10"
        hc, de_name = "hc5", "hde5"
        de_expr = "deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4"
        a_ge0, b_ge0 = "(by linarith : (0 : ℝ) ≤ y1)", "(by linarith : (0 : ℝ) ≤ y3)"
        d_eq_fn = lambda k: f"r755D135_eq_{k}"
        act_fn = lambda k: f"active135_{k}"
    else:
        raise ValueError(pos)

    lines = []
    keys = slot_branches(slot_id, cfg)
    rname = f"hr_{pos}"
    if slot_id == 1:
        return [], rname, ["1lo"]
    elif slot_id == 4:
        lines.append(f"  obtain ⟨{de_name}, {de_name}_hi⟩ := {act_fn(4)} {hc}")
        lines.append(f"  have {rname} := earLower_slot4 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name} {de_name}_hi")
    elif slot_id == 3:
        lines.append(f"  obtain ⟨{de_name}_16, {de_name}_hi⟩ := {act_fn(3)} {hc}")
        lines.append(f"  have {de_name} : 0 ≤ {de_expr} := by linarith [{de_name}_16]")
        rw_d = f"{d_eq_fn(3)} (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) {a_ge0} {b_ge0}"
        if m3 == 1:
            lines.append(f"  have {rname} := earLower_slot3_m1 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name}_16 {de_name}_hi")
            lines.append(f"  rw [← {rw_d}] at {rname}")
        else:
            lines.append(f"  have {rname} := earLower_slot3_m2 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name}_16 {de_name}_hi")
            lines.append(f"  dsimp only at {rname}; rw [← {rw_d}] at {rname}")
    elif slot_id == 2:
        lines.append(f"  have {de_name}_100 := {act_fn(2)} {hc}")
        lines.append(f"  have {de_name} : 0 ≤ {de_expr} := by linarith [{de_name}_100]")
        rw_d = f"{d_eq_fn(2)} (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) {a_ge0} {b_ge0}"
        if m2 == 1:
            lines.append(f"  have {rname} := earLower_slot2_m1 {a_hi} {b_hi} {y_lo} {de_name}_100")
            lines.append(f"  rw [← {rw_d}] at {rname}")
        elif m2 == 2:
            lines.append(f"  have {rname} := earLower_slot2_m2 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name}_100")
            lines.append(f"  dsimp only at {rname}; rw [← {rw_d}] at {rname}")
        else:
            lines.append(f"  have {rname} := earLower_slot2_m3 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name}_100")
            lines.append(f"  dsimp only at {rname}; rw [← {rw_d}] at {rname}")
    elif slot_id == 0:
        lines.append(f"  obtain ⟨{de_name}, {de_name}_6⟩ := {act_fn(0)} {hc}")
        if m0 == 1:
            lines.append(f"  have {rname} := earLower_slot0_m1 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name} {de_name}_6")
        elif m0 == 2:
            lines.append(f"  have {rname} := earLower_slot0_m2 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name} {de_name}_6")
        elif m0 == 3:
            lines.append(f"  have {rname} := earLower_slot0_m3 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name} {de_name}_6")
        elif m0 == 4:
            lines.append(f"  have {rname} := earLower_slot0_m4 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name} {de_name}_6")
    return lines, rname, keys


def emit_lmin_fact(pos: str, slot_id: int) -> str:
    if pos == "234":
        a_lo, a_hi, b_lo, b_hi, y_lo, y_hi = "h3", "h4", "h5", "h6", "h7", "h8"
        de, tag = "hde4", "4"
    elif pos == "126":
        a_lo, a_hi, b_lo, b_hi, y_lo, y_hi = "h1", "h2", "h3", "h4", "h11", "h12"
        de, tag = "hde6", "6"
    elif pos == "135":
        a_lo, a_hi, b_lo, b_hi, y_lo, y_hi = "h1", "h2", "h5", "h6", "h9", "h10"
        de, tag = "hde5", "5"
    else:
        raise ValueError(pos)
    if slot_id == 4:
        return f"  have hLmin{tag} := affLmin_le_of_slot4 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de} {de}_hi"
    if slot_id == 3:
        return f"  have hLmin{tag} := affLmin_le_of_slot3 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de}_16 {de}_hi"
    if slot_id == 0:
        return f"  have hLmin{tag} := affLmin_le_of_slot0 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de} {de}_6"
    raise ValueError(slot_id)


def emit_cat1_leaf(si: int, sj: int, sk: int, chosen_vars: list[str], strip_expr: str, indent: int) -> list[str]:
    """Emit the 3-step ear flattening + `close_from_flat3` inside one `rcases` branch for Category 1.
    At this point, ALL `1`-slots have ALREADY been flattened to `3.01` with `ht_cur` and `he_cur`!"""
    sp = " " * indent
    v234, v126, v135 = chosen_vars
    out = []
    # Current y4, y5, y6 bounds:
    c4_lo, c4_hi = ("(le_rfl : (3.01 : ℝ) ≤ 3.01)", "(by norm_num : (3.01 : ℝ) ≤ 3.915)") if si == 1 else ("h7", "h8")
    c5_lo, c5_hi = ("(le_rfl : (3.01 : ℝ) ≤ 3.01)", "(by norm_num : (3.01 : ℝ) ≤ 3.915)") if sk == 1 else ("h9", "h10")
    c6_lo, c6_hi = ("(le_rfl : (3.01 : ℝ) ≤ 3.01)", "(by norm_num : (3.01 : ℝ) ≤ 3.915)") if sj == 1 else ("h11", "h12")

    cur_ht = "ht_s1"
    cur_he = "he_s1"
    step = 0
    # Flatten remaining non-1 slots in order: 4 (234), 5 (135), 6 (126)
    if si != 1:
        step += 1
        out.append(
            f"{sp}have hf{step} := flatten_ear_y4 h1 h2 h3 h4 h5 h6 "
            f"{c4_lo} {c4_hi} {c5_lo} {c5_hi} {c6_lo} {c6_hi} {v234}.1 {v234}.2.1 {cur_he} hde4"
        )
        out.append(f"{sp}have ht{step} := le_trans hf{step}.1 {cur_ht}; have he{step} := hf{step}.2")
        cur_ht, cur_he = f"ht{step}", f"he{step}"
        c4_lo, c4_hi = f"{v234}.1", f"(le_trans {v234}.2.1 h8)"
    if sk != 1:
        step += 1
        out.append(
            f"{sp}have hf{step} := flatten_ear_y5 h1 h2 h3 h4 h5 h6 "
            f"{c4_lo} {c4_hi} {c5_lo} {c5_hi} {c6_lo} {c6_hi} {v135}.1 {v135}.2.1 {cur_he} hde5"
        )
        out.append(f"{sp}have ht{step} := le_trans hf{step}.1 {cur_ht}; have he{step} := hf{step}.2")
        cur_ht, cur_he = f"ht{step}", f"he{step}"
        c5_lo, c5_hi = f"{v135}.1", f"(le_trans {v135}.2.1 h10)"
    if sj != 1:
        step += 1
        out.append(
            f"{sp}have hf{step} := flatten_ear_y6 h1 h2 h3 h4 h5 h6 "
            f"{c4_lo} {c4_hi} {c5_lo} {c5_hi} {c6_lo} {c6_hi} {v126}.1 {v126}.2.1 {cur_he} hde6"
        )
        out.append(f"{sp}have ht{step} := le_trans hf{step}.1 {cur_ht}; have he{step} := hf{step}.2")
        cur_ht, cur_he = f"ht{step}", f"he{step}"
        c6_lo, c6_hi = f"{v126}.1", f"(le_trans {v126}.2.1 h12)"

    # Forward-rewrite slotY slot_1lo -> 3.01 inside close_from_flat3 arguments (never over-rewrites!)
    l4l = "(by rw [slotY_1lo])" if si == 1 else f"{v234}.1"
    l4h = "(by rw [slotY_1lo]; norm_num)" if si == 1 else f"(le_trans {v234}.2.1 h8)"
    l5l = "(by rw [slotY_1lo])" if sk == 1 else f"{v135}.1"
    l5h = "(by rw [slotY_1lo]; norm_num)" if sk == 1 else f"(le_trans {v135}.2.1 h10)"
    l6l = "(by rw [slotY_1lo])" if sj == 1 else f"{v126}.1"
    l6h = "(by rw [slotY_1lo]; norm_num)" if sj == 1 else f"(le_trans {v126}.2.1 h12)"

    d234 = "(by rw [slotD_1lo, r755D234_eq_1])" if si == 1 else f"{v234}.2.2"
    d126 = "(by rw [slotD_1lo, r755D126_eq_1])" if sj == 1 else f"{v126}.2.2"
    d135 = "(by rw [slotD_1lo, r755D135_eq_1])" if sk == 1 else f"{v135}.2.2"

    ht_arg = f"(by simp only [slotY_1lo]; exact {cur_ht})"
    he_arg = f"(by simp only [slotY_1lo]; exact {cur_he})"
    out.append(
        f"{sp}exact close_from_flat3 h1 h2 h3 h4 h5 h6 {l4l} {l4h} {l5l} {l5h} {l6l} {l6h} "
        f"{ht_arg} {he_arg} {d234} {d126} {d135} ({strip_expr})"
    )
    return out


def emit_cat1_rcases(
    si: int, sj: int, sk: int,
    rnames: list[str],
    branch_lists: list[list[str]],
    certified: dict[tuple[str, str, str], str],
    indent: int = 2,
    chosen_vars: list[str] | None = None,
    chosen_keys: list[str] | None = None,
) -> list[str]:
    chosen_vars = chosen_vars or []
    chosen_keys = chosen_keys or []
    sp = " " * indent
    idx = len(chosen_keys)
    if idx == 3:
        expr = find_perm_expr(tuple(chosen_keys), certified)
        return emit_cat1_leaf(si, sj, sk, chosen_vars, expr, indent)
    keys = branch_lists[idx]
    rname = rnames[idx]
    vname = f"e{idx}"
    if len(keys) == 1:
        return emit_cat1_rcases(
            si, sj, sk, rnames, branch_lists, certified, indent,
            chosen_vars + [rname], chosen_keys + [keys[0]],
        )
    pat = " | ".join([vname] * len(keys))
    out = [f"{sp}rcases {rname} with {pat}"]
    for k in keys:
        sub = emit_cat1_rcases(
            si, sj, sk, rnames, branch_lists, certified, indent + 2,
            chosen_vars + [vname], chosen_keys + [k],
        )
        out.append(f"{sp}· {sub[0].lstrip()}")
        out.extend(sub[1:])
    return out


def emit_strip_decls(m: dict) -> tuple[list[str], dict[tuple[str, str, str], str]]:
    tag = m["tag"]
    lines = []
    certified: dict[tuple[str, str, str], str] = {}
    for st in m["strips"]:
        suf = st["suf"]
        k0, k1, k2 = st["slot_keys"]
        sm = st["sm"]
        bk = st["box_kind"]
        cname = f"strip_{tag}{suf}"
        p_ref = f"Cert{tag}.params{tag}{suf}"
        t_ref = f"Cert{tag}.tree{tag}{suf}"
        c_ref = f"Cert{tag}.cert{tag}{suf}"
        if bk == "full":
            if sm == "none":
                proof = f"stripHolds_of_cert_none {p_ref} {t_ref} rfl {c_ref}"
            elif sm == "ord13":
                proof = f"stripHolds_of_cert_ord13 {p_ref} {t_ref} rfl rfl {c_ref}"
            elif sm == "ord23":
                proof = f"stripHolds_of_cert_ord23 {p_ref} {t_ref} rfl rfl {c_ref}"
            elif sm == "ord12":
                proof = f"stripHolds_of_cert_ord12 {p_ref} {t_ref} rfl rfl {c_ref}"
            elif sm == "ord123":
                proof = f"stripHolds_of_cert_ord123 {p_ref} {t_ref} rfl rfl rfl {c_ref}"
            else:
                raise ValueError(sm)
            lines.append(
                f"private theorem {cname} : ∀ y1 y2 y3, StripHolds slot_{k0} slot_{k1} slot_{k2} y1 y2 y3 :=\n"
                f"  {proof}"
            )
            certified[(k0, k1, k2)] = cname
        else:
            if sm == "none":
                proof = f"stripHoldsC4_of_cert_none {p_ref} {t_ref} rfl rfl {c_ref}"
            elif sm == "ord23":
                proof = f"stripHoldsC4_of_cert_ord23 {p_ref} {t_ref} rfl rfl rfl {c_ref}"
            else:
                raise ValueError(sm)
            lines.append(
                f"private theorem {cname} : ∀ y1 y2 y3, StripHoldsC4 slot_{k0} slot_{k1} slot_{k2} y1 y2 y3 :=\n"
                f"  {proof}"
            )
    return lines, certified


def emit_122_body(certified: dict[tuple[str, str, str], str]) -> list[str]:
    s_hh = find_perm_expr(("1lo", "2hi", "2hi"), certified)
    s_hl = find_perm_expr(("1lo", "2hi", "2lo"), certified)
    s_lh = find_perm_expr(("1lo", "2lo", "2hi"), certified)
    s_ll = find_perm_expr(("1lo", "2lo", "2lo"), certified)
    return [
        "theorem mainEstimate_7550003505_1_2_2_proved : mainEstimate_7550003505_1_2_2 := by",
        "  apply r755Ineq_of_active 1 2 2",
        "  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 _hc4 hc6 hc5",
        "  have hde6_100 := active126_2 hc6",
        "  have hde6 : 0 ≤ deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := by linarith [hde6_100]",
        "  have hde5_100 := active135_2 hc5",
        "  have hde5 : 0 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by linarith [hde5_100]",
        "  -- Helper: once y4 is lowered to 3.01, finish via m2 strips on (y6, y5)",
        "  have close_1lo : taum y1 y2 y3 3.01 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 →",
        "      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) ((3.01 : ℝ) * 3.01) (y5 * y5) (y6 * y6) →",
        "      taum y1 y2 y3 y4 y5 y6 + r755D234_t11 1 y1 y2 y3 y4 y5 y6 +",
        "        r755D126_t11 2 y1 y2 y3 y4 y5 y6 + r755D135_t11 2 y1 y2 y3 y4 y5 y6 > 0.712 := by",
        "    intro ht_s1 he_s1",
        "    have hr_126 := earLower_slot2_m2 h1 h2 h3 h4 h11 h12 hde6_100",
        "    dsimp only at hr_126; rw [← r755D126_eq_2 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) (by linarith : (0 : ℝ) ≤ y1) (by linarith : (0 : ℝ) ≤ y2)] at hr_126",
        "    have hr_135 := earLower_slot2_m2 h1 h2 h5 h6 h9 h10 hde5_100",
        "    dsimp only at hr_135; rw [← r755D135_eq_2 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) (by linarith : (0 : ℝ) ≤ y1) (by linarith : (0 : ℝ) ≤ y3)] at hr_135",
        "    rcases hr_126 with e1 | e1 <;> rcases hr_135 with e2 | e2",
        "    · have hf1 := flatten_ear_y5 h1 h2 h3 h4 h5 h6 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num : (3.01 : ℝ) ≤ 3.915) h9 h10 h11 h12 e2.1 e2.2.1 he_s1 hde5",
        "      have ht1 := le_trans hf1.1 ht_s1",
        "      have hf2 := flatten_ear_y6 h1 h2 h3 h4 h5 h6 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num : (3.01 : ℝ) ≤ 3.915) e2.1 (le_trans e2.2.1 h10) h11 h12 e1.1 e1.2.1 hf1.2 hde6",
        "      have ht2 := le_trans hf2.1 ht1; have he2 := hf2.2",
        "      rw [← slotY_1lo y2 y3] at ht2 he2",
        f"      exact close_from_flat3 h1 h2 h3 h4 h5 h6 (by rw [slotY_1lo]) (by rw [slotY_1lo]; norm_num) e2.1 (le_trans e2.2.1 h10) e1.1 (le_trans e1.2.1 h12) ht2 he2 (by rw [slotD_1lo, r755D234_eq_1]) e1.2.2 e2.2.2 ({s_hh})",
        "    · have hf1 := flatten_ear_y5 h1 h2 h3 h4 h5 h6 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num : (3.01 : ℝ) ≤ 3.915) h9 h10 h11 h12 e2.1 e2.2.1 he_s1 hde5",
        "      have ht1 := le_trans hf1.1 ht_s1",
        "      have hf2 := flatten_ear_y6 h1 h2 h3 h4 h5 h6 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num : (3.01 : ℝ) ≤ 3.915) e2.1 (le_trans e2.2.1 h10) h11 h12 e1.1 e1.2.1 hf1.2 hde6",
        "      have ht2 := le_trans hf2.1 ht1; have he2 := hf2.2",
        "      rw [← slotY_1lo y2 y3] at ht2 he2",
        f"      exact close_from_flat3 h1 h2 h3 h4 h5 h6 (by rw [slotY_1lo]) (by rw [slotY_1lo]; norm_num) e2.1 (le_trans e2.2.1 h10) e1.1 (le_trans e1.2.1 h12) ht2 he2 (by rw [slotD_1lo, r755D234_eq_1]) e1.2.2 e2.2.2 ({s_hl})",
        "    · have hf1 := flatten_ear_y5 h1 h2 h3 h4 h5 h6 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num : (3.01 : ℝ) ≤ 3.915) h9 h10 h11 h12 e2.1 e2.2.1 he_s1 hde5",
        "      have ht1 := le_trans hf1.1 ht_s1",
        "      have hf2 := flatten_ear_y6 h1 h2 h3 h4 h5 h6 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num : (3.01 : ℝ) ≤ 3.915) e2.1 (le_trans e2.2.1 h10) h11 h12 e1.1 e1.2.1 hf1.2 hde6",
        "      have ht2 := le_trans hf2.1 ht1; have he2 := hf2.2",
        "      rw [← slotY_1lo y2 y3] at ht2 he2",
        f"      exact close_from_flat3 h1 h2 h3 h4 h5 h6 (by rw [slotY_1lo]) (by rw [slotY_1lo]; norm_num) e2.1 (le_trans e2.2.1 h10) e1.1 (le_trans e1.2.1 h12) ht2 he2 (by rw [slotD_1lo, r755D234_eq_1]) e1.2.2 e2.2.2 ({s_lh})",
        "    · have hf1 := flatten_ear_y5 h1 h2 h3 h4 h5 h6 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num : (3.01 : ℝ) ≤ 3.915) h9 h10 h11 h12 e2.1 e2.2.1 he_s1 hde5",
        "      have ht1 := le_trans hf1.1 ht_s1",
        "      have hf2 := flatten_ear_y6 h1 h2 h3 h4 h5 h6 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num : (3.01 : ℝ) ≤ 3.915) e2.1 (le_trans e2.2.1 h10) h11 h12 e1.1 e1.2.1 hf1.2 hde6",
        "      have ht2 := le_trans hf2.1 ht1; have he2 := hf2.2",
        "      rw [← slotY_1lo y2 y3] at ht2 he2",
        f"      exact close_from_flat3 h1 h2 h3 h4 h5 h6 (by rw [slotY_1lo]) (by rw [slotY_1lo]; norm_num) e2.1 (le_trans e2.2.1 h10) e1.1 (le_trans e1.2.1 h12) ht2 he2 (by rw [slotD_1lo, r755D234_eq_1]) e1.2.2 e2.2.2 ({s_ll})",
        "  by_cases hC4 : 2.34 ≤ y1 ∧ y2 ≤ 2.26 ∧ y3 ≤ 2.26",
        "  · rcases le_or_gt (0 : ℝ) (Kepler.Text.TaylorSecond.NLI6.LP829Family.targetP3d (y4 * y4) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3]) with hP4 | hP4",
        "    · obtain ⟨ht_s1, he_s1⟩ := flatten_slot1_y4_of_nonnegP h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 hP4",
        "      exact close_1lo ht_s1 he_s1",
        "    · have hr6 := earLower_slot2_m1 h2 h4 h11 hde6_100",
        "      rw [← r755D126_eq_2 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) (by linarith : (0 : ℝ) ≤ y1) (by linarith : (0 : ℝ) ≤ y2)] at hr6",
        "      have hr5 := earLower_slot2_m1 h2 h6 h9 hde5_100",
        "      rw [← r755D135_eq_2 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) (by linarith : (0 : ℝ) ≤ y1) (by linarith : (0 : ℝ) ≤ y3)] at hr5",
        "      have hf5 := flatten_ear_y5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hr5.1 hr5.2.1 he0 hde5",
        "      have hf6 := flatten_ear_y6 h1 h2 h3 h4 h5 h6 h7 h8 hr5.1 (le_trans hr5.2.1 h10) h11 h12 hr6.1 hr6.2.1 hf5.2 hde6",
        "      have hY2_5 : slotY slot_2 y1 y3 = (3.01 : ℝ) := by unfold slotY slot_2 cqrToR toQR; norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]",
        "      have hY2_6 : slotY slot_2 y1 y2 = (3.01 : ℝ) := by unfold slotY slot_2 cqrToR toQR; norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]",
        "      have htaum_301 : taum y1 y2 y3 y4 3.01 3.01 ≤ taum y1 y2 y3 y4 y5 y6 := by",
        "        have hcomb := le_trans hf6.1 hf5.1; rw [hY2_5, hY2_6] at hcomb; exact hcomb",
        "      obtain ⟨hpush, he3915, hD3915⟩ := push_slot1_y4_C4_negP hC4.1 h2 h3 hC4.2.1 h5 hC4.2.2 h7 h8 hP4",
        "      have hm := strip_122_hi y1 y2 y3 hC4.1 h2 h3 hC4.2.1 h5 hC4.2.2",
        "        (by rw [slotY_1hi, hY2_5, hY2_6]; exact he3915)",
        "        (by rw [slotY_1hi, hY2_5, hY2_6]; exact hD3915)",
        "      rw [slotY_1hi, hY2_5, hY2_6, slotD_1hi] at hm",
        "      rw [r755D234_eq_1]; linarith [hr6.2.2, hr5.2.2]",
        "  · have hout : y1 ≤ 2.34 ∨ 2.26 ≤ y2 ∨ 2.26 ≤ y3 := by",
        "      by_contra h; push Not at h; exact hC4 ⟨h.1.le, h.2.1.le, h.2.2.le⟩",
        "    obtain ⟨ht_s1, he_s1⟩ := flatten_slot1_y4_outside_C4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 hout",
        "    exact close_1lo ht_s1 he_s1",
    ]


def emit_112_body(certified: dict[tuple[str, str, str], str]) -> list[str]:
    s_lo = find_perm_expr(("1lo", "1lo", "2"), certified)
    return [
        "theorem mainEstimate_7550003505_1_1_2_proved : mainEstimate_7550003505_1_1_2 := by",
        "  apply r755Ineq_of_active 1 1 2",
        "  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 _hc4 _hc6 hc5",
        "  have hde5_100 := active135_2 hc5",
        "  have hde5 : 0 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by linarith [hde5_100]",
        "  have hr5 := earLower_slot2_m1 h2 h6 h9 hde5_100",
        "  rw [← r755D135_eq_2 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) (by linarith : (0 : ℝ) ≤ y1) (by linarith : (0 : ℝ) ≤ y3)] at hr5",
        "  have hY2_5 : slotY slot_2 y1 y3 = (3.01 : ℝ) := by unfold slotY slot_2 cqrToR toQR; norm_num [Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]",
        "  have hf5 := flatten_ear_y5 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hr5.1 hr5.2.1 he0 hde5",
        "  rw [hY2_5] at hf5",
        "  have close_both_lo : taum y1 y2 y3 3.01 3.01 3.01 ≤ taum y1 y2 y3 y4 3.01 y6 →",
        "      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) →",
        "      taum y1 y2 y3 y4 y5 y6 + r755D234_t11 1 y1 y2 y3 y4 y5 y6 +",
        "        r755D126_t11 1 y1 y2 y3 y4 y5 y6 + r755D135_t11 2 y1 y2 y3 y4 y5 y6 > 0.712 := by",
        "    intro ht_b he_b",
        "    have ht_all := le_trans ht_b hf5.1",
        f"    exact close_from_flat3 h1 h2 h3 h4 h5 h6 (by rw [slotY_1lo]) (by rw [slotY_1lo]; norm_num) hr5.1 (le_trans hr5.2.1 h10) (by rw [slotY_1lo]) (by rw [slotY_1lo]; norm_num) (by simp only [slotY_1lo, hY2_5]; exact ht_all) (by simp only [slotY_1lo, hY2_5]; exact he_b) (by rw [slotD_1lo, r755D234_eq_1]) (by rw [slotD_1lo, r755D126_eq_1]) hr5.2.2 ({s_lo})",
        "  by_cases hC4 : 2.34 ≤ y1 ∧ y2 ≤ 2.26 ∧ y3 ≤ 2.26",
        "  · have hout6 : y3 ≤ 2.34 ∨ 2.26 ≤ y1 ∨ 2.26 ≤ y2 := Or.inl (by linarith [hC4.2.2])",
        "    obtain ⟨ht6, he6⟩ := flatten_slot1_y6_outside_C6 h1 h2 h3 h4 h5 h6 h7 h8 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) h11 h12 hf5.2 hout6",
        "    rcases le_or_gt (0 : ℝ) (Kepler.Text.TaylorSecond.NLI6.LP829Family.targetP3d (y4 * y4) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3]) with hP4 | hP4",
        "    · obtain ⟨ht4, he4⟩ := flatten_slot1_y4_of_nonnegP h1 h2 h3 h4 h5 h6 h7 h8 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) he6 hP4",
        "      exact close_both_lo (le_trans ht4 ht6) he4",
        "    · obtain ⟨hpush, he3915, hD3915⟩ := push_slot1_y4_C4_negP hC4.1 h2 h3 hC4.2.1 h5 hC4.2.2 h7 h8 hP4",
        "      have hm := strip_112_hi y1 y2 y3 hC4.1 h2 h3 hC4.2.1 h5 hC4.2.2",
        "        (by rw [slotY_1hi, slotY_1lo, hY2_5]; exact he3915)",
        "        (by rw [slotY_1hi, slotY_1lo, hY2_5]; exact hD3915)",
        "      rw [slotY_1hi, slotY_1lo, hY2_5, slotD_1hi, slotD_1lo] at hm",
        "      rw [r755D234_eq_1, r755D126_eq_1]; linarith [hf5.1, ht6, hpush, hr5.2.2]",
        "  · have hout4 : y1 ≤ 2.34 ∨ 2.26 ≤ y2 ∨ 2.26 ≤ y3 := by",
        "      by_contra h; push Not at h; exact hC4 ⟨h.1.le, h.2.1.le, h.2.2.le⟩",
        "    obtain ⟨ht4, he4⟩ := flatten_slot1_y4_outside_C4 h1 h2 h3 h4 h5 h6 h7 h8 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) h11 h12 hf5.2 hout4",
        "    by_cases hC6 : 2.34 ≤ y3 ∧ y1 ≤ 2.26 ∧ y2 ≤ 2.26",
        "    · -- Swap y1 <-> y3, y4 <-> y6 to map C6 onto C4!",
        "      have he4' : 0 ≤ eulerAX_t11 (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) := by",
        "        rw [eulerAX_swap13]; exact he4",
        "      rcases le_or_gt (0 : ℝ) (Kepler.Text.TaylorSecond.NLI6.LP829Family.targetP3d (y6 * y6) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y3, y2, y1]) with hP6 | hP6",
        "      · obtain ⟨ht6', he6'⟩ := flatten_slot1_y4_of_nonnegP h5 h6 h3 h4 h1 h2 h11 h12 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) he4' hP6",
        "        rw [taum_swap13 y1 y2 y3 3.01 3.01 3.01, taum_swap13 y1 y2 y3 3.01 3.01 y6] at ht6'",
        "        rw [eulerAX_swap13] at he6'",
        "        exact close_both_lo (le_trans ht6' ht4) he6'",
        "      · obtain ⟨hpush, he3915, hD3915⟩ := push_slot1_y4_C4_negP hC6.1 h6 h3 hC6.2.2 h1 hC6.2.1 h11 h12 hP6",
        "        have hY2_5s : slotY slot_2 y3 y1 = (3.01 : ℝ) := by rw [slotY_comm]; exact hY2_5",
        "        have hm := strip_112_hi y3 y2 y1 hC6.1 h6 h3 hC6.2.2 h1 hC6.2.1",
        "          (by rw [slotY_1hi, slotY_1lo, hY2_5s]; exact he3915)",
        "          (by rw [slotY_1hi, slotY_1lo, hY2_5s]; exact hD3915)",
        "        rw [slotY_1hi, slotY_1lo, hY2_5s, slotD_1hi, slotD_1lo, slotD_comm slot_2 y3 y1] at hm",
        "        rw [taum_swap13 y1 y2 y3 3.01 3.01 3.915, taum_swap13 y1 y2 y3 3.01 3.01 y6] at hpush",
        "        rw [taum_swap13 y1 y2 y3 3.01 3.01 3.915] at hm",
        "        rw [r755D234_eq_1, r755D126_eq_1]; linarith [hf5.1, ht4, hpush, hr5.2.2]",
        "    · have hout6 : y3 ≤ 2.34 ∨ 2.26 ≤ y1 ∨ 2.26 ≤ y2 := by",
        "        by_contra h; push Not at h; exact hC6 ⟨h.1.le, h.2.1.le, h.2.2.le⟩",
        "      obtain ⟨ht6, he6⟩ := flatten_slot1_y6_outside_C6 h1 h2 h3 h4 h5 h6 (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) (le_rfl : (3.01 : ℝ) ≤ 3.01) (by norm_num) h11 h12 he4 hout6",
        "      exact close_both_lo (le_trans ht6 ht4) he6",
    ]


def emit_close_has1(meta_list: list[dict], src_dir: Path):
    has1_meta = [m for m in meta_list if m["debt"] != "2_2_2"]
    tags = [m["tag"] for m in has1_meta]
    input_digest = sha256_bytes(json.dumps(has1_meta, sort_keys=True).encode())
    header = make_header(
        generator="codegen/nli_has140/emit_close_has1.py",
        input_sha256=input_digest,
        note="Complete closure of ALL 14 remaining T11-has1 open sorrys (100% of 33-triple 7550003505 cleared!)",
    )
    lines = [
        header,
        "import Kepler.Nli.Has140.Has140Slot1Kit",
    ] + [f"import Kepler.Nli.Has140.Cert{t}" for t in tags] + [
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 40000",
        "set_option maxHeartbeats 4000000",
        "",
        "namespace Kepler.Nli.Has140.CloseHas1",
        "",
        "open Kepler.Text",
        "open Kepler.Nli.Has140",
        "open Kepler.Nli.Has140.Core",
        "open Kepler.Nli.Has140.CloseKit",
        "open Kepler.Nli.Has140.Slot1Kit",
        "",
    ]

    for m in has1_meta:
        debt = m["debt"]
        si, sj, sk = [int(x) for x in debt.split("_")]
        cfg = m["cfg"]
        lines.append(
            f"/-! ### Closure of `mainEstimate_7550003505_{debt}` "
            f"(`{m['total_leaves']}` leaves: `{m['total_main']}` main / `{m['total_euler']}` euler / `{m['total_sym']}` sym) -/"
        )
        lines.append("")
        sdecls, certified = emit_strip_decls(m)
        lines.extend(sdecls)
        lines.append("")
        lines.append(f"/-- **Closure theorem for T11-has1 debt `nliT11_7550003505_{debt}`**. -/")

        if debt == "1_2_2":
            lines.extend(emit_122_body(certified))
            lines.append("")
            continue
        if debt == "1_1_2":
            lines.extend(emit_112_body(certified))
            lines.append("")
            continue

        # Category 1: has at least one {0, 3, 4} anchor!
        lines.append(f"theorem mainEstimate_7550003505_{debt}_proved : mainEstimate_7550003505_{debt} := by")
        lines.append(f"  apply r755Ineq_of_active {si} {sj} {sk}")
        hc4_n = "_hc4" if si == 1 else "hc4"
        hc6_n = "_hc6" if sj == 1 else "hc6"
        hc5_n = "_hc5" if sk == 1 else "hc5"
        lines.append(f"  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 {hc4_n} {hc6_n} {hc5_n}")
        l234, r234, k234 = emit_ear_setup("234", si, cfg)
        l126, r126, k126 = emit_ear_setup("126", sj, cfg)
        l135, r135, k135 = emit_ear_setup("135", sk, cfg)
        lines.extend(l234); lines.extend(l126); lines.extend(l135)

        # Pick anchor slot in {0, 3, 4}
        anchors = []
        if si in (0, 3, 4):
            lines.append(emit_lmin_fact("234", si)); anchors.append("4")
        if sj in (0, 3, 4):
            lines.append(emit_lmin_fact("126", sj)); anchors.append("6")
        if sk in (0, 3, 4):
            lines.append(emit_lmin_fact("135", sk)); anchors.append("5")
        assert anchors, f"No anchor for {debt}"

        # Flatten all 1-slots down to 3.01 FIRST (before touching anchor!)
        lines.append("  have ht_s0 : taum y1 y2 y3 y4 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 := le_rfl")
        cur_ht, cur_he = "ht_s0", "he0"
        c4_l, c4_h = "h7", "h8"
        c5_l, c5_h = "h9", "h10"
        c6_l, c6_h = "h11", "h12"
        s1_idx = 0
        if si == 1:
            s1_idx += 1
            lm = "Or.inl hLmin5" if "5" in anchors else "Or.inr hLmin6"
            lines.append(
                f"  obtain ⟨ht_f{s1_idx}, he_f{s1_idx}⟩ := flatten_slot1_y4_of_Lmin h1 h2 h3 h4 h5 h6 "
                f"{c4_l} {c4_h} {c5_l} {c5_h} {c6_l} {c6_h} {cur_he} ({lm})"
            )
            lines.append(f"  have ht_c{s1_idx} := le_trans ht_f{s1_idx} {cur_ht}")
            cur_ht, cur_he = f"ht_c{s1_idx}", f"he_f{s1_idx}"
            c4_l, c4_h = "(le_rfl : (3.01 : ℝ) ≤ 3.01)", "(by norm_num : (3.01 : ℝ) ≤ 3.915)"
        if sj == 1:
            s1_idx += 1
            lm = "Or.inl hLmin4" if "4" in anchors else "Or.inr hLmin5"
            lines.append(
                f"  obtain ⟨ht_f{s1_idx}, he_f{s1_idx}⟩ := flatten_slot1_y6_of_Lmin h1 h2 h3 h4 h5 h6 "
                f"{c4_l} {c4_h} {c5_l} {c5_h} {c6_l} {c6_h} {cur_he} ({lm})"
            )
            lines.append(f"  have ht_c{s1_idx} := le_trans ht_f{s1_idx} {cur_ht}")
            cur_ht, cur_he = f"ht_c{s1_idx}", f"he_f{s1_idx}"
            c6_l, c6_h = "(le_rfl : (3.01 : ℝ) ≤ 3.01)", "(by norm_num : (3.01 : ℝ) ≤ 3.915)"
        if sk == 1:
            s1_idx += 1
            lm = "Or.inl hLmin6" if "6" in anchors else "Or.inr hLmin4"
            lines.append(
                f"  obtain ⟨ht_f{s1_idx}, he_f{s1_idx}⟩ := flatten_slot1_y5_of_Lmin h1 h2 h3 h4 h5 h6 "
                f"{c4_l} {c4_h} {c5_l} {c5_h} {c6_l} {c6_h} {cur_he} ({lm})"
            )
            lines.append(f"  have ht_c{s1_idx} := le_trans ht_f{s1_idx} {cur_ht}")
            cur_ht, cur_he = f"ht_c{s1_idx}", f"he_f{s1_idx}"
            c5_l, c5_h = "(le_rfl : (3.01 : ℝ) ≤ 3.01)", "(by norm_num : (3.01 : ℝ) ≤ 3.915)"
        lines.append(f"  have ht_s1 := {cur_ht}; have he_s1 := {cur_he}")

        lines.extend(emit_cat1_rcases(si, sj, sk, [r234, r126, r135], [k234, k126, k135], certified, indent=2))
        lines.append("")

    lines.append("end Kepler.Nli.Has140.CloseHas1")
    lines.append("")
    out_path = src_dir / "CloseHas1.lean"
    source = "\n".join(lines)
    digest = write_lean_file(out_path, source, max_lines=2000, forbid_heavy_imports=False)
    print(f"[CLOSE OK] {out_path.name} | debts={len(has1_meta)} | lines={source.count(chr(10))} | sha256={digest[:12]}")


def emit_close_222(meta_list: list[dict], src_dir: Path):
    m222 = [m for m in meta_list if m["debt"] == "2_2_2"][0]
    input_digest = sha256_bytes(json.dumps(m222, sort_keys=True).encode())
    header = make_header(
        generator="codegen/nli_has140/emit_close_has1.py",
        input_sha256=input_digest,
        note="Standalone 29-leaf Has140 replacement proof for T11Pilot755 (2_2_2: 354 files / 1.35 GB -> 2 files / ~0.4 MB)",
    )
    lines = [
        header,
        "import Kepler.Nli.Has140.Has140CloseKit",
        "import Kepler.Nli.Has140.Cert222",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 40000",
        "set_option maxHeartbeats 4000000",
        "",
        "namespace Kepler.Nli.Has140.Close222",
        "",
        "open Kepler.Text",
        "open Kepler.Nli.Has140",
        "open Kepler.Nli.Has140.Core",
        "open Kepler.Nli.Has140.CloseKit",
        "",
        "private theorem strip_222 : ∀ y1 y2 y3, StripHolds slot_2 slot_2 slot_2 y1 y2 y3 :=",
        "  stripHolds_of_cert_ord123 Cert222.params222 Cert222.tree222 rfl rfl rfl Cert222.cert222",
        "",
        "/-- **29-leaf Has140 replacement proof for `nliT11_7550003505_2_2_2`**. -/",
        "theorem mainEstimate_7550003505_2_2_2_proved : mainEstimate_7550003505_2_2_2 := by",
        "  apply r755Ineq_of_active 2 2 2",
        "  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 hc4 hc6 hc5",
        "  have hde4_100 := active234_2 hc4",
        "  have hde4 : 0 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by linarith [hde4_100]",
        "  have hr_234 := earLower_slot2_m1 h4 h6 h7 hde4_100",
        "  rw [← r755D234_eq_2 (by linarith : (0 : ℝ) ≤ y2) (by linarith : (0 : ℝ) ≤ y3)] at hr_234",
        "  have hde6_100 := active126_2 hc6",
        "  have hde6 : 0 ≤ deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4 := by linarith [hde6_100]",
        "  have hr_126 := earLower_slot2_m1 h2 h4 h11 hde6_100",
        "  rw [← r755D126_eq_2 (by linarith : (0 : ℝ) ≤ y1) (by linarith : (0 : ℝ) ≤ y2)] at hr_126",
        "  have hde5_100 := active135_2 hc5",
        "  have hde5 : 0 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by linarith [hde5_100]",
        "  have hr_135 := earLower_slot2_m1 h2 h6 h9 hde5_100",
        "  rw [← r755D135_eq_2 (by linarith : (0 : ℝ) ≤ y1) (by linarith : (0 : ℝ) ≤ y3)] at hr_135",
        "  exact close_from_earLowers h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 hde4 hde5 hde6 hr_234 hr_126 hr_135 strip_222",
        "",
        "end Kepler.Nli.Has140.Close222",
        "",
    ]
    out_path = src_dir / "Close222.lean"
    source = "\n".join(lines)
    digest = write_lean_file(out_path, source, max_lines=2000, forbid_heavy_imports=False)
    print(f"[CLOSE OK] {out_path.name} | debts=1 | lines={source.count(chr(10))} | sha256={digest[:12]}")


def emit_probe(meta_list: list[dict], src_dir: Path):
    has1_debts = [m["debt"] for m in meta_list if m["debt"] != "2_2_2"]
    lines = [
        "/-",
        "Kepler.Nli.Has140.ProbeHas1 — Standalone verification probe for ALL 14 T11-has1 closures + 2_2_2 bonus.",
        "-/",
        "import Kepler.Nli.Has140.CloseHas1",
        "import Kepler.Nli.Has140.Close222",
        "",
        "set_option autoImplicit false",
        "",
        "namespace Kepler.Nli.Has140.ProbeHas1",
        "",
        "open Kepler.Text",
        "",
    ]
    for d in has1_debts:
        lines.append(
            f"theorem nliT11_7550003505_{d}_dropin : mainEstimate_7550003505_{d} :=\n"
            f"  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_{d}_proved"
        )
    lines.append(
        "theorem nliT11_7550003505_2_2_2_dropin : mainEstimate_7550003505_2_2_2 :=\n"
        "  Kepler.Nli.Has140.Close222.mainEstimate_7550003505_2_2_2_proved"
    )
    lines.append("")
    lines.append("/-! ## `#print axioms` — ALL 14 T11-has1 closures + 2_2_2 bonus -/")
    for d in has1_debts:
        lines.append(f"#print axioms nliT11_7550003505_{d}_dropin")
    lines.append("#print axioms nliT11_7550003505_2_2_2_dropin")
    lines.append("")
    lines.append("/-! ## `#print axioms` — 8 kernel-checked negative controls -/")
    for nc in [
        "Kepler.Nli.Has140.Slot1Kit.nc_bad_P3915_full",
        "Kepler.Nli.Has140.Cert144.nc_bad_thresh_144",
        "Kepler.Nli.Has140.Cert144.nc_unsplit_root_144",
        "Kepler.Nli.Has140.Cert122.nc_bad_thresh_122",
        "Kepler.Nli.Has140.Cert122.nc_unsplit_root_122",
        "Kepler.Nli.Has140.Cert122.nc_bad_thresh_122_hi",
        "Kepler.Nli.Has140.Cert122.nc_unsplit_root_122_hi",
        "Kepler.Nli.Has140.Cert001.nc_bad_thresh_001",
        "Kepler.Nli.Has140.Cert001.nc_unsplit_root_001",
    ]:
        lines.append(f"#print axioms {nc}")
    lines.append("")
    lines.append("end Kepler.Nli.Has140.ProbeHas1")
    lines.append("")
    out_path = src_dir / "ProbeHas1.lean"
    out_path.write_text("\n".join(lines), encoding="utf-8")
    print(f"[PROBE OK] {out_path.name} | lines={len(lines)}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", default=str(REPO_ROOT / "lean/Kepler/Nli/Has140"))
    ap.add_argument("--meta-json", default=str(SCRIPT_DIR / "cert_meta_has1.json"))
    ap.add_argument("--with-probe", action="store_true")
    args = ap.parse_args()
    src_dir = Path(args.out_dir)
    meta_list = json.loads(Path(args.meta_json).read_text(encoding="utf-8"))
    emit_close_has1(meta_list, src_dir)
    emit_close_222(meta_list, src_dir)
    if args.with_probe:
        emit_probe(meta_list, src_dir)


if __name__ == "__main__":
    main()
