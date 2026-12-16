#!/usr/bin/env python3
"""emit_close_waves.py — Emit CloseW1.lean, CloseW2.lean, CloseW3.lean, and ProbeW123.lean
from `cert_meta.json` using `Has140CloseKit`."""
from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
SRC_DIR = REPO_ROOT / "lean/Kepler/Nli/Has140"
META_PATH = HERE / "cert_meta.json"

sys.path.insert(0, str(REPO_ROOT))
from codegen.lib.emit import make_header, sha256_bytes, write_lean_file

WAVES = {
    "W1": ["2_2_3", "2_3_3", "3_3_4", "3_4_4", "2_3_4", "2_4_4", "0_4_4", "0_3_4"],
    "W2": ["0_2_2", "2_2_4", "3_3_3", "0_3_3", "0_2_3", "0_0_4", "0_2_4"],
    "W3": ["0_0_3", "0_0_2", "0_0_0"],
}

def slot_branches(slot_id: int, cfg: list[int]) -> list[str]:
    m0, m3, m2 = cfg
    if slot_id == 4:
        return ["4"]
    if slot_id == 3:
        return ["3"] if m3 == 1 else ["3a", "3b"]
    if slot_id == 2:
        return ["2"] if m2 == 1 else (["2hi", "2lo"] if m2 == 2 else ["2hi3", "2mid", "2lo3"])
    if slot_id == 0:
        return ["0"] if m0 == 1 else (["0lo", "0hi"] if m0 == 2 else ["0a", "0b", "0c"])
    raise ValueError(f"Unsupported slot {slot_id}")

def find_perm_expr(target: tuple[str, str, str], certified: dict[tuple[str, str, str], str]) -> str:
    """Return Lean expression for `∀ y1 y2 y3, StripHolds target` from certified map."""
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
    """Return (setup_lines, ear_var_or_disj_expr, branch_keys) for one ear position."""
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
    if slot_id == 4:
        lines.append(f"  obtain ⟨{de_name}, {de_name}_hi⟩ := {act_fn(4)} {hc}")
        lines.append(f"  have {rname} := earLower_slot4 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name} {de_name}_hi")
    elif slot_id == 3:
        lines.append(f"  obtain ⟨{de_name}_16, {de_name}_hi⟩ := {act_fn(3)} {hc}")
        lines.append(f"  have {de_name} : 0 ≤ {de_expr} := by linarith [{de_name}_16]")
        rw_d = f"{d_eq_fn(3)} {a_ge0} {b_ge0}"
        if m3 == 1:
            lines.append(f"  have {rname} := earLower_slot3_m1 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name}_16 {de_name}_hi")
            lines.append(f"  rw [← {rw_d}] at {rname}")
        else:
            lines.append(f"  have {rname} := earLower_slot3_m2 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name}_16 {de_name}_hi")
            lines.append(f"  dsimp only at {rname}; rw [← {rw_d}] at {rname}")
    elif slot_id == 2:
        lines.append(f"  have {de_name}_100 := {act_fn(2)} {hc}")
        lines.append(f"  have {de_name} : 0 ≤ {de_expr} := by linarith [{de_name}_100]")
        rw_d = f"{d_eq_fn(2)} {a_ge0} {b_ge0}"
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
        else:
            lines.append(f"  have {rname} := earLower_slot0_m3 {a_lo} {a_hi} {b_lo} {b_hi} {y_lo} {y_hi} {de_name} {de_name}_6")
    return lines, rname, keys

def emit_rcases_tree(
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
        v234, v126, v135 = chosen_vars
        return [
            f"{sp}exact close_from_earLowers h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 "
            f"he0 hde4 hde5 hde6 {v234} {v126} {v135} ({expr})"
        ]
    keys = branch_lists[idx]
    rname = rnames[idx]
    vname = f"e{idx}"
    if len(keys) == 1:
        return emit_rcases_tree(
            rnames, branch_lists, certified, indent,
            chosen_vars + [rname], chosen_keys + [keys[0]],
        )
    elif len(keys) == 2:
        out = [f"{sp}rcases {rname} with {vname} | {vname}"]
        for k in keys:
            sub = emit_rcases_tree(
                rnames, branch_lists, certified, indent + 2,
                chosen_vars + [vname], chosen_keys + [k],
            )
            out.append(f"{sp}· {sub[0].lstrip()}")
            out.extend(sub[1:])
        return out
    elif len(keys) == 3:
        out = [f"{sp}rcases {rname} with {vname} | {vname} | {vname}"]
        for k in keys:
            sub = emit_rcases_tree(
                rnames, branch_lists, certified, indent + 2,
                chosen_vars + [vname], chosen_keys + [k],
            )
            out.append(f"{sp}· {sub[0].lstrip()}")
            out.extend(sub[1:])
        return out
    raise ValueError(f"Unexpected branch count {len(keys)}")

def emit_wave(wave_name: str, debt_keys: list[str], meta_by_debt: dict[str, dict]):
    tags = [d.replace("_", "") for d in debt_keys]
    input_digest = sha256_bytes(json.dumps({d: meta_by_debt[d] for d in debt_keys}, sort_keys=True).encode())
    header = make_header(
        generator="codegen/nli_has140/emit_close_waves.py",
        input_sha256=input_digest,
        note=f"Wave {wave_name} closures ({len(debt_keys)} T11-nonhas1 debts: {', '.join(debt_keys)})",
    )
    lines = [
        header,
        "import Kepler.Nli.Has140.Has140CloseKit",
    ]
    for tag in tags:
        lines.append(f"import Kepler.Nli.Has140.Cert{tag}")
    lines.extend([
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 40000",
        "set_option maxHeartbeats 4000000",
        "",
        f"namespace Kepler.Nli.Has140.Close{wave_name}",
        "",
        "open Kepler.Text",
        "open Kepler.Nli.Has140",
        "open Kepler.Nli.Has140.Core",
        "open Kepler.Nli.Has140.CloseKit",
        "",
    ])

    for debt in debt_keys:
        m = meta_by_debt[debt]
        tag = m["tag"]
        si, sj, sk = [int(x) for x in debt.split("_")]
        cfg = m["cfg"]
        lines.append(f"/-! ### Closure of `mainEstimate_7550003505_{debt}` (`{m['total_leaves']}` leaves: `{m['total_main']}` main / `{m['total_euler']}` euler / `{m['total_sym']}` sym) -/")
        lines.append("")

        certified: dict[tuple[str, str, str], str] = {}
        for st in m["strips"]:
            suf = st["suf"]
            k0, k1, k2 = st["slot_keys"]
            sm = st["sm"]
            cname = f"strip_{tag}{suf}"
            p_ref = f"Cert{tag}.params{tag}{suf}"
            t_ref = f"Cert{tag}.tree{tag}{suf}"
            c_ref = f"Cert{tag}.cert{tag}{suf}"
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
        lines.append("")

        lines.append(f"/-- **Closure theorem for T11 debt `nliT11_7550003505_{debt}`**. -/")
        lines.append(f"theorem mainEstimate_7550003505_{debt}_proved : mainEstimate_7550003505_{debt} := by")
        lines.append(f"  apply r755Ineq_of_active {si} {sj} {sk}")
        lines.append("  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he0 hc4 hc6 hc5")
        l234, r234, k234 = emit_ear_setup("234", si, cfg)
        l126, r126, k126 = emit_ear_setup("126", sj, cfg)
        l135, r135, k135 = emit_ear_setup("135", sk, cfg)
        lines.extend(l234)
        lines.extend(l126)
        lines.extend(l135)
        lines.extend(emit_rcases_tree([r234, r126, r135], [k234, k126, k135], certified, indent=2))
        lines.append("")

    lines.append(f"end Kepler.Nli.Has140.Close{wave_name}")
    lines.append("")
    out_path = SRC_DIR / f"Close{wave_name}.lean"
    source = "\n".join(lines)
    digest = write_lean_file(out_path, source, max_lines=2000, forbid_heavy_imports=False)
    print(f"[CLOSE OK] {out_path.name} | debts={len(debt_keys)} | lines={source.count(chr(10))} | sha256={digest[:12]}")


def emit_probe(meta_by_debt: dict[str, dict]):
    lines = [
        "/-",
        "Kepler.Nli.Has140.ProbeW123 — Standalone verification probe for ALL 18 W1-W3 T11-nonhas1 closures.",
        "",
        "Verifies:",
        "1. Byte-for-byte drop-in type match against all 18 `Kepler.Text.mainEstimate_7550003505_*` signatures",
        "   in `lean/Kepler/Nli/Assembly/Nli.lean`.",
        "2. Verbatim `#print axioms` on all 18/18 closed theorems (Standard Three ONLY, 0 sorryAx, 0 native_decide).",
        "3. Verbatim `#print axioms` on all 6 kernel-checked negative controls across W1/W2/W3.",
        "-/",
        "import Kepler.Nli.Has140.CloseW1",
        "import Kepler.Nli.Has140.CloseW2",
        "import Kepler.Nli.Has140.CloseW3",
        "",
        "set_option autoImplicit false",
        "",
        "namespace Kepler.Nli.Has140.ProbeW123",
        "",
        "open Kepler.Text",
        "",
    ]
    for wname, debts in WAVES.items():
        lines.append(f"/-! ## Wave {wname} ({len(debts)} debts) -/")
        for d in debts:
            lines.append(
                f"theorem nliT11_7550003505_{d}_dropin : mainEstimate_7550003505_{d} :=\n"
                f"  Kepler.Nli.Has140.Close{wname}.mainEstimate_7550003505_{d}_proved"
            )
        lines.append("")

    lines.append("/-! ## `#print axioms` — ALL 18/18 W1–W3 closures -/")
    for wname, debts in WAVES.items():
        for d in debts:
            lines.append(f"#print axioms nliT11_7550003505_{d}_dropin")
    lines.append("")
    lines.append("/-! ## `#print axioms` — 6 kernel-checked negative controls across W1/W2/W3 -/")
    for tag in ["223", "022", "003"]:
        lines.append(f"#print axioms Kepler.Nli.Has140.Cert{tag}.nc_bad_thresh_{tag}")
        lines.append(f"#print axioms Kepler.Nli.Has140.Cert{tag}.nc_unsplit_root_{tag}")
    lines.append("")
    lines.append("end Kepler.Nli.Has140.ProbeW123")
    lines.append("")
    out_path = SRC_DIR / "ProbeW123.lean"
    source = "\n".join(lines)
    out_path.write_text(source, encoding="utf-8")
    print(f"[PROBE OK] {out_path.name} | lines={source.count(chr(10))}")


def main():
    meta_list = json.loads(META_PATH.read_text(encoding="utf-8"))
    meta_by_debt = {m["debt"]: m for m in meta_list}
    for wname, debts in WAVES.items():
        emit_wave(wname, debts, meta_by_debt)
    emit_probe(meta_by_debt)


if __name__ == "__main__":
    main()
