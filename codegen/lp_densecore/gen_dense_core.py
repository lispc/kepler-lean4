#!/usr/bin/env python3
# RETIRED EMIT PATH (Wave 3A): the tracked lean/Kepler/LP/DenseCore/Checker*.lean and Sound{Geo,Cache}.lean
# are hand-maintained since the Wave 3A kernel-twin split; this script is kept for its family tables
# (imported by gen_dense_fleet.py) and as historical provenance. Do not re-emit over the tracked files.
"""Generate ultra-fast ZERO-Mathlib pure-Init `Kepler/LP/DenseCore/Checker.lean`
directly from `lean/Kepler/LP/Tables/LitRowsP3.lean`..`LitRowsP7.lean` and `m2d3_boxes.json`.

Kepler 2.0 Unified `DenseCore` Engine (covers M3 S7 + M2.5 S7 + Mixed16 Track 2A):
- ZERO imports (pure Lean 4 Init: 0 Mathlib, 0 Batteries, 0 legacy M3/M25/Mixed cores)
- Depth-3 base-8 `PNTree8` (`8^3 = 512` slots, handles all <= 292 dense vars across 13-15 vertices)
- Canonical primary-variable alias elimination (drops all 14 alias def families)
- Single `O(nVars)` `autoCloseBounds` pass using path-tightened `[lo_j, hi_j]` (drops all 37 bound families)
- Single unboxed scalar `Nat` row words: `fcode (8b) | (idx << 8) (7b) | (mult << 15)`
- Direct-accumulate row dispatch for all 156 kept non-alias non-bound families (43 M3 + 45 M2 + 68 Mixed)
- Shared `DenseGraphCache` (built ONCE per face-split topology, passed down `checkDenseTreeAux`)
- 8-bitmask `DenseDynState` (`Nat` bitsets, O(1) guards & updates across all 9 split types)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = Path(os.environ.get("KEPLER_REPO", str(HERE.parents[1])))
sys.path.insert(0, str(REPO / "codegen" / "lib"))
import emit as E  # noqa: E402

# ---------------------------------------------------------------------------
# Exact 156 kept non-alias, non-bound families (43 M3 + 45 M2 + 68 Mixed)
# ---------------------------------------------------------------------------

M3_KEPT: list[str] = [
    "RHA", "RHB", "azim_sum", "azim_sum_neg",
    "ineq106", "ineq107", "ineq108", "ineq109", "ineq110", "ineq111", "ineq112",
    "ineq113", "ineq114", "ineq115", "ineq116", "ineq117", "ineq119", "ineq120",
    "ln_def", "ln_def_neg", "rhazim_sum", "rhazim_sum_neg", "rho_def", "rho_def_neg",
    "sol_sum3", "sol_sum3_neg", "sol_sum4", "sol_sum4_neg",
    "sol_sum5", "sol_sum5_neg", "sol_sum6", "sol_sum6_neg",
    "tau4", "tau5", "tau6",
    "tau_sum3", "tau_sum3_neg", "tau_sum4", "tau_sum4_neg",
    "tau_sum5", "tau_sum5_neg", "tau_sum6", "tau_sum6_neg",
]
M2_KEPT: list[str] = [
    "crossdiag",
    "ineq100", "ineq101", "ineq102", "ineq103", "ineq104", "ineq105", "ineq118",
    "ineq12", "ineq17", "ineq20", "ineq21", "ineq3", "ineq30", "ineq31", "ineq35",
    "ineq38", "ineq39", "ineq44", "ineq49", "ineq52", "ineq53", "ineq6", "ineq7",
    "ineq73", "ineq74", "ineq75", "ineq76",
    "ineq82", "ineq83", "ineq84", "ineq85", "ineq86", "ineq88",
    "ineq93", "ineq94", "ineq95", "ineq96", "ineq97", "ineq98", "ineq99",
    "perimZ", "tau5h", "tauB4h", "yapex_sup_flat",
]
MX_KEPT: list[str] = [
    "RHBHI", "RHBLO",
    "ineq0", "ineq1", "ineq10", "ineq11", "ineq13", "ineq14", "ineq15", "ineq16",
    "ineq18", "ineq19", "ineq2", "ineq22", "ineq23", "ineq24", "ineq25", "ineq26",
    "ineq27", "ineq28", "ineq29", "ineq32", "ineq33", "ineq34", "ineq36", "ineq37",
    "ineq4", "ineq40", "ineq41", "ineq42", "ineq43", "ineq45", "ineq46", "ineq47",
    "ineq48", "ineq5", "ineq50", "ineq51", "ineq54", "ineq55", "ineq56", "ineq57",
    "ineq58", "ineq59", "ineq60", "ineq61", "ineq62", "ineq63", "ineq64", "ineq65",
    "ineq66", "ineq67", "ineq68", "ineq69", "ineq70", "ineq77", "ineq78", "ineq79",
    "ineq8", "ineq80", "ineq81", "ineq89", "ineq9", "ineq90", "ineq91", "ineq92",
    "yy1", "yy2",
]
# Preserve original 0..155 family code indices so untouched M3B* & M25B* shards stay byte-identical
ORIG_ALL_FAMS: list[str] = M3_KEPT + M2_KEPT + MX_KEPT
assert len(M3_KEPT) == 43 and len(M2_KEPT) == 45 and len(MX_KEPT) == 68 and len(ORIG_ALL_FAMS) == 156
ORIG_FAM_TO_CODE: dict[str, int] = {nm: i for i, nm in enumerate(ORIG_ALL_FAMS)}

# R2 S7 127 -> 104 cut pruning: drop 2 M2 families (ineq88, ineq94) + 12 MX families
PRUNED_M2_FAMS: set[str] = {"ineq88", "ineq94"}
PRUNED_MX_FAMS: set[str] = {
    "ineq19", "ineq51", "ineq58", "ineq59", "ineq65", "ineq70",
    "ineq77", "ineq78", "ineq89", "ineq90", "ineq91", "ineq92",
}
PRUNED_ALL_FAMS: set[str] = PRUNED_M2_FAMS | PRUNED_MX_FAMS

M2_KEPT = [nm for nm in M2_KEPT if nm not in PRUNED_M2_FAMS]
MX_KEPT = [nm for nm in MX_KEPT if nm not in PRUNED_MX_FAMS]
ALL_FAMS: list[str] = M3_KEPT + M2_KEPT + MX_KEPT
assert len(M3_KEPT) == 43 and len(M2_KEPT) == 43 and len(MX_KEPT) == 56 and len(ALL_FAMS) == 142
FAM_TO_CODE: dict[str, int] = {nm: ORIG_FAM_TO_CODE[nm] for nm in ALL_FAMS}

STD_ONLY_M3 = {
    "tau4", "tau5", "tau6", "ineq106",
    "ineq107", "ineq108", "ineq109", "ineq110", "ineq111", "ineq112",
    "ineq113", "ineq114", "ineq115", "ineq116", "ineq117", "ineq119", "ineq120",
}

BOX_D3_M2: dict[str, tuple[int, int, int]] = {}
for _f in ["ineq3","ineq12","ineq17","ineq20","ineq21","ineq30","ineq31","ineq35","ineq44",
           "ineq49","ineq52","ineq53","ineq97","ineq98","ineq99","ineq100","ineq101","ineq102","ineq103"]:
    BOX_D3_M2[_f] = (1, 0, 0)
for _f in ["ineq6","ineq7","ineq38","ineq39","ineq82","ineq83","ineq84","ineq85","ineq86","ineq88"]:
    BOX_D3_M2[_f] = (2, 0, 0)
for _f in ["ineq93","ineq94","ineq95","ineq96"]:
    BOX_D3_M2[_f] = (0, 1, 1)
BOX_D3_M2["ineq75"] = (1, 1, 0)
BOX_D3_M2["ineq76"] = (1, 0, 1)
for _pf in PRUNED_M2_FAMS:
    BOX_D3_M2.pop(_pf, None)

NODE_FAMS = {"azim_sum", "azim_sum_neg", "rhazim_sum", "rhazim_sum_neg", "ln_def", "ln_def_neg", "rho_def", "rho_def_neg"}
FACEK_FAMS = {
    "sol_sum3": 3, "sol_sum3_neg": 3, "sol_sum4": 4, "sol_sum4_neg": 4,
    "sol_sum5": 5, "sol_sum5_neg": 5, "sol_sum6": 6, "sol_sum6_neg": 6,
    "tau_sum3": 3, "tau_sum3_neg": 3, "tau_sum4": 4, "tau_sum4_neg": 4,
    "tau_sum5": 5, "tau_sum5_neg": 5, "tau_sum6": 6, "tau_sum6_neg": 6,
}
DART_FAMS = {"RHA", "RHB", "RHBHI", "RHBLO", "ineq106", "ineq105"}
DART4_FAMS = {"tau4", "ineq119", "ineq120", "ineq104", "ineq73", "ineq74", "ineq118", "tauB4h", "perimZ"}
DART5_FAMS = {"tau5", "tau5h"}
DART6_FAMS = {"tau6"}

def fam_domain(nm: str) -> str:
    if nm in NODE_FAMS: return "node"
    if nm in FACEK_FAMS: return f"face{FACEK_FAMS[nm]}"
    if nm in DART_FAMS: return "dart"
    if nm in DART4_FAMS: return "dart4"
    if nm in DART5_FAMS: return "dart5"
    if nm in DART6_FAMS: return "dart6"
    return "dart3"


def load_d3_boxes_mx(repo: Path) -> dict[str, str]:
    all_boxes: dict[str, str] = json.loads(
        (repo / "codegen/lp_densecore/m2d3_boxes.json").read_text(encoding="utf-8")
    )
    out: dict[str, str] = {}
    for nm in MX_KEPT:
        if nm.startswith("ineq"):
            assert nm in all_boxes, f"Missing {nm} in codegen/lp_densecore/m2d3_boxes.json"
            out[nm] = all_boxes[nm]
    assert len(out) == 52
    return out


# ---------------------------------------------------------------------------
# Pure LpLitP{3..7}.lean parser (self-contained, zero legacy imports)
# ---------------------------------------------------------------------------

def parse_lit(repo: Path, p: int) -> dict[str, str]:
    text = (repo / f"lean/LpLitP{p}.lean").read_text(encoding="utf-8")
    s1 = text[text.find(f"def litRowFam{p}") : text.find(f"theorem litRowFam{p}_spec")]
    s2 = text[text.find(f"def litRowP{p}") : text.find(f"theorem litRowP{p}_spec")]
    res: dict[str, str] = {}
    for seg in (s1, s2):
        for m in re.finditer(r"^  \| \.([A-Za-z0-9_]+), g, i => (.+)$", seg, re.M):
            nm, rhs = m.group(1), m.group(2).strip()
            if nm != "inl":
                res[nm] = rhs
    return res


def split_top_commas(s: str) -> list[str]:
    out, depth, cur = [], 0, []
    for ch in s:
        if ch in "([":
            depth += 1
            cur.append(ch)
        elif ch in ")]":
            depth -= 1
            cur.append(ch)
        elif ch == "," and depth == 0:
            out.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur:
        out.append("".join(cur))
    return out


def parse_single_term(t: str) -> tuple[str, str, int]:
    assert t.startswith("(") and t.endswith(")"), f"Bad term: {t}"
    parts = split_top_commas(t[1:-1].strip())
    assert len(parts) == 2, f"Bad term pair: {t}"
    v_s, c_i = parts[0].strip(), int(parts[1].strip())
    while v_s.startswith("(") and v_s.endswith(")"):
        d, ok = 0, True
        for idx, ch in enumerate(v_s):
            d += 1 if ch == "(" else -1 if ch == ")" else 0
            if d == 0 and idx < len(v_s) - 1:
                ok = False
                break
        if ok:
            v_s = v_s[1:-1].strip()
        else:
            break
    if v_s.startswith("LpVarX.inl "):
        v_s = v_s[len("LpVarX.inl ") :].strip()
        while v_s.startswith("(") and v_s.endswith(")"):
            v_s = v_s[1:-1].strip()
    m = re.match(r"^LpVar(?:X)?\.([a-z0-9_]+)\s+(.+)$", v_s)
    assert m, f"Cannot parse var: {v_s}"
    return (m.group(1), m.group(2).strip(), c_i)


def parse_row_expr(nm: str, expr: str):
    m = re.match(r"^\{ terms := (.+), rhs := (-?\d+) \}$", expr)
    assert m, f"Cannot parse row for {nm}: {expr}"
    terms_s, rhs_i = m.group(1).strip(), int(m.group(2))
    mm = re.match(
        r"^\(g\.nodeDarts \(el g i\)\)\.map \(fun d => \(\(LpVar\.([a-z0-9_]+) d\), (-?\d+)\)\)$",
        terms_s,
    )
    if mm:
        return ("nodeDarts_only", None, mm.group(1), int(mm.group(2)), rhs_i)
    mm2 = re.match(
        r"^\[(.+)\] \+\+ \(g\.nodeDarts \(el g i\)\)\.map \(fun d => \(\(LpVar\.([a-z0-9_]+) d\), (-?\d+)\)\)$",
        terms_s,
    )
    if mm2:
        return ("nodeDarts_cons", parse_single_term(mm2.group(1).strip()), mm2.group(2), int(mm2.group(3)), rhs_i)
    mm3 = re.match(
        r"^\[(.+)\] \+\+ \(pk g i\)\.map \(fun d => \(\(LpVar\.([a-z0-9_]+) d\), (-?\d+)\)\)$",
        terms_s,
    )
    if mm3:
        return ("pk_cons", parse_single_term(mm3.group(1).strip()), mm3.group(2), int(mm3.group(3)), rhs_i)
    assert terms_s.startswith("[") and terms_s.endswith("]")
    parts = split_top_commas(terms_s[1:-1].strip())
    return ("fixed", [parse_single_term(pt.strip()) for pt in parts], None, None, rhs_i)


def selp_nat(vals: list[int]) -> str:
    if len(set(vals)) == 1:
        return str(vals[0])
    return f"selP p {vals[0]} {vals[1]} {vals[2]} {vals[3]} {vals[4]}"


# ---------------------------------------------------------------------------
# Dense variable ID expression for each (domain, vname, arg)
# ---------------------------------------------------------------------------

def dense_id_expr(dom: str, vn: str, arg: str) -> str:
    a = arg.strip()
    while a.startswith("(") and a.endswith(")"):
        d, ok = 0, True
        for i, ch in enumerate(a):
            d += 1 if ch == "(" else -1 if ch == ")" else 0
            if d == 0 and i < len(a) - 1:
                ok = False; break
        if ok: a = a[1:-1].strip()
        else: break

    if dom == "node":
        if vn == "yn" and a == "el g i": return "ni.ynId"
        if vn == "ln" and a == "el g i": return "ni.lnId"
        if vn == "rho" and a == "el g i": return "ni.rhoId"
    elif dom.startswith("face"):
        if vn == "sol" and a == "i": return "fi.solId"
        if vn == "tau" and a == "i": return "fi.tauId"
    elif dom == "dart":
        if a == "dr g i":
            mp = {"azim": "di.azId", "rhazim": "di.rhId",
                  "y1": "di.y1Id", "y2": "di.y2Id", "y3": "di.y3Id",
                  "y5": "di.y5Id", "y6": "di.y6Id"}
            if vn in mp: return mp[vn]
    elif dom == "dart3":
        if a == "dk g 3 i":
            mp = {
                "azim": "d3.az1Id", "azim2": "d3.az2Id", "azim3": "d3.az3Id",
                "rhazim": "d3.rh1Id", "rhazim2": "d3.rh2Id", "rhazim3": "d3.rh3Id",
                "y1": "d3.y1Id", "y2": "d3.y2Id", "y3": "d3.y3Id",
                "y4": "d3.y4Id", "y5": "d3.y5Id", "y6": "d3.y6Id",
            }
            if vn in mp: return mp[vn]
        if a == "g.faceOf (dk g 3 i)":
            if vn == "sol": return "d3.solId"
            if vn == "tau": return "d3.tauId"
        if a == "g.nextDart (oppDart (dk g 3 i))":
            if vn == "azim": return "d3.oppNextAzId"
            if vn == "y2": return "d3.oppNextY2Id"
            if vn == "y6": return "d3.oppNextY6Id"
        if a == "g.prevDart (dk g 3 i)" and vn == "y4":
            return "d3.y6Id"  # nextDart (prevDart d) = d -> ye(canon d) = y6Id!
        if a == "g.prevDart (oppDart (g.nextDart (dk g 3 i)))":
            if vn == "y5": return "d3.yapexY5Id"
            if vn == "y6": return "d3.yapexY6Id"
    elif dom == "dart4":
        if a == "g.faceOf (dk g 4 i)" and vn == "tau": return "d4.tauId"
        if a == "dk g 4 i":
            mp = {"azim": "d4.azId", "y1": "d4.y1Id", "y2": "d4.y2Id",
                  "y3": "d4.y3Id", "y5": "d4.y5Id", "y6": "d4.y6Id"}
            if vn in mp: return mp[vn]
        if a == "g.prevDart (dk g 4 i)":
            if vn == "y5": return "d4.y5PrevId"
            if vn == "y6": return "d4.y6PrevId"
        if a == "g.nextDart (dk g 4 i)":
            if vn == "y5": return "d4.y5NextId"
            if vn == "y6": return "d4.y6NextId"
    elif dom == "dart5":
        if a == "g.faceOf (dk g 5 i)" and vn == "tau": return "d5.tauId"
    elif dom == "dart6":
        if a == "g.faceOf (dk g 6 i)" and vn == "tau": return "d6.tauId"
    raise ValueError(f"Unhandled dense_id_expr: dom={dom} vn={vn} arg={arg!r}")


# ---------------------------------------------------------------------------
# Bitmask guard expressions for all 156 families
# ---------------------------------------------------------------------------

MX_BOX_GUARD: dict[str, str] = {
    "BoxApexFlatH":
        "bitTest dps.ynGe218 d3.v1 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxApexFlatHll":
        "bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxApexFlatL":
        "bitTest dps.ynLe218 d3.v1 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxApexStd3Hll":
        "bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxApexStd3Lhh":
        "bitTest dps.ynLe218 d3.v1 && bitTest dps.ynGe218 d3.v2 && bitTest dps.ynGe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxApexStd3LllWxx":
        "bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxApexStd3LllXww":
        "bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && bitTest dps.yeGe225 d3.e5i && Nat.beq d3.e5Cls 0 && bitTest dps.yeGe225 d3.e6i && Nat.beq d3.e6Cls 0",
    "BoxApexStd3SmallHll":
        "bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i",
    "BoxDartHllN":
        "bitTest dps.ynGe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxDartHllW":
        "bitTest dps.ynGe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxDartMllN":
        "bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxDartMllW":
        "bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxDartStd3Big":
        "Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 && bitTest dps.triBig d3.fi",
    "BoxDartStd3Big200218":
        "bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0 && bitTest dps.triBig d3.fi",
    "BoxDartStd3Lw":
        "bitTest dps.ynLe218 d3.v1 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0",
    "BoxDartStd3Mini":
        "bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i",
    "BoxDartStd3Small":
        "bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i",
}


def guard_expr(nm: str, d3_boxes_mx: dict[str, str]) -> str | None:
    if nm == "ineq106": return "di.isOld && Nat.blt 3 di.flen"
    if nm in STD_ONLY_M3:
        dom = fam_domain(nm)
        if dom == "dart": return "di.isOld"
        if dom == "dart3": return "d3.isOld"
        if dom == "dart4": return "d4.isOld"
        if dom == "dart5": return "d5.isOld"
        if dom == "dart6": return "d6.isOld"
    if nm in BOX_D3_M2:
        c4, c5, c6 = BOX_D3_M2[nm]
        return f"Nat.beq d3.e4Cls {c4} && Nat.beq d3.e5Cls {c5} && Nat.beq d3.e6Cls {c6}"
    if nm == "ineq104":
        return "Nat.beq d4.e5Cls 0 && Nat.beq d4.e6Cls 0 && d4.diagGe3"
    if nm == "ineq73":
        return "Nat.beq d4.e5Cls 1 && Nat.beq d4.e6Cls 0 && d4.diagGeS8"
    if nm == "ineq74":
        return "Nat.beq d4.e5Cls 0 && Nat.beq d4.e6Cls 1 && d4.diagGeS8"
    if nm == "ineq105":
        return "Nat.beq di.e5Cls 0 && Nat.beq di.e6Cls 0 && di.diagGeS8"
    if nm == "crossdiag": return "d3.isQuad23Diag"
    if nm == "yapex_sup_flat": return "d3.isQuad23Apex"
    if nm in ("ineq118", "perimZ"): return "d4.isQuad4"
    if nm == "tauB4h": return "d4.isPent1"
    if nm == "tau5h": return "d5.isPent0"
    if nm == "RHBHI": return "bitTest dps.ynGe218 di.v1"
    if nm == "RHBLO": return "bitTest dps.ynLe218 di.v1"
    if nm == "yy1": return "bitTest dps.triBig d3.fi"
    if nm == "yy2": return "bitTest dps.triSmall d3.fi"
    if nm in d3_boxes_mx: return MX_BOX_GUARD[d3_boxes_mx[nm]]
    return None


def emit_ltree8_fam() -> str:
    """Build a 3-level base-8 lookup tree for `DenseFam` (0..155 < 512)."""
    m3_set = set(M3_KEPT)
    m2_set = set(M2_KEPT)
    def fam_ctor(nm: str) -> str:
        if nm in m3_set: return f"(DenseFam.m3 DenseFamM3.{nm})"
        if nm in m2_set: return f"(DenseFam.m2 DenseFamM2.{nm})"
        return f"(DenseFam.mx DenseFamMX.{nm})"
    tbl = {FAM_TO_CODE[nm]: fam_ctor(nm) for nm in ALL_FAMS}

    def rec(d: int, prefix: int, step: int) -> str:
        if d == 0:
            return f"(L8.l {tbl[prefix]})" if prefix in tbl else "L8.e"
        kids = [rec(d - 1, prefix + r * step, step * 8) for r in range(8)]
        if all(k == "L8.e" for k in kids):
            return "L8.e"
        return "(L8.n " + " ".join(kids) + ")"

    return rec(3, 0, 1)


def emit_dense_step_arm(nm: str, lits: dict[int, dict[str, str]], d3_boxes_mx: dict[str, str]) -> str:
    dom = fam_domain(nm)
    parsed = {p: parse_row_expr(nm, lits[p][nm]) for p in range(3, 8)}
    kind = parsed[3][0]
    rhss = [parsed[p][4] for p in range(3, 8)]
    rnegs = [r < 0 for r in rhss]
    assert len(set(rnegs)) == 1
    rneg = rnegs[0]
    rmag_e = selp_nat([abs(r) for r in rhss])

    if rneg:
        upd_rhs = f"(t', gp, Nat.add gn (Nat.mul mult ({rmag_e})))"
    else:
        upd_rhs = f"(t', Nat.add gp (Nat.mul mult ({rmag_e})), gn)"
    if all(r == 0 for r in rhss):
        upd_rhs = "(t', gp, gn)"

    # Build direct-accumulate `t'` expression!
    if kind == "fixed":
        tlist3 = parsed[3][1]
        acc_expr = "t"
        for j, (vn, arg, _) in enumerate(tlist3):
            cs = [parsed[p][1][j][2] // (10 ** p) for p in range(3, 8)]
            assert all(parsed[p][1][j][2] % (10 ** p) == 0 for p in range(3, 8))
            is_neg = cs[0] < 0
            assert all((c < 0) == is_neg for c in cs)
            mag_e = selp_nat([abs(c) for c in cs])
            id_e = dense_id_expr(dom, vn, arg)
            fn = "PNTree8.addN" if is_neg else "PNTree8.addP"
            acc_expr = f"{fn} {id_e} (Nat.mul mult ({mag_e})) ({acc_expr})"
        body_core = f"let t' := {acc_expr}; some {upd_rhs}"
    elif kind == "nodeDarts_only":
        vn = parsed[3][2]
        cs = [parsed[p][3] // (10 ** p) for p in range(3, 8)]
        is_neg = cs[0] < 0
        mag_e = selp_nat([abs(c) for c in cs])
        fn = "addNList" if is_neg else "addPList"
        ids_e = "ni.azimIds" if vn == "azim" else "ni.rhazimIds"
        body_core = f"let t' := {fn} {ids_e} (Nat.mul mult ({mag_e})) t; some {upd_rhs}"
    elif kind == "nodeDarts_cons":
        hvn, harg, _ = parsed[3][1]
        hcs = [parsed[p][1][2] // (10 ** p) for p in range(3, 8)]
        his_neg = hcs[0] < 0
        hmag_e = selp_nat([abs(c) for c in hcs])
        hid_e = dense_id_expr(dom, hvn, harg)
        hfn = "PNTree8.addN" if his_neg else "PNTree8.addP"
        tvn = parsed[3][2]
        tcs = [parsed[p][3] // (10 ** p) for p in range(3, 8)]
        tis_neg = tcs[0] < 0
        tmag_e = selp_nat([abs(c) for c in tcs])
        tfn = "addNList" if tis_neg else "addPList"
        ids_e = "ni.azimIds" if tvn == "azim" else "ni.rhazimIds"
        body_core = f"let t1 := {hfn} {hid_e} (Nat.mul mult ({hmag_e})) t; let t' := {tfn} {ids_e} (Nat.mul mult ({tmag_e})) t1; some {upd_rhs}"
    elif kind == "pk_cons":
        hvn, harg, _ = parsed[3][1]
        hcs = [parsed[p][1][2] // (10 ** p) for p in range(3, 8)]
        his_neg = hcs[0] < 0
        hmag_e = selp_nat([abs(c) for c in hcs])
        hid_e = dense_id_expr(dom, hvn, harg)
        hfn = "PNTree8.addN" if his_neg else "PNTree8.addP"
        tvn = parsed[3][2]
        tcs = [parsed[p][3] // (10 ** p) for p in range(3, 8)]
        tis_neg = tcs[0] < 0
        tmag_e = selp_nat([abs(c) for c in tcs])
        tfn = "addNList" if tis_neg else "addPList"
        ids_e = "fi.azimIds" if tvn == "azim" else "fi.rhazimIds"
        body_core = f"let t1 := {hfn} {hid_e} (Nat.mul mult ({hmag_e})) t; let t' := {tfn} {ids_e} (Nat.mul mult ({tmag_e})) t1; some {upd_rhs}"
    else:
        raise ValueError(kind)

    grd = guard_expr(nm, d3_boxes_mx)
    guarded = f"if {grd} then {body_core} else none" if grd else body_core

    if dom == "node":
        return f"  | .{nm} => if Nat.blt i dgc.nE then let ni := dgc.nodeInfoTree.getD 2 i defaultNodeInfo; {guarded} else none"
    if dom.startswith("face"):
        k = int(dom[4:])
        return f"  | .{nm} => if Nat.blt i dgc.nF then let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo; if Nat.beq fi.flen {k} then {guarded} else none else none"
    if dom == "dart":
        return f"  | .{nm} => if Nat.blt i dgc.nD then let di := dgc.dartInfoTree.getD 3 i defaultDartInfo; {guarded} else none"
    if dom == "dart3":
        return f"  | .{nm} => if Nat.blt i dgc.nD3 then let d3 := dgc.dk3Tree.getD 3 i defaultD3Info; {guarded} else none"
    if dom == "dart4":
        return f"  | .{nm} => if Nat.blt i dgc.nD4 then let d4 := dgc.dk4Tree.getD 3 i defaultD4Info; {guarded} else none"
    if dom == "dart5":
        return f"  | .{nm} => if Nat.blt i dgc.nD5 then let d5 := dgc.dk5Tree.getD 3 i defaultD5Info; {guarded} else none"
    if dom == "dart6":
        return f"  | .{nm} => if Nat.blt i dgc.nD6 then let d6 := dgc.dk6Tree.getD 3 i defaultD6Info; {guarded} else none"
    raise ValueError(dom)


def generate_checker(repo: Path, out_path: Path) -> None:
    lits = {p: parse_lit(repo, p) for p in range(3, 8)}
    d3_boxes_mx = load_d3_boxes_mx(repo)
    h = hashlib.sha256()
    for p in range(3, 8):
        h.update((repo / f"lean/LpLitP{p}.lean").read_bytes())
    h.update((repo / "codegen/lp_densecore/m2d3_boxes.json").read_bytes())
    in_sha = h.hexdigest()

    ctors_m3 = "\n".join(f"  | {nm}" for nm in M3_KEPT)
    ctors_m2 = "\n".join(f"  | {nm}" for nm in M2_KEPT)
    ctors_mx = "\n".join(f"  | {nm}" for nm in MX_KEPT)
    fam_tree = emit_ltree8_fam()
    arms_m3 = "\n".join(emit_dense_step_arm(nm, lits, d3_boxes_mx) for nm in M3_KEPT)
    arms_m2 = "\n".join(emit_dense_step_arm(nm, lits, d3_boxes_mx) for nm in M2_KEPT)
    arms_mx = "\n".join(emit_dense_step_arm(nm, lits, d3_boxes_mx) for nm in MX_KEPT)

    body = f'''/-!
  Kepler.Text.LP.DenseCore.Checker — Unified ZERO-Mathlib pure-Init kernel checker
  for ALL THREE Kepler 2.0 hLP fleets (`M3 S7` + `M2.5 S7` + `Mixed16 Track 2A`).

  Zero imports (pure Lean 4 Init). Key speedups over v1.0:
  1. Canonical primary-variable alias elimination (drops all 14 alias def families).
  2. Single `O(nVars)` `autoCloseBounds` pass using path-tightened `[lo_j, hi_j]`
     (drops all 37 pure bound families).
  3. 3-level base-8 `PNTree8` (`8^3 = 512`, non-recursive bit-shift indexing) +
     direct-accumulate row step (zero `SNTerm` list allocations).
  4. Single unboxed scalar `Nat` row words: `fcode (8b) | (idx << 8) (7b) | (mult << 15)`.
  5. Shared `DenseGraphCache` (built once per face-split topology) + 8-bitmask `DenseDynState`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Kepler.Text.LP.DenseCore.Core

/-! ## §1 Pure-Init Bit Helpers & Precision Selector -/

@[inline] def bitTest (mask i : Nat) : Bool :=
  !Nat.beq (Nat.land mask (Nat.shiftLeft 1 i)) 0

@[inline] def setBit (mask i : Nat) : Nat :=
  Nat.lor mask (Nat.shiftLeft 1 i)

@[inline] def clearBit32 (mask v : Nat) : Nat :=
  Nat.land mask (Nat.xor 4294967295 (Nat.shiftLeft 1 v))

@[inline] def selP (p v3 v4 v5 v6 v7 : Nat) : Nat :=
  match p with
  | 3 => v3
  | 4 => v4
  | 5 => v5
  | 6 => v6
  | _ => v7

@[inline] def pairKey (u v : Nat) : Nat :=
  Nat.add u (Nat.mul 32 v)

@[inline] def canonPair (d : Nat × Nat) : Nat × Nat :=
  if Nat.ble d.1 d.2 then d else (d.2, d.1)

@[inline] def oppDart (d : Nat × Nat) : Nat × Nat := (d.2, d.1)

@[inline] def pairEq (a b : Nat × Nat) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2 b.2

@[inline] def uPairEq (a b : Nat × Nat) : Bool :=
  (Nat.beq a.1 b.1 && Nat.beq a.2 b.2) || (Nat.beq a.1 b.2 && Nat.beq a.2 b.1)

/-! ## §2 Non-Recursive Depth-3 Base-8 Accumulator (`PNTree8`, `8^3 = 512`) -/

inductive PN0 where
  | e
  | l (p n : Nat)

inductive PN1 where
  | e
  | n (c0 c1 c2 c3 c4 c5 c6 c7 : PN0)

inductive PN2 where
  | e
  | n (c0 c1 c2 c3 c4 c5 c6 c7 : PN1)

inductive PNTree8 where
  | e
  | n (c0 c1 c2 c3 c4 c5 c6 c7 : PN2)

def PN0.addP (d : Nat) : PN0 → PN0
  | .e => .l d 0
  | .l p n => .l (Nat.add p d) n

def PN0.addN (d : Nat) : PN0 → PN0
  | .e => .l 0 d
  | .l p n => .l p (Nat.add n d)

def PN0.get : PN0 → Nat × Nat
  | .e => (0, 0)
  | .l p n => (p, n)

def PN1.addP (i d : Nat) : PN1 → PN1
  | .e =>
      match i with
      | 0 => .n (.l d 0) .e .e .e .e .e .e .e
      | 1 => .n .e (.l d 0) .e .e .e .e .e .e
      | 2 => .n .e .e (.l d 0) .e .e .e .e .e
      | 3 => .n .e .e .e (.l d 0) .e .e .e .e
      | 4 => .n .e .e .e .e (.l d 0) .e .e .e
      | 5 => .n .e .e .e .e .e (.l d 0) .e .e
      | 6 => .n .e .e .e .e .e .e (.l d 0) .e
      | _ => .n .e .e .e .e .e .e .e (.l d 0)
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      match i with
      | 0 => .n (c0.addP d) c1 c2 c3 c4 c5 c6 c7
      | 1 => .n c0 (c1.addP d) c2 c3 c4 c5 c6 c7
      | 2 => .n c0 c1 (c2.addP d) c3 c4 c5 c6 c7
      | 3 => .n c0 c1 c2 (c3.addP d) c4 c5 c6 c7
      | 4 => .n c0 c1 c2 c3 (c4.addP d) c5 c6 c7
      | 5 => .n c0 c1 c2 c3 c4 (c5.addP d) c6 c7
      | 6 => .n c0 c1 c2 c3 c4 c5 (c6.addP d) c7
      | _ => .n c0 c1 c2 c3 c4 c5 c6 (c7.addP d)

def PN1.addN (i d : Nat) : PN1 → PN1
  | .e =>
      match i with
      | 0 => .n (.l 0 d) .e .e .e .e .e .e .e
      | 1 => .n .e (.l 0 d) .e .e .e .e .e .e
      | 2 => .n .e .e (.l 0 d) .e .e .e .e .e
      | 3 => .n .e .e .e (.l 0 d) .e .e .e .e
      | 4 => .n .e .e .e .e (.l 0 d) .e .e .e
      | 5 => .n .e .e .e .e .e (.l 0 d) .e .e
      | 6 => .n .e .e .e .e .e .e (.l 0 d) .e
      | _ => .n .e .e .e .e .e .e .e (.l 0 d)
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      match i with
      | 0 => .n (c0.addN d) c1 c2 c3 c4 c5 c6 c7
      | 1 => .n c0 (c1.addN d) c2 c3 c4 c5 c6 c7
      | 2 => .n c0 c1 (c2.addN d) c3 c4 c5 c6 c7
      | 3 => .n c0 c1 c2 (c3.addN d) c4 c5 c6 c7
      | 4 => .n c0 c1 c2 c3 (c4.addN d) c5 c6 c7
      | 5 => .n c0 c1 c2 c3 c4 (c5.addN d) c6 c7
      | 6 => .n c0 c1 c2 c3 c4 c5 (c6.addN d) c7
      | _ => .n c0 c1 c2 c3 c4 c5 c6 (c7.addN d)

def PN1.get (i : Nat) : PN1 → Nat × Nat
  | .e => (0, 0)
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      match i with
      | 0 => c0.get | 1 => c1.get | 2 => c2.get | 3 => c3.get
      | 4 => c4.get | 5 => c5.get | 6 => c6.get | _ => c7.get

def PN2.addP (i1 i2 d : Nat) : PN2 → PN2
  | .e =>
      let leaf := PN1.addP i2 d .e
      match i1 with
      | 0 => .n leaf .e .e .e .e .e .e .e
      | 1 => .n .e leaf .e .e .e .e .e .e
      | 2 => .n .e .e leaf .e .e .e .e .e
      | 3 => .n .e .e .e leaf .e .e .e .e
      | 4 => .n .e .e .e .e leaf .e .e .e
      | 5 => .n .e .e .e .e .e leaf .e .e
      | 6 => .n .e .e .e .e .e .e leaf .e
      | _ => .n .e .e .e .e .e .e .e leaf
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      match i1 with
      | 0 => .n (c0.addP i2 d) c1 c2 c3 c4 c5 c6 c7
      | 1 => .n c0 (c1.addP i2 d) c2 c3 c4 c5 c6 c7
      | 2 => .n c0 c1 (c2.addP i2 d) c3 c4 c5 c6 c7
      | 3 => .n c0 c1 c2 (c3.addP i2 d) c4 c5 c6 c7
      | 4 => .n c0 c1 c2 c3 (c4.addP i2 d) c5 c6 c7
      | 5 => .n c0 c1 c2 c3 c4 (c5.addP i2 d) c6 c7
      | 6 => .n c0 c1 c2 c3 c4 c5 (c6.addP i2 d) c7
      | _ => .n c0 c1 c2 c3 c4 c5 c6 (c7.addP i2 d)

def PN2.addN (i1 i2 d : Nat) : PN2 → PN2
  | .e =>
      let leaf := PN1.addN i2 d .e
      match i1 with
      | 0 => .n leaf .e .e .e .e .e .e .e
      | 1 => .n .e leaf .e .e .e .e .e .e
      | 2 => .n .e .e leaf .e .e .e .e .e
      | 3 => .n .e .e .e leaf .e .e .e .e
      | 4 => .n .e .e .e .e leaf .e .e .e
      | 5 => .n .e .e .e .e .e leaf .e .e
      | 6 => .n .e .e .e .e .e .e leaf .e
      | _ => .n .e .e .e .e .e .e .e leaf
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      match i1 with
      | 0 => .n (c0.addN i2 d) c1 c2 c3 c4 c5 c6 c7
      | 1 => .n c0 (c1.addN i2 d) c2 c3 c4 c5 c6 c7
      | 2 => .n c0 c1 (c2.addN i2 d) c3 c4 c5 c6 c7
      | 3 => .n c0 c1 c2 (c3.addN i2 d) c4 c5 c6 c7
      | 4 => .n c0 c1 c2 c3 (c4.addN i2 d) c5 c6 c7
      | 5 => .n c0 c1 c2 c3 c4 (c5.addN i2 d) c6 c7
      | 6 => .n c0 c1 c2 c3 c4 c5 (c6.addN i2 d) c7
      | _ => .n c0 c1 c2 c3 c4 c5 c6 (c7.addN i2 d)

def PN2.get (i1 i2 : Nat) : PN2 → Nat × Nat
  | .e => (0, 0)
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      match i1 with
      | 0 => c0.get i2 | 1 => c1.get i2 | 2 => c2.get i2 | 3 => c3.get i2
      | 4 => c4.get i2 | 5 => c5.get i2 | 6 => c6.get i2 | _ => c7.get i2

def PNTree8.addP (k d : Nat) (t : PNTree8) : PNTree8 :=
  let i0 := Nat.land k 7
  let q1 := Nat.shiftRight k 3
  let i1 := Nat.land q1 7
  let i2 := Nat.land (Nat.shiftRight q1 3) 7
  match t with
  | .e =>
      let leaf := PN2.addP i1 i2 d .e
      match i0 with
      | 0 => .n leaf .e .e .e .e .e .e .e
      | 1 => .n .e leaf .e .e .e .e .e .e
      | 2 => .n .e .e leaf .e .e .e .e .e
      | 3 => .n .e .e .e leaf .e .e .e .e
      | 4 => .n .e .e .e .e leaf .e .e .e
      | 5 => .n .e .e .e .e .e leaf .e .e
      | 6 => .n .e .e .e .e .e .e leaf .e
      | _ => .n .e .e .e .e .e .e .e leaf
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      match i0 with
      | 0 => .n (c0.addP i1 i2 d) c1 c2 c3 c4 c5 c6 c7
      | 1 => .n c0 (c1.addP i1 i2 d) c2 c3 c4 c5 c6 c7
      | 2 => .n c0 c1 (c2.addP i1 i2 d) c3 c4 c5 c6 c7
      | 3 => .n c0 c1 c2 (c3.addP i1 i2 d) c4 c5 c6 c7
      | 4 => .n c0 c1 c2 c3 (c4.addP i1 i2 d) c5 c6 c7
      | 5 => .n c0 c1 c2 c3 c4 (c5.addP i1 i2 d) c6 c7
      | 6 => .n c0 c1 c2 c3 c4 c5 (c6.addP i1 i2 d) c7
      | _ => .n c0 c1 c2 c3 c4 c5 c6 (c7.addP i1 i2 d)

def PNTree8.addN (k d : Nat) (t : PNTree8) : PNTree8 :=
  let i0 := Nat.land k 7
  let q1 := Nat.shiftRight k 3
  let i1 := Nat.land q1 7
  let i2 := Nat.land (Nat.shiftRight q1 3) 7
  match t with
  | .e =>
      let leaf := PN2.addN i1 i2 d .e
      match i0 with
      | 0 => .n leaf .e .e .e .e .e .e .e
      | 1 => .n .e leaf .e .e .e .e .e .e
      | 2 => .n .e .e leaf .e .e .e .e .e
      | 3 => .n .e .e .e leaf .e .e .e .e
      | 4 => .n .e .e .e .e leaf .e .e .e
      | 5 => .n .e .e .e .e .e leaf .e .e
      | 6 => .n .e .e .e .e .e .e leaf .e
      | _ => .n .e .e .e .e .e .e .e leaf
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      match i0 with
      | 0 => .n (c0.addN i1 i2 d) c1 c2 c3 c4 c5 c6 c7
      | 1 => .n c0 (c1.addN i1 i2 d) c2 c3 c4 c5 c6 c7
      | 2 => .n c0 c1 (c2.addN i1 i2 d) c3 c4 c5 c6 c7
      | 3 => .n c0 c1 c2 (c3.addN i1 i2 d) c4 c5 c6 c7
      | 4 => .n c0 c1 c2 c3 (c4.addN i1 i2 d) c5 c6 c7
      | 5 => .n c0 c1 c2 c3 c4 (c5.addN i1 i2 d) c6 c7
      | 6 => .n c0 c1 c2 c3 c4 c5 (c6.addN i1 i2 d) c7
      | _ => .n c0 c1 c2 c3 c4 c5 c6 (c7.addN i1 i2 d)

def PNTree8.get3 (k : Nat) (t : PNTree8) : Nat × Nat :=
  match t with
  | .e => (0, 0)
  | .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      let i0 := Nat.land k 7
      let q1 := Nat.shiftRight k 3
      let i1 := Nat.land q1 7
      let i2 := Nat.land (Nat.shiftRight q1 3) 7
      match i0 with
      | 0 => c0.get i1 i2 | 1 => c1.get i1 i2 | 2 => c2.get i1 i2 | 3 => c3.get i1 i2
      | 4 => c4.get i1 i2 | 5 => c5.get i1 i2 | 6 => c6.get i1 i2 | _ => c7.get i1 i2

def addPList : List Nat → Nat → PNTree8 → PNTree8
  | [], _, t => t
  | k :: ks, d, t => addPList ks d (t.addP k d)

def addNList : List Nat → Nat → PNTree8 → PNTree8
  | [], _, t => t
  | k :: ks, d, t => addNList ks d (t.addN k d)

/-! ## §3 Fast Base-8 Sparse Lookup Tree (`L8`) -/

inductive L8 (α : Type) where
  | e : L8 α
  | l (v : α) : L8 α
  | n (c0 c1 c2 c3 c4 c5 c6 c7 : L8 α) : L8 α

def L8.set {{α : Type}} : Nat → Nat → α → L8 α → L8 α
  | 0, _, v, _ => .l v
  | d + 1, k, v, .e =>
      let sub := set d (Nat.shiftRight k 3) v .e
      match Nat.land k 7 with
      | 0 => .n sub .e .e .e .e .e .e .e
      | 1 => .n .e sub .e .e .e .e .e .e
      | 2 => .n .e .e sub .e .e .e .e .e
      | 3 => .n .e .e .e sub .e .e .e .e
      | 4 => .n .e .e .e .e sub .e .e .e
      | 5 => .n .e .e .e .e .e sub .e .e
      | 6 => .n .e .e .e .e .e .e sub .e
      | _ => .n .e .e .e .e .e .e .e sub
  | d + 1, k, v, .l _ =>
      let sub := set d (Nat.shiftRight k 3) v .e
      match Nat.land k 7 with
      | 0 => .n sub .e .e .e .e .e .e .e
      | 1 => .n .e sub .e .e .e .e .e .e
      | 2 => .n .e .e sub .e .e .e .e .e
      | 3 => .n .e .e .e sub .e .e .e .e
      | 4 => .n .e .e .e .e sub .e .e .e
      | 5 => .n .e .e .e .e .e sub .e .e
      | 6 => .n .e .e .e .e .e .e sub .e
      | _ => .n .e .e .e .e .e .e .e sub
  | d + 1, k, v, .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      let q := Nat.shiftRight k 3
      match Nat.land k 7 with
      | 0 => .n (set d q v c0) c1 c2 c3 c4 c5 c6 c7
      | 1 => .n c0 (set d q v c1) c2 c3 c4 c5 c6 c7
      | 2 => .n c0 c1 (set d q v c2) c3 c4 c5 c6 c7
      | 3 => .n c0 c1 c2 (set d q v c3) c4 c5 c6 c7
      | 4 => .n c0 c1 c2 c3 (set d q v c4) c5 c6 c7
      | 5 => .n c0 c1 c2 c3 c4 (set d q v c5) c6 c7
      | 6 => .n c0 c1 c2 c3 c4 c5 (set d q v c6) c7
      | _ => .n c0 c1 c2 c3 c4 c5 c6 (set d q v c7)

def L8.get? {{α : Type}} : Nat → Nat → L8 α → Option α
  | _, _, .e => none
  | 0, _, .l v => some v
  | _ + 1, _, .l _ => none
  | 0, _, .n _ _ _ _ _ _ _ _ => none
  | d + 1, k, .n c0 c1 c2 c3 c4 c5 c6 c7 =>
      let q := Nat.shiftRight k 3
      match Nat.land k 7 with
      | 0 => get? d q c0 | 1 => get? d q c1 | 2 => get? d q c2 | 3 => get? d q c3
      | 4 => get? d q c4 | 5 => get? d q c5 | 6 => get? d q c6 | _ => get? d q c7

def L8.getD {{α : Type}} (d k : Nat) (defv : α) (t : L8 α) : α :=
  match t.get? d k with
  | some v => v
  | none => defv

def L8.ofListAux {{α : Type}} (d : Nat) : Nat → List α → L8 α → L8 α
  | _, [], t => t
  | i, x :: xs, t => ofListAux d (Nat.add i 1) xs (t.set d i x)

def L8.ofList {{α : Type}} (d : Nat) (l : List α) : L8 α :=
  ofListAux d 0 l .e

/-! ## §4 Pure-Init Face-Split State (`DenseFaceState`, mirrors `M25.PathState` field-for-field) -/

def rot1 : List Nat → List Nat
  | [] => []
  | x :: t => t ++ [x]

def listPairs (f : List Nat) : List (Nat × Nat) := f.zip (rot1 f)

def elementsGo : List Nat → List Nat
  | [] => []
  | x :: t => if t.contains x then elementsGo t else x :: elementsGo t

def elementsOfFaces (faces : List (List Nat)) : List Nat :=
  elementsGo faces.flatten

def inDarts (ds : List (Nat × Nat)) (d : Nat × Nat) : Bool :=
  ds.any (fun p => pairEq p d)

def inPairs (ps : List (Nat × Nat)) (d : Nat × Nat) : Bool :=
  ps.any (fun p => uPairEq p d)

def listOfDartsCore (L : List (List Nat)) : List (Nat × Nat) :=
  (L.map listPairs).flatten

def u2rotLCore (l : List Nat) (k : Nat) : List Nat :=
  match l with
  | [] => []
  | _ =>
      let m := Nat.mod k l.length
      l.drop m ++ l.take m

def idxOfDartAux (d : Nat × Nat) : Nat → List (Nat × Nat) → Nat
  | i, [] => i
  | i, x :: xs => if pairEq x d then i else idxOfDartAux d (Nat.add i 1) xs

def findFaceDartsCore (L : List (List Nat)) (d : Nat × Nat) : List (Nat × Nat) :=
  listPairs ((L.find? fun l => inDarts (listPairs l) d).getD [])

def prevElCore (s : List (Nat × Nat)) (x : Nat × Nat) : Nat × Nat :=
  if !inDarts s x then x
  else
    let i := idxOfDartAux x 0 s
    if Nat.beq i 0 then s.getLastD x else s.getD (Nat.sub i 1) x

def nextElCore (s : List (Nat × Nat)) (x : Nat × Nat) : Nat × Nat :=
  let i := idxOfDartAux x 0 s
  if Nat.beq i (Nat.sub s.length 1) then s.headD x else s.getD (Nat.add i 1) x

def fListCore (L : List (List Nat)) (d : Nat × Nat) : Nat × Nat :=
  nextElCore (findFaceDartsCore L d) d

def u2splitFacesAtCore : List (List Nat) → Nat × Nat → List (List Nat)
  | [], _ => []
  | f :: rest, d =>
      let prs := listPairs f
      if inDarts prs d then
        let rf0 := u2rotLCore f (idxOfDartAux d 0 prs)
        let rf := rf0.getLastD 0 :: rf0.dropLast
        if Nat.ble rf.length 3 then rf :: rest
        else rf.take 3 :: (rf.headD 0 :: rf.drop 2) :: rest
      else f :: u2splitFacesAtCore rest d

def splitOldFlagsCore : List (List Nat) → List Bool → Nat × Nat → List Bool
  | [], _, _ => []
  | f :: rest, b :: bs, d =>
      let prs := listPairs f
      if inDarts prs d then
        if Nat.ble f.length 3 then false :: bs
        else false :: false :: bs
      else b :: splitOldFlagsCore rest bs d
  | _, [], _ => []

structure DenseFaceState where
  faces     : List (List Nat)
  oldFlags  : List Bool
  flatEdges : List (Nat × Nat)
  supEdges  : List (Nat × Nat)
  ge3Pairs  : List (Nat × Nat)
  geS8Pairs : List (Nat × Nat)
  quad23s   : List (Nat × Nat × Nat × Nat)

def DenseFaceState.root (faces : List (List Nat)) : DenseFaceState :=
  ⟨faces, faces.map (fun _ => true), [], [], [], [], []⟩

def edgeClass (fs : DenseFaceState) (d : Nat × Nat) : Nat :=
  if inPairs fs.supEdges d then 2
  else if inPairs fs.flatEdges d then 1
  else 0

def isOldFaceAtDart (fs : DenseFaceState) (d : Nat × Nat) : Bool :=
  let rec go : List (List Nat) → List Bool → Bool
    | [], _ => false
    | f :: fs', b :: bs => if inDarts (listPairs f) d then b else go fs' bs
    | _, [] => false
  go fs.faces fs.oldFlags

def isQuad23Diag (fs : DenseFaceState) (d : Nat × Nat) : Bool :=
  fs.quad23s.any (fun q => uPairEq (q.1, q.2.2.1) d)

def isQuad23Apex (fs : DenseFaceState) (d nextD : Nat × Nat) : Bool :=
  fs.quad23s.any (fun q =>
    (pairEq d (q.2.1, q.2.2.1) && pairEq nextD (q.2.2.1, q.1)) ||
    (pairEq d (q.2.2.2, q.1) && pairEq nextD (q.1, q.2.2.1)))

def isQuad4Face (fs : DenseFaceState) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e] =>
      Nat.beq (edgeClass fs (a, b)) 0 &&
      Nat.beq (edgeClass fs (b, c)) 0 &&
      Nat.beq (edgeClass fs (c, e)) 0 &&
      Nat.beq (edgeClass fs (e, a)) 0 &&
      inPairs fs.ge3Pairs (a, c) &&
      inPairs fs.ge3Pairs (b, e)
  | _ => false

def isPent1Face (fs : DenseFaceState) (d prevD nextD : Nat × Nat) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e] =>
      inPairs fs.geS8Pairs (a, c) &&
      inPairs fs.geS8Pairs (b, e) &&
      Nat.beq (edgeClass fs prevD) 0 &&
      Nat.beq (edgeClass fs d) 0 &&
      Nat.beq (edgeClass fs nextD) 1 &&
      Nat.beq (edgeClass fs (nextD.2, prevD.1)) 0
  | _ => false

def isPent0Face (fs : DenseFaceState) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e, g] =>
      Nat.beq (edgeClass fs (a, b)) 0 &&
      Nat.beq (edgeClass fs (b, c)) 0 &&
      Nat.beq (edgeClass fs (c, e)) 0 &&
      Nat.beq (edgeClass fs (e, g)) 0 &&
      Nat.beq (edgeClass fs (g, a)) 0 &&
      inPairs fs.geS8Pairs (a, c) &&
      inPairs fs.geS8Pairs (b, e) &&
      inPairs fs.geS8Pairs (c, g) &&
      inPairs fs.geS8Pairs (e, a) &&
      inPairs fs.geS8Pairs (g, b)
  | _ => false

def DenseFaceState.stepQuad (fs : DenseFaceState) (v0 v1 v2 v3 kid : Nat) : DenseFaceState :=
  match kid with
  | 0 => {{ fs with
      faces := u2splitFacesAtCore fs.faces (v1, v2)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v1, v2)
      flatEdges := (v0, v2) :: fs.flatEdges }}
  | 1 => {{ fs with
      faces := u2splitFacesAtCore fs.faces (v0, v1)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v0, v1)
      flatEdges := (v1, v3) :: fs.flatEdges }}
  | 2 => {{ fs with
      faces := u2splitFacesAtCore fs.faces (v1, v2)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v1, v2)
      supEdges := (v0, v2) :: fs.supEdges
      geS8Pairs := (v0, v2) :: (v1, v3) :: fs.geS8Pairs
      quad23s := (v0, v1, v2, v3) :: fs.quad23s }}
  | 3 => {{ fs with
      faces := u2splitFacesAtCore fs.faces (v0, v1)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v0, v1)
      supEdges := (v1, v3) :: fs.supEdges
      geS8Pairs := (v1, v3) :: (v0, v2) :: fs.geS8Pairs
      quad23s := (v3, v0, v1, v2) :: fs.quad23s }}
  | _ => {{ fs with
      ge3Pairs := (v0, v2) :: (v1, v3) :: fs.ge3Pairs
      geS8Pairs := (v0, v2) :: (v1, v3) :: fs.geS8Pairs }}

def DenseFaceState.stepPent (fs : DenseFaceState) (v0 v1 v2 v3 v4 kid : Nat) : DenseFaceState :=
  match kid with
  | 0 => {{ fs with
      geS8Pairs := (v0, v2) :: (v1, v3) :: (v2, v4) :: (v3, v0) :: (v4, v1) :: fs.geS8Pairs }}
  | 1 => {{ fs with
      faces := u2splitFacesAtCore fs.faces (v1, v2)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v1, v2)
      flatEdges := (v0, v2) :: fs.flatEdges
      geS8Pairs := (v2, v4) :: (v3, v0) :: fs.geS8Pairs }}
  | 2 => {{ fs with
      faces := u2splitFacesAtCore fs.faces (v2, v3)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v2, v3)
      flatEdges := (v1, v3) :: fs.flatEdges
      geS8Pairs := (v3, v0) :: (v4, v1) :: fs.geS8Pairs }}
  | 3 => {{ fs with
      faces := u2splitFacesAtCore fs.faces (v3, v4)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v3, v4)
      flatEdges := (v2, v4) :: fs.flatEdges
      geS8Pairs := (v4, v1) :: (v0, v2) :: fs.geS8Pairs }}
  | 4 => {{ fs with
      faces := u2splitFacesAtCore fs.faces (v4, v0)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v4, v0)
      flatEdges := (v3, v0) :: fs.flatEdges
      geS8Pairs := (v0, v2) :: (v1, v3) :: fs.geS8Pairs }}
  | 5 => {{ fs with
      faces := u2splitFacesAtCore fs.faces (v0, v1)
      oldFlags := splitOldFlagsCore fs.faces fs.oldFlags (v0, v1)
      flatEdges := (v4, v1) :: fs.flatEdges
      geS8Pairs := (v1, v3) :: (v2, v4) :: fs.geS8Pairs }}
  | 6 =>
      let f1 := u2splitFacesAtCore fs.faces (v1, v2)
      let o1 := splitOldFlagsCore fs.faces fs.oldFlags (v1, v2)
      {{ fs with
        faces := u2splitFacesAtCore f1 (v3, v4)
        oldFlags := splitOldFlagsCore f1 o1 (v3, v4)
        flatEdges := (v0, v2) :: (v2, v4) :: fs.flatEdges }}
  | 7 =>
      let f1 := u2splitFacesAtCore fs.faces (v2, v3)
      let o1 := splitOldFlagsCore fs.faces fs.oldFlags (v2, v3)
      {{ fs with
        faces := u2splitFacesAtCore f1 (v4, v0)
        oldFlags := splitOldFlagsCore f1 o1 (v4, v0)
        flatEdges := (v1, v3) :: (v3, v0) :: fs.flatEdges }}
  | 8 =>
      let f1 := u2splitFacesAtCore fs.faces (v3, v4)
      let o1 := splitOldFlagsCore fs.faces fs.oldFlags (v3, v4)
      {{ fs with
        faces := u2splitFacesAtCore f1 (v0, v1)
        oldFlags := splitOldFlagsCore f1 o1 (v0, v1)
        flatEdges := (v2, v4) :: (v4, v1) :: fs.flatEdges }}
  | 9 =>
      let f1 := u2splitFacesAtCore fs.faces (v4, v0)
      let o1 := splitOldFlagsCore fs.faces fs.oldFlags (v4, v0)
      {{ fs with
        faces := u2splitFacesAtCore f1 (v1, v2)
        oldFlags := splitOldFlagsCore f1 o1 (v1, v2)
        flatEdges := (v3, v0) :: (v0, v2) :: fs.flatEdges }}
  | _ =>
      let f1 := u2splitFacesAtCore fs.faces (v0, v1)
      let o1 := splitOldFlagsCore fs.faces fs.oldFlags (v0, v1)
      {{ fs with
        faces := u2splitFacesAtCore f1 (v2, v3)
        oldFlags := splitOldFlagsCore f1 o1 (v2, v3)
        flatEdges := (v4, v1) :: (v1, v3) :: fs.flatEdges }}

def checkQuadNode (fs : DenseFaceState) (v0 v1 v2 v3 : Nat) : Bool :=
  let L := fs.faces
  let ds := listOfDartsCore L
  let f01 := findFaceDartsCore L (v0, v1)
  let f12 := findFaceDartsCore L (v1, v2)
  let f30 := findFaceDartsCore L (v3, v0)
  inDarts ds (v0, v1) && inDarts ds (v1, v2) && inDarts ds (v2, v3) && inDarts ds (v3, v0) &&
  Nat.beq f12.length 4 && Nat.beq f01.length 4 &&
  pairEq (prevElCore f12 (v1, v2)) (v0, v1) &&
  pairEq (prevElCore f01 (v0, v1)) (v3, v0) &&
  pairEq (prevElCore f30 (v3, v0)) (v2, v3) &&
  pairEq (fListCore L (v1, v2)) (v2, v3) &&
  pairEq (fListCore L (v0, v1)) (v1, v2) &&
  isOldFaceAtDart fs (v1, v2) &&
  isOldFaceAtDart fs (v0, v1) &&
  isOldFaceAtDart fs (v2, v3) &&
  isOldFaceAtDart fs (v3, v0)

def checkPentCut2 (L : List (List Nat)) (d1 d2 p1 p2 p3 : Nat × Nat) : Bool :=
  let L1 := u2splitFacesAtCore L d1
  let f2 := findFaceDartsCore L1 d2
  let fp1 := findFaceDartsCore L1 p1
  let fp2 := findFaceDartsCore L1 p2
  inDarts (listOfDartsCore L1) d2 &&
  Nat.beq f2.length 4 &&
  pairEq (prevElCore f2 d2) p1 &&
  pairEq (prevElCore fp1 p1) p2 &&
  pairEq (prevElCore fp2 p2) p3

def checkPentNode (fs : DenseFaceState) (v0 v1 v2 v3 v4 : Nat) : Bool :=
  let L := fs.faces
  let ds := listOfDartsCore L
  let f01 := findFaceDartsCore L (v0, v1)
  let f12 := findFaceDartsCore L (v1, v2)
  let f23 := findFaceDartsCore L (v2, v3)
  let f34 := findFaceDartsCore L (v3, v4)
  let f40 := findFaceDartsCore L (v4, v0)
  inDarts ds (v0, v1) && inDarts ds (v1, v2) && inDarts ds (v2, v3) &&
  inDarts ds (v3, v4) && inDarts ds (v4, v0) &&
  Nat.beq f12.length 5 && Nat.beq f23.length 5 && Nat.beq f34.length 5 &&
  Nat.beq f40.length 5 && Nat.beq f01.length 5 &&
  pairEq (prevElCore f12 (v1, v2)) (v0, v1) &&
  pairEq (prevElCore f01 (v0, v1)) (v4, v0) &&
  pairEq (prevElCore f40 (v4, v0)) (v3, v4) &&
  pairEq (prevElCore f34 (v3, v4)) (v2, v3) &&
  pairEq (prevElCore f23 (v2, v3)) (v1, v2) &&
  checkPentCut2 L (v1, v2) (v3, v4) (v2, v3) (v0, v2) (v4, v0) &&
  checkPentCut2 L (v2, v3) (v4, v0) (v3, v4) (v1, v3) (v0, v1) &&
  checkPentCut2 L (v3, v4) (v0, v1) (v4, v0) (v2, v4) (v1, v2) &&
  checkPentCut2 L (v4, v0) (v1, v2) (v0, v1) (v3, v0) (v2, v3) &&
  checkPentCut2 L (v0, v1) (v2, v3) (v1, v2) (v4, v1) (v3, v4) &&
  isOldFaceAtDart fs (v0, v1) && isOldFaceAtDart fs (v1, v2) &&
  isOldFaceAtDart fs (v2, v3) && isOldFaceAtDart fs (v3, v4) &&
  isOldFaceAtDart fs (v4, v0)

/-! ## §5 8-Bitmask Dynamic State (`DenseDynState`, O(1) Guards & Updates) -/

structure DenseDynState where
  ynGe218  : Nat
  ynLe218  : Nat
  ynGe236  : Nat
  ynLe236  : Nat
  yeGe225  : Nat
  yeLe225  : Nat
  triBig   : Nat
  triSmall : Nat

def DenseDynState.empty : DenseDynState := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def DenseDynState.isEmpty (s : DenseDynState) : Bool :=
  Nat.beq s.ynGe218 0 && Nat.beq s.ynLe218 0 &&
  Nat.beq s.ynGe236 0 && Nat.beq s.ynLe236 0 &&
  Nat.beq s.yeGe225 0 && Nat.beq s.yeLe225 0 &&
  Nat.beq s.triBig 0 && Nat.beq s.triSmall 0

def DenseDynState.addYnGe218 (s : DenseDynState) (v : Nat) : DenseDynState :=
  {{ s with ynGe218 := setBit s.ynGe218 v }}

def DenseDynState.addYnLe218 (s : DenseDynState) (v : Nat) : DenseDynState :=
  {{ s with ynLe218 := setBit s.ynLe218 v, ynLe236 := setBit s.ynLe236 v }}

def DenseDynState.addYnLe236 (s : DenseDynState) (v : Nat) : DenseDynState :=
  {{ s with ynLe236 := setBit s.ynLe236 v }}

def DenseDynState.addYnGe236 (s : DenseDynState) (v : Nat) : DenseDynState :=
  {{ s with ynGe236 := setBit s.ynGe236 v, ynGe218 := setBit s.ynGe218 v }}

def DenseDynState.addYeGe225 (s : DenseDynState) (ei : Nat) : DenseDynState :=
  {{ s with yeGe225 := setBit s.yeGe225 ei }}

def DenseDynState.addYeLe225 (s : DenseDynState) (ei : Nat) : DenseDynState :=
  {{ s with yeLe225 := setBit s.yeLe225 ei }}

def DenseDynState.addTriBig (s : DenseDynState) (fi : Nat) : DenseDynState :=
  {{ s with triBig := setBit s.triBig fi }}

def DenseDynState.addTriSmall (s : DenseDynState) (fi e01 e12 e20 : Nat) : DenseDynState :=
  {{ s with
    triSmall := setBit s.triSmall fi
    yeLe225 := setBit (setBit (setBit s.yeLe225 e01) e12) e20 }}

def DenseDynState.addMid (s : DenseDynState) (elemMask vi vj : Nat) : DenseDynState :=
  let others := clearBit32 (clearBit32 elemMask vi) vj
  {{ s with
    ynLe236 := Nat.lor s.ynLe236 elemMask
    ynLe218 := Nat.lor s.ynLe218 others }}

def DenseDynState.addHigh (s : DenseDynState) (elemMask vi : Nat) : DenseDynState :=
  let others := clearBit32 elemMask vi
  {{ s with
    ynLe218 := Nat.lor s.ynLe218 others
    ynLe236 := Nat.lor s.ynLe236 others }}

/-! ## §6 Shared `DenseGraphCache` (Precomputed ONCE per Face Topology) -/

structure RawDart where
  d     : Nat × Nat
  di    : Nat
  fi    : Nat
  flen  : Nat
  nextD : Nat × Nat
  prevD : Nat × Nat

def defaultRawDart : RawDart := ⟨(0, 0), 0, 0, 0, (0, 0), (0, 0)⟩

structure DenseNodeInfo where
  v         : Nat
  ynId      : Nat
  lnId      : Nat
  rhoId     : Nat
  azimIds   : List Nat
  rhazimIds : List Nat

def defaultNodeInfo : DenseNodeInfo := ⟨0, 0, 0, 0, [], []⟩

structure DenseFaceInfo where
  flen      : Nat
  isOld     : Bool
  solId     : Nat
  tauId     : Nat
  azimIds   : List Nat
  rhazimIds : List Nat

def defaultFaceInfo : DenseFaceInfo := ⟨0, false, 0, 0, [], []⟩

structure DenseDartInfo where
  d        : Nat × Nat
  fi       : Nat
  flen     : Nat
  isOld    : Bool
  v1       : Nat
  y1Id     : Nat
  y2Id     : Nat
  y3Id     : Nat
  y5Id     : Nat
  y6Id     : Nat
  e5Cls    : Nat
  e6Cls    : Nat
  azId     : Nat
  rhId     : Nat
  diagGeS8 : Bool

def defaultDartInfo : DenseDartInfo := ⟨(0, 0), 0, 0, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false⟩

structure DenseD3Info where
  fi           : Nat
  isOld        : Bool
  v1           : Nat
  v2           : Nat
  v3           : Nat
  y1Id         : Nat
  y2Id         : Nat
  y3Id         : Nat
  y4Id         : Nat
  y5Id         : Nat
  y6Id         : Nat
  e4i          : Nat
  e5i          : Nat
  e6i          : Nat
  e4Cls        : Nat
  e5Cls        : Nat
  e6Cls        : Nat
  az1Id        : Nat
  az2Id        : Nat
  az3Id        : Nat
  rh1Id        : Nat
  rh2Id        : Nat
  rh3Id        : Nat
  solId        : Nat
  tauId        : Nat
  oppNextY2Id  : Nat
  oppNextY6Id  : Nat
  oppNextAzId  : Nat
  yapexY5Id    : Nat
  yapexY6Id    : Nat
  isQuad23Diag : Bool
  isQuad23Apex : Bool

def defaultD3Info : DenseD3Info :=
  ⟨0, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false, false⟩

structure DenseD4Info where
  fi       : Nat
  isOld    : Bool
  y1Id     : Nat
  y2Id     : Nat
  y3Id     : Nat
  y5Id     : Nat
  y6Id     : Nat
  y5PrevId : Nat
  y6PrevId : Nat
  y5NextId : Nat
  y6NextId : Nat
  azId     : Nat
  tauId    : Nat
  e5Cls    : Nat
  e6Cls    : Nat
  diagGe3  : Bool
  diagGeS8 : Bool
  isQuad4  : Bool
  isPent1  : Bool

def defaultD4Info : DenseD4Info :=
  ⟨0, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false, false, false, false⟩

structure DenseD5Info where
  fi      : Nat
  isOld   : Bool
  tauId   : Nat
  isPent0 : Bool

def defaultD5Info : DenseD5Info := ⟨0, false, 0, false⟩

structure DenseD6Info where
  fi    : Nat
  isOld : Bool
  tauId : Nat

def defaultD6Info : DenseD6Info := ⟨0, false, 0⟩

structure DenseGraphCache where
  nE           : Nat
  nEd          : Nat
  nF           : Nat
  nD           : Nat
  nD3          : Nat
  nD4          : Nat
  nD5          : Nat
  nD6          : Nat
  nVars        : Nat
  baseLn       : Nat
  baseRho      : Nat
  baseYe       : Nat
  baseSol      : Nat
  baseTau      : Nat
  baseAz       : Nat
  baseRh       : Nat
  elemMask     : Nat
  elems        : List Nat
  edges        : List (Nat × Nat)
  edgeClasses  : List Nat
  rawByPair    : L8 RawDart
  edgeIdxTree  : L8 Nat
  nodeInfoTree : L8 DenseNodeInfo
  faceInfoTree : L8 DenseFaceInfo
  dartInfoTree : L8 DenseDartInfo
  dk3Tree      : L8 DenseD3Info
  dk4Tree      : L8 DenseD4Info
  dk5Tree      : L8 DenseD5Info
  dk6Tree      : L8 DenseD6Info

def facesBoundOk (faces : List (List Nat)) : Bool :=
  Nat.blt faces.length 32 &&
  faces.all (fun f => Nat.blt 0 f.length && f.all (fun x => Nat.blt x 32))

def checkNodupDartsAux : List (Nat × Nat) → L8 Bool → Bool
  | [], _ => true
  | d :: ds, seen =>
      let k := pairKey d.1 d.2
      match seen.get? 4 k with
      | some true => false
      | _ => checkNodupDartsAux ds (seen.set 4 k true)

def buildRawDartsFace (fi flen : Nat) (prs : List (Nat × Nat)) (startIdx : Nat) :
    List RawDart :=
  match prs with
  | [] => []
  | first :: _ =>
      let last := prs.getLastD first
      let rec go (prev : Nat × Nat) (di : Nat) : List (Nat × Nat) → List RawDart
        | [] => []
        | [d] => [⟨d, di, fi, flen, first, prev⟩]
        | d :: nxt :: rest => ⟨d, di, fi, flen, nxt, prev⟩ :: go d (Nat.add di 1) (nxt :: rest)
      go last startIdx prs

def buildRawDartsAll : Nat → Nat → List (List Nat) → List RawDart
  | _, _, [] => []
  | fi, di, f :: fs =>
      let prs := listPairs f
      let rds := buildRawDartsFace fi f.length prs di
      rds ++ buildRawDartsAll (Nat.add fi 1) (Nat.add di prs.length) fs

def dedupEdgesAux : List (Nat × Nat) → L8 Bool → List (Nat × Nat)
  | [], _ => []
  | d :: ds, seen =>
      let e := canonPair d
      let k := pairKey e.1 e.2
      match seen.get? 4 k with
      | some true => dedupEdgesAux ds seen
      | _ => e :: dedupEdgesAux ds (seen.set 4 k true)

def buildEdgeIdxTreeAux : Nat → List (Nat × Nat) → L8 Nat → L8 Nat
  | _, [], t => t
  | ei, e :: es, t =>
      let t1 := t.set 4 (pairKey e.1 e.2) ei
      let t2 := t1.set 4 (pairKey e.2 e.1) ei
      buildEdgeIdxTreeAux (Nat.add ei 1) es t2

def buildNodeIdxTreeAux : Nat → List Nat → L8 Nat → L8 Nat
  | _, [], t => t
  | ni, v :: vs, t => buildNodeIdxTreeAux (Nat.add ni 1) vs (t.set 2 v ni)

def buildElemMask : List Nat → Nat → Nat
  | [], m => m
  | v :: vs, m => buildElemMask vs (setBit m v)

def buildRawByPair : List RawDart → L8 RawDart → L8 RawDart
  | [], t => t
  | rd :: rds, t => buildRawByPair rds (t.set 4 (pairKey rd.d.1 rd.d.2) rd)

def buildDenseCache (fs : DenseFaceState) : Option DenseGraphCache :=
  if !facesBoundOk fs.faces then none
  else
    let rawDarts := buildRawDartsAll 0 0 fs.faces
    let allDarts := rawDarts.map (fun rd => rd.d)
    if !checkNodupDartsAux allDarts .e then none
    else
      let elems := elementsOfFaces fs.faces
      let edges := dedupEdgesAux allDarts .e
      let nE := elems.length
      let nEd := edges.length
      let nF := fs.faces.length
      let nD := rawDarts.length
      let baseLn := nE
      let baseRho := Nat.add baseLn nE
      let baseYe := Nat.add baseRho nE
      let baseSol := Nat.add baseYe nEd
      let baseTau := Nat.add baseSol nF
      let baseAz := Nat.add baseTau nF
      let baseRh := Nat.add baseAz nD
      let nVars := Nat.add baseRh nD
      if Nat.blt 31 nE || Nat.blt 63 nEd || Nat.blt 127 nD || Nat.blt 512 nVars then none
      else
        let nodeIdxT := buildNodeIdxTreeAux 0 elems .e
        let edgeIdxT := buildEdgeIdxTreeAux 0 edges .e
        let rawByPair := buildRawByPair rawDarts .e
        let faceTree := L8.ofList 2 fs.faces
        let elemMask := buildElemMask elems 0
        let edgeClasses := edges.map (fun e => edgeClass fs e)
        let ynOf (v : Nat) : Nat := nodeIdxT.getD 2 v 0
        let eiOf (d : Nat × Nat) : Nat := edgeIdxT.getD 4 (pairKey d.1 d.2) 0
        let yeOf (d : Nat × Nat) : Nat := Nat.add baseYe (eiOf d)
        let azOf (d : Nat × Nat) : Nat := Nat.add baseAz (rawByPair.getD 4 (pairKey d.1 d.2) defaultRawDart).di
        let rhOf (d : Nat × Nat) : Nat := Nat.add baseRh (rawByPair.getD 4 (pairKey d.1 d.2) defaultRawDart).di
        let nodeInfos : List DenseNodeInfo :=
          (List.range nE).map (fun ni =>
            let v := elems.getD ni 0
            let nds := rawDarts.filter (fun rd => Nat.beq rd.d.1 v)
            ⟨v, ni, Nat.add baseLn ni, Nat.add baseRho ni,
             nds.map (fun rd => Nat.add baseAz rd.di),
             nds.map (fun rd => Nat.add baseRh rd.di)⟩)
        let faceInfos : List DenseFaceInfo :=
          (List.range nF).map (fun fi =>
            let f := faceTree.getD 2 fi []
            let prs := listPairs f
            ⟨f.length, fs.oldFlags.getD fi false, Nat.add baseSol fi, Nat.add baseTau fi,
             prs.map azOf, prs.map rhOf⟩)
        let dartInfos : List DenseDartInfo :=
          rawDarts.map (fun rd =>
            ⟨rd.d, rd.fi, rd.flen, fs.oldFlags.getD rd.fi false, rd.d.1,
             ynOf rd.d.1, ynOf rd.d.2, ynOf rd.prevD.1,
             yeOf rd.prevD, yeOf rd.d,
             edgeClass fs rd.prevD, edgeClass fs rd.d,
             Nat.add baseAz rd.di, Nat.add baseRh rd.di,
             inPairs fs.geS8Pairs (rd.d.2, rd.prevD.1)⟩)
        let d3Raws := rawDarts.filter (fun rd => Nat.beq rd.flen 3)
        let d4Raws := rawDarts.filter (fun rd => Nat.beq rd.flen 4)
        let d5Raws := rawDarts.filter (fun rd => Nat.beq rd.flen 5)
        let d6Raws := rawDarts.filter (fun rd => Nat.beq rd.flen 6)
        let d3Infos : List DenseD3Info :=
          d3Raws.map (fun rd =>
            let oppRd := rawByPair.getD 4 (pairKey rd.d.2 rd.d.1) defaultRawDart
            let oppNextD := oppRd.nextD
            let oppNextRd := rawByPair.getD 4 (pairKey oppNextD.1 oppNextD.2) defaultRawDart
            let oppNxt := rawByPair.getD 4 (pairKey rd.nextD.2 rd.nextD.1) defaultRawDart
            let yapexD2 := oppNxt.prevD
            let yapexRd := rawByPair.getD 4 (pairKey yapexD2.1 yapexD2.2) defaultRawDart
            let e4i := eiOf rd.nextD
            let e5i := eiOf rd.prevD
            let e6i := eiOf rd.d
            ⟨rd.fi, fs.oldFlags.getD rd.fi false,
             rd.d.1, rd.d.2, rd.prevD.1,
             ynOf rd.d.1, ynOf rd.d.2, ynOf rd.prevD.1,
             Nat.add baseYe e4i, Nat.add baseYe e5i, Nat.add baseYe e6i,
             e4i, e5i, e6i,
             edgeClass fs rd.nextD, edgeClass fs rd.prevD, edgeClass fs rd.d,
             Nat.add baseAz rd.di, azOf rd.nextD, azOf rd.prevD,
             Nat.add baseRh rd.di, rhOf rd.nextD, rhOf rd.prevD,
             Nat.add baseSol rd.fi, Nat.add baseTau rd.fi,
             ynOf oppNextD.2, yeOf oppNextD, Nat.add baseAz oppNextRd.di,
             yeOf yapexRd.prevD, yeOf yapexD2,
             isQuad23Diag fs rd.d, isQuad23Apex fs rd.d rd.nextD⟩)
        let d4Infos : List DenseD4Info :=
          d4Raws.map (fun rd =>
            let prevRd := rawByPair.getD 4 (pairKey rd.prevD.1 rd.prevD.2) defaultRawDart
            let nextRd := rawByPair.getD 4 (pairKey rd.nextD.1 rd.nextD.2) defaultRawDart
            let f := faceTree.getD 2 rd.fi []
            ⟨rd.fi, fs.oldFlags.getD rd.fi false,
             ynOf rd.d.1, ynOf rd.d.2, ynOf rd.prevD.1,
             yeOf rd.prevD, yeOf rd.d,
             yeOf prevRd.prevD, yeOf rd.prevD,
             yeOf nextRd.prevD, yeOf rd.nextD,
             Nat.add baseAz rd.di, Nat.add baseTau rd.fi,
             edgeClass fs rd.prevD, edgeClass fs rd.d,
             inPairs fs.ge3Pairs (rd.d.2, rd.prevD.1),
             inPairs fs.geS8Pairs (rd.d.2, rd.prevD.1),
             isQuad4Face fs f,
             isPent1Face fs rd.d rd.prevD rd.nextD f⟩)
        let d5Infos : List DenseD5Info :=
          d5Raws.map (fun rd =>
            ⟨rd.fi, fs.oldFlags.getD rd.fi false, Nat.add baseTau rd.fi,
             isPent0Face fs (faceTree.getD 2 rd.fi [])⟩)
        let d6Infos : List DenseD6Info :=
          d6Raws.map (fun rd =>
            ⟨rd.fi, fs.oldFlags.getD rd.fi false, Nat.add baseTau rd.fi⟩)
        some ⟨nE, nEd, nF, nD, d3Infos.length, d4Infos.length, d5Infos.length, d6Infos.length,
              nVars, baseLn, baseRho, baseYe, baseSol, baseTau, baseAz, baseRh,
              elemMask, elems, edges, edgeClasses, rawByPair, edgeIdxT,
              L8.ofList 2 nodeInfos, L8.ofList 2 faceInfos, L8.ofList 3 dartInfos,
              L8.ofList 3 d3Infos, L8.ofList 3 d4Infos, L8.ofList 3 d5Infos, L8.ofList 3 d6Infos⟩

/-! ## §7 The 156 Kept Non-Alias Non-Bound Families & Direct-Accumulate Row Dispatch -/

inductive DenseFamM3 where
{ctors_m3}

inductive DenseFamM2 where
{ctors_m2}

inductive DenseFamMX where
{ctors_mx}

inductive DenseFam where
  | m3 (f : DenseFamM3)
  | m2 (f : DenseFamM2)
  | mx (f : DenseFamMX)

def denseFamTable : L8 DenseFam := {fam_tree}

def decodeDenseFam (code : Nat) : Option DenseFam :=
  if Nat.blt code 156 then denseFamTable.get? 3 code else none

def denseRowStepM3 (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat)
    (fam : DenseFamM3) (i mult : Nat) (t : PNTree8) (gp gn : Nat) :
    Option (PNTree8 × Nat × Nat) :=
  match fam with
{arms_m3}

def denseRowStepM2 (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat)
    (fam : DenseFamM2) (i mult : Nat) (t : PNTree8) (gp gn : Nat) :
    Option (PNTree8 × Nat × Nat) :=
  match fam with
{arms_m2}

def denseRowStepMX (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat)
    (fam : DenseFamMX) (i mult : Nat) (t : PNTree8) (gp gn : Nat) :
    Option (PNTree8 × Nat × Nat) :=
  match fam with
{arms_mx}

def denseRowStep (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat)
    (fam : DenseFam) (i mult : Nat) (t : PNTree8) (gp gn : Nat) :
    Option (PNTree8 × Nat × Nat) :=
  match fam with
  | .m3 f => denseRowStepM3 dgc dps p f i mult t gp gn
  | .m2 f => denseRowStepM2 dgc dps p f i mult t gp gn
  | .mx f => denseRowStepMX dgc dps p f i mult t gp gn

def runDenseRows (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat) :
    List Nat → PNTree8 → Nat → Nat → Option (PNTree8 × Nat × Nat)
  | [], t, gp, gn => some (t, gp, gn)
  | word :: rest, t, gp, gn =>
      let fcode := Nat.land word 255
      let idx := Nat.land (Nat.shiftRight word 8) 127
      let mult := Nat.shiftRight word 15
      match decodeDenseFam fcode with
      | none => none
      | some fam =>
          match denseRowStep dgc dps p fam idx mult t gp gn with
          | none => none
          | some (t', gp', gn') => runDenseRows dgc dps p rest t' gp' gn'

/-! ## §8 Zero-Certificate `O(nVars)` `autoCloseBounds` + Leaf Checker -/

def closeVar (t : PNTree8) (id lo hi gp gn : Nat) : Nat × Nat :=
  let (pos, neg) := t.get3 id
  if Nat.ble neg pos then
    (gp, Nat.add gn (Nat.mul (Nat.sub pos neg) lo))
  else
    (Nat.add gp (Nat.mul (Nat.sub neg pos) hi), gn)

def closeNodesAux (t : PNTree8) (dps : DenseDynState) (baseLn baseRho : Nat)
    (sBnd c200 c218 c236 c252 rhoHi : Nat) :
    Nat → List Nat → Nat → Nat → Nat × Nat
  | _, [], gp, gn => (gp, gn)
  | ni, v :: vs, gp, gn =>
      let loYn := if bitTest dps.ynGe236 v then c236 else if bitTest dps.ynGe218 v then c218 else c200
      let hiYn := if bitTest dps.ynLe218 v then c218 else if bitTest dps.ynLe236 v then c236 else c252
      let (gp1, gn1) := closeVar t ni loYn hiYn gp gn
      let (gp2, gn2) := closeVar t (Nat.add baseLn ni) 0 sBnd gp1 gn1
      let (gp3, gn3) := closeVar t (Nat.add baseRho ni) sBnd rhoHi gp2 gn2
      closeNodesAux t dps baseLn baseRho sBnd c200 c218 c236 c252 rhoHi (Nat.add ni 1) vs gp3 gn3

def closeEdgesAux (t : PNTree8) (dps : DenseDynState) (baseYe : Nat)
    (c200 c225 c252 c300 s8Lo s8Hi : Nat) :
    Nat → List Nat → Nat → Nat → Nat × Nat
  | _, [], gp, gn => (gp, gn)
  | ei, ec :: ecs, gp, gn =>
      let (lo, hi) :=
        if Nat.beq ec 2 then (s8Lo, c300)
        else if Nat.beq ec 1 then (c252, s8Hi)
        else
          let lo0 := if bitTest dps.yeGe225 ei then c225 else c200
          let hi0 := if bitTest dps.yeLe225 ei then c225 else c252
          (lo0, hi0)
      let (gp1, gn1) := closeVar t (Nat.add baseYe ei) lo hi gp gn
      closeEdgesAux t dps baseYe c200 c225 c252 c300 s8Lo s8Hi (Nat.add ei 1) ecs gp1 gn1

def closeRangeAux (t : PNTree8) (base lo hi : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, gp, gn => (gp, gn)
  | k + 1, gp, gn =>
      let (gp1, gn1) := closeVar t (Nat.add base k) lo hi gp gn
      closeRangeAux t base lo hi k gp1 gn1

def subLnRange (baseLn sRow : Nat) : Nat → PNTree8 → PNTree8
  | 0, t => t
  | k + 1, t => subLnRange baseLn sRow k (t.addN (Nat.add baseLn k) sRow)

def autoCloseBounds (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat)
    (t : PNTree8) (gp gn : Nat) : Nat × Nat :=
  let sBnd := selP p 1000 10000 100000 1000000 10000000
  let c200 := selP p 2000 20000 200000 2000000 20000000
  let c218 := selP p 2180 21800 218000 2180000 21800000
  let c225 := selP p 2250 22500 225000 2250000 22500000
  let c236 := selP p 2360 23600 236000 2360000 23600000
  let c252 := selP p 2520 25200 252000 2520000 25200000
  let c300 := selP p 3000 30000 300000 3000000 30000000
  let s8Lo := selP p 2828 28284 282842 2828427 28284271
  let s8Hi := selP p 2829 28285 282843 2828428 28284272
  let rhoHi := selP p 1176 11755 117548 1175480 11754797
  let piHi := selP p 3142 31416 314160 3141593 31415927
  let fourPiHi := selP p 12567 125664 1256638 12566371 125663707
  let rhazimHi := selP p 3693 36929 369288 3692879 36928783
  let tauHi := selP p 1541 15410 154100 1541000 15410000
  let (gp1, gn1) := closeNodesAux t dps dgc.baseLn dgc.baseRho sBnd c200 c218 c236 c252 rhoHi 0 dgc.elems gp gn
  let (gp2, gn2) := closeEdgesAux t dps dgc.baseYe c200 c225 c252 c300 s8Lo s8Hi 0 dgc.edgeClasses gp1 gn1
  let (gp3, gn3) := closeRangeAux t dgc.baseSol 0 fourPiHi dgc.nF gp2 gn2
  let (gp4, gn4) := closeRangeAux t dgc.baseTau 0 tauHi dgc.nF gp3 gn3
  let (gp5, gn5) := closeRangeAux t dgc.baseAz 0 piHi dgc.nD gp4 gn4
  closeRangeAux t dgc.baseRh 0 rhazimHi dgc.nD gp5 gn5

def checkDenseLeaf (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (p : Nat) (rows : List Nat) : Bool :=
  if Nat.blt p 3 || Nat.blt 7 p then false
  else
    match runDenseRows dgc dps p rows .e 0 0 with
    | none => false
    | some (t1, gp1, gn1) =>
        if infeas then
          let (gp2, gn2) := autoCloseBounds dgc dps p t1 gp1 gn1
          Nat.blt gp2 gn2
        else
          let sRow := selP p 1000000 100000000 10000000000 1000000000000 100000000000000
          let D := selP p 1000000000 1000000000000 1000000000000000 1000000000000000000 1000000000000000000000
          let t2 := subLnRange dgc.baseLn sRow dgc.nE t1
          let (gp2, gn2) := autoCloseBounds dgc dps p t2 gp1 gn1
          Nat.blt gp2 (Nat.add gn2 (Nat.mul 12 D))

/-! ## §9 Unified 9-Split-Type `DenseTreeCert` & Shared-Cache Tree Checker -/

inductive DenseTreeCert where
  | leaf (infeas : Bool) (p : Nat) (rows : List Nat)
  | quad (v0 v1 v2 v3 : Nat) (k0 k1 k2 k3 k4 : DenseTreeCert)
  | pent (v0 v1 v2 v3 v4 : Nat)
      (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCert)
  | tri (v0 v1 v2 : Nat) (k0 k1 : DenseTreeCert)
  | s218 (v : Nat) (k0 k1 : DenseTreeCert)
  | s236 (v : Nat) (k0 k1 : DenseTreeCert)
  | edge (v0 v1 v2 : Nat) (k0 k1 : DenseTreeCert)
  | addBig (v0 v1 v2 : Nat) (k0 : DenseTreeCert)
  | mid (vi vj : Nat) (k0 : DenseTreeCert)
  | high (vi : Nat) (k0 : DenseTreeCert)

def findTriFace (dgc : DenseGraphCache) (v0 v1 v2 : Nat) : Option Nat :=
  if Nat.blt v0 32 && Nat.blt v1 32 && Nat.blt v2 32 then
    match dgc.rawByPair.get? 4 (pairKey v0 v1) with
    | some rd =>
        if Nat.beq rd.flen 3 && pairEq rd.nextD (v1, v2) && pairEq rd.prevD (v2, v0) then
          some rd.fi
        else none
    | none => none
  else none

def findEdgeIdx (dgc : DenseGraphCache) (v0 v1 : Nat) : Option Nat :=
  if Nat.blt v0 32 && Nat.blt v1 32 then
    dgc.edgeIdxTree.get? 4 (pairKey v0 v1)
  else none

def checkDenseTreeAux (fs : DenseFaceState) (dgc : DenseGraphCache) (dps : DenseDynState) :
    DenseTreeCert → Bool
  | .leaf infeas p rows => checkDenseLeaf dgc dps infeas p rows
  | .quad v0 v1 v2 v3 k0 k1 k2 k3 k4 =>
      dps.isEmpty && checkQuadNode fs v0 v1 v2 v3 &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 0) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 0) d DenseDynState.empty k0) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 1) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 1) d DenseDynState.empty k1) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 2) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 2) d DenseDynState.empty k2) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 3) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 3) d DenseDynState.empty k3) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 4) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 4) d DenseDynState.empty k4)
  | .pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
      dps.isEmpty && checkPentNode fs v0 v1 v2 v3 v4 &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 0) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 0) d DenseDynState.empty k0) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 1) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 1) d DenseDynState.empty k1) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 2) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 2) d DenseDynState.empty k2) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 3) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 3) d DenseDynState.empty k3) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 4) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 4) d DenseDynState.empty k4) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 5) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 5) d DenseDynState.empty k5) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 6) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 6) d DenseDynState.empty k6) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 7) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 7) d DenseDynState.empty k7) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 8) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 8) d DenseDynState.empty k8) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 9) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 9) d DenseDynState.empty k9) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 10) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 10) d DenseDynState.empty k10)
  | .tri v0 v1 v2 k0 k1 =>
      match findTriFace dgc v0 v1 v2, findEdgeIdx dgc v0 v1, findEdgeIdx dgc v1 v2, findEdgeIdx dgc v2 v0 with
      | some fi, some e01, some e12, some e20 =>
          checkDenseTreeAux fs dgc (dps.addTriBig fi) k0 &&
          checkDenseTreeAux fs dgc (dps.addTriSmall fi e01 e12 e20) k1
      | _, _, _, _ => false
  | .s218 v k0 k1 =>
      Nat.blt v 32 &&
      checkDenseTreeAux fs dgc (dps.addYnGe218 v) k0 &&
      checkDenseTreeAux fs dgc (dps.addYnLe218 v) k1
  | .s236 v k0 k1 =>
      Nat.blt v 32 &&
      checkDenseTreeAux fs dgc (dps.addYnLe236 v) k0 &&
      checkDenseTreeAux fs dgc (dps.addYnGe236 v) k1
  | .edge v0 v1 _v2 k0 k1 =>
      match findEdgeIdx dgc v0 v1 with
      | none => false
      | some e01 =>
          checkDenseTreeAux fs dgc (dps.addYeGe225 e01) k0 &&
          checkDenseTreeAux fs dgc (dps.addYeLe225 e01) k1
  | .addBig v0 v1 v2 k0 =>
      match findTriFace dgc v0 v1 v2, findEdgeIdx dgc v0 v1 with
      | some fi, some e01 =>
          bitTest dps.yeGe225 e01 &&
          checkDenseTreeAux fs dgc (dps.addTriBig fi) k0
      | _, _ => false
  | .mid vi vj k0 =>
      Nat.beq dgc.nE 13 && !Nat.beq vi vj &&
      bitTest dgc.elemMask vi && bitTest dgc.elemMask vj &&
      bitTest dps.ynGe218 vi && bitTest dps.ynGe218 vj &&
      checkDenseTreeAux fs dgc (dps.addMid dgc.elemMask vi vj) k0
  | .high vi k0 =>
      Nat.beq dgc.nE 13 && bitTest dgc.elemMask vi &&
      bitTest dps.ynGe236 vi &&
      checkDenseTreeAux fs dgc (dps.addHigh dgc.elemMask vi) k0

def checkDenseFace (fs : DenseFaceState) (cert : DenseTreeCert) : Bool :=
  match buildDenseCache fs with
  | none => false
  | some d => checkDenseTreeAux fs d DenseDynState.empty cert

def checkDenseTree (rootFaces : List (List Nat)) (cert : DenseTreeCert) : Bool :=
  checkDenseFace (DenseFaceState.root rootFaces) cert

/-- Fast batch checker for single-terminal M3 graphs (0 splits, 0 tree wrapping overhead). -/
def checkDenseM3Leaf (rootFaces : List (List Nat)) (p : Nat) (rows : List Nat) : Bool :=
  checkDenseTree rootFaces (.leaf false p rows)

def checkDenseM3Batch : List (List (List Nat) × Nat × List Nat) → Bool
  | [] => true
  | (faces, p, rows) :: rest => checkDenseM3Leaf faces p rows && checkDenseM3Batch rest

theorem checkDenseM3Batch_mem :
    ∀ (xs : List (List (List Nat) × Nat × List Nat)),
      checkDenseM3Batch xs = true →
      ∀ x ∈ xs, checkDenseTree x.1 (.leaf false x.2.1 x.2.2) = true
  | [], _, _, h => by cases h
  | (faces, p, rows) :: rest, hchk, x, hx => by
      simp only [checkDenseM3Batch, Bool.and_eq_true] at hchk
      cases hx with
      | head => exact hchk.1
      | tail _ hm => exact checkDenseM3Batch_mem rest hchk.2 x hm

/-! ## §10 Term-Mode Hierarchical Assembly Combinators (for multi-leaf trees) -/

theorem checkDenseFace_of_dgc (fs : DenseFaceState) (dgc : DenseGraphCache) (cert : DenseTreeCert)
    (hgc : buildDenseCache fs = some dgc)
    (haux : checkDenseTreeAux fs dgc DenseDynState.empty cert = true) :
    checkDenseFace fs cert = true := by
  unfold checkDenseFace; rw [hgc]; exact haux

theorem checkDenseFace_quad (fs : DenseFaceState) (dgc : DenseGraphCache)
    (v0 v1 v2 v3 : Nat) (k0 k1 k2 k3 k4 : DenseTreeCert)
    (hgc : buildDenseCache fs = some dgc)
    (hn : checkQuadNode fs v0 v1 v2 v3 = true)
    (h0 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 0) k0 = true)
    (h1 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 1) k1 = true)
    (h2 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 2) k2 = true)
    (h3 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 3) k3 = true)
    (h4 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 4) k4 = true) :
    checkDenseFace fs (.quad v0 v1 v2 v3 k0 k1 k2 k3 k4) = true := by
  have he : DenseDynState.empty.isEmpty = true := rfl
  unfold checkDenseFace at h0 h1 h2 h3 h4 ⊢
  rw [hgc]
  simp only [checkDenseTreeAux, he, hn, h0, h1, h2, h3, h4, Bool.and_self]

theorem checkDenseFace_pent (fs : DenseFaceState) (dgc : DenseGraphCache)
    (v0 v1 v2 v3 v4 : Nat) (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCert)
    (hgc : buildDenseCache fs = some dgc)
    (hn : checkPentNode fs v0 v1 v2 v3 v4 = true)
    (h0 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 0) k0 = true)
    (h1 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 1) k1 = true)
    (h2 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 2) k2 = true)
    (h3 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 3) k3 = true)
    (h4 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 4) k4 = true)
    (h5 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 5) k5 = true)
    (h6 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 6) k6 = true)
    (h7 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 7) k7 = true)
    (h8 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 8) k8 = true)
    (h9 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 9) k9 = true)
    (h10 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 10) k10 = true) :
    checkDenseFace fs (.pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) = true := by
  have he : DenseDynState.empty.isEmpty = true := rfl
  unfold checkDenseFace at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  rw [hgc]
  simp only [checkDenseTreeAux, he, hn, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.and_self]

end Kepler.Text.LP.DenseCore.Core
'''
    hdr = E.make_header(
        generator="codegen/lp_densecore/gen_dense_core.py",
        input_sha256=in_sha,
        note="Unified zero-Mathlib pure-Init DenseCore checker (156 fams, PNTree8, autoCloseBounds, 9 split types)",
    )
    src = hdr + body
    sha = E.write_lean_file(out_path, src, max_lines=2000, forbid_heavy_imports=True)
    print(f"Wrote {out_path} ({src.count(chr(10))} lines, sha={sha[:12]})")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=REPO)
    ap.add_argument("--out", type=Path, default=REPO / "lean/Kepler/Text/LP/DenseCore/Checker.lean")
    args = ap.parse_args()
    generate_checker(args.repo, args.out)


if __name__ == "__main__":
    main()
