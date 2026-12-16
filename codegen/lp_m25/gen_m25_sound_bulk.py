#!/usr/bin/env python3
"""Generate:
1. `M25CheckSoundM3A.lean` & `M25CheckSoundM3B.lean`: general-E row alignment
   theorems for all 100 `M3Fam` families (taking `mSatRX P (modelOfReal ...)`
   instead of `ModelSatR2 g true P`).
2. `M25CheckSoundM2d3.lean`: general-E versions of the 35 M2.5 `dart3` theorems
   from `LpModelSatXM2d3.lean` (dropping the unused `hE : ctx.E = ESTD ctx.V`).
"""
from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

import os

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LANE = Path(os.environ.get("LP_M25_WORK_DIR", str(HERE)))
sys.path.insert(0, str(REPO / "codegen" / "lib"))
import emit as E  # noqa: E402

D3_FAMS = [
    "ineq3","ineq12","ineq17","ineq20","ineq21","ineq30","ineq31","ineq35","ineq44",
    "ineq49","ineq52","ineq53","ineq97","ineq98","ineq99","ineq100","ineq101","ineq102","ineq103",
    "ineq6","ineq7","ineq38","ineq39","ineq82","ineq83","ineq84","ineq85","ineq86","ineq88",
    "ineq93","ineq94","ineq95","ineq96","ineq75","ineq76",
]
assert len(D3_FAMS) == 35


def gen_m3_align(part: str) -> None:
    src_path = LANE / f"src/Kepler/Text/LP/M3/M3CheckSoundRows{part}.lean"
    raw = src_path.read_text()
    sha_in = hashlib.sha256(raw.encode()).hexdigest()

    # Strip original header lines
    lines = raw.splitlines()
    while lines and lines[0].startswith("-- "):
        lines.pop(0)
    txt = "\n".join(lines) + "\n"

    txt = txt.replace(
        "namespace Kepler.Text.LP.M3.Sound",
        "namespace Kepler.Text.LP.M25.Fleet.Sound\n\nopen Kepler.Text.LP.M3.Sound\nopen Kepler.Text.LP.GeoCore.RealEmit (modelOfReal rowValidOfReal)",
    )
    txt = txt.replace("Core.oppDart", "Kepler.Text.LP.M3.Core.oppDart")
    txt = txt.replace(
        "end Kepler.Text.LP.M3.Sound",
        "end Kepler.Text.LP.M25.Fleet.Sound",
    )
    txt = txt.replace(
        "theorem m3Row_sound_",
        "theorem m3Row_align_",
    )
    # Replace `(hM : ModelSatR2 g true P) (i : Nat)` -> `(i : Nat) (hreal : ...)`
    # Wait: keep parameter order identical by replacing `(hM : ModelSatR2 g true P)` with `(hreal : ...)`?
    # `i` comes AFTER `hM`, so put `(i : Nat)` BEFORE `(hreal : ...)`!
    # Look at exact 4-line header of each theorem:
    # theorem m3Row_align_<fam> (g : GraphData) (gc : GraphCache) (hcv : CacheValid g gc)
    #     (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (P : LpPointX) (hpos : NonnegX P)
    #     (hM : ModelSatR2 g true P) (i : Nat)
    pat_hdr = re.compile(
        r"(theorem m3Row_align_([A-Za-z0-9_]+) \(g : GraphData\) \(gc : GraphCache\) \(hcv : CacheValid g gc\)\n"
        r"    \(p : Nat\) \(hp : 3 ≤ p ∧ p ≤ 7\) \(P : LpPointX\) \(hpos : NonnegX P\)\n)"
        r"    \(hM : ModelSatR2 g true P\) \(i : Nat\)"
    )
    txt, n1 = pat_hdr.subn(
        r"\1    (i : Nat) (hreal : mSatRX P (modelOfReal g (toFamX .\2) i))",
        txt,
    )
    assert n1 == 50, f"Expected 50 theorem headers in part {part}, got {n1}"

    # Replace `have hsat := rowSatXR_of_m3Fam ...` (preserving indentation)
    pat_sat = re.compile(
        r"^( +)have hsat := rowSatXR_of_m3Fam hp hpos hM \.([A-Za-z0-9_]+) hmem[^\n]*",
        re.M,
    )
    def repl_sat(m):
        ind, fam = m.group(1), m.group(2)
        return (
            f"{ind}have hsat : rowSatXR P (TermB.litRowB p (toFamX .{fam}) g i) := by\n"
            f"{ind}  rw [TermB.litRowB_spec p (toFamX .{fam}) g i hp.1 hp.2]\n"
            f"{ind}  exact Kepler.Text.LP.GeoCore.RealEmit.rowValidOfReal g p hp (toFamX .{fam}) i P hpos hreal"
        )
    txt, n2 = pat_sat.subn(repl_sat, txt)
    assert n2 == 50, f"Expected 50 hsat replacements in part {part}, got {n2}"
    txt = txt.replace("have hmem :", "have _hmem :")

    out_path = LANE / f"src/Kepler/Text/LP/M25/Fleet/M25CheckSoundM3{part}.lean"
    hdr = E.make_header(
        generator="hlp-h2b-m25-close-w1/gen/gen_m25_sound_bulk.py",
        input_sha256=sha_in,
        note=f"General-E M3 row alignment proofs ({part}: 50 M3 families)",
    )
    src = hdr + txt
    sha = E.write_lean_file(out_path, src, max_lines=2000)
    print(f"Wrote {out_path} ({src.count(chr(10))} lines, sha={sha[:12]})")


def gen_m2d3() -> None:
    src_path = REPO / "lean/Kepler/Text/LP/GeoCore/LpModelSatXM2d3.lean"
    raw = src_path.read_text()
    sha_in = hashlib.sha256(raw.encode()).hexdigest()

    # Extract each theorem block for the 35 D3_FAMS
    blocks = {}
    matches = list(re.finditer(r"^theorem mSatRX_(ineq\d+)_guarded\b", raw, re.M))
    for idx, m in enumerate(matches):
        nm = m.group(1)
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else raw.find("\nend Kepler.Text.LP.GeoCore.ModelX.M2D3")
        if nm in D3_FAMS:
            blk = raw[start:end].strip()
            blk = "\n".join(l for l in blk.splitlines() if not l.startswith("#print axioms"))
            blk = blk.replace(f"theorem mSatRX_{nm}_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)",
                              f"theorem mSatRX_{nm}_gen (ctx : LpGeoCtx)")
            assert "(hE : ctx.E = ESTD ctx.V)" not in blk
            blocks[nm] = blk

    assert len(blocks) == 35, f"Found {len(blocks)} / 35 d3 blocks"

    body = '''import Kepler.Text.LP.GeoCore.LpModelSatXd3

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.M25.Fleet.M2D3Gen

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX Kepler.Text.LP.GeoCore.ModelX.D3

private theorem lpIneq_of_id (hlpineq : Kepler.Assembly.LpIneqs) (id : String)
    (hid : id ∈ Kepler.Assembly.idsLpIneqs) :
    Kepler.Assembly.lpIneqProp id :=
  hlpineq id hid

''' + "\n\n".join(blocks[nm] for nm in D3_FAMS) + "\n\nend Kepler.Text.LP.M25.Fleet.M2D3Gen\n"

    out_path = LANE / "src/Kepler/Text/LP/M25/Fleet/M25CheckSoundM2d3.lean"
    hdr = E.make_header(
        generator="hlp-h2b-m25-close-w1/gen/gen_m25_sound_bulk.py",
        input_sha256=sha_in,
        note="General-E dart3 nonlinear row supplies (35 M2.5 families, no hE hypothesis)",
    )
    src = hdr + body
    sha = E.write_lean_file(out_path, src, max_lines=2000)
    print(f"Wrote {out_path} ({src.count(chr(10))} lines, sha={sha[:12]})")


if __name__ == "__main__":
    gen_m3_align("A")
    gen_m3_align("B")
    gen_m2d3()
