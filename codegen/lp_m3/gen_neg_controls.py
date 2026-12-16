#!/usr/bin/env python3
"""Generate comprehensive zero-Mathlib negative control probes for M3CheckCore:

1. `NegControls.lean` (MUST compile rc=0): proves kernel `checkM3Record ... = false`
   via `decide +kernel` for 6 distinct attack vectors on real pilot P0:
   - neg_bad_prec: precision out of range (`p = 2` and `p = 8`)
   - neg_corrupted_row: perturbed multiplier breaks dual nonnegativity / `G < 12D`
   - neg_out_of_range_idx: dart index >= `nDarts` (`idx = 200`)
   - neg_ineq106_tri_face: `ineq106` applied to a 3-face dart (`faceLen = 3`, violates `3 < faceLen`!)
   - neg_dup_dart_graph: graph with duplicated face (violates `checkNodupDarts`)
   - neg_bad_graph_id_faces: missing/swapped face table (wrong graph!)
   - neg_unknown_fam: family code `100` (out of 0..99)
   - neg_bad_batch: batch containing 1 good record (`P0`) + 1 corrupted record -> `checkM3Batch = false`

2. `NegCtlMustFail.lean` (MUST fail compile rc != 0): attempts to prove
   `checkM3Record badRec = true := by decide +kernel` -> kernel rejects!
"""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

import os

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LANE = Path(os.environ.get("LP_M3_WORK_DIR", str(HERE)))
sys.path.insert(0, str(REPO / "codegen" / "lib"))
sys.path.insert(0, str(HERE))

import emit as E  # noqa: E402
import gen_m3_batch as GB  # noqa: E402


def main() -> None:
    p0 = GB.extract_record("easy_4.dat", 58, 0, allow_m2=False)
    # Find a 3-face dart index in P0 for neg_ineq106_tri_face
    tri_dart_idx = None
    cur_idx = 0
    for f in p0["faces"]:
        if len(f) == 3:
            tri_dart_idx = cur_idx
            break
        cur_idx += len(f)
    assert tri_dart_idx is not None, "P0 has no 3-face!"

    ineq106_code = GB.FAM_CODE["ineq106"]
    # Pack single bad rows:
    # (a) ineq106 at tri_dart_idx with mult=1
    mw_106, chunks_106 = GB.pack_m3_chunks([(ineq106_code, tri_dart_idx, 1)])
    # (b) out-of-range dart index 200
    mw_oor, chunks_oor = GB.pack_m3_chunks([(GB.FAM_CODE["azim_hi"], 200, 1)])
    # (c) unknown family code 100
    mw_unk, chunks_unk = GB.pack_m3_chunks([(100, 0, 1)])

    # (d) corrupted P0: drop chunk 0 (breaks dual nonnegativity c_v < 0)
    # (e) corrupted P0: inflate mult of row 0 by 2^19 (breaks G < 12*D)
    c0_cnt, c0_word = p0["chunks"][0]
    inflated_word = c0_word ^ (1 << (15 + p0["mw"] - 1))  # flip MSB of mult of row 0

    in_hash = hashlib.sha256(b"neg-controls-p0-v3").hexdigest()
    header = E.make_header(
        "hlp-h3-s2-m3batch-w1/gen/gen_neg_controls.py",
        in_hash,
        "Zero-Mathlib kernel negative control probes (all 9 attacks MUST evaluate to false)",
    )
    L = [header.rstrip()]
    L += [
        "import Kepler.Text.LP.M3.M3CheckCore",
        "import Kepler.Text.LP.M3.Pilots.P0Core",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "",
        "namespace Kepler.Text.LP.M3.Pilots.NegControls",
        "",
        "open Kepler.Text.LP.M3.Core",
        "open Kepler.Text.LP.M3.Pilots.P0Core",
        "",
        "/-- Attack 1a: precision below range (`p = 2`). -/",
        "noncomputable def recBadPrecLow : M3Record := { rec with p := 2 }",
        "theorem neg_bad_prec_low : checkM3Record recBadPrecLow = false := by decide +kernel",
        "",
        "/-- Attack 1b: precision above range (`p = 8`). -/",
        "noncomputable def recBadPrecHigh : M3Record := { rec with p := 8 }",
        "theorem neg_bad_prec_high : checkM3Record recBadPrecHigh = false := by decide +kernel",
        "",
        "/-- Attack 2a: corrupted rows (dropped chunk 0 -> negative dual residual). -/",
        "noncomputable def recCorruptedRow : M3Record :=",
        "  { rec with chunks := rec.chunks.tail }",
        "theorem neg_corrupted_row : checkM3Record recCorruptedRow = false := by decide +kernel",
        "",
        "/-- Attack 2b: inflated multiplier in chunk 0 (exceeds `G < 12*D` bound). -/",
        "noncomputable def recBadBoundG : M3Record :=",
        f"  {{ rec with chunks := ({c0_cnt}, 0x{inflated_word:x}) :: rec.chunks.tail }}",
        "theorem neg_bad_bound_G : checkM3Record recBadBoundG = false := by decide +kernel",
        "",
        "/-- Attack 3: out-of-range dart index (`idx = 200 >= nDarts = 54`). -/",
        "noncomputable def recOutOfRangeIdx : M3Record :=",
        f"  {{ rec with chunks := ({chunks_oor[0][0]}, 0x{chunks_oor[0][1]:x}) :: rec.chunks }}",
        "theorem neg_out_of_range_idx : checkM3Record recOutOfRangeIdx = false := by decide +kernel",
        "",
        f"/-- Attack 4: `ineq106` applied to a 3-face dart (`idx = {tri_dart_idx}`, `faceLen = 3`, violates `3 < faceLen`). -/",
        "noncomputable def recBad106 : M3Record :=",
        f"  {{ rec with chunks := ({chunks_106[0][0]}, 0x{chunks_106[0][1]:x}) :: rec.chunks }}",
        "theorem neg_ineq106_tri_face : checkM3Record recBad106 = false := by decide +kernel",
        "",
        "/-- Attack 5: duplicated face in `faces` (violates `checkNodupDarts`). -/",
        "noncomputable def recDupDart : M3Record :=",
        "  { rec with faces := rec.faces.head! :: rec.faces }",
        "theorem neg_dup_dart_graph : checkM3Record recDupDart = false := by decide +kernel",
        "",
        "/-- Attack 6: wrong graph / missing face (wrong graph id / face table mismatch). -/",
        "noncomputable def recWrongGraph : M3Record :=",
        "  { rec with faces := rec.faces.tail }",
        "theorem neg_wrong_graph : checkM3Record recWrongGraph = false := by decide +kernel",
        "",
        "/-- Attack 7: unknown family code (`famCode = 100`). -/",
        "noncomputable def recUnknownFam : M3Record :=",
        f"  {{ rec with chunks := ({chunks_unk[0][0]}, 0x{chunks_unk[0][1]:x}) :: rec.chunks }}",
        "theorem neg_unknown_fam : checkM3Record recUnknownFam = false := by decide +kernel",
        "",
        "/-- Attack 8: batch with 1 valid + 1 corrupted record -> `checkM3Batch = false`. -/",
        "theorem neg_bad_batch : checkM3Batch [rec, recCorruptedRow] = false := by decide +kernel",
        "",
        "#print axioms neg_bad_prec_low",
        "#print axioms neg_corrupted_row",
        "#print axioms neg_ineq106_tri_face",
        "#print axioms neg_wrong_graph",
        "#print axioms neg_bad_batch",
        "",
        "end Kepler.Text.LP.M3.Pilots.NegControls",
    ]
    out1 = LANE / "src/Kepler/Text/LP/M3/Pilots/NegControls.lean"
    E.write_lean_file(out1, "\n".join(L) + "\n", max_lines=500, require_header=True, forbid_heavy_imports=True)
    print(f"Wrote {out1}")

    # Compile-fail negative control
    header2 = E.make_header(
        "hlp-h3-s2-m3batch-w1/gen/gen_neg_controls.py",
        in_hash,
        "Compile-fail negative control: MUST fail kernel typecheck (rc != 0)",
    )
    L2 = [header2.rstrip()]
    L2 += [
        "import Kepler.Text.LP.M3.Pilots.NegControls",
        "set_option maxRecDepth 1000000",
        "open Kepler.Text.LP.M3.Core Kepler.Text.LP.M3.Pilots.NegControls",
        "theorem must_fail_corrupted : checkM3Record recCorruptedRow = true := by decide +kernel",
    ]
    out2 = LANE / "src/Kepler/Text/LP/M3/Pilots/NegCtlMustFail.lean"
    E.write_lean_file(out2, "\n".join(L2) + "\n", max_lines=100, require_header=True, forbid_heavy_imports=True)
    print(f"Wrote {out2}")


if __name__ == "__main__":
    main()
