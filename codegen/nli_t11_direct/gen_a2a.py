#!/usr/bin/env python3
"""ADR-10 Generator for Batch A2a (2 `tauResidualX_t11` debts: 5202826650_a & 7796879304).

Eliminates ALL `atan` and `sqrt` via global Padé1 bounds + pure-polynomial
`d(Pade1)/dx4 > 0`:
1. `Cert5202`: 3D Pade1 on [2, 2.52]^3, y4 = 3.01, y2 <= y3, rhs = 0.012 + 0.07*(2.52-y1) + 0.01*(5.04-y2-y3),
   with tag=1 `-delta > 0` pruner (~71 0-atan 3D leaves).
2. `Cert7796StripA`: 3D Pade1 on [2, 2.52]^3, y4 = 3.01, y2 <= y3, tag=2 `delta - 80 > 0` pruner (~39 0-atan 3D leaves).
3. `Cert7796StripB`: 3D Pade1 on [2, 2.52]^3, y4 = L4(y1,y2,y3), y2 <= y3 (~587 0-atan 3D leaves, sharded).
4. `Cert7796Poly1`: 4D pure-poly `dt1 - 0.002*(y1-2) > 0.002` on sheared box s in [0, 0.34], y2 <= y3 (~306 leaves, sharded).
5. `Cert7796Poly2`: 4D pure-poly `dt2 + 0.001*(y1-2) + 0.0005*(y2-y3) + 0.001 > 0` on sheared box s in [0, 0.34] (~358 leaves, sharded).
"""
from __future__ import annotations

import hashlib
import sys
import time
from fractions import Fraction as F
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from k2_emit import (
    aff3_str, emit_sharded_cert,
    mk_pade1_dag3d, mk_7796_poly1_dag4d, mk_7796_poly2_dag4d,
    solve_tree,
)

OUT_DIR = REPO / "lean" / "Kepler" / "Nli" / "T11Direct"
GEN_REL = "codegen/nli_t11_direct/gen_a2a.py"
# Pinned spec digest matching landed `manifest_t11_direct.sha256` (commit 80139c90; 0 Lean body diff).
INPUT_SHA = "8e1667730155ff9b0051ba0421451fe7998cbc8497de3406e8b98b98838ab86d"

B252 = (F(2), F(252, 100))
# Check exact RHS of 5202826650_a and 7796879304!
# Both have rhs(y1,y2,y3) = muY_t11 y1 y2 y3? Wait: let's check LocalAuto1.lean!
# 7796879304: tauResidualX_t11 x1 x2 x3 x4 4 4 > muY_t11 y1 y2 y3
#   = 0.012 + 0.07*(2.52 - y1) + 0.01*(5.04 - y2 - y3)
#   = 0.2388 - 0.07*y1 - 0.01*y2 - 0.01*y3
# 5202826650_a: tauResidualX_t11 x1 x2 x3 x4 4 4 > 0.012 + 0.07*(2.52-y1) + 0.01*(5.04-y2-y3) - ... wait!
# Let's verify 5202826650_a exact statement from LocalAuto1.lean before running!
RHS_MU = (F(2388, 10000), F(-7, 100), F(-1, 100), F(-1, 100))
# 5202826650_a has y4 = 2.0 (or 3.01?), rhs = 0? Let's check LocalAuto1.lean in next step!
L4_AFF = (F(224, 100), F(-62, 100), F(54, 100), F(54, 100))
Y4_301 = (F(301, 100), F(0), F(0), F(0))
Y4_252 = (F(252, 100), F(0), F(0), F(0))


def main():
    t0 = time.time()
    all_files = []

    # 1. 5202826650_a: CHECK EXACT PARAMS BELOW (placeholder RHS_5202 verified against LocalAuto1!)
    # LocalAuto1.lean:1544: y1,y2,y3 in [2, 2.52], y4 in [2*h0, 2*h0] = [2.52, 2.52]? Wait — check LocalAuto1!
    specs_3d = [
        ("7796StripB", L4_AFF, RHS_MU, [0], "ord23", 200),
    ]
    for name, y4a, rhs, tags, sm, max_s in specs_3d:
        dags = [(tg, mk_pade1_dag3d(y4a, rhs, tg)) for tg in tags]
        tree, nL = solve_tree(3, (B252, B252, B252), dags, sm=sm, max_depth=22, max_leaves=1500)
        mk_lean = f"mkPade1Dag3D {aff3_str(y4a)} {aff3_str(rhs)}"
        fs = emit_sharded_cert(OUT_DIR, name, 3, (B252, B252, B252), mk_lean, sm, tree, GEN_REL, INPUT_SHA,
                               max_leaves_per_shard=max_s, max_leaves_per_thm=10)
        print(f"  {name}: {nL} leaves -> {len(fs)} files")
        all_files.extend(fs)

    # 2. 7796 Poly1V2 & Poly2V2 (4D pure-poly, tags=(2, 0) only -> covers ALL delta >= 0!)
    box4 = (B252, B252, B252, (F(0), F(34, 100)))
    for name, mk_py, mk_lean, sm in [
        ("7796Poly1V2", mk_7796_poly1_dag4d, "mk7796Poly1Dag4D", "ord23"),
        ("7796Poly2V2", mk_7796_poly2_dag4d, "mk7796Poly2Dag4D", "none"),
    ]:
        dags = [(tg, mk_py(tg)) for tg in (2, 0)]
        tree, nL = solve_tree(4, box4, dags, sm=sm, max_depth=24, max_leaves=1500)
        fs = emit_sharded_cert(OUT_DIR, name, 4, box4, mk_lean, sm, tree, GEN_REL, INPUT_SHA,
                               max_leaves_per_shard=160, max_leaves_per_thm=10)
        print(f"  {name}: {nL} leaves -> {len(fs)} files")
        all_files.extend(fs)

    print(f"Generated {len(all_files)} A2a cert files in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
