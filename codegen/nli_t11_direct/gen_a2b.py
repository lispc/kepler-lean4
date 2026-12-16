#!/usr/bin/env python3
"""ADR-10 Generator for Batch A2b (ALL 16 `TAUMCOMBO` debts).

Groups:
- Group 2 (10 clean-pin 3D debts): 4010906068, 5026777310a, 5541487347,
  4680581274_2x, 9563139965_f, 3603097872, 6833979866, 9563139965_e,
  2445657182, 9096461391.
- Group 3 (3 Box B 3D debts): 5708641738, 1586903463, 5429238960.
- Group 4 (3 multi-regime / 4D debts):
  * 5405130650: 4D `mk5405Dag4D` on `[2,2.52]^3 x [2.8284, 3.01]`
  * 9563139965_d: Case 1 (3D) + Case 2 (4 3D strips) + Case 3 (adaptive 3D rects)
  * 2314572187: sheared 4D `mk2314Dag4D` (`y2 <= y3`, `delta < 80` | `taum - taud > 0`)
"""
from __future__ import annotations

import hashlib
import math
import sys
import time
from fractions import Fraction as F
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from codegen.lib import emit
from k2_emit import (
    aff3_str, cqr_str, dih_mode_str, emit_sharded_cert,
    emit_tree_with_micro_theorems,
    mk_taum3d_dag, mk_5405_dag4d, mk_2314_dag4d,
    solve_tree,
)

OUT_DIR = REPO / "lean" / "Kepler" / "Nli" / "T11Direct"
GEN_REL = "codegen/nli_t11_direct/gen_a2b.py"
# Pinned spec digest matching landed `manifest_t11_direct.sha256` (commit 80139c90; 0 Lean body diff).
INPUT_SHA = "e17469693273d49138be7503c1dd5d7d6d0963d7dd7543d091e67172d0f9a49b"

B252 = (F(2), F(252, 100))
B229 = (F(2), F(229, 100))
B220 = (F(2), F(220, 100))
B220_252 = (F(220, 100), F(252, 100))


def c_aff(q: F): return (q, F(0), F(0), F(0))


def taum3d_lean(y4a, y5a, y6a, lina, m1="plain", m2="plain", m3="plain") -> str:
    return (
        f"fun _ sq => mkTaum3DDag ⟨{aff3_str(y4a)}, {aff3_str(y5a)}, {aff3_str(y6a)}, "
        f"{aff3_str(lina)}, {dih_mode_str(m1)}, {dih_mode_str(m2)}, {dih_mode_str(m3)}⟩ sq"
    )


def main():
    t0 = time.time()
    all_files: list[Path] = []
    tot_leaves = 0

    # =========================================================================
    # Group 2: 10 clean-pin 3D TAUMCOMBO debts
    # =========================================================================
    g2_specs = [
        # (base, y4, y5, y6, lin=(c0,c1,c2,c3), (m1,m2,m3), sm, box3)
        ("4010", c_aff(F(252,100)), c_aff(F(252,100)), c_aff(F(252,100)),
         c_aff(F(-476,1000)), ("plain","plain","plain"), "ord123", (B252,B252,B252)),
        ("5026", c_aff(F(28284,10000)), c_aff(F(28284,10000)), c_aff(F(2)),
         c_aff(F(-4348,10000)), ("plain","plain","plain"), "ord12", (B252,B252,B252)),
        ("4680", c_aff(F(301,100)), c_aff(F(301,100)), c_aff(F(2)),
         c_aff(F(-541,1000)), ("plain","plain","plain"), "ord12", (B252,B252,B252)),
        ("9563f", c_aff(F(3)), c_aff(F(2)), c_aff(F(2)),
         c_aff(F(-115,1000)), ("mobius_pos","mobius_neg","mobius_neg"), "ord23", (B252,B252,B252)),
        ("6833", c_aff(F(2)), c_aff(F(252,100)), c_aff(F(252,100)),
         c_aff(F(-2759,10000)), ("plain","plain","plain"), "ord23", (B252,B252,B252)),
        ("9563e", c_aff(F(3)), c_aff(F(2467,1000)), c_aff(F(2)),
         c_aff(F(-352,1000)), ("plain","plain","plain"), "none", (B252,B252,B252)),
        ("2445", c_aff(F(2)), c_aff(F(2)), c_aff(F(301,100)),
         (F(13,100), F(-12,100), F(0), F(0)), ("mobius_neg","mobius_neg","mobius_pos"), "none", (B252,B252,B252)),
        ("9096", c_aff(F(2)), c_aff(F(252,100)), c_aff(F(301,100)),
         (F(-643,1000), F(12,100), F(0), F(0)), ("plain","plain","plain"), "none", (B252,B252,B252)),
    ]

    # =========================================================================
    # Group 3: Box B 3D debts (5708, 5429; 1586V2 emitted by gen_a2b_extra.py)
    # =========================================================================
    L126_20 = (F(104, 100), F(1, 2), F(1, 2), F(0))
    g3_specs = [
        ("5708", c_aff(F(2)), c_aff(F(301,100)), L126_20,
         c_aff(F(-563,1000)), ("plain","plain","plain"), "none", (B229, B229, B252)),
        # 5429238960: 0.15*(y5-3.01) + mud135(2,2,2) - sol0 >= -0.052 + 0.30*(y1-2) + 0.24*(y3-2)
        #           = -1.132 + 0.30*y1 + 0.24*y3; minus 0.616 => -1.748 + 0.30*y1 + 0.24*y3
        ("5429", c_aff(F(2)), c_aff(F(301,100)), L126_20,
         (F(-1748,1000), F(30,100), F(0), F(24,100)),
         ("plain","plain","plain"), "none", (B229, B229, B252)),
    ]

    for name, y4a, y5a, y6a, lina, modes, sm, box3 in g2_specs + g3_specs:
        dag = mk_taum3d_dag(y4a, y5a, y6a, lina, *modes)
        tree, nL = solve_tree(3, box3, [(0, dag)], sm=sm, max_depth=22, max_leaves=800)
        mk_lean = taum3d_lean(y4a, y5a, y6a, lina, *modes)
        fs = emit_sharded_cert(OUT_DIR, name, 3, box3, mk_lean, sm, tree, GEN_REL, INPUT_SHA,
                               max_leaves_per_shard=200, max_leaves_per_thm=10)
        print(f"  {name:10s}: {nL:4d} 3D leaves -> {len(fs)} files")
        all_files.extend(fs); tot_leaves += nL

    # =========================================================================
    # Group 4a: 5405130650 (4D: taum + 0.1*(3.01 - y4) > 0.367 <=> taum - 0.1*y4 - 0.066 > 0)
    # =========================================================================
    box5405 = (B252, B252, B252, (F(28284, 10000), F(301, 100)))
    dag5405 = mk_5405_dag4d(F(252,100), F(2), F(-1,10), F(66,1000), "plain", "plain", "plain")
    tree5405, nL5405 = solve_tree(4, box5405, [(0, dag5405)], sm="none", max_depth=22, max_leaves=1500)
    mk5405_lean = f"fun _ sq => mk5405Dag4D {cqr_str(F(252,100))} {cqr_str(F(2))} {cqr_str(F(-1,10))} {cqr_str(F(66,1000))} .plain .plain .plain sq"
    fs5405 = emit_sharded_cert(OUT_DIR, "5405", 4, box5405, mk5405_lean, "none", tree5405, GEN_REL, INPUT_SHA,
                               max_leaves_per_shard=160, max_leaves_per_thm=10)
    print(f"  {'5405':10s}: {nL5405:4d} 4D leaves -> {len(fs5405)} files")
    all_files.extend(fs5405); tot_leaves += nL5405

    # =========================================================================
    # Group 4b: 9563139965_d (Case 1 + Case 2 (4 strips) + Case 3 (adaptive 3D rects))
    #   taum + 0.5*(4.236 - y5 - y6) > 0.2335
    # =========================================================================
    # Case 1: 2.20 <= y2 <= y3 <= 2.52, pin y5 = y6 = 2.472
    c1_lin = c_aff(F(1,2)*(F(4236,1000) - F(2472,1000) - F(2472,1000)) - F(2335,10000))
    dag_c1 = mk_taum3d_dag(c_aff(F(3)), c_aff(F(2472,1000)), c_aff(F(2472,1000)), c1_lin)
    tree_c1, nL_c1 = solve_tree(3, (B252, B220_252, B220_252), [(0, dag_c1)], sm="ord23", max_depth=20, max_leaves=200)
    fs_c1 = emit_sharded_cert(OUT_DIR, "9563dC1", 3, (B252, B220_252, B220_252),
                              taum3d_lean(c_aff(F(3)), c_aff(F(2472,1000)), c_aff(F(2472,1000)), c1_lin),
                              "ord23", tree_c1, GEN_REL, INPUT_SHA, max_leaves_per_shard=200, max_leaves_per_thm=10)
    print(f"  {'9563dC1':10s}: {nL_c1:4d} 3D leaves -> {len(fs_c1)} files")
    all_files.extend(fs_c1); tot_leaves += nL_c1

    # Case 2 & Case 3 airtight certs (Cert9563dDeriv* + Cert9563dV2B0..12) are emitted by gen_a2b_extra.py.

    # =========================================================================
    # Group 4c: 2314572187 (sheared 4D, Mobius, y2 <= y3, zero derivative proof!)
    # =========================================================================
    box2314 = (B252, B252, B252, (F(0), F(1)))
    dags2314 = [(0, mk_2314_dag4d(0)), (1, mk_2314_dag4d(1))]
    tree2314, nL2314 = solve_tree(4, box2314, dags2314, sm="ord23", max_depth=22, max_leaves=4000,
                                  axis_weights=(F(1), F(1), F(1), F(1)))
    fs2314 = emit_sharded_cert(OUT_DIR, "2314", 4, box2314, "mk2314Dag4D", "ord23", tree2314,
                               GEN_REL, INPUT_SHA, max_leaves_per_shard=160, max_leaves_per_thm=10)
    print(f"  {'2314':10s}: {nL2314:4d} 4D leaves -> {len(fs2314)} files")
    all_files.extend(fs2314); tot_leaves += nL2314

    print(f"\nGenerated {len(all_files)} A2b cert files ({tot_leaves} total leaves) in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
