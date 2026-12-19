#!/usr/bin/env python3
"""ADR-10 Generator for airtight extra A2b certs:
1. `Cert3603D4*` (399 4D leaves, Mobius, ord23 — avoids false y4 monotonicity)
2. `Cert5541D4*` (394 4D leaves, plain, ord23 via swap13 — avoids false y6 monotonicity)
3. `Cert6833B`   (93 4D leaves, Case B y5 in [2.90, 3.01] — pairs with Cert6833 Case A)
4. `Cert9563dDeriv*` (9 zero-atan 5D K2DerivDag certs proving exact M_lo <= d(taum)/dy5 <= M_hi)
5. `Cert9563dC2V2*` & `Cert9563dC3V2*` (100% airtight interior-point 3D certs for 9563139965_d)
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from codegen.lib import emit
import k2_emit as E

OUT_DIR = REPO / "lean" / "Kepler" / "Nli" / "T11Direct"
GEN_REL = "codegen/nli_t11_direct/gen_a2b_extra.py"
# Pinned spec digest matching landed `manifest_t11_direct.sha256` (commit 80139c90; 0 Lean body diff).
INPUT_SHA = "80a17e60bacfebb59009fdea1e8c278e1f38c70e6be7671046389bfdcc093ff0"

B252 = (F(2), F(252, 100))
B220 = (F(2), F(220, 100))
B220_252 = (F(220, 100), F(252, 100))
B226 = (F(2), F(226, 100))
B226_252 = (F(226, 100), F(252, 100))
B206 = (F(2), F(206, 100))
B206_226 = (F(206, 100), F(226, 100))
B204 = (F(2), F(204, 100))
B204_220 = (F(204, 100), F(220, 100))
R56 = (F(2), F(2472, 1000))
R224 = (F(2), F(224, 100))
R224_2472 = (F(224, 100), F(2472, 1000))


def c_aff(q: F): return (q, F(0), F(0), F(0))


def taum3d_lean(y4a, y5a, y6a, lina, m1="plain", m2="plain", m3="plain") -> str:
    return (
        f"fun _ sq => mkTaum3DDag ⟨{E.aff3_str(y4a)}, {E.aff3_str(y5a)}, {E.aff3_str(y6a)}, "
        f"{E.aff3_str(lina)}, {E.dih_mode_str(m1)}, {E.dih_mode_str(m2)}, {E.dih_mode_str(m3)}⟩ sq"
    )


def mk_9563d_deriv_dag5d(twoM: F, upper: bool):
    nodes = [E._var(0), E._var(1), E._var(2), E._var(3), E._var(4),
             E._mul(0,0), E._mul(1,1), E._mul(2,2), E._cst(F(9)), E._mul(3,3), E._mul(4,4)]
    nodes += E.push_delta(11, 5, 6, 7, 8, 9, 10)
    nodes.append(E._sqrt(45))
    def push_xrr(ya, yb, xc):
        o = len(nodes)
        nodes.extend([
            E._sub(ya, yb), E._mul(o+0, o+0), E._sub(xc, o+1), E._cst(F(4)), E._mul(o+3, o+2),
            E._mul(ya, yb), E._inv(o+5), E._mul(o+4, o+6),
        ])
        return o + 7
    iU4 = push_xrr(1, 2, 8)
    iU5 = push_xrr(0, 2, 9)
    iU6 = push_xrr(0, 1, 10)
    assert iU4 == 54 and iU5 == 62 and iU6 == 70
    nodes.extend(E.push_rho(71, 0))
    nodes.extend(E.push_rho(77, 1))
    nodes.extend(E.push_rho(83, 2))
    assert len(nodes) == 89
    nodes.extend([
        E._cst(F(16)), E._sub(89, 62), E._mul(62, 90), E._mul(91, 82),
        E._add(70, 54), E._sub(93, 89), E._mul(62, 94), E._mul(95, 76),
        E._cst(F(8)), E._sub(70, 97), E._mul(62, 98),
        E._sub(70, 54), E._mul(97, 100), E._sub(99, 101),
        E._sub(88, 76), E._mul(102, 103),
        E._add(92, 96), E._add(105, 104), E._cst(F(4)), E._mul(107, 106),
        E._mul(1, 3), E._mul(108, 109),
        E._cst(twoM), E._mul(111, 91), E._mul(112, 46),
        E._sub(113, 110) if upper else E._sub(110, 113),
    ])
    assert len(nodes) == 115
    return nodes


def emit_deriv_cert(name: str, box5, twoM: F, upper: bool, max_leaves_per_thm: int = 8) -> tuple[list[Path], int]:
    dag = mk_9563d_deriv_dag5d(twoM, upper)
    tree, nL = E.solve_tree(5, box5, [(0, dag)], sm="none", max_depth=20, max_leaves=500)
    up_s = "true" if upper else "false"
    mk_lean = f"fun _ sq => Kepler.Nli.T11Direct.K2DerivDag.mk9563dDerivDag5D {E.cqr_str(twoM)} {up_s} sq"
    mod_name = f"Cert9563dDeriv{name}"
    hdr = emit.make_header(GEN_REL, INPUT_SHA, note=f"Zero-Mathlib 5D K2DerivDag cert for 9563d {name}")
    lo_s = E.format_box_fn(5, [b[0] for b in box5])
    hi_s = E.format_box_fn(5, [b[1] for b in box5])
    body = E.emit_tree_with_micro_theorems(
        5, box5, tree, mk_lean, ".none", "rootLo", "rootHi", "tree", "cert_ok",
        prefix="m", max_leaves_per_thm=max_leaves_per_thm,
    )
    src = (
        hdr
        + "import Kepler.Nli.T11Direct.K2DerivDag\n\n"
        + "set_option autoImplicit false\n"
        + "set_option maxRecDepth 200000\n"
        + "set_option maxHeartbeats 8000000\n\n"
        + f"namespace Kepler.Nli.T11Direct.{mod_name}\n"
        + "open Kepler.Nli.T11Direct.K2Core\n\n"
        + f"def rootLo : Fin 5 → CQR := {lo_s}\n"
        + f"def rootHi : Fin 5 → CQR := {hi_s}\n\n"
        + body + "\n"
        + f"end Kepler.Nli.T11Direct.{mod_name}\n"
    )
    p = OUT_DIR / f"{mod_name}.lean"
    emit.write_lean_file(p, src, max_lines=2000, forbid_heavy_imports=True)
    return [p], nL


def main():
    t0 = time.time()
    all_files: list[Path] = []
    tot_L = 0

    # 1. Cert3603D4 (4D Mobius, ord23: taum + 0.1*y4 - 0.411 > 0 on [2,2.52]^3 x [2.8284, 3.01])
    box3603 = (B252, B252, B252, (F(28284, 10000), F(301, 100)))
    dag3603 = E.mk_5405_dag4d(F(2), F(2), F(1, 10), F(411, 1000), "mobius_pos", "mobius_neg", "mobius_neg")
    tree3603, nL3603 = E.solve_tree(4, box3603, [(0, dag3603)], sm="ord23", max_depth=22, max_leaves=1000)
    mk3603 = f"fun _ sq => mk5405Dag4D {E.cqr_str(F(2))} {E.cqr_str(F(2))} {E.cqr_str(F(1,10))} {E.cqr_str(F(411,1000))} .mobiusPos .mobiusNeg .mobiusNeg sq"
    fs = E.emit_sharded_cert(OUT_DIR, "3603D4", 4, box3603, mk3603, "ord23", tree3603, GEN_REL, INPUT_SHA,
                             max_leaves_per_shard=160, max_leaves_per_thm=10)
    print(f"  3603D4    : {nL3603:4d} 4D leaves -> {len(fs)} files")
    all_files.extend(fs); tot_L += nL3603

    # 2. Cert5541D4 (4D plain, ord23 via swap13: taum(y3,y2,y1,y6,2,2) - 0.103 > 0 on [2,2.52]^3 x [2.52, 2.8285])
    box5541 = (B252, B252, B252, (F(252, 100), F(28285, 10000)))
    dag5541 = E.mk_5405_dag4d(F(2), F(2), F(0), F(103, 1000), "plain", "plain", "plain")
    tree5541, nL5541 = E.solve_tree(
        4, box5541, [(0, dag5541)], sm="ord23", max_depth=30, max_leaves=1000,
        peel_fracs=(F(1, 8), F(1, 4), F(3, 8), F(1, 2), F(5, 8), F(3, 4), F(7, 8)),
        min_peel=F(3, 8), use_contrib=True,
    )
    mk5541 = f"fun _ sq => mk5405Dag4D {E.cqr_str(F(2))} {E.cqr_str(F(2))} {E.cqr_str(F(0))} {E.cqr_str(F(103,1000))} .plain .plain .plain sq"
    fs = E.emit_sharded_cert(OUT_DIR, "5541D4", 4, box5541, mk5541, "ord23", tree5541, GEN_REL, INPUT_SHA,
                             max_leaves_per_shard=160, max_leaves_per_thm=10)
    print(f"  5541D4    : {nL5541:4d} 4D leaves -> {len(fs)} files")
    all_files.extend(fs); tot_L += nL5541

    # 3. Cert6833B (4D plain, none via swap12: taum(y2,y1,y3,y5,2,2.52) - 0.2759 > 0 on [2,2.52]^3 x [2.90, 3.01])
    box6833B = (B252, B252, B252, (F(290, 100), F(301, 100)))
    dag6833B = E.mk_5405_dag4d(F(2), F(252, 100), F(0), F(2759, 10000), "plain", "plain", "plain")
    tree6833B, nL6833B = E.solve_tree(4, box6833B, [(0, dag6833B)], sm="none", max_depth=22, max_leaves=500)
    mk6833B = f"fun _ sq => mk5405Dag4D {E.cqr_str(F(2))} {E.cqr_str(F(252,100))} {E.cqr_str(F(0))} {E.cqr_str(F(2759,10000))} .plain .plain .plain sq"
    fs = E.emit_sharded_cert(OUT_DIR, "6833B", 4, box6833B, mk6833B, "none", tree6833B, GEN_REL, INPUT_SHA,
                             max_leaves_per_shard=160, max_leaves_per_thm=10)
    print(f"  6833B     : {nL6833B:4d} 4D leaves -> {len(fs)} files")
    all_files.extend(fs); tot_L += nL6833B

    # 3b. Cert1586V2 (23 3D leaves: airtight pin y5->3.237 via boxB_taum_sub_lin_anti_y5, y6->L126_20)
    B229 = (F(2), F(229, 100))
    L126_20 = (F(104, 100), F(1, 2), F(1, 2), F(0))
    lin1586 = (F(-4000072, 1000000), F(8033, 10000), F(0), F(8033, 10000))
    dag1586 = E.mk_taum3d_dag(c_aff(F(2)), c_aff(F(3237, 1000)), L126_20, lin1586)
    tree1586, nL1586 = E.solve_tree(3, (B229, B229, B229), [(0, dag1586)], sm="none", max_depth=20, max_leaves=200)
    mk1586 = taum3d_lean(c_aff(F(2)), c_aff(F(3237, 1000)), L126_20, lin1586)
    fs = E.emit_sharded_cert(OUT_DIR, "1586V2", 3, (B229, B229, B229), mk1586, "none", tree1586, GEN_REL, INPUT_SHA,
                             max_leaves_per_shard=200, max_leaves_per_thm=10)
    print(f"  1586V2    : {nL1586:4d} 3D leaves -> {len(fs)} files")
    all_files.extend(fs); tot_L += nL1586

    # 4. 9563d 9 exact 5D K2DerivDag certificates!
    deriv_specs = [
        ("C1Hi",     (B252, B220_252, B220_252, R56, R56), F(1),      True),
        ("C2y5Hi",   (B252, B220, B220_252, R56, R56),     F(53, 50), True),
        ("C2y6Hi",   (B252, B220_252, B220, R56, R56),     F(29, 25), True),
        ("C2y6Lo",   (B252, B220_252, B220, R56, R56),     F(1, 2),   False),
        ("C3aLo",    (B206, B204, B204, R224, R224),       F(1),      False),
        ("C3bHi",    (B226_252, B220, B220, R56, R56),     F(33, 25), True),
        ("C3bLo",    (B226_252, B220, B220, R56, R56),     F(1, 2),   False),
        ("C3cHi",    (B226, B220, B220, R56, R56),         F(31, 25), True),
        ("C3cLo",    (B226, B220, B220, R56, R56),         F(16, 25), False),
    ]
    d_tot = 0
    for nm, box5, twoM, up in deriv_specs:
        fs, nL = emit_deriv_cert(nm, box5, twoM, up, max_leaves_per_thm=8)
        all_files.extend(fs); d_tot += nL; tot_L += nL
        print(f"  Deriv{nm:7s}: {nL:3d} 5D leaves -> 1 file")
    print(f"  [9563dDeriv subtotal: {d_tot} 5D leaves across 9 files]")

    # 5. Airtight 9563d C2V2 & C3V2 rects (matching the EXACT derivative bounds above!)
    # Helper to solve adaptive (y5, y6) rects on a given 3D box (box1, box2, box3)
    def solve_c_rects(sub_id, box3, sm, y5r, y6r, na5, nb5, pen5_c, na6, nb6, pen6_c, cap_hi=200):
        rects = []
        stack = [(y5r[0], y5r[1], y6r[0], y6r[1], 0)]
        while stack:
            a5, b5, a6, b6, d = stack.pop()
            p5 = (na5 * a5 + nb5 * b5) / (na5 + nb5)
            p6 = (na6 * a6 + nb6 * b6) / (na6 + nb6)
            modes = ("mobius_pos", "mobius_neg", "mobius_neg") if (p5 <= F(224, 100) and p6 <= F(224, 100)) else ("plain", "plain", "plain")
            pen = pen5_c * (b5 - a5) + pen6_c * (b6 - a6)
            lin = c_aff(F(1, 2) * (F(4236, 1000) - p5 - p6) - F(2335, 10000) - pen)
            dag = E.mk_taum3d_dag(c_aff(F(3)), c_aff(p5), c_aff(p6), lin, *modes)
            cap = 55 if d < 4 else cap_hi
            try:
                tree, nL = E.solve_tree(3, box3, [(0, dag)], sm=sm, max_depth=20, max_leaves=cap)
                rects.append((sub_id, box3, sm, a5, b5, a6, b6, p5, p6, pen5_c, pen6_c, lin, modes, tree, nL))
            except RuntimeError:
                if d >= 7:
                    raise RuntimeError(f"{sub_id} fail at {a5,b5,a6,b6}")
                if (b5 - a5) * max(pen5_c, F(1, 100)) >= (b6 - a6) * max(pen6_c, F(1, 100)):
                    m = (a5 + b5) / 2
                    stack.append((m, b5, a6, b6, d + 1)); stack.append((a5, m, a6, b6, d + 1))
                else:
                    m = (a6 + b6) / 2
                    stack.append((a5, b5, m, b6, d + 1)); stack.append((a5, b5, a6, m, d + 1))
        return rects

    all_rects = []
    # C2: y1[2,2.52], y2[2,2.20], y3[2.20,2.52], sm=none; d5 <= 0.53 (p5=b5, pen5=0.03), d6 in [0.25, 0.58] (p6=(a6+3*b6)/4, pen6=1/16)
    r_c2 = solve_c_rects("C2", (B252, B220, B220_252), "none", R56, R56, 0, 1, F(3, 100), 1, 3, F(1, 16))
    print(f"  9563d C2V2 : {len(r_c2):2d} rects, {sum(r[14] for r in r_c2):4d} 3D leaves")
    all_rects.extend(r_c2)

    # C3a: y1[2,2.06], y2<=y3[2,2.04], y5,y6[2,2.24]: d5,d6 >= 0.50 -> p5=p6=2, pen=0!
    dag3a = E.mk_taum3d_dag(c_aff(F(3)), c_aff(F(2)), c_aff(F(2)), c_aff(F(-1155, 10000)),
                            "mobius_pos", "mobius_neg", "mobius_neg")
    t3a, nL3a = E.solve_tree(3, (B206, B204, B204), [(0, dag3a)], sm="ord23", max_depth=20, max_leaves=100)
    all_rects.append(("C3a", (B206, B204, B204), "ord23", F(2), F(224,100), F(2), F(224,100),
                      F(2), F(2), F(0), F(0), c_aff(F(-1155, 10000)),
                      ("mobius_pos", "mobius_neg", "mobius_neg"), t3a, nL3a))
    print(f"  9563d C3a  :  1 rect , {nL3a:4d} 3D leaves")

    # C3b: y1[2.26,2.52], y2<=y3[2,2.20], d5,d6 in [0.25, 0.66] -> p=(2a+3b)/5, pen=1/10!
    r_c3b = solve_c_rects("C3b", (B226_252, B220, B220), "ord23", R56, R56, 2, 3, F(1, 10), 2, 3, F(1, 10))
    print(f"  9563d C3b  : {len(r_c3b):2d} rects, {sum(r[14] for r in r_c3b):4d} 3D leaves")
    all_rects.extend(r_c3b)

    # C3c1..C3c4: y1[2,2.26], d5,d6 in [0.32, 0.62] -> p=(2a+3b)/5, pen=9/125=0.072!
    r_c3c1 = solve_c_rects("C3c1", (B206_226, B220, B220), "ord23", R56, R56, 2, 3, F(9, 125), 2, 3, F(9, 125))
    r_c3c2 = solve_c_rects("C3c2", (B206, B220, B204_220), "ord23", R56, R56, 2, 3, F(9, 125), 2, 3, F(9, 125))
    r_c3c3 = solve_c_rects("C3c3", (B206, B204, B204), "ord23", R224_2472, R56, 2, 3, F(9, 125), 2, 3, F(9, 125))
    r_c3c4 = solve_c_rects("C3c4", (B206, B204, B204), "ord23", R224, R224_2472, 2, 3, F(9, 125), 2, 3, F(9, 125))
    for lbl, rr in [("C3c1", r_c3c1), ("C3c2", r_c3c2), ("C3c3", r_c3c3), ("C3c4", r_c3c4)]:
        print(f"  9563d {lbl:4s} : {len(rr):2d} rects, {sum(r[14] for r in rr):4d} 3D leaves")
        all_rects.extend(rr)

    # Pack all_rects into batch files Cert9563dV2B0..Bk (<= 180 leaves/file, <= 10 leaves/micro-thm)!
    batches = []; cur = []; curL = 0
    for r in all_rects:
        if cur and curL + r[14] > 180:
            batches.append(cur); cur = []; curL = 0
        cur.append(r); curL += r[14]
    if cur:
        batches.append(cur)

    hdr_v2 = emit.make_header(GEN_REL, INPUT_SHA, note="Zero-Mathlib airtight K2 certs for 9563139965_d C2+C3")
    meta = []
    ridx = 0
    for bidx, batch in enumerate(batches):
        smod = f"Cert9563dV2B{bidx}"
        blines = [
            hdr_v2,
            "import Kepler.Nli.T11Direct.K2Core\n",
            "set_option autoImplicit false",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 8000000\n",
            f"namespace Kepler.Nli.T11Direct.{smod}",
            "open Kepler.Nli.T11Direct.K2Core\n",
        ]
        for (sub_id, box3, sm, a5, b5, a6, b6, p5, p6, pen5_c, pen6_c, lin, modes, tree, nL) in batch:
            lo_s = E.format_box_fn(3, [b[0] for b in box3])
            hi_s = E.format_box_fn(3, [b[1] for b in box3])
            mk_lean = taum3d_lean(c_aff(F(3)), c_aff(p5), c_aff(p6), lin, *modes)
            blines.append(f"def lo_{ridx} : Fin 3 → CQR := {lo_s}")
            blines.append(f"def hi_{ridx} : Fin 3 → CQR := {hi_s}")
            blines.append(E.emit_tree_with_micro_theorems(
                3, box3, tree, mk_lean, E.sym_mode_str(sm),
                f"lo_{ridx}", f"hi_{ridx}", f"tree_{ridx}", f"rect_{ridx}_ok",
                prefix=f"r{ridx}", max_leaves_per_thm=10,
            ))
            meta.append({
                "idx": ridx, "mod": smod, "sub": sub_id, "sm": sm,
                "box3": [[[b[0].numerator, b[0].denominator], [b[1].numerator, b[1].denominator]] for b in box3],
                "a5": [a5.numerator, a5.denominator], "b5": [b5.numerator, b5.denominator],
                "a6": [a6.numerator, a6.denominator], "b6": [b6.numerator, b6.denominator],
                "p5": [p5.numerator, p5.denominator], "p6": [p6.numerator, p6.denominator],
                "pen5": [pen5_c.numerator, pen5_c.denominator], "pen6": [pen6_c.numerator, pen6_c.denominator],
                "lin0": [lin[0].numerator, lin[0].denominator], "modes": list(modes),
            })
            ridx += 1
            tot_L += nL
        blines.append(f"end Kepler.Nli.T11Direct.{smod}\n")
        p = OUT_DIR / f"{smod}.lean"
        emit.write_lean_file(p, "\n".join(blines), max_lines=2000, forbid_heavy_imports=True)
        all_files.append(p)

    meta_path = Path(__file__).resolve().parent / "c2_c3_v2_meta.json"
    meta_path.write_text(json.dumps(meta, indent=2))
    print(f"Generated {len(all_files)} extra airtight files ({tot_L} total leaves, {len(batches)} V2 batch files, {len(meta)} rects) in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
