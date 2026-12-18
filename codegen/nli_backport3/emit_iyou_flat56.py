#!/usr/bin/env python3
"""Zero-Mathlib FlatCore (flat56) Emitter for `bank_TSKAJXYIYOUOBFsharpv2` (`codegen/nli_backport3/emit_iyou_flat56.py`).

Generates:
1. `Kepler/Nli/Backport3/IyouSharpV2Core.lean`: zero-Mathlib `NNode 6` DAG builders for
   all 4 analytic slots (`hS1`, `hS4`, `hS2`, `hSlice` for `hL1` + `hL23`).
2. `Kepler/Nli/Backport3/IyouSharpV2Cert.lean`: zero-Mathlib `FlatCore (flat56)` certificates
   (33 total leaves: 1 + 1 + 4 + 15 + 12) verified by `by decide`.
3. `Kepler/Nli/Backport3/IyouSharpV2Fold.lean`: compact `DagFoldBridge` soundness fold +
   `pos_of_flat56_dagWf` positivity theorems for all 5 certified boxes.
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path


def load_emit_lib(repo_root: Path):
    sys.path.insert(0, str(repo_root))
    from codegen.lib import emit  # type: ignore
    return emit


GENERATOR_ID = "codegen/nli_backport3/emit_iyou_flat56.py"


def qr_lit(q: F) -> str:
    q = F(q)
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


def real_lit(q: F) -> str:
    q = F(q)
    if q.denominator == 1:
        return f"({q.numerator} : ℝ)"
    return f"(({q.numerator} : ℝ) / ({q.denominator} : ℝ))"


def vec6_lit(qs: list[F]) -> str:
    return "vec6 " + " ".join(qr_lit(q) for q in qs)


def box_lit(box: list[tuple[F, F]]) -> str:
    return f"⟨{vec6_lit([a for a, _ in box])}, {vec6_lit([b for _, b in box])}⟩"


def emit_tree_expr(t: dict, indent: str = "  ") -> str:
    k = t["kind"]
    if k == "k2t":
        sq = "[" + ", ".join(qr_lit(F(s)) for s in t["sqrts"]) + "]"
        return f".k2t {t['tags']} {sq}"
    if k == "bisect":
        l_s = emit_tree_expr(t["l"], indent + " ")
        r_s = emit_tree_expr(t["r"], indent + " ")
        return f".bisect {t['dim']} {qr_lit(F(t['cut']))} (\n{indent}{l_s}) (\n{indent}{r_s})"
    raise ValueError(f"Unknown tree kind {k}")


def emit_nodes_lean(fn_name: str, nodes: list[list], sqrt_indices: list[int]) -> str:
    n_sq = len(sqrt_indices)
    sq_map = {node_idx: k for k, node_idx in enumerate(sqrt_indices)}
    lines = []
    if n_sq == 0:
        lines.append(f"noncomputable def {fn_name} (_tags : Nat) (_sqrts : List QR) : List (NNode 6) := [")
    else:
        params = [f"s{k}_{j}" for k in range(n_sq) for j in range(4)]
        lines.append(f"noncomputable def {fn_name} (_tags : Nat) : List QR → List (NNode 6)")
        lines.append(f"  | [{', '.join(params)}] => [")
    for idx, nd in enumerate(nodes):
        op, a, b, qstr = nd
        comma = "," if idx + 1 < len(nodes) else ""
        if op == 0:
            s = f"mkc {qr_lit(F(qstr))}"
        elif op == 1:
            s = f"mk1 {a}"
        elif op in (2, 3, 4):
            s = f"mk2 {op} {a} {b}"
        elif op == 5:
            s = f"mk2 5 {a} 0"
        elif op == 6:
            k = sq_map[idx]
            s = f"mks {a} s{k}_0 s{k}_1 s{k}_2 s{k}_3"
        elif op == 7:
            s = f"mk7 {a}"
        elif op == 11:
            s = f"mk2 11 {a} 0"
        else:
            raise ValueError(f"Unsupported op {op}")
        lines.append(f"    {s}{comma}")
    if n_sq == 0:
        lines.append("  ]")
    else:
        lines.append("  ]")
        lines.append("  | _ => []")
    return "\n".join(lines)


LIT7_REAL = {
    0: "(Real.pi / 2)",
    1: "(Real.pi / 4)",
    2: "Real.pi",
    3: "sol0",
    4: "const1",
    5: "((25 / 13 : ℝ) * const1)",
    6: "(Real.sqrt 8)",
}


def other_list_patterns(k: int) -> str:
    """Explicit exhaustive patterns for all list lengths ≠ k (so `simp` reduces `match`)."""
    pats = ["[]"] + ["[" + ", ".join(["_"] * j) + "]" for j in range(1, k)]
    pats.append(" :: ".join(["_"] * (k + 2)))
    return " | ".join(pats)


def emit_fold_section(slot: str, nodes: list[list], sqrt_indices: list[int], target_tail: str) -> str:
    """Emit O(N) `wf_mk_<slot>` and `eval_mk_<slot>` theorems using `DagFoldBridge`."""
    n = len(nodes)
    n_sq = len(sqrt_indices)
    other_pat = other_list_patterns(4 * n_sq) if n_sq > 0 else "_"
    lines = []
    # 1. wf lemma (3 lines!)
    lines.append(f"theorem wf_mk_{slot} (tags : Nat) (sqrts : List OxI.QR) (hne : mk_{slot} tags sqrts ≠ []) :")
    lines.append(f"    dagWf (mk_{slot} tags sqrts) 0 = true := by")
    if n_sq > 0:
        params = [f"s{k}_{j}" for k in range(n_sq) for j in range(4)]
        lines.append(f"  match sqrts with")
        lines.append(f"  | [{', '.join(params)}] => rfl")
        lines.append(f"  | {other_pat} => simp [mk_{slot}] at hne\n")
    else:
        lines.append(f"  rfl\n")

    # 2. eval_mk_<slot> stepping `FoldI (evalNodeR x)` once into `v0..v{n-1}` and equating `v{n-1} = target_<slot> x`
    lines.append(f"theorem eval_mk_{slot} (x : Fin 6 → ℝ) (tags : Nat) (sqrts : List OxI.QR)")
    lines.append(f"    (hne : mk_{slot} tags sqrts ≠ []) :")
    lines.append(f"    evalDagTop x (mk_{slot} tags sqrts) = some (target_{slot} x) := by")
    if n_sq > 0:
        params = [f"s{k}_{j}" for k in range(n_sq) for j in range(4)]
        lines.append(f"  match sqrts with")
        lines.append(f"  | [{', '.join(params)}] =>")
        pad = "    "
    else:
        pad = "  "
    lines.append(f"{pad}unfold evalDagTop")
    # Cleanest: build v0..v{n-1} as local lets, prove `hmain : FoldI (evalNodeR x) (mk_...) [] = some (v{n-1} :: ...)`, then rw [hmain]
    for i, (op, a, b, qstr) in enumerate(nodes):
        if op == 0:
            rhs = real_lit(F(qstr))
        elif op == 1:
            rhs = f"x {a}"
        elif op == 2:
            rhs = f"v{a} + v{b}"
        elif op == 3:
            rhs = f"v{a} - v{b}"
        elif op == 4:
            rhs = f"v{a} * v{b}"
        elif op == 5:
            rhs = f"(v{a})⁻¹"
        elif op == 6:
            rhs = f"Real.sqrt v{a}"
        elif op == 7:
            rhs = LIT7_REAL[a]
        elif op == 11:
            rhs = f"Real.arctan v{a}"
        else:
            raise ValueError(op)
        lines.append(f"{pad}let v{i} : ℝ := {rhs}")
    lines.append(f"{pad}have hfold : FoldI (evalNodeR x) (mk_{slot} tags "
                 + (f"[{', '.join(params)}]" if n_sq > 0 else "sqrts")
                 + f") [] = some [{', '.join(f'v{k}' for k in range(n - 1, -1, -1))}] := by")
    lines.append(f"{pad}  unfold mk_{slot}")
    for i, (op, a, b, qstr) in enumerate(nodes):
        if op == 0:
            lines.append(f"{pad}  refine foldR_step (v := v{i}) (by simp only [evalNodeR, mkc, tQR, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]; norm_num [v{i}]) ?_")
        else:
            lines.append(f"{pad}  refine foldR_step (v := v{i}) rfl ?_")
    lines.append(f"{pad}  rfl")
    lines.append(f"{pad}rw [hfold]")
    lines.append(f"{pad}simp only [Option.bind_some, List.head?_cons, Option.some.injEq]")
    for tl in target_tail.splitlines():
        lines.append(f"{pad}{tl}")
    if n_sq > 0:
        lines.append(f"  | {other_pat} => simp [mk_{slot}] at hne")
    lines.append("")
    return "\n".join(lines)


TARGETS_LEAN = """/-! ## Clean Mathematical Target Definitions -/

noncomputable def c1_iyou : ℝ :=
  2 * (sol0 * Real.sqrt 8) * ((4 * Real.pi - 20 * sol0)⁻¹ * Real.pi⁻¹)

noncomputable def c2_iyou : ℝ :=
  (2 / 3 : ℝ) * ((6 * sol0 - Real.pi) * Real.sqrt 8) * ((4 * Real.pi - 20 * sol0)⁻¹ * Real.pi⁻¹)

noncomputable def target_hS1 (x : Fin 6 → ℝ) : ℝ :=
  let y1 := x 0; let y4 := x 3; let x1 := y1 * y1; let x4 := y4 * y4
  let m16x1 := 16 - x1
  let l4 := (63 / 13 : ℝ) - (25 / 13 : ℝ) * y4
  let dv := (1 / 12 : ℝ) * (y4 * (m16x1 * (16 - 2 * x1 - x4)))
  let ds := 4 * (y1 * y4) + 4 * m16x1 - 32 * y4
  let ddh := 2 * (l4 * m16x1) - 16 * y4
  c1_iyou * ds - c2_iyou * ddh - dv

noncomputable def target_hS4 (x : Fin 6 → ℝ) : ℝ :=
  let y1 := Real.sqrt 8; let y4 := x 3; let x4 := y4 * y4
  let m16x4 := 16 - x4
  let sq := Real.sqrt (8 - x4)
  let l4 := (63 / 13 : ℝ) - (25 / 13 : ℝ) * y4
  let dv := (1 / 12 : ℝ) * (y1 * (m16x4 * (8 - 2 * x4)))
  let ds := 4 * (y1 * y4) + 4 * m16x4 - 32 * y1
  let ddh := l4 * (2 * (y1 * y4)) - 16 * y1
  dv - c1_iyou * ds + c2_iyou * ddh - c2_iyou * (50 / 13 : ℝ) * (m16x4 * sq)

noncomputable def target_hSlice (x : Fin 6 → ℝ) : ℝ :=
  let y1 := x 0; let y4 := x 3; let x1 := y1 * y1; let x4 := y4 * y4
  let m16x1 := 16 - x1; let m16x4 := 16 - x4
  let sq_arg := m16x1 - x4; let sq := Real.sqrt sq_arg
  let vol := (1 / 12 : ℝ) * (y1 * y4 * sq)
  let v1 := (sq_arg - x4) * (2 * (y4 * sq) + m16x1)⁻¹
  let dih1 := Real.pi / 2 - 2 * Real.arctan v1
  let v4 := (sq_arg - x1) * (2 * (y1 * sq) + m16x4)⁻¹
  let dih4 := Real.pi / 2 - 2 * Real.arctan v4
  let sq14 := Real.sqrt (m16x1 * m16x4)
  let v2 := y1 * y4 * (4 * sq + sq14)⁻¹
  let dih2 := Real.pi / 2 - 2 * Real.arctan v2
  let s := 2 * dih1 + 2 * dih4 + 8 * dih2 - 4 * Real.pi
  let l4 := (63 / 13 : ℝ) - (25 / 13 : ℝ) * y4
  let dh := l4 * dih4 + 4 * dih2
  vol - c1_iyou * s + c2_iyou * dh

noncomputable def dX1_iyou (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  a4 * (a2 - 2 * a1 + a3 + a5 - a4 + a6) + a2 * a5 + a3 * a6 - a3 * a5 - a2 * a6

noncomputable def dX4_iyou (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
  a1 * (a2 - a1 + a3 + a5 - 2 * a4 + a6) + a2 * a5 + a3 * a6 - a2 * a3 - a5 * a6

noncomputable def target_hS2 (x : Fin 6 → ℝ) : ℝ :=
  let y1 := x 0; let y2 := x 1; let y3 := x 2; let y4 := x 3; let y5 := x 4; let y6 := x 5
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let delX := deltaX x1 x2 x3 x4 x5 x6
  let sqD := Real.sqrt delX
  let iu126 := (upsX x1 x2 x6)⁻¹
  let iu234 := (upsX x2 x3 x4)⁻¹
  let t1 := -2 * (y1 * y2 * (dX1_iyou x3 x1 x2 x6 x4 x5 * iu126))
  let d4p := dX4_iyou x2 x3 x1 x5 x6 x4
  let d1p := dX1_iyou x2 x3 x1 x5 x6 x4
  let linp := x3 - 2 * x2 + x1 + x6 - 2 * x5 + x4
  let num2 := d4p * delX + x2 * (d4p * d1p) - 2 * (x2 * (delX * linp))
  let t2 := 2 * (num2 * (iu234 * iu126))
  let t3 := -2 * (y3 * y2 * (dX1_iyou x1 x3 x2 x4 x6 x5 * iu234))
  let t4 := -2 * (y4 * y2 * (dX4_iyou x3 x4 x5 x6 x1 x2 * iu234))
  let t5 := 2 * (y5 * y2)
  let t6 := -2 * (y6 * y2 * (dX4_iyou x1 x6 x5 x4 x3 x2 * iu126))
  let lm := fun yi => (63 / 13 : ℝ) - (25 / 13 : ℝ) * yi
  let two_c1 := 2 * c1_iyou
  let comb := two_c1 * t1
    + (two_c1 - c2_iyou * lm y2) * t2
    + (two_c1 - c2_iyou * lm y3) * t3
    + (two_c1 - c2_iyou * lm y4) * t4
    + (two_c1 - c2_iyou * lm y5) * t5
    + (two_c1 - c2_iyou * lm y6) * t6
  let dv := (1 / 12 : ℝ) * (y2 * dX1_iyou x2 x1 x3 x5 x4 x6)
  dv - comb - c2_iyou * ((25 / 13 : ℝ) * (Real.pi / 2)) * sqD
"""


TAILS = {
    "hS1": "rfl",
    "hS4": "rfl",
    "hSlice": "rfl",
    "hS2": """have hc1 : v14 = c1_iyou := rfl
have hc2 : v22 = c2_iyou := rfl
have hdel : v70 = deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by
  dsimp only [v70, v69, v68, v67, v66, v65, v64, v63, v62, v61, v60, v59, v58, v57, v56, v55, v54,
    v53, v52, v51, v50, v49, v48, v47, v46, v45, v44, v43, v42, v41, v40, v39, v38, v37, v36,
    v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24]
  unfold deltaX; ring
have hsq : v71 = Real.sqrt (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) :=
  congrArg Real.sqrt hdel
have hu1 : v84 = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
  dsimp only [v84, v83, v82, v81, v80, v79, v78, v77, v76, v75, v74, v73, v72, v35, v31, v30, v29, v25, v24]
  unfold upsX; ring
have hiu1 : v85 = (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹ := congrArg Inv.inv hu1
have hu2 : v98 = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by
  dsimp only [v98, v97, v96, v95, v94, v93, v92, v91, v90, v89, v88, v87, v86, v33, v32, v31, v27, v26, v25]
  unfold upsX; ring
have hiu2 : v99 = (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹ := congrArg Inv.inv hu2
have ht1 : v120 = -2 * (x 0 * x 1 * (dX1_iyou (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) * (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)) := by
  dsimp only [v120, v119, v118, v117, v116, v115, v114, v113, v112, v111, v110, v109, v108, v107,
    v106, v105, v104, v103, v102, v101, v100, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24]
  rw [hiu1]; unfold dX1_iyou; ring
have ht2 : v174 = 2 * ((dX4_iyou (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) * deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) + x 1 * x 1 * (dX4_iyou (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) * dX1_iyou (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) - 2 * (x 1 * x 1 * (deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) * (x 2 * x 2 - 2 * (x 1 * x 1) + x 0 * x 0 + x 5 * x 5 - 2 * (x 4 * x 4) + x 3 * x 3)))) * ((upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹ * (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)) := by
  have hd4p : v136 = dX4_iyou (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) := by
    dsimp only [v136, v135, v134, v133, v132, v131, v130, v129, v128, v127, v126, v125, v124, v123,
      v122, v121, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24]
    unfold dX4_iyou; ring
  have hd1p : v152 = dX1_iyou (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) := by
    dsimp only [v152, v151, v150, v149, v148, v147, v146, v145, v144, v143, v142, v141, v140, v139,
      v138, v137, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24]
    unfold dX1_iyou; ring
  dsimp only [v174, v173, v172, v171, v170, v169, v168, v167, v166, v165, v164, v163, v162, v161,
    v160, v159, v158, v157, v156, v155, v154, v153, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24]
  rw [hd4p, hd1p, hdel, hiu1, hiu2]
have ht3 : v195 = -2 * (x 2 * x 1 * (dX1_iyou (x 0 * x 0) (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) (x 5 * x 5) (x 4 * x 4) * (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹)) := by
  dsimp only [v195, v194, v193, v192, v191, v190, v189, v188, v187, v186, v185, v184, v183, v182,
    v181, v180, v179, v178, v177, v176, v175, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24]
  rw [hiu2]; unfold dX1_iyou; ring
have ht4 : v216 = -2 * (x 3 * x 1 * (dX4_iyou (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) * (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹)) := by
  dsimp only [v216, v215, v214, v213, v212, v211, v210, v209, v208, v207, v206, v205, v204, v203,
    v202, v201, v200, v199, v198, v197, v196, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24]
  rw [hiu2]; unfold dX4_iyou; ring
have ht5 : v219 = 2 * (x 4 * x 1) := rfl
have ht6 : v240 = -2 * (x 5 * x 1 * (dX4_iyou (x 0 * x 0) (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) * (upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))⁻¹)) := by
  dsimp only [v240, v239, v238, v237, v236, v235, v234, v233, v232, v231, v230, v229, v228, v227,
    v226, v225, v224, v223, v222, v221, v220, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24]
  rw [hiu1]; unfold dX4_iyou; ring
have hdv : v302 = (1 / 12 : ℝ) * (x 1 * dX1_iyou (x 1 * x 1) (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) (x 3 * x 3) (x 5 * x 5)) := by
  dsimp only [v302, v301, v300, v299, v298, v297, v296, v295, v294, v293, v292, v291, v290, v289,
    v288, v287, v286, v285, v284, v35, v34, v33, v32, v31, v30, v29, v28, v27, v26, v25, v24]
  unfold dX1_iyou; ring
unfold target_hS2
dsimp only [v308, v307, v306, v305, v304, v303, v283, v282, v281, v280, v279, v278, v277, v276,
  v275, v274, v273, v272, v271, v270, v269, v268, v267, v266, v265, v264, v263, v262, v261, v260,
  v259, v258, v257, v256, v255, v254, v253, v252, v251, v250, v249, v248, v247, v246, v245, v244,
  v243, v242, v241, v29, v28, v27, v26, v25, v24, v23]
rw [hc1, hc2, hsq, ht1, ht2, ht3, ht4, ht5, ht6, hdv]""",
}


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit IyouSharpV2 FlatCore (flat56) Core + Cert + Fold Lean modules.")
    ap.add_argument("--repo-root", type=Path, required=True)
    ap.add_argument("--seed-json", type=Path, default=Path(__file__).resolve().parent / "seeds/iyou_flat56_seeds.json")
    ap.add_argument("--out-dir", type=Path, required=True)
    args = ap.parse_args()

    emit = load_emit_lib(args.repo_root)
    seed_sha = emit.sha256_file(args.seed_json)
    data = json.loads(args.seed_json.read_text(encoding="utf-8"))

    args.out_dir.mkdir(parents=True, exist_ok=True)
    header = emit.make_header(
        GENERATOR_ID,
        seed_sha,
        note="Zero-Mathlib FlatCore (flat56) DAGs & 33-leaf certs for bank_TSKAJXYIYOUOBFsharpv2",
    )

    # 1. IyouSharpV2Core.lean
    core_parts = [
        header,
        "import Kepler.Nli.Engines.LpCompact.FlatCore\n",
        "namespace Kepler.Nli.Backport3.IyouSharpV2Core\n",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6 mk2 mkc mks mk7)",
        "open Kepler.Nli.Engines.LpCompact\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000\n",
        "def mk1 (k : Nat) : NNode 6 := mk2 1 k 0\n",
    ]
    for slot in ("hS1", "hS4", "hS2", "hSlice"):
        info = data["dags"][slot]
        core_parts.append(emit_nodes_lean(f"mk_{slot}", info["nodes"], info["sqrt_indices"]))
        core_parts.append("")
    core_parts.append("end Kepler.Nli.Backport3.IyouSharpV2Core\n")
    core_src = "\n".join(core_parts)
    emit.write_lean_file(
        args.out_dir / "IyouSharpV2Core.lean",
        core_src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=True,
    )
    print(f"Emitted IyouSharpV2Core.lean ({len(core_src.splitlines())} lines)")

    # 2. IyouSharpV2Cert.lean
    cert_parts = [
        header,
        "import Kepler.Nli.Backport3.IyouSharpV2Core\n",
        "namespace Kepler.Nli.Backport3.IyouSharpV2Cert\n",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)",
        "open Kepler.Nli.Engines.LpCompact",
        "open Kepler.Nli.Backport3.IyouSharpV2Core\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 8000000\n",
    ]
    for cname, cinfo in data["certs"].items():
        dag_fn = f"mk_{cinfo['dag']}"
        box = [(F(a), F(b)) for a, b in cinfo["box"]]
        cert_parts.append(f"noncomputable def box_{cname} : CBox6 := {box_lit(box)}")
        cert_parts.append(f"noncomputable def tree_{cname} : LpTreeL2Plus :=\n  {emit_tree_expr(cinfo['tree'])}")
        cert_parts.append(
            f"theorem cert_{cname} : checkLpTreeFlat56 [{dag_fn}] none [] box_{cname} tree_{cname} = true := by decide +kernel\n"
        )
    cert_parts.append("end Kepler.Nli.Backport3.IyouSharpV2Cert\n")
    cert_src = "\n".join(cert_parts)
    emit.write_lean_file(
        args.out_dir / "IyouSharpV2Cert.lean",
        cert_src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=True,
    )
    print(f"Emitted IyouSharpV2Cert.lean ({len(cert_src.splitlines())} lines)")

    # 3. IyouSharpV2Fold.lean (single compact file via DagFoldBridge!)
    fold_parts = [
        header,
        "import Kepler.Nli.Backport3.IyouSharpV2Cert",
        "import Kepler.Nli.Backport3.DagFoldBridge\n",
        "namespace Kepler.Nli.Backport3.IyouSharpV2Fold\n",
        "open Kepler.Text",
        "open Kepler.Nli.Engines.OxCompact (CBox6 tBox FoldI mkc)",
        "open Kepler.Nli.Engines.LpCompact",
        "open Kepler.OxIslandBridge (tQR)",
        "open Kepler.Nli.Backport3.DagFoldBridge",
        "open Kepler.Nli.Backport3.IyouSharpV2Core",
        "open Kepler.Nli.Backport3.IyouSharpV2Cert\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000\n",
        TARGETS_LEAN,
    ]
    for slot in ("hS1", "hS4", "hSlice", "hS2"):
        info = data["dags"][slot]
        fold_parts.append(emit_fold_section(slot, info["nodes"], info["sqrt_indices"], TAILS[slot]))
    for cname, cinfo in data["certs"].items():
        dname = cinfo["dag"]
        fold_parts.append(
            f"theorem pos_{cname} (x : Fin 6 → ℝ) (hx : (tBox box_{cname}).mem x) : 0 < target_{dname} x :=\n"
            f"  pos_of_flat56_dagWf mk_{dname} target_{dname} box_{cname} [] tree_{cname}\n"
            f"    wf_mk_{dname} (fun tags sqrts hne y _ => eval_mk_{dname} y tags sqrts hne)\n"
            f"    cert_{cname} x hx (fun _ h => by cases h)\n"
        )
    fold_parts.append("end Kepler.Nli.Backport3.IyouSharpV2Fold\n")
    fold_src = "\n".join(fold_parts)
    emit.write_lean_file(
        args.out_dir / "IyouSharpV2Fold.lean",
        fold_src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=False,
    )
    print(f"Emitted IyouSharpV2Fold.lean ({len(fold_src.splitlines())} lines)")


if __name__ == "__main__":
    main()
