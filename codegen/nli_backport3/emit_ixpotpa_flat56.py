#!/usr/bin/env python3
"""Zero-Mathlib FlatCore (flat56) Emitter for `bank_IXPOTPA` (`codegen/nli_backport3/emit_ixpotpa_flat56.py`).

Generates:
1. `Kepler/Nli/Backport3/IxpotpaFlat56Core.lean`: zero-Mathlib `NNode 6` DAGs
   (`mk_eta`, `mk_g3_m1 cTgt`, `mk_g3_m0 cTgt`).
2. `Kepler/Nli/Backport3/IxpotpaFlat56Cert.lean`: zero-Mathlib `FlatCore (flat56)` certificates
   for all 4 3D zones (`m1_z0`, `m1_z1`, `m0_z0`, `m0_z1`: 174 `g3` + 58 `eta` + 16 `symPrune`)
   verified by `by decide`.
3. `Kepler/Nli/Backport3/IxpotpaFlat56Fold.lean`: compact `DagFoldBridge` soundness fold +
   `disj2_of_flat56_dagWf` zone theorems.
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


GENERATOR_ID = "codegen/nli_backport3/emit_ixpotpa_flat56.py"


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
    if k == "disj":
        return f".disj {t['dagIdx']} ({emit_tree_expr(t['leaf'], indent)})"
    if k == "symPrune":
        return f".symPrune {t['a']} {t['b']}"
    if k == "bisect":
        l_s = emit_tree_expr(t["l"], indent + " ")
        r_s = emit_tree_expr(t["r"], indent + " ")
        return f".bisect {t['dim']} {qr_lit(F(t['cut']))} (\n{indent}{l_s}) (\n{indent}{r_s})"
    raise ValueError(f"Unknown tree kind {k}")


def emit_nodes_lean(fn_name: str, nodes: list[list], sqrt_indices: list[int], param_ctgt: bool = False) -> str:
    n_sq = len(sqrt_indices)
    sq_map = {node_idx: k for k, node_idx in enumerate(sqrt_indices)}
    lines = []
    ctgt_arg = "(cTgt : QR) " if param_ctgt else ""
    if n_sq == 0:
        lines.append(f"noncomputable def {fn_name} {ctgt_arg}(_tags : Nat) (_sqrts : List QR) : List (NNode 6) := [")
    else:
        params = [f"s{k}_{j}" for k in range(n_sq) for j in range(4)]
        lines.append(f"noncomputable def {fn_name} {ctgt_arg}(_tags : Nat) : List QR → List (NNode 6)")
        lines.append(f"  | [{', '.join(params)}] => [")
    n = len(nodes)
    for idx, nd in enumerate(nodes):
        op, a, b, qstr = nd
        comma = "," if idx + 1 < n else ""
        if param_ctgt and idx == n - 2:
            s = "mkc cTgt"
        elif op == 0:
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
    pats = ["[]"] + ["[" + ", ".join(["_"] * j) + "]" for j in range(1, k)]
    pats.append(" :: ".join(["_"] * (k + 2)))
    return " | ".join(pats)


def emit_fold_dag(name: str, nodes: list[list], sqrt_indices: list[int], target_expr: str, param_ctgt: bool = False) -> str:
    n = len(nodes)
    n_sq = len(sqrt_indices)
    other_pat = other_list_patterns(4 * n_sq) if n_sq > 0 else "_"
    ctgt_decl = "(cTgt : OxI.QR) " if param_ctgt else ""
    ctgt_call = " cTgt" if param_ctgt else ""
    lines = []
    # 1. wf
    lines.append(f"theorem wf_{name} {ctgt_decl}(tags : Nat) (sqrts : List OxI.QR) (hne : {name}{ctgt_call} tags sqrts ≠ []) :")
    lines.append(f"    dagWf ({name}{ctgt_call} tags sqrts) 0 = true := by")
    if n_sq > 0:
        params = [f"s{k}_{j}" for k in range(n_sq) for j in range(4)]
        lines.append(f"  match sqrts with")
        lines.append(f"  | [{', '.join(params)}] => rfl")
        lines.append(f"  | {other_pat} => simp [{name}] at hne\n")
    else:
        lines.append("  rfl\n")

    # 2. eval
    lines.append(f"theorem eval_{name} {ctgt_decl}(x : Fin 6 → ℝ) (tags : Nat) (sqrts : List OxI.QR)")
    lines.append(f"    (hne : {name}{ctgt_call} tags sqrts ≠ []) :")
    lines.append(f"    evalDagTop x ({name}{ctgt_call} tags sqrts) = some ({target_expr}) := by")
    if n_sq > 0:
        params = [f"s{k}_{j}" for k in range(n_sq) for j in range(4)]
        lines.append(f"  match sqrts with")
        lines.append(f"  | [{', '.join(params)}] =>")
        pad = "    "
    else:
        pad = "  "
    lines.append(f"{pad}unfold evalDagTop")
    for i, (op, a, b, qstr) in enumerate(nodes):
        if param_ctgt and i == n - 2:
            rhs = "((tQR cTgt).toQ : ℝ)"
        elif op == 0:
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
    sq_call = f"[{', '.join(params)}]" if n_sq > 0 else "sqrts"
    lines.append(
        f"{pad}have hfold : FoldI (evalNodeR x) ({name}{ctgt_call} tags {sq_call}) [] = "
        f"some [{', '.join(f'v{k}' for k in range(n - 1, -1, -1))}] := by"
    )
    lines.append(f"{pad}  unfold {name}")
    for i, (op, a, b, qstr) in enumerate(nodes):
        if param_ctgt and i == n - 2:
            lines.append(f"{pad}  refine foldR_step (v := v{i}) rfl ?_")
        elif op == 0:
            lines.append(
                f"{pad}  refine foldR_step (v := v{i}) "
                f"(by simp only [evalNodeR, mkc, tQR, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]; norm_num [v{i}]) ?_"
            )
        else:
            lines.append(f"{pad}  refine foldR_step (v := v{i}) rfl ?_")
    lines.append(f"{pad}  rfl")
    lines.append(f"{pad}rw [hfold]")
    lines.append(f"{pad}simp only [Option.bind_some, List.head?_cons, Option.some.injEq]")
    lines.append(f"{pad}rfl")
    if n_sq > 0:
        lines.append(f"  | {other_pat} => simp [{name}] at hne")
    lines.append("")
    return "\n".join(lines)


TARGETS_LEAN = """/-! ## Clean Mathematical Target Definitions -/

noncomputable def ixEtaTarget (x : Fin 6 → ℝ) : ℝ :=
  let x1 := x 0 * x 0; let y := x 1 * x 1; let z := x 2 * x 2
  let ups := 2 * (x1 * y + x1 * z + y * z) - (x1 * x1 + y * y + z * z)
  2500 * (x1 * y * z) - 4489 * ups

noncomputable def ixG3Core (m1 : Bool) (x : Fin 6 → ℝ) : ℝ :=
  let pi := Real.pi; let s0 := sol0; let s8 := Real.sqrt 8
  let tau := 4 * pi - 20 * s0
  let inv_tau := tau⁻¹; let inv_pi := pi⁻¹
  let m1v := s0 * s8 * inv_tau
  let m2v := (1 / 12 : ℝ) * ((6 * s0 - pi) * s8) * inv_tau
  let c1 := 2 * m1v * inv_pi
  let c2 := 8 * m2v * inv_pi
  let y1 := x 0; let a := x 1; let b := x 2
  let xv := y1 * y1; let yv := a * a; let zv := b * b
  let ups := 2 * (xv * yv + xv * zv + yv * zv) - (xv * xv + yv * yv + zv * zv)
  let D := 2 * ups - xv * yv * zv
  let s := Real.sqrt D
  let yzx := yv + zv - xv
  let zxy := zv + xv - yv
  let xyz := xv + yv - zv
  let two_s := 2 * s
  let p1 := y1 * yzx; let p2 := a * zxy; let p3 := b * xyz
  let dxp := Real.arctan ((two_s - p1) * (two_s + p1)⁻¹)
  let dyp := Real.arctan ((two_s - p2) * (two_s + p2)⁻¹)
  let dzp := Real.arctan ((two_s - p3) * (two_s + p3)⁻¹)
  let numAlx := yv * zv - 4 * yzx
  let s8s := s8 * s
  let alxp := Real.arctan ((numAlx - s8s) * (numAlx + s8s)⁻¹)
  let invS8s := s8⁻¹ * s⁻¹
  let aly := Real.arctan ((xv * zv - 4 * zxy) * invS8s)
  let alz := Real.arctan ((xv * yv - 4 * xyz) * invS8s)
  let vol := (1 / 12 : ℝ) * s
  let shiftC := (-1 / 2 : ℝ) * m1v - (1 / 500 : ℝ) * pi
  let solPart := shiftC - c1 * (2 * (dxp + dyp + dzp) + (alxp + aly + alz))
  let lfa := (63 / 13 : ℝ) - (25 / 13 : ℝ) * a
  let lfb := (63 / 13 : ℝ) - (25 / 13 : ℝ) * b
  let lf1 := (63 / 13 : ℝ) - (25 / 13 : ℝ) * y1
  let lfAll := if m1 then lf1 * dxp + (lfa * dyp + lfb * dzp) else lfa * dyp + lfb * dzp
  let lfSum := if m1 then lf1 + (lfa + lfb) else lfa + lfb
  let lfPart := c2 * lfAll + 2 * m2v * lfSum
  vol + solPart + lfPart - (1 / 125 : ℝ) * dxp
"""


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit Ixpotpa FlatCore (flat56) Core + Cert + Fold Lean modules.")
    ap.add_argument("--repo-root", type=Path, required=True)
    ap.add_argument("--seed-json", type=Path, default=Path(__file__).resolve().parent / "seeds/ixpotpa_flat56_seeds.json")
    ap.add_argument("--out-dir", type=Path, required=True)
    args = ap.parse_args()

    emit = load_emit_lib(args.repo_root)
    seed_sha = emit.sha256_file(args.seed_json)
    data = json.loads(args.seed_json.read_text(encoding="utf-8"))

    args.out_dir.mkdir(parents=True, exist_ok=True)
    header = emit.make_header(
        GENERATOR_ID,
        seed_sha,
        note="Zero-Mathlib FlatCore (flat56) 3D DAGs & 232-leaf certs for bank_IXPOTPA",
    )

    eta_info = data["dags"]["eta"]
    m1_info = data["dags"]["g3_m1_z0"]
    m0_info = data["dags"]["g3_m0_z0"]

    # 1. IxpotpaFlat56Core.lean
    core_parts = [
        header,
        "import Kepler.Nli.Engines.LpCompact.FlatCore\n",
        "namespace Kepler.Nli.Backport3.IxpotpaFlat56Core\n",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6 mk2 mkc mks mk7)",
        "open Kepler.Nli.Engines.LpCompact\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000\n",
        "def mk1 (k : Nat) : NNode 6 := mk2 1 k 0\n",
        emit_nodes_lean("mk_eta", eta_info["nodes"], eta_info["sqrt_indices"], param_ctgt=False),
        "",
        emit_nodes_lean("mk_g3_m1", m1_info["nodes"], m1_info["sqrt_indices"], param_ctgt=True),
        "",
        emit_nodes_lean("mk_g3_m0", m0_info["nodes"], m0_info["sqrt_indices"], param_ctgt=True),
        "\nend Kepler.Nli.Backport3.IxpotpaFlat56Core\n",
    ]
    core_src = "\n".join(core_parts)
    emit.write_lean_file(
        args.out_dir / "IxpotpaFlat56Core.lean",
        core_src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=True,
    )
    print(f"Emitted IxpotpaFlat56Core.lean ({len(core_src.splitlines())} lines)")

    # 2. IxpotpaFlat56Cert.lean (micro-batched `decide +kernel`, <= 6 leaves/batch -> < 1.5 GiB RSS)
    def count_eval_leaves(t: dict) -> int:
        k = t["kind"]
        if k == "bisect":
            return count_eval_leaves(t["l"]) + count_eval_leaves(t["r"])
        if k == "symPrune":
            return 0
        return 1

    cert_parts = [
        header,
        "import Kepler.Nli.Backport3.IxpotpaFlat56Core\n",
        "namespace Kepler.Nli.Backport3.IxpotpaFlat56Cert\n",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6 boxSplitLeft boxSplitRight)",
        "open Kepler.Nli.Engines.LpCompact",
        "open Kepler.Nli.Backport3.IxpotpaFlat56Core\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 16000000\n",
        "def ixSymPairs : List (Fin 6 × Fin 6) := [(1, 2)]\n",
        """private theorem check_bisect
    {mkDags : List (Nat → List QR → List (NNode 6))}
    {symPairs : List (Fin 6 × Fin 6)} {cur : CBox6}
    {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkLpTreeFlat56 mkDags none symPairs (boxSplitLeft cur dim cut) l = true)
    (hr : checkLpTreeFlat56 mkDags none symPairs (boxSplitRight cur dim cut) r = true) :
    checkLpTreeFlat56 mkDags none symPairs cur (.bisect dim cut l r) = true := by
  simp only [checkLpTreeFlat56, Bool.and_eq_true]
  exact ⟨⟨(Bool.and_eq_true _ _).mp hc, hl⟩, hr⟩
""",
    ]
    MAX_BATCH_LEAVES = 6
    for zname, zinfo in data["certs"].items():
        m_val = zinfo["m"]
        c_tgt = F(zinfo["c_tgt"])
        mk_g3 = f"mk_g3_m{m_val} ({qr_lit(c_tgt)})"
        box = [(F(a), F(b)) for a, b in zinfo["box"]]
        cert_parts.append(f"def cTgt_{zname} : QR := {qr_lit(c_tgt)}")
        cert_parts.append(f"noncomputable def box_{zname} : CBox6 := {box_lit(box)}")

        batch_defs: list[str] = []
        batch_thms: list[str] = []
        batch_counter = [0]

        def build_batched(node: dict, box_expr: str) -> tuple[str, str]:
            """Return `(tree_expr, proof_expr)` splitting bisects until <= MAX_BATCH_LEAVES."""
            if node["kind"] != "bisect" or count_eval_leaves(node) <= MAX_BATCH_LEAVES:
                idx = batch_counter[0]
                batch_counter[0] += 1
                tname = f"tree_{zname}_b{idx}"
                pname = f"cert_{zname}_b{idx}"
                batch_defs.append(
                    f"noncomputable def {tname} : LpTreeL2Plus :=\n  {emit_tree_expr(node)}"
                )
                batch_thms.append(
                    f"private theorem {pname} : checkLpTreeFlat56 [{mk_g3}, mk_eta] none ixSymPairs "
                    f"{box_expr} {tname} = true := by decide +kernel"
                )
                return tname, pname
            dim = node["dim"]
            cut_s = qr_lit(F(node["cut"]))
            l_box = f"(boxSplitLeft {box_expr} {dim} {cut_s})"
            r_box = f"(boxSplitRight {box_expr} {dim} {cut_s})"
            l_tree, l_pf = build_batched(node["l"], l_box)
            r_tree, r_pf = build_batched(node["r"], r_box)
            t_expr = f"(.bisect {dim} {cut_s} {l_tree} {r_tree})"
            p_expr = f"(check_bisect (by decide +kernel) {l_pf} {r_pf})"
            return t_expr, p_expr

        root_tree_expr, root_pf_expr = build_batched(zinfo["tree"], f"box_{zname}")
        cert_parts.extend(batch_defs)
        cert_parts.append(f"noncomputable def tree_{zname} : LpTreeL2Plus :=\n  {root_tree_expr}")
        cert_parts.extend(batch_thms)
        cert_parts.append(
            f"theorem cert_{zname} : checkLpTreeFlat56 [{mk_g3}, mk_eta] none ixSymPairs "
            f"box_{zname} tree_{zname} = true :=\n  {root_pf_expr}\n"
        )
    cert_parts.append("end Kepler.Nli.Backport3.IxpotpaFlat56Cert\n")
    cert_src = "\n".join(cert_parts)
    emit.write_lean_file(
        args.out_dir / "IxpotpaFlat56Cert.lean",
        cert_src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=True,
    )
    print(f"Emitted IxpotpaFlat56Cert.lean ({len(cert_src.splitlines())} lines)")

    # 3. IxpotpaFlat56Fold.lean
    fold_parts = [
        header,
        "import Kepler.Nli.Backport3.IxpotpaFlat56Cert",
        "import Kepler.Nli.Backport3.DagFoldBridge\n",
        "namespace Kepler.Nli.Backport3.IxpotpaFlat56Fold\n",
        "open Kepler.Text",
        "open Kepler.Nli.Engines.OxCompact (CBox6 tBox FoldI mkc)",
        "open Kepler.Nli.Engines.LpCompact",
        "open Kepler.OxIslandBridge (tQR)",
        "open Kepler.Nli.Backport3.DagFoldBridge",
        "open Kepler.Nli.Backport3.IxpotpaFlat56Core",
        "open Kepler.Nli.Backport3.IxpotpaFlat56Cert\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000\n",
        TARGETS_LEAN,
        emit_fold_dag("mk_eta", eta_info["nodes"], eta_info["sqrt_indices"], "ixEtaTarget x", param_ctgt=False),
        emit_fold_dag("mk_g3_m1", m1_info["nodes"], m1_info["sqrt_indices"], "ixG3Core true x - ((tQR cTgt).toQ : ℝ)", param_ctgt=True),
        emit_fold_dag("mk_g3_m0", m0_info["nodes"], m0_info["sqrt_indices"], "ixG3Core false x - ((tQR cTgt).toQ : ℝ)", param_ctgt=True),
    ]
    for zname, zinfo in data["certs"].items():
        m_val = zinfo["m"]
        m_bool = "true" if m_val == 1 else "false"
        fold_parts.append(
            f"theorem zone_disj_{zname} (x : Fin 6 → ℝ) (hx : (tBox box_{zname}).mem x) (hle : x 1 ≤ x 2) :\n"
            f"    0 < ixG3Core {m_bool} x - ((tQR cTgt_{zname}).toQ : ℝ) ∨ 0 < ixEtaTarget x :=\n"
            f"  disj2_of_flat56_dagWf (mk_g3_m{m_val} cTgt_{zname}) mk_eta\n"
            f"    (fun y => ixG3Core {m_bool} y - ((tQR cTgt_{zname}).toQ : ℝ)) ixEtaTarget\n"
            f"    box_{zname} ixSymPairs tree_{zname}\n"
            f"    (wf_mk_g3_m{m_val} cTgt_{zname}) (fun t s h y _ => eval_mk_g3_m{m_val} cTgt_{zname} y t s h)\n"
            f"    wf_mk_eta (fun t s h y _ => eval_mk_eta y t s h)\n"
            f"    cert_{zname} x hx (fun p hp => by simp only [ixSymPairs, List.mem_singleton] at hp; subst hp; exact hle)\n"
        )
    fold_parts.append("end Kepler.Nli.Backport3.IxpotpaFlat56Fold\n")
    fold_src = "\n".join(fold_parts)
    emit.write_lean_file(
        args.out_dir / "IxpotpaFlat56Fold.lean",
        fold_src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=False,
    )
    print(f"Emitted IxpotpaFlat56Fold.lean ({len(fold_src.splitlines())} lines)")


if __name__ == "__main__":
    main()
