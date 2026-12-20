#!/usr/bin/env python3
"""Zero-Mathlib AnalyticBase56 Emitter for `bank_TSKAJXYIYOUOBFsharpv2`.

Replaces `emit_iyou_flat56.py` (Core 574L + Cert 104L + Fold 1,327L = 2,005L) with a single
compact zero-Mathlib cert file (`IyouAnalyticCert.lean`, ~70L, 33 leaves) targeting
`IyouAnalyticCore.checkIyouTree`.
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


GENERATOR_ID = "codegen/nli_backport3/emit_iyou_analytic.py"


def qr_lit(q: F) -> str:
    q = F(q)
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


def vec6_lit(qs: list[F]) -> str:
    return "vec6 " + " ".join(qr_lit(q) for q in qs)


def box_lit(box: list[tuple[F, F]]) -> str:
    return f"⟨{vec6_lit([a for a, _ in box])}, {vec6_lit([b for _, b in box])}⟩"


def emit_tree_expr(t: dict, indent: str = "  ") -> str:
    k = t["kind"]
    if k == "k2t":
        sq = "[" + ", ".join(qr_lit(F(s)) for s in t["sqrts"]) + "]"
        return f".k2t {sq}"
    if k == "bisect":
        l_s = emit_tree_expr(t["l"], indent + " ")
        r_s = emit_tree_expr(t["r"], indent + " ")
        return f".bisect {t['dim']} {qr_lit(F(t['cut']))} (\n{indent}{l_s}) (\n{indent}{r_s})"
    raise ValueError(f"Unknown tree kind {k}")


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit IyouAnalyticCert.lean from iyou_flat56_seeds.json.")
    ap.add_argument("--repo-root", type=Path, required=True)
    ap.add_argument("--seed-json", type=Path, default=Path(__file__).resolve().parent / "seeds/iyou_flat56_seeds.json")
    ap.add_argument("--out-file", type=Path, required=True)
    args = ap.parse_args()

    emit = load_emit_lib(args.repo_root)
    seed_sha = emit.sha256_file(args.seed_json)
    data = json.loads(args.seed_json.read_text(encoding="utf-8"))

    args.out_file.parent.mkdir(parents=True, exist_ok=True)
    header = emit.make_header(
        GENERATOR_ID,
        seed_sha,
        note="Zero-Mathlib AnalyticBase56 33-leaf certs for bank_TSKAJXYIYOUOBFsharpv2",
    )

    parts = [
        header,
        "module\n",
        "public import Kepler.Nli.Certs.Backport3.IyouAnalyticCore\n",
        "public section\n",
        "namespace Kepler.Nli.Backport3.IyouAnalyticCert\n",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)",
        "open Kepler.Nli.Backport3.IyouAnalytic\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 8000000\n",
    ]
    for cname, cinfo in data["certs"].items():
        dag = cinfo["dag"]
        box = [(F(a), F(b)) for a, b in cinfo["box"]]
        parts.append(f"@[expose] noncomputable def box_{cname} : CBox6 := {box_lit(box)}")
        parts.append(f"@[expose] noncomputable def tree_{cname} : IyouTree :=\n  {emit_tree_expr(cinfo['tree'])}")
        parts.append(
            f"theorem cert_{cname} : checkIyouTree .{dag} box_{cname} tree_{cname} = true := by decide +kernel\n"
        )
    parts.append("end Kepler.Nli.Backport3.IyouAnalyticCert\n")
    src = "\n".join(parts)
    emit.write_lean_file(
        args.out_file,
        src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=True,
    )
    print(f"Emitted {args.out_file} ({len(src.splitlines())} lines)")


if __name__ == "__main__":
    main()
