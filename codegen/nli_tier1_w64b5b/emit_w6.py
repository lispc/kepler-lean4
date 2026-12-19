#!/usr/bin/env python3
"""Self-contained zero-Mathlib emitter for Wave W6 (`W6_Wt1`, `W6_Wt0`, `W6_Qitnpea`).

Ingests compact JSON seeds from `codegen/nli_tier1_w64b5b/seeds/` and emits strictly
zero-Mathlib Lean 4 certificate shards under `lean/Kepler/Nli/Tier1Diet/W64b5b/Shards/`.
Every emitted file passes `codegen/lib/emit.py`'s `forbid_heavy_imports=True` static guard.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
if (REPO_ROOT / "codegen" / "lib" / "emit.py").is_file():
    sys.path.insert(0, str(REPO_ROOT))
    from codegen.lib import emit
else:
    emit = None

GENERATOR_ID = "codegen/nli_tier1_w64b5b/emit_w6.py"


def parse_q(s: str) -> F:
    return F(s)


def qr_lit(q: F) -> str:
    q = F(q)
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


def vec6_lit(qs: list[F]) -> str:
    assert len(qs) == 6
    return "vec6 " + " ".join(qr_lit(q) for q in qs)


def box_lit(box: list[tuple[F, F]]) -> str:
    return f"⟨{vec6_lit([a for a, _ in box])}, {vec6_lit([b for _, b in box])}⟩"


def bool_lit(v: bool) -> str:
    return "true" if v else "false"


def sym_pairs_lit(sp: list[tuple[int, int]]) -> str:
    if not sp:
        return "[]"
    return "[" + ", ".join(f"({a}, {b})" for a, b in sp) + "]"


def matan_eval_count(node: dict) -> int:
    k = node["k"]
    if k in ("k2t", "dualChol"):
        return 1
    if k == "symPrune":
        return 0
    if k == "monoPin":
        return 1 + matan_eval_count(node["ch"])
    if k == "bisect":
        return matan_eval_count(node["l"]) + matan_eval_count(node["r"])
    raise ValueError(f"Unknown MatanTree kind: {k}")


def format_matan_tree(node: dict, indent: int = 2) -> str:
    pad = " " * indent
    k = node["k"]
    if k == "k2t":
        return f"{pad}.k2t"
    if k == "dualChol":
        lam = node["lam"]
        assert len(lam) == 6
        return f"{pad}.dualChol (vec6Nat " + " ".join(str(int(v)) for v in lam) + ")"
    if k == "symPrune":
        return f"{pad}.symPrune {node['a']} {node['b']}"
    if k == "monoPin":
        ch = format_matan_tree(node["ch"], indent + 1)
        return f"{pad}.monoPin {node['dim']} {bool_lit(node['hi'])} (\n{ch})"
    if k == "bisect":
        ls = format_matan_tree(node["l"], indent + 1)
        rs = format_matan_tree(node["r"], indent + 1)
        return f"{pad}.bisect {node['dim']} {qr_lit(parse_q(node['cut']))} (\n{ls}) (\n{rs})"
    raise ValueError(f"Unknown MatanTree kind: {k}")


def emit_batched_matan_section(
    prefix: str,
    wt_args: str,
    root_box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    *,
    max_batch_evals: int = 6,
) -> str:
    decls: list[str] = []
    counter = [0]

    def fresh() -> int:
        i = counter[0]
        counter[0] += 1
        return i

    def rec(cur_box: list[tuple[F, F]], cur_sp: list[tuple[int, int]], node: dict, is_root: bool):
        ev = matan_eval_count(node)
        sp_s = sym_pairs_lit(cur_sp)
        k = node["k"]
        if ev <= max_batch_evals or k in ("k2t", "dualChol", "symPrune"):
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{vis}noncomputable def {tname} : MatanTree :=\n{format_matan_tree(node)}")
            decls.append(
                f"{vis}theorem {hname} : checkWtTreeFlat56 {wt_args} {sp_s} {xname} {tname} = true := by decide +kernel"
            )
            return xname, tname, hname

        if k == "bisect":
            dim = node["dim"]
            cut = parse_q(node["cut"])
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            _, tL, hL = rec(bL, cur_sp, node["l"], False)
            _, tR, hR = rec(bR, cur_sp, node["r"], False)
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            xL = f"{prefix}_x{tL.split('_t')[-1]}"
            xR = f"{prefix}_x{tR.split('_t')[-1]}"
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{vis}noncomputable def {tname} : MatanTree := .bisect {dim} {qr_lit(cut)} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : checkWtTreeFlat56 {wt_args} {sp_s} {xname} {tname} = true :=\n"
                f"  checkWtTreeFlat56_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname

        if k == "monoPin":
            dim, to_hi = node["dim"], node["hi"]
            bC = list(cur_box)
            v = cur_box[dim][1] if to_hi else cur_box[dim][0]
            bC[dim] = (v, v)
            nsp = [p for p in cur_sp if (p[0] != dim if to_hi else p[1] != dim)]
            xC, tC, hC = rec(bC, nsp, node["ch"], False)
            idx = fresh()
            xname = f"box_{prefix}" if is_root else f"{prefix}_x{idx}"
            tname = f"tree_{prefix}" if is_root else f"{prefix}_t{idx}"
            hname = f"cert_{prefix}" if is_root else f"{prefix}_h{idx}"
            vis = "" if is_root else "private "
            decls.append(f"{vis}noncomputable def {xname} : CBox6 := {box_lit(cur_box)}")
            decls.append(f"{vis}noncomputable def {tname} : MatanTree := .monoPin {dim} {bool_lit(to_hi)} {tC}")
            decls.append(
                f"{vis}theorem {hname} : checkWtTreeFlat56 {wt_args} {sp_s} {xname} {tname} = true :=\n"
                f"  checkWtTreeFlat56_monoPin_eq {xC} (by decide +kernel) {hC}"
            )
            return xname, tname, hname

        raise ValueError(f"Unknown MatanTree kind: {k}")

    rec(root_box, sym_pairs, tree, True)
    return "\n".join(decls) + "\n"


def format_compact_tree(node: dict, indent: int = 2) -> str:
    pad = " " * indent
    if node["k"] == "cert":
        return f"{pad}.cert {node['idx']}"
    if node["k"] == "node":
        ls = format_compact_tree(node["l"], indent + 1)
        rs = format_compact_tree(node["r"], indent + 1)
        return f"{pad}.node {node['dim']} {qr_lit(parse_q(node['cut']))} (\n{ls}) (\n{rs})"
    raise ValueError(node["k"])


def format_compact_leaf(lf: dict) -> str:
    lo = vec6_lit([parse_q(x) for x in lf["lo"]])
    hi = vec6_lit([parse_q(x) for x in lf["hi"]])
    s0, s1, s2, s3 = [qr_lit(parse_q(x)) for x in lf["s"]]
    return f"  ⟨{lo}, {hi}, {lf['sig']}, {s0}, {s1}, {s2}, {s3}⟩"


def write_checked(path: Path, src: str, max_lines: int = 2000) -> str:
    if emit is not None:
        return emit.write_lean_file(path, src, max_lines=max_lines, forbid_heavy_imports=True)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(src, encoding="utf-8")
    import hashlib
    return hashlib.sha256(src.encode("utf-8")).hexdigest()


def make_hdr(in_sha: str, note: str) -> str:
    if emit is not None:
        return emit.make_header(GENERATOR_ID, in_sha, note=note) + "\n"
    return (
        f"-- GENERATED BY: {GENERATOR_ID}\n"
        f"-- INPUT_SHA256: {in_sha}\n"
        f"-- DO NOT HAND-EDIT (modify the generator and re-emit instead)\n"
        f"-- NOTE: {note}\n\n"
    )


def sha_bytes(b: bytes) -> str:
    import hashlib
    return hashlib.sha256(b).hexdigest()


def emit_matan_seed(seed_path: Path, out_file: Path, mod_label: str, max_batch_evals: int = 6) -> dict:
    raw = seed_path.read_bytes()
    in_sha = sha_bytes(raw)
    data = json.loads(raw.decode("utf-8"))
    sections = []
    for st in data["stages"]:
        sid = st["stage_id"]
        pfx = f"{mod_label}_{sid}"
        wt_args = f"{bool_lit(st['m4'])} {bool_lit(st['sub008'])}"
        box = [(parse_q(a), parse_q(b)) for a, b in st["box"]]
        sp = [tuple(x) for x in st["sym_pairs"]]
        sections.append(
            emit_batched_matan_section(pfx, wt_args, box, sp, st["tree"], max_batch_evals=max_batch_evals)
        )
    src = (
        make_hdr(in_sha, f"Zero-Mathlib W6 FlatCoreV2 Matan cert for {data['theorem']}")
        + "import Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Flat56Core\n\n"
        + "namespace Kepler.Nli.Tier1Diet.W64b5b.Shards\n\n"
        + "open OxI\n"
        + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        + "open Kepler.Nli.Engines.LpCompact (vec6Nat cbox_ext)\n"
        + "open Kepler.Nli.Tier1Diet.W64b5b\n\n"
        + "set_option autoImplicit false\n"
        + "set_option maxRecDepth 200000\n"
        + "set_option maxHeartbeats 8000000\n\n"
        + "\n".join(sections)
        + "\nend Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
    )
    sha = write_checked(out_file, src)
    return {"file": str(out_file), "lines": len(src.splitlines()), "sha256": sha}


def ox_sig_to_a56(sig: int) -> int:
    """Convert OxCompact 6-bit dihedral signature to Analytic56 base-4 signature."""
    out = 0
    for k in range(6):
        if (sig >> k) & 1:
            out += 4 ** k
    return out


def emit_qitnpea_seed(seed_path: Path, out_file: Path, batch_size: int = 8) -> dict:
    """Emit zero-Mathlib W6_Qitnpea using RestCompact.Analytic56Core (.gamma4)."""
    raw = seed_path.read_bytes()
    in_sha = sha_bytes(raw)
    data = json.loads(raw.decode("utf-8"))
    sections = []

    def count_l(nd: dict) -> int:
        return 1 if nd["k"] == "cert" else count_l(nd["l"]) + count_l(nd["r"])

    def build_tree(nd: dict, leaves: list[dict]) -> str:
        if nd["k"] == "node":
            return (
                f".bisect {nd['dim']} {qr_lit(parse_q(nd['cut']))} "
                f"({build_tree(nd['l'], leaves)}) ({build_tree(nd['r'], leaves)})"
            )
        lf = leaves[nd["idx"]]
        sq = ", ".join(qr_lit(parse_q(x)) for x in lf["s"])
        return f".k2t {ox_sig_to_a56(lf['sig'])} [{sq}]"

    for band in data["bands"]:
        bn = band["band"]
        lm = " ".join(bool_lit(x) for x in band["lmMask"])
        root_box = [(parse_q(a), parse_q(b)) for a, b in band["root"]]
        leaves = band["leaves"]
        decls = [
            f"@[expose] noncomputable def cfg_qit_{bn} : RestFormulaCfg :=\n"
            f"  ⟨⟨1, 1⟩, vec6 {lm}, ⟨0, 0⟩, ⟨(-57 : Int), 9999⟩, false⟩",
            f"@[expose] noncomputable def specs_qit_{bn} : List RestAnalyticSpec := [.gamma4 cfg_qit_{bn}]",
            f"@[expose] noncomputable def root_qit_{bn} : CBox6 := {box_lit(root_box)}",
        ]
        ctr = [0]

        def rec(nd: dict, bx: list[tuple[F, F]]) -> int:
            n = count_l(nd)
            idx = ctr[0]; ctr[0] += 1
            if n <= batch_size or nd["k"] == "cert":
                decls.append(f"noncomputable def qit_{bn}_b{idx} : CBox6 := {box_lit(bx)}")
                decls.append(f"noncomputable def qit_{bn}_t{idx} : RestTree := {build_tree(nd, leaves)}")
                decls.append(
                    f"theorem qit_{bn}_ok{idx} : checkRestTreeAnalytic56 specs_qit_{bn} [] [] .id "
                    f"qit_{bn}_b{idx} qit_{bn}_t{idx} = true := by decide +kernel"
                )
                return idx
            d = nd["dim"]; cut = parse_q(nd["cut"])
            bl = list(bx); bl[d] = (bx[d][0], cut)
            br = list(bx); br[d] = (cut, bx[d][1])
            li = rec(nd["l"], bl)
            ri = rec(nd["r"], br)
            decls.append(f"noncomputable def qit_{bn}_b{idx} : CBox6 := {box_lit(bx)}")
            decls.append(f"noncomputable def qit_{bn}_t{idx} : RestTree := .bisect {d} {qr_lit(cut)} qit_{bn}_t{li} qit_{bn}_t{ri}")
            decls.append(
                f"theorem qit_{bn}_ok{idx} : checkRestTreeAnalytic56 specs_qit_{bn} [] [] .id "
                f"qit_{bn}_b{idx} qit_{bn}_t{idx} = true := "
                f"checkRestTreeAnalytic56_bisect_eq qit_{bn}_b{li} qit_{bn}_b{ri} (by decide +kernel) qit_{bn}_ok{li} qit_{bn}_ok{ri}"
            )
            return idx

        top = rec(band["tree"], root_box)
        decls.append(f"@[expose] noncomputable abbrev tree_qit_{bn} : RestTree := qit_{bn}_t{top}")
        decls.append(
            f"theorem tree_qit_{bn}_ok : checkRestTreeAnalytic56 specs_qit_{bn} [] [] .id "
            f"root_qit_{bn} tree_qit_{bn} = true := qit_{bn}_ok{top}"
        )
        sections.append("\n\n".join(decls))

    src = (
        make_hdr(in_sha, f"Zero-Mathlib W6 Analytic56 cert for {data['theorem']}")
        + "module\n\n"
        + "public import Kepler.Nli.Engines.RestCompact.Analytic56Core\n\n"
        + "@[expose] public section\n\n"
        + "namespace Kepler.Nli.Tier1Diet.W64b5b.Shards\n\n"
        + "open OxI\n"
        + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
        + "open Kepler.Nli.Engines.RestCompact\n\n"
        + "set_option autoImplicit false\n"
        + "set_option maxRecDepth 200000\n"
        + "set_option maxHeartbeats 8000000\n\n"
        + "\n\n".join(sections)
        + "\n\nend Kepler.Nli.Tier1Diet.W64b5b.Shards\n"
    )
    sha = write_checked(out_file, src)
    return {"file": str(out_file), "lines": len(src.splitlines()), "sha256": sha}


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit Wave W6 zero-Mathlib Lean 4 shards.")
    ap.add_argument("--seeds-dir", type=Path, default=SCRIPT_DIR / "seeds")
    ap.add_argument("--out-dir", type=Path, required=True)
    args = ap.parse_args()

    r1 = emit_matan_seed(args.seeds_dir / "w6_wt1.json", args.out_dir / "W6_Wt1.lean", "wt1", max_batch_evals=5)
    r2 = emit_matan_seed(args.seeds_dir / "w6_wt0.json", args.out_dir / "W6_Wt0.lean", "wt0", max_batch_evals=5)
    r3 = emit_qitnpea_seed(args.seeds_dir / "w6_qitnpea.json", args.out_dir / "W6_Qitnpea.lean", batch_size=8)
    for r in (r1, r2, r3):
        print(f"  wrote {Path(r['file']).name}: {r['lines']} lines (sha256={r['sha256'][:12]})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
