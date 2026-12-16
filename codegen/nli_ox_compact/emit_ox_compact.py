#!/usr/bin/env python3
"""Production Layer-1 Zero-Mathlib Compact Ox Emitter (`codegen/nli_ox_compact/emit_ox_compact.py`).

Generates a complete, self-contained compact Lean 4 proof package under
`lean/Kepler/Nli/OxCompact/Ox<debt>/` for ANY Ox `gamma4fgcy` debt (`n=1..4`) from:
  - M4b orbit coverage tree JSON (`m4b_tree_<debt>.json`)
  - Compact 6-dihedral leaf JSON (`<debt>_compact_leaves.json`)
  - Verbatim theorem statement parsed directly from `lean/Kepler/Nli/Assembly/Nli.lean`

Zero-Mathlib `Core / Sound` split architecture:
  - `Cfg.lean`, `NegCtl.lean`, `Shard00..NN.lean` import ONLY `Kepler.Nli.Engines.OxCompact.Core`
    (zero Mathlib, zero SphereKit; passes `emit.write_lean_file(..., forbid_heavy_imports=True)`).
  - Only the thin `Main.lean` imports `Kepler.Nli.Engines.OxCompact.ShapeBank` + shards +
    `Kepler.Nli.Banks.Rest.NliBanks17` and closes the verbatim `Nli.lean` theorem in one call
    to `oxDebt_pos_of_compact`.
  - All leaf/box/tree tables use `noncomputable def` (zero C/IR bloat in `.olean`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from fractions import Fraction as F
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(REPO_ROOT))

from codegen.lib import emit  # noqa: E402

GENERATOR_ID = "codegen/nli_ox_compact/emit_ox_compact.py"
ENGINE_MOD = "Kepler.Nli.Engines.OxCompact"
DEFAULT_PKG_PREFIX = "Kepler.Nli.OxCompact"

PERMS = [[0, 2, 1, 3, 5, 4], [0, 4, 5, 3, 1, 2], [0, 5, 4, 3, 2, 1]]

# Exact rational outer bounds matching `NliBanks17.nb17_hminus_bounds` + `h0`/`hplus`:
H0 = F("1.26")
HPLUS = F("1.3254")
HMINUS_LO = F("1.23175")
HMINUS_HI = F("1.23176")


def eval_bound_expr(expr: str, *, is_upper: bool) -> F:
    """Compute exact outer rational bound for a Lean box-endpoint expression in {h0, hplus, hminus}."""
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        # strip matching outer parens only if balanced
        depth = 0
        ok = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    ok = False
                    break
        if ok and depth == 0:
            s = s[1:-1].strip()
        else:
            break

    # Evaluate linear expression in h0, hplus, hminus with interval arithmetic for hminus
    # All Ox bounds have nonnegative coefficient on hminus.
    def eval_at(hm: F) -> F:
        env = {"h0": H0, "hplus": HPLUS, "hminus": hm}
        # Replace integer/decimal literals with Fraction('...')
        tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_]*|\d+(?:\.\d+)?|[+\-*/()]", s)
        py_parts: list[str] = []
        for tok in tokens:
            if tok in env:
                py_parts.append(f"env[{tok!r}]")
            elif re.fullmatch(r"\d+(?:\.\d+)?", tok):
                py_parts.append(f"F({tok!r})")
            elif tok in ("+", "-", "*", "/", "(", ")"):
                py_parts.append(tok)
            else:
                raise ValueError(f"Unsupported token {tok!r} in bound expression {expr!r}")
        return eval(" ".join(py_parts), {"__builtins__": {}}, {"F": F, "env": env})

    v_lo = eval_at(HMINUS_LO)
    v_hi = eval_at(HMINUS_HI)
    return max(v_lo, v_hi) if is_upper else min(v_lo, v_hi)


def parse_ox_debt_from_nli(nli_path: Path, debt: str) -> dict:
    """Parse verbatim statement, coefficients, and outer rational root box from `Nli.lean`."""
    txt = nli_path.read_text(encoding="utf-8")
    m = re.search(rf"^theorem nliOx3q1h_{re.escape(debt)} : (.*?) := ", txt, re.M)
    if not m:
        raise ValueError(f"Theorem `nliOx3q1h_{debt}` not found in {nli_path}")
    stmt = m.group(1).strip()
    if not stmt.endswith(" > 0)"):
        raise ValueError(f"Unexpected statement tail for `nliOx3q1h_{debt}`: {stmt[-30:]!r}")

    # Parse 6 variable bounds from body after ` : ℝ, `
    body = stmt.split(" : ℝ, ", 1)[1]
    root_lo: list[F] = []
    root_hi: list[F] = []
    for k in range(1, 7):
        bm = re.search(rf"(?:^|→\s*)([^→]+?) ≤ y{k} → y{k} ≤ ([^→]+?) →", body)
        if not bm:
            raise ValueError(f"Could not parse y{k} bounds in `nliOx3q1h_{debt}`")
        root_lo.append(eval_bound_expr(bm.group(1), is_upper=False))
        root_hi.append(eval_bound_expr(bm.group(2), is_upper=True))

    # Parse LHS after the final ` → `
    lhs_expr = stmt.rsplit(" → ", 1)[1][: -len(" > 0)")]

    g_half = "gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2" in lhs_expr
    has_bump = "(bump (y1 / 2) - bump (y4 / 2))" in lhs_expr

    def parse_coeff(pattern: str, name: str) -> F:
        cm = re.search(pattern, lhs_expr)
        if not cm:
            raise ValueError(f"Could not parse `{name}` from LHS: {lhs_expr}")
        return F(cm.group(1))

    cB = parse_coeff(r"\+\s*\(?(-?\d+(?:\.\d+)?)\)?\s*\*\s*dihY y1 y2 y3 y4 y5 y6", "cB")
    cA = parse_coeff(r"\+\s*\(?(-?\d+(?:\.\d+)?)\)?\s*\*\s*y1\b", "cA")
    cBb = parse_coeff(r"\+\s*\(?(-?\d+(?:\.\d+)?)\)?\s*\*\s*\(y2 \+ y3 \+ y5 \+ y6\)", "cBb")
    cC = parse_coeff(r"\+\s*\(?(-?\d+(?:\.\d+)?)\)?\s*$", "cC")

    return {
        "debt": debt,
        "stmt": stmt,
        "lhs_expr": lhs_expr,
        "g_half": g_half,
        "has_bump": has_bump,
        "cB": cB,
        "cA": cA,
        "cBb": cBb,
        "cC": cC,
        "root_lo": root_lo,
        "root_hi": root_hi,
    }


def qr_lit(q: F | str) -> str:
    q = F(q)
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


def vec6_lit(items: list[str]) -> str:
    assert len(items) == 6
    return "vec6 " + " ".join(items)


def box_lit(lo: list[F | str], hi: list[F | str]) -> str:
    return f"⟨{vec6_lit([qr_lit(x) for x in lo])}, {vec6_lit([qr_lit(x) for x in hi])}⟩"


def leaf_lit(lf: dict) -> str:
    lo = vec6_lit([qr_lit(x) for x in lf["lo"]])
    hi = vec6_lit([qr_lit(x) for x in lf["hi"]])
    s0, s1, s2, s3 = [qr_lit(x) for x in lf["sqrtD"]]
    return f"  ⟨{lo}, {hi}, {lf['sig_int']}, {s0}, {s1}, {s2}, {s3}⟩"


def compute_input_sha256(tree_path: Path, leaves_path: Path, stmt: str) -> str:
    h = hashlib.sha256()
    h.update(emit.sha256_file(tree_path).encode("ascii"))
    h.update(b":")
    h.update(emit.sha256_file(leaves_path).encode("ascii"))
    h.update(b":")
    h.update(stmt.encode("utf-8"))
    return h.hexdigest()


def emit_debt(
    debt: str,
    tree_json_path: Path,
    compact_leaves_path: Path,
    out_root: Path,
    *,
    nli_path: Path,
    pkg_prefix: str = DEFAULT_PKG_PREFIX,
    shard_size: int = 50,
    batch_size: int = 5,
    manifest_path: Path | None = None,
) -> dict:
    info = parse_ox_debt_from_nli(nli_path, debt)
    tree_data = json.loads(tree_json_path.read_text(encoding="utf-8"))
    compact_leaves = json.loads(compact_leaves_path.read_text(encoding="utf-8"))

    mod_leaf = f"Ox{debt}"
    pkg = f"{pkg_prefix}.{mod_leaf}"
    out_dir = out_root / mod_leaf
    out_dir.mkdir(parents=True, exist_ok=True)

    in_sha = compute_input_sha256(tree_json_path, compact_leaves_path, info["stmt"])
    hdr = emit.make_header(
        GENERATOR_ID,
        in_sha,
        note=f"Zero-Mathlib OxCompact package for nliOx3q1h_{debt}",
    )

    # Map cert leaf id -> 0-based index in compact_leaves
    id_to_idx = {lf["id"]: idx for idx, lf in enumerate(compact_leaves)}
    box_to_idx = {
        (tuple(F(x) for x in lf["lo"]), tuple(F(x) for x in lf["hi"])): idx
        for idx, lf in enumerate(compact_leaves)
    }

    # Resolve every mirror leaf to (perm, cert_idx)
    mirror_map: dict[int, tuple[int, int]] = {}
    for k, v in tree_data["leaves"].items():
        lid = int(k)
        if v["kind"] == "mirror":
            p_idx = v["perm"]
            p = PERMS[p_idx]
            mlo = [F(x) for x in v["lo"]]
            mhi = [F(x) for x in v["hi"]]
            slo = tuple(F(x) for x in v["sib_lo"])
            shi = tuple(F(x) for x in v["sib_hi"])
            if (slo, shi) in box_to_idx:
                cidx = box_to_idx[(slo, shi)]
            else:
                cidx = None
                for (clo, chi), idx in box_to_idx.items():
                    if all(clo[i] <= mlo[p[i]] and mhi[p[i]] <= chi[i] for i in range(6)):
                        cidx = idx
                        break
                assert cidx is not None, f"unmatched mirror {lid}"
            mirror_map[lid] = (p_idx, cidx)

    # Determine lmMask from root box (no axis straddles 2*h0 = 63/25)
    cut2h0 = F(63, 25)
    lm_mask: list[str] = []
    for lo_i, hi_i in zip(info["root_lo"], info["root_hi"]):
        if hi_i <= cut2h0:
            lm_mask.append("true")
        elif lo_i >= cut2h0:
            lm_mask.append("false")
        else:
            raise AssertionError(f"axis straddles 2*h0: [{lo_i}, {hi_i}]")

    g_half = "true" if info["g_half"] else "false"
    has_bump = "true" if info["has_bump"] else "false"

    emitted_files: list[Path] = []

    # 1. Cfg.lean (ZERO-MATHLIB)
    cfg_src = (
        hdr
        + f"""/- {pkg}.Cfg — Zero-Mathlib compact debt configuration and root box for `nliOx3q1h_{debt}`. -/
import {ENGINE_MOD}.Core

namespace {pkg}

open {ENGINE_MOD}

set_option autoImplicit false

noncomputable def cfg : OxDebtCfg :=
  ⟨{g_half}, {has_bump}, {vec6_lit(lm_mask)},
   {qr_lit(info["cB"])}, {qr_lit(info["cA"])}, {qr_lit(info["cBb"])}, {qr_lit(info["cC"])}⟩

noncomputable def rootBox : CBox6 :=
  {box_lit(info["root_lo"], info["root_hi"])}

end {pkg}
"""
    )
    cfg_path = out_dir / "Cfg.lean"
    emit.write_lean_file(cfg_path, cfg_src, forbid_heavy_imports=True)
    emitted_files.append(cfg_path)

    # 2. Leaf shards: Shard00.lean .. Shard{S-1}.lean (ZERO-MATHLIB)
    num_shards = (len(compact_leaves) + shard_size - 1) // shard_size
    shard_names: list[str] = []
    for s in range(num_shards):
        sname = f"Shard{s:02d}"
        shard_names.append(sname)
        chunk = compact_leaves[s * shard_size : (s + 1) * shard_size]
        batches = [chunk[i : i + batch_size] for i in range(0, len(chunk), batch_size)]
        lines = [
            hdr.rstrip("\n"),
            f"/- {pkg}.{sname} — Zero-Mathlib compact leaf shard ({len(chunk)} cert leaves, {len(batches)} batches of <= {batch_size}).",
            "All leaf tables are `noncomputable def` (zero C/IR bloat in `.olean`). -/",
            f"import {pkg}.Cfg",
            "",
            f"namespace {pkg}.{sname}",
            "",
            f"open {ENGINE_MOD}",
            "",
            "set_option autoImplicit false",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            "",
        ]
        for bi, b in enumerate(batches):
            lines.append(f"noncomputable def b{bi} : List CompactLeaf := [")
            lines.append(",\n".join(leaf_lit(lf) for lf in b))
            lines.append("]")
            lines.append(
                f"theorem ok{bi} : checkLeafBatch cfg rootBox b{bi} = true := by decide +kernel"
            )
            lines.append("")
        blist = ", ".join(f"b{bi}" for bi in range(len(batches)))
        lines.append(f"noncomputable def batches : List (List CompactLeaf) := [{blist}]")
        lines.append("")
        lines.append("theorem shard_ok : ∀ b ∈ batches, checkLeafBatch cfg rootBox b = true := by")
        lines.append("  intro b hb")
        lines.append("  simp only [batches, List.mem_cons, List.not_mem_nil, or_false] at hb")
        if len(batches) == 1:
            lines.append("  subst hb; exact ok0")
        else:
            rc = " | ".join("rfl" for _ in range(len(batches)))
            lines.append(f"  rcases hb with {rc}")
            for bi in range(len(batches)):
                lines.append(f"  · exact ok{bi}")
        lines.append("")
        lines.append(f"end {pkg}.{sname}")
        lines.append("")
        spath = out_dir / f"{sname}.lean"
        emit.write_lean_file(spath, "\n".join(lines), forbid_heavy_imports=True)
        emitted_files.append(spath)

    # 3. NegCtl.lean (ZERO-MATHLIB, 5 kernel-verified negative controls)
    lf0 = compact_leaves[0]
    bad_sqrt = dict(lf0)
    bad_sqrt["sqrtD"] = [
        str(F(lf0["sqrtD"][0]) + F(1, 10)),
        lf0["sqrtD"][1],
        lf0["sqrtD"][2],
        lf0["sqrtD"][3],
    ]
    bad_box = dict(lf0)
    bad_box["hi"] = [str(F(info["root_hi"][0]) + F(1, 10))] + lf0["hi"][1:]
    neg_src = (
        hdr
        + f"""/- {pkg}.NegCtl — Zero-Mathlib negative controls proving genuine kernel rejection on corrupted certificates. -/
import {pkg}.Cfg

namespace {pkg}.NegCtl

open {ENGINE_MOD}

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

noncomputable def goodLeaf0 : CompactLeaf :=
{leaf_lit(lf0)}

noncomputable def badSqrtLeaf : CompactLeaf :=
{leaf_lit(bad_sqrt)}

noncomputable def badBoxLeaf : CompactLeaf :=
{leaf_lit(bad_box)}

/-- Negative control 1: corrupted `sqrt(Delta)` lower bracket is rejected by `checkCompactLeaf`. -/
theorem neg_bad_sqrt : checkCompactLeaf cfg rootBox badSqrtLeaf = false := by decide +kernel

/-- Negative control 2: leaf box protruding outside `rootBox` is rejected by `checkCompactLeaf`. -/
theorem neg_bad_box : checkCompactLeaf cfg rootBox badBoxLeaf = false := by decide +kernel

/-- Negative control 3: corrupted tree cut point is rejected by `checkCompactTree`. -/
theorem neg_bad_tree_cut :
    checkCompactTree #[CBox6.mk goodLeaf0.lo goodLeaf0.hi]
      (CBox6.mk goodLeaf0.lo goodLeaf0.hi)
      (.node 0 ⟨13, 4⟩ (.cert 0) (.cert 0)) = false := by
  decide +kernel

/-- Negative control 4: wrong V4 mirror permutation on an asymmetric box is rejected by `checkCompactTree`. -/
theorem neg_bad_mirror_perm :
    checkCompactTree #[CBox6.mk goodLeaf0.lo goodLeaf0.hi]
      rootBox (.mirror ⟨1, by decide⟩ 0) = false := by
  decide +kernel

/-- Negative control 5: root box outside `dX_box_ge_wide` domain is rejected by `checkOxRootB`. -/
theorem neg_bad_root :
    checkOxRootB cfg ⟨vec6 ⟨1, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, rootBox.hi⟩ = false := by
  decide +kernel

end {pkg}.NegCtl
"""
    )
    neg_path = out_dir / "NegCtl.lean"
    emit.write_lean_file(neg_path, neg_src, forbid_heavy_imports=True)
    emitted_files.append(neg_path)

    # 4. Render CompactTree term
    def render_tree(node: dict, depth: int = 0) -> str:
        if "leaf" in node:
            lid = node["leaf"]
            if lid in id_to_idx:
                return f"(.cert {id_to_idx[lid]})"
            p_idx, cidx = mirror_map[lid]
            return f"(.mirror ⟨{p_idx}, by decide⟩ {cidx})"
        nd = node["node"]
        d = nd["d"]
        c = qr_lit(nd["c"])
        L = render_tree(nd["L"], depth + 1)
        R = render_tree(nd["R"], depth + 1)
        if depth <= 4:
            ind = "  " * (depth + 1)
            return f"(.node {d} {c}\n{ind}{L}\n{ind}{R})"
        return f"(.node {d} {c} {L} {R})"

    tree_expr = render_tree(tree_data["term"])

    # 5. Main.lean (the ONLY per-debt file importing ShapeBank / Mathlib)
    shard_imports = "\n".join(f"import {pkg}.{s}" for s in shard_names)
    batches_concat = " ++ ".join(f"{pkg}.{s}.batches" for s in shard_names)
    if len(shard_names) == 1:
        shard_ok_proof = f"  exact {pkg}.{shard_names[0]}.shard_ok b hb"
    else:
        shard_ok_lines = [
            "  intro b hb",
            "  simp only [allBatches, List.mem_append] at hb",
        ]
        pat = "h0"
        for i in range(1, len(shard_names)):
            pat = f"({pat} | h{i})"
        shard_ok_lines.append(f"  rcases hb with {pat}")
        for i, s in enumerate(shard_names):
            shard_ok_lines.append(f"  · exact {pkg}.{s}.shard_ok b h{i}")
        shard_ok_proof = "\n".join(shard_ok_lines)

    main_src = (
        hdr
        + f"""/- {pkg}.Main — Compact end-to-end proof of `nliOx3q1h_{debt}` ({len(compact_leaves)} cert + {len(mirror_map)} mirror = {len(compact_leaves) + len(mirror_map)} leaves).

Imports zero-Mathlib `Cfg` + `Shard00..{num_shards - 1:02d}` and discharges the verbatim `Nli.lean` theorem
in one call to `{ENGINE_MOD}.oxDebt_pos_of_compact`. -/
import {ENGINE_MOD}.ShapeBank
import {pkg}.Cfg
{shard_imports}
import Kepler.Nli.Banks.Rest.NliBanks17

namespace {pkg}.Main

open {ENGINE_MOD}
open Kepler.Geom Kepler.Text Kepler.Text.Fan
open Kepler.Text.TaylorSecond.NLI6
open Kepler.Text.TaylorSecond.Wt0Jet (QR)
open Kepler.OxIslandBridge (tQR)

set_option autoImplicit false
set_option maxRecDepth 500000
set_option maxHeartbeats 0

noncomputable def allBatches : List (List CompactLeaf) :=
  {batches_concat}

noncomputable def tree : CompactTree :=
  {tree_expr}

theorem hrootB : checkOxRootB cfg rootBox = true := by decide +kernel

theorem htree :
    checkCompactTree ((allBatches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) rootBox tree = true := by
  decide +kernel

theorem hbatches : ∀ b ∈ allBatches, checkLeafBatch cfg rootBox b = true := by
{shard_ok_proof}

theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x :=
  oxDebt_pos_of_compact cfg rootBox allBatches tree hrootB hbatches htree

/-- **`nliOx3q1h_{debt}`** (`Nli.lean`), statement verbatim. -/
theorem nliOx3q1h_{debt}_proof : {info["stmt"]} := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hc : h0 = (1.26 : ℝ) := rfl
  have hp : hplus = (1.3254 : ℝ) := rfl
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hpt : (tBox rootBox).mem (fun i => ![y1, y2, y3, y4, y5, y6] i) := by
    intro i
    fin_cases i <;>
      simp [tBox, rootBox, vec6, tQR, QR.toQ] <;> norm_num <;>
    constructor <;>
      linarith [hc, hp, hmn.1, hmn.2, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h]
  have h := covers_root (fun i => ![y1, y2, y3, y4, y5, y6] i) hpt
  have heq : {info["lhs_expr"]} = oxGenFCfg cfg (fun i => ![y1, y2, y3, y4, y5, y6] i) := by
    unfold oxGenFCfg oxGenF; simp [cfg, qrToQ, tQR, QR.toQ]; norm_num; try ring
  rw [heq]
  exact h

end {pkg}.Main
"""
    )
    main_path = out_dir / "Main.lean"
    emit.write_lean_file(main_path, main_src, forbid_heavy_imports=False)
    emitted_files.append(main_path)

    tot_lines = sum(sum(1 for _ in open(p, encoding="utf-8")) for p in emitted_files)
    tot_bytes = sum(p.stat().st_size for p in emitted_files)
    policy = emit.check_git_policy(len(emitted_files), tot_lines)

    if manifest_path is not None:
        rels = [str(p.relative_to(REPO_ROOT)) for p in emitted_files]
        emit.write_manifest(manifest_path, rels, REPO_ROOT)

    print(f"Generated {pkg} in {out_dir}:")
    print(f"  {len(emitted_files)} files ({num_shards} shards + Cfg + NegCtl + Main)")
    print(f"  {tot_lines} lines, {tot_bytes / 1024:.1f} KiB source, git_policy={policy}")
    print(f"  INPUT_SHA256={in_sha}")
    return {
        "pkg": pkg,
        "files": len(emitted_files),
        "shards": num_shards,
        "lines": tot_lines,
        "bytes": tot_bytes,
        "policy": policy,
        "input_sha256": in_sha,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Zero-Mathlib OxCompact Lean 4 emitter")
    ap.add_argument("--debt", required=True, help="Ox debt suffix, e.g. n2_i44")
    ap.add_argument("--tree-json", required=True, type=Path, help="M4b tree JSON path")
    ap.add_argument("--compact-json", required=True, type=Path, help="Compact 6-dih leaves JSON path")
    ap.add_argument(
        "--out-root",
        type=Path,
        default=REPO_ROOT / "lean" / "Kepler" / "Nli" / "OxCompact",
        help="Output root directory (default: lean/Kepler/Nli/OxCompact)",
    )
    ap.add_argument(
        "--nli-path",
        type=Path,
        default=REPO_ROOT / "lean" / "Kepler" / "Nli" / "Assembly" / "Nli.lean",
        help="Path to Nli.lean for verbatim statement parsing",
    )
    ap.add_argument("--pkg-prefix", default=DEFAULT_PKG_PREFIX)
    ap.add_argument("--shard-size", type=int, default=50)
    ap.add_argument("--batch-size", type=int, default=5)
    ap.add_argument("--manifest", type=Path, default=None)
    args = ap.parse_args()

    emit_debt(
        args.debt,
        args.tree_json,
        args.compact_json,
        args.out_root,
        nli_path=args.nli_path,
        pkg_prefix=args.pkg_prefix,
        shard_size=args.shard_size,
        batch_size=args.batch_size,
        manifest_path=args.manifest,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
