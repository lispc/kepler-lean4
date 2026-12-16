#!/usr/bin/env python3
"""Zero-Mathlib Compact 3/4-gon `QuadDirect` Certificate Emitter.

Self-contained offline emitter for ALL 90 zero-Mathlib Flat56 certificate modules
(`CertIneq2`, `CertIneq4a`, `CertIneq4b`, `CertIneq5`, `CertIneq3`: 85 shards + 5
dispatchers, 8,037 Flat56 evals) closing the 4 proven 3/4-gon `JEJTVGB` contracts
(`std3`, `std4`, `quad_pro`, `quad_diag`) in True Standard Three with zero
variational calculus.

Reads the compact in-git seed `codegen/quad_direct/seeds/quad_direct_certs.json.gz`,
emits `lean/Kepler/Text/Local/QuadDirect/Shards/CertIneq*.lean` via `codegen/lib/emit.py`
with `forbid_heavy_imports=True`, and maintains `manifest_quad_direct.sha256`.
"""

from __future__ import annotations

import argparse
import gzip
import json
import re
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from codegen.lib import emit  # noqa: E402

GENERATOR_ID = "codegen/quad_direct/emit_quad_direct.py"
DEFAULT_SEED = SCRIPT_DIR / "seeds" / "quad_direct_certs.json.gz"
DEFAULT_OUT_DIR = REPO_ROOT / "lean" / "Kepler" / "Text" / "Local" / "QuadDirect" / "Shards"
DEFAULT_MANIFEST = SCRIPT_DIR / "manifest_quad_direct.sha256"

BASE_NS = "Kepler.Text.Local.QuadDirect"
SHARD_NS = "Kepler.Text.Local.QuadDirect.Shards"

DAG_TO_DIRECT_EV = {
    "mkIneq2G": "evIneq2",
    "mkIneq4aG": "evIneq4a",
    "mkIneq4bG": "evIneq4b",
    "mkIneq3G": "evIneq3",
    "mkIneq5G": "evIneq5",
}

_SQRT_SCALE = 1 << 20  # 1048576: tight (1e-6) single-word outward-rounded sqrt hints
_RE_QR = re.compile(r"⟨\((-?\d+)\s*:\s*Int\),\s*(\d+)⟩")
_RE_LEAF_TAGS_SQRTS = re.compile(
    r"(\.(?:k2t|quad|dualChol)\s+|"
    r"\.monoPin\s+\d+\s+(?:true|false)\s+|"
    r"\.concaveSplit\s+\d+\s+)"
    r"(\d+)\s*(\[[^\]]*\])"
)


def _shrink_sqrt_list(lst_str: str) -> str:
    pairs = _RE_QR.findall(lst_str)
    if len(pairs) != 4:
        return lst_str
    out = []
    for idx, (n_s, d_s) in enumerate(pairs):
        n = int(n_s)
        d = int(d_s)
        if d <= _SQRT_SCALE - 1:
            out.append(f"⟨({n} : Int), {d}⟩")
            continue
        den = d + 1
        # Indices 0, 2 are lower bounds (floor); indices 1, 3 are upper bounds (ceil)
        if idx in (0, 2):
            m = (n * _SQRT_SCALE) // den
        else:
            m = -((-n * _SQRT_SCALE) // den)
        out.append(f"⟨({m} : Int), {_SQRT_SCALE - 1}⟩")
    return "[" + ", ".join(out) + "]"


def rewrite_tree_direct(tree_str: str) -> str:
    """Shrink 10^12 sqrt hints to tight outward-rounded 2^20 single-word hints (preserving tags)."""
    def _sub(m: re.Match[str]) -> str:
        prefix, tags, sqrts = m.group(1), m.group(2), m.group(3)
        return f"{prefix}{tags} {_shrink_sqrt_list(sqrts)}"
    return _RE_LEAF_TAGS_SQRTS.sub(_sub, tree_str)


def fmt_qr(pair: list[int]) -> str:
    return f"⟨({pair[0]} : Int), {pair[1]}⟩"


def fmt_box(box: list[list[int]]) -> str:
    lo = " ".join(fmt_qr(p) for p in box[:6])
    hi = " ".join(fmt_qr(p) for p in box[6:])
    return f"{{ lo := vec6 {lo}, hi := vec6 {hi} }}"


def render_module(mod: dict, seed_sha: str) -> str:
    header = emit.make_header(GENERATOR_ID, seed_sha, note=mod["doc"])
    imp_lines = []
    for imp in mod["imports"]:
        if imp == "CertCoreQuad":
            imp_lines.append(f"import {BASE_NS}.CertCoreQuad")
        else:
            imp_lines.append(f"import {SHARD_NS}.{imp}")
    dag = mod["dag"]
    ev = DAG_TO_DIRECT_EV[dag]
    sym = mod["sym"]

    body = [
        header.rstrip("\n"),
        *imp_lines,
        "",
        f"namespace {BASE_NS}",
        "",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (CBox6 vec6)",
        "open Kepler.Nli.Engines.LpCompact",
        "",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 2000000",
        "",
    ]

    for it in mod["items"]:
        prefix = "private " if it["v"] == "priv" else ""
        bname = it["b"]
        tname = it["t"]
        cname = it["c"]
        body.append(f"{prefix}noncomputable def {bname} : CBox6 := {fmt_box(it['box'])}")
        body.append(f"{prefix}noncomputable def {tname} : LpTreeL2Plus := {rewrite_tree_direct(it['tree'])}")
        proof = it["p"]
        if proof[0] == "leaf":
            body.append(
                f"{prefix}theorem {cname} : checkQuadTreeDirect {ev} {sym} {bname} {tname} = true := by decide +kernel"
            )
        elif proof[0] == "bisect":
            b1, b2, c1, c2 = proof[1]
            body.append(
                f"{prefix}theorem {cname} : checkQuadTreeDirect {ev} {sym} {bname} {tname} = true :="
            )
            body.append(
                f"  checkQuadTreeDirect_bisect_eq {b1} {b2} (by decide +kernel) {c1} {c2}"
            )
        else:
            raise ValueError(f"Unknown proof kind: {proof[0]}")

    body.extend(["", f"end {BASE_NS}", ""])
    return "\n".join(body)


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit zero-Mathlib QuadDirect Flat56 shards.")
    ap.add_argument("--seed", type=Path, default=DEFAULT_SEED, help="Input .json.gz seed path")
    ap.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR, help="Output shard directory")
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST, help="sha256 manifest path")
    ap.add_argument("--write-manifest", action="store_true", help="Write manifest after emitting")
    ap.add_argument("--check-manifest", action="store_true", help="Only verify existing files against manifest")
    args = ap.parse_args()

    if args.check_manifest:
        checked, errs = emit.verify_manifest(args.manifest, REPO_ROOT)
        if errs:
            for e in errs[:20]:
                print(f"[FAIL] {e}", file=sys.stderr)
            print(f"MANIFEST CHECK FAIL ({len(errs)} errors across {checked} checked)", file=sys.stderr)
            return 1
        print(f"MANIFEST CHECK PASS ({checked} files verified against {args.manifest.relative_to(REPO_ROOT)})")
        return 0

    seed_sha = emit.sha256_file(args.seed)
    with gzip.open(args.seed, "rb") as gz:
        data = json.loads(gz.read().decode("utf-8"))

    modules = data["modules"]
    rel_paths: list[str] = []
    total_lines = 0
    for mod in modules:
        src = render_module(mod, seed_sha)
        out_path = args.out_dir / f"{mod['module']}.lean"
        emit.write_lean_file(
            out_path,
            src,
            max_lines=2000,
            require_header=True,
            forbid_heavy_imports=True,
        )
        rel = out_path.resolve().relative_to(REPO_ROOT.resolve()).as_posix()
        rel_paths.append(rel)
        total_lines += src.count("\n")

    policy = emit.check_git_policy(len(rel_paths), total_lines)
    print(f"Emitted {len(rel_paths)} files ({total_lines} LOC, policy={policy}) into {args.out_dir}")

    if args.write_manifest:
        n = emit.write_manifest(args.manifest, rel_paths, REPO_ROOT)
        print(f"Wrote {n} sha256 entries to {args.manifest}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
