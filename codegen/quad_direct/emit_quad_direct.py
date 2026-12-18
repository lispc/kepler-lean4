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
_LEAN_SUBDIR = "lean" if (REPO_ROOT / "lean").is_dir() else "src"
DEFAULT_OUT_DIR = REPO_ROOT / _LEAN_SUBDIR / "Kepler" / "Text" / "Local" / "QuadDirect" / "Shards"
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
            imp_lines.append(f"public import {BASE_NS}.CertCoreQuad")
        else:
            imp_lines.append(f"public import {SHARD_NS}.{imp}")
    dag = mod["dag"]
    ev = DAG_TO_DIRECT_EV[dag]
    sym = mod["sym"]

    body = [
        header.rstrip("\n"),
        "module",
        "",
        *imp_lines,
        "",
        "@[expose] public section",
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
        is_priv = it["v"] == "priv"
        bname = it["b"]
        tname = it["t"]
        cname = it["c"]
        body.append(f"noncomputable def {bname} : CBox6 := {fmt_box(it['box'])}")
        body.append(f"noncomputable def {tname} : LpTreeL2Plus := {rewrite_tree_direct(it['tree'])}")
        proof = it["p"]
        thm_prefix = "private " if is_priv else ""
        if proof[0] == "leaf":
            body.append(
                f"{thm_prefix}theorem {cname} : checkQuadTreeDirect {ev} {sym} {bname} {tname} = true := by decide +kernel"
            )
        elif proof[0] == "bisect":
            b1, b2, c1, c2 = proof[1]
            body.append(
                f"{thm_prefix}theorem {cname} : checkQuadTreeDirect {ev} {sym} {bname} {tname} = true :="
            )
            body.append(
                f"  checkQuadTreeDirect_bisect_eq {b1} {b2} (by decide +kernel) {c1} {c2}"
            )
        else:
            raise ValueError(f"Unknown proof kind: {proof[0]}")

    body.extend(["", f"end {BASE_NS}", ""])
    return "\n".join(body)


def pack_modules(modules: list[dict], max_items: int = 120, max_lines: int = 1800) -> list[dict]:
    """Merge consecutive sub-shards per DAG into ~20s/<=1800-LOC batches while keeping dispatcher names."""
    by_dag: dict[str, list[dict]] = {}
    dag_order: list[str] = []
    for mod in modules:
        d = mod["dag"]
        if d not in by_dag:
            by_dag[d] = []
            dag_order.append(d)
        by_dag[d].append(mod)

    packed: list[dict] = []
    for d in dag_order:
        grp = by_dag[d]
        subs = [m for m in grp if re.search(r"S\d+$", m["module"])]
        disps = [m for m in grp if m not in subs]
        if not subs:
            packed.extend(grp)
            continue

        base_name = re.sub(r"S\d+$", "", subs[0]["module"])
        merged_names: list[str] = []
        batches: list[list[dict]] = []
        cur_batch: list[dict] = []
        cur_items = 0
        cur_lines = 30
        for m in subs:
            n_it = len(m["items"])
            # Each leaf item = 3 lines, each bisect item = 4 lines
            est_lines = sum(3 if it["p"][0] == "leaf" else 4 for it in m["items"])
            if cur_batch and (cur_items + n_it > max_items or cur_lines + est_lines > max_lines):
                batches.append(cur_batch)
                cur_batch = []
                cur_items = 0
                cur_lines = 30
            cur_batch.append(m)
            cur_items += n_it
            cur_lines += est_lines
        if cur_batch:
            batches.append(cur_batch)

        for idx, b in enumerate(batches):
            mname = f"{base_name}S{idx}"
            merged_names.append(mname)
            items = [it for m in b for it in m["items"]]
            packed.append({
                "module": mname,
                "doc": f"Zero-Mathlib merged Flat56 shard {idx + 1}/{len(batches)} for `{base_name}` ({len(items)} items, {len(b)} raw shards).",
                "imports": ["CertCoreQuad"],
                "dag": b[0]["dag"],
                "sym": b[0]["sym"],
                "items": items,
            })

        for dp in disps:
            dp_copy = dict(dp)
            dp_copy["imports"] = ["CertCoreQuad"] + merged_names
            packed.append(dp_copy)

    return packed


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit zero-Mathlib QuadDirect Flat56 shards.")
    ap.add_argument("--seed", type=Path, default=DEFAULT_SEED, help="Input .json.gz seed path")
    ap.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR, help="Output shard directory")
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST, help="sha256 manifest path")
    ap.add_argument("--max-items", type=int, default=120, help="Max items per merged sub-shard")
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

    modules = pack_modules(data["modules"], max_items=args.max_items)
    expected_files = {f"{mod['module']}.lean" for mod in modules}
    if args.out_dir.is_dir():
        for old_p in sorted(args.out_dir.glob("*.lean")):
            if old_p.name not in expected_files:
                old_p.unlink()

    rel_paths: list[str] = []
    manifest_entries: list[str] = []
    total_lines = 0
    for mod in modules:
        src = render_module(mod, seed_sha)
        out_path = args.out_dir / f"{mod['module']}.lean"
        sha = emit.write_lean_file(
            out_path,
            src,
            max_lines=2000,
            require_header=True,
            forbid_heavy_imports=True,
        )
        rel = out_path.resolve().relative_to(REPO_ROOT.resolve()).as_posix()
        rel_paths.append(rel)
        canon_rel = "lean/Kepler/Text/Local/QuadDirect/Shards/" + out_path.name
        manifest_entries.append(f"{sha}  {canon_rel}\n")
        total_lines += src.count("\n")

    policy = emit.check_git_policy(len(rel_paths), total_lines)
    print(f"Emitted {len(rel_paths)} files ({total_lines} LOC, policy={policy}) into {args.out_dir}")

    if args.write_manifest:
        args.manifest.parent.mkdir(parents=True, exist_ok=True)
        args.manifest.write_text("".join(sorted(manifest_entries, key=lambda x: x.split(None, 1)[1])), encoding="utf-8")
        print(f"Wrote {len(manifest_entries)} sha256 entries to {args.manifest}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
