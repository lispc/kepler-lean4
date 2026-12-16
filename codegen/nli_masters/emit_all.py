#!/usr/bin/env python3
"""Portable one-shot emitter & SHA-256 manifest verifier for Kepler.Nli.Masters.Shards.

Emits all 58 zero-Mathlib shard files (36 RM1/RM2 + 22 Flat56 RM2/RM3b/RM5/TM1) from
the compact JSON seeds in `codegen/nli_masters/seeds/` and writes/verifies
`codegen/nli_masters/manifest_nli_masters.sha256`.
"""

from __future__ import annotations

import argparse
import hashlib
import subprocess
import sys
from pathlib import Path


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def write_manifest(out_dir: Path, manifest_path: Path, rel_prefix: str) -> int:
    files = sorted(out_dir.glob("*.lean"))
    lines = [f"{sha256_file(p)}  {rel_prefix}{p.name}" for p in files]
    manifest_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return len(files)


def verify_manifest(out_dir: Path, manifest_path: Path) -> tuple[int, list[str]]:
    errs: list[str] = []
    checked = 0
    for raw in manifest_path.read_text(encoding="utf-8").splitlines():
        raw = raw.strip()
        if not raw:
            continue
        expected, rel = raw.split(None, 1)
        p = out_dir / Path(rel).name
        if not p.is_file():
            errs.append(f"MISSING {p.name}")
            continue
        actual = sha256_file(p)
        if actual != expected:
            errs.append(f"MISMATCH {p.name}: expected {expected}, got {actual}")
        checked += 1
    return checked, errs


def main() -> int:
    here = Path(__file__).resolve().parent
    default_repo = here.parent.parent
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo-root", type=Path, default=default_repo)
    ap.add_argument("--seeds-dir", type=Path, default=here / "seeds")
    ap.add_argument("--out-dir", type=Path, default=None)
    ap.add_argument(
        "--manifest",
        type=Path,
        default=here / "manifest_nli_masters.sha256",
    )
    ap.add_argument("--write-manifest", action="store_true")
    ap.add_argument("--verify-only", action="store_true")
    ap.add_argument("--skip-verify", action="store_true")
    args = ap.parse_args()

    out_dir = args.out_dir or (args.repo_root / "lean" / "Kepler" / "Nli" / "Masters" / "Shards")
    out_dir.mkdir(parents=True, exist_ok=True)

    if not args.verify_only:
        subprocess.run(
            [
                sys.executable,
                str(here / "emit_rm1_rm2.py"),
                "--out-lean",
                str(out_dir.parents[3]),
                "--repo-root",
                str(args.repo_root),
            ],
            check=True,
        )
        subprocess.run(
            [
                sys.executable,
                str(here / "emit_flat56_masters.py"),
                "--seeds-dir",
                str(args.seeds_dir),
                "--out-dir",
                str(out_dir),
                "--repo-root",
                str(args.repo_root),
            ],
            check=True,
        )

    if args.write_manifest:
        n = write_manifest(out_dir, args.manifest, "lean/Kepler/Nli/Masters/Shards/")
        print(f"Wrote {args.manifest} ({n} shard files).")

    if not args.skip_verify and args.manifest.is_file():
        checked, errs = verify_manifest(out_dir, args.manifest)
        if errs:
            for e in errs:
                print(f"[FAIL] {e}", file=sys.stderr)
            return 1
        print(f"[PASS] Manifest verified 100% ({checked}/{checked} shard files).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
