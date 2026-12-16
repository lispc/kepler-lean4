#!/usr/bin/env python3
"""ADR-10 unified entry script for `nli_t11_direct` (closes ALL 20 remaining T11-direct debts).

Runs all 5 sub-generators in order and refreshes `manifest_t11_direct.sha256`:
  1. `gen_a2c.py`         -> Batch A2c (Wave P1b taudD1numX: 1347067436, 6877738680)
  2. `gen_mono_certs.py`  -> 49 1-leaf BernPoly monotonicity/barrier certs (`MonoPolyCerts.lean`)
  3. `gen_a2a.py`         -> Batch A2a (7796879304 Padé1 StripB + Poly1V2/Poly2V2; 5202826650_a is 0-leaf)
  4. `gen_a2b.py`         -> Batch A2b core (Group 2/3/4a/4c + 9563d C1)
  5. `gen_a2b_extra.py`   -> Batch A2b airtight extras (3603D4, 5541D4, 6833B, 1586V2, 9563dDeriv*, 9563dV2B*)
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO))

from codegen.lib import emit

OUT_DIR = REPO / "lean" / "Kepler" / "Nli" / "T11Direct"
MANIFEST = HERE / "manifest_t11_direct.sha256"


def generated_files() -> list[Path]:
    pats = ["Cert*.lean", "Taud*Polys.lean", "MonoPolyCerts.lean"]
    fs: list[Path] = []
    for pat in pats:
        fs.extend(OUT_DIR.glob(pat))
    return sorted(set(fs))


def write_manifest() -> None:
    fs = generated_files()
    rels = [str(p.relative_to(REPO)) for p in fs]
    emit.write_manifest(MANIFEST, rels, REPO)
    print(f"Wrote {MANIFEST} ({len(fs)} generated files).")


def main() -> None:
    if "--manifest-only" in sys.argv:
        write_manifest()
        return
    for script in ["gen_a2c.py", "gen_mono_certs.py", "gen_a2a.py", "gen_a2b.py", "gen_a2b_extra.py"]:
        print(f"=== Running {script} ===", flush=True)
        subprocess.run([sys.executable, str(HERE / script)], check=True)
    if "--write-manifest" in sys.argv:
        write_manifest()
    elif "--skip-verify" not in sys.argv:
        chk, errs = emit.verify_manifest(MANIFEST, REPO)
        if errs:
            raise SystemExit(f"Manifest verification FAILED ({len(errs)} errors): {errs[:5]}")
        print(f"Verified {MANIFEST} ({chk} files OK).")


if __name__ == "__main__":
    main()
