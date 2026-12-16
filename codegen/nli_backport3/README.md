# `codegen/nli_backport3/` — Stage 1 Polish Backport 3 Generators

Zero-Mathlib certificate generators for Stage 1 Polish Backport 3 (`polish-s1-backport3-sweep-w1`), built exclusively on existing clean engines (`BernPoly`, `FlatCore (flat56)`, `Has140`).

## Generators & Compact Seeds (`1.07 MB` total)

1. `emit_w0_flat56.py` + `seeds/w0_flat56_seeds.json` (`1.0 MB`):
   - Emits all 9 zero-Mathlib `FlatCore (flat56)` shards under `lean/Kepler/Nli/Backport3/W0/Cert*.lean` for the 5 Wave W0 LP inequalities (`3862621143 side`, `4667071578`, `181212899_1/3/5`).
2. `emit_poly_backport3.py`:
   - Emits `lean/Kepler/Nli/Backport3/Backport3PolyCore.lean` (zero-Mathlib, 12 `BernPoly` leaves covering `LP_5735387903`, 3 W0 `deltaY > 0` boxes, and `NliBanks2`: `BIX6652`, `BIX1738`, `BIX7080`, `TADIAMB`).
3. `emit_iyou_flat56.py` + `seeds/iyou_flat56_seeds.json` (`17 KB`):
   - Emits `IyouSharpV2Core.lean`, `IyouSharpV2Cert.lean` (zero-Mathlib, 33 leaves), and `IyouSharpV2Fold.lean` for `bank_TSKAJXYIYOUOBFsharpv2` (`100% Interval/Cases + CertTM + CertTMDiv2 + Hl23` extinction).
4. `emit_ixpotpa_flat56.py` + `seeds/ixpotpa_flat56_seeds.json` (`58 KB`):
   - Emits `IxpotpaFlat56Core.lean`, `IxpotpaFlat56Cert.lean` (zero-Mathlib, 232 3D leaves across 4 zones with `disj` + `symPrune`), and `IxpotpaFlat56Fold.lean` for `bank_IXPOTPA`.
5. `emit_has111.py`:
   - Reuses `codegen/nli_has140/emit_has140_has1.py` to emit `lean/Kepler/Nli/Backport3/Cert111.lean` (zero-Mathlib, 48 main + 5 sym leaves) for `T11_7550003505_1_1_1` (`35/35` `7550003505` triples on `Has140`, retiring `Has1Family`).

## Regeneration

From the repository root:

```bash
python3 codegen/nli_backport3/emit_w0_flat56.py --repo-root . --out-dir lean/Kepler/Nli/Backport3/W0
python3 codegen/nli_backport3/emit_poly_backport3.py --repo-root . --out-dir lean/Kepler/Nli/Backport3
python3 codegen/nli_backport3/emit_iyou_flat56.py --repo-root . --out-dir lean/Kepler/Nli/Backport3
python3 codegen/nli_backport3/emit_ixpotpa_flat56.py --repo-root . --out-dir lean/Kepler/Nli/Backport3
python3 codegen/nli_backport3/emit_has111.py --repo-root . --out-dir lean/Kepler/Nli/Backport3
shasum -a 256 -c codegen/nli_backport3/manifest_backport3.sha256
```
