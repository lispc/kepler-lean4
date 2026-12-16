#!/usr/bin/env python3
"""Production Zero-Mathlib Wave B Ox Emitter (`codegen/nli_ox_compact/emit_ox_waveB.py`)
for ALL 38 Wave B Ox Open Debts (11 `W1_F4` + 21 `W2_F3` + 6 `W0_L0`, zero cross-wave deps!).

Architecture (strict ADR-10 Zero-Mathlib Core/Sound split; zero conflict with `WaveA/`):
  1. `Kepler.Nli.OxCompact.WaveB.DerivExtCore` (zero-Mathlib) + `DerivExt`:
     - Extends landed `Y4MonoCore`/`Y4Mono` with linear-region `d4Lin` (`lmMask 3 = true`)
       and `d1Lin` (`lmMask 0 = true`) Schläfli derivative checkers + MVT pinning +
       universal `dXPartY4_pos_wingSlab`, `dXPartY2_pos_y1ge252`, `dXPartY2_pos_y4ge223`,
       `oxDeriv2_mono_Bb`, `oxDerivD4Lin_mono_B`, and 4 kernel negative controls.
  2. `Kepler.Nli.OxCompact.WaveB.SharedDeriv`:
     - `Cfg.lean` + zero-Mathlib shards (`<= 48` leaves/shard, `forbid_heavy_imports=True`,
       `noncomputable def`) + `Main.lean` proving all 25 shared derivative certificates
       (5 `d4Lin` + 2 `d1` + 18 `d2`) reused across all 32 active debts.
  3. `Kepler.Nli.OxCompact.WaveB.Ox<debt>` for all 32 active debts + 6 zero-leaf L0 dominance debts:
     - Active debts: `Cfg.lean` + `Shard00..NN.lean` (`<= 48` leaves/shard, zero-Mathlib) + `Main.lean`
       combining 7 canonical V4 wing-slab orbits (with optional per-orbit `y4`/`y1` MVT pinning)
       and root pinning to prove the verbatim `Nli.lean` theorem.
     - 6 L0 debts (`n2_i8, n2_i10, n2_i37, n1_i35, n1_i34, n1_i6`): 0-leaf 6-line `linarith`
       `Main.lean` directly from their in-wave dominating source.
  4. `Kepler.Nli.OxCompact.WaveB.CloseWaveB`:
     - Single unified import aggregator for `Nli.lean` (1 import line + 38 1-line delegations).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(HERE))

from codegen.lib import emit  # noqa: E402
from emit_ox_compact import (  # noqa: E402
    box_lit,
    leaf_lit,
    parse_ox_debt_from_nli,
    qr_lit,
    vec6_lit,
)

GENERATOR_ID = "codegen/nli_ox_compact/emit_ox_waveB.py"
ENGINE_MOD = "Kepler.Nli.Engines.OxCompact"
PKG_PREFIX = "Kepler.Nli.OxCompact.WaveB"
NLI_PATH = REPO_ROOT / "lean/Kepler/Nli/Assembly/Nli.lean"

WING_ORBITS = [
    ("0R", False, False, False, False),
    ("1R", True,  False, False, False),
    ("2a", True,  True,  False, False),
    ("2b", True,  False, True,  False),
    ("2c", True,  False, False, True),
    ("3R", True,  True,  True,  False),
    ("4R", True,  True,  True,  True),
]


def bool_str(b: bool) -> str:
    return "true" if b else "false"


def cfg_lit(g_half: bool, has_bump: bool, lm_mask: list[bool], cB: F, cA: F, cBb: F, cC: F) -> str:
    lm = vec6_lit([bool_str(x) for x in lm_mask])
    return f"⟨{bool_str(g_half)}, {bool_str(has_bump)}, {lm}, {qr_lit(cB)}, {qr_lit(cA)}, {qr_lit(cBb)}, {qr_lit(cC)}⟩"


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def render_tree(node: dict, depth: int = 0) -> str:
    if node["kind"] == "cert":
        return f"(.cert {node['idx']})"
    if node["kind"] == "mirror":
        return f"(.mirror ⟨{node['perm']}, by decide⟩ {node['idx']})"
    d = node["dim"]
    c = qr_lit(node["cut"])
    L = render_tree(node["l"], depth + 1)
    R = render_tree(node["r"], depth + 1)
    if depth <= 3:
        ind = "  " * (depth + 1)
        return f"(.node {d} {c}\n{ind}{L}\n{ind}{R})"
    return f"(.node {d} {c} {L} {R})"


def emit_or_rcases(var: str, n: int) -> list[str]:
    """Generate `rcases hb with ...` lines for a left-associated `++` of `n >= 2` shard batch lists."""
    assert n >= 2
    # `s0 ++ s1 ++ s2` parses as `(s0 ++ s1) ++ s2` in Lean (`List.append` is left-associative!)
    # `simp only [..., List.mem_append] at hb` gives `(((h0 ∨ h1) ∨ h2) ∨ ...)`
    # Pattern for left-nested Or of n branches:
    pat = "h0"
    for i in range(1, n):
        pat = f"({pat} | h{i})" if i < n - 1 else f"{pat} | h{i}"
    return [pat]


def emit_shared_deriv(certs_dir: Path, out_src: Path, shared_keys: list[str]) -> dict:
    pkg = f"{PKG_PREFIX}.SharedDeriv"
    out_dir = out_src / "SharedDeriv"
    out_dir.mkdir(parents=True, exist_ok=True)

    solved = {}
    for key in shared_keys:
        solved[key] = json.loads((certs_dir / f"shared_{key}.json").read_text())

    in_sha = sha256_str(json.dumps({k: solved[k]["cert_leaves"] for k in shared_keys}, sort_keys=True))
    hdr = emit.make_header(GENERATOR_ID, in_sha, note="Zero-Mathlib shared Schläfli derivative certs for Wave B (38 Ox debts)")

    # 1. SharedDeriv/Cfg.lean (ZERO-MATHLIB)
    cfg_lines = [
        hdr.rstrip("\n"),
        f"/- {pkg}.Cfg — Zero-Mathlib shared derivative configurations and boxes for Wave B. -/",
        f"import {PKG_PREFIX}.DerivExtCore",
        "",
        f"namespace {pkg}",
        "",
        f"open {ENGINE_MOD}",
        f"open {PKG_PREFIX}",
        "",
        "set_option autoImplicit false",
        "",
        "noncomputable def wideWingSlabBox : CBox6 :=",
        f"  {box_lit([F('2.463'), F(2), F(2), F(2), F(2), F(2)], [F('2.6508'), F('2.30'), F('2.464'), F('2.6508'), F('2.464'), F('2.464')])}",
        "",
        "noncomputable def wideY1Ge252Box : CBox6 :=",
        f"  {box_lit([F('2.52'), F(2), F(2), F(2), F(2), F(2)], [F('2.6508'), F('2.464'), F('2.464'), F('2.6508'), F('2.464'), F('2.464')])}",
        "",
        "noncomputable def wideY4Ge223Box : CBox6 :=",
        f"  {box_lit([F('2.463'), F(2), F(2), F('2.23'), F(2), F(2)], [F('2.6508'), F('2.464'), F('2.464'), F('2.6508'), F('2.464'), F('2.464')])}",
        "",
    ]
    for key in shared_keys:
        sd = solved[key]
        cfg_lines.append(f"noncomputable def cfg_{key} : OxDebtCfg :=")
        cfg_lines.append(f"  {cfg_lit(sd['g_half'], sd['has_bump'], sd['lm'], F(sd['cB']), F(sd['cA']), F(sd['cBb']), F(0))}")
        cfg_lines.append(f"noncomputable def box_{key} : CBox6 :=")
        cfg_lines.append(f"  {box_lit([F(x) for x in sd['root_lo']], [F(x) for x in sd['root_hi']])}")
        cfg_lines.append("")
    cfg_lines.append(f"end {pkg}\n")
    emit.write_lean_file(out_dir / "Cfg.lean", "\n".join(cfg_lines), forbid_heavy_imports=True)

    # 2. Zero-Mathlib shards (<= 48 leaves/shard, batches of <= 5 leaves)
    all_shard_mods: list[str] = []
    per_key_shards: dict[str, list[str]] = {}
    SHARD_MAX = 48
    for key in shared_keys:
        sd = solved[key]
        lpre = sd["lpre"]
        mode = sd["mode"]
        leaves = sd["cert_leaves"]
        n_sh = max(1, (len(leaves) + SHARD_MAX - 1) // SHARD_MAX)
        # Evenly balance shard sizes!
        ssize = (len(leaves) + n_sh - 1) // n_sh
        snames = []
        chk_fn = "checkDerivExtBatch" if mode in ("d4Lin", "d1Lin") else "checkDerivBatch"
        for si in range(n_sh):
            sname = lpre if n_sh == 1 else f"{lpre}_{si:02d}"
            snames.append(sname)
            all_shard_mods.append(sname)
            chunk = leaves[si * ssize : (si + 1) * ssize]
            batches = [chunk[i : i + 5] for i in range(0, len(chunk), 5)]
            lines = [
                hdr.rstrip("\n"),
                f"/- {pkg}.{sname} — Zero-Mathlib Wave B derivative shard ({len(chunk)} cert leaves, mode `.{mode}`). -/",
                f"import {pkg}.Cfg",
                "",
                f"namespace {pkg}.{sname}",
                "",
                f"open {ENGINE_MOD}",
                f"open {PKG_PREFIX}",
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
                lines.append(f"theorem ok{bi} : {chk_fn} .{mode} cfg_{key} box_{key} b{bi} = true := by decide +kernel")
                lines.append("")
            blist = ", ".join(f"b{bi}" for bi in range(len(batches)))
            lines.append(f"noncomputable def batches : List (List CompactLeaf) := [{blist}]")
            lines.append("")
            lines.append(f"theorem shard_ok : ∀ b ∈ batches, {chk_fn} .{mode} cfg_{key} box_{key} b = true := by")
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
            lines.append(f"end {pkg}.{sname}\n")
            emit.write_lean_file(out_dir / f"{sname}.lean", "\n".join(lines), forbid_heavy_imports=True)
        per_key_shards[key] = snames

    # 3. SharedDeriv/Main.lean
    imp_lines = "\n".join(f"import {pkg}.{s}" for s in all_shard_mods)
    main_lines = [
        hdr.rstrip("\n"),
        f"/- {pkg}.Main — Reusable Euclidean-Schläfli derivative positivity theorems for all 38 Wave B debts. -/",
        f"import {PKG_PREFIX}.DerivExt",
        f"import {pkg}.Cfg",
        imp_lines,
        "",
        f"namespace {pkg}.Main",
        "",
        f"open {ENGINE_MOD}",
        f"open {PKG_PREFIX}",
        "open Kepler.Geom Kepler.Text Kepler.Text.TaylorSecond.NLI6",
        "open Kepler.Text.TaylorSecond.Wt0Jet (QR)",
        "open Kepler.OxIslandBridge (tQR)",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 500000",
        "set_option maxHeartbeats 0",
        "",
        "private theorem wideWingSlabBox_bounds {x : Fin 6 → ℝ} (hx : (tBox wideWingSlabBox).mem x) :",
        "    ((2463 : ℝ) / 1000 ≤ x 0 ∧ x 0 ≤ 26508 / 10000) ∧",
        "    ((2 : ℝ) ≤ x 1 ∧ x 1 ≤ 230 / 100) ∧ ((2 : ℝ) ≤ x 2 ∧ x 2 ≤ 2464 / 1000) ∧",
        "    ((2 : ℝ) ≤ x 3 ∧ x 3 ≤ 26508 / 10000) ∧",
        "    ((2 : ℝ) ≤ x 4 ∧ x 4 ≤ 2464 / 1000) ∧ ((2 : ℝ) ≤ x 5 ∧ x 5 ≤ 2464 / 1000) := by",
        "  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5",
        "  simp only [tBox, wideWingSlabBox, vec6, tQR, QR.toQ] at h0 h1 h2 h3 h4 h5",
        "  norm_num at h0 h1 h2 h3 h4 h5",
        "  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩",
        "",
        "private theorem wideY1Ge252Box_bounds {x : Fin 6 → ℝ} (hx : (tBox wideY1Ge252Box).mem x) :",
        "    ((252 : ℝ) / 100 ≤ x 0 ∧ x 0 ≤ 26508 / 10000) ∧",
        "    ((2 : ℝ) ≤ x 1 ∧ x 1 ≤ 2464 / 1000) ∧ ((2 : ℝ) ≤ x 2 ∧ x 2 ≤ 2464 / 1000) ∧",
        "    ((2 : ℝ) ≤ x 3 ∧ x 3 ≤ 26508 / 10000) ∧",
        "    ((2 : ℝ) ≤ x 4 ∧ x 4 ≤ 2464 / 1000) ∧ ((2 : ℝ) ≤ x 5 ∧ x 5 ≤ 2464 / 1000) := by",
        "  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5",
        "  simp only [tBox, wideY1Ge252Box, vec6, tQR, QR.toQ] at h0 h1 h2 h3 h4 h5",
        "  norm_num at h0 h1 h2 h3 h4 h5",
        "  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩",
        "",
        "private theorem wideY4Ge223Box_bounds {x : Fin 6 → ℝ} (hx : (tBox wideY4Ge223Box).mem x) :",
        "    ((2463 : ℝ) / 1000 ≤ x 0 ∧ x 0 ≤ 26508 / 10000) ∧",
        "    ((2 : ℝ) ≤ x 1 ∧ x 1 ≤ 2464 / 1000) ∧ ((2 : ℝ) ≤ x 2 ∧ x 2 ≤ 2464 / 1000) ∧",
        "    ((223 : ℝ) / 100 ≤ x 3 ∧ x 3 ≤ 26508 / 10000) ∧",
        "    ((2 : ℝ) ≤ x 4 ∧ x 4 ≤ 2464 / 1000) ∧ ((2 : ℝ) ≤ x 5 ∧ x 5 ≤ 2464 / 1000) := by",
        "  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5",
        "  simp only [tBox, wideY4Ge223Box, vec6, tQR, QR.toQ] at h0 h1 h2 h3 h4 h5",
        "  norm_num at h0 h1 h2 h3 h4 h5",
        "  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩",
        "",
        "theorem dXPartY4_pos_of_sub {box : CBox6} (hsub : boxSubB box wideWingSlabBox = true) :",
        "    ∀ x, (tBox box).mem x → 0 < dXPartY 4 x := by",
        "  intro x hx",
        "  have ⟨h0, h1, h2, h3, h4, h5⟩ := wideWingSlabBox_bounds (boxSubB_mem hsub hx)",
        "  exact dXPartY4_pos_wingSlab h0.1 h0.2 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2",
        "",
        "theorem dXPartY2_pos_y1ge252_of_sub {box : CBox6} (hsub : boxSubB box wideY1Ge252Box = true) :",
        "    ∀ x, (tBox box).mem x → 0 < dXPartY 2 x := by",
        "  intro x hx",
        "  have ⟨h0, h1, h2, h3, h4, h5⟩ := wideY1Ge252Box_bounds (boxSubB_mem hsub hx)",
        "  exact dXPartY2_pos_y1ge252 h0.1 h0.2 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2",
        "",
        "theorem dXPartY2_pos_y4ge223_of_sub {box : CBox6} (hsub : boxSubB box wideY4Ge223Box = true) :",
        "    ∀ x, (tBox box).mem x → 0 < dXPartY 2 x := by",
        "  intro x hx",
        "  have ⟨h0, h1, h2, h3, h4, h5⟩ := wideY4Ge223Box_bounds (boxSubB_mem hsub hx)",
        "  exact dXPartY2_pos_y4ge223 h0.1 h0.2 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2",
        "",
        "theorem upsX105_pos_of_sub {box : CBox6} (hsub : boxSubB box wideWingSlabBox = true) :",
        "    ∀ x, (tBox box).mem x → 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) := by",
        "  intro x hx",
        "  have ⟨h0, h1, _, _, _, h5⟩ := wideWingSlabBox_bounds (boxSubB_mem hsub hx)",
        "  rw [← upsX_sq_heron]",
        "  have p1 : (0 : ℝ) < x 1 + x 0 + x 5 := by linarith",
        "  have p2 : (0 : ℝ) < x 1 + x 0 - x 5 := by linarith",
        "  have p3 : (0 : ℝ) < x 1 + x 5 - x 0 := by linarith",
        "  have p4 : (0 : ℝ) < x 0 + x 5 - x 1 := by linarith",
        "  positivity",
        "",
    ]

    for key in shared_keys:
        sd = solved[key]
        mode = sd["mode"]
        use_v4 = sd["use_v4"]
        snames = per_key_shards[key]
        chk_fn = "checkDerivExtBatch" if mode in ("d4Lin", "d1Lin") else "checkDerivBatch"
        bcat = " ++ ".join(f"{pkg}.{s}.batches" for s in snames)
        tree_expr = render_tree(sd["tree"])
        main_lines.append(f"noncomputable def batches_{key} : List (List CompactLeaf) := {bcat}")
        main_lines.append(f"noncomputable def tree_{key} : CompactTree :=")
        main_lines.append(f"  {tree_expr}")
        main_lines.append(f"theorem hrootB_{key} : checkDerivRootB cfg_{key} box_{key} = true := by decide +kernel")
        if use_v4:
            main_lines.append(f"theorem htree_{key} : checkCompactTree ((batches_{key}.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) box_{key} tree_{key} = true := by decide +kernel")
        else:
            main_lines.append(f"theorem htree_{key} : checkPlainTree ((batches_{key}.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) box_{key} tree_{key} = true := by decide +kernel")
        main_lines.append(f"theorem hbatches_{key} : ∀ b ∈ batches_{key}, {chk_fn} .{mode} cfg_{key} box_{key} b = true := by")
        if len(snames) == 1:
            main_lines.append(f"  exact {pkg}.{snames[0]}.shard_ok")
        else:
            main_lines.append("  intro b hb")
            main_lines.append(f"  simp only [batches_{key}, List.mem_append] at hb")
            pat = emit_or_rcases("hb", len(snames))[0]
            main_lines.append(f"  rcases hb with {pat}")
            for si, sn in enumerate(snames):
                main_lines.append(f"  · exact {pkg}.{sn}.shard_ok b h{si}")
        if mode in ("d4Lin", "d1Lin"):
            main_lines.append(f"theorem {key}_pos : ∀ x, (tBox box_{key}).mem x → 0 < oxDerivExtTarget .{mode} cfg_{key} x :=")
            main_lines.append(f"  oxDerivExtV4_pos_of_compact .{mode} cfg_{key} box_{key} ⟨rfl, rfl, rfl⟩ batches_{key} tree_{key} hrootB_{key} hbatches_{key} htree_{key}")
        elif mode == "d1":
            main_lines.append(f"theorem {key}_pos : ∀ x, (tBox box_{key}).mem x → 0 < oxDerivTarget .d1 cfg_{key} x :=")
            main_lines.append(f"  oxDerivV4_pos_of_compact .d1 (Or.inr (Or.inr rfl)) cfg_{key} box_{key} ⟨rfl, rfl, rfl⟩ batches_{key} tree_{key} hrootB_{key} hbatches_{key} htree_{key}")
        elif mode == "d2":
            main_lines.append(f"theorem hsub_{key} : boxSubB box_{key} wideWingSlabBox = true := by decide +kernel")
            main_lines.append(f"theorem {key}_pos : ∀ x, (tBox box_{key}).mem x → 0 < oxDerivTarget .d2 cfg_{key} x :=")
            main_lines.append(f"  oxDeriv2_pos_of_compact cfg_{key} box_{key} (dXPartY4_pos_of_sub hsub_{key}) batches_{key} tree_{key} hrootB_{key} hbatches_{key} htree_{key}")
        main_lines.append("")

    main_lines.append(f"end {pkg}.Main\n")
    emit.write_lean_file(out_dir / "Main.lean", "\n".join(main_lines), forbid_heavy_imports=False)
    return {"shards": all_shard_mods}


def emit_active_debt(certs_dir: Path, out_src: Path, debt: str, info: dict) -> dict:
    cert = json.loads((certs_dir / f"debt_{debt}.json").read_text())
    lm = cert["lm"]
    cut = F(cert["cut"])
    pin_y4_root = cert["pin_y4_root"]
    pin_y1_root = cert["pin_y1_root"]
    d4_ref = cert["d4_ref"]
    d1_ref = cert["d1_ref"]
    d2_ref = cert["d2_ref"]
    d2_mono_kind = cert["d2_mono_kind"]
    orbits = cert["orbits"]

    mod_leaf = f"Ox{debt}"
    pkg = f"{PKG_PREFIX}.{mod_leaf}"
    out_dir = out_src / mod_leaf
    out_dir.mkdir(parents=True, exist_ok=True)

    in_sha = sha256_str((certs_dir / f"debt_{debt}.json").read_text() + info["stmt"])
    hdr = emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib Wave B W7+Schläfli package for nliOx3q1h_{debt}")

    # 1. Cfg.lean (ZERO-MATHLIB)
    face_expr = "rootBox"
    if pin_y4_root:
        face_expr = f"pinLoBox ({face_expr}) 3"
    if pin_y1_root:
        face_expr = f"pinLoBox ({face_expr}) 0"

    cfg_lines = [
        hdr.rstrip("\n"),
        f"/- {pkg}.Cfg — Zero-Mathlib debt config, face box, and 7 V4 wing-slab orbit boxes for `nliOx3q1h_{debt}`. -/",
        f"import {PKG_PREFIX}.DerivExtCore",
        "",
        f"namespace {pkg}",
        "",
        f"open {ENGINE_MOD}",
        f"open {PKG_PREFIX}",
        "",
        "set_option autoImplicit false",
        "",
        "noncomputable def cfg : OxDebtCfg :=",
        f"  {cfg_lit(info['g_half'], info['has_bump'], lm, info['cB'], info['cA'], info['cBb'], info['cC'])}",
        "",
        "noncomputable def rootBox : CBox6 :=",
        f"  {box_lit(info['root_lo'], info['root_hi'])}",
        "",
        f"noncomputable def faceBox : CBox6 := {face_expr}",
        "",
        f"noncomputable def wingCut : OxI.QR := {qr_lit(cut)}",
        "",
    ]
    for ob in orbits:
        oname = ob["oname"]
        m1, m2, m4, m5 = ob["mask"]
        cfg_lines.append(f"noncomputable def orb_{oname} : CBox6 := wingOrbitBox faceBox wingCut {bool_str(m1)} {bool_str(m2)} {bool_str(m4)} {bool_str(m5)}")
        if ob["kind"] == "pin_y4":
            cfg_lines.append(f"noncomputable def orb_{oname}_f : CBox6 := pinLoBox orb_{oname} 3")
        elif ob["kind"] == "pin_y1":
            cfg_lines.append(f"noncomputable def orb_{oname}_f : CBox6 := pinLoBox orb_{oname} 0")
        elif ob["kind"] == "pin_y4_y1":
            cfg_lines.append(f"noncomputable def orb_{oname}_p4 : CBox6 := pinLoBox orb_{oname} 3")
            cfg_lines.append(f"noncomputable def orb_{oname}_f : CBox6 := pinLoBox orb_{oname}_p4 0")
    cfg_lines.append("")
    cfg_lines.append(f"end {pkg}\n")
    emit.write_lean_file(out_dir / "Cfg.lean", "\n".join(cfg_lines), forbid_heavy_imports=True)

    # 2. Collect ALL leaf batches (F leaves + per-orbit d4 leaves + per-orbit d1 leaves)
    # Each item: (tag, box_name, chk_expr_prefix, bi, leaf_list)
    #   tag is used to group refs back to orbit: (oname, "f" | "d4" | "d1")
    all_batches: list[tuple[tuple[str, str], str, str, int, list[dict]]] = []
    for ob in orbits:
        oname = ob["oname"]
        kind = ob["kind"]
        f_box = f"orb_{oname}" if kind == "raw" else f"orb_{oname}_f"
        f_lvs = ob["f_res"]["cert_leaves"]
        for bi, start in enumerate(range(0, len(f_lvs), 5)):
            all_batches.append(((oname, "f"), f_box, f"checkLeafBatch cfg {f_box}", bi, f_lvs[start : start + 5]))
        if ob["d4_res"]:
            d4_mode = ob["d4_mode"]
            chk = f"checkDerivExtBatch .{d4_mode}" if d4_mode in ("d4Lin", "d1Lin") else f"checkDerivBatch .{d4_mode}"
            d4_lvs = ob["d4_res"]["cert_leaves"]
            for bi, start in enumerate(range(0, len(d4_lvs), 5)):
                all_batches.append(((oname, "d4"), f"orb_{oname}", f"{chk} cfg orb_{oname}", bi, d4_lvs[start : start + 5]))
        if ob["d1_res"]:
            d1_mode = ob["d1_mode"]
            chk = f"checkDerivExtBatch .{d1_mode}" if d1_mode in ("d4Lin", "d1Lin") else f"checkDerivBatch .{d1_mode}"
            d1_box = f"orb_{oname}_p4" if kind == "pin_y4_y1" else f"orb_{oname}"
            d1_lvs = ob["d1_res"]["cert_leaves"]
            for bi, start in enumerate(range(0, len(d1_lvs), 5)):
                all_batches.append(((oname, "d1"), d1_box, f"{chk} cfg {d1_box}", bi, d1_lvs[start : start + 5]))

    # Pack into shards of <= 48 leaves
    shards: list[list[tuple[tuple[str, str], str, str, int, list[dict]]]] = []
    cur_sh = []
    cur_cnt = 0
    for item in all_batches:
        sz = len(item[4])
        if cur_sh and cur_cnt + sz > 48:
            shards.append(cur_sh)
            cur_sh = []
            cur_cnt = 0
        cur_sh.append(item)
        cur_cnt += sz
    if cur_sh:
        shards.append(cur_sh)

    shard_names: list[str] = []
    refs_map: dict[tuple[str, str], list[tuple[str, str, str]]] = {}
    for si, sh_items in enumerate(shards):
        sname = f"Shard{si:02d}"
        shard_names.append(sname)
        n_lvs = sum(len(x[4]) for x in sh_items)
        lines = [
            hdr.rstrip("\n"),
            f"/- {pkg}.{sname} — Zero-Mathlib Wave B leaf shard ({n_lvs} cert leaves). -/",
            f"import {pkg}.Cfg",
            "",
            f"namespace {pkg}.{sname}",
            "",
            f"open {ENGINE_MOD}",
            f"open {PKG_PREFIX}",
            "",
            "set_option autoImplicit false",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            "",
        ]
        for (oname, role), box_name, chk_prefix, bi, lvs in sh_items:
            bname = f"b_{oname}_{role}_{bi}"
            okname = f"ok_{oname}_{role}_{bi}"
            refs_map.setdefault((oname, role), []).append((sname, bname, okname))
            lines.append(f"noncomputable def {bname} : List CompactLeaf := [")
            lines.append(",\n".join(leaf_lit(lf) for lf in lvs))
            lines.append("]")
            lines.append(f"theorem {okname} : {chk_prefix} {bname} = true := by decide +kernel")
            lines.append("")
        lines.append(f"end {pkg}.{sname}\n")
        emit.write_lean_file(out_dir / f"{sname}.lean", "\n".join(lines), forbid_heavy_imports=True)

    # 3. Main.lean
    sh_imports = "\n".join(f"import {pkg}.{s}" for s in shard_names)
    main_lines = [
        hdr.rstrip("\n"),
        f"/- {pkg}.Main — Compact Wave B end-to-end proof of `nliOx3q1h_{debt}` ({cert['tot_cert']} cert leaves). -/",
        f"import {PKG_PREFIX}.DerivExt",
        f"import {PKG_PREFIX}.SharedDeriv.Main",
        f"import {pkg}.Cfg",
        sh_imports,
        "import Kepler.Nli.Banks.Rest.NliBanks17",
        "",
        f"namespace {pkg}.Main",
        "",
        f"open {ENGINE_MOD}",
        f"open {PKG_PREFIX}",
        f"open {PKG_PREFIX}.SharedDeriv",
        f"open {PKG_PREFIX}.SharedDeriv.Main",
        "open Kepler.Geom Kepler.Text Kepler.Text.Fan",
        "open Kepler.Text.TaylorSecond.NLI6",
        "open Kepler.Text.TaylorSecond.Wt0Jet (QR)",
        "open Kepler.OxIslandBridge (tQR)",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 500000",
        "set_option maxHeartbeats 0",
        "",
    ]

    def emit_batch_proof(tag_name: str, chk_prefix: str, refs: list[tuple[str, str, str]], out_lines: list[str]):
        blist = ", ".join(f"{pkg}.{sn}.{bn}" for sn, bn, _ in refs)
        out_lines.append(f"noncomputable def batches_{tag_name} : List (List CompactLeaf) := [{blist}]")
        out_lines.append(f"theorem hbatches_{tag_name} : ∀ b ∈ batches_{tag_name}, {chk_prefix} b = true := by")
        out_lines.append("  intro b hb")
        out_lines.append(f"  simp only [batches_{tag_name}, List.mem_cons, List.not_mem_nil, or_false] at hb")
        if len(refs) == 1:
            sn, _, okn = refs[0]
            out_lines.append(f"  subst hb; exact {pkg}.{sn}.{okn}")
        else:
            rc = " | ".join("rfl" for _ in refs)
            out_lines.append(f"  rcases hb with {rc}")
            for sn, _, okn in refs:
                out_lines.append(f"  · exact {pkg}.{sn}.{okn}")

    for ob in orbits:
        oname = ob["oname"]
        kind = ob["kind"]
        f_box = f"orb_{oname}" if kind == "raw" else f"orb_{oname}_f"
        # F proof on f_box
        emit_batch_proof(f"{oname}_f", f"checkLeafBatch cfg {f_box}", refs_map[(oname, "f")], main_lines)
        main_lines.append(f"noncomputable def tree_{oname}_f : CompactTree :=")
        main_lines.append(f"  {render_tree(ob['f_res']['tree'])}")
        main_lines.append(f"theorem hrootB_{oname}_f : checkOxRootB cfg {f_box} = true := by decide +kernel")
        main_lines.append(f"theorem htree_{oname}_f : checkCompactTree ((batches_{oname}_f.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) {f_box} tree_{oname}_f = true := by decide +kernel")
        f_thm_name = f"pos_{oname}" if kind == "raw" else f"pos_{oname}_f"
        main_lines.append(f"theorem {f_thm_name} : ∀ x, (tBox {f_box}).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append(f"  oxDebt_pos_of_compact cfg {f_box} batches_{oname}_f tree_{oname}_f hrootB_{oname}_f hbatches_{oname}_f htree_{oname}_f")
        main_lines.append("")

        if kind == "pin_y4":
            d4_mode = ob["d4_mode"]
            chk = f"checkDerivExtBatch .{d4_mode}" if d4_mode == "d4Lin" else f"checkDerivBatch .{d4_mode}"
            emit_batch_proof(f"{oname}_d4", f"{chk} cfg orb_{oname}", refs_map[(oname, "d4")], main_lines)
            main_lines.append(f"noncomputable def tree_{oname}_d4 : CompactTree :=")
            main_lines.append(f"  {render_tree(ob['d4_res']['tree'])}")
            main_lines.append(f"theorem hrootB_{oname}_d4 : checkDerivRootB cfg orb_{oname} = true := by decide +kernel")
            main_lines.append(f"theorem htree_{oname}_d4 : checkCompactTree ((batches_{oname}_d4.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) orb_{oname} tree_{oname}_d4 = true := by decide +kernel")
            if d4_mode == "d4Lin":
                main_lines.append(f"theorem hd4_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxDerivExtTarget .d4Lin cfg x :=")
                main_lines.append(f"  oxDerivExtV4_pos_of_compact .d4Lin cfg orb_{oname} ⟨rfl, rfl, rfl⟩ batches_{oname}_d4 tree_{oname}_d4 hrootB_{oname}_d4 hbatches_{oname}_d4 htree_{oname}_d4")
                main_lines.append(f"theorem pos_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxGenFCfg cfg x :=")
                main_lines.append(f"  oxDebt_pin_y4_lin cfg orb_{oname} (derivRootCond_of_checkDerivRootB cfg orb_{oname} hrootB_{oname}_d4) rfl hd4_{oname} pos_{oname}_f")
            else:
                main_lines.append(f"theorem hd4_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxDerivTarget .d4Full cfg x :=")
                main_lines.append(f"  oxDerivV4_pos_of_compact .d4Full (Or.inr (Or.inl rfl)) cfg orb_{oname} ⟨rfl, rfl, rfl⟩ batches_{oname}_d4 tree_{oname}_d4 hrootB_{oname}_d4 hbatches_{oname}_d4 htree_{oname}_d4")
                main_lines.append(f"theorem pos_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxGenFCfg cfg x :=")
                main_lines.append(f"  oxDebt_pin_y4 cfg orb_{oname} (derivRootCond_of_checkDerivRootB cfg orb_{oname} hrootB_{oname}_d4) rfl hd4_{oname} pos_{oname}_f")
            main_lines.append("")

        elif kind == "pin_y1":
            d1_mode = ob["d1_mode"]
            chk = f"checkDerivExtBatch .{d1_mode}" if d1_mode == "d1Lin" else f"checkDerivBatch .{d1_mode}"
            emit_batch_proof(f"{oname}_d1", f"{chk} cfg orb_{oname}", refs_map[(oname, "d1")], main_lines)
            main_lines.append(f"noncomputable def tree_{oname}_d1 : CompactTree :=")
            main_lines.append(f"  {render_tree(ob['d1_res']['tree'])}")
            main_lines.append(f"theorem hrootB_{oname}_d1 : checkDerivRootB cfg orb_{oname} = true := by decide +kernel")
            main_lines.append(f"theorem htree_{oname}_d1 : checkCompactTree ((batches_{oname}_d1.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) orb_{oname} tree_{oname}_d1 = true := by decide +kernel")
            if d1_mode == "d1Lin":
                main_lines.append(f"theorem hd1_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxDerivExtTarget .d1Lin cfg x :=")
                main_lines.append(f"  oxDerivExtV4_pos_of_compact .d1Lin cfg orb_{oname} ⟨rfl, rfl, rfl⟩ batches_{oname}_d1 tree_{oname}_d1 hrootB_{oname}_d1 hbatches_{oname}_d1 htree_{oname}_d1")
                main_lines.append(f"theorem pos_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxGenFCfg cfg x :=")
                main_lines.append(f"  oxDebt_pin_y1_lin cfg orb_{oname} (derivRootCond_of_checkDerivRootB cfg orb_{oname} hrootB_{oname}_d1) rfl hd1_{oname} pos_{oname}_f")
            else:
                main_lines.append(f"theorem hd1_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxDerivTarget .d1 cfg x :=")
                main_lines.append(f"  oxDerivV4_pos_of_compact .d1 (Or.inr (Or.inr rfl)) cfg orb_{oname} ⟨rfl, rfl, rfl⟩ batches_{oname}_d1 tree_{oname}_d1 hrootB_{oname}_d1 hbatches_{oname}_d1 htree_{oname}_d1")
                main_lines.append(f"theorem pos_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxGenFCfg cfg x :=")
                main_lines.append(f"  oxDebt_pin_y1 cfg orb_{oname} (derivRootCond_of_checkDerivRootB cfg orb_{oname} hrootB_{oname}_d1) rfl hd1_{oname} pos_{oname}_f")
            main_lines.append("")

        elif kind == "pin_y4_y1":
            # First lift orb_p4_f -> orb_p4 via d1, then orb_p4 -> orb via d4!
            d1_mode = ob["d1_mode"]
            chk1 = f"checkDerivExtBatch .{d1_mode}" if d1_mode == "d1Lin" else f"checkDerivBatch .{d1_mode}"
            emit_batch_proof(f"{oname}_d1", f"{chk1} cfg orb_{oname}_p4", refs_map[(oname, "d1")], main_lines)
            main_lines.append(f"noncomputable def tree_{oname}_d1 : CompactTree :=")
            main_lines.append(f"  {render_tree(ob['d1_res']['tree'])}")
            main_lines.append(f"theorem hrootB_{oname}_d1 : checkDerivRootB cfg orb_{oname}_p4 = true := by decide +kernel")
            main_lines.append(f"theorem htree_{oname}_d1 : checkCompactTree ((batches_{oname}_d1.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) orb_{oname}_p4 tree_{oname}_d1 = true := by decide +kernel")
            if d1_mode == "d1Lin":
                main_lines.append(f"theorem hd1_{oname} : ∀ x, (tBox orb_{oname}_p4).mem x → 0 < oxDerivExtTarget .d1Lin cfg x :=")
                main_lines.append(f"  oxDerivExtV4_pos_of_compact .d1Lin cfg orb_{oname}_p4 ⟨rfl, rfl, rfl⟩ batches_{oname}_d1 tree_{oname}_d1 hrootB_{oname}_d1 hbatches_{oname}_d1 htree_{oname}_d1")
                main_lines.append(f"theorem pos_{oname}_p4 : ∀ x, (tBox orb_{oname}_p4).mem x → 0 < oxGenFCfg cfg x :=")
                main_lines.append(f"  oxDebt_pin_y1_lin cfg orb_{oname}_p4 (derivRootCond_of_checkDerivRootB cfg orb_{oname}_p4 hrootB_{oname}_d1) rfl hd1_{oname} pos_{oname}_f")
            else:
                main_lines.append(f"theorem hd1_{oname} : ∀ x, (tBox orb_{oname}_p4).mem x → 0 < oxDerivTarget .d1 cfg x :=")
                main_lines.append(f"  oxDerivV4_pos_of_compact .d1 (Or.inr (Or.inr rfl)) cfg orb_{oname}_p4 ⟨rfl, rfl, rfl⟩ batches_{oname}_d1 tree_{oname}_d1 hrootB_{oname}_d1 hbatches_{oname}_d1 htree_{oname}_d1")
                main_lines.append(f"theorem pos_{oname}_p4 : ∀ x, (tBox orb_{oname}_p4).mem x → 0 < oxGenFCfg cfg x :=")
                main_lines.append(f"  oxDebt_pin_y1 cfg orb_{oname}_p4 (derivRootCond_of_checkDerivRootB cfg orb_{oname}_p4 hrootB_{oname}_d1) rfl hd1_{oname} pos_{oname}_f")
            d4_mode = ob["d4_mode"]
            chk4 = f"checkDerivExtBatch .{d4_mode}" if d4_mode == "d4Lin" else f"checkDerivBatch .{d4_mode}"
            emit_batch_proof(f"{oname}_d4", f"{chk4} cfg orb_{oname}", refs_map[(oname, "d4")], main_lines)
            main_lines.append(f"noncomputable def tree_{oname}_d4 : CompactTree :=")
            main_lines.append(f"  {render_tree(ob['d4_res']['tree'])}")
            main_lines.append(f"theorem hrootB_{oname}_d4 : checkDerivRootB cfg orb_{oname} = true := by decide +kernel")
            main_lines.append(f"theorem htree_{oname}_d4 : checkCompactTree ((batches_{oname}_d4.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) orb_{oname} tree_{oname}_d4 = true := by decide +kernel")
            if d4_mode == "d4Lin":
                main_lines.append(f"theorem hd4_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxDerivExtTarget .d4Lin cfg x :=")
                main_lines.append(f"  oxDerivExtV4_pos_of_compact .d4Lin cfg orb_{oname} ⟨rfl, rfl, rfl⟩ batches_{oname}_d4 tree_{oname}_d4 hrootB_{oname}_d4 hbatches_{oname}_d4 htree_{oname}_d4")
                main_lines.append(f"theorem pos_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxGenFCfg cfg x :=")
                main_lines.append(f"  oxDebt_pin_y4_lin cfg orb_{oname} (derivRootCond_of_checkDerivRootB cfg orb_{oname} hrootB_{oname}_d4) rfl hd4_{oname} pos_{oname}_p4")
            else:
                main_lines.append(f"theorem hd4_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxDerivTarget .d4Full cfg x :=")
                main_lines.append(f"  oxDerivV4_pos_of_compact .d4Full (Or.inr (Or.inl rfl)) cfg orb_{oname} ⟨rfl, rfl, rfl⟩ batches_{oname}_d4 tree_{oname}_d4 hrootB_{oname}_d4 hbatches_{oname}_d4 htree_{oname}_d4")
                main_lines.append(f"theorem pos_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxGenFCfg cfg x :=")
                main_lines.append(f"  oxDebt_pin_y4 cfg orb_{oname} (derivRootCond_of_checkDerivRootB cfg orb_{oname} hrootB_{oname}_d4) rfl hd4_{oname} pos_{oname}_p4")
            main_lines.append("")

    # Derive `hd2_face` from SharedDeriv.<d2_ref>_pos
    main_lines.append("theorem hfaceRootB : checkDerivRootB cfg faceBox = true := by decide +kernel")
    main_lines.append(f"theorem hsub_d2 : boxSubB (wingSlabD2Box faceBox wingCut) box_{d2_ref} = true := by decide +kernel")
    if d2_mono_kind == "Bb":
        main_lines.append("theorem hd2_face : ∀ x, (tBox (wingSlabD2Box faceBox wingCut)).mem x → 0 < oxDerivTarget .d2 cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append(f"  have href := {d2_ref}_pos x (boxSubB_mem hsub_d2 hx)")
        main_lines.append(f"  exact oxDeriv2_mono_Bb (cfgRef := cfg_{d2_ref}) (cfg := cfg) rfl (by funext i; fin_cases i <;> rfl) rfl (by norm_num [cfg, cfg_{d2_ref}, qrToQ, tQR, QR.toQ]) href")
    elif d2_mono_kind == "B_Bb_y1":
        main_lines.append("theorem hsub_d2_wide : boxSubB (wingSlabD2Box faceBox wingCut) wideWingSlabBox = true := by decide +kernel")
        main_lines.append("theorem hsub_d2_y1 : boxSubB (wingSlabD2Box faceBox wingCut) wideY1Ge252Box = true := by decide +kernel")
        main_lines.append("theorem hsub_d2_face : boxSubB (wingSlabD2Box faceBox wingCut) faceBox = true := by decide +kernel")
        main_lines.append("theorem hd2_face : ∀ x, (tBox (wingSlabD2Box faceBox wingCut)).mem x → 0 < oxDerivTarget .d2 cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append(f"  have href := {d2_ref}_pos x (boxSubB_mem hsub_d2 hx)")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg faceBox hfaceRootB")
        main_lines.append("  have hxf : (tBox faceBox).mem x := boxSubB_mem hsub_d2_face hx")
        main_lines.append("  have hD : 0 < deltaXY x := by unfold deltaXY; linarith [hrc.delta_ge50 x hxf]")
        main_lines.append(f"  exact oxDeriv2_mono_B_Bb (cfgRef := cfg_{d2_ref}) (cfg := cfg) rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_{d2_ref}, qrToQ, tQR, QR.toQ]) (by norm_num [cfg, cfg_{d2_ref}, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hxf 0) (hrc.coord_pos x hxf 1) (upsX105_pos_of_sub hsub_d2_wide x hx) (dXPartY2_pos_y1ge252_of_sub hsub_d2_y1 x hx) hD href")
    elif d2_mono_kind == "B_Bb_y4":
        main_lines.append("theorem hsub_d2_wide : boxSubB (wingSlabD2Box faceBox wingCut) wideWingSlabBox = true := by decide +kernel")
        main_lines.append("theorem hsub_d2_y4 : boxSubB (wingSlabD2Box faceBox wingCut) wideY4Ge223Box = true := by decide +kernel")
        main_lines.append("theorem hsub_d2_face : boxSubB (wingSlabD2Box faceBox wingCut) faceBox = true := by decide +kernel")
        main_lines.append("theorem hd2_face : ∀ x, (tBox (wingSlabD2Box faceBox wingCut)).mem x → 0 < oxDerivTarget .d2 cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append(f"  have href := {d2_ref}_pos x (boxSubB_mem hsub_d2 hx)")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg faceBox hfaceRootB")
        main_lines.append("  have hxf : (tBox faceBox).mem x := boxSubB_mem hsub_d2_face hx")
        main_lines.append("  have hD : 0 < deltaXY x := by unfold deltaXY; linarith [hrc.delta_ge50 x hxf]")
        main_lines.append(f"  exact oxDeriv2_mono_B_Bb (cfgRef := cfg_{d2_ref}) (cfg := cfg) rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_{d2_ref}, qrToQ, tQR, QR.toQ]) (by norm_num [cfg, cfg_{d2_ref}, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hxf 0) (hrc.coord_pos x hxf 1) (upsX105_pos_of_sub hsub_d2_wide x hx) (dXPartY2_pos_y4ge223_of_sub hsub_d2_y4 x hx) hD href")
    main_lines.append("")

    # Combine 7 orbits via `oxDebt_wing_slab_7orbits`
    main_lines.append("theorem pos_face : ∀ x, (tBox faceBox).mem x → 0 < oxGenFCfg cfg x :=")
    main_lines.append("  oxDebt_wing_slab_7orbits cfg faceBox wingCut")
    main_lines.append("    (derivRootCond_of_checkDerivRootB cfg faceBox hfaceRootB)")
    main_lines.append("    rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩")
    main_lines.append("    (by unfold h0; norm_num [wingCut, qrToQ, tQR, QR.toQ])")
    main_lines.append("    hd2_face pos_0R pos_1R pos_2a pos_2b pos_2c pos_3R pos_4R")
    main_lines.append("")

    # Lift faceBox -> rootBox
    if not pin_y4_root and not pin_y1_root:
        main_lines.append("theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x := pos_face")
    elif pin_y4_root and not pin_y1_root:
        main_lines.append("theorem hrootB : checkDerivRootB cfg rootBox = true := by decide +kernel")
        main_lines.append(f"theorem hsub_d4 : boxSubB rootBox box_{d4_ref} = true := by decide +kernel")
        main_lines.append("theorem hd4_root : ∀ x, (tBox rootBox).mem x → 0 < oxDerivExtTarget .d4Lin cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg rootBox hrootB")
        main_lines.append(f"  have href := {d4_ref}_pos x (boxSubB_mem hsub_d4 hx)")
        main_lines.append(f"  exact oxDerivD4Lin_mono_B (cfg1 := cfg_{d4_ref}) (cfg2 := cfg) rfl rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_{d4_ref}, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hx 0) (hrc.coord_pos x hx 3) href")
        main_lines.append("theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_pin_y4_lin cfg rootBox (derivRootCond_of_checkDerivRootB cfg rootBox hrootB) rfl hd4_root pos_face")
    elif not pin_y4_root and pin_y1_root:
        main_lines.append("theorem hrootB : checkDerivRootB cfg rootBox = true := by decide +kernel")
        main_lines.append(f"theorem hsub_d1 : boxSubB rootBox box_{d1_ref} = true := by decide +kernel")
        main_lines.append("theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_pin_y1 cfg rootBox (derivRootCond_of_checkDerivRootB cfg rootBox hrootB) rfl")
        main_lines.append("    (fun x hx => by")
        main_lines.append(f"      have h := {d1_ref}_pos x (boxSubB_mem hsub_d1 hx)")
        main_lines.append(f"      have heq : oxDerivTarget .d1 cfg x = oxDerivTarget .d1 cfg_{d1_ref} x := by")
        main_lines.append("        unfold oxDerivTarget oxDerivAlg1 oxDerivCoef")
        main_lines.append(f"        have hlm : ∀ i : Fin 6, cfg.lmMask i = cfg_{d1_ref}.lmMask i := fun i => by fin_cases i <;> rfl")
        main_lines.append(f"        simp [cfg, cfg_{d1_ref}, qrToQ, tQR, QR.toQ, hlm]")
        main_lines.append("      rw [heq]; exact h)")
        main_lines.append("    pos_face")
    elif pin_y4_root and pin_y1_root:
        main_lines.append("theorem h5dRootB : checkDerivRootB cfg (pinLoBox rootBox 3) = true := by decide +kernel")
        main_lines.append(f"theorem hsub_d1 : boxSubB (pinLoBox rootBox 3) box_{d1_ref} = true := by decide +kernel")
        main_lines.append("theorem pos_5d : ∀ x, (tBox (pinLoBox rootBox 3)).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_pin_y1 cfg (pinLoBox rootBox 3) (derivRootCond_of_checkDerivRootB cfg (pinLoBox rootBox 3) h5dRootB) rfl")
        main_lines.append("    (fun x hx => by")
        main_lines.append(f"      have h := {d1_ref}_pos x (boxSubB_mem hsub_d1 hx)")
        main_lines.append(f"      have heq : oxDerivTarget .d1 cfg x = oxDerivTarget .d1 cfg_{d1_ref} x := by")
        main_lines.append("        unfold oxDerivTarget oxDerivAlg1 oxDerivCoef")
        main_lines.append(f"        have hlm : ∀ i : Fin 6, cfg.lmMask i = cfg_{d1_ref}.lmMask i := fun i => by fin_cases i <;> rfl")
        main_lines.append(f"        simp [cfg, cfg_{d1_ref}, qrToQ, tQR, QR.toQ, hlm]")
        main_lines.append("      rw [heq]; exact h)")
        main_lines.append("    pos_face")
        main_lines.append("theorem hrootB : checkDerivRootB cfg rootBox = true := by decide +kernel")
        main_lines.append(f"theorem hsub_d4 : boxSubB rootBox box_{d4_ref} = true := by decide +kernel")
        main_lines.append("theorem hd4_root : ∀ x, (tBox rootBox).mem x → 0 < oxDerivExtTarget .d4Lin cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg rootBox hrootB")
        main_lines.append(f"  have href := {d4_ref}_pos x (boxSubB_mem hsub_d4 hx)")
        main_lines.append(f"  exact oxDerivD4Lin_mono_B (cfg1 := cfg_{d4_ref}) (cfg2 := cfg) rfl rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_{d4_ref}, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hx 0) (hrc.coord_pos x hx 3) href")
        main_lines.append("theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_pin_y4_lin cfg rootBox (derivRootCond_of_checkDerivRootB cfg rootBox hrootB) rfl hd4_root pos_5d")

    main_lines.extend([
        "",
        f"/-- **`nliOx3q1h_{debt}`** (`Nli.lean`), statement verbatim. -/",
        f"theorem nliOx3q1h_{debt}_proof : {info['stmt']} := by",
        "  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h",
        "  have hc : h0 = (1.26 : ℝ) := rfl",
        "  have hp : hplus = (1.3254 : ℝ) := rfl",
        "  have hmn := Kepler.NliBanks17.nb17_hminus_bounds",
        "  have hpt : (tBox rootBox).mem (fun i => ![y1, y2, y3, y4, y5, y6] i) := by",
        "    intro i",
        "    fin_cases i <;>",
        "      simp [tBox, rootBox, vec6, tQR, QR.toQ] <;> norm_num <;>",
        "    constructor <;>",
        "      linarith [hc, hp, hmn.1, hmn.2, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h]",
        "  have h := covers_root (fun i => ![y1, y2, y3, y4, y5, y6] i) hpt",
        f"  have heq : {info['lhs_expr']} = oxGenFCfg cfg (fun i => ![y1, y2, y3, y4, y5, y6] i) := by",
        "    unfold oxGenFCfg oxGenF; simp [cfg, qrToQ, tQR, QR.toQ]; norm_num; try ring",
        "  rw [heq]",
        "  exact h",
        "",
        f"end {pkg}.Main\n",
    ])
    emit.write_lean_file(out_dir / "Main.lean", "\n".join(main_lines), forbid_heavy_imports=False)
    return {"debt": debt, "shards": shard_names, "cert": cert["tot_cert"]}


def emit_l0_dom_debt(out_src: Path, debt: str, dom_debt: str, info: dict) -> dict:
    mod_leaf = f"Ox{debt}"
    pkg = f"{PKG_PREFIX}.{mod_leaf}"
    out_dir = out_src / mod_leaf
    out_dir.mkdir(parents=True, exist_ok=True)
    in_sha = sha256_str(f"L0:{debt}:{dom_debt}:{info['stmt']}")
    hdr = emit.make_header(GENERATOR_ID, in_sha, note=f"0-leaf L0 dominance closure of nliOx3q1h_{debt} from nliOx3q1h_{dom_debt}")

    src = (
        hdr
        + f"""/- {pkg}.Main — 0-leaf L0 dominance proof of `nliOx3q1h_{debt}` directly from `nliOx3q1h_{dom_debt}`. -/
import {PKG_PREFIX}.Ox{dom_debt}.Main
import Kepler.Nli.Banks.Rest.NliBanks17

namespace {pkg}.Main

open Kepler.Geom Kepler.Text Kepler.Text.Fan

set_option autoImplicit false

/-- **`nliOx3q1h_{debt}`** (`Nli.lean`), statement verbatim (0-leaf L0 dominance from `nliOx3q1h_{dom_debt}`). -/
theorem nliOx3q1h_{debt}_proof : {info['stmt']} := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hdom := {PKG_PREFIX}.Ox{dom_debt}.Main.nliOx3q1h_{dom_debt}_proof
    y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hc : h0 = (1.26 : ℝ) := rfl
  have hp : hplus = (1.3254 : ℝ) := rfl
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  linarith [hdom, hc, hp, hmn.1, hmn.2, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h]

end {pkg}.Main
"""
    )
    emit.write_lean_file(out_dir / "Main.lean", src, forbid_heavy_imports=False)
    return {"debt": debt, "shards": [], "cert": 0}


def emit_close_waveB(out_src: Path, all_38_debts: list[str]) -> None:
    in_sha = sha256_str(",".join(all_38_debts))
    hdr = emit.make_header(GENERATOR_ID, in_sha, note="Unified Wave B import aggregator for all 38 Wave B Ox closures")
    lines = [
        hdr.rstrip("\n"),
        "/- Kepler.Nli.OxCompact.WaveB.CloseWaveB — Unified entry point importing all 38 Wave B Ox proofs. -/",
    ]
    for d in all_38_debts:
        lines.append(f"import {PKG_PREFIX}.Ox{d}.Main")
    lines.append("")
    emit.write_lean_file(out_src / "CloseWaveB.lean", "\n".join(lines), forbid_heavy_imports=False)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--certs-dir", type=Path, default=HERE / "certs_waveB")
    ap.add_argument("--out-src", type=Path, default=REPO_ROOT / "lean/Kepler/Nli/OxCompact/WaveB")
    ap.add_argument("--summary", type=Path, default=HERE / "certs_waveB/solve_summary.json")
    ap.add_argument("--plan-out", type=Path, default=None)
    ap.add_argument("--wiring-out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    summary = json.loads(args.summary.read_text())
    shared_keys: list[str] = summary["shared_derivs_order"]
    active_order: list[str] = summary["active_order"]
    # Topological order for L0: n1_i35 must precede n1_i34!
    l0_edges: list[tuple[str, str]] = [tuple(x) for x in summary["l0_edges"]]
    l0_ordered = []
    done_set = set(active_order)
    rem = list(l0_edges)
    while rem:
        progressed = False
        for t, s in list(rem):
            if s in done_set:
                l0_ordered.append((t, s))
                done_set.add(t)
                rem.remove((t, s))
                progressed = True
        assert progressed, f"Cycle in L0 edges: {rem}"

    all_38 = active_order + [t for t, _ in l0_ordered]
    assert len(all_38) == 38, f"Expected 38 debts, got {len(all_38)}"
    debts = {d: parse_ox_debt_from_nli(NLI_PATH, d) for d in all_38}

    print(f"=== 1. Emitting SharedDeriv ({len(shared_keys)} certs) ===")
    sd = emit_shared_deriv(args.certs_dir, args.out_src, shared_keys)
    print(f"  Emitted SharedDeriv/Cfg.lean + {len(sd['shards'])} zero-Mathlib shards + Main.lean")

    print(f"\n=== 2. Emitting 32 Active Wave B Debts ===")
    results = {}
    for d in active_order:
        results[d] = emit_active_debt(args.certs_dir, args.out_src, d, debts[d])
    tot_debt_shards = sum(len(results[d]["shards"]) for d in active_order)
    print(f"  Emitted 32 active debts ({tot_debt_shards} zero-Mathlib shards)")

    print(f"\n=== 3. Emitting 6 L0 Dominance Debts ===")
    for t, s in l0_ordered:
        results[t] = emit_l0_dom_debt(args.out_src, t, s, debts[t])
        print(f"  [L0] {t:7s} <- {s:7s}")

    print(f"\n=== 4. Emitting CloseWaveB.lean & nli_wiring_waveB.tsv ===")
    emit_close_waveB(args.out_src, all_38)

    if args.wiring_out is not None:
        wiring_lines = ["declaration\tshort\tkind\tproof_ref\n"]
        l0_src_map = dict(l0_ordered)
        for d in all_38:
            kind = f"L0({l0_src_map[d]})" if d in l0_src_map else "active"
            wiring_lines.append(f"nliOx3q1h_{d}\t{d}\t{kind}\t{PKG_PREFIX}.Ox{d}.Main.nliOx3q1h_{d}_proof\n")
        args.wiring_out.parent.mkdir(parents=True, exist_ok=True)
        args.wiring_out.write_text("".join(wiring_lines))

    if args.plan_out is not None:
        compile_plan = {
            "shared_deriv_shards": sd["shards"],
            "active_order": active_order,
            "l0_order": [t for t, _ in l0_ordered],
            "debts_order": all_38,
            "debt_shards": {d: results[d]["shards"] for d in all_38},
        }
        args.plan_out.parent.mkdir(parents=True, exist_ok=True)
        args.plan_out.write_text(json.dumps(compile_plan, indent=2))
    print(f"\n=== EMIT COMPLETE in {time.time() - t0:.2f}s ===")
    print(f"  SharedDeriv shards: {len(sd['shards'])}")
    print(f"  Active debt shards: {tot_debt_shards}")
    print(f"  Total emitted .lean files under WaveB/: {len(list(args.out_src.rglob('*.lean')))}")


if __name__ == "__main__":
    main()
