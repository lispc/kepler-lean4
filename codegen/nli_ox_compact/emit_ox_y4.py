#!/usr/bin/env python3
"""Production Zero-Mathlib Euclidean-Schläfli + 7-Orbit Wing-Slab (`W7`) + L0 Dominance Emitter
(`codegen/nli_ox_compact/emit_ox_y4.py`) for ALL 11 `Ox-F4-y4-0atan-11` Debts!

Architecture (strict ADR-10 Zero-Mathlib Core/Sound split):
  1. `Kepler.Nli.OxCompact.SharedDeriv`:
     - `Cfg.lean` + 11 deriv shards (`<= 45` leaves/shard, `forbid_heavy_imports=True`, `noncomputable def`)
     - `Main.lean`: proves the 7 reusable derivative positivity theorems (`d4_u7`, `d4_01`, `d1_i9`,
       `d2_u6`, `d2_01`, `d2_i14`, `d2_1920`) plus `wideBox` positivity helpers.
  2. `Kepler.Nli.OxCompact.Ox<debt>` for the 9 active debts (`n1_i0, i1, i9, i10, i13, i14, i15, i19, i20`):
     - `Cfg.lean` + `Shard00..NN.lean` (`<= 50` leaves/shard, `forbid_heavy_imports=True`, `noncomputable def`)
     - `Main.lean`: combines the 7 canonical V4 wing-slab orbits (`oxDebt_wing_slab_7orbits`) +
       shared derivative pinning (`oxDebt_pin_y4`, `oxDebt_pin_y1`) to prove the verbatim `Nli.lean` theorem.
  3. `Kepler.Nli.OxCompact.Oxn1_i11/Main.lean` & `Oxn1_i12/Main.lean` (0 leaves!):
     - 5-line 6D `linarith` L0 dominance directly from `Oxn1_i13.Main.nliOx3q1h_n1_i13_proof`.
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

GENERATOR_ID = "codegen/nli_ox_compact/emit_ox_y4.py"
ENGINE_MOD = "Kepler.Nli.Engines.OxCompact"
PKG_PREFIX = "Kepler.Nli.OxCompact"
NLI_PATH = REPO_ROOT / "lean" / "Kepler" / "Nli" / "Assembly" / "Nli.lean"

ALL_11_DEBTS = [
    "n1_i0", "n1_i1", "n1_i9", "n1_i10", "n1_i11", "n1_i12",
    "n1_i13", "n1_i14", "n1_i15", "n1_i19", "n1_i20",
]

# 7 canonical V4 wing-slab orbits: (name, m1, m2, m4, m5)
WING_ORBITS = [
    ("0R", False, False, False, False),
    ("1R", True,  False, False, False),
    ("2a", True,  True,  False, False),
    ("2b", True,  False, True,  False),
    ("2c", True,  False, False, True),
    ("3R", True,  True,  True,  False),
    ("4R", True,  True,  True,  True),
]

OUT_SRC = REPO_ROOT / "lean" / "Kepler" / "Nli" / "OxCompact"
CERTS_DIR = HERE / "certs_y4"


def pin_lo(lo: list[F], hi: list[F], d: int):
    nlo, nhi = list(lo), list(hi)
    nhi[d] = nlo[d]
    return nlo, nhi


def wing_slab_d2(lo: list[F], hi: list[F], cut: F):
    nlo, nhi = list(lo), list(hi)
    nhi[1] = cut
    return nlo, nhi


def lm_mask_of(lo: list[F], hi: list[F]) -> list[bool]:
    cut2h0 = F(63, 25)
    res = []
    for a, b in zip(lo, hi):
        if b <= cut2h0:
            res.append(True)
        elif a >= cut2h0:
            res.append(False)
        else:
            raise ValueError(f"Axis straddles 2*h0: [{a}, {b}]")
    return res

H0 = F("1.26")
HPLUS = F("1.3254")
HM_LO = F("1.23175")
HM_HI = F("1.23176")
W_LO, W_HI = F(2), 2 * HM_HI

LM_GT = [False, True, True, False, True, True]
LM_LT = [True,  True, True, False, True, True]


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


def bool_str(b: bool) -> str:
    return "true" if b else "false"


def cfg_lit(g_half: bool, has_bump: bool, lm_mask: list[bool], cB: F, cA: F, cBb: F, cC: F) -> str:
    lm = vec6_lit([bool_str(x) for x in lm_mask])
    return f"⟨{bool_str(g_half)}, {bool_str(has_bump)}, {lm}, {qr_lit(cB)}, {qr_lit(cA)}, {qr_lit(cBb)}, {qr_lit(cC)}⟩"


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def emit_shared_deriv(debts: dict[str, dict], out_src: Path, certs_dir: Path) -> dict:
    """Emit `Kepler.Nli.OxCompact.SharedDeriv` from saved `certs_y4/shared_*.json`."""
    r_u7_lo = [2 * H0, W_LO, W_LO, 2 * H0, W_LO, W_LO]
    r_u7_hi = [2 * HPLUS, W_HI, W_HI, 2 * HPLUS, W_HI, W_HI]
    r_01_lo = [2 * HM_LO, W_LO, W_LO, 2 * H0, W_LO, W_LO]
    r_01_hi = [2 * H0, W_HI, W_HI, 2 * HPLUS, W_HI, W_HI]

    i9 = debts["n1_i9"]
    i9_5d_lo, i9_5d_hi = pin_lo(i9["root_lo"], i9["root_hi"], 3)

    i14 = debts["n1_i14"]
    i14_5d_lo, i14_5d_hi = pin_lo(i14["root_lo"], i14["root_hi"], 3)

    i19, i20 = debts["n1_i19"], debts["n1_i20"]
    r_1920_lo = [min(i19["root_lo"][k], i20["root_lo"][k]) for k in range(6)]
    r_1920_hi = [max(i19["root_hi"][k], i20["root_hi"][k]) for k in range(6)]

    specs = [
        # (key, lean_prefix, mode, use_v4, lm, cB, cA, cBb, lo, hi, shard_size)
        ("d4_u7",   "D4Union7",    "d4Alg", True,  LM_GT, F("0.126777"),  F(0),          F(0),           r_u7_lo, r_u7_hi, 50),
        ("d4_01",   "D4Union01",   "d4Alg", True,  LM_LT, F("0.129699"),  F(0),          F(0),           r_01_lo, r_01_hi, 50),
        ("d1_i9",   "D1I9",        "d1",    True,  LM_GT, i9["cB"],       i9["cA"],      i9["cBb"],      i9_5d_lo, i9_5d_hi, 50),
        ("d2_u6",   "D2Union6",    "d2",    False, LM_GT, F("0.129913"),  F(0),          F("0.002372"),  *wing_slab_d2(r_u7_lo, [2*HPLUS, W_HI, W_HI, 2*H0, W_HI, W_HI], F("2.20")), 45),
        ("d2_01",   "D2Union01",   "d2",    False, LM_LT, F("0.129913"),  F(0),          F("0.002264"),  *wing_slab_d2(r_01_lo, [2*H0, W_HI, W_HI, 2*H0, W_HI, W_HI], F("2.24")), 28),
        ("d2_i14",  "D2I14",       "d2",    False, LM_GT, i14["cB"],      i14["cA"],     i14["cBb"],     *wing_slab_d2(i14_5d_lo, i14_5d_hi, F("2.22")), 33),
        ("d2_1920", "D2Union1920", "d2",    False, LM_GT, max(i19["cB"], i20["cB"]), F(0), min(i19["cBb"], i20["cBb"]), *wing_slab_d2(r_1920_lo, r_1920_hi, F("2.28")), 26),
    ]

    pkg = f"{PKG_PREFIX}.SharedDeriv"
    out_dir = out_src / "SharedDeriv"
    out_dir.mkdir(parents=True, exist_ok=True)

    solved = {}
    all_shard_mods: list[str] = []

    for key, lpre, mode, use_v4, lm, cB, cA, cBb, lo, hi, ssize in specs:
        res = json.loads((certs_dir / f"shared_{key}.json").read_text(encoding="utf-8"))
        solved[key] = res
        print(f"  [SharedDeriv] {key:8s} mode={mode:5s} cert={res['cert_count']:3d} mir={res['mirror_count']:3d}")

    in_sha = sha256_str(json.dumps({k: solved[k]["cert_leaves"] for k in solved}, sort_keys=True))
    hdr = emit.make_header(GENERATOR_ID, in_sha, note="Zero-Mathlib shared Euclidean-Schläfli derivative certs for Ox-F4-y4-0atan-11")

    # 1. SharedDeriv/Cfg.lean (ZERO-MATHLIB)
    cfg_lines = [
        hdr.rstrip("\n"),
        f"/- {pkg}.Cfg — Zero-Mathlib shared derivative configurations and boxes. -/",
        f"import {ENGINE_MOD}.Y4MonoCore",
        "",
        f"namespace {pkg}",
        "",
        f"open {ENGINE_MOD}",
        "",
        "set_option autoImplicit false",
        "",
        "noncomputable def wideDerivBox : CBox6 :=",
        f"  {box_lit([F('2.463'), F(2), F(2), F('2.52'), F(2), F(2)], [F('2.6508'), F('2.464'), F('2.464'), F('2.6508'), F('2.464'), F('2.464')])}",
        "",
    ]
    for key, lpre, mode, use_v4, lm, cB, cA, cBb, lo, hi, ssize in specs:
        cfg_lines.append(f"noncomputable def cfg_{key} : OxDebtCfg :=")
        cfg_lines.append(f"  {cfg_lit(True, True, lm, cB, cA, cBb, F(0))}")
        cfg_lines.append(f"noncomputable def box_{key} : CBox6 :=")
        cfg_lines.append(f"  {box_lit(lo, hi)}")
        cfg_lines.append("")
    cfg_lines.append(f"end {pkg}\n")
    emit.write_lean_file(out_dir / "Cfg.lean", "\n".join(cfg_lines), forbid_heavy_imports=True)

    # 2. Zero-Mathlib shards
    per_key_shards: dict[str, list[str]] = {}
    for key, lpre, mode, use_v4, lm, cB, cA, cBb, lo, hi, ssize in specs:
        leaves = solved[key]["cert_leaves"]
        n_sh = (len(leaves) + ssize - 1) // ssize
        snames = []
        for si in range(n_sh):
            sname = lpre if n_sh == 1 else f"{lpre}_{si:02d}"
            snames.append(sname)
            all_shard_mods.append(sname)
            chunk = leaves[si * ssize : (si + 1) * ssize]
            batches = [chunk[i : i + 5] for i in range(0, len(chunk), 5)]
            lines = [
                hdr.rstrip("\n"),
                f"/- {pkg}.{sname} — Zero-Mathlib derivative shard ({len(chunk)} cert leaves, mode `.{mode}`). -/",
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
                lines.append(f"theorem ok{bi} : checkDerivBatch .{mode} cfg_{key} box_{key} b{bi} = true := by decide +kernel")
                lines.append("")
            blist = ", ".join(f"b{bi}" for bi in range(len(batches)))
            lines.append(f"noncomputable def batches : List (List CompactLeaf) := [{blist}]")
            lines.append("")
            lines.append(f"theorem shard_ok : ∀ b ∈ batches, checkDerivBatch .{mode} cfg_{key} box_{key} b = true := by")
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
        f"/- {pkg}.Main — Reusable Euclidean-Schläfli derivative positivity theorems for all 11 `Ox-F4-y4-0atan-11` debts. -/",
        f"import {ENGINE_MOD}.Y4Mono",
        f"import {pkg}.Cfg",
        imp_lines,
        "",
        f"namespace {pkg}.Main",
        "",
        f"open {ENGINE_MOD}",
        "open Kepler.Geom Kepler.Text Kepler.Text.TaylorSecond.NLI6",
        "open Kepler.Text.TaylorSecond.Wt0Jet (QR)",
        "open Kepler.OxIslandBridge (tQR)",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 500000",
        "set_option maxHeartbeats 0",
        "",
        "private theorem wideDerivBox_bounds {x : Fin 6 → ℝ} (hx : (tBox wideDerivBox).mem x) :",
        "    ((2463 : ℝ) / 1000 ≤ x 0 ∧ x 0 ≤ 26508 / 10000) ∧",
        "    ((2 : ℝ) ≤ x 1 ∧ x 1 ≤ 2464 / 1000) ∧ ((2 : ℝ) ≤ x 2 ∧ x 2 ≤ 2464 / 1000) ∧",
        "    ((252 : ℝ) / 100 ≤ x 3 ∧ x 3 ≤ 26508 / 10000) ∧",
        "    ((2 : ℝ) ≤ x 4 ∧ x 4 ≤ 2464 / 1000) ∧ ((2 : ℝ) ≤ x 5 ∧ x 5 ≤ 2464 / 1000) := by",
        "  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5",
        "  simp only [tBox, wideDerivBox, vec6, tQR, QR.toQ] at h0 h1 h2 h3 h4 h5",
        "  norm_num at h0 h1 h2 h3 h4 h5",
        "  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩",
        "",
        "theorem dXPartY4_pos_of_sub {box : CBox6} (hsub : boxSubB box wideDerivBox = true) :",
        "    ∀ x, (tBox box).mem x → 0 < dXPartY 4 x := by",
        "  intro x hx",
        "  have ⟨h0, h1, h2, h3, h4, h5⟩ := wideDerivBox_bounds (boxSubB_mem hsub hx)",
        "  exact dXPartY4_pos h0.1 h0.2 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2",
        "",
        "theorem dXPartY2_pos_of_sub {box : CBox6} (hsub : boxSubB box wideDerivBox = true) :",
        "    ∀ x, (tBox box).mem x → 0 < dXPartY 2 x := by",
        "  intro x hx",
        "  have ⟨h0, h1, h2, h3, h4, h5⟩ := wideDerivBox_bounds (boxSubB_mem hsub hx)",
        "  exact dXPartY2_pos h0.1 h0.2 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2",
        "",
        "theorem upsX105_pos_of_sub {box : CBox6} (hsub : boxSubB box wideDerivBox = true) :",
        "    ∀ x, (tBox box).mem x → 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) := by",
        "  intro x hx",
        "  have ⟨h0, h1, _, _, _, h5⟩ := wideDerivBox_bounds (boxSubB_mem hsub hx)",
        "  rw [← upsX_sq_heron]",
        "  have p1 : (0 : ℝ) < x 1 + x 0 + x 5 := by linarith",
        "  have p2 : (0 : ℝ) < x 1 + x 0 - x 5 := by linarith",
        "  have p3 : (0 : ℝ) < x 1 + x 5 - x 0 := by linarith",
        "  have p4 : (0 : ℝ) < x 0 + x 5 - x 1 := by linarith",
        "  positivity",
        "",
    ]

    for key, lpre, mode, use_v4, lm, cB, cA, cBb, lo, hi, ssize in specs:
        snames = per_key_shards[key]
        bcat = " ++ ".join(f"{pkg}.{s}.batches" for s in snames)
        tree_expr = render_tree(solved[key]["tree"])
        main_lines.append(f"noncomputable def batches_{key} : List (List CompactLeaf) := {bcat}")
        main_lines.append(f"noncomputable def tree_{key} : CompactTree :=")
        main_lines.append(f"  {tree_expr}")
        main_lines.append(f"theorem hrootB_{key} : checkDerivRootB cfg_{key} box_{key} = true := by decide +kernel")
        if use_v4:
            main_lines.append(f"theorem htree_{key} : checkCompactTree ((batches_{key}.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) box_{key} tree_{key} = true := by decide +kernel")
        else:
            main_lines.append(f"theorem htree_{key} : checkPlainTree ((batches_{key}.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) box_{key} tree_{key} = true := by decide +kernel")
        main_lines.append(f"theorem hbatches_{key} : ∀ b ∈ batches_{key}, checkDerivBatch .{mode} cfg_{key} box_{key} b = true := by")
        if len(snames) == 1:
            main_lines.append(f"  exact {pkg}.{snames[0]}.shard_ok")
        else:
            main_lines.append("  intro b hb")
            main_lines.append(f"  simp only [batches_{key}, List.mem_append] at hb")
            main_lines.append("  rcases hb with h0 | h1")
            main_lines.append(f"  · exact {pkg}.{snames[0]}.shard_ok b h0")
            main_lines.append(f"  · exact {pkg}.{snames[1]}.shard_ok b h1")
        if use_v4:
            hmode_pf = {"d4Alg": "Or.inl rfl", "d4Full": "Or.inr (Or.inl rfl)", "d1": "Or.inr (Or.inr rfl)"}[mode]
            main_lines.append(f"theorem {key}_pos : ∀ x, (tBox box_{key}).mem x → 0 < oxDerivTarget .{mode} cfg_{key} x :=")
            main_lines.append(f"  oxDerivV4_pos_of_compact .{mode} ({hmode_pf}) cfg_{key} box_{key} ⟨rfl, rfl, rfl⟩ batches_{key} tree_{key} hrootB_{key} hbatches_{key} htree_{key}")
        else:
            main_lines.append(f"theorem hsub_{key} : boxSubB box_{key} wideDerivBox = true := by decide +kernel")
            main_lines.append(f"theorem {key}_pos : ∀ x, (tBox box_{key}).mem x → 0 < oxDerivTarget .d2 cfg_{key} x :=")
            main_lines.append(f"  oxDeriv2_pos_of_compact cfg_{key} box_{key} (dXPartY4_pos_of_sub hsub_{key}) batches_{key} tree_{key} hrootB_{key} hbatches_{key} htree_{key}")
        main_lines.append("")

    main_lines.append(f"end {pkg}.Main\n")
    emit.write_lean_file(out_dir / "Main.lean", "\n".join(main_lines), forbid_heavy_imports=False)
    return {"shards": all_shard_mods, "solved": solved}


def emit_active_debt(
    debt: str,
    info: dict,
    *,
    cut: F,
    pin_y4: bool,
    pin_y1: bool,
    d4_ref: str | None,   # "d4_u7" or "d4_01" or None
    d2_ref: str,          # "d2_u6", "d2_01", "d2_i14", "d2_1920"
    out_src: Path,
    certs_dir: Path,
) -> dict:
    """Emit `Kepler.Nli.OxCompact.Ox<debt>` from saved `certs_y4/debt_<debt>.json`."""
    lm = lm_mask_of(info["root_lo"], info["root_hi"])
    saved = json.loads((certs_dir / f"debt_{debt}.json").read_text(encoding="utf-8"))
    orbits_res = saved["orbits"]
    tot_cert = saved["tot_cert"]
    tot_mir = saved["tot_mir"]
    print(f"  [DEBT] {debt:7s} cut={str(cut):4s} y4={int(pin_y4)} y1={int(pin_y1)} "
          f"cert={tot_cert:3d} mir={tot_mir:3d} orbits={[r['cert_count'] for r in orbits_res]}")

    mod_leaf = f"Ox{debt}"
    pkg = f"{PKG_PREFIX}.{mod_leaf}"
    out_dir = out_src / mod_leaf
    out_dir.mkdir(parents=True, exist_ok=True)

    in_sha = sha256_str(json.dumps([r["cert_leaves"] for r in orbits_res]) + info["stmt"])
    hdr = emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib W7+Schläfli package for nliOx3q1h_{debt}")

    # 1. Cfg.lean (ZERO-MATHLIB)
    face_expr = "rootBox"
    if pin_y4:
        face_expr = f"pinLoBox ({face_expr}) 3"
    if pin_y1:
        face_expr = f"pinLoBox ({face_expr}) 0"
    cfg_lines = [
        hdr.rstrip("\n"),
        f"/- {pkg}.Cfg — Zero-Mathlib debt config, face box, and 7 V4 wing-slab orbit boxes for `nliOx3q1h_{debt}`. -/",
        f"import {ENGINE_MOD}.Y4MonoCore",
        "",
        f"namespace {pkg}",
        "",
        f"open {ENGINE_MOD}",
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
    for oname, m1, m2, m4, m5 in WING_ORBITS:
        cfg_lines.append(f"noncomputable def orb_{oname} : CBox6 := wingOrbitBox faceBox wingCut {bool_str(m1)} {bool_str(m2)} {bool_str(m4)} {bool_str(m5)}")
    cfg_lines.append("")
    cfg_lines.append(f"end {pkg}\n")
    emit.write_lean_file(out_dir / "Cfg.lean", "\n".join(cfg_lines), forbid_heavy_imports=True)

    # 2. Pack batches across shards (<= 50 leaves/shard, batches of <= 5 leaves within each orbit!)
    # Each batch item: (oname, leaf_list)
    orbit_batches: list[tuple[str, int, list[dict]]] = []
    for r in orbits_res:
        oname = r["oname"]
        lvs = r["cert_leaves"]
        for bi, start in enumerate(range(0, len(lvs), 5)):
            orbit_batches.append((oname, bi, lvs[start : start + 5]))

    shards: list[list[tuple[str, int, list[dict]]]] = []
    cur_sh: list[tuple[str, int, list[dict]]] = []
    cur_cnt = 0
    for item in orbit_batches:
        sz = len(item[2])
        if cur_sh and cur_cnt + sz > 48:
            shards.append(cur_sh)
            cur_sh = []
            cur_cnt = 0
        cur_sh.append(item)
        cur_cnt += sz
    if cur_sh:
        shards.append(cur_sh)

    shard_names: list[str] = []
    # Map oname -> list of (sname, bname, okname)
    orbit_refs: dict[str, list[tuple[str, str, str]]] = {oname: [] for oname, *_ in WING_ORBITS}

    for si, sh_items in enumerate(shards):
        sname = f"Shard{si:02d}"
        shard_names.append(sname)
        n_lvs = sum(len(x[2]) for x in sh_items)
        lines = [
            hdr.rstrip("\n"),
            f"/- {pkg}.{sname} — Zero-Mathlib compact W7 face leaf shard ({n_lvs} cert leaves). -/",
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
        for oname, bi, lvs in sh_items:
            bname = f"b_{oname}_{bi}"
            okname = f"ok_{oname}_{bi}"
            orbit_refs[oname].append((sname, bname, okname))
            lines.append(f"noncomputable def {bname} : List CompactLeaf := [")
            lines.append(",\n".join(leaf_lit(lf) for lf in lvs))
            lines.append("]")
            lines.append(f"theorem {okname} : checkLeafBatch cfg orb_{oname} {bname} = true := by decide +kernel")
            lines.append("")
        lines.append(f"end {pkg}.{sname}\n")
        emit.write_lean_file(out_dir / f"{sname}.lean", "\n".join(lines), forbid_heavy_imports=True)

    # 3. Main.lean
    sh_imports = "\n".join(f"import {pkg}.{s}" for s in shard_names)
    main_lines = [
        hdr.rstrip("\n"),
        f"/- {pkg}.Main — Compact end-to-end proof of `nliOx3q1h_{debt}` ({tot_cert} cert + {tot_mir} mirror = {tot_cert + tot_mir} W7 face leaves). -/",
        f"import {ENGINE_MOD}.Y4Mono",
        f"import {PKG_PREFIX}.SharedDeriv.Main",
        f"import {pkg}.Cfg",
        sh_imports,
        "import Kepler.Nli.Banks.Rest.NliBanks17",
        "",
        f"namespace {pkg}.Main",
        "",
        f"open {ENGINE_MOD}",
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

    # Emit 7 orbit proofs
    for r in orbits_res:
        oname = r["oname"]
        refs = orbit_refs[oname]
        blist = ", ".join(f"{pkg}.{sn}.{bn}" for sn, bn, _ in refs)
        main_lines.append(f"noncomputable def batches_{oname} : List (List CompactLeaf) := [{blist}]")
        main_lines.append(f"noncomputable def tree_{oname} : CompactTree :=")
        main_lines.append(f"  {render_tree(r['tree'])}")
        main_lines.append(f"theorem hrootB_{oname} : checkOxRootB cfg orb_{oname} = true := by decide +kernel")
        main_lines.append(f"theorem htree_{oname} : checkCompactTree ((batches_{oname}.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) orb_{oname} tree_{oname} = true := by decide +kernel")
        main_lines.append(f"theorem hbatches_{oname} : ∀ b ∈ batches_{oname}, checkLeafBatch cfg orb_{oname} b = true := by")
        main_lines.append("  intro b hb")
        main_lines.append(f"  simp only [batches_{oname}, List.mem_cons, List.not_mem_nil, or_false] at hb")
        if len(refs) == 1:
            sn, _, okn = refs[0]
            main_lines.append(f"  subst hb; exact {pkg}.{sn}.{okn}")
        else:
            rc = " | ".join("rfl" for _ in refs)
            main_lines.append(f"  rcases hb with {rc}")
            for sn, _, okn in refs:
                main_lines.append(f"  · exact {pkg}.{sn}.{okn}")
        main_lines.append(f"theorem pos_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append(f"  oxDebt_pos_of_compact cfg orb_{oname} batches_{oname} tree_{oname} hrootB_{oname} hbatches_{oname} htree_{oname}")
        main_lines.append("")

    # Derive `hd2_face : ∀ x, (tBox (wingSlabD2Box faceBox wingCut)).mem x → 0 < oxDerivTarget .d2 cfg x`
    main_lines.append("theorem hfaceRootB : checkDerivRootB cfg faceBox = true := by decide +kernel")
    main_lines.append(f"theorem hsub_d2 : boxSubB (wingSlabD2Box faceBox wingCut) box_{d2_ref} = true := by decide +kernel")
    if d2_ref == "d2_i14":
        # Direct match! (same cB, cBb, gHalf, lmMask)
        main_lines.append("theorem hd2_face : ∀ x, (tBox (wingSlabD2Box faceBox wingCut)).mem x → 0 < oxDerivTarget .d2 cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append("  have href := d2_i14_pos x (boxSubB_mem hsub_d2 hx)")
        main_lines.append("  have hsubW : boxSubB (wingSlabD2Box faceBox wingCut) wideDerivBox = true := by decide +kernel")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg faceBox hfaceRootB")
        main_lines.append("  have hxf : (tBox faceBox).mem x := boxSubB_mem (by decide +kernel : boxSubB (wingSlabD2Box faceBox wingCut) faceBox = true) hx")
        main_lines.append("  have hD : 0 < deltaXY x := by unfold deltaXY; linarith [hrc.delta_ge50 x hxf]")
        main_lines.append("  exact oxDeriv2_mono_B_Bb (cfgRef := cfg_d2_i14) (cfg := cfg) rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_d2_i14, qrToQ, tQR, QR.toQ]) (by norm_num [cfg, cfg_d2_i14, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hxf 0) (hrc.coord_pos x hxf 1) (upsX105_pos_of_sub hsubW x hx) (dXPartY2_pos_of_sub hsubW x hx) hD href")
    else:
        main_lines.append("theorem hsub_d2_wide : boxSubB (wingSlabD2Box faceBox wingCut) wideDerivBox = true := by decide +kernel")
        main_lines.append("theorem hsub_d2_face : boxSubB (wingSlabD2Box faceBox wingCut) faceBox = true := by decide +kernel")
        main_lines.append("theorem hd2_face : ∀ x, (tBox (wingSlabD2Box faceBox wingCut)).mem x → 0 < oxDerivTarget .d2 cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append(f"  have href := {d2_ref}_pos x (boxSubB_mem hsub_d2 hx)")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg faceBox hfaceRootB")
        main_lines.append("  have hxf : (tBox faceBox).mem x := boxSubB_mem hsub_d2_face hx")
        main_lines.append("  have hD : 0 < deltaXY x := by unfold deltaXY; linarith [hrc.delta_ge50 x hxf]")
        main_lines.append(f"  exact oxDeriv2_mono_B_Bb (cfgRef := cfg_{d2_ref}) (cfg := cfg) rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_{d2_ref}, qrToQ, tQR, QR.toQ]) (by norm_num [cfg, cfg_{d2_ref}, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hxf 0) (hrc.coord_pos x hxf 1) (upsX105_pos_of_sub hsub_d2_wide x hx) (dXPartY2_pos_of_sub hsub_d2_wide x hx) hD href")
    main_lines.append("")

    # Combine 7 orbits via `oxDebt_wing_slab_7orbits`
    main_lines.append("theorem pos_face : ∀ x, (tBox faceBox).mem x → 0 < oxGenFCfg cfg x :=")
    main_lines.append("  oxDebt_wing_slab_7orbits cfg faceBox wingCut")
    main_lines.append("    (derivRootCond_of_checkDerivRootB cfg faceBox hfaceRootB)")
    main_lines.append("    rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩")
    main_lines.append("    (by unfold h0; norm_num [wingCut, qrToQ, tQR, QR.toQ])")
    main_lines.append("    hd2_face pos_0R pos_1R pos_2a pos_2b pos_2c pos_3R pos_4R")
    main_lines.append("")

    # Lift from `faceBox` to `rootBox` via `oxDebt_pin_y1` (if pin_y1) and `oxDebt_pin_y4` (if pin_y4)
    if not pin_y4 and not pin_y1:
        main_lines.append("theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x := pos_face")
    elif pin_y4 and not pin_y1:
        assert d4_ref is not None
        main_lines.append("theorem hrootB : checkDerivRootB cfg rootBox = true := by decide +kernel")
        main_lines.append(f"theorem hsub_d4 : boxSubB rootBox box_{d4_ref} = true := by decide +kernel")
        main_lines.append("theorem hd4_root : ∀ x, (tBox rootBox).mem x → 0 < oxDerivTarget .d4Full cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg rootBox hrootB")
        main_lines.append(f"  have halg1 := {d4_ref}_pos x (boxSubB_mem hsub_d4 hx)")
        main_lines.append(f"  have halg2 := oxDerivAlg4_mono_B (cfg1 := cfg_{d4_ref}) (cfg2 := cfg) rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_{d4_ref}, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hx 0) (hrc.coord_pos x hx 3) halg1")
        main_lines.append("  have h3 : 2 * h0 ≤ x 3 := by have h := hrc.lm_ok x hx 3; simpa [cfg, vec6] using h")
        main_lines.append("  have hD : 0 < deltaXY x := by unfold deltaXY; linarith [hrc.delta_ge50 x hx]")
        main_lines.append("  exact oxDeriv4_full_of_alg h3 hD halg2")
        main_lines.append("")
        main_lines.append("theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_pin_y4 cfg rootBox (derivRootCond_of_checkDerivRootB cfg rootBox hrootB) rfl hd4_root pos_face")
    elif pin_y4 and pin_y1:
        # n1_i9: first lift 4D -> 5D (`pinLoBox rootBox 3`) via `oxDebt_pin_y1` + `d1_i9_pos`, then 5D -> 6D via `oxDebt_pin_y4`!
        assert d4_ref is not None
        main_lines.append("theorem h5dRootB : checkDerivRootB cfg (pinLoBox rootBox 3) = true := by decide +kernel")
        main_lines.append("theorem hsub_d1 : boxSubB (pinLoBox rootBox 3) box_d1_i9 = true := by decide +kernel")
        main_lines.append("theorem pos_5d : ∀ x, (tBox (pinLoBox rootBox 3)).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_pin_y1 cfg (pinLoBox rootBox 3) (derivRootCond_of_checkDerivRootB cfg (pinLoBox rootBox 3) h5dRootB) rfl")
        main_lines.append("    (fun x hx => by")
        main_lines.append("      have h := d1_i9_pos x (boxSubB_mem hsub_d1 hx)")
        main_lines.append("      have heq : oxDerivTarget .d1 cfg x = oxDerivTarget .d1 cfg_d1_i9 x := by")
        main_lines.append("        unfold oxDerivTarget oxDerivAlg1 oxDerivCoef")
        main_lines.append("        have hlm : ∀ i : Fin 6, cfg.lmMask i = cfg_d1_i9.lmMask i := fun i => by fin_cases i <;> rfl")
        main_lines.append("        simp [cfg, cfg_d1_i9, qrToQ, tQR, QR.toQ, hlm]")
        main_lines.append("      rw [heq]; exact h)")
        main_lines.append("    pos_face")
        main_lines.append("")
        main_lines.append("theorem hrootB : checkDerivRootB cfg rootBox = true := by decide +kernel")
        main_lines.append(f"theorem hsub_d4 : boxSubB rootBox box_{d4_ref} = true := by decide +kernel")
        main_lines.append("theorem hd4_root : ∀ x, (tBox rootBox).mem x → 0 < oxDerivTarget .d4Full cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg rootBox hrootB")
        main_lines.append(f"  have halg1 := {d4_ref}_pos x (boxSubB_mem hsub_d4 hx)")
        main_lines.append(f"  have halg2 := oxDerivAlg4_mono_B (cfg1 := cfg_{d4_ref}) (cfg2 := cfg) rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_{d4_ref}, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hx 0) (hrc.coord_pos x hx 3) halg1")
        main_lines.append("  have h3 : 2 * h0 ≤ x 3 := by have h := hrc.lm_ok x hx 3; simpa [cfg, vec6] using h")
        main_lines.append("  have hD : 0 < deltaXY x := by unfold deltaXY; linarith [hrc.delta_ge50 x hx]")
        main_lines.append("  exact oxDeriv4_full_of_alg h3 hD halg2")
        main_lines.append("")
        main_lines.append("theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_pin_y4 cfg rootBox (derivRootCond_of_checkDerivRootB cfg rootBox hrootB) rfl hd4_root pos_5d")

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
    return {"debt": debt, "shards": shard_names, "cert": tot_cert, "mirror": tot_mir}


def emit_l0_dom_debt(debt: str, dom_debt: str, info: dict, out_src: Path) -> dict:
    """Emit 0-leaf L0 dominance proof (`Oxn1_i11/Main.lean`, `Oxn1_i12/Main.lean` from `Oxn1_i13`)."""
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
  linarith

end {pkg}.Main
"""
    )
    emit.write_lean_file(out_dir / "Main.lean", src, forbid_heavy_imports=False)
    print(f"  [L0]   {debt:7s} dominated by {dom_debt} (0 leaves!)")
    return {"debt": debt, "shards": [], "cert": 0, "mirror": 0}


def main():
    ap = argparse.ArgumentParser(description="Emit zero-Mathlib Ox-F4-y4-0atan-11 Lean certs from saved JSON seeds.")
    ap.add_argument("--certs-dir", type=Path, default=CERTS_DIR)
    ap.add_argument("--out-src", type=Path, default=OUT_SRC)
    ap.add_argument("--plan-out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    debts = {d: parse_ox_debt_from_nli(NLI_PATH, d) for d in ALL_11_DEBTS}

    print("=== 1. Emitting SharedDeriv from saved certs ===")
    sd = emit_shared_deriv(debts, args.out_src, args.certs_dir)

    print("\n=== 2. Emitting all 11 debts from saved certs ===")
    plan = [
        ("n1_i20", F("2.28"), False, False, None,    "d2_1920"),
        ("n1_i19", F("2.28"), False, False, None,    "d2_1920"),
        ("n1_i0",  F("2.24"), True,  False, "d4_01", "d2_01"),
        ("n1_i1",  F("2.24"), True,  False, "d4_01", "d2_01"),
        ("n1_i9",  F("2.20"), True,  True,  "d4_u7", "d2_u6"),
        ("n1_i15", F("2.20"), True,  False, "d4_u7", "d2_u6"),
        ("n1_i13", F("2.20"), True,  False, "d4_u7", "d2_u6"),
        ("n1_i14", F("2.22"), True,  False, "d4_u7", "d2_i14"),
        ("n1_i10", F("2.20"), True,  False, "d4_u7", "d2_u6"),
    ]
    results = {}
    for dname, cut, py4, py1, d4r, d2r in plan:
        results[dname] = emit_active_debt(
            dname, debts[dname], cut=cut, pin_y4=py4, pin_y1=py1,
            d4_ref=d4r, d2_ref=d2r, out_src=args.out_src, certs_dir=args.certs_dir,
        )
    for dom in ("n1_i11", "n1_i12"):
        results[dom] = emit_l0_dom_debt(dom, "n1_i13", debts[dom], args.out_src)

    deriv_tot = sum(v["cert_count"] for v in sd["solved"].values())
    face_tot = sum(v["cert"] for v in results.values())
    print(f"\n=== SUMMARY ({time.time() - t0:.1f}s) ===")
    print(f"  SharedDeriv cert leaves: {deriv_tot} ({len(sd['shards'])} zero-Mathlib shards)")
    print(f"  Face W7 cert leaves:     {face_tot} ({sum(len(v['shards']) for v in results.values())} zero-Mathlib shards)")
    print(f"  GRAND TOTAL cert leaves: {deriv_tot + face_tot}")

    if args.plan_out is not None:
        compile_plan = {
            "shared_deriv_shards": sd["shards"],
            "debts_order": [p[0] for p in plan] + ["n1_i11", "n1_i12"],
            "debt_shards": {d: results[d]["shards"] for d in results},
            "deriv_leaves": {k: v["cert_count"] for k, v in sd["solved"].items()},
            "face_leaves": {d: results[d]["cert"] for d in results},
        }
        args.plan_out.parent.mkdir(parents=True, exist_ok=True)
        args.plan_out.write_text(json.dumps(compile_plan, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
