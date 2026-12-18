#!/usr/bin/env python3
# RETIRED EMIT PATH (Wave 3A): the tracked lean/Kepler/LP/DenseCore/Checker*.lean and Sound{Geo,Cache}.lean
# are hand-maintained since the Wave 3A kernel-twin split; this script is kept for its family tables
# (imported by gen_dense_fleet.py) and as historical provenance. Do not re-emit over the tracked files.
"""Self-contained generator for the DenseCore soundness stack:
  - `MxD3A.lean` + `MxD3B.lean`: 64 general-E Mixed16 dart3 row supplies (0 new NLI)
  - `SoundAlign{A,B,C,D,E,F}.lean`: 156 direct-accumulate alignment theorems (26/file)
  - `SoundMxGeo.lean`: 17 `Dart3BoxSat` builders + `RHBLO`/`RHBHI`/`yy1`/`yy2` + 68-arm MX dispatch
  - `SoundGeo.lean`: 43-arm M3 + 45-arm M2 + 68-arm MX -> `denseRowStep_sound` ->
    `runDenseRows_sound` -> `checkDenseLeaf_sound` -> `not_contravening_of_checkDenseTree`

Pure Standard Three (`[propext, Classical.choice, Quot.sound]`), ZERO `sorry`,
ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO hardcoded local paths.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = Path(os.environ.get("KEPLER_REPO", str(HERE.parents[1])))
sys.path.insert(0, str(REPO / "codegen" / "lib"))
sys.path.insert(0, str(HERE))

import emit as E  # noqa: E402
import gen_dense_core as G  # noqa: E402

M3_NON_INL = {"ineq116", "ineq117", "rho_def_neg", "tau6"}


def famx_expr(nm: str) -> str:
    if nm in G.M3_KEPT and nm not in M3_NON_INL:
        return f"FamX.inl Fam.{nm}"
    return f"FamX.{nm}"


def load_mx_d3_meta(repo: Path) -> dict[str, tuple[str, bool, bool]]:
    txt = (
        (repo / "lean/Kepler/LP/DenseCore/MxD3A.lean").read_text(encoding="utf-8")
        + "\n"
        + (repo / "lean/Kepler/LP/DenseCore/MxD3B.lean").read_text(encoding="utf-8")
    )
    out: dict[str, tuple[str, bool, bool]] = {}
    for nm in G.MX_KEPT:
        if nm.startswith("ineq"):
            m = re.search(rf"theorem mSatRX_{nm}_gen\b(.*?):= by", txt, re.S)
            assert m, nm
            sig = m.group(1)
            box = re.search(r"Dart3BoxSat[^\n]+(Box\w+)", sig).group(1)
            out[nm] = (box, "tauVEF_p2" in sig, "6.25" in sig)
    return out


def load_m2_d3_meta(repo: Path) -> dict[str, tuple[str, bool]]:
    txt = (repo / "lean/Kepler/Text/LP/M25/Fleet/M25CheckSoundM2d3.lean").read_text()
    box_map = {
        (1, 0, 0): "dart3BoxSat_apexFlat",
        (2, 0, 0): "dart3BoxSat_apexSupFlat",
        (0, 1, 1): "dart3BoxSat_apexA",
        (1, 1, 0): "dart3BoxSat_apexfA",
        (1, 0, 1): "dart3BoxSat_apexffA",
    }
    out: dict[str, tuple[str, bool]] = {}
    for nm, cls in G.BOX_D3_M2.items():
        m = re.search(rf"theorem mSatRX_{nm}_gen\b(.*?):= by", txt, re.S)
        assert m, nm
        sig = m.group(1)
        out[nm] = (box_map[cls], "tauVEF_p2" in sig)
    return out


def unpack_and_chain(n: int, var: str = "hc") -> list[str]:
    if n == 1:
        return [var]
    cur = var
    parts = []
    for _ in range(n - 1):
        parts.append(f"{cur}.2")
        cur = f"{cur}.1"
    parts.append(cur)
    parts.reverse()
    return parts


# ---------------------------------------------------------------------------
# 1. Generate MxD3A.lean & MxD3B.lean (64 general-E dart3 supplies)
# ---------------------------------------------------------------------------

def emit_mxd3(repo: Path, out_dir: Path) -> None:
    d3_mx = sorted(nm for nm in G.MX_KEPT if nm.startswith("ineq"))
    assert len(d3_mx) == 52
    src_path = repo / "lean/Kepler/Text/LP/GeoCore/LpModelSatXM2d3.lean"
    raw = src_path.read_text()
    sha_in = hashlib.sha256(raw.encode()).hexdigest()

    blocks: dict[str, str] = {}
    matches = list(re.finditer(r"^theorem mSatRX_(ineq\d+)_guarded\b", raw, re.M))
    for idx, m in enumerate(matches):
        nm = m.group(1)
        start = m.start()
        end = (
            matches[idx + 1].start()
            if idx + 1 < len(matches)
            else raw.find("\nend Kepler.Text.LP.GeoCore.ModelX.M2D3")
        )
        if nm in d3_mx:
            blk = raw[start:end].strip()
            blk = "\n".join(l for l in blk.splitlines() if not l.startswith("#print axioms"))
            blk = blk.replace(
                f"theorem mSatRX_{nm}_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)",
                f"theorem mSatRX_{nm}_gen (ctx : LpGeoCtx)",
            )
            assert "(hE : ctx.E = ESTD ctx.V)" not in blk, nm
            blocks[nm] = blk
    assert len(blocks) == 52

    preamble = """import Kepler.Text.LP.GeoCore.LpModelSatXd3

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.DenseCore.MxD3Gen

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX Kepler.Text.LP.GeoCore.ModelX.D3

private theorem lpIneq_of_id (hlpineq : Kepler.Assembly.LpIneqs) (id : String)
    (hid : id ∈ Kepler.Assembly.idsLpIneqs) :
    Kepler.Assembly.lpIneqProp id :=
  hlpineq id hid

"""
    for part, seg in [("A", d3_mx[:26]), ("B", d3_mx[26:])]:
        body = preamble + "\n\n".join(blocks[nm] for nm in seg) + "\n\nend Kepler.Text.LP.DenseCore.MxD3Gen\n"
        out = out_dir / f"MxD3{part}.lean"
        hdr = E.make_header(
            generator="codegen/lp_densecore/gen_dense_sound.py",
            input_sha256=sha_in,
            note=f"General-E dart3/dart3Big nonlinear row supplies {part} ({len(seg)} Mixed16 families, 0 hE)",
        )
        src = hdr + body
        sha = E.write_lean_file(out, src, max_lines=2000)
        print(f"Wrote {out} ({src.count(chr(10))} lines, sha={sha[:12]})")


# ---------------------------------------------------------------------------
# 2. Generate SoundAlign{A..F}.lean (156 families, 26/file)
# ---------------------------------------------------------------------------

ID_TO_HYP: dict[str, tuple[str, str]] = {
    # node
    "ni.ynId": ("hn_yn_lt", "hn_yn"),
    "ni.lnId": ("hn_ln_lt", "hn_ln"),
    "ni.rhoId": ("hn_rho_lt", "hn_rho"),
    # face
    "fi.solId": ("hf_sol_lt", "hf_sol"),
    "fi.tauId": ("hf_tau_lt", "hf_tau"),
    # dart
    "di.y1Id": ("hd_y1_lt", "hd_y1"),
    "di.y2Id": ("hd_y2_lt", "hd_y2"),
    "di.y3Id": ("hd_y3_lt", "hd_y3"),
    "di.y5Id": ("hd_y5_lt", "hd_y5"),
    "di.y6Id": ("hd_y6_lt", "hd_y6"),
    "di.azId": ("hd_az_lt", "hd_az"),
    "di.rhId": ("hd_rh_lt", "hd_rh"),
    # dart3
    "d3.y1Id": ("h3_y1_lt", "h3_y1"),
    "d3.y2Id": ("h3_y2_lt", "h3_y2"),
    "d3.y3Id": ("h3_y3_lt", "h3_y3"),
    "d3.y4Id": ("h3_y4_lt", "h3_y4"),
    "d3.y5Id": ("h3_y5_lt", "h3_y5"),
    "d3.y6Id": ("h3_y6_lt", "h3_y6"),
    "d3.az1Id": ("h3_az1_lt", "h3_az1"),
    "d3.az2Id": ("h3_az2_lt", "h3_az2"),
    "d3.az3Id": ("h3_az3_lt", "h3_az3"),
    "d3.rh1Id": ("h3_rh1_lt", "h3_rh1"),
    "d3.rh2Id": ("h3_rh2_lt", "h3_rh2"),
    "d3.rh3Id": ("h3_rh3_lt", "h3_rh3"),
    "d3.solId": ("h3_sol_lt", "h3_sol"),
    "d3.tauId": ("h3_tau_lt", "h3_tau"),
    "d3.oppNextY2Id": ("h3_onY2_lt", "h3_onY2"),
    "d3.oppNextY6Id": ("h3_onY6_lt", "h3_onY6"),
    "d3.oppNextAzId": ("h3_onAz_lt", "h3_onAz"),
    "d3.yapexY5Id": ("h3_yaY5_lt", "h3_yaY5"),
    "d3.yapexY6Id": ("h3_yaY6_lt", "h3_yaY6"),
    # dart4
    "d4.y1Id": ("h4_y1_lt", "h4_y1"),
    "d4.y2Id": ("h4_y2_lt", "h4_y2"),
    "d4.y3Id": ("h4_y3_lt", "h4_y3"),
    "d4.y5Id": ("h4_y5_lt", "h4_y5"),
    "d4.y6Id": ("h4_y6_lt", "h4_y6"),
    "d4.y5PrevId": ("h4_y5p_lt", "h4_y5p"),
    "d4.y6PrevId": ("h4_y6p_lt", "h4_y6p"),
    "d4.y5NextId": ("h4_y5n_lt", "h4_y5n"),
    "d4.y6NextId": ("h4_y6n_lt", "h4_y6n"),
    "d4.azId": ("h4_az_lt", "h4_az"),
    "d4.tauId": ("h4_tau_lt", "h4_tau"),
    # dart5 & dart6
    "d5.tauId": ("h5_tau_lt", "h5_tau"),
    "d6.tauId": ("h6_tau_lt", "h6_tau"),
}

DOM_INFO = {
    "node": ("dgc.nE", "ni", "dgc.nodeInfoTree.getD 2 i defaultNodeInfo",
             "obtain ⟨hn_v, hn_yn_lt, hn_ln_lt, hn_rho_lt, hn_yn, hn_ln, hn_rho, hn_az_lt, hn_rh_lt, hn_az_sum, hn_rh_sum⟩ := hcv.nodeInfo_spec i hi"),
    "face": ("dgc.nF", "fi", "dgc.faceInfoTree.getD 2 i defaultFaceInfo",
             "obtain ⟨hf_len, hf_old, hf_sol_lt, hf_tau_lt, hf_sol, hf_tau, hf_az_lt, hf_rh_lt, hf_az_sum, hf_rh_sum⟩ := hcv.faceInfo_spec i hi"),
    "dart": ("dgc.nD", "di", "dgc.dartInfoTree.getD 3 i defaultDartInfo",
             "obtain ⟨hd_d, hd_fi, hd_old, hd_v1, hd_v1_lt, hd_y1_lt, hd_y2_lt, hd_y3_lt, hd_y5_lt, hd_y6_lt, hd_az_lt, hd_rh_lt, hd_y1, hd_y2, hd_y3, hd_y5, hd_y6, hd_az, hd_rh, hd_e5c, hd_e6c, hd_diag, hd_flen⟩ := hcv.dartInfo_spec i hi"),
    "dart3": ("dgc.nD3", "d3", "dgc.dk3Tree.getD 3 i defaultD3Info",
              "obtain ⟨h3_fi, h3_fi_lt, h3_old, h3_v1, h3_v2, h3_v3, h3_v1_lt, h3_v2_lt, h3_v3_lt, h3_e4i_lt, h3_e5i_lt, h3_e6i_lt, h3_e4_ed, h3_e5_ed, h3_e6_ed, h3_e4c, h3_e5c, h3_e6c, h3_y1_lt, h3_y2_lt, h3_y3_lt, h3_y4_lt, h3_y5_lt, h3_y6_lt, h3_az1_lt, h3_az2_lt, h3_az3_lt, h3_rh1_lt, h3_rh2_lt, h3_rh3_lt, h3_sol_lt, h3_tau_lt, h3_onY2_lt, h3_onY6_lt, h3_onAz_lt, h3_yaY5_lt, h3_yaY6_lt, h3_y1, h3_y2, h3_y3, h3_y4, h3_y5, h3_y6, h3_y4prv, h3_az1, h3_az2, h3_az3, h3_rh1, h3_rh2, h3_rh3, h3_sol, h3_tau, h3_onY2, h3_onY6, h3_onAz, h3_yaY5, h3_yaY6, h3_q23d, h3_q23a⟩ := hcv.dk3_spec i hi"),
    "dart4": ("dgc.nD4", "d4", "dgc.dk4Tree.getD 3 i defaultD4Info",
              "obtain ⟨h4_fi, h4_fi_lt, h4_old, h4_y1_lt, h4_y2_lt, h4_y3_lt, h4_y5_lt, h4_y6_lt, h4_y5p_lt, h4_y6p_lt, h4_y5n_lt, h4_y6n_lt, h4_az_lt, h4_tau_lt, h4_y1, h4_y2, h4_y3, h4_y5, h4_y6, h4_y5p, h4_y6p, h4_y5n, h4_y6n, h4_az, h4_tau, h4_e5c, h4_e6c, h4_ge3, h4_geS8, h4_q4, h4_p1⟩ := hcv.dk4_spec i hi"),
    "dart5": ("dgc.nD5", "d5", "dgc.dk5Tree.getD 3 i defaultD5Info",
              "obtain ⟨h5_fi, h5_fi_lt, h5_old, h5_tau_lt, h5_tau, h5_p0⟩ := hcv.dk5_spec i hi"),
    "dart6": ("dgc.nD6", "d6", "dgc.dk6Tree.getD 3 i defaultD6Info",
              "obtain ⟨h6_fi, h6_fi_lt, h6_old, h6_tau_lt, h6_tau⟩ := hcv.dk6_spec i hi"),
}


def emit_align_arm(
    nm: str,
    lits: dict[int, dict[str, str]],
    d3_boxes_mx: dict[str, str],
) -> str:
    dom = G.fam_domain(nm)
    dom_key = "face" if dom.startswith("face") else dom
    bound_expr, var_nm, info_expr, obtain_stmt = DOM_INFO[dom_key]
    fx = famx_expr(nm)
    parsed = {p: G.parse_row_expr(nm, lits[p][nm]) for p in range(3, 8)}
    kind = parsed[3][0]

    # Guard condition (faceK flen check or family guard)
    grd: str | None = None
    if dom.startswith("face"):
        k = int(dom[4:])
        grd = f"Nat.beq fi.flen {k}"
    else:
        grd = G.guard_expr(nm, d3_boxes_mx)

    if grd is not None:
        hreal_ty = (
            f"(hreal : ∀ (hi : i < {bound_expr}),\n"
            f"      let {var_nm} := {info_expr}\n"
            f"      ({grd}) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata ({fx}) i))"
        )
    else:
        hreal_ty = (
            f"(hreal : ∀ (hi : i < {bound_expr}),\n"
            f"      mSatRX st.ctx.P (modelOfReal st.ctx.gdata ({fx}) i))"
        )

    # Collect rewrites to evaluate PNTree8.eval t'
    eval_rws: list[str] = []
    if kind == "fixed":
        tlist3 = parsed[3][1]
        # Note: in Checker.lean, terms are nested in reverse order (last term is outermost)
        for vn, arg, c3 in reversed(tlist3):
            id_e = G.dense_id_expr(dom, vn, arg)
            lt_h, val_h = ID_TO_HYP[id_e]
            # Special case: y4 (prevDart d) uses h3_y4prv!
            if dom == "dart3" and "prevDart" in arg and vn == "y4":
                val_h = "h3_y4prv"
            fn = "PNTree8.eval_addN" if c3 < 0 else "PNTree8.eval_addP"
            eval_rws.append(f"rw [{fn} hcv.nVars_le _ _ {lt_h}, {val_h}]")
    elif kind == "nodeDarts_only":
        vn, c3 = parsed[3][2], parsed[3][3]
        fn = "PNTree8.eval_addNList" if c3 < 0 else "PNTree8.eval_addPList"
        lt_h = "hn_az_lt" if vn == "azim" else "hn_rh_lt"
        sum_h = "hn_az_sum" if vn == "azim" else "hn_rh_sum"
        eval_rws.append(f"rw [{fn} hcv.nVars_le _ _ _ _ {lt_h}, {sum_h}]")
    elif kind == "nodeDarts_cons":
        hvn, harg, hc3 = parsed[3][1]
        tvn, tc3 = parsed[3][2], parsed[3][3]
        tfn = "PNTree8.eval_addNList" if tc3 < 0 else "PNTree8.eval_addPList"
        tlt = "hn_az_lt" if tvn == "azim" else "hn_rh_lt"
        tsum = "hn_az_sum" if tvn == "azim" else "hn_rh_sum"
        hid_e = G.dense_id_expr(dom, hvn, harg)
        hlt, hval = ID_TO_HYP[hid_e]
        hfn = "PNTree8.eval_addN" if hc3 < 0 else "PNTree8.eval_addP"
        eval_rws.append(f"rw [{tfn} hcv.nVars_le _ _ _ _ {tlt}, {tsum}]")
        eval_rws.append(f"rw [{hfn} hcv.nVars_le _ _ {hlt}, {hval}]")
    elif kind == "pk_cons":
        hvn, harg, hc3 = parsed[3][1]
        tvn, tc3 = parsed[3][2], parsed[3][3]
        tfn = "PNTree8.eval_addNList" if tc3 < 0 else "PNTree8.eval_addPList"
        tlt = "hf_az_lt" if tvn == "azim" else "hf_rh_lt"
        tsum = "hf_az_sum" if tvn == "azim" else "hf_rh_sum"
        hid_e = G.dense_id_expr(dom, hvn, harg)
        hlt, hval = ID_TO_HYP[hid_e]
        hfn = "PNTree8.eval_addN" if hc3 < 0 else "PNTree8.eval_addP"
        eval_rws.append(f"rw [{tfn} hcv.nVars_le _ _ _ _ {tlt}, {tsum}]")
        eval_rws.append(f"rw [{hfn} hcv.nVars_le _ _ {hlt}, {hval}]")

    is_list_fam = kind != "fixed"
    list_simp = (
        ", List.map_append, lsumR_append, List.map_map, Function.comp_def, lsumR_map_mul_const"
        if is_list_fam
        else ""
    )
    list_simp_only_node = (
        ", List.map_map, Function.comp_def, lsumR_map_mul_const"
        if kind == "nodeDarts_only"
        else list_simp
    )

    ind = "      " if grd is not None else "    "
    p_arms = []
    for p in range(3, 8):
        p_arms.append(
            f"{ind}· dsimp only [rowSatXR, TermB.litRowB, litRowP{p}, litRowFam{p}, liftRow] at hsat\n"
            f"{ind}  simp only [selP_{p}, nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,\n"
            f"{ind}    Core.oppDart, GraphData.oppDart,\n"
            f"{ind}    List.map_cons, List.map_nil, lsumR, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero{list_simp_only_node}] at hsat ⊢\n"
            f"{ind}  have hmul := mul_le_mul_of_nonneg_left hsat (Nat.cast_nonneg mult)\n"
            f"{ind}  linarith"
        )
    p_block = "\n".join(p_arms)
    eval_block = ("\n" + ind).join(eval_rws)

    m3_set = set(G.M3_KEPT)
    m2_set = set(G.M2_KEPT)
    step_fn = "denseRowStepM3" if nm in m3_set else ("denseRowStepM2" if nm in m2_set else "denseRowStepMX")
    if grd is not None:
        return f"""theorem denseRowStep_align_{nm}
    {{st : LpGeoState}} {{fs : DenseFaceState}} {{dgc : DenseGraphCache}}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : {step_fn} dgc dps p .{nm} i mult t gp gn = some (t', gp', gn'))
    {hreal_ty} :
    (10 : ℝ) ^ p * (PNTree8.eval dgc.nVars (denseVal st dgc) t' -
                    PNTree8.eval dgc.nVars (denseVal st dgc) t) ≤
    ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) := by
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  dsimp only [{step_fn}] at hstep
  by_cases hi : i < {bound_expr}
  · rw [if_pos (Nat.blt_eq.mpr hi)] at hstep
    set {var_nm} := {info_expr}
    by_cases hgrd : ({grd}) = true
    · rw [if_pos hgrd] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      {obtain_stmt}
      have hsat : rowSatXR st.ctx.P (TermB.litRowB p ({fx}) st.ctx.gdata i) := by
        rw [TermB.litRowB_spec p ({fx}) st.ctx.gdata i hp.1 hp.2]
        exact rowValidOfReal st.ctx.gdata p hp ({fx}) i st.ctx.P st.ctx.nonnegP (hreal hi hgrd)
      {eval_block}
      rcases hp5 with rfl | rfl | rfl | rfl | rfl
{p_block}
    · rw [if_neg hgrd] at hstep; cases hstep
  · rw [if_neg (by simp [Nat.blt_eq, hi])] at hstep; cases hstep
"""
    else:
        return f"""theorem denseRowStep_align_{nm}
    {{st : LpGeoState}} {{fs : DenseFaceState}} {{dgc : DenseGraphCache}}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : {step_fn} dgc dps p .{nm} i mult t gp gn = some (t', gp', gn'))
    {hreal_ty} :
    (10 : ℝ) ^ p * (PNTree8.eval dgc.nVars (denseVal st dgc) t' -
                    PNTree8.eval dgc.nVars (denseVal st dgc) t) ≤
    ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) := by
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  dsimp only [{step_fn}] at hstep
  by_cases hi : i < {bound_expr}
  · rw [if_pos (Nat.blt_eq.mpr hi)] at hstep
    set {var_nm} := {info_expr}
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl, rfl⟩ := hstep
    {obtain_stmt}
    have hsat : rowSatXR st.ctx.P (TermB.litRowB p ({fx}) st.ctx.gdata i) := by
      rw [TermB.litRowB_spec p ({fx}) st.ctx.gdata i hp.1 hp.2]
      exact rowValidOfReal st.ctx.gdata p hp ({fx}) i st.ctx.P st.ctx.nonnegP (hreal hi)
    {eval_block}
    rcases hp5 with rfl | rfl | rfl | rfl | rfl
{p_block}
  · rw [if_neg (by simp [Nat.blt_eq, hi])] at hstep; cases hstep
"""


def emit_sound_align(repo: Path, out_dir: Path) -> None:
    lits = {p: G.parse_lit(repo, p) for p in range(3, 8)}
    d3_boxes_mx = G.load_d3_boxes_mx(repo)
    sha_in = hashlib.sha256(",".join(G.ALL_FAMS).encode()).hexdigest()

    helpers = """private theorem selP_3 (a3 a4 a5 a6 a7 : Nat) : selP 3 a3 a4 a5 a6 a7 = a3 := rfl
private theorem selP_4 (a3 a4 a5 a6 a7 : Nat) : selP 4 a3 a4 a5 a6 a7 = a4 := rfl
private theorem selP_5 (a3 a4 a5 a6 a7 : Nat) : selP 5 a3 a4 a5 a6 a7 = a5 := rfl
private theorem selP_6 (a3 a4 a5 a6 a7 : Nat) : selP 6 a3 a4 a5 a6 a7 = a6 := rfl
private theorem selP_7 (a3 a4 a5 a6 a7 : Nat) : selP 7 a3 a4 a5 a6 a7 = a7 := rfl

private theorem lsumR_append (l1 l2 : List ℝ) : lsumR (l1 ++ l2) = lsumR l1 + lsumR l2 := by
  induction l1 with
  | nil => simp [lsumR]
  | cons x xs ih => simp only [List.cons_append, lsumR, ih]; ring

private theorem lsumR_map_mul_const {α : Type} (l : List α) (c : ℝ) (f : α → ℝ) :
    lsumR (l.map (fun x => c * f x)) = c * (l.map f).sum := by
  induction l with
  | nil => simp [lsumR]
  | cons x xs ih => simp only [List.map_cons, lsumR, List.sum_cons, ih]; ring

"""
    preamble = """import Kepler.Text.LP.DenseCore.SoundCache

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Kepler.Text.LP.DenseCore

open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.RealEmit (modelOfReal rowValidOfReal)
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.DenseCore.Core
open Kepler.Text.LP.DenseCore.Sound

""" + helpers

    parts = ["A", "B", "C", "D", "E", "F"]
    assert len(G.ALL_FAMS) == 142
    for idx, part in enumerate(parts):
        seg = G.ALL_FAMS[idx * 24 : (idx + 1) * 24]
        arms = "\n".join(emit_align_arm(nm, lits, d3_boxes_mx) for nm in seg)
        body = preamble + arms + "\nend Kepler.Text.LP.DenseCore\n"
        out = out_dir / f"SoundAlign{part}.lean"
        hdr = E.make_header(
            generator="codegen/lp_densecore/gen_dense_sound.py",
            input_sha256=sha_in,
            note=f"Direct-accumulate PNTree8 row alignment theorems {part} ({len(seg)} DenseFam families)",
        )
        src = hdr + body
        sha = E.write_lean_file(out, src, max_lines=2000)
        print(f"Wrote {out} ({src.count(chr(10))} lines, sha={sha[:12]})")


# ---------------------------------------------------------------------------
# 3. Generate SoundMxGeo.lean (17 box builders + RHBLO/RHBHI/yy1/yy2 + 68-arm MX)
# ---------------------------------------------------------------------------

MX_BOX_ARITY: dict[str, tuple[str, int, bool]] = {
    "BoxApexFlatH":         ("denseBoxSat_apexFlatH", 4, False),
    "BoxApexFlatHll":       ("denseBoxSat_apexFlatHll", 6, False),
    "BoxApexFlatL":         ("denseBoxSat_apexFlatL", 4, False),
    "BoxApexStd3Hll":       ("denseBoxSat_apexStd3Hll", 6, False),
    "BoxApexStd3Lhh":       ("denseBoxSat_apexStd3Lhh", 6, False),
    "BoxApexStd3LllWxx":    ("denseBoxSat_apexStd3LllWxx", 7, False),
    "BoxApexStd3LllXww":    ("denseBoxSat_apexStd3LllXww", 8, False),
    "BoxApexStd3SmallHll":  ("denseBoxSat_apexStd3SmallHll", 6, False),
    "BoxDartHllN":          ("denseBoxSat_dartHllN", 6, False),
    "BoxDartHllW":          ("denseBoxSat_dartHllW", 7, False),
    "BoxDartMllN":          ("denseBoxSat_dartMllN", 7, False),
    "BoxDartMllW":          ("denseBoxSat_dartMllW", 8, False),
    "BoxDartStd3Big":       ("denseBoxSat_dartStd3Big", 4, True),
    "BoxDartStd3Big200218": ("denseBoxSat_dartStd3Big200218", 7, True),
    "BoxDartStd3Lw":        ("denseBoxSat_dartStd3Lw", 5, False),
    "BoxDartStd3Mini":      ("denseBoxSat_dartStd3Mini", 6, False),
    "BoxDartStd3Small":     ("denseBoxSat_dartStd3Small", 3, False),
}


def emit_sound_mxgeo(repo: Path, out_dir: Path) -> None:
    d3_meta = load_mx_d3_meta(repo)
    sha_in = hashlib.sha256(",".join(G.MX_KEPT).encode()).hexdigest()

    # Build the 68 arms of `denseRowStep_mx_sound`
    mx_arms: list[str] = []
    for nm in G.MX_KEPT:
        if nm == "RHBLO":
            mx_arms.append("""  | RHBLO =>
    refine denseRowStep_align_RHBLO hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    have hsp := hcv.dartInfo_spec i hi
    have hle := hdv.ynLe218_spec _ hsp.2.2.2.2.1 hc
    rw [hsp.2.2.2.1] at hle
    exact mSatRX_RHBLO_guarded st.ctx (List.mem_range.mpr (hcv.nD_eq ▸ hi)) (by show lpynFan (st.ctx.h _) ≤ 2.18; exact hle)""")
        elif nm == "RHBHI":
            mx_arms.append("""  | RHBHI =>
    refine denseRowStep_align_RHBHI hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    have hsp := hcv.dartInfo_spec i hi
    have hge := hdv.ynGe218_spec _ hsp.2.2.2.2.1 hc
    rw [hsp.2.2.2.1] at hge
    exact mSatRX_RHBHI_guarded st.ctx (List.mem_range.mpr (hcv.nD_eq ▸ hi)) (by show 2.18 ≤ lpynFan (st.ctx.h _); exact hge)""")
        elif nm == "yy1":
            mx_arms.append("""  | yy1 =>
    refine denseRowStep_align_yy1 hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    exact dense_mSatRX_yy1 hcv hdv hi hc""")
        elif nm == "yy2":
            mx_arms.append("""  | yy2 =>
    refine denseRowStep_align_yy2 hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    exact dense_mSatRX_yy2 hcv hdv hi hc""")
        else:
            box, has_tau, has_sum = d3_meta[nm]
            helper, arity, is_big = MX_BOX_ARITY[box]
            assert is_big == has_sum
            parts = unpack_and_chain(arity, "hc")
            if is_big:
                box_args = " ".join(parts[:-1])
                sum_arg = parts[-1]
                call_box = f"({helper} hpv hcv hdv hi {box_args})"
                call_sum = f" (dense_triBig_sum hcv hdv hi {sum_arg})"
            else:
                box_args = " ".join(parts)
                call_box = f"({helper} hpv hcv hdv hi {box_args})"
                call_sum = ""
            call_tau = (
                " (st.hlptau _ ⟨st.ctx.g (dk st.ctx.gdata 3 i), (st.ctx.g_dk_mem_dartsK (k := 3) him).1, rfl⟩)"
                if has_tau
                else ""
            )
            mx_arms.append(f"""  | {nm} =>
    refine denseRowStep_align_{nm} hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nD3_eq ▸ hi)
    exact mSatRX_{nm}_gen st.ctx hlpineq him {call_box}{call_tau}{call_sum}""")

    arms_block = "\n".join(mx_arms)

    body = f"""import Kepler.Text.LP.DenseCore.SoundDyn
import Kepler.Text.LP.DenseCore.SoundAlignD
import Kepler.Text.LP.DenseCore.SoundAlignE
import Kepler.Text.LP.DenseCore.SoundAlignF
import Kepler.Text.LP.DenseCore.MxD3A
import Kepler.Text.LP.DenseCore.MxD3B

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Kepler.Text.LP.DenseCore

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl nextEl fList GoodList)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.CondTemplate
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.ModelX.D3
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTransport
open Kepler.Text.LP.M25.Fleet.Core
open Kepler.Text.LP.M25.Fleet.Sound
open Kepler.Text.LP.DenseCore.Core
open Kepler.Text.LP.DenseCore.Sound
open Kepler.Text.LP.DenseCore.MxD3Gen

/-! ## §1 General-`E` dart y1..y6 coordinate identities & default bounds -/

private theorem dart_y_eqs' (st : LpGeoState) {{d : Nat × Nat}} (hd : d ∈ listOfDarts st.ctx.L) :
    st.ctx.P (.inl (.y1 d)) = ‖st.ctx.h d.1‖ ∧
    st.ctx.P (.inl (.y2 d)) = ‖st.ctx.h d.2‖ ∧
    st.ctx.P (.inl (.y3 d)) = ‖st.ctx.h (st.ctx.gdata.prevDart d).1‖ ∧
    st.ctx.P (.inl (.y4 d)) = dist (st.ctx.h (st.ctx.gdata.nextDart d).1) (st.ctx.h (st.ctx.gdata.nextDart d).2) ∧
    st.ctx.P (.inl (.y5 d)) = dist (st.ctx.h (st.ctx.gdata.prevDart d).1) (st.ctx.h (st.ctx.gdata.prevDart d).2) ∧
    st.ctx.P (.inl (.y6 d)) = dist (st.ctx.h d.1) (st.ctx.h d.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show y1Fan (st.ctx.g d) = _; unfold y1Fan; rw [st.ctx.hgdec]
  · show y2Fan (st.ctx.g d) = _; unfold y2Fan; rw [st.ctx.hgdec]
  · show y3Fan st.ctx.V st.ctx.E (st.ctx.g d) = _
    unfold y3Fan; rw [← st.ctx.g_prevDart hd, st.ctx.hgdec]
  · show y4Fan st.ctx.V st.ctx.E (st.ctx.g d) = _
    unfold y4Fan; rw [← st.ctx.g_nextDart hd, st.ctx.hgdec]
  · show y5Fan st.ctx.V st.ctx.E (st.ctx.g d) = _
    unfold y5Fan; rw [← st.ctx.g_prevDart hd, st.ctx.hgdec]
  · show y6Fan (st.ctx.g d) = _; unfold y6Fan; rw [st.ctx.hgdec]

private theorem dart_default_bounds' (st : LpGeoState) {{d : Nat × Nat}} (hd : d ∈ listOfDarts st.ctx.L) :
    (2 ≤ ‖st.ctx.h d.1‖ ∧ ‖st.ctx.h d.1‖ ≤ 2.52) ∧
    (2 ≤ ‖st.ctx.h d.2‖ ∧ ‖st.ctx.h d.2‖ ≤ 2.52) ∧
    (2 ≤ ‖st.ctx.h (st.ctx.gdata.prevDart d).1‖ ∧ ‖st.ctx.h (st.ctx.gdata.prevDart d).1‖ ≤ 2.52) ∧
    2 ≤ dist (st.ctx.h (st.ctx.gdata.nextDart d).1) (st.ctx.h (st.ctx.gdata.nextDart d).2) ∧
    2 ≤ dist (st.ctx.h (st.ctx.gdata.prevDart d).1) (st.ctx.h (st.ctx.gdata.prevDart d).2) ∧
    2 ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) := by
  have hd1 := st.ctx.g_mem_dart1 hd
  have hsub := st.ctx.hlpfan.2.2.2.1
  have hpack := st.ctx.hlpfan.2.2.2.2
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  obtain ⟨hnx, hpr⟩ := dart_next_prev_mem' st hd
  obtain ⟨e1, e2, e3, _, _, _⟩ := dart_y_eqs' st hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlo := y1_lo st.ctx.hfan hsub hd1; have hhi := y1_hi st.ctx.hfan hsub hd1
    rw [← e1]; change 2 ≤ y1Fan (st.ctx.g d) ∧ y1Fan (st.ctx.g d) ≤ 2.52
    exact ⟨hlo, by linarith⟩
  · have hlo := y2_lo st.ctx.hfan hsub hd1; have hhi := y2_hi st.ctx.hfan hsub hd1
    rw [← e2]; change 2 ≤ y2Fan (st.ctx.g d) ∧ y2Fan (st.ctx.g d) ≤ 2.52
    exact ⟨hlo, by linarith⟩
  · have hlo := y3_lo st.ctx.hfan hsub hd1; have hhi := y3_hi st.ctx.hfan hsub hd1
    rw [← e3]; change 2 ≤ y3Fan st.ctx.V st.ctx.E (st.ctx.g d) ∧ y3Fan st.ctx.V st.ctx.E (st.ctx.g d) ≤ 2.52
    exact ⟨hlo, by linarith⟩
  · simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan hpack (st.ctx.g_mem_dart1 hnx)
  · simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan hpack (st.ctx.g_mem_dart1 hpr)
  · simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan hpack hd1

private theorem dk3_perim_eq {{st : LpGeoState}} {{fs : DenseFaceState}} {{dgc : DenseGraphCache}}
    (hcv : DenseCacheValid st fs dgc) {{i : Nat}} (hi : i < dgc.nD3) :
    let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
    facePerim3 st d3.fi =
      st.ctx.P (.inl (.y4 (dk st.ctx.gdata 3 i))) +
      st.ctx.P (.inl (.y5 (dk st.ctx.gdata 3 i))) +
      st.ctx.P (.inl (.y6 (dk st.ctx.gdata 3 i))) := by
  have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nD3_eq ▸ hi)
  have hdL := st.ctx.dk_mem_darts him
  obtain ⟨_, _, _, e4, e5, e6⟩ := dart_y_eqs' st hdL
  have hsp := hcv.dk3_spec i hi
  set d := dk st.ctx.gdata 3 i
  have hfi_eq : (dgc.dk3Tree.getD 3 i defaultD3Info).fi = st.ctx.gdata.faceOf d := hsp.1
  have hfi_lt : st.ctx.gdata.faceOf d < st.ctx.L.length := by
    have := hsp.2.1; rw [hcv.nF_eq] at this; exact hfi_eq ▸ this
  obtain ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hdL
  obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
  have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL hdm
  have h3 : fL.length = 3 := by
    have hc := ctx_face_ncard_eq st.ctx hdL
    have hd3 := (st.ctx.g_dk_mem_dartsK (k := 3) him).2
    rw [hc, hff, listPairs_length] at hd3; exact hd3
  rcases fL with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at h3
  have hfL_getD : st.ctx.L.getD (st.ctx.gdata.faceOf d) [] = [a, b, c] := by
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hfL
    have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
    have hfo : st.ctx.gdata.faceOf d = j := by
      have hpl : j < st.ctx.gdata.pairLists.length := by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj
      have hmemj : d ∈ st.ctx.gdata.pairLists[j] := by
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]
        rw [hjeq, graphData_listPairs_eq]; exact hdm
      have hfind := List.findIdx?_eq_some_iff_getElem.mpr ⟨hpl,
        List.elem_eq_true_of_mem hmemj, fun k hk => by
          intro hkc
          have hkmem : d ∈ st.ctx.gdata.pairLists[k] := List.mem_of_elem_eq_true hkc
          have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hnd).2 k j (by omega) hpl hk
          exact hdisj hkmem hmemj⟩
      unfold GraphData.faceOf; rw [hfind, Option.getD_some]
    rw [hfo, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjeq]
  have hlp : Kepler.Assembly.listPairs [a, b, c] = [(a, b), (b, c), (c, a)] := rfl
  rw [hlp] at hff hdm
  have hnd3 : [(a, b), (b, c), (c, a)].Nodup := by
    rw [← hff]; exact Kepler.Text.TameLp.findFaceDarts_nodup st.ctx.hL.1 d
  have hnx_eq : st.ctx.gdata.nextDart d = nextEl [(a, b), (b, c), (c, a)] d := by
    change ({{ faces := st.ctx.L }} : GraphData).nextDart d = _
    rw [graphData_nextDart_eq_fList hdL, fList, hff]
  have hpr_eq : st.ctx.gdata.prevDart d = prevEl [(a, b), (b, c), (c, a)] d := by
    change ({{ faces := st.ctx.L }} : GraphData).prevDart d = _
    rw [graphData_prevDart_eq_prevEl hdL, hff]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3
  rcases hnd3 with ⟨⟨h12, h13⟩, h23, _⟩
  have hi0 : [(a, b), (b, c), (c, a)].idxOf (a, b) = 0 := List.idxOf_cons_self
  have hi1 : [(a, b), (b, c), (c, a)].idxOf (b, c) = 1 := by
    rw [List.idxOf_cons_ne _ h12, List.idxOf_cons_self]
  have hi2 : [(a, b), (b, c), (c, a)].idxOf (c, a) = 2 := by
    rw [List.idxOf_cons_ne _ h13, List.idxOf_cons_ne _ h23, List.idxOf_cons_self]
  have hbeq_dec : (instBEqProd : BEq (Nat × Nat)) = instBEqOfDecidableEq := by
    change BEq.mk _ = BEq.mk _; congr 1; funext ⟨x1, x2⟩ ⟨y1, y2⟩
    by_cases hx : x1 = y1 <;> by_cases hy : x2 = y2 <;> simp [BEq.beq, hx, hy]
  have hbeq_idx : ∀ y, @List.idxOf (Nat × Nat) instBEqOfDecidableEq y [(a, b), (b, c), (c, a)] =
      [(a, b), (b, c), (c, a)].idxOf y :=
    fun y => congrFun (congrFun (congrArg (@List.idxOf (Nat × Nat)) hbeq_dec.symm) y) _
  have hp_val : facePerim3 st (dgc.dk3Tree.getD 3 i defaultD3Info).fi =
      dist (st.ctx.h a) (st.ctx.h b) + dist (st.ctx.h b) (st.ctx.h c) + dist (st.ctx.h c) (st.ctx.h a) := by
    unfold facePerim3; rw [hfi_eq, hfL_getD]
  dsimp only; rw [hp_val, e4, e5, e6, hnx_eq, hpr_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with hd0 | hd0 | hd0
  · rw [hd0]; simp [nextEl, prevEl, hbeq_idx, hi0]; try linarith
  · rw [hd0]; simp [nextEl, prevEl, hbeq_idx, hi1]; try linarith
  · rw [hd0]; simp [nextEl, prevEl, hbeq_idx, hi2]

theorem dense_triBig_sum {{st : LpGeoState}} {{fs : DenseFaceState}} {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {{i : Nat}} (hi : i < dgc.nD3)
    (ht : bitTest dps.triBig (dgc.dk3Tree.getD 3 i defaultD3Info).fi = true) :
    (6.25 : ℝ) ≤ st.ctx.P (.inl (.y4 (dk st.ctx.gdata 3 i))) +
      st.ctx.P (.inl (.y5 (dk st.ctx.gdata 3 i))) +
      st.ctx.P (.inl (.y6 (dk st.ctx.gdata 3 i))) := by
  have hsp := hcv.dk3_spec i hi
  have hge := hdv.triBig_spec _ hsp.2.1 ht
  rw [dk3_perim_eq hcv hi] at hge; exact hge

theorem dense_triSmall_sum {{st : LpGeoState}} {{fs : DenseFaceState}} {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {{i : Nat}} (hi : i < dgc.nD3)
    (ht : bitTest dps.triSmall (dgc.dk3Tree.getD 3 i defaultD3Info).fi = true) :
    st.ctx.P (.inl (.y4 (dk st.ctx.gdata 3 i))) +
      st.ctx.P (.inl (.y5 (dk st.ctx.gdata 3 i))) +
      st.ctx.P (.inl (.y6 (dk st.ctx.gdata 3 i))) ≤ (6.25 : ℝ) := by
  have hsp := hcv.dk3_spec i hi
  have hle := hdv.triSmall_spec _ hsp.2.1 ht
  rw [dk3_perim_eq hcv hi] at hle; exact hle

theorem dense_mSatRX_yy1 {{st : LpGeoState}} {{fs : DenseFaceState}} {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {{i : Nat}} (hi : i < dgc.nD3)
    (ht : bitTest dps.triBig (dgc.dk3Tree.getD 3 i defaultD3Info).fi = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .yy1 i) := by
  have h := dense_triBig_sum hcv hdv hi ht
  change (6.25 : ℝ) ≤ y4Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 3 i)) +
    y5Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 3 i)) +
    y6Fan (st.ctx.g (dk st.ctx.gdata 3 i)) at h
  unpack_row; norm_num; linarith

theorem dense_mSatRX_yy2 {{st : LpGeoState}} {{fs : DenseFaceState}} {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {{i : Nat}} (hi : i < dgc.nD3)
    (ht : bitTest dps.triSmall (dgc.dk3Tree.getD 3 i defaultD3Info).fi = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .yy2 i) := by
  have h := dense_triSmall_sum hcv hdv hi ht
  change y4Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 3 i)) +
    y5Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 3 i)) +
    y6Fan (st.ctx.g (dk st.ctx.gdata 3 i)) ≤ (6.25 : ℝ) at h
  unpack_row; norm_num; linarith

/-! ## §2 Helper extractors from `DenseCacheValid` + `DenseDynValid` for `dk3` -/

private theorem dk3_edge_dist_eq {{st : LpGeoState}} {{dgc : DenseGraphCache}}
    {{ei : Nat}} {{d : Nat × Nat}}
    (hed : let e := dgc.edges.getD ei (0, 0); (e.1 = d.1 ∧ e.2 = d.2) ∨ (e.1 = d.2 ∧ e.2 = d.1)) :
    dist (st.ctx.h (dgc.edges.getD ei (0, 0)).1) (st.ctx.h (dgc.edges.getD ei (0, 0)).2) =
      dist (st.ctx.h d.1) (st.ctx.h d.2) := by
  rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

private theorem dk3_edge_ge225 {{st : LpGeoState}} {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hdv : DenseDynValid st dgc dps) {{ei : Nat}} {{d : Nat × Nat}}
    (hlt : ei < dgc.nEd)
    (hed : let e := dgc.edges.getD ei (0, 0); (e.1 = d.1 ∧ e.2 = d.2) ∨ (e.1 = d.2 ∧ e.2 = d.1))
    (hb : bitTest dps.yeGe225 ei = true) :
    (2.25 : ℝ) ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) := by
  have h := hdv.yeGe225_spec ei hlt hb
  dsimp only at h
  rwa [dk3_edge_dist_eq hed] at h

private theorem dk3_edge_le225 {{st : LpGeoState}} {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hdv : DenseDynValid st dgc dps) {{ei : Nat}} {{d : Nat × Nat}}
    (hlt : ei < dgc.nEd)
    (hed : let e := dgc.edges.getD ei (0, 0); (e.1 = d.1 ∧ e.2 = d.2) ∨ (e.1 = d.2 ∧ e.2 = d.1))
    (hb : bitTest dps.yeLe225 ei = true) :
    dist (st.ctx.h d.1) (st.ctx.h d.2) ≤ (2.25 : ℝ) := by
  have h := hdv.yeLe225_spec ei hlt hb
  dsimp only at h
  rwa [dk3_edge_dist_eq hed] at h

private theorem dk3_cls0_bounds {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}}
    (hpv : PathStateValid st0 (toM25PS fs) st) {{d : Nat × Nat}} (hd : d ∈ listOfDarts st.ctx.L)
    (hc : Core.edgeClass fs d = 0) :
    (2 : ℝ) ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) ∧ dist (st.ctx.h d.1) (st.ctx.h d.2) ≤ (2.52 : ℝ) := by
  rw [edgeClass_eq_m25] at hc
  exact ((hpv.edgeClass_bounds hd).1 hc).2

private theorem dk3_cls1_bounds {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}}
    (hpv : PathStateValid st0 (toM25PS fs) st) {{d : Nat × Nat}} (hd : d ∈ listOfDarts st.ctx.L)
    (hc : Core.edgeClass fs d = 1) :
    (2.52 : ℝ) ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) ∧ dist (st.ctx.h d.1) (st.ctx.h d.2) ≤ Real.sqrt 8 := by
  rw [edgeClass_eq_m25] at hc
  exact (hpv.edgeClass_bounds hd).2.1 hc

/-! ## §3 The 17 `Dart3BoxSat` builders from `DenseCacheValid` + `DenseDynValid` -/

"""

    # Generate all 17 box builders cleanly and uniformly!
    box_specs = [
        ("denseBoxSat_apexFlatH", "BoxApexFlatH",
         [("h1", "bitTest dps.ynGe218 d3.v1 = true"), ("hc4", "d3.e4Cls = 1"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨by rw [← h3_v1]; exact hdv.ynGe218_spec _ h3_v1_lt h1, b1.2⟩", "b2", "b3",
          "dk3_cls1_bounds hpv hnx (h3_e4c ▸ hc4)", "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_apexFlatHll", "BoxApexFlatHll",
         [("h1", "bitTest dps.ynGe218 d3.v1 = true"), ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("hc4", "d3.e4Cls = 1"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨by rw [← h3_v1]; exact hdv.ynGe218_spec _ h3_v1_lt h1, b1.2⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "dk3_cls1_bounds hpv hnx (h3_e4c ▸ hc4)", "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_apexFlatL", "BoxApexFlatL",
         [("h1", "bitTest dps.ynLe218 d3.v1 = true"), ("hc4", "d3.e4Cls = 1"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨b1.1, by rw [← h3_v1]; exact hdv.ynLe218_spec _ h3_v1_lt h1⟩", "b2", "b3",
          "dk3_cls1_bounds hpv hnx (h3_e4c ▸ hc4)", "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_apexStd3Hll", "BoxApexStd3Hll",
         [("h1", "bitTest dps.ynGe218 d3.v1 = true"), ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("hc4", "d3.e4Cls = 0"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨by rw [← h3_v1]; exact hdv.ynGe218_spec _ h3_v1_lt h1, b1.2⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "dk3_cls0_bounds hpv hnx (h3_e4c ▸ hc4)", "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_apexStd3Lhh", "BoxApexStd3Lhh",
         [("h1", "bitTest dps.ynLe218 d3.v1 = true"), ("h2", "bitTest dps.ynGe218 d3.v2 = true"), ("h3", "bitTest dps.ynGe218 d3.v3 = true"),
          ("hc4", "d3.e4Cls = 0"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨b1.1, by rw [← h3_v1]; exact hdv.ynLe218_spec _ h3_v1_lt h1⟩",
          "⟨by rw [← h3_v2]; exact hdv.ynGe218_spec _ h3_v2_lt h2, b2.2⟩",
          "⟨by rw [← h3_v3]; exact hdv.ynGe218_spec _ h3_v3_lt h3, b3.2⟩",
          "dk3_cls0_bounds hpv hnx (h3_e4c ▸ hc4)", "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_apexStd3LllWxx", "BoxApexStd3LllWxx",
         [("h1", "bitTest dps.ynLe218 d3.v1 = true"), ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("h4ge", "bitTest dps.yeGe225 d3.e4i = true"), ("hc4", "d3.e4Cls = 0"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨b1.1, by rw [← h3_v1]; exact hdv.ynLe218_spec _ h3_v1_lt h1⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "⟨dk3_edge_ge225 hdv h3_e4i_lt h3_e4_ed h4ge, (dk3_cls0_bounds hpv hnx (h3_e4c ▸ hc4)).2⟩",
          "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_apexStd3LllXww", "BoxApexStd3LllXww",
         [("h1", "bitTest dps.ynLe218 d3.v1 = true"), ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("hc4", "d3.e4Cls = 0"), ("h5ge", "bitTest dps.yeGe225 d3.e5i = true"), ("hc5", "d3.e5Cls = 0"),
          ("h6ge", "bitTest dps.yeGe225 d3.e6i = true"), ("hc6", "d3.e6Cls = 0")],
         ["⟨b1.1, by rw [← h3_v1]; exact hdv.ynLe218_spec _ h3_v1_lt h1⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "dk3_cls0_bounds hpv hnx (h3_e4c ▸ hc4)",
          "⟨dk3_edge_ge225 hdv h3_e5i_lt h3_e5_ed h5ge, (dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)).2⟩",
          "⟨dk3_edge_ge225 hdv h3_e6i_lt h3_e6_ed h6ge, (dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)).2⟩"]),
        ("denseBoxSat_apexStd3SmallHll", "BoxApexStd3SmallHll",
         [("h1", "bitTest dps.ynGe218 d3.v1 = true"), ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("h4", "bitTest dps.yeLe225 d3.e4i = true"), ("h5", "bitTest dps.yeLe225 d3.e5i = true"), ("h6", "bitTest dps.yeLe225 d3.e6i = true")],
         ["⟨by rw [← h3_v1]; exact hdv.ynGe218_spec _ h3_v1_lt h1, b1.2⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "⟨b4lo, dk3_edge_le225 hdv h3_e4i_lt h3_e4_ed h4⟩",
          "⟨b5lo, dk3_edge_le225 hdv h3_e5i_lt h3_e5_ed h5⟩",
          "⟨b6lo, dk3_edge_le225 hdv h3_e6i_lt h3_e6_ed h6⟩"]),
        ("denseBoxSat_dartHllN", "BoxDartHllN",
         [("h1", "bitTest dps.ynGe236 d3.v1 = true"), ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("h4", "bitTest dps.yeLe225 d3.e4i = true"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨by rw [← h3_v1]; exact hdv.ynGe236_spec _ h3_v1_lt h1, b1.2⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "⟨b4lo, dk3_edge_le225 hdv h3_e4i_lt h3_e4_ed h4⟩",
          "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_dartHllW", "BoxDartHllW",
         [("h1", "bitTest dps.ynGe236 d3.v1 = true"), ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("h4ge", "bitTest dps.yeGe225 d3.e4i = true"), ("hc4", "d3.e4Cls = 0"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨by rw [← h3_v1]; exact hdv.ynGe236_spec _ h3_v1_lt h1, b1.2⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "⟨dk3_edge_ge225 hdv h3_e4i_lt h3_e4_ed h4ge, (dk3_cls0_bounds hpv hnx (h3_e4c ▸ hc4)).2⟩",
          "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_dartMllN", "BoxDartMllN",
         [("h1lo", "bitTest dps.ynGe218 d3.v1 = true"), ("h1hi", "bitTest dps.ynLe236 d3.v1 = true"),
          ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("h4", "bitTest dps.yeLe225 d3.e4i = true"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨by rw [← h3_v1]; exact hdv.ynGe218_spec _ h3_v1_lt h1lo, by rw [← h3_v1]; exact hdv.ynLe236_spec _ h3_v1_lt h1hi⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "⟨b4lo, dk3_edge_le225 hdv h3_e4i_lt h3_e4_ed h4⟩",
          "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_dartMllW", "BoxDartMllW",
         [("h1lo", "bitTest dps.ynGe218 d3.v1 = true"), ("h1hi", "bitTest dps.ynLe236 d3.v1 = true"),
          ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("h4ge", "bitTest dps.yeGe225 d3.e4i = true"), ("hc4", "d3.e4Cls = 0"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨by rw [← h3_v1]; exact hdv.ynGe218_spec _ h3_v1_lt h1lo, by rw [← h3_v1]; exact hdv.ynLe236_spec _ h3_v1_lt h1hi⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "⟨dk3_edge_ge225 hdv h3_e4i_lt h3_e4_ed h4ge, (dk3_cls0_bounds hpv hnx (h3_e4c ▸ hc4)).2⟩",
          "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_dartStd3Big", "BoxDartStd3Big",
         [("hc4", "d3.e4Cls = 0"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["b1", "b2", "b3",
          "dk3_cls0_bounds hpv hnx (h3_e4c ▸ hc4)", "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_dartStd3Big200218", "BoxDartStd3Big200218",
         [("h1", "bitTest dps.ynLe218 d3.v1 = true"), ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("hc4", "d3.e4Cls = 0"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨b1.1, by rw [← h3_v1]; exact hdv.ynLe218_spec _ h3_v1_lt h1⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "dk3_cls0_bounds hpv hnx (h3_e4c ▸ hc4)", "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_dartStd3Lw", "BoxDartStd3Lw",
         [("h1", "bitTest dps.ynLe218 d3.v1 = true"), ("h4ge", "bitTest dps.yeGe225 d3.e4i = true"),
          ("hc4", "d3.e4Cls = 0"), ("hc5", "d3.e5Cls = 0"), ("hc6", "d3.e6Cls = 0")],
         ["⟨b1.1, by rw [← h3_v1]; exact hdv.ynLe218_spec _ h3_v1_lt h1⟩", "b2", "b3",
          "⟨dk3_edge_ge225 hdv h3_e4i_lt h3_e4_ed h4ge, (dk3_cls0_bounds hpv hnx (h3_e4c ▸ hc4)).2⟩",
          "dk3_cls0_bounds hpv hpr (h3_e5c ▸ hc5)", "dk3_cls0_bounds hpv hd (h3_e6c ▸ hc6)"]),
        ("denseBoxSat_dartStd3Mini", "BoxDartStd3Mini",
         [("h1", "bitTest dps.ynLe218 d3.v1 = true"), ("h2", "bitTest dps.ynLe218 d3.v2 = true"), ("h3", "bitTest dps.ynLe218 d3.v3 = true"),
          ("h4", "bitTest dps.yeLe225 d3.e4i = true"), ("h5", "bitTest dps.yeLe225 d3.e5i = true"), ("h6", "bitTest dps.yeLe225 d3.e6i = true")],
         ["⟨b1.1, by rw [← h3_v1]; exact hdv.ynLe218_spec _ h3_v1_lt h1⟩",
          "⟨b2.1, by rw [← h3_v2]; exact hdv.ynLe218_spec _ h3_v2_lt h2⟩",
          "⟨b3.1, by rw [← h3_v3]; exact hdv.ynLe218_spec _ h3_v3_lt h3⟩",
          "⟨b4lo, dk3_edge_le225 hdv h3_e4i_lt h3_e4_ed h4⟩",
          "⟨b5lo, dk3_edge_le225 hdv h3_e5i_lt h3_e5_ed h5⟩",
          "⟨b6lo, dk3_edge_le225 hdv h3_e6i_lt h3_e6_ed h6⟩"]),
        ("denseBoxSat_dartStd3Small", "BoxDartStd3Small",
         [("h4", "bitTest dps.yeLe225 d3.e4i = true"), ("h5", "bitTest dps.yeLe225 d3.e5i = true"), ("h6", "bitTest dps.yeLe225 d3.e6i = true")],
         ["b1", "b2", "b3",
          "⟨b4lo, dk3_edge_le225 hdv h3_e4i_lt h3_e4_ed h4⟩",
          "⟨b5lo, dk3_edge_le225 hdv h3_e5i_lt h3_e5_ed h5⟩",
          "⟨b6lo, dk3_edge_le225 hdv h3_e6i_lt h3_e6_ed h6⟩"]),
    ]

    for fn_nm, box_nm, hyps, goals in box_specs:
        hyp_str = "\n".join(f"    ({hn} : {ht.replace('d3.', '(dgc.dk3Tree.getD 3 i defaultD3Info).')})" for hn, ht in hyps)
        goals_str = ",\n    ".join(goals)
        body += f"""theorem {fn_nm} {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}}
    {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hpv : PathStateValid st0 (toM25PS fs) st)
    (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    {{i : Nat}} (hi : i < dgc.nD3)
{hyp_str} :
    Dart3BoxSat st.ctx.gdata st.ctx.P i {box_nm} := by
  have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nD3_eq ▸ hi)
  have hd := st.ctx.dk_mem_darts him; obtain ⟨hnx, hpr⟩ := dart_next_prev_mem' st hd
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := dart_y_eqs' st hd
  obtain ⟨b1, b2, b3, b4lo, b5lo, b6lo⟩ := dart_default_bounds' st hd
  obtain ⟨_, _, _, h3_v1, h3_v2, h3_v3, h3_v1_lt, h3_v2_lt, h3_v3_lt,
    h3_e4i_lt, h3_e5i_lt, h3_e6i_lt, h3_e4_ed, h3_e5_ed, h3_e6_ed,
    h3_e4c, h3_e5c, h3_e6c, _⟩ := hcv.dk3_spec i hi
  unfold Dart3BoxSat {box_nm}; dsimp only; rw [e1, e2, e3, e4, e5, e6]
  exact ⟨{goals_str}⟩

"""

    body += """/-! ## §4 68-arm Mixed16 DenseRowStep Soundness Dispatcher -/

theorem denseRowStepMX_sound (hlpineq : LpIneqs)
    {st0 : LpGeoState} {fs : DenseFaceState} {st : LpGeoState}
    {dgc : DenseGraphCache} {dps : DenseDynState}
    (hpv : PathStateValid st0 (toM25PS fs) st)
    (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (fam : DenseFamMX)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p fam i mult t gp gn = some (t', gp', gn')) :
    (10 : ℝ) ^ p * (PNTree8.eval dgc.nVars (denseVal st dgc) t' -
                    PNTree8.eval dgc.nVars (denseVal st dgc) t) ≤
    ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) := by
  cases fam with
""" + arms_block + """

end Kepler.Text.LP.DenseCore
"""
    out = out_dir / "SoundMxGeo.lean"
    hdr = E.make_header(
        generator="codegen/lp_densecore/gen_dense_sound.py",
        input_sha256=sha_in,
        note="17 DenseCore Dart3BoxSat builders + RHBLO/RHBHI/yy1/yy2 + 68-arm Mixed16 row soundness",
    )
    src = hdr + body
    sha = E.write_lean_file(out, src, max_lines=2000)
    print(f"Wrote {out} ({src.count(chr(10))} lines, sha={sha[:12]})")


# ---------------------------------------------------------------------------
# 4. Generate SoundGeo.lean (M3 43 + M2 45 + MX 68 + full tree soundness)
# ---------------------------------------------------------------------------

def emit_sound_geo(repo: Path, out_dir: Path) -> None:
    m2_d3 = load_m2_d3_meta(repo)
    sha_in = hashlib.sha256(",".join(G.ALL_FAMS).encode()).hexdigest()

    # Build M3 arms (43)
    m3_arms: list[str] = []
    uncond_head_dart = {"RHA", "RHB"}
    uncond_head_node = {"ln_def", "ln_def_neg", "rho_def", "rho_def_neg"}
    uncond_orbit_node = {"azim_sum", "azim_sum_neg", "rhazim_sum", "rhazim_sum_neg"}
    for nm in G.M3_KEPT:
        if nm in uncond_head_dart:
            m3_arms.append(f"""  | {nm} =>
    refine denseRowStep_align_{nm} hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi => ?_)
    exact mSatRX_uncondHead st.ctx (by decide) (List.mem_range.mpr (hcv.nD_eq ▸ hi))""")
        elif nm in uncond_head_node:
            m3_arms.append(f"""  | {nm} =>
    refine denseRowStep_align_{nm} hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi => ?_)
    exact mSatRX_uncondHead st.ctx (by decide) (List.mem_range.mpr (hcv.nE_eq ▸ hi))""")
        elif nm in uncond_orbit_node:
            m3_arms.append(f"""  | {nm} =>
    refine denseRowStep_align_{nm} hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi => ?_)
    exact mSatRX_uncondOrbit st.ctx (by decide) (List.mem_range.mpr (hcv.nE_eq ▸ hi))""")
        elif nm.startswith("sol_sum"):
            k = int(nm.replace("_neg", "")[-1])
            m3_arms.append(f"""  | {nm} =>
    refine denseRowStep_align_{nm} hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    rw [Nat.beq_eq] at hc; have hsp := hcv.faceInfo_spec i hi; rw [hsp.1] at hc
    exact mSatRX_uncondOrbit st.ctx (by decide) ((mem_faceKIdx_iff _ {k} i).mpr ⟨hcv.nF_eq ▸ hi, hc⟩)""")
        elif nm.startswith("tau_sum"):
            k = int(nm.replace("_neg", "")[-1])
            m3_arms.append(f"""  | {nm} =>
    refine denseRowStep_align_{nm} hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    rw [Nat.beq_eq] at hc; have hsp := hcv.faceInfo_spec i hi; rw [hsp.1] at hc
    exact mSatRX_tauSums st.ctx st.hlptau (by decide) ((mem_faceKIdx_iff _ {k} i).mpr ⟨hcv.nF_eq ▸ hi, hc⟩)""")
        elif nm == "ineq106":
            m3_arms.append("""  | ineq106 =>
    refine denseRowStep_align_ineq106 hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    exact mSatRX_m3_std_ineq106 hlpineq hmain hpv hcv hi hc.1 hc.2""")
        elif nm in [f"ineq{k}" for k in range(107, 118)]:
            m3_arms.append(f"""  | {nm} =>
    refine denseRowStep_align_{nm} hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    exact mSatRX_m3_std_dk3 hlpineq hmain hpv hcv hi hc .{nm} (by simp)""")
        elif nm in ("ineq119", "ineq120", "tau4"):
            m3_arms.append(f"""  | {nm} =>
    refine denseRowStep_align_{nm} hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    exact mSatRX_m3_std_dk4 hlpineq hmain hpv hcv hi hc .{nm} (by simp)""")
        elif nm == "tau5":
            m3_arms.append("""  | tau5 =>
    refine denseRowStep_align_tau5 hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    exact mSatRX_m3_std_tau5 hlpineq hmain hpv hcv hi hc""")
        elif nm == "tau6":
            m3_arms.append("""  | tau6 =>
    refine denseRowStep_align_tau6 hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    exact mSatRX_m3_std_tau6 hlpineq hmain hpv hcv hi hc""")
        else:
            raise ValueError(f"Unhandled M3 fam: {nm}")

    # Build M2 arms (45)
    m2_arms: list[str] = []
    for nm in G.M2_KEPT:
        if nm in m2_d3:
            box_fn, has_tau = m2_d3[nm]
            tau_arg = (
                " (st.hlptau _ ⟨st.ctx.g (dk st.ctx.gdata 3 i), (st.ctx.g_dk_mem_dartsK (k := 3) him).1, rfl⟩)"
                if has_tau
                else ""
            )
            m2_arms.append(f"""  | {nm} =>
    refine denseRowStep_align_{nm} hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    have hsp := hcv.dk3_spec i hi
    have h4 := edgeClass_eq_m25 fs _ ▸ hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hc.1.1
    have h5 := edgeClass_eq_m25 fs _ ▸ hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hc.1.2
    have h6 := edgeClass_eq_m25 fs _ ▸ hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hc.2
    have him : i ∈ dartKIdx st.ctx.gdata 3 := List.mem_range.mpr (hcv.nD3_eq ▸ hi)
    exact mSatRX_{nm}_gen st.ctx hlpineq him ({box_fn} hpv him h4 h5 h6){tau_arg}""")
        elif nm == "ineq104":
            m2_arms.append("""  | ineq104 =>
    refine denseRowStep_align_ineq104 hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h5c, h6c, hge3, _, _, _⟩ := hcv.dk4_spec i hi
    rw [h5c, edgeClass_eq_m25] at hc; rw [h6c, edgeClass_eq_m25] at hc; rw [hge3, inPairs_eq_m25] at hc
    exact mSatRX_ineq104_gen hlpineq hpv (List.mem_range.mpr (hcv.nD4_eq ▸ hi)) hc.1.1 hc.1.2 hc.2""")
        elif nm == "ineq73":
            m2_arms.append("""  | ineq73 =>
    refine denseRowStep_align_ineq73 hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h5c, h6c, _, hgeS8, _, _⟩ := hcv.dk4_spec i hi
    rw [h5c, edgeClass_eq_m25] at hc; rw [h6c, edgeClass_eq_m25] at hc; rw [hgeS8, inPairs_eq_m25] at hc
    exact mSatRX_ineq73_gen hlpineq hpv (List.mem_range.mpr (hcv.nD4_eq ▸ hi)) hc.1.1 hc.1.2 hc.2""")
        elif nm == "ineq74":
            m2_arms.append("""  | ineq74 =>
    refine denseRowStep_align_ineq74 hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h5c, h6c, _, hgeS8, _, _⟩ := hcv.dk4_spec i hi
    rw [h5c, edgeClass_eq_m25] at hc; rw [h6c, edgeClass_eq_m25] at hc; rw [hgeS8, inPairs_eq_m25] at hc
    exact mSatRX_ineq74_gen hlpineq hpv (List.mem_range.mpr (hcv.nD4_eq ▸ hi)) hc.1.1 hc.1.2 hc.2""")
        elif nm == "ineq105":
            m2_arms.append("""  | ineq105 =>
    refine denseRowStep_align_ineq105 hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h5c, h6c, hgeS8, _⟩ := hcv.dartInfo_spec i hi
    rw [h5c, edgeClass_eq_m25] at hc; rw [h6c, edgeClass_eq_m25] at hc; rw [hgeS8, inPairs_eq_m25] at hc
    exact mSatRX_ineq105_gen hlpineq hpv (List.mem_range.mpr (hcv.nD_eq ▸ hi)) hc.1.1 hc.1.2 hc.2""")
        elif nm == "ineq118":
            m2_arms.append("""  | ineq118 =>
    refine denseRowStep_align_ineq118 hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    obtain ⟨hfi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq4, _⟩ := hcv.dk4_spec i hi
    rw [hq4, hfi, isQuad4Face_eq_m25] at hc
    exact mSatRX_ineq118_gen hmain hpv (List.mem_range.mpr (hcv.nD4_eq ▸ hi)) hc""")
        elif nm == "perimZ":
            m2_arms.append("""  | perimZ =>
    refine denseRowStep_align_perimZ hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    obtain ⟨hfi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq4, _⟩ := hcv.dk4_spec i hi
    rw [hq4, hfi, isQuad4Face_eq_m25] at hc
    exact mSatRX_perimZ_gen hpv (List.mem_range.mpr (hcv.nD4_eq ▸ hi)) hc""")
        elif nm == "tau5h":
            m2_arms.append("""  | tau5h =>
    refine denseRowStep_align_tau5h hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    obtain ⟨hfi, _, _, _, _, hp0⟩ := hcv.dk5_spec i hi
    rw [hp0, hfi, isPent0Face_eq_m25] at hc
    exact mSatRX_tau5h_gen hmain hpv (List.mem_range.mpr (hcv.nD5_eq ▸ hi)) hc""")
        elif nm == "tauB4h":
            m2_arms.append("""  | tauB4h =>
    refine denseRowStep_align_tauB4h hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    obtain ⟨hfi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp1⟩ := hcv.dk4_spec i hi
    let di : Kepler.Text.LP.M3.Core.DartInfo :=
      ⟨dk st.ctx.gdata 4 i, st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i),
       (st.ctx.gdata.faces.getD (st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i)) []).length,
       st.ctx.gdata.nextDart (dk st.ctx.gdata 4 i), st.ctx.gdata.prevDart (dk st.ctx.gdata 4 i)⟩
    rw [hp1, hfi, isPent1Face_eq_m25 fs _ _ _ _ di rfl rfl] at hc
    exact mSatRX_tauB4h_gen hmain hpv (List.mem_range.mpr (hcv.nD4_eq ▸ hi)) hc""")
        elif nm == "crossdiag":
            m2_arms.append("""  | crossdiag =>
    refine denseRowStep_align_crossdiag hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hqd, _⟩ := hcv.dk3_spec i hi
    rw [hqd, isQuad23Diag_eq_m25] at hc
    exact mSatRX_crossdiag_gen hlpineq hpv (List.mem_range.mpr (hcv.nD3_eq ▸ hi)) hc""")
        elif nm == "yapex_sup_flat":
            m2_arms.append("""  | yapex_sup_flat =>
    refine denseRowStep_align_yapex_sup_flat hcv dps p hp i mult t gp gn t' gp' gn' hstep (fun hi hc => ?_)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hqa⟩ := hcv.dk3_spec i hi
    rw [hqa, isQuad23Apex_eq_m25] at hc
    exact mSatRX_yapex_gen hlpineq hpv (List.mem_range.mpr (hcv.nD3_eq ▸ hi)) hc""")
        else:
            raise ValueError(f"Unhandled M2 fam: {nm}")

    m3_block = "\n".join(m3_arms)
    m2_block = "\n".join(m2_arms)

    # Note: for M2 d3 arms, let's use clean `obtain` instead of `.2.2.2...`!
    m2_arms_clean: list[str] = []
    for arm in m2_arms:
        if "hsp.2.2.2" in arm:
            arm = arm.replace(
                "    have hsp := hcv.dk3_spec i hi\n"
                "    have h4 := edgeClass_eq_m25 fs _ ▸ hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hc.1.1\n"
                "    have h5 := edgeClass_eq_m25 fs _ ▸ hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hc.1.2\n"
                "    have h6 := edgeClass_eq_m25 fs _ ▸ hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hc.2",
                "    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h4c, h5c, h6c, _⟩ := hcv.dk3_spec i hi\n"
                "    have h4 := (edgeClass_eq_m25 fs _).symm.trans (h4c.symm.trans hc.1.1)\n"
                "    have h5 := (edgeClass_eq_m25 fs _).symm.trans (h5c.symm.trans hc.1.2)\n"
                "    have h6 := (edgeClass_eq_m25 fs _).symm.trans (h6c.symm.trans hc.2)",
            )
        m2_arms_clean.append(arm)
    m2_block = "\n".join(m2_arms_clean)

    body = f"""import Kepler.Text.LP.DenseCore.SplitMixed
import Kepler.Text.LP.DenseCore.SoundAlignA
import Kepler.Text.LP.DenseCore.SoundAlignB
import Kepler.Text.LP.DenseCore.SoundAlignC
import Kepler.Text.LP.DenseCore.SoundMxGeo
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM3Geo
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM2Geo
import Kepler.Text.LP.M25.Fleet.M25CheckSoundM2d3

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Kepler.Text.LP.DenseCore

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl nextEl fList GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums
open Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR
open Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTransport
open Kepler.Text.LP.GeoCore.SplitTauPent
open Kepler.Text.LP.GeoCore.GeoCoreXBody
open Kepler.Text.LP.M3.Sound
open Kepler.Text.LP.M25.Fleet.Sound
open Kepler.Text.LP.M25.Fleet.M2D3Gen
open Kepler.Text.LP.DenseCore.Core
open Kepler.Text.LP.DenseCore.Sound
open Kepler.Text.LP.DenseCore.SplitMixed

/-! ## §1 Untouched-face M3 std-only helpers (reusing `untouchedFace_point_eq`) -/

private theorem faceOf_eq_of_nodup' (g : GraphData) (hnd : g.darts.Nodup)
    {{d : Nat × Nat}} {{j : Nat}} (hj : j < g.pairLists.length) (hdm : d ∈ g.pairLists[j]) :
    g.faceOf d = j := by
  have hfind : g.pairLists.findIdx? (fun f => f.contains d) = some j := by
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨hj, List.elem_eq_true_of_mem hdm, fun k hk => ?_⟩
    intro hkc
    have hkmem : d ∈ g.pairLists[k] := List.mem_of_elem_eq_true hkc
    have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hnd).2 k j (by omega) hj hk
    exact hdisj hkmem hdm
  unfold GraphData.faceOf; rw [hfind, Option.getD_some]

private theorem exists_dr_idx' {{g : GraphData}} {{d : Nat × Nat}} (hd : d ∈ g.darts) :
    ∃ i ∈ dartIdx g, dr g i = d := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  exact ⟨i, List.mem_range.mpr hi, by
    unfold dr; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩

private theorem exists_dk_idx' {{g : GraphData}} {{k : Nat}} {{fL : List Nat}} {{d : Nat × Nat}}
    (hfL : fL ∈ g.faces) (hlen : fL.length = k) (hd : d ∈ Kepler.Assembly.listPairs fL) :
    ∃ i ∈ dartKIdx g k, dk g k i = d := by
  have hmem : d ∈ g.dartsK k := by
    unfold GraphData.dartsK
    refine List.mem_flatten.mpr ⟨Kepler.Assembly.listPairs fL, ?_, hd⟩
    refine List.mem_filterMap.mpr ⟨(fL, Kepler.Assembly.listPairs fL), ?_, by simp [hlen]⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
    have hjz : j < (g.faces.zip g.pairLists).length := by simp [GraphData.pairLists, hj]
    have heq : (g.faces.zip g.pairLists)[j] = (g.faces[j], Kepler.Assembly.listPairs g.faces[j]) := by
      simp [GraphData.pairLists, graphData_listPairs_eq]
    rw [← heq]; exact List.getElem_mem hjz
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨i, List.mem_range.mpr hi, by
    unfold dk; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩

private theorem mSatRX_m3_std_ineq106 (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}} {{dgc : DenseGraphCache}}
    (hpv : PathStateValid st0 (toM25PS fs) st) (hcv : DenseCacheValid st fs dgc)
    {{i : Nat}} (hi : i < dgc.nD)
    (hold0 : (dgc.dartInfoTree.getD 3 i defaultDartInfo).isOld = true)
    (hfl3 : 3 < (dgc.dartInfoTree.getD 3 i defaultDartInfo).flen) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq106) i) := by
  have hM0 : ModelSatR2 st0.ctx.gdata true st0.ctx.P := st0.modelSatR2_of_std hpv.st0_std hlpineq hmain
  obtain ⟨_, hfi_eq, hold_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hflen_eq⟩ := hcv.dartInfo_spec i hi
  set fi := (dgc.dartInfoTree.getD 3 i defaultDartInfo).fi
  have hold : (toM25PS fs).oldFlags.getD fi false = true := by simpa [toM25PS, hold_eq] using hold0
  have hdL := st.ctx.dr_mem_darts (List.mem_range.mpr (hcv.nD_eq ▸ hi))
  have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
  obtain ⟨ps', hps', hm⟩ := List.mem_flatten.mp hdL
  obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
  have hjeq : st.ctx.gdata.faceOf (dr st.ctx.gdata i) = j := by
    refine faceOf_eq_of_nodup' st.ctx.gdata hnd (by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj) ?_
    simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa [graphData_listPairs_eq]
  have hfij : fi = j := hfi_eq.trans hjeq
  have hfi_lt : fi < (toM25PS fs).faces.length := by rw [hfij, ← hpv.faces_eq]; exact hj
  have hd_in_f : dr st.ctx.gdata i ∈ Kepler.Assembly.listPairs (toM25PS fs).faces[fi] := by
    subst hfij; convert hm using 2; simp [hpv.faces_eq]
  obtain ⟨fi0, hfi0, hL0_eq, _, hpt⟩ := untouchedFace_point_eq hpv hfi_lt hold
  obtain ⟨_, hdL0, _, hfi0_d, haz, _, _, _, _, _, _, hy1, hy2, hy3, _, hy5, hy6, _, _⟩ := hpt _ hd_in_f
  obtain ⟨i0, hi0, hdr0⟩ := exists_dr_idx' (g := st0.ctx.gdata) ((graphData_darts_eq st0.ctx.L).symm ▸ hdL0)
  have hlen0 : 3 < (st0.ctx.gdata.faces.getD (st0.ctx.gdata.faceOf (dr st0.ctx.gdata i0)) []).length := by
    rw [hdr0, hfi0_d]
    show 3 < (st0.ctx.L.getD fi0 []).length
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0, Option.getD_some, hL0_eq]
    have hget1 : st.ctx.gdata.faces.getD fi [] = (toM25PS fs).faces[fi] := by
      show st.ctx.L.getD fi [] = _; rw [hpv.faces_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt, Option.getD_some]
    rw [hget1] at hflen_eq; omega
  have h0 := hM0 (.inl .ineq106) i0 hi0 (by
    simp only [famGuard2Var, famGuard2, isClosedRootFam97, Bool.false_eq_true, and_false, false_and, ↓reduceIte, true_and]
    exact hlen0)
  simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
    List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
  rw [hdr0] at h0
  simpa only [haz, hy1, hy2, hy3, hy5, hy6] using h0

private theorem mSatRX_m3_std_dk3 (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}} {{dgc : DenseGraphCache}}
    (hpv : PathStateValid st0 (toM25PS fs) st) (hcv : DenseCacheValid st fs dgc)
    {{i : Nat}} (hi : i < dgc.nD3)
    (hold0 : (dgc.dk3Tree.getD 3 i defaultD3Info).isOld = true)
    (f : DenseFamM3)
    (hf : f ∈ [.ineq107, .ineq108, .ineq109, .ineq110, .ineq111, .ineq112, .ineq113, .ineq114, .ineq115, .ineq116, .ineq117]) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (match f with
      | .ineq107 => FamX.inl Fam.ineq107 | .ineq108 => FamX.inl Fam.ineq108 | .ineq109 => FamX.inl Fam.ineq109
      | .ineq110 => FamX.inl Fam.ineq110 | .ineq111 => FamX.inl Fam.ineq111 | .ineq112 => FamX.inl Fam.ineq112
      | .ineq113 => FamX.inl Fam.ineq113 | .ineq114 => FamX.inl Fam.ineq114 | .ineq115 => FamX.inl Fam.ineq115
      | .ineq116 => FamX.ineq116 | .ineq117 => FamX.ineq117 | _ => FamX.inl Fam.RHA) i) := by
  have hM0 : ModelSatR2 st0.ctx.gdata true st0.ctx.P := st0.modelSatR2_of_std hpv.st0_std hlpineq hmain
  obtain ⟨hfi_eq, hfi_lt0, hold_eq, _⟩ := hcv.dk3_spec i hi
  set fi := (dgc.dk3Tree.getD 3 i defaultD3Info).fi
  have hold : (toM25PS fs).oldFlags.getD fi false = true := by simpa [toM25PS, hold_eq] using hold0
  have hdL := st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nD3_eq ▸ hi))
  have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
  obtain ⟨ps', hps', hm⟩ := List.mem_flatten.mp hdL
  obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
  have hjeq : st.ctx.gdata.faceOf (dk st.ctx.gdata 3 i) = j := by
    refine faceOf_eq_of_nodup' st.ctx.gdata hnd (by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj) ?_
    simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa [graphData_listPairs_eq]
  have hfij : fi = j := hfi_eq.trans hjeq
  have hfi_lt : fi < (toM25PS fs).faces.length := by rw [hfij, ← hpv.faces_eq]; exact hj
  have hd_in_f : dk st.ctx.gdata 3 i ∈ Kepler.Assembly.listPairs (toM25PS fs).faces[fi] := by
    subst hfij; convert hm using 2; simp [hpv.faces_eq]
  have hflen3 : (toM25PS fs).faces[fi].length = 3 := by
    have hcard := (st.ctx.g_dk_mem_dartsK (k := 3) (List.mem_range.mpr (hcv.nD3_eq ▸ hi))).2
    rw [ctx_face_ncard_eq st.ctx hdL] at hcard
    have hfL_st : (toM25PS fs).faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi_lt
    have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hd_in_f
    rw [hff, listPairs_length] at hcard; exact hcard
  obtain ⟨fi0, hfi0, hL0_eq, htau_eq, hpt⟩ := untouchedFace_point_eq hpv hfi_lt hold
  have hsol_eq : st.ctx.P (.inl (.sol fi)) = st0.ctx.P (.inl (.sol fi0)) := by
    have hfi_k : fi ∈ faceKIdx st.ctx.gdata 3 :=
      (mem_faceKIdx_iff _ 3 fi).mpr ⟨by show fi < st.ctx.L.length; rw [hpv.faces_eq]; exact hfi_lt, by
        show (st.ctx.L.getD fi []).length = 3
        rw [hpv.faces_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_lt, Option.getD_some]; exact hflen3⟩
    have hfi0_k : fi0 ∈ faceKIdx st0.ctx.gdata 3 :=
      (mem_faceKIdx_iff _ 3 fi0).mpr ⟨hfi0, by
        show (st0.ctx.L.getD fi0 []).length = 3
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi0, Option.getD_some, hL0_eq]; exact hflen3⟩
    have hs1 := mSatRX_uncondOrbit st.ctx (f := .inl .sol_sum3) (by decide) hfi_k
    have hs2 := mSatRX_uncondOrbit st.ctx (f := .inl .sol_sum3_neg) (by decide) hfi_k
    have hs10 := mSatRX_uncondOrbit st0.ctx (f := .inl .sol_sum3) (by decide) hfi0_k
    have hs20 := mSatRX_uncondOrbit st0.ctx (f := .inl .sol_sum3_neg) (by decide) hfi0_k
    simp only [mSatRX, modelOfReal, List.map_cons, List.map_map, Function.comp_def, lsumR] at hs1 hs2 hs10 hs20
    have hpk_eq : pk st.ctx.gdata fi = Kepler.Assembly.listPairs (toM25PS fs).faces[fi] := by
      unfold pk GraphData.pairLists
      have hlt : fi < st.ctx.gdata.faces.length := by show fi < st.ctx.L.length; rw [hpv.faces_eq]; exact hfi_lt
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
      simp only [Option.map_some, Option.getD_some, graphData_listPairs_eq]
      congr 1; show st.ctx.L[fi] = (toM25PS fs).faces[fi]
      have hltL : fi < st.ctx.L.length := hlt
      have hget : st.ctx.L.getD fi [] = (toM25PS fs).faces.getD fi [] :=
        congrArg (fun L => L.getD fi []) hpv.faces_eq
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hltL, List.getElem?_eq_getElem hfi_lt] at hget
      exact hget
    have hpk0_eq : pk st0.ctx.gdata fi0 = Kepler.Assembly.listPairs (toM25PS fs).faces[fi] := by
      unfold pk GraphData.pairLists
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      change (Option.map GraphData.listPairs st0.ctx.L[fi0]?).getD [] = _
      rw [List.getElem?_eq_getElem hfi0]
      simp only [Option.map_some, Option.getD_some, graphData_listPairs_eq, hL0_eq]
    have hmap_pos : (pk st.ctx.gdata fi).map (fun x => (1 : ℝ) * st.ctx.P (.inl (.azim x))) =
        (pk st0.ctx.gdata fi0).map (fun x => (1 : ℝ) * st0.ctx.P (.inl (.azim x))) := by
      rw [hpk_eq, hpk0_eq]; exact List.map_congr_left (fun d hd => by rw [(hpt d hd).2.2.2.2.1])
    have hmap_neg : (pk st.ctx.gdata fi).map (fun x => (-1 : ℝ) * st.ctx.P (.inl (.azim x))) =
        (pk st0.ctx.gdata fi0).map (fun x => (-1 : ℝ) * st0.ctx.P (.inl (.azim x))) := by
      rw [hpk_eq, hpk0_eq]; exact List.map_congr_left (fun d hd => by rw [(hpt d hd).2.2.2.2.1])
    rw [hmap_pos] at hs1; rw [hmap_neg] at hs2
    have hneg : ∀ (l : List (Nat × Nat)),
        lsumR (l.map (fun x => (-1 : ℝ) * st0.ctx.P (.inl (.azim x)))) =
        - lsumR (l.map (fun x => (1 : ℝ) * st0.ctx.P (.inl (.azim x)))) := by
      intro l; induction l with | nil => simp [lsumR] | cons x xs ih => simp only [List.map_cons, lsumR, ih]; ring
    rw [hneg] at hs2 hs20; linarith
  obtain ⟨_, _, hfi_d, hfi0_d, haz, haz2, haz3, hrh, hrh2, hrh3, _, hy1, hy2, hy3, hy4, hy5, hy6, _, _⟩ := hpt _ hd_in_f
  obtain ⟨i0, hi0, hdk0⟩ := exists_dk_idx' (g := st0.ctx.gdata) (k := 3) (hL0_eq ▸ List.getElem_mem hfi0) hflen3 hd_in_f
  cases f with
  | ineq107 =>
    have h0 := hM0 (.inl .ineq107) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | ineq108 =>
    have h0 := hM0 (.inl .ineq108) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | ineq109 =>
    have h0 := hM0 (.inl .ineq109) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | ineq110 =>
    have h0 := hM0 (.inl .ineq110) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | ineq111 =>
    have h0 := hM0 (.inl .ineq111) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | ineq112 =>
    have h0 := hM0 (.inl .ineq112) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | ineq113 =>
    have h0 := hM0 (.inl .ineq113) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | ineq114 =>
    have h0 := hM0 (.inl .ineq114) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | ineq115 =>
    have h0 := hM0 (.inl .ineq115) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | ineq116 =>
    have h0 := hM0 .ineq116 i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | ineq117 =>
    have h0 := hM0 .ineq117 i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    try simp only [hdk0, hfi0_d] at h0
    try simp only [hfi_d]
    simpa only [hsol_eq, htau_eq, haz, haz2, haz3, hrh, hrh2, hrh3, hy1, hy2, hy3, hy4, hy5, hy6] using h0
  | _ => simp at hf

private theorem mSatRX_m3_std_dk4 (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}} {{dgc : DenseGraphCache}}
    (hpv : PathStateValid st0 (toM25PS fs) st) (hcv : DenseCacheValid st fs dgc)
    {{i : Nat}} (hi : i < dgc.nD4)
    (hold0 : (dgc.dk4Tree.getD 3 i defaultD4Info).isOld = true)
    (f : DenseFamM3) (hf : f ∈ [.ineq119, .ineq120, .tau4]) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (match f with
      | .ineq119 => FamX.inl Fam.ineq119 | .ineq120 => FamX.inl Fam.ineq120
      | .tau4 => FamX.inl Fam.tau4 | _ => FamX.inl Fam.RHA) i) := by
  have hM0 : ModelSatR2 st0.ctx.gdata true st0.ctx.P := st0.modelSatR2_of_std hpv.st0_std hlpineq hmain
  obtain ⟨hfi_eq, _, hold_eq, _⟩ := hcv.dk4_spec i hi
  set fi := (dgc.dk4Tree.getD 3 i defaultD4Info).fi
  have hold : (toM25PS fs).oldFlags.getD fi false = true := by simpa [toM25PS, hold_eq] using hold0
  have hdL := st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nD4_eq ▸ hi))
  have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
  obtain ⟨ps', hps', hm⟩ := List.mem_flatten.mp hdL
  obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
  have hjeq : st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i) = j := by
    refine faceOf_eq_of_nodup' st.ctx.gdata hnd (by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj) ?_
    simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa [graphData_listPairs_eq]
  have hfij : fi = j := hfi_eq.trans hjeq
  have hfi_lt : fi < (toM25PS fs).faces.length := by rw [hfij, ← hpv.faces_eq]; exact hj
  have hd_in_f : dk st.ctx.gdata 4 i ∈ Kepler.Assembly.listPairs (toM25PS fs).faces[fi] := by
    subst hfij; convert hm using 2; simp [hpv.faces_eq]
  have hflen4 : (toM25PS fs).faces[fi].length = 4 := by
    have hcard := (st.ctx.g_dk_mem_dartsK (k := 4) (List.mem_range.mpr (hcv.nD4_eq ▸ hi))).2
    rw [ctx_face_ncard_eq st.ctx hdL] at hcard
    have hfL_st : (toM25PS fs).faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi_lt
    have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hd_in_f
    rw [hff, listPairs_length] at hcard; exact hcard
  obtain ⟨fi0, hfi0, hL0_eq, htau_eq, hpt⟩ := untouchedFace_point_eq hpv hfi_lt hold
  obtain ⟨_, _, hfi_d, hfi0_d, haz, _, _, _, _, _, _, hy1, hy2, hy3, _, hy5, hy6, hy8, hy9⟩ := hpt _ hd_in_f
  obtain ⟨i0, hi0, hdk0⟩ := exists_dk_idx' (g := st0.ctx.gdata) (k := 4) (hL0_eq ▸ List.getElem_mem hfi0) hflen4 hd_in_f
  cases f with
  | tau4 =>
    have h0 := hM0 (.inl .tau4) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
      List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    simp only [hdk0, hfi0_d] at h0; simp only [hfi_d]; simpa only [htau_eq] using h0
  | ineq119 =>
    have h0 := mSatRX_ineq119_uncond st0.ctx (st0.hE_std hpv.st0_std) hlpineq hmain hi0
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
      List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    rw [hdk0, hfi0_d] at h0; rw [hfi_d, htau_eq, haz]; exact h0
  | ineq120 =>
    have h0 := mSatRX_ineq120_uncond st0.ctx (st0.hE_std hpv.st0_std) hlpineq hmain hi0
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
      List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
    simp only [hdk0, hfi0_d] at h0; simp only [hfi_d]
    simpa only [htau_eq, haz, hy1, hy2, hy3, hy5, hy6, hy8, hy9] using h0
  | _ => simp at hf

private theorem mSatRX_m3_std_tau5 (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}} {{dgc : DenseGraphCache}}
    (hpv : PathStateValid st0 (toM25PS fs) st) (hcv : DenseCacheValid st fs dgc)
    {{i : Nat}} (hi : i < dgc.nD5)
    (hold0 : (dgc.dk5Tree.getD 3 i defaultD5Info).isOld = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau5) i) := by
  have hM0 : ModelSatR2 st0.ctx.gdata true st0.ctx.P := st0.modelSatR2_of_std hpv.st0_std hlpineq hmain
  obtain ⟨hfi_eq, _, hold_eq, _⟩ := hcv.dk5_spec i hi
  set fi := (dgc.dk5Tree.getD 3 i defaultD5Info).fi
  have hold : (toM25PS fs).oldFlags.getD fi false = true := by simpa [toM25PS, hold_eq] using hold0
  have hdL := st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nD5_eq ▸ hi))
  have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
  obtain ⟨ps', hps', hm⟩ := List.mem_flatten.mp hdL
  obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
  have hjeq : st.ctx.gdata.faceOf (dk st.ctx.gdata 5 i) = j := by
    refine faceOf_eq_of_nodup' st.ctx.gdata hnd (by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj) ?_
    simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa [graphData_listPairs_eq]
  have hfij : fi = j := hfi_eq.trans hjeq
  have hfi_lt : fi < (toM25PS fs).faces.length := by rw [hfij, ← hpv.faces_eq]; exact hj
  have hd_in_f : dk st.ctx.gdata 5 i ∈ Kepler.Assembly.listPairs (toM25PS fs).faces[fi] := by
    subst hfij; convert hm using 2; simp [hpv.faces_eq]
  have hflen5 : (toM25PS fs).faces[fi].length = 5 := by
    have hcard := (st.ctx.g_dk_mem_dartsK (k := 5) (List.mem_range.mpr (hcv.nD5_eq ▸ hi))).2
    rw [ctx_face_ncard_eq st.ctx hdL] at hcard
    have hfL_st : (toM25PS fs).faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi_lt
    have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hd_in_f
    rw [hff, listPairs_length] at hcard; exact hcard
  obtain ⟨fi0, hfi0, hL0_eq, htau_eq, hpt⟩ := untouchedFace_point_eq hpv hfi_lt hold
  obtain ⟨_, _, hfi_d, hfi0_d, _⟩ := hpt _ hd_in_f
  obtain ⟨i0, hi0, hdk0⟩ := exists_dk_idx' (g := st0.ctx.gdata) (k := 5) (hL0_eq ▸ List.getElem_mem hfi0) hflen5 hd_in_f
  have h0 := hM0 (.inl .tau5) i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
  simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
    List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
  rw [hdk0, hfi0_d] at h0; rw [hfi_d]; simpa only [htau_eq] using h0

private theorem mSatRX_m3_std_tau6 (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}} {{dgc : DenseGraphCache}}
    (hpv : PathStateValid st0 (toM25PS fs) st) (hcv : DenseCacheValid st fs dgc)
    {{i : Nat}} (hi : i < dgc.nD6)
    (hold0 : (dgc.dk6Tree.getD 3 i defaultD6Info).isOld = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata FamX.tau6 i) := by
  have hM0 : ModelSatR2 st0.ctx.gdata true st0.ctx.P := st0.modelSatR2_of_std hpv.st0_std hlpineq hmain
  obtain ⟨hfi_eq, _, hold_eq, _⟩ := hcv.dk6_spec i hi
  set fi := (dgc.dk6Tree.getD 3 i defaultD6Info).fi
  have hold : (toM25PS fs).oldFlags.getD fi false = true := by simpa [toM25PS, hold_eq] using hold0
  have hdL := st.ctx.dk_mem_darts (List.mem_range.mpr (hcv.nD6_eq ▸ hi))
  have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
  obtain ⟨ps', hps', hm⟩ := List.mem_flatten.mp hdL
  obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfL
  have hjeq : st.ctx.gdata.faceOf (dk st.ctx.gdata 6 i) = j := by
    refine faceOf_eq_of_nodup' st.ctx.gdata hnd (by simpa [GraphData.pairLists, LpGeoCtx.gdata] using hj) ?_
    simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa [graphData_listPairs_eq]
  have hfij : fi = j := hfi_eq.trans hjeq
  have hfi_lt : fi < (toM25PS fs).faces.length := by rw [hfij, ← hpv.faces_eq]; exact hj
  have hd_in_f : dk st.ctx.gdata 6 i ∈ Kepler.Assembly.listPairs (toM25PS fs).faces[fi] := by
    subst hfij; convert hm using 2; simp [hpv.faces_eq]
  have hflen6 : (toM25PS fs).faces[fi].length = 6 := by
    have hcard := (st.ctx.g_dk_mem_dartsK (k := 6) (List.mem_range.mpr (hcv.nD6_eq ▸ hi))).2
    rw [ctx_face_ncard_eq st.ctx hdL] at hcard
    have hfL_st : (toM25PS fs).faces[fi] ∈ st.ctx.L := by rw [hpv.faces_eq]; exact List.getElem_mem hfi_lt
    have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_st hd_in_f
    rw [hff, listPairs_length] at hcard; exact hcard
  obtain ⟨fi0, hfi0, hL0_eq, htau_eq, hpt⟩ := untouchedFace_point_eq hpv hfi_lt hold
  obtain ⟨_, _, hfi_d, hfi0_d, _⟩ := hpt _ hd_in_f
  obtain ⟨i0, hi0, hdk0⟩ := exists_dk_idx' (g := st0.ctx.gdata) (k := 6) (hL0_eq ▸ List.getElem_mem hfi0) hflen6 hd_in_f
  have h0 := hM0 .tau6 i0 hi0 (famGuard2Var_root_true false _ _ _ _ (by decide))
  simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
    List.map_cons, List.map_nil, lsumR, add_zero] at h0 ⊢
  rw [hdk0, hfi0_d] at h0; rw [hfi_d]; simpa only [htau_eq] using h0

/-! ## §2 Unified 156-arm `denseRowStep_sound` -/

theorem denseRowStepM3_sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}}
    {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hpv : PathStateValid st0 (toM25PS fs) st)
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (fam : DenseFamM3)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p fam i mult t gp gn = some (t', gp', gn')) :
    (10 : ℝ) ^ p * (PNTree8.eval dgc.nVars (denseVal st dgc) t' -
                    PNTree8.eval dgc.nVars (denseVal st dgc) t) ≤
    ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) := by
  cases fam with
{m3_block}

theorem denseRowStepM2_sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}}
    {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hpv : PathStateValid st0 (toM25PS fs) st)
    (hcv : DenseCacheValid st fs dgc)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (fam : DenseFamM2)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p fam i mult t gp gn = some (t', gp', gn')) :
    (10 : ℝ) ^ p * (PNTree8.eval dgc.nVars (denseVal st dgc) t' -
                    PNTree8.eval dgc.nVars (denseVal st dgc) t) ≤
    ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) := by
  cases fam with
{m2_block}

theorem denseRowStep_sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}}
    {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hpv : PathStateValid st0 (toM25PS fs) st)
    (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) (fam : DenseFam)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat) (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStep dgc dps p fam i mult t gp gn = some (t', gp', gn')) :
    (10 : ℝ) ^ p * (PNTree8.eval dgc.nVars (denseVal st dgc) t' -
                    PNTree8.eval dgc.nVars (denseVal st dgc) t) ≤
    ((gp' : ℝ) - (gn' : ℝ)) - ((gp : ℝ) - (gn : ℝ)) := by
  cases fam with
  | m3 f => exact denseRowStepM3_sound (dps := dps) hlpineq hmain hpv hcv p hp f i mult t gp gn t' gp' gn' hstep
  | m2 f => exact denseRowStepM2_sound (dps := dps) hlpineq hmain hpv hcv p hp f i mult t gp gn t' gp' gn' hstep
  | mx f => exact denseRowStepMX_sound hlpineq hpv hcv hdv p hp f i mult t gp gn t' gp' gn' hstep

/-! ## §3 `runDenseRows_sound` & `checkDenseLeaf_sound` -/

theorem runDenseRows_sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}}
    {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hpv : PathStateValid st0 (toM25PS fs) st)
    (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7) :
    ∀ (rows : List Nat) (t t' : PNTree8) (gp0 gn0 gp1 gn1 : Nat),
      (10 : ℝ) ^ p * PNTree8.eval dgc.nVars (denseVal st dgc) t ≤ (gp0 : ℝ) - (gn0 : ℝ) →
      runDenseRows dgc dps p rows t gp0 gn0 = some (t', gp1, gn1) →
      (10 : ℝ) ^ p * PNTree8.eval dgc.nVars (denseVal st dgc) t' ≤ (gp1 : ℝ) - (gn1 : ℝ) := by
  intro rows
  induction rows with
  | nil =>
    intro t t' gp0 gn0 gp1 gn1 hle hrun
    simp only [runDenseRows, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun; exact hle
  | cons w rest ih =>
    intro t t' gp0 gn0 gp1 gn1 hle hrun
    unfold runDenseRows at hrun; dsimp only at hrun
    cases hfam : decodeDenseFam (Nat.land w 255) with
    | none => rw [hfam] at hrun; cases hrun
    | some fam =>
      rw [hfam] at hrun; dsimp only at hrun
      cases hst : denseRowStep dgc dps p fam (Nat.land (Nat.shiftRight w 8) 127) (Nat.shiftRight w 15) t gp0 gn0 with
      | none => rw [hst] at hrun; cases hrun
      | some pr =>
        rcases pr with ⟨t1, gpm, gnm⟩
        rw [hst] at hrun
        have hstep := denseRowStep_sound hlpineq hmain hpv hcv hdv p hp fam _ _ t gp0 gn0 t1 gpm gnm hst
        have hle1 : (10 : ℝ) ^ p * PNTree8.eval dgc.nVars (denseVal st dgc) t1 ≤ (gpm : ℝ) - (gnm : ℝ) := by linarith
        exact ih t1 t' gpm gnm gp1 gn1 hle1 hrun

private theorem lsumR_eq_sum' (l : List ℝ) : lsumR l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [lsumR, ih]

private theorem sum_range_ln_eq {{st : LpGeoState}} {{fs : DenseFaceState}} {{dgc : DenseGraphCache}}
    (hcv : DenseCacheValid st fs dgc) :
    ((List.range dgc.nE).map (fun j => denseVal st dgc (dgc.baseLn + j))).sum =
      lsumR (st.ctx.gdata.elements.map (fun v => st.ctx.P (.inl (.ln v)))) := by
  rw [lsumR_eq_sum']
  have hlen : dgc.nE = st.ctx.gdata.elements.length := hcv.nE_eq
  rw [hlen]
  have hmap : (List.range st.ctx.gdata.elements.length).map (fun j => denseVal st dgc (dgc.baseLn + j)) =
      st.ctx.gdata.elements.map (fun v => st.ctx.P (.inl (.ln v))) := by
    refine List.ext_getElem (by simp) (fun j hj1 hj2 => ?_)
    simp only [List.getElem_map, List.getElem_range]
    have hj_nE : j < dgc.nE := hlen ▸ (by simpa using hj1)
    have hsp := hcv.nodeInfo_spec j hj_nE
    have hel : el st.ctx.gdata j = st.ctx.gdata.elements[j]'(by simpa using hj2) := by
      unfold el; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj2), Option.getD_some]
    -- Show `denseVal st dgc (dgc.baseLn + j) = st.ctx.P (.inl (.ln (el st.ctx.gdata j)))` directly from `denseVal`!
    unfold denseVal
    have h1 : ¬(dgc.baseLn + j < dgc.nE) := by rw [hcv.baseLn_eq]; omega
    have h2 : dgc.baseLn + j < dgc.baseRho := by rw [hcv.baseRho_eq]; omega
    rw [if_neg h1, if_pos h2, hcv.baseLn_eq]
    have hsub : dgc.nE + j - dgc.nE = j := by omega
    rw [hsub, hcv.elems_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj2), Option.getD_some]
  rw [hmap]

theorem checkDenseLeaf_sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{st0 : LpGeoState}} {{fs : DenseFaceState}} {{st : LpGeoState}}
    {{dgc : DenseGraphCache}} {{dps : DenseDynState}}
    (hpv : PathStateValid st0 (toM25PS fs) st)
    (hcv : DenseCacheValid st fs dgc) (hdv : DenseDynValid st dgc dps)
    (infeas : Bool) (p : Nat) (rows : List Nat)
    (hchk : checkDenseLeaf dgc dps infeas p rows = true) : False := by
  unfold checkDenseLeaf at hchk
  by_cases hpbad : (Nat.blt p 3 || Nat.blt 7 p) = true
  · rw [if_pos hpbad] at hchk; cases hchk
  · rw [if_neg hpbad] at hchk
    have hp : 3 ≤ p ∧ p ≤ 7 := by
      simp only [Bool.or_eq_true, Nat.blt_eq, not_or, not_lt] at hpbad; exact hpbad
    cases hrun : runDenseRows dgc dps p rows PNTree8.e 0 0 with
    | none => rw [hrun] at hchk; cases hchk
    | some pr =>
      rcases pr with ⟨t1, gp1, gn1⟩
      rw [hrun] at hchk; dsimp only at hchk
      have hle1 := runDenseRows_sound hlpineq hmain hpv hcv hdv p hp rows PNTree8.e t1 0 0 gp1 gn1
        (by rw [PNTree8.eval_empty]; simp) hrun
      cases infeas with
      | true =>
        simp only [↓reduceIte] at hchk
        have hclose := autoCloseBounds_geo_sound hpv hcv hdv p hp t1 gp1 gn1
        rcases hcb : autoCloseBounds dgc dps p t1 gp1 gn1 with ⟨gp2, gn2⟩
        rw [hcb] at hchk hclose; dsimp only at hchk hclose
        rw [Nat.blt_eq] at hchk
        have hlt : (gp2 : ℝ) < (gn2 : ℝ) := by exact_mod_cast hchk
        linarith
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        set sRow := selP p 1000000 100000000 10000000000 1000000000000 100000000000000
        set D := selP p 1000000000 1000000000000 1000000000000000 1000000000000000000 1000000000000000000000
        set t2 := subLnRange dgc.baseLn sRow dgc.nE t1
        have hclose := autoCloseBounds_geo_sound hpv hcv hdv p hp t2 gp1 gn1
        rcases hcb : autoCloseBounds dgc dps p t2 gp1 gn1 with ⟨gp2, gn2⟩
        rw [hcb] at hchk hclose; dsimp only at hchk hclose
        rw [Nat.blt_eq] at hchk
        have hlt : (gp2 : ℝ) < (gn2 : ℝ) + 12 * (D : ℝ) := by
          have h : (gp2 : ℝ) < ((Nat.add gn2 (Nat.mul 12 D) : Nat) : ℝ) := by exact_mod_cast hchk
          simp only [Sound.nat_add_eq, Sound.nat_mul_eq] at h; push_cast at h; exact h
        have hbase_le : dgc.baseLn + dgc.nE ≤ dgc.nVars := by
          rw [hcv.nVars_eq, hcv.baseRh_eq, hcv.baseAz_eq, hcv.baseTau_eq, hcv.baseSol_eq,
              hcv.baseYe_eq, hcv.baseRho_eq, hcv.baseLn_eq]; omega
        have hev2 := PNTree8.eval_subLnRange hcv.nVars_le (denseVal st dgc) dgc.baseLn sRow dgc.nE t1 hbase_le
        rw [sum_range_ln_eq hcv] at hev2
        have hmain12 : (12 : ℝ) ≤ lsumR (st.ctx.gdata.elements.map (fun v => st.ctx.P (.inl (.ln v)))) := st.hmain_sat
        have hscale : (10 : ℝ) ^ p * (sRow : ℝ) = (D : ℝ) := by
          have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
          rcases hp5 with rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only [sRow, D, selP]; norm_num)
        have hDpos : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
        have h12D : 12 * (D : ℝ) ≤ (D : ℝ) * lsumR (st.ctx.gdata.elements.map (fun v => st.ctx.P (.inl (.ln v)))) := by
          nlinarith
        have hsub : (10 : ℝ) ^ p * (PNTree8.eval dgc.nVars (denseVal st dgc) t1 -
            PNTree8.eval dgc.nVars (denseVal st dgc) t2) =
            (D : ℝ) * lsumR (st.ctx.gdata.elements.map (fun v => st.ctx.P (.inl (.ln v)))) := by
          change (10 : ℝ) ^ p * (PNTree8.eval dgc.nVars (denseVal st dgc) t1 -
            PNTree8.eval dgc.nVars (denseVal st dgc) (subLnRange dgc.baseLn sRow dgc.nE t1)) = _
          rw [hev2]; rw [← hscale]; ring
        linarith

/-! ## §4 Direct Structural Induction on `DenseTreeCert` (`checkDenseTreeAux_false`) -/

private theorem checkQuadNode_unpack' {{fs : DenseFaceState}} {{v0 v1 v2 v3 : Nat}}
    (h : Kepler.Text.LP.M25.Fleet.Core.checkQuadNode (toM25PS fs) v0 v1 v2 v3 = true) :
    (v0, v1) ∈ listOfDarts fs.faces ∧ (v1, v2) ∈ listOfDarts fs.faces ∧
    (v2, v3) ∈ listOfDarts fs.faces ∧ (v3, v0) ∈ listOfDarts fs.faces ∧
    (findFaceDarts fs.faces (v1, v2)).length = 4 ∧
    (findFaceDarts fs.faces (v0, v1)).length = 4 ∧
    prevEl (findFaceDarts fs.faces (v1, v2)) (v1, v2) = (v0, v1) ∧
    prevEl (findFaceDarts fs.faces (v0, v1)) (v0, v1) = (v3, v0) ∧
    prevEl (findFaceDarts fs.faces (v3, v0)) (v3, v0) = (v2, v3) ∧
    fList fs.faces (v1, v2) = (v2, v3) ∧
    fList fs.faces (v0, v1) = (v1, v2) ∧
    Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart (toM25PS fs) (v1, v2) = true ∧
    Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart (toM25PS fs) (v0, v1) = true ∧
    Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart (toM25PS fs) (v2, v3) = true ∧
    Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart (toM25PS fs) (v3, v0) = true := by
  unfold Kepler.Text.LP.M25.Fleet.Core.checkQuadNode at h
  simp only [toM25PS, Bool.and_eq_true, Nat.beq_eq, pairEq_iff, inDarts_iff,
    listOfDartsCore_eq, findFaceDartsCore_eq, prevElCore_eq, fListCore_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private def dummyTC : LpTerminalCase := ⟨.p3, false, [], [], []⟩

private theorem quad_y5689_le252' {{st0 : LpGeoState}} {{ps : Kepler.Text.LP.M25.Fleet.Core.PathState}} {{st : LpGeoState}}
    (hpv : PathStateValid st0 ps st) {{v0 v1 v2 v3 : Nat}}
    (h01 : (v0, v1) ∈ listOfDarts ps.faces) (h12 : (v1, v2) ∈ listOfDarts ps.faces)
    (h23 : (v2, v3) ∈ listOfDarts ps.faces) (h30 : (v3, v0) ∈ listOfDarts ps.faces)
    (hp12 : prevEl (findFaceDarts ps.faces (v1, v2)) (v1, v2) = (v0, v1))
    (hp01 : prevEl (findFaceDarts ps.faces (v0, v1)) (v0, v1) = (v3, v0))
    (hf12 : fList ps.faces (v1, v2) = (v2, v3))
    (ho01 : Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart ps (v0, v1) = true)
    (ho12 : Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart ps (v1, v2) = true)
    (ho23 : Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart ps (v2, v3) = true)
    (ho30 : Kepler.Text.LP.M25.Fleet.Core.isOldFaceAtDart ps (v3, v0) = true) :
    y5Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 ∧
    y6Fan (st.ctx.g (v1, v2)) ≤ 2.52 ∧
    y8Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 ∧
    y9Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 := by
  have he01 := hpv.oldFace_at_dart ho01
  have he12 := hpv.oldFace_at_dart ho12
  have he23 := hpv.oldFace_at_dart ho23
  have he30 := hpv.oldFace_at_dart ho30
  have h12L : (v1, v2) ∈ listOfDarts st.ctx.L := hpv.faces_eq ▸ h12
  have h01L : (v0, v1) ∈ listOfDarts st.ctx.L := hpv.faces_eq ▸ h01
  have hpr12 : st.ctx.gdata.prevDart (v1, v2) = (v0, v1) := by
    change ({{ faces := st.ctx.L }} : GraphData).prevDart (v1, v2) = (v0, v1)
    rw [graphData_prevDart_eq_prevEl h12L, hpv.faces_eq, hp12]
  have hpr01 : st.ctx.gdata.prevDart (v0, v1) = (v3, v0) := by
    change ({{ faces := st.ctx.L }} : GraphData).prevDart (v0, v1) = (v3, v0)
    rw [graphData_prevDart_eq_prevEl h01L, hpv.faces_eq, hp01]
  have hnx12 : st.ctx.gdata.nextDart (v1, v2) = (v2, v3) := by
    change ({{ faces := st.ctx.L }} : GraphData).nextDart (v1, v2) = (v2, v3)
    rw [graphData_nextDart_eq_fList h12L, hpv.faces_eq, hf12]
  have hinv12 : Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (v1, v2)) = st.ctx.g (v0, v1) := by
    rw [← st.ctx.g_prevDart h12L, hpr12]
  have hinv01 : Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g (v0, v1)) = st.ctx.g (v3, v0) := by
    rw [← st.ctx.g_prevDart h01L, hpr01]
  have hf12' : fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) = st.ctx.g (v2, v3) := by
    rw [← st.ctx.g_nextDart h12L, hnx12]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold y5Fan; rw [hinv12]; exact st.stdEdge_le_252 he01
  · unfold y6Fan; exact st.stdEdge_le_252 he12
  · unfold y8Fan y5Fan; rw [hinv12, hinv01]; exact st.stdEdge_le_252 he30
  · unfold y9Fan; rw [hf12']; exact st.stdEdge_le_252 he23

private theorem checkPentCut2_unpack' {{L : List (List Nat)}} {{d1 d2 p1 p2 p3 : Nat × Nat}}
    (h : Kepler.Text.LP.M25.Fleet.Core.checkPentCut2 L d1 d2 p1 p2 p3 = true) :
    d2 ∈ listOfDarts (u2splitFacesAt L d1) ∧
    (findFaceDarts (u2splitFacesAt L d1) d2).length = 4 ∧
    prevEl (findFaceDarts (u2splitFacesAt L d1) d2) d2 = p1 ∧
    prevEl (findFaceDarts (u2splitFacesAt L d1) p1) p1 = p2 ∧
    prevEl (findFaceDarts (u2splitFacesAt L d1) p2) p2 = p3 := by
  unfold Kepler.Text.LP.M25.Fleet.Core.checkPentCut2 at h
  simp only [Bool.and_eq_true, Nat.beq_eq, pairEq_iff, inDarts_iff,
    u2splitFacesAtCore_eq, listOfDartsCore_eq, findFaceDartsCore_eq, prevElCore_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem dist_ge_2_of_dart' (st : LpGeoState) {{d : Nat × Nat}} (hd : d ∈ listOfDarts st.ctx.L) :
    (2 : ℝ) ≤ dist (st.ctx.h d.1) (st.ctx.h d.2) := by
  simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan st.ctx.hlpfan.2.2.2.2 (st.ctx.g_mem_dart1 hd)

private theorem edge_dist_eq' {{st : LpGeoState}} {{dgc : DenseGraphCache}}
    {{ei : Nat}} {{d : Nat × Nat}}
    (hed : let e := dgc.edges.getD ei (0, 0); (e.1 = d.1 ∧ e.2 = d.2) ∨ (e.1 = d.2 ∧ e.2 = d.1)) :
    dist (st.ctx.h (dgc.edges.getD ei (0, 0)).1) (st.ctx.h (dgc.edges.getD ei (0, 0)).2) =
      dist (st.ctx.h d.1) (st.ctx.h d.2) := by
  rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

theorem checkDenseTreeAux_false (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∀ (cert : DenseTreeCert) (fs : DenseFaceState) (dgc : DenseGraphCache) (dps : DenseDynState)
      (st0 st : LpGeoState),
      PathStateValid st0 (toM25PS fs) st →
      DenseCacheValid st fs dgc →
      DenseDynValid st dgc dps →
      checkDenseTreeAux fs dgc dps cert = true →
      False := by
  intro cert
  induction cert with
  | leaf infeas p rows =>
    intro fs dgc dps st0 st hpv hcv hdv hchk
    exact checkDenseLeaf_sound hlpineq hmain hpv hcv hdv infeas p rows hchk
  | quad v0 v1 v2 v3 k0 k1 k2 k3 k4 ih0 ih1 ih2 ih3 ih4 =>
    intro fs dgc dps st0 st hpv hcv _ hchk
    simp only [checkDenseTreeAux, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨_, hqn⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hchk
    have hqn_m25 : Kepler.Text.LP.M25.Fleet.Core.checkQuadNode (toM25PS fs) v0 v1 v2 v3 = true :=
      checkQuadNode_eq_m25 fs v0 v1 v2 v3 ▸ hqn
    obtain ⟨h01, h12, h23, h30, h4_12, h4_01, hp12, hp01, hp30, hf12, hf01, ho12, ho01, ho23, ho30⟩ :=
      checkQuadNode_unpack' hqn_m25
    have hL : st.ctx.L = fs.faces := hcv.faces_eq
    have hgd : st.ctx.gdata = ⟨fs.faces⟩ := by show ({{ faces := st.ctx.L }} : GraphData) = ⟨fs.faces⟩; rw [hL]
    have hstep_faces : ∀ j < 5,
        cgU2 (quadSplitNode v0 v1 v2 v3) j ⟨fs.faces⟩ = ⟨(fs.stepQuad v0 v1 v2 v3 j).faces⟩ := by
      intro j hj
      have hfm : (fs.stepQuad v0 v1 v2 v3 j).faces = ((toM25PS fs).stepQuad v0 v1 v2 v3 j).faces :=
        congrArg Kepler.Text.LP.M25.Fleet.Core.PathState.faces (toM25PS_stepQuad fs v0 v1 v2 v3 j)
      rw [hfm]
      rcases j with _ | _ | _ | _ | _ | k
      · simp [cgU2, quadSplitNode, u2quadKids, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepQuad, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, quadSplitNode, u2quadKids, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepQuad, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, quadSplitNode, u2quadKids, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepQuad, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, quadSplitNode, u2quadKids, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepQuad, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, quadSplitNode, u2quadKids, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepQuad, toM25PS]
      · omega
    have hrunKid : ∀ (j : Nat) (hj : j < 5) (c' : DenseTreeCert),
        checkDenseFace (fs.stepQuad v0 v1 v2 v3 j) c' = true →
        (∀ fs' dgc' dps' st0' st', PathStateValid st0' (toM25PS fs') st' →
          DenseCacheValid st' fs' dgc' → DenseDynValid st' dgc' dps' →
          checkDenseTreeAux fs' dgc' dps' c' = true → False) →
        TreeOKGeo mixedSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) j ⟨fs.faces⟩)
          (fun st' => ∃ s, s.ctx.gdata = ⟨fs.faces⟩ ∧ PathStateValid st0 (toM25PS fs) s ∧
            faceSplitStep (quadSplitNode v0 v1 v2 v3) j s st') (.terminal dummyTC) := by
      intro j hj c' hcf ih_j
      refine TreeOKGeo.terminal (fun st' hgd' ⟨s, _, hpv_s, hfst⟩ => ?_)
      have hgd_kid : st'.ctx.gdata = ⟨(fs.stepQuad v0 v1 v2 v3 j).faces⟩ := by
        rw [hgd', hstep_faces j hj]
      have hpv' : PathStateValid st0 (toM25PS (fs.stepQuad v0 v1 v2 v3 j)) st' := by
        rw [toM25PS_stepQuad]
        exact pathStateValid_stepQuad hpv_s hqn_m25 j hj hgd' hfst
      unfold checkDenseFace at hcf
      cases hbc : buildDenseCache (fs.stepQuad v0 v1 v2 v3 j) with
      | none => rw [hbc] at hcf; cases hcf
      | some dgc' =>
        rw [hbc] at hcf
        exact ih_j _ dgc' DenseDynState.empty st0 st' hpv'
          (buildDenseCache_sound hpv' hbc)
          (denseDynValid_empty st' dgc') hcf
    have htree := TreeOKGeo.splitQuad_mixed hlpineq h12 h01 h4_12 h4_01 hp12 hp01
      (acc := fun s => PathStateValid st0 (toM25PS fs) s)
      (fun s _ hpv_s => quad_y5689_le252' hpv_s h01 h12 h23 h30 hp12 hp01 hf12 ho01 ho12 ho23 ho30)
      (fun s _ hpv_s => quad_y5689_le252' hpv_s h30 h01 h12 h23 hp01 hp30 hf01 ho30 ho01 ho12 ho23)
      (hrunKid 0 (by omega) k0 hc0 ih0)
      (hrunKid 1 (by omega) k1 hc1 ih1)
      (hrunKid 2 (by omega) k2 hc2 ih2)
      (hrunKid 3 (by omega) k3 hc3 ih3)
      (hrunKid 4 (by omega) k4 hc4 ih4)
    exact treeWalkGeo mixedSplitStep cgU2 htree st hgd hpv
  | pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 =>
    intro fs dgc dps st0 st hpv hcv _ hchk
    simp only [checkDenseTreeAux, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hpn⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩, hc9⟩, hc10⟩ := hchk
    have hpn_m25 : Kepler.Text.LP.M25.Fleet.Core.checkPentNode (toM25PS fs) v0 v1 v2 v3 v4 = true :=
      checkPentNode_eq_m25 fs v0 v1 v2 v3 v4 ▸ hpn
    have hpn' := hpn_m25
    unfold Kepler.Text.LP.M25.Fleet.Core.checkPentNode at hpn'
    simp only [toM25PS, Bool.and_eq_true, Nat.beq_eq, pairEq_iff, inDarts_iff,
      listOfDartsCore_eq, findFaceDartsCore_eq, prevElCore_eq] at hpn'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, h40⟩,
      h5_0⟩, h5_1⟩, h5_2⟩, h5_3⟩, h5_4⟩,
      hp12⟩, hp01⟩, hp40⟩, hp34⟩, hp23⟩,
      hcut0⟩, hcut1⟩, hcut2⟩, hcut3⟩, hcut4⟩,
      ho01⟩, ho12⟩, ho23⟩, ho34⟩, ho40⟩ := hpn'
    obtain ⟨hd02, h4_02, hp02_a, hp02_b, hp02_c⟩ := checkPentCut2_unpack' hcut0
    obtain ⟨hd13, h4_13, hp13_a, hp13_b, hp13_c⟩ := checkPentCut2_unpack' hcut1
    obtain ⟨hd24, h4_24, hp24_a, hp24_b, hp24_c⟩ := checkPentCut2_unpack' hcut2
    obtain ⟨hd30, h4_30, hp30_a, hp30_b, hp30_c⟩ := checkPentCut2_unpack' hcut3
    obtain ⟨hd41, h4_41, hp41_a, hp41_b, hp41_c⟩ := checkPentCut2_unpack' hcut4
    have hL : st.ctx.L = fs.faces := hcv.faces_eq
    have hgd : st.ctx.gdata = ⟨fs.faces⟩ := by show ({{ faces := st.ctx.L }} : GraphData) = ⟨fs.faces⟩; rw [hL]
    have hstep_faces : ∀ j < 11,
        cgU2 (pentSplitNode v0 v1 v2 v3 v4) j ⟨fs.faces⟩ = ⟨(fs.stepPent v0 v1 v2 v3 v4 j).faces⟩ := by
      intro j hj
      have hfm : (fs.stepPent v0 v1 v2 v3 v4 j).faces = ((toM25PS fs).stepPent v0 v1 v2 v3 v4 j).faces :=
        congrArg Kepler.Text.LP.M25.Fleet.Core.PathState.faces (toM25PS_stepPent fs v0 v1 v2 v3 v4 j)
      rw [hfm]
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · simp [cgU2, pentSplitNode, u2pentKids, u2splitDarts, u2rotL, u2splitAt, Kepler.Text.LP.M25.Fleet.Core.PathState.stepPent, u2splitFacesAtCore_eq, toM25PS]
      · omega
    have hrunKid : ∀ (j : Nat) (hj : j < 11) (c' : DenseTreeCert),
        checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 j) c' = true →
        (∀ fs' dgc' dps' st0' st', PathStateValid st0' (toM25PS fs') st' →
          DenseCacheValid st' fs' dgc' → DenseDynValid st' dgc' dps' →
          checkDenseTreeAux fs' dgc' dps' c' = true → False) →
        TreeOKGeo mixedSplitStep cgU2 (cgU2 (pentSplitNode v0 v1 v2 v3 v4) j ⟨fs.faces⟩)
          (fun st' => ∃ s, s.ctx.gdata = ⟨fs.faces⟩ ∧ PathStateValid st0 (toM25PS fs) s ∧
            faceSplitStep (pentSplitNode v0 v1 v2 v3 v4) j s st') (.terminal dummyTC) := by
      intro j hj c' hcf ih_j
      refine TreeOKGeo.terminal (fun st' hgd' ⟨s, _, hpv_s, hfst⟩ => ?_)
      have hgd_kid : st'.ctx.gdata = ⟨(fs.stepPent v0 v1 v2 v3 v4 j).faces⟩ := by
        rw [hgd', hstep_faces j hj]
      have hpv' : PathStateValid st0 (toM25PS (fs.stepPent v0 v1 v2 v3 v4 j)) st' := by
        rw [toM25PS_stepPent]
        exact pathStateValid_stepPent hpv_s hpn_m25 j hj hgd' hfst
      unfold checkDenseFace at hcf
      cases hbc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 j) with
      | none => rw [hbc] at hcf; cases hcf
      | some dgc' =>
        rw [hbc] at hcf
        exact ih_j _ dgc' DenseDynState.empty st0 st' hpv'
          (buildDenseCache_sound hpv' hbc)
          (denseDynValid_empty st' dgc') hcf
    have htree := TreeOKGeo.splitPentUncond_mixed hlpineq hmain
      (g := ⟨fs.faces⟩)
      (acc := fun s => PathStateValid st0 (toM25PS fs) s)
      (cs := List.replicate 11 (.terminal dummyTC)) (by rfl)
      h01 h12 h23 h34 h40 h5_0 h5_1 h5_2 h5_3 h5_4 hp12 hp01 hp40 hp34 hp23
      hd02 h4_02 hp02_a hp02_b hp02_c
      hd13 h4_13 hp13_a hp13_b hp13_c
      hd24 h4_24 hp24_a hp24_b hp24_c
      hd30 h4_30 hp30_a hp30_b hp30_c
      hd41 h4_41 hp41_a hp41_b hp41_c
      (fun s _ hpv_s => ⟨hpv_s.oldFace_at_dart ho01, hpv_s.oldFace_at_dart ho12,
        hpv_s.oldFace_at_dart ho23, hpv_s.oldFace_at_dart ho34, hpv_s.oldFace_at_dart ho40⟩)
      (fun j hj => by
        rw [List.get_eq_getElem, List.getElem_replicate]
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
        · exact hrunKid 0 (by omega) k0 hc0 ih0
        · exact hrunKid 1 (by omega) k1 hc1 ih1
        · exact hrunKid 2 (by omega) k2 hc2 ih2
        · exact hrunKid 3 (by omega) k3 hc3 ih3
        · exact hrunKid 4 (by omega) k4 hc4 ih4
        · exact hrunKid 5 (by omega) k5 hc5 ih5
        · exact hrunKid 6 (by omega) k6 hc6 ih6
        · exact hrunKid 7 (by omega) k7 hc7 ih7
        · exact hrunKid 8 (by omega) k8 hc8 ih8
        · exact hrunKid 9 (by omega) k9 hc9 ih9
        · exact hrunKid 10 (by omega) k10 hc10 ih10
        · simp at hj; omega)
    exact treeWalkGeo mixedSplitStep cgU2 htree st hgd hpv
  | tri v0 v1 v2 k0 k1 ih0 ih1 =>
    intro fs dgc dps st0 st hpv hcv hdv hchk
    unfold checkDenseTreeAux at hchk
    cases hf : findTriFace dgc v0 v1 v2 with
    | none => rw [hf] at hchk; cases hchk
    | some fi =>
      cases he01 : findEdgeIdx dgc v0 v1 with
      | none => rw [hf, he01] at hchk; cases hchk
      | some e01 =>
        cases he12 : findEdgeIdx dgc v1 v2 with
        | none => rw [hf, he01, he12] at hchk; cases hchk
        | some e12 =>
          cases he20 : findEdgeIdx dgc v2 v0 with
          | none => rw [hf, he01, he12, he20] at hchk; cases hchk
          | some e20 =>
            rw [hf, he01, he12, he20] at hchk
            simp only [Bool.and_eq_true] at hchk
            obtain ⟨hc0, hc1⟩ := hchk
            obtain ⟨_, h01L, h12L, h20L, hperim⟩ := findTriFace_sound hcv hf
            rcases le_total (6.25 : ℝ) (dist (st.ctx.h v0) (st.ctx.h v1) + dist (st.ctx.h v1) (st.ctx.h v2) + dist (st.ctx.h v2) (st.ctx.h v0)) with hge | hle
            · exact ih0 fs dgc (dps.addTriBig fi) st0 st hpv hcv (denseDynValid_addTriBig hcv hdv hf hge) hc0
            · have d01 := dist_ge_2_of_dart' st h01L
              have d12 := dist_ge_2_of_dart' st h12L
              have d20 := dist_ge_2_of_dart' st h20L
              have le01 : dist (st.ctx.h v0) (st.ctx.h v1) ≤ (2.25 : ℝ) := by linarith
              have le12 : dist (st.ctx.h v1) (st.ctx.h v2) ≤ (2.25 : ℝ) := by linarith
              have le20 : dist (st.ctx.h v2) (st.ctx.h v0) ≤ (2.25 : ℝ) := by linarith
              have hdv1 := denseDynValid_addTriSmall hcv hdv hf he01 he12 he20 hle le01 le12 le20
              exact ih1 fs dgc (dps.addTriSmall fi e01 e12 e20) st0 st hpv hcv hdv1 hc1
  | s218 v k0 k1 ih0 ih1 =>
    intro fs dgc dps st0 st hpv hcv hdv hchk
    simp only [checkDenseTreeAux, Bool.and_eq_true, Nat.blt_eq] at hchk
    obtain ⟨⟨_, hc0⟩, hc1⟩ := hchk
    rcases le_total (2.18 : ℝ) ‖st.ctx.h v‖ with hge | hle
    · exact ih0 fs dgc (dps.addYnGe218 v) st0 st hpv hcv (denseDynValid_addYnGe218 hdv hge) hc0
    · exact ih1 fs dgc (dps.addYnLe218 v) st0 st hpv hcv (denseDynValid_addYnLe218 hdv hle) hc1
  | s236 v k0 k1 ih0 ih1 =>
    intro fs dgc dps st0 st hpv hcv hdv hchk
    simp only [checkDenseTreeAux, Bool.and_eq_true, Nat.blt_eq] at hchk
    obtain ⟨⟨_, hc0⟩, hc1⟩ := hchk
    rcases le_total ‖st.ctx.h v‖ (2.36 : ℝ) with hle | hge
    · exact ih0 fs dgc (dps.addYnLe236 v) st0 st hpv hcv (denseDynValid_addYnLe236 hdv hle) hc0
    · exact ih1 fs dgc (dps.addYnGe236 v) st0 st hpv hcv (denseDynValid_addYnGe236 hdv hge) hc1
  | edge v0 v1 _v2 k0 k1 ih0 ih1 =>
    intro fs dgc dps st0 st hpv hcv hdv hchk
    unfold checkDenseTreeAux at hchk
    cases he01 : findEdgeIdx dgc v0 v1 with
    | none => rw [he01] at hchk; cases hchk
    | some e01 =>
      rw [he01] at hchk; simp only [Bool.and_eq_true] at hchk
      obtain ⟨hc0, hc1⟩ := hchk
      rcases le_total (2.25 : ℝ) (dist (st.ctx.h v0) (st.ctx.h v1)) with hge | hle
      · exact ih0 fs dgc (dps.addYeGe225 e01) st0 st hpv hcv (denseDynValid_addYeGe225 hcv hdv he01 hge) hc0
      · exact ih1 fs dgc (dps.addYeLe225 e01) st0 st hpv hcv (denseDynValid_addYeLe225 hcv hdv he01 hle) hc1
  | addBig v0 v1 v2 k0 ih0 =>
    intro fs dgc dps st0 st hpv hcv hdv hchk
    unfold checkDenseTreeAux at hchk
    cases hf : findTriFace dgc v0 v1 v2 with
    | none => rw [hf] at hchk; cases hchk
    | some fi =>
      cases he01 : findEdgeIdx dgc v0 v1 with
      | none => rw [hf, he01] at hchk; cases hchk
      | some e01 =>
        rw [hf, he01] at hchk; simp only [Bool.and_eq_true] at hchk
        obtain ⟨hge_bit, hc0⟩ := hchk
        obtain ⟨_, _, h12L, h20L, _⟩ := findTriFace_sound hcv hf
        obtain ⟨he01_lt, he01_ed⟩ := findEdgeIdx_sound hcv he01
        have d01 : (2.25 : ℝ) ≤ dist (st.ctx.h v0) (st.ctx.h v1) := by
          have htmp := hdv.yeGe225_spec e01 he01_lt hge_bit
          dsimp only at htmp he01_ed
          rwa [he01_ed] at htmp
        have d12 := dist_ge_2_of_dart' st h12L
        have d20 := dist_ge_2_of_dart' st h20L
        exact ih0 fs dgc (dps.addTriBig fi) st0 st hpv hcv (denseDynValid_addTriBig hcv hdv hf (by linarith)) hc0
  | mid vi vj k0 ih0 =>
    intro fs dgc dps st0 st hpv hcv hdv hchk
    simp only [checkDenseTreeAux, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hn13, hne⟩, hmi⟩, hmj⟩, hbi⟩, hbj⟩, hc0⟩ := hchk
    have hvi_mem : vi ∈ st.ctx.gdata.elements := (hcv.elemMask_iff vi).mp hmi
    have hvj_mem : vj ∈ st.ctx.gdata.elements := (hcv.elemMask_iff vj).mp hmj
    have hvi32 : vi < 32 := hcv.elems_lt vi (hcv.elems_eq.symm ▸ hvi_mem)
    have hvj32 : vj < 32 := hcv.elems_lt vj (hcv.elems_eq.symm ▸ hvj_mem)
    have hlen13 : st.ctx.gdata.elements.length = 13 := by rw [← hcv.nE_eq, hn13]
    have hge_i := hdv.ynGe218_spec vi hvi32 hbi
    have hge_j := hdv.ynGe218_spec vj hvj32 hbj
    have hne' : vi ≠ vj := by intro heq; subst heq; simp at hne
    obtain ⟨hbi', hbj', hall⟩ := lnsum13_mid st hlen13 hvi_mem hvj_mem hne' hge_i hge_j
    exact ih0 fs dgc (dps.addMid dgc.elemMask vi vj) st0 st hpv hcv
      (denseDynValid_addMid hcv hdv hbi' hbj' hall) hc0
  | high vi k0 ih0 =>
    intro fs dgc dps st0 st hpv hcv hdv hchk
    simp only [checkDenseTreeAux, Bool.and_eq_true, Nat.beq_eq] at hchk
    obtain ⟨⟨⟨hn13, hmi⟩, hbi⟩, hc0⟩ := hchk
    have hvi_mem : vi ∈ st.ctx.gdata.elements := (hcv.elemMask_iff vi).mp hmi
    have hvi32 : vi < 32 := hcv.elems_lt vi (hcv.elems_eq.symm ▸ hvi_mem)
    have hlen13 : st.ctx.gdata.elements.length = 13 := by rw [← hcv.nE_eq, hn13]
    have hge_i := hdv.ynGe236_spec vi hvi32 hbi
    have hall := lnsum13_high st hlen13 hvi_mem hge_i
    exact ih0 fs dgc (dps.addHigh dgc.elemMask vi) st0 st hpv hcv
      (denseDynValid_addHigh hcv hdv hall) hc0

/-! ## §5 Master Root Theorem: `not_contravening_of_checkDenseTree` -/

theorem not_contravening_of_checkDenseTree (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {{L : fgraph ℕ}} (hL' : GoodList L) (hnodes : GoodListNodesTl L hL')
    (cert : DenseTreeCert) (hchk : checkDenseTree L cert = true) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
      Kepler.Assembly.FanHypermapIsoList V hfan L → ¬Kepler.Assembly.Contravening V := by
  intro V hfan hiso hc
  obtain ⟨st, hgd, hstd⟩ := LpGeoState.exists_of_root hmain hL' hnodes hiso hc
  have hL_eq : st.ctx.L = L := congrArg GraphData.faces hgd
  have hpv : PathStateValid st (toM25PS (DenseFaceState.root L)) st := by
    rw [toM25PS_root]; exact hL_eq ▸ pathStateValid_root st hstd
  unfold checkDenseTree checkDenseFace at hchk
  cases hbc : buildDenseCache (DenseFaceState.root L) with
  | none => rw [hbc] at hchk; cases hchk
  | some dgc =>
    rw [hbc] at hchk
    have hcv := buildDenseCache_sound hpv hbc
    exact checkDenseTreeAux_false hlpineq hmain cert (DenseFaceState.root L) dgc DenseDynState.empty st st
      hpv hcv (denseDynValid_empty st dgc) hchk

theorem not_contravening_of_checkDenseM3Batch (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    (xs : List (List (List Nat) × Nat × List Nat))
    (hchk : checkDenseM3Batch xs = true) :
    ∀ L ∈ xs.map Prod.fst, ∀ (hL' : GoodList L), GoodListNodesTl L hL' →
      ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
        Kepler.Assembly.FanHypermapIsoList V hfan L → ¬Kepler.Assembly.Contravening V := by
  intro L hLm hL' hnodes
  obtain ⟨⟨faces, p, rows⟩, hmem, rfl⟩ := List.mem_map.mp hLm
  exact not_contravening_of_checkDenseTree hlpineq hmain hL' hnodes (.leaf false p rows)
    (checkDenseM3Batch_mem xs hchk (faces, p, rows) hmem)

end Kepler.Text.LP.DenseCore
"""
    out = out_dir / "SoundGeo.lean"
    hdr = E.make_header(
        generator="codegen/lp_densecore/gen_dense_sound.py",
        input_sha256=sha_in,
        note="Unified 156-arm DenseCore soundness -> checkDenseLeaf_sound -> not_contravening_of_checkDenseTree",
    )
    src = hdr + body
    sha = E.write_lean_file(out, src, max_lines=2000)
    print(f"Wrote {out} ({src.count(chr(10))} lines, sha={sha[:12]})")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=REPO)
    ap.add_argument("--out-dir", type=Path, default=REPO / "lean/Kepler/Text/LP/DenseCore")
    args = ap.parse_args()
    emit_mxd3(args.repo, args.out_dir)
    emit_sound_align(args.repo, args.out_dir)
    emit_sound_mxgeo(args.repo, args.out_dir)
    emit_sound_geo(args.repo, args.out_dir)


if __name__ == "__main__":
    main()
