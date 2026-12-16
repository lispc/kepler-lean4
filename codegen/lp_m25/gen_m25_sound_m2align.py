#!/usr/bin/env python3
"""Generate `M25CheckSoundM2Align.lean` (50 M2 families):
Proves `Cache2Valid` (extending `M3CheckSoundBase.CacheValid` with `dartByPair`
and `faceTree`) + per-family `m2Row_align_<fam>` linking `M25CheckCore.m2Row`
to `TermB.litRowB` / `RealEmit.rowValidOfReal` for all 50 M2 extra families!
"""
from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

import os

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LANE = Path(os.environ.get("LP_M25_WORK_DIR", str(HERE)))
sys.path.insert(0, str(REPO / "codegen" / "lib"))
sys.path.insert(0, str(REPO / "codegen" / "lp_m3"))
sys.path.insert(0, str(HERE))

import emit as E  # noqa: E402
import gen_m3_core as C  # noqa: E402
import gen_m25_core as MC  # noqa: E402

M2_FAMS = MC.M2_FAMS


def to_famx_expr(nm: str) -> str:
    # Check whether nm is a direct constructor of FamX (all 50 M2 fams are direct FamX ctors!)
    return f"FamX.{nm}"


def decode_rw_for(vname: str, arg: str) -> str:
    tag = C.VAR_TAG[vname]
    if vname in C.NODE_OR_FACE_VARS:
        return f"try rw [decodeVar_mkNodeKey_{tag} (x := dki.2)]"
    if arg in ("(dk g 3 i)", "(dk g 4 i)"):
        return f"try rw [decodeVar_mkDartKey_{tag} (d := dki.1) hd1]"
    if arg == "(dr g i)":
        return f"try rw [decodeVar_mkDartKey_{tag} (d := di.d) hd1]"
    if arg in ("(g.prevDart (dk g 3 i))", "(g.prevDart (dk g 4 i))"):
        return f"try rw [decodeVar_mkDartKey_{tag} (d := dinfo.prevD) hp1]"
    if arg == "(g.nextDart (dk g 4 i))":
        return f"try rw [decodeVar_mkDartKey_{tag} (d := dinfo.nextD) hn1]"
    if arg == "(g.nextDart (oppDart (dk g 3 i)))":
        return f"try rw [decodeVar_mkDartKey_{tag} (d := oppNextD) hon1]"
    if arg == "(g.prevDart (oppDart (g.nextDart (dk g 3 i))))":
        return f"try rw [decodeVar_mkDartKey_{tag} (d := yapexD2) hyp1]"
    raise ValueError((vname, arg))


def emit_align_thm(nm: str, lits: dict[int, dict[str, str]]) -> str:
    m = re.match(r"^\{ terms := \[(.+)\], rhs := (-?\d+) \}$", lits[3][nm])
    assert m
    tlist3 = [C.parse_single_term(t.strip()) for t in C.split_top_commas(m.group(1))]
    dom = MC.M2_DOMAIN[nm]
    grd = MC.guard_expr_for(nm)

    # Deduplicated decode rewrites
    dec_rws = []
    seen = set()
    for vname, arg, _ in tlist3:
        rw = decode_rw_for(vname, arg)
        if rw not in seen:
            seen.add(rw)
            dec_rws.append("        " + rw)
    dec_block = "\n".join(dec_rws)
    n_terms = len(tlist3)
    rcases_pat = " | ".join(["rfl"] * n_terms)

    p_arms = []
    for p in range(3, 8):
        p_arms.append(
            f"        · dsimp only [rowSatXR, TermB.litRowB, toFamXM2, litRowP{p}, litRowFam{p}, liftRow] at hsat; "
            f"simp only [selP_{p}, snVal, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, Nat.cast_zero, "
            f"List.map_cons, List.map_nil, lsumR, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero] at hsat ⊢; "
            f"exact hsat"
        )
    p_block = "\n".join(p_arms)

    if dom == "dart":
        return f'''theorem m2Row_align_{nm} (g : GraphData) (gc : GraphCache) (gc2 : GraphCache2) (ps : PathState)
    (hcv2 : Cache2Valid g gc gc2) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (P : LpPointX) (hpos : NonnegX P) (i : Nat)
    (terms : List SNTerm) (rhsNeg : Bool) (rhsMag : Nat)
    (hrow : m2Row gc gc2 ps p .{nm} i = some (terms, rhsNeg, rhsMag))
    (hreal : ∀ (hi : i < gc.nDarts),
      let di := gc.dartTree.getD 7 i defaultDartInfo
      ({grd}) = true → mSatRX P (modelOfReal g (toFamXM2 .{nm}) i)) :
    (∀ t ∈ terms, t.1 < 32768) ∧ rowEvalSN (valOf P) terms ≤ snVal rhsNeg rhsMag := by
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  dsimp only [m2Row] at hrow
  by_cases hi : i < gc.nDarts
  · rw [if_pos (Nat.blt_eq.mpr hi)] at hrow
    set di := gc.dartTree.getD 7 i defaultDartInfo
    by_cases hgrd : ({grd}) = true
    · rw [if_pos hgrd] at hrow
      obtain ⟨hd_eq, _hfi_eq, _hflen_eq, _hnext_eq, _hprev_eq, hd1, hd2, _hn1, _hn2, _hp1, _hp2, _hfi32⟩ := hcv2.hcv.dart_spec i hi
      change di.d = dr g i at hd_eq
      change di.d.1 < 32 at hd1; change di.d.2 < 32 at hd2
      have hsat : rowSatXR P (TermB.litRowB p (toFamXM2 .{nm}) g i) := by
        rw [TermB.litRowB_spec p (toFamXM2 .{nm}) g i hp.1 hp.2]
        exact rowValidOfReal g p hp (toFamXM2 .{nm}) i P hpos (hreal hi hgrd)
      simp only [Option.some.injEq, Prod.mk.injEq] at hrow
      obtain ⟨rfl, rfl, rfl⟩ := hrow
      refine ⟨?_, ?_⟩
      · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with {rcases_pat} <;>
          (simp only [mkNodeKey, mkDartKey, Kepler.Text.LP.M3.Core.oppDart, nat_add_eq, nat_mul_eq]; omega)
      · simp only [rowEvalSN, List.map_cons, List.map_nil, lsumR, valOf]
{dec_block}
        simp only [hd_eq]
        rcases hp5 with rfl | rfl | rfl | rfl | rfl
{p_block}
    · rw [if_neg hgrd] at hrow; cases hrow
  · rw [if_neg (by simp [Nat.blt_eq, hi])] at hrow; cases hrow
'''

    if dom == "dart3":
        need_dinfo = nm != "yy14"
        dinfo_setup = ""
        if need_dinfo:
            dinfo_setup = (
                "    set dinfo := gc2.dartByPair.getD 10 (pairKey dki.1) defaultDartInfo\n"
            )
        extra_setup = ""
        extra_spec = ""
        simp_extra = ""
        if nm == "crossdiag":
            extra_setup = (
                "    set oppInfo := gc2.dartByPair.getD 10 (pairKey (Kepler.Text.LP.M3.Core.oppDart dki.1)) defaultDartInfo\n"
                "    set oppNextD := oppInfo.nextD\n"
            )
            extra_spec = (
                "      have hdk_mem : dki.1 ∈ g.darts := hd_eq ▸ dk_mem_darts g 3 i (hcv2.hcv.nDarts3_eq ▸ hi)\n"
                "      obtain ⟨_hd_d, _hfi_d, _hflen_d, _hnext_d, hprev_d, _hd1', _hd2', _hn1, _hn2, hp1, hp2, _⟩ := hcv2.dartByPair_spec dki.1 hdk_mem\n"
                "      have hopp_mem : Kepler.Text.LP.M3.Core.oppDart dki.1 ∈ g.darts := hcv2.opp_mem dki.1 hdk_mem\n"
                "      obtain ⟨_, _, _, hon_eq, _, _, _, hon1, hon2, _, _, _⟩ := hcv2.dartByPair_spec _ hopp_mem\n"
                "      change dinfo.prevD = g.prevDart dki.1 at hprev_d\n"
                "      change oppNextD = g.nextDart (Kepler.Text.LP.M3.Core.oppDart dki.1) at hon_eq\n"
                "      change dinfo.prevD.1 < 32 at hp1; change dinfo.prevD.2 < 32 at hp2\n"
                "      change oppNextD.1 < 32 at hon1; change oppNextD.2 < 32 at hon2\n"
            )
            simp_extra = ", hprev_d, hon_eq, oppDart_eq"
        elif nm == "yapex_sup_flat":
            extra_setup = (
                "    set oppNextInfo := gc2.dartByPair.getD 10 (pairKey (Kepler.Text.LP.M3.Core.oppDart dinfo.nextD)) defaultDartInfo\n"
                "    set yapexD2 := oppNextInfo.prevD\n"
            )
            extra_spec = (
                "      have hdk_mem : dki.1 ∈ g.darts := hd_eq ▸ dk_mem_darts g 3 i (hcv2.hcv.nDarts3_eq ▸ hi)\n"
                "      obtain ⟨_hd_d, _hfi_d, _hflen_d, hnext_d, _hprev_d, _hd1', _hd2', _hn1, _hn2, _hp1, _hp2, _⟩ := hcv2.dartByPair_spec dki.1 hdk_mem\n"
                "      have hnx_mem : dinfo.nextD ∈ g.darts := hnext_d ▸ hcv2.next_mem dki.1 hdk_mem\n"
                "      have hopp_mem : Kepler.Text.LP.M3.Core.oppDart dinfo.nextD ∈ g.darts := hcv2.opp_mem _ hnx_mem\n"
                "      obtain ⟨_, _, _, _, hyp_eq, _, _, _, _, hyp1, hyp2, _⟩ := hcv2.dartByPair_spec _ hopp_mem\n"
                "      change dinfo.nextD = g.nextDart dki.1 at hnext_d\n"
                "      change yapexD2 = g.prevDart (Kepler.Text.LP.M3.Core.oppDart dinfo.nextD) at hyp_eq\n"
                "      change yapexD2.1 < 32 at hyp1; change yapexD2.2 < 32 at hyp2\n"
            )
            simp_extra = ", hyp_eq, hnext_d, oppDart_eq"
        else:
            extra_spec = ""

        # Let-bindings inside hreal signature
        hreal_lets = "      let dki := gc.dk3Tree.getD 7 i ((0, 0), 0)\n"
        if need_dinfo:
            hreal_lets += "      let dinfo := gc2.dartByPair.getD 10 (pairKey dki.1) defaultDartInfo\n"

        return f'''theorem m2Row_align_{nm} (g : GraphData) (gc : GraphCache) (gc2 : GraphCache2) (ps : PathState)
    (hcv2 : Cache2Valid g gc gc2) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (P : LpPointX) (hpos : NonnegX P) (i : Nat)
    (terms : List SNTerm) (rhsNeg : Bool) (rhsMag : Nat)
    (hrow : m2Row gc gc2 ps p .{nm} i = some (terms, rhsNeg, rhsMag))
    (hreal : ∀ (hi : i < gc.nDarts3),
{hreal_lets}      ({grd}) = true → mSatRX P (modelOfReal g (toFamXM2 .{nm}) i)) :
    (∀ t ∈ terms, t.1 < 32768) ∧ rowEvalSN (valOf P) terms ≤ snVal rhsNeg rhsMag := by
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  dsimp only [m2Row] at hrow
  by_cases hi : i < gc.nDarts3
  · rw [if_pos (Nat.blt_eq.mpr hi)] at hrow
    set dki := gc.dk3Tree.getD 7 i ((0, 0), 0)
{dinfo_setup}{extra_setup}    by_cases hgrd : ({grd}) = true
    · rw [if_pos hgrd] at hrow
      obtain ⟨hd_eq, hfi_eq, hd1, hd2, hfi32⟩ := hcv2.hcv.dk3_spec i hi
      change dki.1 = dk g 3 i at hd_eq; change dki.2 = g.faceOf (dk g 3 i) at hfi_eq
      change dki.1.1 < 32 at hd1; change dki.1.2 < 32 at hd2; change dki.2 < 32 at hfi32
{extra_spec}      have hsat : rowSatXR P (TermB.litRowB p (toFamXM2 .{nm}) g i) := by
        rw [TermB.litRowB_spec p (toFamXM2 .{nm}) g i hp.1 hp.2]
        exact rowValidOfReal g p hp (toFamXM2 .{nm}) i P hpos (hreal hi hgrd)
      simp only [Option.some.injEq, Prod.mk.injEq] at hrow
      obtain ⟨rfl, rfl, rfl⟩ := hrow
      refine ⟨?_, ?_⟩
      · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with {rcases_pat} <;>
          (simp only [mkNodeKey, mkDartKey, Kepler.Text.LP.M3.Core.oppDart, nat_add_eq, nat_mul_eq]; omega)
      · simp only [rowEvalSN, List.map_cons, List.map_nil, lsumR, valOf]
{dec_block}
        simp only [hd_eq, hfi_eq{simp_extra}]
        rcases hp5 with rfl | rfl | rfl | rfl | rfl
{p_block}
    · rw [if_neg hgrd] at hrow; cases hrow
  · rw [if_neg (by simp [Nat.blt_eq, hi])] at hrow; cases hrow
'''

    if dom == "dart4":
        need_dinfo = nm != "ineq118"
        dinfo_setup = "    set dinfo := gc2.dartByPair.getD 10 (pairKey dki.1) defaultDartInfo\n" if need_dinfo else ""
        hreal_lets = "      let dki := gc.dk4Tree.getD 7 i ((0, 0), 0)\n"
        if need_dinfo:
            hreal_lets += "      let dinfo := gc2.dartByPair.getD 10 (pairKey dki.1) defaultDartInfo\n"
        extra_spec = ""
        simp_extra = ""
        if nm == "perimZ":
            extra_spec = (
                "      have hdk_mem : dki.1 ∈ g.darts := hd_eq ▸ dk_mem_darts g 4 i (hcv2.hcv.nDarts4_eq ▸ hi)\n"
                "      obtain ⟨_, _, _, hnext_d, hprev_d, _, _, hn1, hn2, hp1, hp2, _⟩ := hcv2.dartByPair_spec dki.1 hdk_mem\n"
                "      change dinfo.nextD = g.nextDart dki.1 at hnext_d; change dinfo.prevD = g.prevDart dki.1 at hprev_d\n"
                "      change dinfo.nextD.1 < 32 at hn1; change dinfo.nextD.2 < 32 at hn2\n"
                "      change dinfo.prevD.1 < 32 at hp1; change dinfo.prevD.2 < 32 at hp2\n"
            )
            simp_extra = ", hnext_d, hprev_d"
        return f'''theorem m2Row_align_{nm} (g : GraphData) (gc : GraphCache) (gc2 : GraphCache2) (ps : PathState)
    (hcv2 : Cache2Valid g gc gc2) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (P : LpPointX) (hpos : NonnegX P) (i : Nat)
    (terms : List SNTerm) (rhsNeg : Bool) (rhsMag : Nat)
    (hrow : m2Row gc gc2 ps p .{nm} i = some (terms, rhsNeg, rhsMag))
    (hreal : ∀ (hi : i < gc.nDarts4),
{hreal_lets}      ({grd}) = true → mSatRX P (modelOfReal g (toFamXM2 .{nm}) i)) :
    (∀ t ∈ terms, t.1 < 32768) ∧ rowEvalSN (valOf P) terms ≤ snVal rhsNeg rhsMag := by
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  dsimp only [m2Row] at hrow
  by_cases hi : i < gc.nDarts4
  · rw [if_pos (Nat.blt_eq.mpr hi)] at hrow
    set dki := gc.dk4Tree.getD 7 i ((0, 0), 0)
{dinfo_setup}    by_cases hgrd : ({grd}) = true
    · rw [if_pos hgrd] at hrow
      obtain ⟨hd_eq, hfi_eq, hd1, hd2, hfi32⟩ := hcv2.hcv.dk4_spec i hi
      change dki.1 = dk g 4 i at hd_eq; change dki.2 = g.faceOf (dk g 4 i) at hfi_eq
      change dki.1.1 < 32 at hd1; change dki.1.2 < 32 at hd2; change dki.2 < 32 at hfi32
{extra_spec}      have hsat : rowSatXR P (TermB.litRowB p (toFamXM2 .{nm}) g i) := by
        rw [TermB.litRowB_spec p (toFamXM2 .{nm}) g i hp.1 hp.2]
        exact rowValidOfReal g p hp (toFamXM2 .{nm}) i P hpos (hreal hi hgrd)
      simp only [Option.some.injEq, Prod.mk.injEq] at hrow
      obtain ⟨rfl, rfl, rfl⟩ := hrow
      refine ⟨?_, ?_⟩
      · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with {rcases_pat} <;>
          (simp only [mkNodeKey, mkDartKey, Kepler.Text.LP.M3.Core.oppDart, nat_add_eq, nat_mul_eq]; omega)
      · simp only [rowEvalSN, List.map_cons, List.map_nil, lsumR, valOf]
{dec_block}
        simp only [hd_eq, hfi_eq{simp_extra}]
        rcases hp5 with rfl | rfl | rfl | rfl | rfl
{p_block}
    · rw [if_neg hgrd] at hrow; cases hrow
  · rw [if_neg (by simp [Nat.blt_eq, hi])] at hrow; cases hrow
'''

    if dom == "dart5":
        return f'''theorem m2Row_align_{nm} (g : GraphData) (gc : GraphCache) (gc2 : GraphCache2) (ps : PathState)
    (hcv2 : Cache2Valid g gc gc2) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (P : LpPointX) (hpos : NonnegX P) (i : Nat)
    (terms : List SNTerm) (rhsNeg : Bool) (rhsMag : Nat)
    (hrow : m2Row gc gc2 ps p .{nm} i = some (terms, rhsNeg, rhsMag))
    (hreal : ∀ (hi : i < gc.nDarts5),
      let dki := gc.dk5Tree.getD 7 i ((0, 0), 0)
      ({grd}) = true → mSatRX P (modelOfReal g (toFamXM2 .{nm}) i)) :
    (∀ t ∈ terms, t.1 < 32768) ∧ rowEvalSN (valOf P) terms ≤ snVal rhsNeg rhsMag := by
  have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  dsimp only [m2Row] at hrow
  by_cases hi : i < gc.nDarts5
  · rw [if_pos (Nat.blt_eq.mpr hi)] at hrow
    set dki := gc.dk5Tree.getD 7 i ((0, 0), 0)
    by_cases hgrd : ({grd}) = true
    · rw [if_pos hgrd] at hrow
      obtain ⟨hd_eq, hfi_eq, hd1, hd2, hfi32⟩ := hcv2.hcv.dk5_spec i hi
      change dki.1 = dk g 5 i at hd_eq; change dki.2 = g.faceOf (dk g 5 i) at hfi_eq
      change dki.1.1 < 32 at hd1; change dki.1.2 < 32 at hd2; change dki.2 < 32 at hfi32
      have hsat : rowSatXR P (TermB.litRowB p (toFamXM2 .{nm}) g i) := by
        rw [TermB.litRowB_spec p (toFamXM2 .{nm}) g i hp.1 hp.2]
        exact rowValidOfReal g p hp (toFamXM2 .{nm}) i P hpos (hreal hi hgrd)
      simp only [Option.some.injEq, Prod.mk.injEq] at hrow
      obtain ⟨rfl, rfl, rfl⟩ := hrow
      refine ⟨?_, ?_⟩
      · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with {rcases_pat} <;>
          (simp only [mkNodeKey, mkDartKey, Kepler.Text.LP.M3.Core.oppDart, nat_add_eq, nat_mul_eq]; omega)
      · simp only [rowEvalSN, List.map_cons, List.map_nil, lsumR, valOf]
{dec_block}
        simp only [hd_eq, hfi_eq]
        rcases hp5 with rfl | rfl | rfl | rfl | rfl
{p_block}
    · rw [if_neg hgrd] at hrow; cases hrow
  · rw [if_neg (by simp [Nat.blt_eq, hi])] at hrow; cases hrow
'''
    raise ValueError(dom)


def main() -> None:
    lits = {p: C.parse_lit(p) for p in range(3, 8)}
    h = hashlib.sha256()
    for p in range(3, 8):
        h.update((REPO / f"lean/LpLitP{p}.lean").read_bytes())
    sha_in = h.hexdigest()

    to_fam_arms = "\n".join(f"  | .{nm} => {to_famx_expr(nm)}" for nm in M2_FAMS)
    thms = [emit_align_thm(nm, lits) for nm in M2_FAMS]

    # Split into 2 files (~1,050 lines each) so both are well under 2,000 lines!
    header_base = f'''import Kepler.Text.LP.M25.Fleet.M25CheckCore
import Kepler.Text.LP.M3.M3CheckSoundBase

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Kepler.Text.LP.M25.Fleet.Sound

open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.RealEmit (modelOfReal rowValidOfReal)
open Kepler.Text.LP.M3.Core
open Kepler.Text.LP.M3.Sound
open Kepler.Text.LP.M25.Fleet.Core

def toFamXM2 : M2Fam → FamX
{to_fam_arms}

structure Cache2Valid (g : GraphData) (gc : GraphCache) (gc2 : GraphCache2) : Prop where
  hcv : CacheValid g gc
  opp_mem : ∀ d ∈ g.darts, Kepler.Text.LP.M3.Core.oppDart d ∈ g.darts
  next_mem : ∀ d ∈ g.darts, g.nextDart d ∈ g.darts
  dartByPair_spec : ∀ d ∈ g.darts,
    let di := gc2.dartByPair.getD 10 (pairKey d) defaultDartInfo
    di.d = d ∧ di.fi = g.faceOf d ∧ di.flen = (g.faces.getD (g.faceOf d) []).length ∧
    di.nextD = g.nextDart d ∧ di.prevD = g.prevDart d ∧
    di.d.1 < 32 ∧ di.d.2 < 32 ∧ di.nextD.1 < 32 ∧ di.nextD.2 < 32 ∧
    di.prevD.1 < 32 ∧ di.prevD.2 < 32 ∧ di.fi < 32
  faceTree_spec : ∀ fi < gc.nFaces, gc2.faceTree.getD 5 fi [] = g.faces.getD fi []

theorem dk_mem_darts (g : GraphData) (k i : Nat) (hi : i < (g.dartsK k).length) :
    dk g k i ∈ g.darts := by
  have hm : dk g k i ∈ g.dartsK k := by
    unfold dk; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  unfold GraphData.dartsK at hm
  unfold GraphData.darts
  rw [List.mem_flatten] at hm ⊢
  obtain ⟨ps, hps, hd⟩ := hm
  rw [List.mem_filterMap] at hps
  obtain ⟨⟨f, ps'⟩, hzip, hopt⟩ := hps
  split at hopt <;> cases hopt
  exact ⟨ps', (List.of_mem_zip hzip).2, hd⟩

'''

    bodyA = header_base + "\n".join(thms[:25]) + "\nend Kepler.Text.LP.M25.Fleet.Sound\n"
    outA = LANE / "src/Kepler/Text/LP/M25/Fleet/M25CheckSoundM2AlignA.lean"
    hdrA = E.make_header(
        generator="hlp-h2b-m25-close-w1/gen/gen_m25_sound_m2align.py",
        input_sha256=sha_in,
        note="M2 row alignment proofs A (25 M2 extra families + Cache2Valid)",
    )
    srcA = hdrA + bodyA
    shaA = E.write_lean_file(outA, srcA, max_lines=2000)
    print(f"Wrote {outA} ({srcA.count(chr(10))} lines, sha={shaA[:12]})")

    bodyB = (
        "import Kepler.Text.LP.M25.Fleet.M25CheckSoundM2AlignA\n\n"
        "set_option maxHeartbeats 4000000\n"
        "set_option maxRecDepth 1000000\n"
        "set_option linter.unusedSimpArgs false\n"
        "set_option linter.unusedVariables false\n"
        "set_option linter.unnecessarySeqFocus false\n\n"
        "namespace Kepler.Text.LP.M25.Fleet.Sound\n\n"
        "open Kepler.Text.LP Kepler.Text.LP.G5\n"
        "open Kepler.Text.LP.GeoCore.RealEmit (modelOfReal rowValidOfReal)\n"
        "open Kepler.Text.LP.M3.Core\n"
        "open Kepler.Text.LP.M3.Sound\n"
        "open Kepler.Text.LP.M25.Fleet.Core\n\n"
        + "\n".join(thms[25:])
        + "\nend Kepler.Text.LP.M25.Fleet.Sound\n"
    )
    outB = LANE / "src/Kepler/Text/LP/M25/Fleet/M25CheckSoundM2AlignB.lean"
    hdrB = E.make_header(
        generator="hlp-h2b-m25-close-w1/gen/gen_m25_sound_m2align.py",
        input_sha256=sha_in,
        note="M2 row alignment proofs B (25 M2 extra families)",
    )
    srcB = hdrB + bodyB
    shaB = E.write_lean_file(outB, srcB, max_lines=2000)
    print(f"Wrote {outB} ({srcB.count(chr(10))} lines, sha={shaB[:12]})")


if __name__ == "__main__":
    main()
