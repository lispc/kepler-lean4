#!/usr/bin/env python3
"""Generate ultra-fast zero-Mathlib pure-Init `Kepler/Text/LP/M25/Fleet/M25CheckCore.lean`
importing ONLY `Kepler.Text.LP.M3.M3CheckCore`.

Covers:
- All 100 M3 families (80 universal + 20 untouched-root-face-only via `oldFlags`)
- All 50 M2 extra families (35 dart3, 5 yy11..15, 4 split4, 6 special:
  crossdiag, yapex_sup_flat, ineq118, tauB4h, tau5h, perimZ)
- Both bound (`infeas = false`) AND infeasible (`infeas = true`) Farkas leaves
- Full recursive `M25TreeCert` checker (`checkM25Tree`) covering all 815 quad
  + 50 pent split nodes across all 462 M2.5 face-only graphs.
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

import emit as E  # noqa: E402
import gen_m3_core as C  # noqa: E402

M2_FAMS = sorted([
    # 35 dart3
    "ineq3","ineq12","ineq17","ineq20","ineq21","ineq30","ineq31","ineq35","ineq44",
    "ineq49","ineq52","ineq53","ineq97","ineq98","ineq99","ineq100","ineq101","ineq102","ineq103",
    "ineq6","ineq7","ineq38","ineq39","ineq82","ineq83","ineq84","ineq85","ineq86","ineq88",
    "ineq93","ineq94","ineq95","ineq96","ineq75","ineq76",
    # 5 yy11..15
    "yy11","yy12","yy13","yy14","yy15",
    # 4 split4
    "ineq104","ineq73","ineq74","ineq105",
    # 6 special
    "crossdiag","yapex_sup_flat","ineq118","tauB4h","tau5h","perimZ",
])
assert len(M2_FAMS) == 50

BOX_D3: dict[str, tuple[int, int, int]] = {}
for _f in ["ineq3","ineq12","ineq17","ineq20","ineq21","ineq30","ineq31","ineq35","ineq44",
           "ineq49","ineq52","ineq53","ineq97","ineq98","ineq99","ineq100","ineq101","ineq102","ineq103"]:
    BOX_D3[_f] = (1, 0, 0)
for _f in ["ineq6","ineq7","ineq38","ineq39","ineq82","ineq83","ineq84","ineq85","ineq86","ineq88"]:
    BOX_D3[_f] = (2, 0, 0)
for _f in ["ineq93","ineq94","ineq95","ineq96"]:
    BOX_D3[_f] = (0, 1, 1)
BOX_D3["ineq75"] = (1, 1, 0)
BOX_D3["ineq76"] = (1, 0, 1)

M2_DOMAIN: dict[str, str] = {}
for _f in M2_FAMS:
    if _f in BOX_D3 or _f in ("yy11","yy12","yy13","yy14","yy15","crossdiag","yapex_sup_flat"):
        M2_DOMAIN[_f] = "dart3"
    elif _f in ("ineq104","ineq73","ineq74","ineq118","tauB4h","perimZ"):
        M2_DOMAIN[_f] = "dart4"
    elif _f == "tau5h":
        M2_DOMAIN[_f] = "dart5"
    elif _f == "ineq105":
        M2_DOMAIN[_f] = "dart"
    else:
        raise ValueError(_f)


def selp_nat(vals: list[int]) -> str:
    if len(set(vals)) == 1:
        return str(vals[0])
    return f"selP p {vals[0]} {vals[1]} {vals[2]} {vals[3]} {vals[4]}"


def emit_ltree_m2(items: list[tuple[int, str]], depth: int) -> str:
    def build(d: int, entries: list[tuple[int, str]]) -> str:
        if not entries:
            return "LTree.empty"
        if d == 0:
            assert len(entries) == 1
            return f"(LTree.leaf M2Fam.{entries[0][1]})"
        even = [(k // 2, v) for k, v in entries if k % 2 == 0]
        odd = [(k // 2, v) for k, v in entries if k % 2 == 1]
        return f"(LTree.node {build(d - 1, even)} {build(d - 1, odd)})"
    return build(depth, items)


def key_expr_for(vname: str, arg: str, dom: str) -> str:
    tag = C.VAR_TAG[vname]
    if vname in C.NODE_OR_FACE_VARS:
        assert arg in ("(g.faceOf (dk g 3 i))", "(g.faceOf (dk g 4 i))", "(g.faceOf (dk g 5 i))"), arg
        return f"mkNodeKey {tag} dki.2"
    if arg in ("(dk g 3 i)", "(dk g 4 i)"):
        return f"mkDartKey {tag} dki.1"
    if arg == "(dr g i)":
        return f"mkDartKey {tag} di.d"
    if arg in ("(g.prevDart (dk g 3 i))", "(g.prevDart (dk g 4 i))"):
        return f"mkDartKey {tag} dinfo.prevD"
    if arg == "(g.nextDart (dk g 4 i))":
        return f"mkDartKey {tag} dinfo.nextD"
    if arg == "(g.nextDart (oppDart (dk g 3 i)))":
        return f"mkDartKey {tag} oppNextD"
    if arg == "(g.prevDart (oppDart (g.nextDart (dk g 3 i))))":
        return f"mkDartKey {tag} yapexD2"
    raise ValueError(f"Unhandled arg ({vname}, {arg})")


def guard_expr_for(nm: str) -> str:
    if nm in BOX_D3:
        c4, c5, c6 = BOX_D3[nm]
        return (
            f"Nat.beq (edgeClass ps dinfo.nextD) {c4} && "
            f"Nat.beq (edgeClass ps dinfo.prevD) {c5} && "
            f"Nat.beq (edgeClass ps dki.1) {c6}"
        )
    if nm == "yy11":
        return "let c4 := edgeClass ps dinfo.nextD; Nat.beq c4 1 || Nat.beq c4 2"
    if nm == "yy12":
        return "Nat.beq (edgeClass ps dinfo.nextD) 2"
    if nm == "yy13":
        return "Nat.beq (edgeClass ps dinfo.prevD) 0"
    if nm == "yy14":
        return "Nat.beq (edgeClass ps dki.1) 0"
    if nm == "yy15":
        return "Nat.beq (edgeClass ps dinfo.nextD) 1"
    if nm == "ineq104":
        return (
            "Nat.beq (edgeClass ps dinfo.prevD) 0 && "
            "Nat.beq (edgeClass ps dki.1) 0 && "
            "inPairs ps.ge3Pairs (dki.1.2, dinfo.prevD.1)"
        )
    if nm == "ineq73":
        return (
            "Nat.beq (edgeClass ps dinfo.prevD) 1 && "
            "Nat.beq (edgeClass ps dki.1) 0 && "
            "inPairs ps.geS8Pairs (dki.1.2, dinfo.prevD.1)"
        )
    if nm == "ineq74":
        return (
            "Nat.beq (edgeClass ps dinfo.prevD) 0 && "
            "Nat.beq (edgeClass ps dki.1) 1 && "
            "inPairs ps.geS8Pairs (dki.1.2, dinfo.prevD.1)"
        )
    if nm == "ineq105":
        return (
            "Nat.beq (edgeClass ps di.prevD) 0 && "
            "Nat.beq (edgeClass ps di.d) 0 && "
            "inPairs ps.geS8Pairs (di.d.2, di.prevD.1)"
        )
    if nm == "crossdiag":
        return "isQuad23Diag ps dki.1"
    if nm == "yapex_sup_flat":
        return "isQuad23Apex ps dki.1 dinfo.nextD"
    if nm in ("ineq118", "perimZ"):
        return "isQuad4Face ps (gc2.faceTree.getD 5 dki.2 [])"
    if nm == "tauB4h":
        return "isPent1Face ps dki.1 dinfo (gc2.faceTree.getD 5 dki.2 [])"
    if nm == "tau5h":
        return "isPent0Face ps (gc2.faceTree.getD 5 dki.2 [])"
    raise ValueError(nm)


def emit_m2_row_arm(nm: str, lits: dict[int, dict[str, str]]) -> str:
    parsed = {}
    for p in range(3, 8):
        m = re.match(r"^\{ terms := \[(.+)\], rhs := (-?\d+) \}$", lits[p][nm])
        assert m, f"Bad row {nm} p={p}"
        tlist = [C.parse_single_term(t.strip()) for t in C.split_top_commas(m.group(1))]
        parsed[p] = (tlist, int(m.group(2)))

    tlist3 = parsed[3][0]
    n_terms = len(tlist3)
    for p in range(4, 8):
        assert len(parsed[p][0]) == n_terms
        for j in range(n_terms):
            assert parsed[p][0][j][:2] == tlist3[j][:2]

    dom = M2_DOMAIN[nm]
    terms_code = []
    for j in range(n_terms):
        vname, arg, c3 = tlist3[j]
        cs = [parsed[p][0][j][2] for p in range(3, 8)]
        negs = [c < 0 for c in cs]
        assert len(set(negs)) == 1
        is_neg = "true" if negs[0] else "false"
        mags = [abs(c) for c in cs]
        ke = key_expr_for(vname, arg, dom)
        terms_code.append(f"({ke}, {is_neg}, {selp_nat(mags)})")

    rhss = [parsed[p][1] for p in range(3, 8)]
    rnegs = [r < 0 for r in rhss]
    assert len(set(rnegs)) == 1
    rneg_s = "true" if rnegs[0] else "false"
    rmags = [abs(r) for r in rhss]
    row_tuple = f"([{', '.join(terms_code)}], {rneg_s}, {selp_nat(rmags)})"
    grd = guard_expr_for(nm)

    if dom == "dart":
        return (
            f"  | .{nm} => if Nat.blt i gc.nDarts then\n"
            f"      let di := gc.dartTree.getD 7 i defaultDartInfo\n"
            f"      if {grd} then some {row_tuple} else none\n"
            f"    else none"
        )
    if dom == "dart3":
        need_dinfo = nm != "yy14"
        dinfo_line = "\n      let dinfo := gc2.dartByPair.getD 10 (pairKey dki.1) defaultDartInfo" if need_dinfo else ""
        extra_lets = ""
        if nm == "crossdiag":
            extra_lets = (
                "\n      let oppInfo := gc2.dartByPair.getD 10 (pairKey (oppDart dki.1)) defaultDartInfo"
                "\n      let oppNextD := oppInfo.nextD"
            )
        elif nm == "yapex_sup_flat":
            extra_lets = (
                "\n      let oppNextInfo := gc2.dartByPair.getD 10 (pairKey (oppDart dinfo.nextD)) defaultDartInfo"
                "\n      let yapexD2 := oppNextInfo.prevD"
            )
        return (
            f"  | .{nm} => if Nat.blt i gc.nDarts3 then\n"
            f"      let dki := gc.dk3Tree.getD 7 i ((0, 0), 0){dinfo_line}{extra_lets}\n"
            f"      if {grd} then some {row_tuple} else none\n"
            f"    else none"
        )
    if dom == "dart4":
        need_dinfo = nm not in ("ineq118",)
        dinfo_line = "\n      let dinfo := gc2.dartByPair.getD 10 (pairKey dki.1) defaultDartInfo" if need_dinfo else ""
        return (
            f"  | .{nm} => if Nat.blt i gc.nDarts4 then\n"
            f"      let dki := gc.dk4Tree.getD 7 i ((0, 0), 0){dinfo_line}\n"
            f"      if {grd} then some {row_tuple} else none\n"
            f"    else none"
        )
    if dom == "dart5":
        return (
            f"  | .{nm} => if Nat.blt i gc.nDarts5 then\n"
            f"      let dki := gc.dk5Tree.getD 7 i ((0, 0), 0)\n"
            f"      if {grd} then some {row_tuple} else none\n"
            f"    else none"
        )
    raise ValueError(dom)


def main() -> None:
    lits = {p: C.parse_lit(p) for p in range(3, 8)}
    h = hashlib.sha256()
    for p in range(3, 8):
        h.update((REPO / f"lean/LpLitP{p}.lean").read_bytes())
    input_sha = h.hexdigest()

    arms = [emit_m2_row_arm(nm, lits) for nm in M2_FAMS]
    m2_table = emit_ltree_m2(list(enumerate(M2_FAMS)), 6)
    ctors = "\n".join(f"  | {nm}" for nm in M2_FAMS)

    body = f'''import Kepler.Text.LP.M3.M3CheckCore

/-!
  Kepler.Text.LP.M25.Fleet.M25CheckCore — Ultra-fast zero-Mathlib pure-Init
  kernel checker for ALL 462 M2.5 face-only multi-terminal graphs (4,222 leaves:
  4,181 bound + 41 infeasible; 815 quad + 50 pent split nodes).

  Imports ONLY `Kepler.Text.LP.M3.M3CheckCore` (0 Mathlib, 0 Batteries, 0 SphereKit).
  Uses pure-`Nat` `PNTree` arithmetic, `PathState` split replay, guarded 100-family
  M3 dispatch, and guarded 50-family M2 extra dispatch.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Kepler.Text.LP.M25.Fleet.Core

open Kepler.Text.LP.M3.Core

/-! ## §1 Pure-Init list/hypermap helpers (definitionally identical to GoodListDefs / LpU2Asm) -/

@[inline] def pairKey (d : Nat × Nat) : Nat := Nat.add d.1 (Nat.mul 32 d.2)

@[inline] def pairEq (a b : Nat × Nat) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2 b.2

@[inline] def upairEq (a b : Nat × Nat) : Bool :=
  (Nat.beq a.1 b.1 && Nat.beq a.2 b.2) || (Nat.beq a.1 b.2 && Nat.beq a.2 b.1)

def inPairs (ps : List (Nat × Nat)) (d : Nat × Nat) : Bool :=
  ps.any (fun p => upairEq p d)

def inDarts (ds : List (Nat × Nat)) (d : Nat × Nat) : Bool :=
  ds.any (fun x => pairEq x d)

def listOfDartsCore (L : List (List Nat)) : List (Nat × Nat) :=
  (L.map listPairs).flatten

def findFaceDartsCore (L : List (List Nat)) (d : Nat × Nat) : List (Nat × Nat) :=
  listPairs ((L.find? fun l => inDarts (listPairs l) d).getD [])

def idxOfDartAux (d : Nat × Nat) : Nat → List (Nat × Nat) → Nat
  | i, [] => i
  | i, x :: xs => if pairEq x d then i else idxOfDartAux d (Nat.add i 1) xs

def prevElCore (s : List (Nat × Nat)) (x : Nat × Nat) : Nat × Nat :=
  if !inDarts s x then x
  else
    let i := idxOfDartAux x 0 s
    if Nat.beq i 0 then s.getLastD x else s.getD (Nat.sub i 1) x

def nextElCore (s : List (Nat × Nat)) (x : Nat × Nat) : Nat × Nat :=
  let i := idxOfDartAux x 0 s
  if Nat.beq i (Nat.sub s.length 1) then s.headD x else s.getD (Nat.add i 1) x

def fListCore (L : List (List Nat)) (d : Nat × Nat) : Nat × Nat :=
  nextElCore (findFaceDartsCore L d) d

def u2rotLCore (l : List Nat) (k : Nat) : List Nat :=
  match l with
  | [] => []
  | _ =>
      let m := Nat.mod k l.length
      l.drop m ++ l.take m

def u2splitFacesAtCore : List (List Nat) → Nat × Nat → List (List Nat)
  | [], _ => []
  | f :: rest, d =>
      let prs := listPairs f
      if inDarts prs d then
        let rf0 := u2rotLCore f (idxOfDartAux d 0 prs)
        let rf := rf0.getLastD 0 :: rf0.dropLast
        if Nat.ble rf.length 3 then rf :: rest
        else rf.take 3 :: (rf.headD 0 :: rf.drop 2) :: rest
      else f :: u2splitFacesAtCore rest d

def splitOldFlagsCore : List (List Nat) → List Bool → Nat × Nat → List Bool
  | [], _, _ => []
  | f :: rest, b :: bs, d =>
      let prs := listPairs f
      if inDarts prs d then
        if Nat.ble f.length 3 then false :: bs
        else false :: false :: bs
      else b :: splitOldFlagsCore rest bs d
  | _, [], _ => []

/-! ## §2 PathState: deterministic split-tree path invariants -/

structure PathState where
  faces     : List (List Nat)
  oldFlags  : List Bool
  flatEdges : List (Nat × Nat)
  supEdges  : List (Nat × Nat)
  ge3Pairs  : List (Nat × Nat)
  geS8Pairs : List (Nat × Nat)
  quad23s   : List (Nat × Nat × Nat × Nat)

def PathState.root (faces : List (List Nat)) : PathState :=
  ⟨faces, faces.map (fun _ => true), [], [], [], [], []⟩

@[inline] def edgeClass (ps : PathState) (d : Nat × Nat) : Nat :=
  if inPairs ps.supEdges d then 2
  else if inPairs ps.flatEdges d then 1
  else 0

def isOldFaceAtDart (ps : PathState) (d : Nat × Nat) : Bool :=
  let rec go : List (List Nat) → List Bool → Bool
    | [], _ => false
    | f :: fs, b :: bs => if inDarts (listPairs f) d then b else go fs bs
    | _, [] => false
  go ps.faces ps.oldFlags

def isQuad23Diag (ps : PathState) (d : Nat × Nat) : Bool :=
  ps.quad23s.any (fun q => upairEq (q.1, q.2.2.1) d)

def isQuad23Apex (ps : PathState) (d nextD : Nat × Nat) : Bool :=
  ps.quad23s.any (fun q =>
    (pairEq d (q.2.1, q.2.2.1) && pairEq nextD (q.2.2.1, q.1)) ||
    (pairEq d (q.2.2.2, q.1) && pairEq nextD (q.1, q.2.2.1)))

def isQuad4Face (ps : PathState) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e] =>
      Nat.beq (edgeClass ps (a, b)) 0 &&
      Nat.beq (edgeClass ps (b, c)) 0 &&
      Nat.beq (edgeClass ps (c, e)) 0 &&
      Nat.beq (edgeClass ps (e, a)) 0 &&
      inPairs ps.ge3Pairs (a, c) &&
      inPairs ps.ge3Pairs (b, e)
  | _ => false

def isPent1Face (ps : PathState) (d : Nat × Nat) (dinfo : DartInfo) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e] =>
      inPairs ps.geS8Pairs (a, c) &&
      inPairs ps.geS8Pairs (b, e) &&
      Nat.beq (edgeClass ps dinfo.prevD) 0 &&
      Nat.beq (edgeClass ps d) 0 &&
      Nat.beq (edgeClass ps dinfo.nextD) 1 &&
      Nat.beq (edgeClass ps (dinfo.nextD.2, dinfo.prevD.1)) 0
  | _ => false

def isPent0Face (ps : PathState) (f : List Nat) : Bool :=
  match f with
  | [a, b, c, e, g] =>
      Nat.beq (edgeClass ps (a, b)) 0 &&
      Nat.beq (edgeClass ps (b, c)) 0 &&
      Nat.beq (edgeClass ps (c, e)) 0 &&
      Nat.beq (edgeClass ps (e, g)) 0 &&
      Nat.beq (edgeClass ps (g, a)) 0 &&
      inPairs ps.geS8Pairs (a, c) &&
      inPairs ps.geS8Pairs (b, e) &&
      inPairs ps.geS8Pairs (c, g) &&
      inPairs ps.geS8Pairs (e, a) &&
      inPairs ps.geS8Pairs (g, b)
  | _ => false

def PathState.stepQuad (ps : PathState) (v0 v1 v2 v3 kid : Nat) : PathState :=
  match kid with
  | 0 => {{ ps with
      faces := u2splitFacesAtCore ps.faces (v1, v2)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v1, v2)
      flatEdges := (v0, v2) :: ps.flatEdges }}
  | 1 => {{ ps with
      faces := u2splitFacesAtCore ps.faces (v0, v1)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v0, v1)
      flatEdges := (v1, v3) :: ps.flatEdges }}
  | 2 => {{ ps with
      faces := u2splitFacesAtCore ps.faces (v1, v2)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v1, v2)
      supEdges := (v0, v2) :: ps.supEdges
      geS8Pairs := (v0, v2) :: (v1, v3) :: ps.geS8Pairs
      quad23s := (v0, v1, v2, v3) :: ps.quad23s }}
  | 3 => {{ ps with
      faces := u2splitFacesAtCore ps.faces (v0, v1)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v0, v1)
      supEdges := (v1, v3) :: ps.supEdges
      geS8Pairs := (v1, v3) :: (v0, v2) :: ps.geS8Pairs
      quad23s := (v3, v0, v1, v2) :: ps.quad23s }}
  | _ => {{ ps with
      ge3Pairs := (v0, v2) :: (v1, v3) :: ps.ge3Pairs
      geS8Pairs := (v0, v2) :: (v1, v3) :: ps.geS8Pairs }}

def PathState.stepPent (ps : PathState) (v0 v1 v2 v3 v4 kid : Nat) : PathState :=
  match kid with
  | 0 => {{ ps with
      geS8Pairs := (v0, v2) :: (v1, v3) :: (v2, v4) :: (v3, v0) :: (v4, v1) :: ps.geS8Pairs }}
  | 1 => {{ ps with
      faces := u2splitFacesAtCore ps.faces (v1, v2)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v1, v2)
      flatEdges := (v0, v2) :: ps.flatEdges
      geS8Pairs := (v2, v4) :: (v3, v0) :: ps.geS8Pairs }}
  | 2 => {{ ps with
      faces := u2splitFacesAtCore ps.faces (v2, v3)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v2, v3)
      flatEdges := (v1, v3) :: ps.flatEdges
      geS8Pairs := (v3, v0) :: (v4, v1) :: ps.geS8Pairs }}
  | 3 => {{ ps with
      faces := u2splitFacesAtCore ps.faces (v3, v4)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v3, v4)
      flatEdges := (v2, v4) :: ps.flatEdges
      geS8Pairs := (v4, v1) :: (v0, v2) :: ps.geS8Pairs }}
  | 4 => {{ ps with
      faces := u2splitFacesAtCore ps.faces (v4, v0)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v4, v0)
      flatEdges := (v3, v0) :: ps.flatEdges
      geS8Pairs := (v0, v2) :: (v1, v3) :: ps.geS8Pairs }}
  | 5 => {{ ps with
      faces := u2splitFacesAtCore ps.faces (v0, v1)
      oldFlags := splitOldFlagsCore ps.faces ps.oldFlags (v0, v1)
      flatEdges := (v4, v1) :: ps.flatEdges
      geS8Pairs := (v1, v3) :: (v2, v4) :: ps.geS8Pairs }}
  | 6 =>
      let f1 := u2splitFacesAtCore ps.faces (v1, v2)
      let o1 := splitOldFlagsCore ps.faces ps.oldFlags (v1, v2)
      {{ ps with
        faces := u2splitFacesAtCore f1 (v3, v4)
        oldFlags := splitOldFlagsCore f1 o1 (v3, v4)
        flatEdges := (v0, v2) :: (v2, v4) :: ps.flatEdges }}
  | 7 =>
      let f1 := u2splitFacesAtCore ps.faces (v2, v3)
      let o1 := splitOldFlagsCore ps.faces ps.oldFlags (v2, v3)
      {{ ps with
        faces := u2splitFacesAtCore f1 (v4, v0)
        oldFlags := splitOldFlagsCore f1 o1 (v4, v0)
        flatEdges := (v1, v3) :: (v3, v0) :: ps.flatEdges }}
  | 8 =>
      let f1 := u2splitFacesAtCore ps.faces (v3, v4)
      let o1 := splitOldFlagsCore ps.faces ps.oldFlags (v3, v4)
      {{ ps with
        faces := u2splitFacesAtCore f1 (v0, v1)
        oldFlags := splitOldFlagsCore f1 o1 (v0, v1)
        flatEdges := (v2, v4) :: (v4, v1) :: ps.flatEdges }}
  | 9 =>
      let f1 := u2splitFacesAtCore ps.faces (v4, v0)
      let o1 := splitOldFlagsCore ps.faces ps.oldFlags (v4, v0)
      {{ ps with
        faces := u2splitFacesAtCore f1 (v1, v2)
        oldFlags := splitOldFlagsCore f1 o1 (v1, v2)
        flatEdges := (v3, v0) :: (v0, v2) :: ps.flatEdges }}
  | _ =>
      let f1 := u2splitFacesAtCore ps.faces (v0, v1)
      let o1 := splitOldFlagsCore ps.faces ps.oldFlags (v0, v1)
      {{ ps with
        faces := u2splitFacesAtCore f1 (v2, v3)
        oldFlags := splitOldFlagsCore f1 o1 (v2, v3)
        flatEdges := (v4, v1) :: (v1, v3) :: ps.flatEdges }}

/-! ## §3 Extended auxiliary cache (`GraphCache2`) for O(10) dart-by-pair & face lookups -/

structure GraphCache2 where
  dartByPair : LTree DartInfo
  faceTree   : LTree (List Nat)

def buildDartByPairAux : List DartInfo → LTree DartInfo → LTree DartInfo
  | [], t => t
  | di :: rest, t => buildDartByPairAux rest (t.set 10 (pairKey di.d) di)

def buildGraphCache2 (faces : List (List Nat)) : GraphCache2 :=
  let pLists := faces.map listPairs
  let dInfos := buildDartInfosAux 0 pLists
  ⟨buildDartByPairAux dInfos .empty, LTree.ofList 5 faces⟩

/-! ## §4 Guarded M3 family dispatch (80 universal + 20 untouched-face-only) -/

def isStdOnlyM3Fam : M3Fam → Bool
  | .y8_hi | .y9_hi | .yy10 | .tau4 | .tau5 | .tau6
  | .ineq106 | .ineq107 | .ineq108 | .ineq109 | .ineq110 | .ineq111
  | .ineq112 | .ineq113 | .ineq114 | .ineq115 | .ineq116 | .ineq117
  | .ineq119 | .ineq120 => true
  | _ => false

def m3FaceIdxOk (gc : GraphCache) (ps : PathState) (f : M3Fam) (i : Nat) : Bool :=
  if !isStdOnlyM3Fam f then true
  else
    match f with
    | .y8_hi | .y9_hi | .yy10 | .ineq106 =>
        if Nat.blt i gc.nDarts then
          ps.oldFlags.getD (gc.dartTree.getD 7 i defaultDartInfo).fi false
        else false
    | .ineq107 | .ineq108 | .ineq109 | .ineq110 | .ineq111
    | .ineq112 | .ineq113 | .ineq114 | .ineq115 | .ineq116 | .ineq117 =>
        if Nat.blt i gc.nDarts3 then
          ps.oldFlags.getD (gc.dk3Tree.getD 7 i ((0, 0), 0)).2 false
        else false
    | .tau4 | .ineq119 | .ineq120 =>
        if Nat.blt i gc.nDarts4 then
          ps.oldFlags.getD (gc.dk4Tree.getD 7 i ((0, 0), 0)).2 false
        else false
    | .tau5 =>
        if Nat.blt i gc.nDarts5 then
          ps.oldFlags.getD (gc.dk5Tree.getD 7 i ((0, 0), 0)).2 false
        else false
    | .tau6 =>
        if Nat.blt i gc.nDarts6 then
          ps.oldFlags.getD (gc.dk6Tree.getD 7 i ((0, 0), 0)).2 false
        else false
    | _ => true

def runM3ChunkGuarded (gc : GraphCache) (ps : PathState) (p Wm : Nat) :
    Nat → Nat → PNTree → Nat → Nat → Option (PNTree × Nat × Nat)
  | 0, _, t, gp, gn => some (t, gp, gn)
  | cnt + 1, s, t, gp, gn =>
      let fcode := Nat.mod s 128
      let s1 := Nat.div s 128
      let idx := Nat.mod s1 256
      let s2 := Nat.div s1 256
      let mult := Nat.mod s2 Wm
      let s3 := Nat.div s2 Wm
      match decodeFam fcode with
      | none => none
      | some fam =>
          if !m3FaceIdxOk gc ps fam idx then none
          else
            match m3Row gc p fam idx with
            | none => none
            | some (terms, rhsNeg, rhsMag) =>
                let t' := addScaledTerms mult terms t
                let gr := Nat.mul mult rhsMag
                if rhsNeg then runM3ChunkGuarded gc ps p Wm cnt s3 t' gp (Nat.add gn gr)
                else runM3ChunkGuarded gc ps p Wm cnt s3 t' (Nat.add gp gr) gn

def runM3ChunksGuarded (gc : GraphCache) (ps : PathState) (p Wm : Nat) :
    List (Nat × Nat) → PNTree → Nat → Nat → Option (PNTree × Nat × Nat)
  | [], t, gp, gn => some (t, gp, gn)
  | (cnt, word) :: rest, t, gp, gn =>
      match runM3ChunkGuarded gc ps p Wm cnt word t gp gn with
      | none => none
      | some (t', gp', gn') => runM3ChunksGuarded gc ps p Wm rest t' gp' gn'

/-! ## §5 The 50 M2 extra families (no quadratic `deriving DecidableEq/Repr`) -/

inductive M2Fam where
{ctors}

def m2FamTable : LTree M2Fam := {m2_table}

@[inline] def decodeM2Fam (code : Nat) : Option M2Fam :=
  if Nat.blt code 64 then m2FamTable.get? 6 code else none

def m2Row (gc : GraphCache) (gc2 : GraphCache2) (ps : PathState) (p : Nat)
    (f : M2Fam) (i : Nat) : Option (List SNTerm × Bool × Nat) :=
  match f with
{chr(10).join(arms)}

def runM2Chunk (gc : GraphCache) (gc2 : GraphCache2) (ps : PathState) (p Wm : Nat) :
    Nat → Nat → PNTree → Nat → Nat → Option (PNTree × Nat × Nat)
  | 0, _, t, gp, gn => some (t, gp, gn)
  | cnt + 1, s, t, gp, gn =>
      let fcode := Nat.mod s 64
      let s1 := Nat.div s 64
      let idx := Nat.mod s1 256
      let s2 := Nat.div s1 256
      let mult := Nat.mod s2 Wm
      let s3 := Nat.div s2 Wm
      match decodeM2Fam fcode with
      | none => none
      | some fam =>
          match m2Row gc gc2 ps p fam idx with
          | none => none
          | some (terms, rhsNeg, rhsMag) =>
              let t' := addScaledTerms mult terms t
              let gr := Nat.mul mult rhsMag
              if rhsNeg then runM2Chunk gc gc2 ps p Wm cnt s3 t' gp (Nat.add gn gr)
              else runM2Chunk gc gc2 ps p Wm cnt s3 t' (Nat.add gp gr) gn

def runM2Chunks (gc : GraphCache) (gc2 : GraphCache2) (ps : PathState) (p Wm : Nat) :
    List (Nat × Nat) → PNTree → Nat → Nat → Option (PNTree × Nat × Nat)
  | [], t, gp, gn => some (t, gp, gn)
  | (cnt, word) :: rest, t, gp, gn =>
      match runM2Chunk gc gc2 ps p Wm cnt word t gp gn with
      | none => none
      | some (t', gp', gn') => runM2Chunks gc gc2 ps p Wm rest t' gp' gn'

/-! ## §6 Leaf & full split-tree checkers (`checkM25GeoLeaf` / `checkM25Tree`) -/

def checkM25GeoLeaf (ps : PathState) (infeas : Bool) (p mw : Nat)
    (m3Chunks m2Chunks : List (Nat × Nat)) : Bool :=
  if Nat.blt p 3 || Nat.blt 7 p then false
  else
    match buildGraphCache ps.faces with
    | none => false
    | some gc =>
        let Wm := Nat.pow 2 mw
        if Nat.beq Wm 0 then false
        else
          match runM3ChunksGuarded gc ps p Wm m3Chunks .empty 0 0 with
          | none => false
          | some (t1, gp1, gn1) =>
              let gc2 := buildGraphCache2 ps.faces
              match runM2Chunks gc gc2 ps p Wm m2Chunks t1 gp1 gn1 with
              | none => false
              | some (t2, gp2, gn2) =>
                  if infeas then
                    t2.allNonneg && Nat.blt gp2 gn2
                  else
                    let D : Nat := Nat.pow 10 (Nat.mul 3 p)
                    let t3 := subLnElems D gc.elems t2
                    t3.allNonneg && Nat.blt gp2 (Nat.add gn2 (Nat.mul 12 D))

/-- Combinatorial check matching ALL preconditions of `TreeOKGeo.splitQuad` + untouched-face ESTD edges. -/
def checkQuadNode (ps : PathState) (v0 v1 v2 v3 : Nat) : Bool :=
  let L := ps.faces
  let ds := listOfDartsCore L
  let f01 := findFaceDartsCore L (v0, v1)
  let f12 := findFaceDartsCore L (v1, v2)
  let f30 := findFaceDartsCore L (v3, v0)
  inDarts ds (v0, v1) && inDarts ds (v1, v2) && inDarts ds (v2, v3) && inDarts ds (v3, v0) &&
  Nat.beq f12.length 4 && Nat.beq f01.length 4 &&
  pairEq (prevElCore f12 (v1, v2)) (v0, v1) &&
  pairEq (prevElCore f01 (v0, v1)) (v3, v0) &&
  pairEq (prevElCore f30 (v3, v0)) (v2, v3) &&
  pairEq (fListCore L (v1, v2)) (v2, v3) &&
  pairEq (fListCore L (v0, v1)) (v1, v2) &&
  isOldFaceAtDart ps (v1, v2) &&
  isOldFaceAtDart ps (v0, v1) &&
  isOldFaceAtDart ps (v2, v3) &&
  isOldFaceAtDart ps (v3, v0)

/-- Combinatorial check for one double-cut pentagon step `(a, b) → (c, e)`. -/
def checkPentCut2 (L : List (List Nat)) (d1 d2 p1 p2 p3 : Nat × Nat) : Bool :=
  let L1 := u2splitFacesAtCore L d1
  let f2 := findFaceDartsCore L1 d2
  let fp1 := findFaceDartsCore L1 p1
  let fp2 := findFaceDartsCore L1 p2
  inDarts (listOfDartsCore L1) d2 &&
  Nat.beq f2.length 4 &&
  pairEq (prevElCore f2 d2) p1 &&
  pairEq (prevElCore fp1 p1) p2 &&
  pairEq (prevElCore fp2 p2) p3

/-- Combinatorial check matching ALL 40 preconditions of `TreeOKGeo.splitPentUncond` + untouched-face ESTD edges. -/
def checkPentNode (ps : PathState) (v0 v1 v2 v3 v4 : Nat) : Bool :=
  let L := ps.faces
  let ds := listOfDartsCore L
  let f01 := findFaceDartsCore L (v0, v1)
  let f12 := findFaceDartsCore L (v1, v2)
  let f23 := findFaceDartsCore L (v2, v3)
  let f34 := findFaceDartsCore L (v3, v4)
  let f40 := findFaceDartsCore L (v4, v0)
  inDarts ds (v0, v1) && inDarts ds (v1, v2) && inDarts ds (v2, v3) &&
  inDarts ds (v3, v4) && inDarts ds (v4, v0) &&
  Nat.beq f12.length 5 && Nat.beq f23.length 5 && Nat.beq f34.length 5 &&
  Nat.beq f40.length 5 && Nat.beq f01.length 5 &&
  pairEq (prevElCore f12 (v1, v2)) (v0, v1) &&
  pairEq (prevElCore f01 (v0, v1)) (v4, v0) &&
  pairEq (prevElCore f40 (v4, v0)) (v3, v4) &&
  pairEq (prevElCore f34 (v3, v4)) (v2, v3) &&
  pairEq (prevElCore f23 (v2, v3)) (v1, v2) &&
  checkPentCut2 L (v1, v2) (v3, v4) (v2, v3) (v0, v2) (v4, v0) &&
  checkPentCut2 L (v2, v3) (v4, v0) (v3, v4) (v1, v3) (v0, v1) &&
  checkPentCut2 L (v3, v4) (v0, v1) (v4, v0) (v2, v4) (v1, v2) &&
  checkPentCut2 L (v4, v0) (v1, v2) (v0, v1) (v3, v0) (v2, v3) &&
  checkPentCut2 L (v0, v1) (v2, v3) (v1, v2) (v4, v1) (v3, v4) &&
  isOldFaceAtDart ps (v0, v1) && isOldFaceAtDart ps (v1, v2) &&
  isOldFaceAtDart ps (v2, v3) && isOldFaceAtDart ps (v3, v4) &&
  isOldFaceAtDart ps (v4, v0)

inductive M25TreeCert where
  | leaf (infeas : Bool) (p mw : Nat) (m3Chunks m2Chunks : List (Nat × Nat))
  | quad (v0 v1 v2 v3 : Nat) (k0 k1 k2 k3 k4 : M25TreeCert)
  | pent (v0 v1 v2 v3 v4 : Nat)
      (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : M25TreeCert)

def checkM25TreeAux (ps : PathState) : M25TreeCert → Bool
  | .leaf infeas p mw m3c m2c => checkM25GeoLeaf ps infeas p mw m3c m2c
  | .quad v0 v1 v2 v3 k0 k1 k2 k3 k4 =>
      checkQuadNode ps v0 v1 v2 v3 &&
      checkM25TreeAux (ps.stepQuad v0 v1 v2 v3 0) k0 &&
      checkM25TreeAux (ps.stepQuad v0 v1 v2 v3 1) k1 &&
      checkM25TreeAux (ps.stepQuad v0 v1 v2 v3 2) k2 &&
      checkM25TreeAux (ps.stepQuad v0 v1 v2 v3 3) k3 &&
      checkM25TreeAux (ps.stepQuad v0 v1 v2 v3 4) k4
  | .pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
      checkPentNode ps v0 v1 v2 v3 v4 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 0) k0 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 1) k1 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 2) k2 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 3) k3 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 4) k4 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 5) k5 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 6) k6 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 7) k7 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 8) k8 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 9) k9 &&
      checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 10) k10

def checkM25Tree (rootFaces : List (List Nat)) (cert : M25TreeCert) : Bool :=
  checkM25TreeAux (PathState.root rootFaces) cert

theorem checkM25TreeAux_quad (ps : PathState) (v0 v1 v2 v3 : Nat)
    (k0 k1 k2 k3 k4 : M25TreeCert)
    (hn : checkQuadNode ps v0 v1 v2 v3 = true)
    (h0 : checkM25TreeAux (ps.stepQuad v0 v1 v2 v3 0) k0 = true)
    (h1 : checkM25TreeAux (ps.stepQuad v0 v1 v2 v3 1) k1 = true)
    (h2 : checkM25TreeAux (ps.stepQuad v0 v1 v2 v3 2) k2 = true)
    (h3 : checkM25TreeAux (ps.stepQuad v0 v1 v2 v3 3) k3 = true)
    (h4 : checkM25TreeAux (ps.stepQuad v0 v1 v2 v3 4) k4 = true) :
    checkM25TreeAux ps (.quad v0 v1 v2 v3 k0 k1 k2 k3 k4) = true := by
  simp only [checkM25TreeAux, hn, h0, h1, h2, h3, h4, Bool.and_self]

theorem checkM25TreeAux_pent (ps : PathState) (v0 v1 v2 v3 v4 : Nat)
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : M25TreeCert)
    (hn : checkPentNode ps v0 v1 v2 v3 v4 = true)
    (h0 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 0) k0 = true)
    (h1 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 1) k1 = true)
    (h2 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 2) k2 = true)
    (h3 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 3) k3 = true)
    (h4 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 4) k4 = true)
    (h5 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 5) k5 = true)
    (h6 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 6) k6 = true)
    (h7 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 7) k7 = true)
    (h8 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 8) k8 = true)
    (h9 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 9) k9 = true)
    (h10 : checkM25TreeAux (ps.stepPent v0 v1 v2 v3 v4 10) k10 = true) :
    checkM25TreeAux ps (.pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) = true := by
  simp only [checkM25TreeAux, hn, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.and_self]

end Kepler.Text.LP.M25.Fleet.Core
'''

    out_path = LANE / "src/Kepler/Text/LP/M25/Fleet/M25CheckCore.lean"
    hdr = E.make_header(
        generator="hlp-h2b-m25-close-w1/gen/gen_m25_core.py",
        input_sha256=input_sha,
        note="Zero-Mathlib pure-Nat M2.5 full split-tree + 100-M3 + 50-M2 certificate checker",
    )
    src = hdr + body
    sha = E.write_lean_file(out_path, src, forbid_heavy_imports=True)
    print(f"Wrote {out_path} ({src.count(chr(10))} lines, {len(src)} bytes, sha={sha[:12]})")


if __name__ == "__main__":
    main()
