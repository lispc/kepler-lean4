#!/usr/bin/env python3
"""Wave D2 Transcendental 1D/2D Emitter (`codegen/nli_tier1_diet/emit_iv_trans_1d2d.py`):
Replaces 3 transcendental `Interval/Cases` targets (22 files / 31.7 MiB, incl. BIEFJHU `CertTM`!):
  1. `IV_C8055810915` (`WAZLDCD_bank`, 51 exact 1D intervals)
  2. `IV_C6096597438b` (`bank_6096597438b`, 0-leaf MVT [7,64] + 30 exact 1D intervals)
  3. `IV_C1965189142a` (`bank_1965189142a` BIEFJHU, 0-leaf dF/dh>0 + MVT [8,34] + 966 exact 2D boxes)

Strict zero-Mathlib `IntervalTrans1D2DCore.lean` + `BiefShard00..NN.lean` (`Init` only,
`10^12`-scaled exact integer arithmetic, `by decide +kernel`, `forbid_heavy_imports=True`),
bridged by elementary Mathlib calculus in `IntervalTrans1D2DClose.lean`.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import sys
from fractions import Fraction as F
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
WORK_ROOT = Path(os.environ.get("TIER1_DIET_WORK_ROOT", str(REPO_ROOT)))
CERTS_ROOT = Path(os.environ.get("TIER1_DIET_CERTS_DIR", str(WORK_ROOT / "certs_json")))
CERTS_DIR = CERTS_ROOT / "interval_trans"
OUT_SRC = WORK_ROOT / "lean/Kepler/Nli/Tier1Diet"

sys.path.insert(0, str(REPO_ROOT))
from codegen.lib import emit  # noqa: E402

GENERATOR_ID = "codegen/nli_tier1_diet/emit_iv_trans_1d2d.py"
PKG = "Kepler.Nli.Tier1Diet"
S = 10**12


def to_s(q: F) -> int:
    v = q * S
    assert v.denominator == 1, f"{q} not exact in 10^12"
    return int(v.numerator)


def r_hi_of(hhi: F) -> int:
    rad_q = F(1) - (hhi / 2) ** 2
    r_hi = math.ceil(math.sqrt(float(rad_q)) * S)
    while r_hi * r_hi * rad_q.denominator < rad_q.numerator * S * S:
        r_hi += 1
    assert 4 * S * S - to_s(hhi) ** 2 <= 4 * r_hi * r_hi
    return r_hi


def reconstruct_bief_tree(certs: list[dict], hlo: F, hhi: F, klo: F, khi: F) -> dict:
    """Reconstruct exact binary split tree from DFS-ordered BIEFJHU leaf list."""
    idx = [0]

    def rec(a: F, b: F, c: F, d: F) -> dict:
        lf = certs[idx[0]]
        if F(lf["hlo"]) == a and F(lf["hhi"]) == b and F(lf["klo"]) == c and F(lf["khi"]) == d:
            idx[0] += 1
            return {"kind": "leaf", "rHi": r_hi_of(b)}
        # Same split rule as solve_bief_2d!
        if float(b - a) * 25.0 >= float(d - c):
            m = (a + b) / 2
            L = rec(a, m, c, d)
            R = rec(m, b, c, d)
            return {"kind": "splitH", "mid": to_s(m), "l": L, "r": R}
        else:
            m = (c + d) / 2
            L = rec(a, b, c, m)
            R = rec(a, b, m, d)
            return {"kind": "splitK", "mid": to_s(m), "l": L, "r": R}

    t = rec(hlo, hhi, klo, khi)
    assert idx[0] == len(certs), f"Consumed {idx[0]}/{len(certs)} BIEFJHU leaves!"
    return t


def count_bief(t: dict) -> int:
    if t["kind"] == "leaf":
        return 1
    return count_bief(t["l"]) + count_bief(t["r"])


def fmt_bief(t: dict) -> str:
    if t["kind"] == "leaf":
        return f"(.leaf {t['rHi']})"
    if t["kind"] == "splitH":
        return f"(.splitH {t['mid']} {fmt_bief(t['l'])} {fmt_bief(t['r'])})"
    return f"(.splitK {t['mid']} {fmt_bief(t['l'])} {fmt_bief(t['r'])})"


def main():
    d4 = json.loads((CERTS_DIR / "iv_C8055810915_WAZLDCD.json").read_text())
    d5 = json.loads((CERTS_DIR / "iv_C6096597438b.json").read_text())
    d6 = json.loads((CERTS_DIR / "iv_C1965189142a_BIEFJHU.json").read_text())

    in_sha = hashlib.sha256(
        (
            emit.sha256_file(CERTS_DIR / "iv_C8055810915_WAZLDCD.json")
            + emit.sha256_file(CERTS_DIR / "iv_C6096597438b.json")
            + emit.sha256_file(CERTS_DIR / "iv_C1965189142a_BIEFJHU.json")
        ).encode()
    ).hexdigest()
    hdr = emit.make_header(GENERATOR_ID, in_sha, note="Wave D2: 1D/2D exact-int transcendental checkers for WAZLDCD, C6096597438b, BIEFJHU")

    # Precompute scaled arcsin Taylor coefficients c_k = (2k)! / (4^k (k!)^2 (2k+1))
    ck_lo, ck_hi = [], []
    for k in range(12):
        c = F(math.factorial(2 * k), (4**k) * (math.factorial(k) ** 2) * (2 * k + 1))
        ck_lo.append((c.numerator * S) // c.denominator)
        ck_hi.append((c.numerator * S + c.denominator - 1) // c.denominator)

    waz_pts = [to_s(F(d4["leaves"][0]["lo"]))] + [to_s(F(lf["hi"])) for lf in d4["leaves"]]
    c6096_pts = [to_s(F(d5["leaves"][0]["lo"]))] + [to_s(F(lf["hi"])) for lf in d5["leaves"]]
    bief_tree = reconstruct_bief_tree(d6["certs_2d"], F(1), F(126, 100), F(3), F(8))

    # 1. IntervalTrans1D2DCore.lean (ZERO Mathlib!)
    core_src = f"""{hdr.rstrip()}
/- {PKG}.IntervalTrans1D2DCore — Zero-Mathlib `10^12`-scaled exact integer checkers for
`WAZLDCD` (51 L), `C6096597438b` (30 L), and `BIEFJHU` (966 L).
STRICT ZERO-MATHLIB (`Init` only). Trust: no `axiom` / `sorry` / `admit` / `native_decide`. -/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace {PKG}.IntervalTrans1D2DCore

def S : Int := 1000000000000
def piLo : Int := 3141592653589
def piHi : Int := 3141592653590
def sqrt3Hi : Int := 1732050807569
def cos797Hi : Int := 698856199259

def mulLo (a b : Int) : Int := (a * b).ediv S
def mulHi (a b : Int) : Int := (a * b + S - 1).ediv S
def divLo (a b : Int) : Int := (a * S).ediv b
def divHi (a b : Int) : Int := (a * S + b - 1).ediv b

def ckLo : List Int := [{", ".join(str(x) for x in ck_lo[:11])}]
def ckHi : List Int := [{", ".join(str(x) for x in ck_hi[:11])}]
def ck11Hi : Int := {ck_hi[11]}

def sinHi (x : Int) : Int :=
  let x2l := mulLo x x
  let x2h := mulHi x x
  let x3l := mulLo x2l x
  let x3h := mulHi x2h x
  let x5h := mulHi x3h x2h
  let x7l := mulLo (mulLo x3l x2l) x2l
  let x9h := mulHi (mulHi x5h x2h) x2h
  x - x3l.ediv 6 + (x5h + 119).ediv 120 - x7l.ediv 5040 + (x9h + 362879).ediv 362880

def asinSumLo (u2 : Int) : List Int → Int → Int → Int
  | [], _, acc => acc
  | c :: cs, p, acc => asinSumLo u2 cs (mulLo p u2) (acc + mulLo c p)

def asinSumHi (u2 : Int) : List Int → Int → Int → (Int × Int)
  | [], p, acc => (acc, p)
  | c :: cs, p, acc => asinSumHi u2 cs (mulHi p u2) (acc + mulHi c p)

def asinLo (u : Int) : Int :=
  asinSumLo (mulLo u u) ckLo u 0

def asinHi (u : Int) : Int :=
  let u2 := mulHi u u
  let (s, p23) := asinSumHi u2 ckHi u 0
  s + divHi (mulHi ck11Hi p23) (S - u2)

def acosLo (uHi : Int) : Int :=
  if 0 ≤ uHi then piLo.ediv 2 - asinHi uHi
  else piLo.ediv 2 + asinLo (-uHi)

def acosHi (uLo : Int) : Int :=
  if 0 ≤ uLo then (piHi + 1).ediv 2 - asinLo uLo
  else (piHi + 1).ediv 2 + asinHi (-uLo)

/-! ### 1. WAZLDCD (`IV_C8055810915`, 51 intervals on `[2, 2.52]`) -/

def checkWazLeaf (ylo yhi : Int) : Bool :=
  let u1num := yhi * yhi - 2350400000000 * S
  let u1den := 4 * yhi
  let u1Hi := (u1num + u1den - 1).ediv u1den
  let u2Lo := ylo.ediv 4
  decide (0 < ylo) && decide (ylo ≤ yhi) &&
  decide (-S < u1Hi) && decide (u1Hi < S) &&
  decide (0 ≤ u2Lo) && decide (u2Lo < S) &&
  decide (0 < acosLo u1Hi - acosHi u2Lo + piLo.ediv 6 - 797000000000)

def checkChain (chk : Int → Int → Bool) : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => chk a b && checkChain chk (b :: rest)

noncomputable def wazPts : List Int :=
  [{", ".join(str(x) for x in waz_pts)}]

theorem waz_chain_ok : checkChain checkWazLeaf wazPts = true := by decide +kernel

/-! ### 2. `C6096597438b` (30 intervals on `[3, 7]`) -/

def check6096Leaf (klo khi : Int) : Bool :=
  let argHi := divHi piHi khi
  let sHi := sinHi argHi
  let uHi := mulHi cos797Hi sHi
  let lhsLo := 2 * piLo - 2 * mulHi khi (asinHi uHi)
  let rhsHi := 2097000000000 - mulLo 33100000000 klo
  decide (3 * S ≤ klo) && decide (klo ≤ khi) &&
  decide (0 ≤ argHi) && decide (argHi ≤ piLo.ediv 2) &&
  decide (0 ≤ uHi) && decide (uHi < S) &&
  decide (rhsHi < lhsLo)

noncomputable def c6096Pts : List Int :=
  [{", ".join(str(x) for x in c6096_pts)}]

theorem c6096_chain_ok : checkChain check6096Leaf c6096Pts = true := by decide +kernel

/-! ### 3. `BIEFJHU` (`IV_C1965189142a`, 966 2D boxes on `[1, 1.26] × [3, 8]`) -/

inductive BiefTree where
  | leaf (rHi : Int)
  | splitH (mid : Int) (l r : BiefTree)
  | splitK (mid : Int) (l r : BiefTree)
  deriving Repr

def checkBiefLeaf (hlo hhi klo khi rHi : Int) : Bool :=
  let okDom :=
    decide (S ≤ hlo) && decide (hlo ≤ hhi) && decide (hhi ≤ 1260000000000) &&
    decide (3 * S ≤ klo) && decide (klo ≤ khi) && decide (khi ≤ 8 * S) &&
    decide (0 ≤ rHi) && decide (4 * S * S - hhi * hhi ≤ 4 * rHi * rHi)
  if !okDom then false else
  let cHi := (mulHi hhi sqrt3Hi).ediv 4 + 1 + (rHi + 1).ediv 2
  let lfunHi := divHi (1260000000000 - hlo) 260000000000
  let rhsHi := 591000000000 - mulLo 33100000000 klo + mulHi 506000000000 lfunHi
  if decide (cHi ≤ S) && decide (rhsHi < 2 * piLo - 2 * mulHi piHi cHi) then true
  else
    let argHi := divHi piHi khi
    let sHi := sinHi argHi
    let uHi := mulHi cHi sHi
    decide (0 ≤ argHi) && decide (argHi ≤ piLo.ediv 2) &&
    decide (0 ≤ uHi) && decide (uHi < S) &&
    decide (rhsHi < 2 * piLo - 2 * mulHi khi (asinHi uHi))

def checkBiefTree (hlo hhi klo khi : Int) : BiefTree → Bool
  | .leaf rHi => checkBiefLeaf hlo hhi klo khi rHi
  | .splitH mid l r =>
      decide (hlo ≤ mid) && decide (mid ≤ hhi) &&
      checkBiefTree hlo mid klo khi l && checkBiefTree mid hhi klo khi r
  | .splitK mid l r =>
      decide (klo ≤ mid) && decide (mid ≤ khi) &&
      checkBiefTree hlo hhi klo mid l && checkBiefTree hlo hhi mid khi r

end {PKG}.IntervalTrans1D2DCore
"""
    emit.write_lean_file(OUT_SRC / "IntervalTrans1D2DCore.lean", core_src, forbid_heavy_imports=True)

    # 2. Split BIEFJHU 966-leaf tree into <= 260-leaf zero-Mathlib shards!
    shard_id = [0]
    shard_mods: list[str] = []

    def emit_bief_rec(t: dict, hlo: int, hhi: int, klo: int, khi: int) -> tuple[str, str]:
        if count_bief(t) <= 260 or t["kind"] == "leaf":
            si = shard_id[0]; shard_id[0] += 1
            sn = f"BiefShard{si:02d}"
            shard_mods.append(sn)
            ssrc = f"""{hdr.rstrip()}
/- {PKG}.{sn} — Zero-Mathlib BIEFJHU 2D leaf shard ({count_bief(t)} leaves). -/
import {PKG}.IntervalTrans1D2DCore

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace {PKG}.{sn}

open {PKG}.IntervalTrans1D2DCore

noncomputable def subTree : BiefTree :=
  {fmt_bief(t)}

theorem sub_ok : checkBiefTree {hlo} {hhi} {klo} {khi} subTree = true := by decide +kernel

end {PKG}.{sn}
"""
            emit.write_lean_file(OUT_SRC / f"{sn}.lean", ssrc, forbid_heavy_imports=True)
            return f"{PKG}.{sn}.subTree", f"{PKG}.{sn}.sub_ok"
        if t["kind"] == "splitH":
            m = t["mid"]
            tl, pl = emit_bief_rec(t["l"], hlo, m, klo, khi)
            tr, pr = emit_bief_rec(t["r"], m, hhi, klo, khi)
            return (
                f"(.splitH {m} {tl} {tr})",
                f"⟨⟨⟨by decide, by decide⟩, {pl}⟩, {pr}⟩",
            )
        else:
            m = t["mid"]
            tl, pl = emit_bief_rec(t["l"], hlo, hhi, klo, m)
            tr, pr = emit_bief_rec(t["r"], hlo, hhi, m, khi)
            return (
                f"(.splitK {m} {tl} {tr})",
                f"⟨⟨⟨by decide, by decide⟩, {pl}⟩, {pr}⟩",
            )

    root_tree_expr, root_proof_expr = emit_bief_rec(bief_tree, S, 1260000000000, 3 * S, 8 * S)

    # Emit BiefRoot.lean (zero-Mathlib glue!)
    sh_imps = "\n".join(f"import {PKG}.{s}" for s in shard_mods)
    bief_root_src = f"""{hdr.rstrip()}
/- {PKG}.BiefRoot — Zero-Mathlib BIEFJHU root cover certificate gluing {len(shard_mods)} shards ({count_bief(bief_tree)} leaves). -/
import {PKG}.IntervalTrans1D2DCore
{sh_imps}

set_option autoImplicit false

namespace {PKG}.BiefRoot

open {PKG}.IntervalTrans1D2DCore

noncomputable def biefRootTree : BiefTree :=
  {root_tree_expr}

theorem bief_root_ok : checkBiefTree 1000000000000 1260000000000 3000000000000 8000000000000 biefRootTree = true := by
  unfold biefRootTree
  simp only [checkBiefTree, Bool.and_eq_true]
  exact {root_proof_expr}

end {PKG}.BiefRoot
"""
    emit.write_lean_file(OUT_SRC / "BiefRoot.lean", bief_root_src, forbid_heavy_imports=True)
    print(f"Emitted IntervalTrans1D2DCore.lean + {len(shard_mods)} BiefShards ({shard_mods}) + BiefRoot.lean")


if __name__ == "__main__":
    main()
