#!/usr/bin/env python3
"""Production ADR-10 Zero-Mathlib Emitter (`codegen/nli_ox_compact/emit_ox_waveA.py`)
for ALL 54 Wave A `Ox` Debts (49 active `W3_F2F1` + 5 `W0_L0` zero-leaf closures)!

Architecture (strict ADR-10 Zero-Mathlib Core/Sound split):
  1. `Kepler.Nli.OxCompact.WaveA.{ExtCore,ExtBridge}` (hand-written reusable Wave A extension:
     zero-Mathlib `d4Lm` core + `d4Lm` soundness/B-mono/MVT-pin + `oxDebt_wing_pin_all4` +
     wide-box `dXPartY 4/2` positivity + 3 kernel negative controls).
  2. `Kepler.Nli.OxCompact.WaveA.SharedDeriv`:
     - 3 shared `d4Lm` certs (99 leaves covering all 18 `Y4W7/Y4Y1W7` debts via B-monotonicity)
     - 11 shared `d2` certs (covering 30 debts via `(B, Bb)`-monotonicity)
     - `Cfg.lean` + zero-Mathlib shards (`<= 45` leaves/shard, `forbid_heavy_imports=True`,
       `noncomputable def`) + `Main.lean`.
  3. `Kepler.Nli.OxCompact.WaveA.Ox<debt>` for all 49 active + 5 L0 debts:
     - Active debts: zero-Mathlib `Cfg.lean` + `Shard00..NN.lean` (`<= 48` leaves/shard,
       combining face + optional singleton `d2` / `d1` batches in zero-Mathlib shards) + `Main.lean`.
     - 5 L0 debts (`n2_i13`, `n1_i28`, `n1_i22`, `n1_i40`, `n1_i17`): 0-leaf `linarith` closures
       directly from their Wave A dominating sources (`n4_i11`, `n1_i27`, `n1_i23`, `n1_i42`, `n1_i16`).
  4. `Kepler.Nli.OxCompact.WaveA.CloseWaveA`: single unified entry module exporting all 54
     `nliOx3q1h_<debt>_proof` theorems for conflict-free 1-import wiring in `Nli.lean`.

Supports two modes:
  - `--solve`: solves exact C+GMP trees via `libpbhr_y4.dylib`, writes compact `certs_waveA/*.json`,
    emits all Lean files, and writes `manifest_ox_waveA.sha256`.
  - default (from saved `certs_waveA/*.json`): deterministic pure-Python rebuild with zero C deps!
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
import tarfile
import time
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(HERE))

_TAR_CACHE: dict[Path, dict[str, bytes]] = {}


def load_cert_json(certs_src: Path, name: str) -> dict:
    """Load JSON cert from either a directory or a `.tar.gz` bundle."""
    if certs_src.is_dir():
        return json.loads((certs_src / name).read_text(encoding="utf-8"))
    if certs_src not in _TAR_CACHE:
        entries: dict[str, bytes] = {}
        with tarfile.open(certs_src, "r:gz") as tf:
            for m in tf.getmembers():
                if m.isfile():
                    f = tf.extractfile(m)
                    if f is not None:
                        entries[Path(m.name).name] = f.read()
        _TAR_CACHE[certs_src] = entries
    return json.loads(_TAR_CACHE[certs_src][name].decode("utf-8"))

from codegen.lib import emit  # noqa: E402
from emit_ox_compact import (  # noqa: E402
    box_lit,
    leaf_lit,
    parse_ox_debt_from_nli,
    qr_lit,
    vec6_lit,
)

GENERATOR_ID = "codegen/nli_ox_compact/emit_ox_waveA.py"
ENGINE_MOD = "Kepler.Nli.Engines.OxCompact"
PKG_PREFIX = "Kepler.Nli.OxCompact.WaveA"
NLI_PATH = REPO_ROOT / "lean" / "Kepler" / "Nli" / "Assembly" / "Nli.lean"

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

# 5 L0 zero-leaf debts with dominating sources strictly inside Wave A
L0_PAIRS = [
    ("n2_i13", "n4_i11"),
    ("n1_i28", "n1_i27"),
    ("n1_i22", "n1_i23"),
    ("n1_i40", "n1_i42"),
    ("n1_i17", "n1_i16"),
]


def bool_str(b: bool) -> str:
    return "true" if b else "false"


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def cfg_lit(g_half: bool, has_bump: bool, lm_mask: list[bool], cB: F, cA: F, cBb: F, cC: F) -> str:
    lm = vec6_lit([bool_str(x) for x in lm_mask])
    return f"⟨{bool_str(g_half)}, {bool_str(has_bump)}, {lm}, {qr_lit(cB)}, {qr_lit(cA)}, {qr_lit(cBb)}, {qr_lit(cC)}⟩"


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


def box_union(boxes: list[tuple[list[F], list[F]]]) -> tuple[list[F], list[F]]:
    return (
        [min(b[0][k] for b in boxes) for k in range(6)],
        [max(b[1][k] for b in boxes) for k in range(6)],
    )


def pin_lo(lo: list[F], hi: list[F], d: int) -> tuple[list[F], list[F]]:
    nlo, nhi = list(lo), list(hi)
    nhi[d] = nlo[d]
    return nlo, nhi


def wing_slab_d2(lo: list[F], hi: list[F], cut: F) -> tuple[list[F], list[F]]:
    nlo, nhi = list(lo), list(hi)
    nhi[1] = cut
    return nlo, nhi


def wing_orbit_box(lo: list[F], hi: list[F], cut: F, m1: bool, m2: bool, m4: bool, m5: bool):
    nlo, nhi = list(lo), list(hi)
    for idx, m in ((1, m1), (2, m2), (4, m4), (5, m5)):
        nlo[idx] = cut if m else F(2)
        nhi[idx] = hi[idx] if m else F(2)
    return nlo, nhi


def mk_ox_d4lm_nodes_exact(g_half: bool, lm_mask: list[bool], cB: F) -> list[dict]:
    """NODE-FOR-NODE mirror of `WaveA.ExtCore.mkOxD4LmNodes` (13-node tail, hasBump=false)."""
    from solve_ox_y4_all11 import mk_ox_deriv_nodes_exact
    nodes = mk_ox_deriv_nodes_exact("d4Full", g_half, False, lm_mask, cB, F(0), F(0))
    idxAlg = len(nodes) - 1

    def mk2(op: int, a: int, b: int) -> int:
        nodes.append({"op": op, "a": a, "b": b, "q": F(0)})
        return len(nodes) - 1

    def mkc(q: F | int) -> int:
        nodes.append({"op": 0, "a": 0, "b": 0, "q": F(q)})
        return len(nodes) - 1

    def mk7(a: int) -> int:
        nodes.append({"op": 7, "a": a, "b": 0, "q": F(0)})
        return len(nodes) - 1

    t = len(nodes)
    cG = F(1, 2) if g_half else F(1, 1)
    mkc(cG)                 # t+0: gcoef
    mk2(4, 47, t)           # t+1: alpha = gchi1 * gcoef
    mk2(4, 3, 48)           # t+2: den = y3 * (2*sqrt(Delta))
    mkc(0)                  # t+3: 0
    mk2(3, t + 3, 57)       # t+4: -dX_0
    mk2(5, t + 2, 0)        # t+5: inv(den)
    mk2(4, t + 4, t + 5)    # t+6: v = -dX_0 / den
    mk2(11, t + 6, 0)       # t+7: atan(v)
    mk7(0)                  # t+8: pi/2
    mk2(2, t + 8, t + 7)    # t+9: dih_3 = pi/2 + atan(v)
    mk2(4, t + 9, t + 1)    # t+10: dih_3 * alpha
    mk2(4, t + 10, 38)      # t+11: (dih_3 * alpha) * sqrt(Delta)
    mk2(3, idxAlg, t + 11)  # t+12: alg4 - (dih_3 * alpha) * sqrt(Delta)
    return nodes


def rcases_append_chain(n: int) -> str:
    """Left-nested rcases pattern for `List.mem_append` of `n >= 2` terms."""
    pat = "h0"
    for i in range(1, n):
        pat = f"({pat} | h{i})"
    return pat


def solve_all_certs(work_dir: Path, certs_dir: Path, debts: dict[str, dict]) -> dict:
    """Solve all shared derivatives and all 49 active Wave A debts using `libpbhr_y4.dylib`."""
    sys.path.insert(0, str(work_dir))
    from solve_ox_y4_all11 import (
        Y4Engine,
        make_f_eval,
        mk_ox_deriv_nodes_exact,
        solve_tree,
    )

    eng = Y4Engine(str(work_dir / "libpbhr_y4.dylib"))
    scout = json.loads((work_dir / "scout_per_debt.json").read_text())
    sharing = json.loads((work_dir / "sharing_plan.json").read_text())

    certs_dir.mkdir(parents=True, exist_ok=True)
    shared_specs: list[dict] = []
    d4_ref_of: dict[str, str] = {}
    d2_ref_of: dict[str, str] = {}

    # 1. Shared d4Lm clusters (3 clusters covering all 18 Y4-pin debts)
    lm_0L = [False, True, True, True, True, True]
    for idx, cl in enumerate(sharing["d4_clusters"]):
        mems = cl["members"]
        key = f"d4_{idx:02d}"
        lpre = f"D4Cl{idx:02d}"
        lo, hi = box_union([(debts[d]["root_lo"], debts[d]["root_hi"]) for d in mems])
        cB_min = min(debts[d]["cB"] for d in mems)
        nodes = mk_ox_d4lm_nodes_exact(False, lm_0L, cB_min)
        dag = eng.compile_dag(nodes)
        res = solve_tree(
            eng,
            lambda a, b, dg=dag: (lambda r: (r[0], 0, r[1], r[2]))(eng.eval_box(dg, a, b, True)),
            lo, hi, use_v4=True, max_leaves=400,
        )
        assert res["ok"], f"Shared d4Lm {key} failed!"
        spec = {
            "key": key, "lpre": lpre, "kind": "d4Lm",
            "g_half": False, "has_bump": False, "lm": lm_0L,
            "cB": str(cB_min), "cA": "0", "cBb": "0",
            "lo": [str(x) for x in lo], "hi": [str(x) for x in hi],
            "members": mems,
            "cert_count": res["cert_count"], "mirror_count": res["mirror_count"],
        }
        (certs_dir / f"shared_{key}.json").write_text(json.dumps({"spec": spec, "res": res}))
        shared_specs.append(spec)
        for d in mems:
            d4_ref_of[d] = key
        print(f"  [SharedD4] {key:7s} cert={res['cert_count']:3d} mir={res['mirror_count']:3d} mems={mems}")

    # 2. Shared d2 clusters (ONLY multi-debt clusters with len >= 2 and valid cost!)
    d2_idx = 0
    for cl in sharing["d2_clusters"]:
        mems = cl["members"]
        if len(mems) < 2 or cl["cost"] >= 999999:
            continue
        key = f"d2_{d2_idx:02d}"
        lpre = f"D2Cl{d2_idx:02d}"
        d2_idx += 1
        gH = cl["gH"]
        lm = cl["lm"]
        boxes = []
        for d in mems:
            info = debts[d]
            p = scout[d]
            lo, hi = list(info["root_lo"]), list(info["root_hi"])
            if p["weapon"] in ("Y4W7", "Y4Y1W7"):
                hi[3] = lo[3]
            if p["weapon"] == "Y4Y1W7":
                hi[0] = lo[0]
            cw = F("2.28") if d == "n2_i3" else F(p["cw"])
            boxes.append(wing_slab_d2(lo, hi, cw))
        ulo, uhi = box_union(boxes)
        cB_max = max(debts[d]["cB"] for d in mems)
        cBb_min = min(debts[d]["cBb"] for d in mems)
        nodes = mk_ox_deriv_nodes_exact("d2", gH, False, lm, cB_max, F(0), cBb_min)
        dag = eng.compile_dag(nodes)
        res = solve_tree(
            eng,
            lambda a, b, dg=dag: (lambda r: (r[0], 0, r[1], r[2]))(eng.eval_box(dg, a, b, True)),
            ulo, uhi, use_v4=False, max_leaves=400,
        )
        assert res["ok"], f"Shared d2 {key} failed!"
        spec = {
            "key": key, "lpre": lpre, "kind": "d2",
            "g_half": gH, "has_bump": False, "lm": lm,
            "cB": str(cB_max), "cA": "0", "cBb": str(cBb_min),
            "lo": [str(x) for x in ulo], "hi": [str(x) for x in uhi],
            "members": mems,
            "cert_count": res["cert_count"], "mirror_count": res["mirror_count"],
        }
        (certs_dir / f"shared_{key}.json").write_text(json.dumps({"spec": spec, "res": res}))
        shared_specs.append(spec)
        for d in mems:
            d2_ref_of[d] = key
        print(f"  [SharedD2] {key:7s} cert={res['cert_count']:3d} mems={mems}")

    # 3. Solve all 49 active debts
    active_debts = list(scout.keys())
    debt_plans: list[dict] = []
    for d in active_debts:
        info = debts[d]
        lm = lm_mask_of(info["root_lo"], info["root_hi"])
        p = scout[d]
        weapon = "W7_6D" if d == "n2_i3" else p["weapon"]
        cw = F("2.28") if d == "n2_i3" else F(p["cw"])
        pin_y4 = weapon in ("Y4W7", "Y4Y1W7")
        pin_y1 = weapon == "Y4Y1W7"
        full_wing = weapon == "FULL"
        d4_ref = d4_ref_of.get(d)
        d2_ref = d2_ref_of.get(d)

        face_lo, face_hi = list(info["root_lo"]), list(info["root_hi"])
        if pin_y4:
            face_lo, face_hi = pin_lo(face_lo, face_hi, 3)
        if pin_y1:
            face_lo, face_hi = pin_lo(face_lo, face_hi, 0)

        # Optional own d1 (only for Y4Y1W7: n2_i15, n2_i39)
        own_d1 = None
        if pin_y1:
            lo5, hi5 = pin_lo(info["root_lo"], info["root_hi"], 3)
            dag_d1 = eng.compile_dag(mk_ox_deriv_nodes_exact("d1", info["g_half"], info["has_bump"], lm, info["cB"], info["cA"], info["cBb"]))
            own_d1 = solve_tree(
                eng,
                lambda a, b, dg=dag_d1: (lambda r: (r[0], 0, r[1], r[2]))(eng.eval_box(dg, a, b, True)),
                lo5, hi5, use_v4=True, max_leaves=200,
            )
            assert own_d1["ok"], f"Own d1 failed on {d}"

        # Optional own d2 (singleton d2 debts)
        own_d2 = None
        if d2_ref is None:
            d2_lo, d2_hi = (list(face_lo), list(face_hi)) if full_wing else wing_slab_d2(face_lo, face_hi, cw)
            dag_d2 = eng.compile_dag(mk_ox_deriv_nodes_exact("d2", info["g_half"], info["has_bump"], lm, info["cB"], info["cA"], info["cBb"]))
            own_d2 = solve_tree(
                eng,
                lambda a, b, dg=dag_d2: (lambda r: (r[0], 0, r[1], r[2]))(eng.eval_box(dg, a, b, True)),
                d2_lo, d2_hi, use_v4=False, max_leaves=400,
            )
            assert own_d2["ok"], f"Own d2 failed on {d}"

        # Face orbit(s)
        ev_f = make_f_eval(eng, info, lm)
        orbits_res = []
        tot_face_cert = 0
        tot_face_mir = 0
        orbit_list = [WING_ORBITS[0]] if full_wing else WING_ORBITS
        for oname, m1, m2, m4, m5 in orbit_list:
            olo, ohi = wing_orbit_box(face_lo, face_hi, cw, m1, m2, m4, m5)
            r = solve_tree(eng, ev_f, olo, ohi, use_v4=True, max_leaves=600)
            assert r["ok"], f"{d} orbit {oname} failed!"
            r["oname"] = oname
            r["mask"] = [m1, m2, m4, m5]
            orbits_res.append(r)
            tot_face_cert += r["cert_count"]
            tot_face_mir += r["mirror_count"]

        dx4_kind = "gt"
        if d == "n4_i4":
            dx4_kind = "n4i4"
        elif d == "n2_i3":
            dx4_kind = "n2i3"

        dplan = {
            "debt": d, "weapon": weapon, "cut": str(cw),
            "pin_y4": pin_y4, "pin_y1": pin_y1, "full_wing": full_wing,
            "d4_ref": d4_ref, "d2_ref": d2_ref, "dx4_kind": dx4_kind,
            "own_d1_leaves": own_d1["cert_count"] if own_d1 else 0,
            "own_d2_leaves": own_d2["cert_count"] if own_d2 else 0,
            "face_cert": tot_face_cert, "face_mir": tot_face_mir,
        }
        (certs_dir / f"debt_{d}.json").write_text(json.dumps({
            "plan": dplan, "own_d1": own_d1, "own_d2": own_d2, "orbits": orbits_res,
        }))
        debt_plans.append(dplan)
        print(f"  [DEBT] {d:7s} {weapon:6s} d4={str(d4_ref):5s} d2={str(d2_ref or own_d2['cert_count']):5s} "
              f"d1={dplan['own_d1_leaves']:2d} face={tot_face_cert:3d} (+{tot_face_mir:2d} mir)")

    index = {"shared": shared_specs, "active": debt_plans, "l0": L0_PAIRS}
    (certs_dir / "waveA_index.json").write_text(json.dumps(index, indent=2))
    return index


def emit_shared_deriv_from_certs(out_src: Path, certs_dir: Path, shared_specs: list[dict]) -> dict:
    pkg = f"{PKG_PREFIX}.SharedDeriv"
    out_dir = out_src / "SharedDeriv"
    out_dir.mkdir(parents=True, exist_ok=True)

    loaded = {}
    for sp in shared_specs:
        loaded[sp["key"]] = load_cert_json(certs_dir, f"shared_{sp['key']}.json")

    in_sha = sha256_str(json.dumps({k: loaded[k]["res"]["cert_leaves"] for k in sorted(loaded)}, sort_keys=True))
    hdr = emit.make_header(GENERATOR_ID, in_sha, note="Zero-Mathlib shared Euclidean-Schläfli d4Lm & d2 certs for Wave A (54 Ox debts)")

    # 1. SharedDeriv/Cfg.lean (ZERO-MATHLIB)
    cfg_lines = [
        hdr.rstrip("\n"),
        f"/- {pkg}.Cfg — Zero-Mathlib shared derivative configurations and boxes for Wave A. -/",
        f"import {PKG_PREFIX}.ExtCore",
        "",
        f"namespace {pkg}",
        "",
        f"open {ENGINE_MOD}",
        f"open {PKG_PREFIX}",
        "",
        "set_option autoImplicit false",
        "",
    ]
    for sp in shared_specs:
        key = sp["key"]
        lo = [F(x) for x in sp["lo"]]
        hi = [F(x) for x in sp["hi"]]
        cfg_lines.append(f"noncomputable def cfg_{key} : OxDebtCfg :=")
        cfg_lines.append(f"  {cfg_lit(sp['g_half'], sp['has_bump'], sp['lm'], F(sp['cB']), F(sp['cA']), F(sp['cBb']), F(0))}")
        cfg_lines.append(f"noncomputable def box_{key} : CBox6 :=")
        cfg_lines.append(f"  {box_lit(lo, hi)}")
        cfg_lines.append("")
    cfg_lines.append(f"end {pkg}\n")
    emit.write_lean_file(out_dir / "Cfg.lean", "\n".join(cfg_lines), forbid_heavy_imports=True)

    # 2. Zero-Mathlib shards (<= 45 leaves/shard, batches of <= 5)
    all_shard_mods: list[str] = []
    per_key_shards: dict[str, list[str]] = {}
    for sp in shared_specs:
        key = sp["key"]
        lpre = sp["lpre"]
        kind = sp["kind"]
        leaves = loaded[key]["res"]["cert_leaves"]
        ssize = 45
        n_sh = (len(leaves) + ssize - 1) // ssize
        snames = []
        for si in range(n_sh):
            sname = lpre if n_sh == 1 else f"{lpre}_{si:02d}"
            snames.append(sname)
            all_shard_mods.append(sname)
            chunk = leaves[si * ssize : (si + 1) * ssize]
            batches = [chunk[i : i + 5] for i in range(0, len(chunk), 5)]
            chk_expr = (
                f"checkD4LmBatch cfg_{key} box_{key}"
                if kind == "d4Lm"
                else f"checkDerivBatch .d2 cfg_{key} box_{key}"
            )
            lines = [
                hdr.rstrip("\n"),
                f"/- {pkg}.{sname} — Zero-Mathlib shared `{kind}` shard ({len(chunk)} cert leaves). -/",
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
                lines.append(f"theorem ok{bi} : {chk_expr} b{bi} = true := by decide +kernel")
                lines.append("")
            blist = ", ".join(f"b{bi}" for bi in range(len(batches)))
            lines.append(f"noncomputable def batches : List (List CompactLeaf) := [{blist}]")
            lines.append("")
            lines.append(f"theorem shard_ok : ∀ b ∈ batches, {chk_expr} b = true := by")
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
        f"/- {pkg}.Main — Reusable Wave A shared `d4Lm` (3 clusters) & `d2` (11 clusters) positivity theorems. -/",
        f"import {PKG_PREFIX}.ExtBridge",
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
    ]
    for sp in shared_specs:
        key = sp["key"]
        kind = sp["kind"]
        snames = per_key_shards[key]
        bcat = " ++ ".join(f"{pkg}.{s}.batches" for s in snames)
        tree_expr = render_tree(loaded[key]["res"]["tree"])
        chk_expr = f"checkD4LmBatch cfg_{key} box_{key}" if kind == "d4Lm" else f"checkDerivBatch .d2 cfg_{key} box_{key}"
        main_lines.append(f"noncomputable def batches_{key} : List (List CompactLeaf) := {bcat}")
        main_lines.append(f"noncomputable def tree_{key} : CompactTree :=")
        main_lines.append(f"  {tree_expr}")
        main_lines.append(f"theorem hrootB_{key} : checkDerivRootB cfg_{key} box_{key} = true := by decide +kernel")
        if kind == "d4Lm":
            main_lines.append(f"theorem htree_{key} : checkCompactTree ((batches_{key}.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) box_{key} tree_{key} = true := by decide +kernel")
        else:
            main_lines.append(f"theorem htree_{key} : checkPlainTree ((batches_{key}.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) box_{key} tree_{key} = true := by decide +kernel")
        main_lines.append(f"theorem hbatches_{key} : ∀ b ∈ batches_{key}, {chk_expr} b = true := by")
        if len(snames) == 1:
            main_lines.append(f"  exact {pkg}.{snames[0]}.shard_ok")
        else:
            main_lines.append("  intro b hb")
            main_lines.append(f"  simp only [batches_{key}, List.mem_append] at hb")
            main_lines.append(f"  rcases hb with {rcases_append_chain(len(snames))}")
            for i, s in enumerate(snames):
                main_lines.append(f"  · exact {pkg}.{s}.shard_ok b h{i}")
        if kind == "d4Lm":
            main_lines.append(f"theorem {key}_pos : ∀ x, (tBox box_{key}).mem x → 0 < oxDerivTargetD4Lm cfg_{key} x :=")
            main_lines.append(f"  oxDerivD4Lm_pos_of_compact cfg_{key} box_{key} ⟨rfl, rfl, rfl⟩ batches_{key} tree_{key} hrootB_{key} hbatches_{key} htree_{key}")
        else:
            main_lines.append(f"theorem hsub_{key} : boxSubB box_{key} wideBoxA_gt = true := by decide +kernel")
            main_lines.append(f"theorem {key}_pos : ∀ x, (tBox box_{key}).mem x → 0 < oxDerivTarget .d2 cfg_{key} x :=")
            main_lines.append(f"  oxDeriv2_pos_of_compact cfg_{key} box_{key} (dXPartY4_pos_of_sub_gt hsub_{key}) batches_{key} tree_{key} hrootB_{key} hbatches_{key} htree_{key}")
        main_lines.append("")

    main_lines.append(f"end {pkg}.Main\n")
    emit.write_lean_file(out_dir / "Main.lean", "\n".join(main_lines), forbid_heavy_imports=False)
    return {"shards": all_shard_mods}


def emit_active_debt_from_cert(out_src: Path, certs_dir: Path, d: str, info: dict) -> dict:
    data = load_cert_json(certs_dir, f"debt_{d}.json")
    plan = data["plan"]
    own_d1 = data["own_d1"]
    own_d2 = data["own_d2"]
    orbits_res = data["orbits"]

    cut = F(plan["cut"])
    pin_y4 = plan["pin_y4"]
    pin_y1 = plan["pin_y1"]
    full_wing = plan["full_wing"]
    d4_ref = plan["d4_ref"]
    d2_ref = plan["d2_ref"]
    dx4_kind = plan["dx4_kind"]
    lm = lm_mask_of(info["root_lo"], info["root_hi"])

    mod_leaf = f"Ox{d}"
    pkg = f"{PKG_PREFIX}.{mod_leaf}"
    out_dir = out_src / mod_leaf
    out_dir.mkdir(parents=True, exist_ok=True)

    sha_payload = {
        "orbits": [r["cert_leaves"] for r in orbits_res],
        "own_d1": own_d1["cert_leaves"] if own_d1 else [],
        "own_d2": own_d2["cert_leaves"] if own_d2 else [],
        "stmt": info["stmt"],
    }
    in_sha = sha256_str(json.dumps(sha_payload, sort_keys=True))
    hdr = emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib Wave A compact package for nliOx3q1h_{d}")

    # 1. Cfg.lean (ZERO-MATHLIB)
    face_expr = "rootBox"
    if pin_y4:
        face_expr = f"pinLoBox ({face_expr}) 3"
    if pin_y1:
        face_expr = f"pinLoBox ({face_expr}) 0"

    cfg_lines = [
        hdr.rstrip("\n"),
        f"/- {pkg}.Cfg — Zero-Mathlib config, face/orbit/deriv boxes for `nliOx3q1h_{d}`. -/",
        f"import {PKG_PREFIX}.ExtCore",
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
    ]
    if pin_y1:
        cfg_lines.append("noncomputable def box5d : CBox6 := pinLoBox rootBox 3")
        cfg_lines.append("")
    if full_wing:
        cfg_lines.append("noncomputable def orb_0R : CBox6 := pinAllWingsBox faceBox")
        if own_d2 is not None:
            cfg_lines.append("noncomputable def d2Box : CBox6 := faceBox")
    else:
        cfg_lines.append(f"noncomputable def wingCut : OxI.QR := {qr_lit(cut)}")
        for oname, m1, m2, m4, m5 in WING_ORBITS:
            cfg_lines.append(f"noncomputable def orb_{oname} : CBox6 := wingOrbitBox faceBox wingCut {bool_str(m1)} {bool_str(m2)} {bool_str(m4)} {bool_str(m5)}")
        if own_d2 is not None:
            cfg_lines.append("noncomputable def d2Box : CBox6 := wingSlabD2Box faceBox wingCut")
    cfg_lines.append("")
    cfg_lines.append(f"end {pkg}\n")
    emit.write_lean_file(out_dir / "Cfg.lean", "\n".join(cfg_lines), forbid_heavy_imports=True)

    # 2. Pack ALL zero-Mathlib batches (own_d1 + own_d2 + face orbits) into shards (<= 48 leaves/shard)!
    # Item tuple: (kind, tag, bi, leaf_list) where kind in {"d1", "d2", "face"}
    all_batches: list[tuple[str, str, int, list[dict]]] = []
    if own_d1 is not None:
        lvs = own_d1["cert_leaves"]
        for bi, start in enumerate(range(0, len(lvs), 5)):
            all_batches.append(("d1", "d1", bi, lvs[start : start + 5]))
    if own_d2 is not None:
        lvs = own_d2["cert_leaves"]
        for bi, start in enumerate(range(0, len(lvs), 5)):
            all_batches.append(("d2", "d2", bi, lvs[start : start + 5]))
    for r in orbits_res:
        oname = r["oname"]
        lvs = r["cert_leaves"]
        for bi, start in enumerate(range(0, len(lvs), 5)):
            all_batches.append(("face", oname, bi, lvs[start : start + 5]))

    shards: list[list[tuple[str, str, int, list[dict]]]] = []
    cur_sh: list[tuple[str, str, int, list[dict]]] = []
    cur_cnt = 0
    for item in all_batches:
        sz = len(item[3])
        if cur_sh and cur_cnt + sz > 45:
            shards.append(cur_sh)
            cur_sh = []
            cur_cnt = 0
        cur_sh.append(item)
        cur_cnt += sz
    if cur_sh:
        shards.append(cur_sh)

    shard_names: list[str] = []
    d1_refs: list[tuple[str, str, str]] = []
    d2_refs: list[tuple[str, str, str]] = []
    orbit_refs: dict[str, list[tuple[str, str, str]]] = {r["oname"]: [] for r in orbits_res}

    for si, sh_items in enumerate(shards):
        sname = f"Shard{si:02d}"
        shard_names.append(sname)
        n_lvs = sum(len(x[3]) for x in sh_items)
        lines = [
            hdr.rstrip("\n"),
            f"/- {pkg}.{sname} — Zero-Mathlib Wave A leaf shard ({n_lvs} cert leaves). -/",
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
        for kind, tag, bi, lvs in sh_items:
            bname = f"b_{tag}_{bi}"
            okname = f"ok_{tag}_{bi}"
            if kind == "d1":
                d1_refs.append((sname, bname, okname))
                chk = f"checkDerivBatch .d1 cfg box5d {bname} = true"
            elif kind == "d2":
                d2_refs.append((sname, bname, okname))
                chk = f"checkDerivBatch .d2 cfg d2Box {bname} = true"
            else:
                orbit_refs[tag].append((sname, bname, okname))
                chk = f"checkLeafBatch cfg orb_{tag} {bname} = true"
            lines.append(f"noncomputable def {bname} : List CompactLeaf := [")
            lines.append(",\n".join(leaf_lit(lf) for lf in lvs))
            lines.append("]")
            lines.append(f"theorem {okname} : {chk} := by decide +kernel")
            lines.append("")
        lines.append(f"end {pkg}.{sname}\n")
        emit.write_lean_file(out_dir / f"{sname}.lean", "\n".join(lines), forbid_heavy_imports=True)

    # 3. Main.lean
    needs_shared = (d4_ref is not None) or (d2_ref is not None)
    sh_imports = "\n".join(f"import {pkg}.{s}" for s in shard_names)
    shared_imp = f"import {PKG_PREFIX}.SharedDeriv.Main\n" if needs_shared else ""
    shared_open = f"open {PKG_PREFIX}.SharedDeriv\nopen {PKG_PREFIX}.SharedDeriv.Main\n" if needs_shared else ""

    main_lines = [
        hdr.rstrip("\n"),
        f"/- {pkg}.Main — Compact Wave A proof of `nliOx3q1h_{d}` (weapon={plan['weapon']}). -/",
        f"import {PKG_PREFIX}.ExtBridge",
        shared_imp.rstrip("\n"),
        f"import {pkg}.Cfg",
        sh_imports,
        "import Kepler.Nli.Banks.Rest.NliBanks17",
        "",
        f"namespace {pkg}.Main",
        "",
        f"open {ENGINE_MOD}",
        f"open {PKG_PREFIX}",
        shared_open.rstrip("\n"),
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
    main_lines = [ln for ln in main_lines if ln != "" or True]

    def emit_batch_mem_proof(refs: list[tuple[str, str, str]], bvar: str, target_chk: str) -> list[str]:
        out = [
            f"theorem hbatches_{bvar} : ∀ b ∈ batches_{bvar}, {target_chk} b = true := by",
            "  intro b hb",
            f"  simp only [batches_{bvar}, List.mem_cons, List.not_mem_nil, or_false] at hb",
        ]
        if len(refs) == 1:
            sn, _, okn = refs[0]
            out.append(f"  subst hb; exact {pkg}.{sn}.{okn}")
        else:
            rc = " | ".join("rfl" for _ in refs)
            out.append(f"  rcases hb with {rc}")
            for sn, _, okn in refs:
                out.append(f"  · exact {pkg}.{sn}.{okn}")
        return out

    # Emit face orbit proofs (1 orbit if FULL, 7 orbits otherwise)
    for r in orbits_res:
        oname = r["oname"]
        refs = orbit_refs[oname]
        blist = ", ".join(f"{pkg}.{sn}.{bn}" for sn, bn, _ in refs)
        main_lines.append(f"noncomputable def batches_{oname} : List (List CompactLeaf) := [{blist}]")
        main_lines.append(f"noncomputable def tree_{oname} : CompactTree :=")
        main_lines.append(f"  {render_tree(r['tree'])}")
        main_lines.append(f"theorem hrootB_{oname} : checkOxRootB cfg orb_{oname} = true := by decide +kernel")
        main_lines.append(f"theorem htree_{oname} : checkCompactTree ((batches_{oname}.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) orb_{oname} tree_{oname} = true := by decide +kernel")
        main_lines.extend(emit_batch_mem_proof(refs, oname, f"checkLeafBatch cfg orb_{oname}"))
        main_lines.append(f"theorem pos_{oname} : ∀ x, (tBox orb_{oname}).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append(f"  oxDebt_pos_of_compact cfg orb_{oname} batches_{oname} tree_{oname} hrootB_{oname} hbatches_{oname} htree_{oname}")
        main_lines.append("")

    # Emit hd2_face (either shared d2 via oxDeriv2_mono_B_Bb OR own d2 via oxDeriv2_pos_of_compact)
    main_lines.append("theorem hfaceRootB : checkDerivRootB cfg faceBox = true := by decide +kernel")
    d2_box_expr = "faceBox" if full_wing else "(wingSlabD2Box faceBox wingCut)"
    if d2_ref is not None:
        main_lines.append(f"theorem hsub_d2 : boxSubB {d2_box_expr} box_{d2_ref} = true := by decide +kernel")
        main_lines.append(f"theorem hsub_d2_wide : boxSubB {d2_box_expr} wideBoxA_gt = true := by decide +kernel")
        if not full_wing:
            main_lines.append(f"theorem hsub_d2_face : boxSubB {d2_box_expr} faceBox = true := by decide +kernel")
        main_lines.append(f"theorem hd2_face : ∀ x, (tBox {d2_box_expr}).mem x → 0 < oxDerivTarget .d2 cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append(f"  have href := {d2_ref}_pos x (boxSubB_mem hsub_d2 hx)")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg faceBox hfaceRootB")
        if full_wing:
            main_lines.append("  have hxf : (tBox faceBox).mem x := hx")
        else:
            main_lines.append("  have hxf : (tBox faceBox).mem x := boxSubB_mem hsub_d2_face hx")
        main_lines.append("  have hD : 0 < deltaXY x := by unfold deltaXY; linarith [hrc.delta_ge50 x hxf]")
        main_lines.append(f"  exact oxDeriv2_mono_B_Bb (cfgRef := cfg_{d2_ref}) (cfg := cfg) rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_{d2_ref}, qrToQ, tQR, QR.toQ]) (by norm_num [cfg, cfg_{d2_ref}, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hxf 0) (hrc.coord_pos x hxf 1) (upsX105_pos_of_sub_gt hsub_d2_wide x hx) (dXPartY2_pos_of_sub_gt hsub_d2_wide x hx) hD href")
    else:
        assert own_d2 is not None
        blist = ", ".join(f"{pkg}.{sn}.{bn}" for sn, bn, _ in d2_refs)
        wide_box, wide_thm = {
            "gt": ("wideBoxA_gt", "dXPartY4_pos_of_sub_gt"),
            "n4i4": ("wideBoxA_n4i4", "dXPartY4_pos_of_sub_n4i4"),
            "n2i3": ("wideBoxA_n2i3", "dXPartY4_pos_of_sub_n2i3"),
        }[dx4_kind]
        main_lines.append(f"noncomputable def batches_d2 : List (List CompactLeaf) := [{blist}]")
        main_lines.append("noncomputable def tree_d2 : CompactTree :=")
        main_lines.append(f"  {render_tree(own_d2['tree'])}")
        main_lines.append("theorem hrootB_d2 : checkDerivRootB cfg d2Box = true := by decide +kernel")
        main_lines.append("theorem htree_d2 : checkPlainTree ((batches_d2.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) d2Box tree_d2 = true := by decide +kernel")
        main_lines.extend(emit_batch_mem_proof(d2_refs, "d2", "checkDerivBatch .d2 cfg d2Box"))
        main_lines.append(f"theorem hsub_d2_wide : boxSubB d2Box {wide_box} = true := by decide +kernel")
        main_lines.append(f"theorem hd2_face : ∀ x, (tBox {d2_box_expr}).mem x → 0 < oxDerivTarget .d2 cfg x :=")
        main_lines.append(f"  oxDeriv2_pos_of_compact cfg d2Box ({wide_thm} hsub_d2_wide) batches_d2 tree_d2 hrootB_d2 hbatches_d2 htree_d2")
    main_lines.append("")

    # Combine wing reduction -> pos_face
    if full_wing:
        main_lines.append("theorem pos_face : ∀ x, (tBox faceBox).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_wing_pin_all4 cfg faceBox")
        main_lines.append("    (derivRootCond_of_checkDerivRootB cfg faceBox hfaceRootB)")
        main_lines.append("    rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩")
        main_lines.append("    (by unfold h0; norm_num [faceBox, rootBox, vec6, qrToQ, tQR, QR.toQ])")
        main_lines.append("    hd2_face pos_0R")
    else:
        main_lines.append("theorem pos_face : ∀ x, (tBox faceBox).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_wing_slab_7orbits cfg faceBox wingCut")
        main_lines.append("    (derivRootCond_of_checkDerivRootB cfg faceBox hfaceRootB)")
        main_lines.append("    rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩")
        main_lines.append("    (by unfold h0; norm_num [wingCut, qrToQ, tQR, QR.toQ])")
        main_lines.append("    hd2_face pos_0R pos_1R pos_2a pos_2b pos_2c pos_3R pos_4R")
    main_lines.append("")

    # Lift from faceBox -> rootBox
    if not pin_y4 and not pin_y1:
        main_lines.append("theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x := pos_face")
    elif pin_y4 and not pin_y1:
        assert d4_ref is not None
        main_lines.append("theorem hrootB : checkDerivRootB cfg rootBox = true := by decide +kernel")
        main_lines.append(f"theorem hsub_d4 : boxSubB rootBox box_{d4_ref} = true := by decide +kernel")
        main_lines.append("theorem hd4_root : ∀ x, (tBox rootBox).mem x → 0 < oxDerivTargetD4Lm cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg rootBox hrootB")
        main_lines.append(f"  have href := {d4_ref}_pos x (boxSubB_mem hsub_d4 hx)")
        main_lines.append(f"  exact oxDerivD4Lm_mono_B (cfg1 := cfg_{d4_ref}) (cfg2 := cfg) rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_{d4_ref}, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hx 0) (hrc.coord_pos x hx 3) href")
        main_lines.append("")
        main_lines.append("theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_pin_y4_lm cfg rootBox (derivRootCond_of_checkDerivRootB cfg rootBox hrootB) rfl rfl hd4_root pos_face")
    elif pin_y4 and pin_y1:
        assert d4_ref is not None and own_d1 is not None
        blist1 = ", ".join(f"{pkg}.{sn}.{bn}" for sn, bn, _ in d1_refs)
        main_lines.append(f"noncomputable def batches_d1 : List (List CompactLeaf) := [{blist1}]")
        main_lines.append("noncomputable def tree_d1 : CompactTree :=")
        main_lines.append(f"  {render_tree(own_d1['tree'])}")
        main_lines.append("theorem h5dRootB : checkDerivRootB cfg box5d = true := by decide +kernel")
        main_lines.append("theorem htree_d1 : checkCompactTree ((batches_d1.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) box5d tree_d1 = true := by decide +kernel")
        main_lines.extend(emit_batch_mem_proof(d1_refs, "d1", "checkDerivBatch .d1 cfg box5d"))
        main_lines.append("theorem hd1_5d : ∀ x, (tBox box5d).mem x → 0 < oxDerivTarget .d1 cfg x :=")
        main_lines.append("  oxDerivV4_pos_of_compact .d1 (Or.inr (Or.inr rfl)) cfg box5d ⟨rfl, rfl, rfl⟩ batches_d1 tree_d1 h5dRootB hbatches_d1 htree_d1")
        main_lines.append("theorem pos_5d : ∀ x, (tBox box5d).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_pin_y1 cfg box5d (derivRootCond_of_checkDerivRootB cfg box5d h5dRootB) rfl hd1_5d pos_face")
        main_lines.append("")
        main_lines.append("theorem hrootB : checkDerivRootB cfg rootBox = true := by decide +kernel")
        main_lines.append(f"theorem hsub_d4 : boxSubB rootBox box_{d4_ref} = true := by decide +kernel")
        main_lines.append("theorem hd4_root : ∀ x, (tBox rootBox).mem x → 0 < oxDerivTargetD4Lm cfg x := by")
        main_lines.append("  intro x hx")
        main_lines.append("  have hrc := derivRootCond_of_checkDerivRootB cfg rootBox hrootB")
        main_lines.append(f"  have href := {d4_ref}_pos x (boxSubB_mem hsub_d4 hx)")
        main_lines.append(f"  exact oxDerivD4Lm_mono_B (cfg1 := cfg_{d4_ref}) (cfg2 := cfg) rfl (by funext i; fin_cases i <;> rfl) (by norm_num [cfg, cfg_{d4_ref}, qrToQ, tQR, QR.toQ]) (hrc.coord_pos x hx 0) (hrc.coord_pos x hx 3) href")
        main_lines.append("")
        main_lines.append("theorem covers_root : ∀ x, (tBox rootBox).mem x → 0 < oxGenFCfg cfg x :=")
        main_lines.append("  oxDebt_pin_y4_lm cfg rootBox (derivRootCond_of_checkDerivRootB cfg rootBox hrootB) rfl rfl hd4_root pos_5d")

    main_lines.extend([
        "",
        f"/-- **`nliOx3q1h_{d}`** (`Nli.lean`), statement verbatim. -/",
        f"theorem nliOx3q1h_{d}_proof : {info['stmt']} := by",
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
    return {"debt": d, "shards": shard_names}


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
  linarith [hc, hp, hmn.1, hmn.2, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h, hdom]

end {pkg}.Main
"""
    )
    emit.write_lean_file(out_dir / "Main.lean", src, forbid_heavy_imports=False)
    return {"debt": debt, "shards": []}


def emit_close_waveA(out_src: Path, all54: list[str], certs_dir: Path) -> None:
    in_sha = sha256_str(",".join(all54))
    hdr = emit.make_header(GENERATOR_ID, in_sha, note="Unified Wave A entry module exporting all 54 nliOx3q1h_* proofs")
    imps = "\n".join(f"import {PKG_PREFIX}.Ox{d}.Main" for d in all54)
    aliases = "\n".join(
        f"abbrev nliOx3q1h_{d}_proof := {PKG_PREFIX}.Ox{d}.Main.nliOx3q1h_{d}_proof"
        for d in all54
    )
    src = (
        hdr
        + f"""/- {PKG_PREFIX}.CloseWaveA — Single unified entry exporting all 54 Wave A Ox proofs (49 active + 5 L0). -/
{imps}

namespace {PKG_PREFIX}

{aliases}

end {PKG_PREFIX}
"""
    )
    emit.write_lean_file(out_src / "CloseWaveA.lean", src, forbid_heavy_imports=False)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--solve", action="store_true", help="Solve certs from scratch using libpbhr_y4.dylib")
    ap.add_argument("--work-dir", type=Path, default=None)
    ap.add_argument("--out-src", type=Path, default=REPO_ROOT / "lean/Kepler/Nli/OxCompact/WaveA")
    ap.add_argument("--certs-dir", type=Path, default=HERE / "certs_waveA.tar.gz")
    ap.add_argument("--manifest", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    # Parse all 54 debts from Nli.lean
    if args.solve:
        assert args.work_dir is not None, "--work-dir required with --solve"
        scout = json.loads((args.work_dir / "scout_per_debt.json").read_text())
        active_names = list(scout.keys())
    else:
        idx_tmp = load_cert_json(args.certs_dir, "waveA_index.json")
        active_names = [p["debt"] for p in idx_tmp["active"]]
    all54_names = active_names + [tgt for tgt, _ in L0_PAIRS]
    debts = {d: parse_ox_debt_from_nli(NLI_PATH, d) for d in all54_names}

    if args.solve:
        print("=== 1. Solving all Wave A SharedDeriv + 49 active certs ===")
        index = solve_all_certs(args.work_dir, args.certs_dir, debts)
    else:
        index = load_cert_json(args.certs_dir, "waveA_index.json")

    print("\n=== 2. Emitting WaveA.SharedDeriv ===")
    sd_out = emit_shared_deriv_from_certs(args.out_src, args.certs_dir, index["shared"])

    print("=== 3. Emitting 49 active + 5 L0 WaveA.Ox* packages ===")
    debt_shards = {}
    for p in index["active"]:
        d = p["debt"]
        res = emit_active_debt_from_cert(args.out_src, args.certs_dir, d, debts[d])
        debt_shards[d] = res["shards"]
    for tgt, src in L0_PAIRS:
        res = emit_l0_dom_debt(args.out_src, tgt, src, debts[tgt])
        debt_shards[tgt] = []

    print("=== 4. Emitting WaveA.CloseWaveA ===")
    emit_close_waveA(args.out_src, all54_names, args.certs_dir)

    if args.work_dir is not None:
        args.work_dir.mkdir(parents=True, exist_ok=True)
        wiring_lines = ["declaration\tshort\ttarget_proof\timport_mod"]
        for d in all54_names:
            wiring_lines.append(f"nliOx3q1h_{d}\t{d}\t{PKG_PREFIX}.nliOx3q1h_{d}_proof\t{PKG_PREFIX}.CloseWaveA")
        (args.work_dir / "nli_wiring.tsv").write_text("\n".join(wiring_lines) + "\n", encoding="utf-8")

        compile_plan = {
            "shared_deriv_shards": sd_out["shards"],
            "debts_order": all54_names,
            "debt_shards": debt_shards,
        }
        (args.work_dir / "compile_plan.json").write_text(json.dumps(compile_plan, indent=2))

    lean_files = sorted(args.out_src.rglob("*.lean"))
    tot_lines = sum(sum(1 for _ in lf.open(encoding="utf-8")) for lf in lean_files)
    if args.manifest is not None:
        manifest_lines = []
        for lf in lean_files:
            rel = Path("lean/Kepler/Nli/OxCompact/WaveA") / lf.relative_to(args.out_src)
            h = hashlib.sha256(lf.read_bytes()).hexdigest()
            manifest_lines.append(f"{h}  {rel.as_posix()}")
        args.manifest.write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")

    sd_leaves = sum(sp["cert_count"] for sp in index["shared"])
    d1_leaves = sum(p["own_d1_leaves"] for p in index["active"])
    d2_leaves = sum(p["own_d2_leaves"] for p in index["active"])
    f_leaves = sum(p["face_cert"] for p in index["active"])
    grand = sd_leaves + d1_leaves + d2_leaves + f_leaves
    print(f"\n=== WAVE A EMISSION SUMMARY ({time.time() - t0:.1f}s) ===")
    print(f"  Total .lean files in WaveA/: {len(lean_files)} ({tot_lines} lines)")
    print(f"  SharedDeriv cert leaves:     {sd_leaves:4d} ({len(sd_out['shards'])} zero-Mathlib shards)")
    print(f"  Own d1 / own d2 / face:      {d1_leaves} / {d2_leaves} / {f_leaves}")
    print(f"  GRAND TOTAL cert leaves:     {grand:4d} ({sum(len(v) for v in debt_shards.values())} debt shards)")
    if args.manifest is not None:
        print(f"  Manifest written:            {args.manifest} ({len(lean_files)} entries)")


if __name__ == "__main__":
    main()
