#!/usr/bin/env python3
"""Zero-Mathlib L2+ Compact LP Certificate Emitter for Phase 2 Tier 1 Diet:
  - Wave D2: `IV_OMKYNLT_3336871894` (28 L dirty_deriv)
  - Wave D3: `T11_6762190381` (173 L), `T11_2468307358` (465 L), `T11_7881254908` (44 L)
  - Wave D4: `LP_1611600345x` (686 L), `LP_3296257235` (1706 L), `LP_5429228381` (991 L),
             `LP_8519146937` (194 L), `LP_4652969746_1` (88 L), `LP_4652969746_2` (85 L)

Reuses `codegen/nli_lp_compact/emit_lp_l2plus.py`'s exact sharding (`<= 250` evals/shard) and
micro-batching (`<= 8` evals/batch) with materialized `CBox6` boxes (< 600 MB peak RSS per shard).
Every emitted shard passes `forbid_heavy_imports=True` and uses `by decide +kernel`.
"""
from __future__ import annotations

import json
import os
import sys
from fractions import Fraction as F
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
WORK_ROOT = Path(os.environ.get("TIER1_DIET_WORK_ROOT", str(REPO_ROOT)))
OUT_SRC = WORK_ROOT / "lean/Kepler/Nli/Certs/Tier1Diet"

sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "codegen/nli_lp_compact"))

from codegen.lib import emit  # noqa: E402
import emit_lp_l2plus as elp  # noqa: E402

GENERATOR_ID = "codegen/nli_tier1_diet/emit_lp_l2plus_diet.py"
PKG_ROOT = "Kepler.Nli.Tier1Diet"
TWO_H0 = F(252, 100)
SQRT8_LO = F(2828427124, 10**9)


def box_of(lo, hi):
    return [(F(a), F(b)) for a, b in zip(lo, hi)]


def emit_stage_sharded(
    out_dir: Path,
    ns_prefix: str,
    stage_tag: str,
    in_sha: str,
    dag_decls: list[str],
    dags_name: str,
    box: list[tuple[F, F]],
    sym_pairs: list[tuple[int, int]],
    tree: dict,
    extra_imports: list[str] | None = None,
    extra_opens: list[str] | None = None,
    max_evals: int = 260,
    max_batch_evals: int = 8,
    use_flat56: bool = True,
    use_ext: bool = False,
    note_tag: str = "FlatJet56",
) -> list[str]:
    """Emit 1 or more zero-Mathlib shards + aggregator (if >1 shard) for a single L2+ stage."""
    out_dir.mkdir(parents=True, exist_ok=True)
    cur_max = max_evals
    while True:
        dispatch, shards = elp.split_tree_into_shards(box, sym_pairs, tree, cur_max)
        oversized = False
        rendered: list[tuple[str, str]] = []
        for sh in shards:
            sid = sh["id"]
            mod_leaf = f"{stage_tag}" if len(shards) == 1 else f"{stage_tag}S{sid:02d}"
            body_lines = [
                f"/-! ### Stage `{stage_tag}` shard {sid}/{len(shards)} ({sh['leaves']} leaves, {sh['evals']} evals) -/",
                "",
            ]
            if sid == 0:
                body_lines.extend(dag_decls)
                body_lines.append("")
            pfx = f"{stage_tag}_s{sid}"
            sec = elp.emit_batched_tree_section(
                prefix=pfx,
                dags_expr=dags_name,
                guard_expr="none",
                root_box_name=f"box_{mod_leaf}",
                root_tree_name=f"tree_{mod_leaf}",
                cert_thm_name=f"cert_{mod_leaf}",
                root_box=sh["box"],
                sym_pairs=sh["sym_pairs"],
                tree=sh["tree"],
                max_batch_evals=max_batch_evals,
            )
            if use_ext:
                sec = (
                    sec.replace("checkLpTreeL2Plus_bisect_eq", "checkLpTreeExt_bisect_eq")
                    .replace("checkLpTreeL2Plus_monoPin_eq", "checkLpTreeExt_monoPin_eq")
                    .replace("checkLpTreeL2Plus_concaveSplit_eq", "checkLpTreeExt_concaveSplit_eq")
                    .replace("checkLpTreeL2Plus", "checkLpTreeExt")
                )
            elif use_flat56:
                sec = (
                    sec.replace("checkLpTreeL2Plus_bisect_eq", "checkLpTreeFlat56_bisect_eq")
                    .replace("checkLpTreeL2Plus_monoPin_eq", "checkLpTreeFlat56_monoPin_eq")
                    .replace("checkLpTreeL2Plus_concaveSplit_eq", "checkLpTreeFlat56_concaveSplit_eq")
                    .replace("checkLpTreeL2Plus", "checkLpTreeFlat56")
                )
            body_lines.append(sec)
            extra_open_block = "".join(f"open {o}\n" for o in (extra_opens or []))
            hdr = emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib {note_tag} shard {ns_prefix}.{mod_leaf}")
            core_imp = (
                "Kepler.Nli.Certs.Tier1Diet.AnalyticExtCore" if use_ext
                else ("Kepler.Nli.Engines.FlatJet56.Core" if use_flat56 else "Kepler.Nli.Engines.LpCompact.CoreL2Plus")
            )
            imps = [core_imp] + (extra_imports or []) + ([f"{ns_prefix}.{stage_tag}S00"] if sid > 0 else [])
            flat_open = (
                "open Kepler.Nli.Tier1Diet.AnalyticExt\n" if use_ext
                else ("open Kepler.Nli.Engines.FlatJet56\n" if use_flat56 else "")
            )
            src = (
                hdr
                + "\n".join(f"import {m}" for m in imps)
                + f"\n\nnamespace {ns_prefix}\n\n"
                + "open OxI\n"
                + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
                + "open Kepler.Nli.Engines.LpCompact\n"
                + flat_open
                + extra_open_block
                + "\nset_option autoImplicit false\n"
                + "set_option maxRecDepth 200000\n"
                + "set_option maxHeartbeats 8000000\n\n"
                + "\n".join(body_lines)
                + f"\nend {ns_prefix}\n"
            )
            nlines = src.count("\n") + 1
            if nlines > 1950 and cur_max > 40:
                oversized = True
                break
            rendered.append((mod_leaf, src))
        if not oversized:
            break
        cur_max = max(40, cur_max // 2)

    emitted_mods: list[str] = []
    for mod_leaf, src in rendered:
        emit.write_lean_file(out_dir / f"{mod_leaf}.lean", src, forbid_heavy_imports=True)
        emitted_mods.append(f"{ns_prefix}.{mod_leaf}")

    if len(shards) > 1:
        # Emit zero-Mathlib root aggregator `<stage_tag>.lean` gluing all shards via `checkLpTreeL2Plus_bisect_eq`!
        sp_s = elp.sym_pairs_lit(sym_pairs)
        agg_decls: list[str] = []
        cnt = [0]

        def glue(cur_box: list[tuple[F, F]], dnode: dict, is_root: bool) -> tuple[str, str, str]:
            if dnode["k"] == "shard":
                sid = dnode["id"]
                ml = f"{stage_tag}S{sid:02d}"
                return f"box_{ml}", f"tree_{ml}", f"cert_{ml}"
            dim = dnode["dim"]
            cut = elp.parse_q(dnode["cut"])
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            xL, tL, hL = glue(bL, dnode["l"], False)
            xR, tR, hR = glue(bR, dnode["r"], False)
            idx = cnt[0]; cnt[0] += 1
            xname = f"box_{stage_tag}" if is_root else f"{stage_tag}_gx{idx}"
            tname = f"tree_{stage_tag}" if is_root else f"{stage_tag}_gt{idx}"
            hname = f"cert_{stage_tag}" if is_root else f"{stage_tag}_gh{idx}"
            vis = "" if is_root else "private "
            chk_fn = "checkLpTreeExt" if use_ext else ("checkLpTreeFlat56" if use_flat56 else "checkLpTreeL2Plus")
            agg_decls.append(f"{vis}noncomputable def {xname} : CBox6 := {elp.box_lit(cur_box)}")
            agg_decls.append(f"{vis}noncomputable def {tname} : LpTreeL2Plus := .bisect {dim} {elp.qr_lit(cut)} {tL} {tR}")
            agg_decls.append(
                f"{vis}theorem {hname} : {chk_fn} {dags_name} none {sp_s} {xname} {tname} = true :=\n"
                f"  {chk_fn}_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname

        glue(box, dispatch, True)
        hdr = emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib {note_tag} aggregator {ns_prefix}.{stage_tag} ({len(shards)} shards)")
        core_imp = (
            "Kepler.Nli.Certs.Tier1Diet.AnalyticExtCore" if use_ext
            else ("Kepler.Nli.Engines.FlatJet56.Core" if use_flat56 else "Kepler.Nli.Engines.LpCompact.CoreL2Plus")
        )
        imps = [core_imp] + (extra_imports or []) + emitted_mods
        extra_open_block = "".join(f"open {o}\n" for o in (extra_opens or []))
        flat_open = (
            "open Kepler.Nli.Tier1Diet.AnalyticExt\n" if use_ext
            else ("open Kepler.Nli.Engines.FlatJet56\n" if use_flat56 else "")
        )
        agg_src = (
            hdr
            + "\n".join(f"import {m}" for m in imps)
            + f"\n\nnamespace {ns_prefix}\n\n"
            + "open OxI\n"
            + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
            + "open Kepler.Nli.Engines.LpCompact\n"
            + flat_open
            + extra_open_block
            + "\nset_option autoImplicit false\n"
            + "set_option maxRecDepth 200000\n"
            + "set_option maxHeartbeats 8000000\n\n"
            + "\n".join(agg_decls)
            + f"\n\nend {ns_prefix}\n"
        )
        emit.write_lean_file(out_dir / f"{stage_tag}.lean", agg_src, forbid_heavy_imports=True)
        emitted_mods.append(f"{ns_prefix}.{stage_tag}")

    return emitted_mods


def emit_all() -> list[str]:
    all_mods: list[str] = []

    # 1. Wave D2: IV_OMKYNLT_3336871894 (3 pure-Init 0-leaf BernBoxCore certs)
    certs_root = Path(os.environ.get("TIER1_DIET_CERTS_DIR", str(WORK_ROOT / "certs_json")))
    omk_dir = OUT_SRC / "L2Omk"
    omk_dir.mkdir(parents=True, exist_ok=True)
    omk_src = """/-
Kepler.Nli.Tier1Diet.L2Omk.OmkCert — Zero-Mathlib 0-leaf Bernstein certificates
replacing the legacy 28-leaf `CoreL2Plus` tree for `IV_OMKYNLT_3336871894`.

Uses `y_i = (50 + 13 * t_i) / 25` for `t_i ∈ [0, 1]` (`y_i ∈ [2, 2.52]`),
`x4 = x5 = x6 = 4` (scaled: `X4 = X5 = X6 = 2500`), and
`rho_approx(y_i) = (2000 + 351 * t_i) / 2000 = 1 + (27 / 80) * (y_i - 2)`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; pure `Init` only.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.BernPolyHelpersCore

@[expose] public section

namespace Kepler.Nli.Tier1Diet.L2Omk

open Kepler.Nli.T11Direct.BernBoxCore
open Kepler.Nli.Tier1Diet.BernPolyHelpersCore

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

def fin3Omk {α : Type} (a0 a1 a2 : α) : Fin 3 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2

def fin2Omk {α : Type} (a0 a1 : α) : Fin 2 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1

/-- 3D polynomial `25^8 * (36 * x1 * deltaX(x1,x2,x3,4,4,4) - 25 * deltaX4(x1,x2,x3,4,4,4)^2)`
on `[2, 2.52]^3` (`Y_i = 50 + 13 * t_i`). Positivity proves `d4 / sqrt(4 * x1 * D) < 3 / 5`. -/
def polyOmkQ : Poly 3 :=
  let Y1 : Poly 3 := pLin 50 13 ⟨0, by decide⟩
  let Y2 : Poly 3 := pLin 50 13 ⟨1, by decide⟩
  let Y3 : Poly 3 := pLin 50 13 ⟨2, by decide⟩
  let X1 := pSq Y1
  let X2 := pSq Y2
  let X3 := pSq Y3
  let C4 : Poly 3 := pConst 2500
  let D := pDeltaX X1 X2 X3 C4 C4 C4
  let D4 := pDeltaX4 X1 X2 X3 C4 C4 C4
  pSub (pMul (pConst 36) (pMul X1 D)) (pMul (pConst 25) (pSq D4))

def degOmkQ : Fin 3 → Nat := fin3Omk 8 4 4

theorem cert_omkQ : allDegsOK [polyOmkQ] [degOmkQ] = true ∧
    checkBoxTree [polyOmkQ] [degOmkQ] (unitBox 3) (.leaf [(0, 1)]) = true := by
  constructor <;> decide +kernel

/-- 2D cleared-denominator polynomial for
`H_a(y1, y2, y3) + (3 / 2) * (y2^2 - y3^2) + 3 / 2 > 0`
at fixed `X3 = x3Num` (`2500` for `y3 = 2`, `3969` for `y3 = 63 / 25`),
multiplied by `4 * 2000 * 25^7 * y2 * upsX(x1, x2, 4) > 0`. -/
def polyOmkH (x3Num : Int) : Poly 2 :=
  let Y1 : Poly 2 := pLin 50 13 ⟨0, by decide⟩
  let Y2 : Poly 2 := pLin 50 13 ⟨1, by decide⟩
  let X1 := pSq Y1
  let X2 := pSq Y2
  let X3 : Poly 2 := pConst x3Num
  let C4 : Poly 2 := pConst 2500
  let E1 : Poly 2 := pLin 2000 351 ⟨0, by decide⟩
  let E2 : Poly 2 := pLin 2000 351 ⟨1, by decide⟩
  let U126 := pUpsX X1 X2 C4
  let D4_1 := pDeltaX4 X1 X2 X3 C4 C4 C4
  let D4_2 := pDeltaX4 X2 X3 X1 C4 C4 C4
  let t1 := pMul (pMul E1 (pSub X1 X2)) (pMul Y2 U126)
  let t2 := pNeg (pMul (pMul E2 (pMul Y1 (pAdd (pSub X2 X3) C4))) U126)
  let t3 := pMul (pAdd (pSub X2 X1) C4)
    (pAdd (pMul (pMul E1 Y2) D4_1) (pMul (pMul E2 Y1) D4_2))
  let t4 := pMul (pConst 2000)
    (pMul (pAdd (pMul (pConst 6) (pSub X2 X3)) (pConst 3750)) (pMul Y2 U126))
  pAdd (pMul (pConst 4) (pAdd (pAdd t1 t2) t3)) t4

def degOmkH : Fin 2 → Nat := fin2Omk 7 7

theorem cert_omkH_lo : allDegsOK [polyOmkH 2500] [degOmkH] = true ∧
    checkBoxTree [polyOmkH 2500] [degOmkH] (unitBox 2) (.leaf [(0, 1)]) = true := by
  constructor <;> decide +kernel

theorem cert_omkH_hi : allDegsOK [polyOmkH 3969] [degOmkH] = true ∧
    checkBoxTree [polyOmkH 3969] [degOmkH] (unitBox 2) (.leaf [(0, 1)]) = true := by
  constructor <;> decide +kernel

end Kepler.Nli.Tier1Diet.L2Omk
"""
    emit.write_lean_file(
        omk_dir / "OmkCert.lean",
        emit.make_header(GENERATOR_ID, "0" * 64) + omk_src,
        forbid_heavy_imports=True,
    )
    all_mods.append(f"{PKG_ROOT}.L2Omk.OmkCert")

    # Helper for whales_l2plus JSONs
    def emit_whale(
        subpkg: str,
        json_name: str,
        orig_box: list[tuple[F, F]],
        orig_sym: list[tuple[int, int]],
        main_kind: str,  # "euler" | "disj_delta200" | "disj_d234_98"
        a_dih: F,
        c0: F,
        cy: list[F],
        emit_main: bool = True,
        use_ext: bool = False,
        pins_use_ext: bool | None = None,
        max_evals: int = 260,
        max_batch_evals: int = 8,
    ):
        jp = certs_root / "whales_l2plus" / json_name
        d = json.loads(jp.read_text())
        in_sha = emit.sha256_file(jp)
        ns = f"{PKG_ROOT}.{subpkg}"
        odir = OUT_SRC / subpkg
        p_ext = use_ext if pins_use_ext is None else pins_use_ext

        # Emit clean deriv pin stages in exact sequential order!
        cur_box = list(orig_box)
        for pidx, pin in enumerate(d.get("deriv_pins", [])):
            assert pin["kind"] == "clean_slot"
            cs = pin["clean_slot"]
            neg = pin["negate"]
            vidx = pin["var_idx"]
            val = F(pin["pinned_to"])
            tag = f"Pin{pidx}"
            if p_ext:
                ddecls = [
                    f"abbrev {tag}_dags : List ExtAnalyticSpec := "
                    f"[ExtAnalyticSpec.cleanDeriv {cs} {elp.bool_lit(neg)} {elp.qr_lit(a_dih)}]"
                ]
            else:
                ddecls = [
                    f"noncomputable def {tag}_dags : List (Nat → List QR → List (NNode 6)) := "
                    f"[mkCleanDerivAdapter {cs} {elp.bool_lit(neg)} {elp.qr_lit(a_dih)}]"
                ]
            all_mods.extend(emit_stage_sharded(
                odir, ns, tag, in_sha, ddecls, f"{tag}_dags", cur_box, [], pin["tree"],
                max_evals=max_evals, max_batch_evals=max_batch_evals,
                use_flat56=not p_ext, use_ext=p_ext,
                note_tag="AnalyticExt" if p_ext else "L2+",
            ))
            cur_box[vidx] = (val, val)

        if not emit_main:
            return

        # Verify pinned box matches JSON!
        pbox_json = elp.parse_box(d["pinned_box"])
        assert cur_box == pbox_json, f"Pinned box mismatch on {subpkg}: {cur_box} vs {pbox_json}"
        sp = [(a, b) for a, b in orig_sym if cur_box[a][1] > cur_box[a][0] and cur_box[b][1] > cur_box[b][0]]

        cy_lit = elp.vec6_lit(cy)
        extra_imps = []
        extra_opens = []
        if use_ext:
            euler_expr = f"ExtAnalyticSpec.eulerTaum {elp.qr_lit(a_dih)} {elp.qr_lit(c0)} ({cy_lit})"
            if main_kind == "euler":
                ddecls = [f"abbrev Main_dags : List ExtAnalyticSpec := [{euler_expr}]"]
            elif main_kind == "disj_delta200":
                ddecls = [f"abbrev Main_dags : List ExtAnalyticSpec := [ExtAnalyticSpec.deltaLt {elp.qr_lit(F(200))}, {euler_expr}]"]
            elif main_kind == "disj_d234_98":
                ddecls = [f"abbrev Main_dags : List ExtAnalyticSpec := [ExtAnalyticSpec.d234Lt {elp.qr_lit(F(98))}, {euler_expr}]"]
            else:
                raise ValueError(main_kind)
        else:
            euler_expr = f"mkEulerTaumAdapter {elp.qr_lit(a_dih)} {elp.qr_lit(c0)} ({cy_lit})"
            if main_kind == "euler":
                ddecls = [f"noncomputable def Main_dags : List (Nat → List QR → List (NNode 6)) := [{euler_expr}]"]
            elif main_kind == "disj_delta200":
                extra_imps = [f"{PKG_ROOT}.LpDisjExtCore"]
                extra_opens = [f"{PKG_ROOT}.LpDisjExtCore"]
                ddecls = [
                    f"noncomputable def Main_dags : List (Nat → List QR → List (NNode 6)) := "
                    f"[mkDeltaLtAdapter {elp.qr_lit(F(200))}, {euler_expr}]"
                ]
            elif main_kind == "disj_d234_98":
                extra_imps = [f"{PKG_ROOT}.LpDisjExtCore"]
                extra_opens = [f"{PKG_ROOT}.LpDisjExtCore"]
                ddecls = [
                    f"noncomputable def Main_dags : List (Nat → List QR → List (NNode 6)) := "
                    f"[mkD234LtAdapter {elp.qr_lit(F(98))}, {euler_expr}]"
                ]
            else:
                raise ValueError(main_kind)

        all_mods.extend(emit_stage_sharded(
            odir, ns, "MainCert", in_sha, ddecls, "Main_dags", cur_box, sp, d["tree"],
            extra_imports=extra_imps, extra_opens=extra_opens,
            max_evals=max_evals, max_batch_evals=max_batch_evals,
            use_flat56=not use_ext, use_ext=use_ext,
            note_tag="AnalyticExt" if use_ext else "L2+",
        ))

    Z = [F(0)] * 6
    # Wave D3 (2 retained T11 taum whales; L2T11_7881 retired by Nli/Masters)
    emit_whale("L2T11_6762", "T11_6762190381.json",
               box_of([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.915",2,2]),
               [(1, 2)], "disj_delta200", F(0), F(0), Z)
    emit_whale("L2T11_2468", "T11_2468307358.json",
               box_of([2,2,2,"3.01","3.01",2], ["2.52","2.52","2.52","3.62","3.01",2]),
               [], "euler", F(0), F(-2565, 10000), Z)

    # Wave D4 (6 LP taum whales; MainCert for 1611/3296/5429 superseded by emit_nextwave_{3d,5429}.py)
    emit_whale("L2Lp_1611", "LP_1611600345x.json",
               box_of([2,2,2,"2.52",2,2], ["2.52","2.52","2.52","3.01","2.52","2.52"]),
               [(2, 1)], "euler", F(0), F(4011, 10000), [F(0), F(-135,1000), F(-115,1000), F(0), F(0), F(0)],
               emit_main=False, use_ext=True, max_evals=200, max_batch_evals=16)
    emit_whale("L2Lp_3296", "LP_3296257235.json",
               box_of([2]*6, ["2.52"]*6),
               [(1, 2)], "euler", F(626, 1000), F(-77, 100), Z,
               emit_main=False, use_ext=True, max_evals=200, max_batch_evals=16)
    emit_whale("L2Lp_5429", "LP_5429228381.json",
               box_of([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.36","2.52","2.52"]),
               [(1, 2)], "disj_d234_98", F(0), F(7, 100), Z,
               emit_main=False, use_ext=True, max_evals=200, max_batch_evals=16)
    emit_whale("L2Lp_8519", "LP_8519146937.json",
               box_of([2]*6, ["2.52"]*6),
               [(1, 2)], "euler", F(-259, 1000), F(32, 100), Z,
               use_ext=True, pins_use_ext=False, max_evals=200, max_batch_evals=16)
    emit_whale("L2Lp_4652_1", "LP_4652969746_1.json",
               box_of([2,2,2,"2.1771",2,2], ["2.52"]*6),
               [(1, 2)], "euler", F(0), F(-4, 100), Z,
               use_ext=True, max_evals=200, max_batch_evals=16)
    emit_whale("L2Lp_4652_2", "LP_4652969746_2.json",
               box_of([2,2,2,2,2,2], ["2.52","2.52","2.52","2.1771","2.52","2.52"]),
               [(1, 2)], "euler", F(-312, 1000), F(38407, 100000), Z,
               use_ext=True, pins_use_ext=False, max_evals=200, max_batch_evals=16)

    if WORK_ROOT != REPO_ROOT and (WORK_ROOT / "logs").is_dir():
        (WORK_ROOT / "logs/l2plus_shard_modules.txt").write_text("\n".join(all_mods) + "\n")
    print(f"Emitted active LpCompact L2+/FlatJet56 cert families: {len(all_mods)} zero-Mathlib modules!")
    for m in all_mods:
        print(" ", m)
    return all_mods


if __name__ == "__main__":
    emit_all()
