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
                + "module\n\n"
                + "\n".join(f"public import {m}" for m in imps)
                + "\n\n@[expose] public section\n"
                + f"\nnamespace {ns_prefix}\n\n"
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
            + "module\n\n"
            + "\n".join(f"public import {m}" for m in imps)
            + "\n\n@[expose] public section\n"
            + f"\nnamespace {ns_prefix}\n\n"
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


def emit_packed_stages(
    out_path: Path,
    mod_full_name: str,
    in_sha: str,
    stages: list[dict],
    note_tag: str = "AnalyticExt",
) -> str:
    """Emit multiple fast L2+/FlatJet56/AnalyticExt stages in ONE zero-Mathlib `module` file,
    preserving exact original `namespace` and theorem names for every stage!"""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    imps: list[str] = []
    for st in stages:
        use_ext = st.get("use_ext", False)
        use_flat56 = st.get("use_flat56", True)
        core_imp = (
            "Kepler.Nli.Certs.Tier1Diet.AnalyticExtCore" if use_ext
            else ("Kepler.Nli.Engines.FlatJet56.Core" if use_flat56 else "Kepler.Nli.Engines.LpCompact.CoreL2Plus")
        )
        for m in [core_imp] + list(st.get("extra_imports") or []):
            if m not in imps:
                imps.append(m)

    blocks: list[str] = []
    for st in stages:
        ns_prefix = st["ns"]
        stage_tag = st["stage"]
        use_ext = st.get("use_ext", False)
        use_flat56 = st.get("use_flat56", True)
        max_batch_evals = st.get("max_batch_evals", 16)
        sec = elp.emit_batched_tree_section(
            prefix=f"{stage_tag}_s0",
            dags_expr=st["dags_name"],
            guard_expr="none",
            root_box_name=f"box_{stage_tag}",
            root_tree_name=f"tree_{stage_tag}",
            cert_thm_name=f"cert_{stage_tag}",
            root_box=st["box"],
            sym_pairs=st["sym_pairs"],
            tree=st["tree"],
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
        flat_open = (
            "open Kepler.Nli.Tier1Diet.AnalyticExt\n" if use_ext
            else ("open Kepler.Nli.Engines.FlatJet56\n" if use_flat56 else "")
        )
        extra_open_block = "".join(f"open {o}\n" for o in (st.get("extra_opens") or []))
        blocks.append(
            f"namespace {ns_prefix}\n\n"
            + "open OxI\n"
            + "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)\n"
            + "open Kepler.Nli.Engines.LpCompact\n"
            + flat_open
            + extra_open_block
            + "\n"
            + f"/-! ### Stage `{stage_tag}` (packed) -/\n\n"
            + "\n".join(st["dag_decls"])
            + "\n\n"
            + sec
            + f"\nend {ns_prefix}\n"
        )

    hdr = emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib {note_tag} packed shard {mod_full_name}")
    src = (
        hdr
        + "module\n\n"
        + "\n".join(f"public import {m}" for m in imps)
        + "\n\n@[expose] public section\n\n"
        + "set_option autoImplicit false\n"
        + "set_option maxRecDepth 200000\n"
        + "set_option maxHeartbeats 8000000\n\n"
        + "\n".join(blocks)
    )
    emit.write_lean_file(out_path, src, forbid_heavy_imports=True)
    return mod_full_name


def emit_all() -> list[str]:
    all_mods: list[str] = []

    # Note: `L2Omk` Bernstein certs are consolidated into `Lp989Shard00.lean` (emitted by `emit_bernpoly_all.py`).
    certs_root = Path(os.environ.get("TIER1_DIET_CERTS_DIR", str(WORK_ROOT / "certs_json")))

    import hashlib

    # Helper to collect stage specs from whales_l2plus JSONs
    def collect_whale_stages(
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
        max_batch_evals: int = 16,
    ) -> tuple[str, list[dict], dict | None]:
        jp = certs_root / "whales_l2plus" / json_name
        d = json.loads(jp.read_text())
        in_sha = emit.sha256_file(jp)
        ns = f"{PKG_ROOT}.{subpkg}"
        p_ext = use_ext if pins_use_ext is None else pins_use_ext

        pin_stages: list[dict] = []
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
            pin_stages.append({
                "ns": ns, "stage": tag, "dag_decls": ddecls, "dags_name": f"{tag}_dags",
                "box": list(cur_box), "sym_pairs": [], "tree": pin["tree"],
                "max_batch_evals": max_batch_evals, "use_flat56": not p_ext, "use_ext": p_ext,
                "extra_imports": [], "extra_opens": [],
            })
            cur_box[vidx] = (val, val)

        if not emit_main:
            return in_sha, pin_stages, None

        pbox_json = elp.parse_box(d["pinned_box"])
        assert cur_box == pbox_json, f"Pinned box mismatch on {subpkg}: {cur_box} vs {pbox_json}"
        sp = [(a, b) for a, b in orig_sym if cur_box[a][1] > cur_box[a][0] and cur_box[b][1] > cur_box[b][0]]

        cy_lit = elp.vec6_lit(cy)
        extra_imps: list[str] = []
        extra_opens: list[str] = []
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

        main_stage = {
            "ns": ns, "stage": "MainCert", "dag_decls": ddecls, "dags_name": "Main_dags",
            "box": list(cur_box), "sym_pairs": sp, "tree": d["tree"],
            "max_batch_evals": max_batch_evals, "use_flat56": not use_ext, "use_ext": use_ext,
            "extra_imports": extra_imps, "extra_opens": extra_opens,
        }
        return in_sha, pin_stages, main_stage

    Z = [F(0)] * 6
    # Wave D4 (6 LP taum whales; MainCert for 1611/3296/5429 superseded by emit_nextwave_{3d,5429}.py)
    sha_1611, pins_1611, _ = collect_whale_stages(
        "L2Lp_1611", "LP_1611600345x.json",
        box_of([2,2,2,"2.52",2,2], ["2.52","2.52","2.52","3.01","2.52","2.52"]),
        [(2, 1)], "euler", F(0), F(4011, 10000), [F(0), F(-135,1000), F(-115,1000), F(0), F(0), F(0)],
        emit_main=False, use_ext=True, max_batch_evals=16,
    )
    sha_3296, pins_3296, _ = collect_whale_stages(
        "L2Lp_3296", "LP_3296257235.json",
        box_of([2]*6, ["2.52"]*6),
        [(1, 2)], "euler", F(626, 1000), F(-77, 100), Z,
        emit_main=False, use_ext=True, max_batch_evals=16,
    )
    sha_5429, pins_5429, _ = collect_whale_stages(
        "L2Lp_5429", "LP_5429228381.json",
        box_of([2,2,2,"3.01",2,2], ["2.52","2.52","2.52","3.36","2.52","2.52"]),
        [(1, 2)], "disj_d234_98", F(0), F(7, 100), Z,
        emit_main=False, use_ext=True, max_batch_evals=16,
    )
    sha_8519, pins_8519, main_8519 = collect_whale_stages(
        "L2Lp_8519", "LP_8519146937.json",
        box_of([2]*6, ["2.52"]*6),
        [(1, 2)], "euler", F(-259, 1000), F(32, 100), Z,
        use_ext=True, pins_use_ext=False, max_batch_evals=16,
    )
    sha_4652_1, pins_4652_1, main_4652_1 = collect_whale_stages(
        "L2Lp_4652_1", "LP_4652969746_1.json",
        box_of([2,2,2,"2.1771",2,2], ["2.52"]*6),
        [(1, 2)], "euler", F(0), F(-4, 100), Z,
        use_ext=True, max_batch_evals=16,
    )
    sha_4652_2, pins_4652_2, main_4652_2 = collect_whale_stages(
        "L2Lp_4652_2", "LP_4652969746_2.json",
        box_of([2,2,2,2,2,2], ["2.52","2.52","2.52","2.1771","2.52","2.52"]),
        [(1, 2)], "euler", F(-312, 1000), F(38407, 100000), Z,
        use_ext=True, pins_use_ext=False, max_batch_evals=16,
    )

    # 1. Keep heavy L2Lp_8519/MainCert separate (11.79s)
    assert main_8519 is not None
    all_mods.extend(emit_stage_sharded(
        OUT_SRC / "L2Lp_8519", main_8519["ns"], "MainCert", sha_8519,
        main_8519["dag_decls"], main_8519["dags_name"], main_8519["box"], main_8519["sym_pairs"], main_8519["tree"],
        extra_imports=main_8519["extra_imports"], extra_opens=main_8519["extra_opens"],
        max_evals=200, max_batch_evals=16, use_flat56=False, use_ext=True, note_tag="AnalyticExt",
    ))

    # 2. Pack all 9 fast pure-AnalyticExt stages into L2Lp_4652_1/Certs.lean (~7.8s, ~600 LOC)
    assert main_4652_1 is not None
    pack1_sha = hashlib.sha256("".join([sha_1611, sha_3296, sha_5429, sha_4652_1]).encode()).hexdigest()
    pack1_stages = pins_1611 + pins_3296 + pins_5429 + pins_4652_1 + [main_4652_1]
    all_mods.append(emit_packed_stages(
        OUT_SRC / "L2Lp_4652_1/Certs.lean", f"{PKG_ROOT}.L2Lp_4652_1.Certs",
        pack1_sha, pack1_stages, note_tag="AnalyticExt",
    ))

    # 3. Pack the 5 fast 4652_2 + 8519-pin stages into L2Lp_4652_2/Certs.lean (~7.8s, ~470 LOC)
    assert main_4652_2 is not None
    pack2_sha = hashlib.sha256("".join([sha_4652_2, sha_8519]).encode()).hexdigest()
    pack2_stages = pins_4652_2 + [main_4652_2] + pins_8519
    all_mods.append(emit_packed_stages(
        OUT_SRC / "L2Lp_4652_2/Certs.lean", f"{PKG_ROOT}.L2Lp_4652_2.Certs",
        pack2_sha, pack2_stages, note_tag="AnalyticExt+FlatJet56",
    ))

    if WORK_ROOT != REPO_ROOT and (WORK_ROOT / "logs").is_dir():
        (WORK_ROOT / "logs/l2plus_shard_modules.txt").write_text("\n".join(all_mods) + "\n")
    print(f"Emitted active LpCompact L2+/FlatJet56 cert families: {len(all_mods)} zero-Mathlib modules!")
    for m in all_mods:
        print(" ", m)
    return all_mods


if __name__ == "__main__":
    emit_all()
