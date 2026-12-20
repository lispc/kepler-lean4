#!/usr/bin/env python3
"""Zero-Mathlib Direct `QuadDirect` Re-Emitter with exact 2^56 `sCheckDualChol56`
(Barrier-Newton Trust-Region SDP `lam1024`), valid-tag search, and strong branching.

Regenerates `CertIneq4a` and `CertIneq4b` (upper cut `y4 = 3.01`) directly into
`lean/Kepler/Text/Local/QuadDirect/Shards/` with ZERO Lean soundness-proof changes.
(`CertIneq2`, `CertIneq3`, `CertIneq5` are retired and unified into `PentHexDirect`
`Cert1AEar`, `Cert1BQStd`, and `Cert1BQCut`.)
"""
from __future__ import annotations

import argparse
import sys
import time
from fractions import Fraction as F
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(REPO))

from codegen.lib import emit  # noqa: E402
from codegen.nli_lp_compact import emit_lp_compact as E  # noqa: E402
from codegen.penthex_direct import emit_penthex_direct as EP  # noqa: E402

SHARD_DIR = REPO / "lean" / "Kepler" / "Text" / "Local" / "QuadDirect" / "Shards"
BASE_NS = "Kepler.Text.Local.QuadDirect"
SHARD_NS = "Kepler.Text.Local.QuadDirect.Shards"
GEN_ID = "codegen/quad_direct/reemit_quad_direct.py"

TAGS_QUAD = [t0 + 4 * t1 + 16 * t2 for t0 in (0, 2) for t1 in (0, 1) for t2 in (0, 1)]


def ch_quad(box):
    t0 = E.pick_dih_tag(box, 0); t0 = 0 if t0 == 1 else t0
    t1 = E.pick_dih_tag(box, 1); t1 = 0 if t1 == 2 else t1
    t2 = E.pick_dih_tag(box, 2); t2 = 0 if t2 == 2 else t2
    return t0 + 4 * t1 + 16 * t2


def fmt_box_quad(box: list[tuple[F, F]]) -> str:
    lo = " ".join(E.qr_lit(a) for a, _ in box)
    hi = " ".join(E.qr_lit(b) for _, b in box)
    return f"{{ lo := vec6 {lo}, hi := vec6 {hi} }}"


def sp_lit(sp: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in sp) + "]"


def emit_quad_batched(
    prefix: str, ev_expr: str, box_name: str, tree_name: str, thm_name: str,
    root_box: list[tuple[F, F]], tree: dict, sym_pairs: list[tuple[int, int]],
    max_batch_evals: int = 8,
) -> str:
    decls: list[str] = []
    cnt = [0]
    def fresh() -> int:
        i = cnt[0]; cnt[0] += 1; return i

    def rec(cur_box, node, cur_sp, is_root):
        ev = EP.tree_eval_count(node)
        sp_s = sp_lit(cur_sp)
        k = node["kind"]
        if ev <= max_batch_evals or k in ("k2t", "quad", "dualChol", "symPrune"):
            idx = fresh()
            xname = box_name if is_root else f"{prefix}_b{idx}"
            tname = tree_name if is_root else f"{prefix}_t{idx}"
            hname = thm_name if is_root else f"{prefix}_c{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {fmt_box_quad(cur_box)}")
            decls.append(f"noncomputable def {tname} : LpTreeL2Plus :=\n{EP.format_tree(node, direct=True)}")
            decls.append(f"{vis}theorem {hname} : checkPhTreeDirect [{ev_expr}] {sp_s} {xname} {tname} = true := by decide +kernel")
            return xname, tname, hname

        if k == "bisect":
            dim, cut = node["dim"], node["cut"]
            bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
            bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
            xL, tL, hL = rec(bL, node["l"], cur_sp, False)
            xR, tR, hR = rec(bR, node["r"], cur_sp, False)
            idx = fresh()
            xname = box_name if is_root else f"{prefix}_b{idx}"
            tname = tree_name if is_root else f"{prefix}_t{idx}"
            hname = thm_name if is_root else f"{prefix}_c{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {fmt_box_quad(cur_box)}")
            decls.append(f"noncomputable def {tname} : LpTreeL2Plus := .bisect {dim} {E.qr_lit(cut)} {tL} {tR}")
            decls.append(
                f"{vis}theorem {hname} : checkPhTreeDirect [{ev_expr}] {sp_s} {xname} {tname} = true :=\n"
                f"  checkPhTreeDirect_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
            )
            return xname, tname, hname

        # Fallback: inline monoPin / concaveSplit subtree via decide +kernel (max_batch_evals small)
        if k in ("monoPin", "concaveSplit"):
            idx = fresh()
            xname = box_name if is_root else f"{prefix}_b{idx}"
            tname = tree_name if is_root else f"{prefix}_t{idx}"
            hname = thm_name if is_root else f"{prefix}_c{idx}"
            vis = "" if is_root else "private "
            decls.append(f"noncomputable def {xname} : CBox6 := {fmt_box_quad(cur_box)}")
            decls.append(f"noncomputable def {tname} : LpTreeL2Plus :=\n{EP.format_tree(node, direct=True)}")
            decls.append(f"{vis}theorem {hname} : checkPhTreeDirect [{ev_expr}] {sp_s} {xname} {tname} = true := by decide +kernel")
            return xname, tname, hname

        raise ValueError(k)

    rec(root_box, tree, sym_pairs, True)
    return "\n".join(decls) + "\n"


def write_quad_mod(mod_name: str, extra_imports: list[str], body: str, input_sha: str, ev_expr: str = "") -> None:
    hdr = emit.make_header(GEN_ID, input_sha)
    imps = "\n".join(f"public import {m}" for m in ["Kepler.Text.Local.PentHexDirect.CertCore56"] + extra_imports)
    ev_open = f" ({ev_expr} checkPhTreeDirect checkPhTreeDirect_bisect_eq)" if ev_expr else " (checkPhTreeDirect checkPhTreeDirect_bisect_eq)"
    src = (
        f"{hdr}module\n\n"
        f"{imps}\n\n"
        f"@[expose] public section\n\n"
        f"namespace {BASE_NS}\n\n"
        f"open OxI\n"
        f"open Kepler.Nli.Engines.OxCompact (CBox6 vec6)\n"
        f"open Kepler.Nli.Engines.LpCompact\n"
        f"open Kepler.Text.Local.PentHexDirect{ev_open}\n\n"
        f"set_option autoImplicit false\n"
        f"set_option Elab.async false\n"
        f"set_option maxRecDepth 200000\n"
        f"set_option maxHeartbeats 2000000\n\n"
        f"{body}\n"
        f"end {BASE_NS}\n"
    )
    emit.write_lean_file(SHARD_DIR / f"{mod_name}.lean", src, max_lines=1950, forbid_heavy_imports=True)


def emit_quad_sharded(
    base_mod: str, prefix: str, ev_expr: str,
    box_name: str, tree_name: str, thm_name: str,
    root_box: list[tuple[F, F]], tree: dict, sym_pairs: list[tuple[int, int]],
    input_sha: str, max_shard_evals: int = 440,
) -> list[str]:
    shards: list[dict] = []
    def split_rec(cur_box, node, cur_sp):
        if EP.tree_eval_count(node) <= max_shard_evals or node["kind"] != "bisect":
            sid = len(shards)
            shards.append({"id": sid, "box": cur_box, "node": node, "sp": cur_sp})
            return {"kind": "shardRef", "id": sid, "box": cur_box, "sp": cur_sp}
        dim, cut = node["dim"], node["cut"]
        bL = list(cur_box); bL[dim] = (cur_box[dim][0], cut)
        bR = list(cur_box); bR[dim] = (cut, cur_box[dim][1])
        return {
            "kind": "bisect", "dim": dim, "cut": cut, "box": cur_box, "sp": cur_sp,
            "l": split_rec(bL, node["l"], cur_sp),
            "r": split_rec(bR, node["r"], cur_sp),
        }

    skel = split_rec(root_box, tree, sym_pairs)
    if len(shards) == 1:
        body = emit_quad_batched(
            prefix, ev_expr, box_name, tree_name, thm_name,
            root_box, tree, sym_pairs, max_batch_evals=8,
        )
        write_quad_mod(base_mod, [], body, input_sha, ev_expr=ev_expr)
        return [base_mod]

    emitted: list[str] = []
    for sh in shards:
        sid = sh["id"]
        smod = f"{base_mod}S{sid}"
        body = emit_quad_batched(
            f"{prefix}_s{sid}", ev_expr,
            f"{prefix}_sb{sid}", f"{prefix}_st{sid}", f"{prefix}_sc{sid}",
            sh["box"], sh["node"], sh["sp"], max_batch_evals=8,
        )
        write_quad_mod(smod, [], body, input_sha, ev_expr=ev_expr)
        emitted.append(smod)

    decls: list[str] = []
    cnt = [0]
    def asm(node, is_root):
        if node["kind"] == "shardRef":
            sid = node["id"]
            return f"{prefix}_sb{sid}", f"{prefix}_st{sid}", f"{prefix}_sc{sid}"
        xL, tL, hL = asm(node["l"], False)
        xR, tR, hR = asm(node["r"], False)
        idx = cnt[0]; cnt[0] += 1
        xname = box_name if is_root else f"{prefix}_db{idx}"
        tname = tree_name if is_root else f"{prefix}_dt{idx}"
        hname = thm_name if is_root else f"{prefix}_dc{idx}"
        vis = "" if is_root else "private "
        sp_s = sp_lit(node["sp"])
        decls.append(f"noncomputable def {xname} : CBox6 := {fmt_box_quad(node['box'])}")
        decls.append(f"noncomputable def {tname} : LpTreeL2Plus := .bisect {node['dim']} {E.qr_lit(node['cut'])} {tL} {tR}")
        decls.append(
            f"{vis}theorem {hname} : checkPhTreeDirect [{ev_expr}] {sp_s} {xname} {tname} = true :=\n"
            f"  checkPhTreeDirect_bisect_eq {xL} {xR} (by decide +kernel) {hL} {hR}"
        )
        return xname, tname, hname

    if skel["kind"] == "shardRef":
        sid = skel["id"]
        sp_s = sp_lit(skel["sp"])
        decls.append(f"noncomputable def {box_name} : CBox6 := {prefix}_sb{sid}")
        decls.append(f"noncomputable def {tree_name} : LpTreeL2Plus := {prefix}_st{sid}")
        decls.append(f"theorem {thm_name} : checkPhTreeDirect [{ev_expr}] {sp_s} {box_name} {tree_name} = true := {prefix}_sc{sid}")
    else:
        asm(skel, True)
    write_quad_mod(base_mod, [f"{SHARD_NS}.{m}" for m in emitted], "\n".join(decls) + "\n", input_sha, ev_expr=ev_expr)
    return emitted + [base_mod]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", default=None, help="Comma-separated modules (CertIneq4a,CertIneq4b)")
    ap.add_argument("--max-shard-evals", type=int, default=440)
    ap.add_argument("--write-manifest", action="store_true", help="Write manifest_quad_direct.sha256")
    args = ap.parse_args()

    t0 = time.time()
    dylib = EP.ensure_dylib()
    lib = E.load_c_lib(dylib)
    ws = lib.pbhr_ws_new()
    input_sha = EP.compute_input_sha256()

    lo, hi = F(2), F(63, 25)
    d301 = F(301, 100)
    d7071 = F(7071, 2500)

    specs = [
        ("CertIneq4a", "ineq4a_qpro_std","evPhQProStd", "box_ineq4a_qpro_std","tree_ineq4a_qpro_std","cert_ineq4a_qpro_std",
         lambda s: E.py_mk_euler_taum_nodes(F(0), F(-159408, 1000000), [F(0), F(-3, 40), F(-3, 40), F(3, 25), F(0), F(0)], s),
         [(lo,hi),(lo,hi),(lo,hi),(d7071,d301),(lo,lo),(lo,lo)], [(1,2)]),
        ("CertIneq4b", "ineq4b_qpro_pro","evPhQProPro", "box_ineq4b_qpro_pro","tree_ineq4b_qpro_pro","cert_ineq4b_qpro_pro",
         lambda s: E.py_mk_euler_taum_nodes(F(0), F(-317592, 1000000), [F(0), F(3, 40), F(3, 40), F(-3, 25), F(0), F(0)], s),
         [(lo,hi),(lo,hi),(lo,hi),(d7071,d301),(lo,lo),(hi,hi)], []),
    ]
    only_set = set(x.strip() for x in args.only.split(",")) if args.only else None

    all_emitted: list[str] = []
    tot_lv = 0
    for mod, pfx, ev, bnm, tnm, cnm, fn, bx, sym in specs:
        if only_set and mod not in only_set:
            continue
        # Remove old shards for this mod before re-emitting
        if SHARD_DIR.is_dir():
            for old_p in SHARD_DIR.glob(f"{mod}S*.lean"):
                old_p.unlink()
        pool = E.DagPool(lib, fn, ch_quad)
        t, st = EP.build_opt_lp_tree(lib, ws, pool, bx, sym, valid_tags=TAGS_QUAD, use_chol=True, use_strong=True, max_leaves=10000)
        pool.free_all()
        emitted = emit_quad_sharded(mod, pfx, ev, bnm, tnm, cnm, bx, t, sym, input_sha, max_shard_evals=args.max_shard_evals)
        all_emitted.extend(emitted)
        tot_lv += st["leaves"]
        print(f"  {mod}: {len(emitted)-1} sub-shards, leaves={st['leaves']} stats={st}")

    lib.pbhr_ws_free(ws)

    if only_set is None:
        keep_names = {f"{m}.lean" for m in all_emitted}
        if SHARD_DIR.is_dir():
            for old_p in sorted(SHARD_DIR.glob("*.lean")):
                if old_p.name not in keep_names:
                    old_p.unlink()
        if args.write_manifest:
            manifest_path = REPO / "codegen" / "quad_direct" / "manifest_quad_direct.sha256"
            entries = []
            for m in sorted(all_emitted):
                p = SHARD_DIR / f"{m}.lean"
                sha = emit.sha256_file(p)
                entries.append(f"{sha}  lean/Kepler/Text/Local/QuadDirect/Shards/{m}.lean\n")
            manifest_path.write_text("".join(entries), encoding="utf-8")
            print(f"Wrote {len(entries)} entries to {manifest_path.relative_to(REPO)}")

    print(f"DONE in {time.time()-t0:.2f}s! tot_leaves={tot_lv}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
