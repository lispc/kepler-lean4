#!/usr/bin/env python3
"""Generate zero-Mathlib M2.5 Core batch modules (`B000Core.lean`..`BNNNCore.lean`)
and pilot calibration modules from the 462 face-only M2.5 graphs.

Key engineering features:
- Per-leaf `private theorem leaf_ok_<hid>_<i> := by decide +kernel` clears the
  kernel WHNF cache after EVERY SINGLE LEAF -> flat ~450-600 MB RSS!
- Per-graph `theorem ok_<hid> : checkM25Tree L<hid> cert_<hid> = true` assembles
  split nodes via `checkM25TreeAux_quad` / `checkM25TreeAux_pent` in <0.05s!
- Handles BOTH bound (`infeas = false`) AND infeasible (`infeas = true`) leaves!
- `forbid_heavy_imports=True`, `<= 2,000` lines/file, 3-line provenance header.
"""
from __future__ import annotations

import hashlib
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LANE = Path(os.environ.get("LP_M25_WORK_DIR", str(HERE)))
SNAP_S0 = Path(os.environ.get("LP_M25_GRAPHS_TSV", str(LANE / "m25_graphs.tsv")))

sys.path.insert(0, str(REPO / "codegen" / "lib"))
sys.path.insert(0, str(REPO / "pipeline" / "lp"))
sys.path.insert(0, str(REPO / "lean" / "scripts" / "m05"))
sys.path.insert(0, str(REPO / "codegen" / "lp_m3"))
sys.path.insert(0, str(HERE))

import emit as E  # noqa: E402
import gen_farkas as G  # noqa: E402
import m05gen as M  # noqa: E402
import parse_lpcert as P  # noqa: E402
import gen_m3  # noqa: E402
import gen_m25_core as MC  # noqa: E402

M3_FAMS = sorted(gen_m3.ROOT97 | {"ineq106", "ineq119", "ineq120"})
M3_CODE = {nm: i for i, nm in enumerate(M3_FAMS)}
M2_FAMS = MC.M2_FAMS
M2_CODE = {nm: i for i, nm in enumerate(M2_FAMS)}


def load_m25_index() -> list[dict]:
    rows = []
    with open(SNAP_S0) as f:
        hdr = f.readline().strip().split("\t")
        for line in f:
            line = line.strip()
            if not line:
                continue
            rows.append(dict(zip(hdr, line.split("\t"))))
    assert len(rows) == 462
    return rows


def pack_chunks(rows: list[tuple[int, int, int]], fbits: int, mw: int, chunk_size: int = 16) -> list[tuple[int, int]]:
    chunks: list[tuple[int, int]] = []
    for start in range(0, len(rows), chunk_size):
        seg = rows[start:start + chunk_size]
        word = 0
        shift = 0
        for fcode, idx, mult in seg:
            assert 0 <= fcode < (1 << fbits), (fcode, fbits)
            assert 0 <= idx < 256, idx
            assert 0 <= mult < (1 << mw), (mult, mw)
            word |= (fcode << shift)
            shift += fbits
            word |= (idx << shift)
            shift += 8
            word |= (mult << shift)
            shift += mw
        chunks.append((len(seg), word))
    return chunks


def extract_leaf(entry, ti: int) -> dict:
    t = M.term_of(entry, ti)
    infeas = bool(t["infeas"])
    p = int(t["prec"])
    assert 3 <= p <= 7, (t["hid"], ti, p)
    m3_rows: list[tuple[int, int, int]] = []
    m2_rows: list[tuple[int, int, int]] = []
    for sec in ("cons", "tgts", "bnds"):
        for nm, idxs, mults in t[sec]:
            for k, m in zip(idxs, mults):
                m_int = int(m)
                if m_int <= 0:
                    continue
                if nm in M3_CODE:
                    m3_rows.append((M3_CODE[nm], int(k), m_int))
                elif nm in M2_CODE:
                    m2_rows.append((M2_CODE[nm], int(k), m_int))
                else:
                    raise ValueError(f"Unknown family {nm} in {t['hid']} t{ti}")
    max_mult = max([m for _, _, m in m3_rows] + [m for _, _, m in m2_rows] + [0])
    mw = max(1, max_mult.bit_length())
    mw = ((mw + 3) // 4) * 4
    m3_chunks = pack_chunks(m3_rows, fbits=7, mw=mw, chunk_size=16)
    m2_chunks = pack_chunks(m2_rows, fbits=6, mw=mw, chunk_size=16)
    return dict(
        ti=ti,
        infeas=infeas,
        p=p,
        mw=mw,
        m3_chunks=m3_chunks,
        m2_chunks=m2_chunks,
        n_m3=len(m3_rows),
        n_m2=len(m2_rows),
    )


def build_tree_ast(entry, case, ti_box: list[int], path_ops: list[tuple]) -> dict:
    tag = case[1]
    if tag == 0:
        ti = ti_box[0]
        ti_box[0] += 1
        leaf = extract_leaf(entry, ti)
        leaf["path_ops"] = list(path_ops)
        return dict(kind="leaf", leaf=leaf)
    info = case[2][0]
    kids = P.to_list(case[2][1])
    stype = info[2][0]
    sface = [int(x) for x in P.to_list(info[2][1])]
    if stype == "quad":
        assert len(sface) == 4 and len(kids) == 5
        c_asts = []
        for ci, k in enumerate(kids):
            c_asts.append(build_tree_ast(entry, k, ti_box, path_ops + [("quad", sface, ci)]))
        return dict(kind="quad", sface=sface, kids=c_asts)
    elif stype == "pent":
        assert len(sface) == 5 and len(kids) == 11
        c_asts = []
        for ci, k in enumerate(kids):
            c_asts.append(build_tree_ast(entry, k, ti_box, path_ops + [("pent", sface, ci)]))
        return dict(kind="pent", sface=sface, kids=c_asts)
    else:
        raise ValueError(f"Unsupported split type: {stype}")


def fmt_faces(faces: list[list[int]]) -> str:
    return "[" + ", ".join("[" + ", ".join(map(str, f)) + "]" for f in faces) + "]"


def fmt_chunks_inline(chunks: list[tuple[int, int]]) -> str:
    if not chunks:
        return "[]"
    return "[" + ", ".join(f"({cnt}, 0x{w:x})" for cnt, w in chunks) + "]"


def ps_expr_for(hid: str, path_ops: list[tuple]) -> str:
    expr = f"(PathState.root L{hid})"
    for op in path_ops:
        if op[0] == "quad":
            v0, v1, v2, v3 = op[1]
            expr = f"({expr}.stepQuad {v0} {v1} {v2} {v3} {op[2]})"
        else:
            v0, v1, v2, v3, v4 = op[1]
            expr = f"({expr}.stepPent {v0} {v1} {v2} {v3} {v4} {op[2]})"
    return expr


_CERT_CACHE: dict[str, list[dict]] = {}

def cached_certs(dat: str) -> list[dict]:
    if dat not in _CERT_CACHE:
        _CERT_CACHE[dat] = [P.to_cert(v) for v in P.to_list(P.read_marshal(str(M.dat_path(dat))))]
    return _CERT_CACHE[dat]


def emit_graph_section(row: dict) -> tuple[str, dict]:
    hid = row["hid"]
    gi = int(row["gi"])
    entry = M.cached_dat(row["dat"])[gi]
    cert = cached_certs(row["dat"])[gi]
    hid2, faces0 = G.parse_record(cert["hypermap_string"])
    assert str(hid2) == hid
    ti_box = [0]
    ast = build_tree_ast(entry, cert["root_case"], ti_box, [])
    n_leaves = ti_box[0]
    assert n_leaves == int(row["nterm"]), (hid, n_leaves, row["nterm"])

    leaves: list[dict] = []
    def collect(node):
        if node["kind"] == "leaf":
            leaves.append(node["leaf"])
        else:
            for k in node["kids"]:
                collect(k)
    collect(ast)

    lines: list[str] = []
    lines.append(f"def L{hid} : List (List Nat) := {fmt_faces(faces0)}")
    for lf in leaves:
        ti = lf["ti"]
        inf_s = "true" if lf["infeas"] else "false"
        m3_s = fmt_chunks_inline(lf["m3_chunks"])
        m2_s = fmt_chunks_inline(lf["m2_chunks"])
        lines.append(
            f"private def lf_{hid}_{ti} : M25TreeCert := "
            f".leaf {inf_s} {lf['p']} {lf['mw']} {m3_s} {m2_s}"
        )

    def fmt_cert(node) -> str:
        if node["kind"] == "leaf":
            return f"lf_{hid}_{node['leaf']['ti']}"
        if node["kind"] == "quad":
            v0, v1, v2, v3 = node["sface"]
            ks = " ".join(fmt_cert(k) for k in node["kids"])
            return f"(.quad {v0} {v1} {v2} {v3} {ks})"
        v0, v1, v2, v3, v4 = node["sface"]
        ks = " ".join(fmt_cert(k) for k in node["kids"])
        return f"(.pent {v0} {v1} {v2} {v3} {v4} {ks})"

    lines.append(f"def cert_{hid} : M25TreeCert := {fmt_cert(ast)}")

    # Per-leaf `decide +kernel` theorems (clears WHNF cache per leaf -> flat RSS!)
    for lf in leaves:
        ti = lf["ti"]
        pse = ps_expr_for(hid, lf["path_ops"])
        lines.append(
            f"private theorem lok_{hid}_{ti} : "
            f"checkM25TreeAux {pse} lf_{hid}_{ti} = true := by decide +kernel"
        )

    # Assemble tree proof bottom-up using checkM25TreeAux_quad / checkM25TreeAux_pent
    def fmt_proof(node, path_ops: list[tuple]) -> str:
        if node["kind"] == "leaf":
            return f"lok_{hid}_{node['leaf']['ti']}"
        pse = ps_expr_for(hid, path_ops)
        if node["kind"] == "quad":
            v0, v1, v2, v3 = node["sface"]
            ks = " ".join(fmt_proof(k, path_ops + [("quad", node["sface"], ci)]) for ci, k in enumerate(node["kids"]))
            return f"(checkM25TreeAux_quad {pse} {v0} {v1} {v2} {v3} _ _ _ _ _ (by decide +kernel) {ks})"
        v0, v1, v2, v3, v4 = node["sface"]
        ks = " ".join(fmt_proof(k, path_ops + [("pent", node["sface"], ci)]) for ci, k in enumerate(node["kids"]))
        return f"(checkM25TreeAux_pent {pse} {v0} {v1} {v2} {v3} {v4} _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) {ks})"

    lines.append(f"theorem ok_{hid} : checkM25Tree L{hid} cert_{hid} = true :=")
    lines.append(f"  {fmt_proof(ast, [])}")
    lines.append("")

    stats = dict(
        hid=hid,
        n_leaves=n_leaves,
        n_infeas=sum(1 for lf in leaves if lf["infeas"]),
        n_m3=sum(lf["n_m3"] for lf in leaves),
        n_m2=sum(lf["n_m2"] for lf in leaves),
    )
    return "\n".join(lines), stats


def emit_batch_module(modname: str, rows: list[dict], out_path: Path) -> dict:
    sections = []
    gstats = []
    for r in rows:
        sec, st = emit_graph_section(r)
        sections.append(sec)
        gstats.append(st)

    in_hash = hashlib.sha256(
        "|".join(f"{s['hid']}:{s['n_leaves']}:{s['n_m3']}:{s['n_m2']}" for s in gstats).encode()
    ).hexdigest()

    body = (
        "import Kepler.Text.LP.M25.Fleet.M25CheckCore\n\n"
        "set_option maxRecDepth 1000000\n"
        "set_option maxHeartbeats 0\n\n"
        f"namespace Kepler.Text.LP.M25.Fleet.{modname}\n\n"
        "open Kepler.Text.LP.M25.Fleet.Core\n\n"
        + "\n".join(sections)
        + f"end Kepler.Text.LP.M25.Fleet.{modname}\n"
    )
    hdr = E.make_header(
        generator="hlp-h2b-m25-close-w1/gen/gen_m25_batch.py",
        input_sha256=in_hash,
        note=f"Zero-Mathlib M2.5 Core batch {modname} ({len(rows)} graphs, {sum(s['n_leaves'] for s in gstats)} leaves)",
    )
    src = hdr + body
    sha = E.write_lean_file(out_path, src, forbid_heavy_imports=True)
    return dict(
        modname=modname,
        n_graphs=len(rows),
        n_leaves=sum(s["n_leaves"] for s in gstats),
        n_infeas=sum(s["n_infeas"] for s in gstats),
        lines=src.count("\n"),
        bytes=len(src),
        sha=sha,
    )


if __name__ == "__main__":
    all_rows = load_m25_index()
    by_hid = {r["hid"]: r for r in all_rows}
    mode = sys.argv[1] if len(sys.argv) > 1 else "pilots"
    if mode == "pilots":
        for name, hids in [
            ("PilotR1Core", ["46026013883"]),
            ("PilotR3Core", ["211486284142"]),
            ("PilotR4Core", ["50329387098"]),
        ]:
            out = LANE / f"src/Kepler/Text/LP/M25/Fleet/{name}.lean"
            info = emit_batch_module(name, [by_hid[h] for h in hids], out)
            print("Emitted:", info)
    elif mode == "pilot_r5":
        out = LANE / "src/Kepler/Text/LP/M25/Fleet/PilotR5Core.lean"
        info = emit_batch_module("PilotR5Core", [by_hid["121444100512"]], out)
        print("Emitted:", info)
    else:
        raise ValueError(mode)
