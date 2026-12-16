#!/usr/bin/env python3
"""Generate zero-Mathlib Core pilot/batch modules and thin Sound assembly modules
for P0, P3, R1, R3, and multi-record M3 batches (Batch20).

Uses:
- `decide +kernel` (1x kernel evaluation, skipping redundant elaborator eval)
- per-record `ok_i` theorems assembled into `batch_ok` in term mode (clears
  kernel WHNF cache between records -> flat < 300 MB RSS for arbitrary batch sizes!)
- `codegen/lib/emit.py` with `forbid_heavy_imports=True` on all Core modules.
"""
from __future__ import annotations

import hashlib
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LANE = Path(os.environ.get("LP_M3_WORK_DIR", str(HERE)))
sys.path.insert(0, str(REPO / "codegen" / "lib"))
sys.path.insert(0, str(REPO / "pipeline" / "lp"))
sys.path.insert(0, str(REPO / "lean" / "scripts" / "m05"))
sys.path.insert(0, str(HERE))

import emit as E  # noqa: E402
import gen_farkas as G  # noqa: E402
import m05gen as M  # noqa: E402
import gen_m3  # noqa: E402

M3_FAMS = sorted(gen_m3.ROOT97 | {"ineq106", "ineq119", "ineq120"})
FAM_CODE = {nm: i for i, nm in enumerate(M3_FAMS)}

VAR_TAG = {
    "ln": 0, "rho": 1, "yn": 2, "sol": 3, "tau": 4,
    "azim": 5, "azim2": 6, "azim3": 7,
    "rhazim": 8, "rhazim2": 9, "rhazim3": 10,
    "ye": 11, "y1": 12, "y2": 13, "y3": 14,
    "y4": 15, "y5": 16, "y6": 17, "y8": 18, "y9": 19,
}
NODE_OR_FACE_VARS = {"ln", "rho", "yn", "sol", "tau"}


def encode_var_key(var_key, H: G.Hyp) -> int:
    qty, idx = var_key
    tag = VAR_TAG[qty]
    if qty in NODE_OR_FACE_VARS:
        assert 0 <= idx < 32, (qty, idx)
        return tag + 32 * idx
    else:
        d = H.darts[idx]
        assert 0 <= d[0] < 32 and 0 <= d[1] < 32, d
        return tag + 32 * (d[0] + 32 * d[1])


def pack_m3_chunks(rows: list[tuple[int, int, int]], chunk_size: int = 16) -> tuple[int, list[tuple[int, int]]]:
    max_mult = max((m for _, _, m in rows), default=0)
    mw = max(1, max_mult.bit_length())
    mw = ((mw + 3) // 4) * 4
    chunks: list[tuple[int, int]] = []
    for start in range(0, len(rows), chunk_size):
        seg = rows[start:start + chunk_size]
        word = 0
        shift = 0
        for fcode, idx, mult in seg:
            assert 0 <= fcode < 128, fcode
            assert 0 <= idx < 256, idx
            assert 0 <= mult < (1 << mw), (mult, mw)
            word |= (fcode << shift)
            shift += 7
            word |= (idx << shift)
            shift += 8
            word |= (mult << shift)
            shift += mw
        chunks.append((len(seg), word))
    return mw, chunks


def extract_record(dat: str, gi: int, ti: int, allow_m2: bool = False) -> dict:
    entry = M.cached_dat(dat)[gi]
    core = M.core_of(entry, ti)
    meta = core["meta"]
    assert meta["ok_resid"], f"Residual check failed for {dat} #{gi} t{ti}"
    assert meta["rhs_sum"] < 12 * meta["v"], f"Bound failed for {dat} #{gi} t{ti}"
    t = core["t"]
    faces = t["faces"]
    p = t["prec"]
    H = G.Hyp(faces)

    m3_rows: list[tuple[int, int, int]] = []
    extra_rows: list[tuple[int, str, int, list[tuple[int, bool, int]], bool, int]] = []
    row_i = 0
    for sec in ("cons", "tgts", "bnds"):
        for nm, idxs, mults in t[sec]:
            for k, m in zip(idxs, mults):
                m_int = int(m)
                if nm in FAM_CODE:
                    if m_int > 0:
                        m3_rows.append((FAM_CODE[nm], int(k), m_int))
                else:
                    assert allow_m2, f"Unexpected non-M3 family {nm} in {dat} #{gi} t{ti}"
                    if m_int > 0:
                        r_dict = core["rows"][row_i]
                        rhs_int = int(core["rhs"][row_i])
                        terms = [
                            (encode_var_key(vk, H), int(c) < 0, abs(int(c)))
                            for vk, c in r_dict.items()
                            if c != 0
                        ]
                        extra_rows.append((m_int, nm, int(k), terms, rhs_int < 0, abs(rhs_int)))
                row_i += 1

    mw, chunks = pack_m3_chunks(m3_rows, chunk_size=16)
    return dict(
        hid=t["hid"],
        ti=ti,
        dat=dat,
        gi=gi,
        p=p,
        faces=faces,
        mw=mw,
        chunks=chunks,
        n_m3_rows=len(m3_rows),
        n_total_rows=meta["n_rows"],
        nnz=meta["nnz"],
        extra=extra_rows,
    )


def fmt_faces(faces: list[list[int]]) -> str:
    return "[" + ", ".join("[" + ", ".join(map(str, f)) + "]" for f in faces) + "]"


def fmt_chunks(chunks: list[tuple[int, int]]) -> str:
    items = [f"({cnt}, 0x{w:x})" for cnt, w in chunks]
    out = ["["]
    for i in range(0, len(items), 4):
        sep = "," if i + 4 < len(items) else ""
        out.append("    " + ", ".join(items[i:i + 4]) + sep)
    out.append("  ]")
    return "\n".join(out)


def fmt_extra(extra: list[tuple[int, str, int, list[tuple[int, bool, int]], bool, int]]) -> str:
    if not extra:
        return "[]"
    out = ["["]
    for i, (m_int, _nm, _k, terms, rneg, rmag) in enumerate(extra):
        t_s = "[" + ", ".join(
            f"({k}, {'true' if neg else 'false'}, {mag})" for k, neg, mag in terms
        ) + "]"
        sep = "," if i + 1 < len(extra) else ""
        out.append(f"    ({m_int}, {t_s}, {'true' if rneg else 'false'}, {rmag}){sep}")
    out.append("  ]")
    return "\n".join(out)


def emit_m3_core_module(modname: str, recs: list[dict], out_path: Path) -> str:
    in_hash = hashlib.sha256(
        "|".join(f"{r['hid']}_t{r['ti']:04d}:{r['p']}:{r['n_m3_rows']}" for r in recs).encode()
    ).hexdigest()
    header = E.make_header(
        "hlp-h3-s2-m3batch-w1/gen/gen_m3_batch.py",
        in_hash,
        f"Zero-Mathlib M3 Core certificate module ({len(recs)} record(s), decide +kernel)",
    )
    L = [header.rstrip()]
    L += [
        "import Kepler.Text.LP.M3.M3CheckCore",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "",
        f"namespace {modname}",
        "",
        "open Kepler.Text.LP.M3.Core",
        "",
    ]
    if len(recs) == 1:
        r = recs[0]
        L += [
            f"/-- Record `{r['hid']}_t{r['ti']:04d}` ({r['dat']} #{r['gi']}, p={r['p']}, "
            f"{r['n_m3_rows']} rows, {r['nnz']} nnz). -/",
            "noncomputable def rec : M3Record where",
            f"  faces := {fmt_faces(r['faces'])}",
            f"  p := {r['p']}",
            f"  mw := {r['mw']}",
            f"  chunks := {fmt_chunks(r['chunks'])}",
            "",
            "theorem rec_ok : checkM3Record rec = true := by decide +kernel",
            "",
            "#print axioms rec_ok",
            "",
        ]
    else:
        for i, r in enumerate(recs):
            L += [
                f"/-- [{i}] `{r['hid']}_t{r['ti']:04d}` ({r['dat']} #{r['gi']}, p={r['p']}, "
                f"{r['n_m3_rows']} rows, {r['nnz']} nnz). -/",
                f"noncomputable def rec{i} : M3Record where",
                f"  faces := {fmt_faces(r['faces'])}",
                f"  p := {r['p']}",
                f"  mw := {r['mw']}",
                f"  chunks := {fmt_chunks(r['chunks'])}",
                "",
                f"theorem ok{i} : checkM3Record rec{i} = true := by decide +kernel",
                "",
            ]
        names = ", ".join(f"rec{i}" for i in range(len(recs)))
        oks = ", ".join(f"ok{i}" for i in range(len(recs)))
        L += [
            f"noncomputable def batchRecs : List M3Record := [{names}]",
            "",
            "theorem batch_ok : checkM3Batch batchRecs = true := by",
            f"  simp only [checkM3Batch, batchRecs, List.all_cons, List.all_nil, Bool.and_true, {oks}]",
            "",
            "#print axioms batch_ok",
            "",
        ]
    L.append(f"end {modname}")
    src = "\n".join(L) + "\n"
    return E.write_lean_file(
        out_path, src, max_lines=2000, require_header=True, forbid_heavy_imports=True
    )


def emit_m25_core_module(modname: str, recs: list[dict], out_path: Path) -> str:
    in_hash = hashlib.sha256(
        "|".join(f"{r['hid']}_t{r['ti']:04d}:{r['p']}:{r['n_total_rows']}" for r in recs).encode()
    ).hexdigest()
    header = E.make_header(
        "hlp-h3-s2-m3batch-w1/gen/gen_m3_batch.py",
        in_hash,
        f"Zero-Mathlib M2.5 Core multi-leaf certificate module ({len(recs)} leaves, decide +kernel)",
    )
    L = [header.rstrip()]
    L += [
        "import Kepler.Text.LP.M3.M3CheckCore",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "",
        f"namespace {modname}",
        "",
        "open Kepler.Text.LP.M3.Core",
        "",
    ]
    for r in recs:
        ti = r["ti"]
        L += [
            f"/-- Leaf `t{ti:04d}` of `{r['hid']}` (p={r['p']}, {r['n_m3_rows']} M3 + {len(r['extra'])} M2 rows, {r['nnz']} nnz). -/",
            f"noncomputable def rec_t{ti} : M3Record where",
            f"  faces := {fmt_faces(r['faces'])}",
            f"  p := {r['p']}",
            f"  mw := {r['mw']}",
            f"  chunks := {fmt_chunks(r['chunks'])}",
            "",
            f"noncomputable def extra_t{ti} : List ExtraRow :=",
            f"  {fmt_extra(r['extra'])}",
            "",
            f"theorem ok_t{ti} : checkM25Leaf rec_t{ti} extra_t{ti} = true := by decide +kernel",
            "",
        ]
    L += [
        f"#print axioms ok_t{recs[0]['ti']}",
        f"#print axioms ok_t{recs[-1]['ti']}",
        "",
        f"end {modname}",
    ]
    src = "\n".join(L) + "\n"
    return E.write_lean_file(
        out_path, src, max_lines=2000, require_header=True, forbid_heavy_imports=True
    )


def emit_m3_sound_module(modname: str, core_mod: str, recs: list[dict], out_path: Path) -> str:
    in_hash = hashlib.sha256(f"{core_mod}:{len(recs)}".encode()).hexdigest()
    header = E.make_header(
        "hlp-h3-s2-m3batch-w1/gen/gen_m3_batch.py",
        in_hash,
        f"Thin Sound assembly for {core_mod} (0 hypotheses, pure Standard Three)",
    )
    L = [header.rstrip()]
    L += [
        f"import {core_mod}",
        "import Kepler.Text.LP.M3.M3CheckSound",
        "",
        "set_option maxHeartbeats 1000000",
        "",
        f"namespace {modname}",
        "",
        "open Kepler.Text.LP Kepler.Text.LP.G5",
        "open Kepler.Text.LP.GeoCore.ModelR2",
        "open Kepler.Text.LP.M3.Core Kepler.Text.LP.M3.Sound",
        f"open {core_mod}",
        "",
    ]
    if len(recs) == 1:
        r = recs[0]
        L += [
            f"/-- **Unconditional M3 graph certificate** for `{r['hid']}_t{r['ti']:04d}` (0 extra hypotheses!). -/",
            "theorem certified : LpGraphCertifiedR2 ⟨rec.faces⟩ :=",
            "  checkM3Record_sound rec rec_ok",
            "",
            "/-- Direct `TreeOKR2` terminal certificate for `LpArchiveCertifiedR2`. -/",
            "theorem treeOK (bc cg term) :",
            "    TreeOKR2 bc cg ⟨rec.faces⟩ (fun P => MainSatX ⟨rec.faces⟩ P) (.terminal term) :=",
            "  checkM3Record_treeOKR2 rec rec_ok bc cg term",
            "",
            "#print axioms certified",
            "#print axioms treeOK",
            "",
        ]
    else:
        L += [
            f"/-- **Unconditional M3 batch certificate** ({len(recs)} graphs, 0 extra hypotheses!). -/",
            "theorem batch_certified : ∀ r ∈ batchRecs, LpGraphCertifiedR2 ⟨r.faces⟩ :=",
            "  checkM3Batch_sound batchRecs batch_ok",
            "",
        ]
        for i, _r in enumerate(recs):
            L += [
                f"theorem cert_{i} : LpGraphCertifiedR2 ⟨rec{i}.faces⟩ :=",
                f"  checkM3Record_sound rec{i} ok{i}",
            ]
        L += [
            "",
            "#print axioms batch_certified",
            "#print axioms cert_0",
            f"#print axioms cert_{len(recs) - 1}",
            "",
        ]
    L.append(f"end {modname}")
    src = "\n".join(L) + "\n"
    return E.write_lean_file(
        out_path, src, max_lines=2000, require_header=True, forbid_heavy_imports=False
    )


def emit_m25_sound_module(modname: str, core_mod: str, recs: list[dict], out_path: Path) -> str:
    in_hash = hashlib.sha256(f"{core_mod}:{len(recs)}".encode()).hexdigest()
    header = E.make_header(
        "hlp-h3-s2-m3batch-w1/gen/gen_m3_batch.py",
        in_hash,
        f"Thin Sound assembly for M2.5 multi-leaf {core_mod} (0 RecordFacts, 0 hasm, 0 hbox119/120)",
    )
    L = [header.rstrip()]
    L += [
        f"import {core_mod}",
        "import Kepler.Text.LP.M3.M3CheckSound",
        "",
        "set_option maxHeartbeats 1000000",
        "",
        f"namespace {modname}",
        "",
        "open Kepler.Text.LP Kepler.Text.LP.G5",
        "open Kepler.Text.LP.GeoCore.ModelR2",
        "open Kepler.Text.LP.M3.Core Kepler.Text.LP.M3.Sound",
        f"open {core_mod}",
        "",
    ]
    for r in recs:
        ti = r["ti"]
        L += [
            f"/-- Leaf `t{ti:04d}` of `{r['hid']}`: 0 RecordFacts, 0 hasm, 0 hbox119/120; only genuine M2 extra rows. -/",
            f"theorem leaf_t{ti} (P : LpPointX) (hpos : NonnegX P)",
            f"    (hM : ModelSatR2 ⟨rec_t{ti}.faces⟩ true P)",
            f"    (hextra : ExtraRowsSat P extra_t{ti})",
            f"    (hmain : MainSatX ⟨rec_t{ti}.faces⟩ P) : False :=",
            f"  checkM25Leaf_sound rec_t{ti} extra_t{ti} ok_t{ti} P hpos hM hextra hmain",
            "",
        ]
    L += [
        f"#print axioms leaf_t{recs[0]['ti']}",
        f"#print axioms leaf_t{recs[-1]['ti']}",
        "",
        f"end {modname}",
    ]
    src = "\n".join(L) + "\n"
    return E.write_lean_file(
        out_path, src, max_lines=2000, require_header=True, forbid_heavy_imports=False
    )


def main() -> None:
    src_dir = LANE / "src/Kepler/Text/LP/M3/Pilots"
    src_dir.mkdir(parents=True, exist_ok=True)

    p0 = extract_record("easy_4.dat", 58, 0, allow_m2=False)
    emit_m3_core_module("Kepler.Text.LP.M3.Pilots.P0Core", [p0], src_dir / "P0Core.lean")
    emit_m3_sound_module("Kepler.Text.LP.M3.Pilots.P0Sound", "Kepler.Text.LP.M3.Pilots.P0Core", [p0], src_dir / "P0Sound.lean")

    p3 = extract_record("easy_6.dat", 320, 0, allow_m2=False)
    emit_m3_core_module("Kepler.Text.LP.M3.Pilots.P3Core", [p3], src_dir / "P3Core.lean")
    emit_m3_sound_module("Kepler.Text.LP.M3.Pilots.P3Sound", "Kepler.Text.LP.M3.Pilots.P3Core", [p3], src_dir / "P3Sound.lean")

    r1_recs = [extract_record("easy_1.dat", 2, ti, allow_m2=True) for ti in range(5)]
    emit_m25_core_module("Kepler.Text.LP.M3.Pilots.R1Core", r1_recs, src_dir / "R1Core.lean")
    emit_m25_sound_module("Kepler.Text.LP.M3.Pilots.R1Sound", "Kepler.Text.LP.M3.Pilots.R1Core", r1_recs, src_dir / "R1Sound.lean")

    r3_recs = [extract_record("easy_15.dat", 409, ti, allow_m2=True) for ti in range(11)]
    emit_m25_core_module("Kepler.Text.LP.M3.Pilots.R3Core", r3_recs, src_dir / "R3Core.lean")
    emit_m25_sound_module("Kepler.Text.LP.M3.Pilots.R3Sound", "Kepler.Text.LP.M3.Pilots.R3Core", r3_recs, src_dir / "R3Sound.lean")

    m3_tsv = Path(os.environ.get("LP_M3_GRAPHS_TSV", str(LANE / "work/m3_graphs.tsv")))
    e6_rows = [l.split("\t") for l in m3_tsv.read_text().splitlines()[1:] if l.split("\t")[2] == "easy_6.dat"]
    chosen = [("easy_6.dat", 320, 0)]
    for r in e6_rows:
        gi = int(r[3])
        if gi != 320:
            chosen.append(("easy_6.dat", gi, 0))
        if len(chosen) >= 20:
            break
    b20_recs = [extract_record(dat, gi, ti, allow_m2=False) for dat, gi, ti in chosen]
    emit_m3_core_module("Kepler.Text.LP.M3.Pilots.Batch20Core", b20_recs, src_dir / "Batch20Core.lean")
    emit_m3_sound_module("Kepler.Text.LP.M3.Pilots.Batch20Sound", "Kepler.Text.LP.M3.Pilots.Batch20Core", b20_recs, src_dir / "Batch20Sound.lean")
    print("Re-emitted all 5 pilots (v2 pure-Nat PNTree + decide +kernel).")


if __name__ == "__main__":
    main()
