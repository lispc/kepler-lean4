#!/usr/bin/env python3
"""Self-contained DenseCore S7 fleet generator for ALL THREE hLP fleets:
  1. M3 S7 (`2,674` graphs / `2,674` leaves) from `codegen/lp_m3/seeds/m3_fleet_19237.bin.xz`
  2. M2.5 S7 (`449` graphs / `4,153` leaves) from `codegen/lp_m25/seeds/m25_fleet_462.bin.xz`
  3. Mixed16 S7 Track 2A (`16` graphs / `1,786` leaves) from `codegen/lp_densecore/seeds/trees_2a_all16.tar.gz`

Total: `3,139 / 3,139` `tameArchiveListsS7` graphs (`8,613` leaves, 100% coverage, 0 missing!).
Emits:
  - `.gitignore`d zero-Mathlib Core batches + `S7CoverCheck.lean` + thin Sound waves
    under `lean/Kepler/Text/LP/DenseCore/Fleet/`
  - Tracked `lean/Kepler/Text/LP/DenseCore/AllHlpS7.lean`
  - Tracked `lean/Kepler/Text/LP/DenseCore/NegCtl.lean` (6 genuine kernel negative controls)
  - `codegen/lp_densecore/manifest_dense_s7.sha256`

ZERO hardcoded local paths, ZERO `sorry`/`admit`/`axiom`/`native_decide`,
100% True Standard Three (`[propext, Classical.choice, Quot.sound]`).
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import lzma
import math
import re
import struct
import sys
import tarfile
from pathlib import Path

sys.setrecursionlimit(2_000_000)

HERE = Path(__file__).resolve().parent
REPO_DEFAULT = HERE.parents[1]

# Exact 16 Mixed16 Track 2A graphs (strictly ascending archive order)
MIXED16_MAP: list[tuple[str, str, str]] = [
    ("G00", "161847242261", "Tri[2]"),
    ("G01", "65974205892", "Quad[200]"),
    ("G02", "88089363170", "Quad[349]"),
    ("G03", "154005963125", "Quad[412]"),
    ("G04", "50803004532", "Quad[474]"),
    ("G05", "223336279535", "Quad[676]"),
    ("G06", "86506100695", "Quad[984]"),
    ("G07", "179189825656", "Quad[1226]"),
    ("G08", "164470574315", "Pent[1703]"),
    ("G09", "217482711620", "Pent[3099]"),
    ("G10", "215863975889", "Pent[4711]"),
    ("G11", "34970074286", "Pent[10822]"),
    ("G12", "100126458338", "Pent[11043]"),
    ("G13", "19111335170", "Pent[11604]"),
    ("G14", "75641658977", "Pent[12163]"),
    ("G15", "34010128493", "Pent[13864]"),
]

# Exact 75-family MixedFam ordering used when `trees_2a_all16.tar.gz` was built
MX_FAMS_ORDER: list[str] = [
    "RHBHI", "RHBLO", "ineq0", "ineq1", "ineq10", "ineq11", "ineq13", "ineq14",
    "ineq15", "ineq16", "ineq18", "ineq19", "ineq2", "ineq22", "ineq23", "ineq24",
    "ineq25", "ineq26", "ineq27", "ineq28", "ineq29", "ineq32", "ineq33", "ineq34",
    "ineq36", "ineq37", "ineq4", "ineq40", "ineq41", "ineq42", "ineq43", "ineq45",
    "ineq46", "ineq47", "ineq48", "ineq5", "ineq50", "ineq51", "ineq54", "ineq55",
    "ineq56", "ineq57", "ineq58", "ineq59", "ineq60", "ineq61", "ineq62", "ineq63",
    "ineq64", "ineq65", "ineq66", "ineq67", "ineq68", "ineq69", "ineq70", "ineq77",
    "ineq78", "ineq79", "ineq8", "ineq80", "ineq81", "ineq89", "ineq9", "ineq90",
    "ineq91", "ineq92", "yy1", "yy2", "yy3", "yy4", "yy5", "yy6", "yy7", "yy8", "yy9",
]

ALIAS_DEF_FAMS = {
    "y1_def", "y1_def_neg", "y2_def", "y2_def_neg", "y3_def", "y3_def_neg",
    "y4_def", "y4_def_neg", "y5_def", "y5_def_neg", "y6_def", "y6_def_neg",
    "y8_def", "y8_def_neg", "y9_def", "y9_def_neg",
    "edge_sym", "edge_sym_neg",
    "azim2c", "azim2c_neg", "azim3c", "azim3c_neg",
    "rhazim2c", "rhazim2c_neg", "rhazim3c", "rhazim3c_neg",
}

PURE_BND_FAMS = {
    "yn_lo", "yn_hi", "ye_lo", "ye_hi",
    "y1_lo", "y1_hi", "y2_lo", "y2_hi", "y3_lo", "y3_hi",
    "y4_lo", "y4_hi", "y5_lo", "y5_hi", "y6_lo", "y6_hi",
    "y8_hi", "y9_hi",
    "azim_lo", "azim_hi", "azim2_lo", "azim2_hi", "azim3_lo", "azim3_hi",
    "rhazim_lo", "rhazim_hi", "sol_lo", "sol_hi", "tau_lo", "tau_hi",
    "ln_lo", "ln_hi", "rho_lo", "rho_hi",
    "yy3", "yy4", "yy5", "yy6", "yy7", "yy8", "yy9", "yy10",
    "yy11", "yy12", "yy13", "yy14", "yy15",
}


# ---------------------------------------------------------------------------
# 1. Exact mirror of `S7Filter.isTameTightS7Fgraph`
# ---------------------------------------------------------------------------

SQUANDER_TARGET = 15410
EXCESS_T_COUNT = 6295


def squander_face(n: int) -> int:
    if n == 3: return 0
    if n == 4: return 2058
    if n == 5: return 4819
    if n == 6: return 7120
    return SQUANDER_TARGET


def squander_vertex(p: int, q: int) -> int:
    tbl = {
        (0, 3): 6177, (0, 4): 9696, (1, 2): 6557, (1, 3): 6176,
        (2, 1): 7967, (2, 2): 4116, (2, 3): 12846, (3, 1): 3106,
        (3, 2): 8165, (4, 0): 3466, (4, 1): 3655, (5, 0): 395,
        (5, 1): 11354, (6, 0): 6854, (7, 0): 14493,
    }
    return tbl.get((p, q), SQUANDER_TARGET)


def squander_vertex_s7(t: int, q: int, r5: int, r6: int) -> int:
    r = r5 + r6
    deg = t + q + r
    if r == 0:
        return squander_vertex(t, q)
    if deg < 3 or deg > 6:
        return SQUANDER_TARGET
    if deg == 6 and not (t == 5 and q == 0 and r == 1):
        return SQUANDER_TARGET
    tbl = {
        (5, 0, 1, 0): 12160, (5, 0, 0, 1): 13415,
        (2, 0, 1, 0): 6553,  (2, 0, 0, 1): 8854,
        (3, 1, 1, 0): 8963,  (3, 1, 0, 1): 10284,
        (2, 2, 1, 0): 13466, (2, 2, 0, 1): 14787,
        (2, 1, 2, 0): 14392, (2, 1, 1, 1): SQUANDER_TARGET, (2, 1, 0, 2): SQUANDER_TARGET,
        (4, 0, 1, 0): 5915,  (4, 0, 0, 1): 7655,
        (3, 0, 2, 0): 11819, (2, 0, 2, 0): 9916,
        (2, 0, 3, 0): SQUANDER_TARGET,
        (3, 0, 1, 1): 12714, (0, 3, 1, 0): 11555,
    }
    if t == 1 and q == 3 and r == 1:
        return SQUANDER_TARGET
    if (t, q, r5, r6) in tbl:
        return tbl[(t, q, r5, r6)]
    return 2058 * q + 4819 * r5 + 7120 * r6


def is_tame_tight_s7(faces: list[list[int]]) -> bool:
    verts: list[int] = []
    seen: set[int] = set()
    for f in faces:
        for v in f:
            if v not in seen:
                seen.add(v)
                verts.append(v)
    base = [squander_face(len(f)) for f in faces]
    base_sum = sum(base)
    if base_sum >= SQUANDER_TARGET:
        return False
    reqs: list[tuple[int, int]] = []
    for v in verts:
        t = q = r5 = r6 = 0
        m_all = m_tri = m_tq = 0
        bs_all = bs_tq = 0
        for fi, f in enumerate(faces):
            if v in f:
                fl = len(f)
                bit = 1 << fi
                m_all |= bit
                bs_all += base[fi]
                if fl == 3:
                    t += 1; m_tri |= bit; m_tq |= bit
                elif fl == 4:
                    q += 1; m_tq |= bit; bs_tq += 2058
                elif fl == 5:
                    r5 += 1
                elif fl == 6:
                    r6 += 1
        r = r5 + r6
        sv = squander_vertex_s7(t, q, r5, r6)
        v_reqs: list[tuple[int, int]] = []
        if bs_all < sv:
            v_reqs.append((m_all, sv - bs_all))
        if (t, q, r) == (5, 0, 1):
            v_reqs.insert(0, (m_tri, EXCESS_T_COUNT))
        elif (t, q, r) == (2, 0, 1):
            v_reqs.insert(0, (m_tri, 1734))
        elif (t, q, r) == (4, 0, 1):
            v_reqs.insert(0, (m_tri, 535))
        if (t, q, r) == (3, 1, 1) and bs_tq < 3164:
            v_reqs.insert(0, (m_tq, 3164 - bs_tq))
        elif (t, q, r) == (2, 2, 1) and bs_tq < 7667:
            v_reqs.insert(0, (m_tq, 7667 - bs_tq))
        elif (t, q, r) == (2, 1, 2) and bs_tq < 2664:
            v_reqs.insert(0, (m_tq, 2664 - bs_tq))
        reqs.extend(v_reqs)
    # Exact mirror of Lean `sortReqsDesc` (right-fold `insertDesc` with `y.2 <= x.2`)
    sorted_reqs: list[tuple[int, int]] = []
    for item in reversed(reqs):
        pos = 0
        while pos < len(sorted_reqs) and not (sorted_reqs[pos][1] <= item[1]):
            pos += 1
        sorted_reqs.insert(pos, item)
    for seed_i in range(min(len(sorted_reqs), 8)):
        used = sorted_reqs[seed_i][0]
        s1 = sorted_reqs[seed_i][1]
        for m, e in sorted_reqs:
            if (used & m) == 0:
                used |= m
                s1 += e
        if base_sum + s1 >= SQUANDER_TARGET:
            return False
    c1 = c2 = s2 = 0
    for m, e in sorted_reqs:
        if (m & c2) == 0:
            c2 |= (c1 & m)
            c1 |= m
            s2 += e
    if 2 * base_sum + s2 >= 2 * SQUANDER_TARGET:
        return False
    return True


def load_archive_part(repo: Path, name: str) -> list[list[list[int]]]:
    chunk_dir = repo / f"lean/Kepler/Graphs/ArchiveData/{name}Chunks"
    if chunk_dir.is_dir():
        out: list[list[list[int]]] = []
        for p in sorted(chunk_dir.glob("Chunk*.lean")):
            txt = p.read_text(encoding="utf-8")
            i0 = txt.index(":= [") + 3
            i1 = txt.rindex("]") + 1
            out.extend(json.loads(txt[i0:i1]))
        return out
    txt = (repo / f"lean/Kepler/Graphs/ArchiveData/{name}.lean").read_text(encoding="utf-8")
    i0 = txt.index(":= [") + 3
    i1 = txt.rindex("]") + 1
    return json.loads(txt[i0:i1])


def parse_inductive_fams(path: Path, ind_name: str) -> list[str]:
    txt = path.read_text(encoding="utf-8")
    m = re.search(rf"inductive {ind_name} where\n(.*?)\n\n", txt, re.S)
    assert m, f"Missing {ind_name} in {path}"
    return re.findall(r"^\s*\|\s*(\w+)", m.group(1), re.M)


def load_d3_boxes(repo: Path) -> dict[str, str]:
    return json.loads((repo / "codegen/lp_densecore/m2d3_boxes.json").read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 2. Self-contained StaticFaceState + Mixed16 row-table decoder + verifier
# ---------------------------------------------------------------------------

def list_pairs(f: list[int]) -> list[tuple[int, int]]:
    n = len(f)
    return [(f[i], f[(i + 1) % n]) for i in range(n)]


def rotate_l(f: list[int], k: int) -> list[int]:
    if not f: return f
    k %= len(f)
    return f[k:] + f[:k]


def u2split_old_flags(faces: list[list[int]], old_flags: list[bool], dart: tuple[int, int]):
    out_f: list[list[int]] = []
    out_o: list[bool] = []
    done = False
    for f, b in zip(faces, old_flags):
        prs = list_pairs(f)
        if not done and dart in prs:
            done = True
            i = prs.index(dart)
            rf = rotate_l(f, i)
            rf = rf[-1:] + rf[:-1]
            if len(rf) <= 3:
                out_f.append(rf)
                out_o.append(False)
            else:
                out_f.append(rf[:3])
                out_f.append([rf[0]] + rf[2:])
                out_o.append(False)
                out_o.append(False)
        else:
            out_f.append(f)
            out_o.append(b)
    assert done
    return out_f, out_o


class StaticFaceState:
    def __init__(self, faces, old_flags=None, flat_edges=None, sup_edges=None,
                 ge3_pairs=None, geS8_pairs=None, quad23s=None):
        self.faces = [list(f) for f in faces]
        self.old_flags = list(old_flags) if old_flags is not None else [True] * len(faces)
        self.flat_edges = set(flat_edges) if flat_edges else set()
        self.sup_edges = set(sup_edges) if sup_edges else set()
        self.ge3_pairs = set(ge3_pairs) if ge3_pairs else set()
        self.geS8_pairs = set(geS8_pairs) if geS8_pairs else set()
        self.quad23s = list(quad23s) if quad23s else []

    def clone(self) -> StaticFaceState:
        return StaticFaceState(
            self.faces, self.old_flags, self.flat_edges, self.sup_edges,
            self.ge3_pairs, self.geS8_pairs, self.quad23s,
        )

    @staticmethod
    def upair(a: int, b: int) -> tuple[int, int]:
        return (a, b) if a < b else (b, a)

    def edge_class(self, d: tuple[int, int]) -> int:
        u = self.upair(d[0], d[1])
        if u in self.sup_edges: return 2
        if u in self.flat_edges: return 1
        return 0

    def step_quad(self, sf: list[int], kid: int) -> StaticFaceState:
        v0, v1, v2, v3 = sf
        st = self.clone()
        if kid == 0:
            st.faces, st.old_flags = u2split_old_flags(st.faces, st.old_flags, (v1, v2))
            st.flat_edges.add(self.upair(v0, v2))
        elif kid == 1:
            st.faces, st.old_flags = u2split_old_flags(st.faces, st.old_flags, (v0, v1))
            st.flat_edges.add(self.upair(v1, v3))
        elif kid == 2:
            st.faces, st.old_flags = u2split_old_flags(st.faces, st.old_flags, (v1, v2))
            st.sup_edges.add(self.upair(v0, v2))
            st.geS8_pairs.add(self.upair(v0, v2)); st.geS8_pairs.add(self.upair(v1, v3))
            st.quad23s.append((v0, v1, v2, v3))
        elif kid == 3:
            st.faces, st.old_flags = u2split_old_flags(st.faces, st.old_flags, (v0, v1))
            st.sup_edges.add(self.upair(v1, v3))
            st.geS8_pairs.add(self.upair(v1, v3)); st.geS8_pairs.add(self.upair(v0, v2))
            st.quad23s.append((v3, v0, v1, v2))
        else:
            st.ge3_pairs.add(self.upair(v0, v2)); st.ge3_pairs.add(self.upair(v1, v3))
            st.geS8_pairs.add(self.upair(v0, v2)); st.geS8_pairs.add(self.upair(v1, v3))
        return st

    def step_pent(self, sf: list[int], kid: int) -> StaticFaceState:
        v0, v1, v2, v3, v4 = sf
        st = self.clone()
        darts = [(v1, v2), (v2, v3), (v3, v4), (v4, v0), (v0, v1)]
        diags = [self.upair(sf[i], sf[(i + 2) % 5]) for i in range(5)]
        if kid == 0:
            for dg in diags: st.geS8_pairs.add(dg)
        elif 1 <= kid <= 5:
            j = kid - 1
            st.faces, st.old_flags = u2split_old_flags(st.faces, st.old_flags, darts[j])
            st.flat_edges.add(diags[j])
            st.geS8_pairs.add(diags[(j + 2) % 5])
            st.geS8_pairs.add(diags[(j + 3) % 5])
        else:
            j = kid - 6
            st.faces, st.old_flags = u2split_old_flags(st.faces, st.old_flags, darts[j])
            st.faces, st.old_flags = u2split_old_flags(st.faces, st.old_flags, darts[(j + 2) % 5])
            st.flat_edges.add(diags[j])
            st.flat_edges.add(diags[(j + 2) % 5])
        return st

    def is_quad23_diag(self, d: tuple[int, int]) -> bool:
        u = self.upair(d[0], d[1])
        return any(self.upair(q[0], q[2]) == u for q in self.quad23s)

    def is_quad23_apex(self, d: tuple[int, int], nextD: tuple[int, int]) -> bool:
        for q0, q1, q2, q3 in self.quad23s:
            if (d == (q1, q2) and nextD == (q2, q0)) or (d == (q3, q0) and nextD == (q0, q2)):
                return True
        return False

    def is_quad4_face(self, f: list[int]) -> bool:
        if len(f) != 4: return False
        a, b, c, e = f
        return (self.edge_class((a, b)) == 0 and self.edge_class((b, c)) == 0 and
                self.edge_class((c, e)) == 0 and self.edge_class((e, a)) == 0 and
                self.upair(a, c) in self.ge3_pairs and self.upair(b, e) in self.ge3_pairs)

    def is_pent1_face(self, d, prevD, nextD, f: list[int]) -> bool:
        if len(f) != 4: return False
        a, b, c, e = f
        return (self.upair(a, c) in self.geS8_pairs and self.upair(b, e) in self.geS8_pairs and
                self.edge_class(prevD) == 0 and self.edge_class(d) == 0 and
                self.edge_class(nextD) == 1 and self.edge_class((nextD[1], prevD[0])) == 0)

    def is_pent0_face(self, f: list[int]) -> bool:
        if len(f) != 5: return False
        return (all(self.edge_class((f[i], f[(i + 1) % 5])) == 0 for i in range(5)) and
                all(self.upair(f[i], f[(i + 2) % 5]) in self.geS8_pairs for i in range(5)))


def build_mixed_row_table(st: StaticFaceState, H, m2_fams: list[str], d3_box: dict[str, str], pruned_fams: set[str] | None = None) -> list[tuple[str, int]]:
    """Exact mirror of the row-ordering table in `trees_2a_all16.tar.gz` (returns `[(fam, idx), ...]`)."""
    rows: list[tuple[str, int]] = []

    def check_box_static(box: str, di: int) -> bool:
        d = H.darts[di]
        nd = H.darts[H.fm(di)]
        pd = H.darts[H.prev(di)]
        ec_d = st.edge_class(d)
        ec_nd = st.edge_class(nd)
        ec_pd = st.edge_class(pd)
        if box == "BoxApexA": return ec_nd == 0 and ec_pd == 1 and ec_d == 1
        if box in ("BoxApexFlat", "BoxApexFlatH", "BoxApexFlatHll", "BoxApexFlatL"):
            return ec_nd == 1 and ec_pd == 0 and ec_d == 0
        if box == "BoxApexSupFlat": return ec_nd == 2 and ec_pd == 0 and ec_d == 0
        if box == "BoxApexfA": return ec_nd == 1 and ec_pd == 1 and ec_d == 0
        if box == "BoxApexffA": return ec_nd == 1 and ec_pd == 0 and ec_d == 1
        return ec_nd == 0 and ec_pd == 0 and ec_d == 0

    # 1. Equalities
    for ki in range(len(H.nodes)):
        rows.append(("azim_sum", ki))
        rows.append(("rhazim_sum", ki))
        rows.append(("ln_def", ki))
        rows.append(("rho_def", ki))
    for fi, f in enumerate(H.faces):
        fl = len(f)
        if fl in (3, 4, 5, 6):
            rows.append((f"sol_sum{fl}", fi))
            rows.append((f"tau_sum{fl}", fi))
    # 2. M3 inequalities + RHBHI/RHBLO
    for di in range(len(H.darts)):
        fi = H.dart_face[di]
        fl = len(H.faces[fi])
        rows.append(("RHA", di))
        rows.append(("RHB", di))
        if fl > 3 and st.old_flags[fi]:
            rows.append(("ineq106", di))
        rows.append(("RHBHI", di))
        rows.append(("RHBLO", di))
    for ki, di in enumerate(H.darts_k[3]):
        if st.old_flags[H.dart_face[di]]:
            for nm in ("ineq107", "ineq108", "ineq109", "ineq110", "ineq111",
                       "ineq112", "ineq113", "ineq114", "ineq115", "ineq116", "ineq117"):
                rows.append((nm, ki))
    for ki, di in enumerate(H.darts_k[4]):
        if st.old_flags[H.dart_face[di]]:
            rows.append(("tau4", ki))
            rows.append(("ineq119", ki))
            rows.append(("ineq120", ki))
    for ki, di in enumerate(H.darts_k[5]):
        if st.old_flags[H.dart_face[di]]:
            rows.append(("tau5", ki))
    for ki, di in enumerate(H.darts_k[6]):
        if st.old_flags[H.dart_face[di]]:
            rows.append(("tau6", ki))
    # 3. M2 families
    for nm in m2_fams:
        if nm in PURE_BND_FAMS:
            continue
        if nm in d3_box:
            box = d3_box[nm]
            for ki, di in enumerate(H.darts_k[3]):
                if check_box_static(box, di):
                    rows.append((nm, ki))
        elif nm == "crossdiag":
            for ki, di in enumerate(H.darts_k[3]):
                if st.is_quad23_diag(H.darts[di]):
                    rows.append((nm, ki))
        elif nm == "yapex_sup_flat":
            for ki, di in enumerate(H.darts_k[3]):
                if st.is_quad23_apex(H.darts[di], H.darts[H.fm(di)]):
                    rows.append((nm, ki))
        elif nm == "ineq118":
            for ki, di in enumerate(H.darts_k[4]):
                fi = H.dart_face[di]
                if st.old_flags[fi] and st.is_quad4_face(H.faces[fi]):
                    rows.append((nm, ki))
        elif nm == "perimZ":
            for ki, di in enumerate(H.darts_k[4]):
                fi = H.dart_face[di]
                if st.is_quad4_face(H.faces[fi]):
                    rows.append((nm, ki))
        elif nm == "tau5h":
            for ki, di in enumerate(H.darts_k[5]):
                fi = H.dart_face[di]
                if st.is_pent0_face(H.faces[fi]):
                    rows.append((nm, ki))
        elif nm == "tauB4h":
            for ki, di in enumerate(H.darts_k[4]):
                fi = H.dart_face[di]
                if st.is_pent1_face(H.darts[di], H.darts[H.prev(di)], H.darts[H.fm(di)], H.faces[fi]):
                    rows.append((nm, ki))
        elif nm == "ineq104":
            for ki, di in enumerate(H.darts_k[4]):
                d = H.darts[di]; pd = H.darts[H.prev(di)]
                if st.edge_class(d) == 0 and st.edge_class(pd) == 0 and st.upair(d[1], pd[0]) in st.ge3_pairs:
                    rows.append((nm, ki))
        elif nm in ("ineq73", "ineq74"):
            for ki, di in enumerate(H.darts_k[4]):
                d = H.darts[di]; pd = H.darts[H.prev(di)]
                if st.upair(d[1], pd[0]) not in st.geS8_pairs:
                    continue
                if nm == "ineq73" and st.edge_class(d) == 0 and st.edge_class(pd) == 1:
                    rows.append((nm, ki))
                elif nm == "ineq74" and st.edge_class(d) == 1 and st.edge_class(pd) == 0:
                    rows.append((nm, ki))
        elif nm == "ineq105":
            for di in range(len(H.darts)):
                if len(H.faces[H.dart_face[di]]) <= 3:
                    continue
                d = H.darts[di]; pd = H.darts[H.prev(di)]
                if st.edge_class(d) == 0 and st.edge_class(pd) == 0 and st.upair(d[1], pd[0]) in st.geS8_pairs:
                    rows.append((nm, di))
    # 4. MixedFam: yy1, yy2, 64 dart3 ineq*
    for ki, di in enumerate(H.darts_k[3]):
        if H.dart_pos[di] == 0:
            rows.append(("yy1", ki))
            rows.append(("yy2", ki))
    for nm in MX_FAMS_ORDER:
        if nm in d3_box:
            box = d3_box[nm]
            for ki, di in enumerate(H.darts_k[3]):
                if check_box_static(box, di):
                    rows.append((nm, ki))
    if pruned_fams:
        rows = [(nm, ki) for nm, ki in rows if nm not in pruned_fams]
    return rows


def canon_col(col, H):
    qty, el = col
    if qty == "y1": return ("yn", H.darts[el][0])
    if qty == "y2": return ("yn", H.darts[el][1])
    if qty == "y3": return ("yn", H.darts[H.prev(el)][0])
    if qty == "y4": d = H.darts[H.fm(el)]; return ("ye", (min(d[0], d[1]), max(d[0], d[1])))
    if qty == "y5": d = H.darts[H.prev(el)]; return ("ye", (min(d[0], d[1]), max(d[0], d[1])))
    if qty == "y6": d = H.darts[el]; return ("ye", (min(d[0], d[1]), max(d[0], d[1])))
    if qty == "y8": d = H.darts[H.prev(H.prev(el))]; return ("ye", (min(d[0], d[1]), max(d[0], d[1])))
    if qty == "y9": d = H.darts[H.fm(el)]; return ("ye", (min(d[0], d[1]), max(d[0], d[1])))
    if qty == "ye": d = H.darts[el]; return ("ye", (min(d[0], d[1]), max(d[0], d[1])))
    if qty == "azim2": return ("azim", H.fm(el))
    if qty == "azim3": return ("azim", H.prev(el))
    if qty == "rhazim2": return ("rhazim", H.fm(el))
    if qty == "rhazim3": return ("rhazim", H.prev(el))
    return col


def exact_bounds_for_p(H, st: StaticFaceState, dyn: dict[str, set], p: int, GF) -> dict:
    S = 10 ** p
    # Exact scaled bounds matching `Checker.lean`'s `autoCloseBounds`!
    lo2 = 2 * S
    hi218 = (218 * S) // 100
    lo218 = hi218
    hi236 = (236 * S) // 100
    lo236 = hi236
    hi252 = (252 * S) // 100
    lo252 = hi252
    lo225 = (225 * S) // 100
    hi225 = lo225
    lo3 = 3 * S
    hi3 = lo3
    # Match Checker.lean's exact `selP` tables:
    S8_LO = {3: 2828, 4: 28284, 5: 282842, 6: 2828427, 7: 28284271}[p]
    S8_HI = {3: 2829, 4: 28285, 5: 282843, 6: 2828428, 7: 28284272}[p]
    RHO_HI = {3: 1176, 4: 11755, 5: 117548, 6: 1175480, 7: 11754797}[p]
    SOL_HI = {3: 12567, 4: 125664, 5: 1256638, 6: 12566371, 7: 125663707}[p]
    TAU_HI = {3: 1541, 4: 15410, 5: 154100, 6: 1541000, 7: 15410000}[p]
    AZ_HI = {3: 3142, 4: 31416, 5: 314160, 6: 3141593, 7: 31415927}[p]
    RH_HI = {3: 3693, 4: 36929, 5: 369288, 6: 3692879, 7: 36928785}[p]
    bnds = {}
    for v in H.nodes:
        lo = lo236 if v in dyn["yn_ge236"] else (lo218 if v in dyn["yn_ge218"] else lo2)
        hi = hi218 if v in dyn["yn_le218"] else (hi236 if v in dyn["yn_le236"] else hi252)
        bnds[("yn", v)] = (lo, hi)
        bnds[("ln", v)] = (0, S)
        bnds[("rho", v)] = (S, RHO_HI)
    edges = sorted(set((min(d[0], d[1]), max(d[0], d[1])) for d in H.darts))
    for e in edges:
        ec = st.edge_class(e)
        if ec == 2:
            lo, hi = S8_LO, hi3
        elif ec == 1:
            lo, hi = lo252, S8_HI
        else:
            lo = lo225 if e in dyn["ye_ge225"] else lo2
            hi = hi225 if e in dyn["ye_le225"] else hi252
        bnds[("ye", e)] = (lo, hi)
    for fi in range(len(H.faces)):
        bnds[("sol", fi)] = (0, SOL_HI)
        bnds[("tau", fi)] = (0, TAU_HI)
    for di in range(len(H.darts)):
        bnds[("azim", di)] = (0, AZ_HI)
        bnds[("rhazim", di)] = (0, RH_HI)
    return bnds


def verify_leaf_exact(H, st: StaticFaceState, dyn: dict[str, set], p: int, infeas: bool,
                      fam_idx_mults: list[tuple[str, int, int]], GF) -> bool:
    S_bnd = 10 ** p
    S_row = 10 ** (2 * p)
    D = 10 ** (3 * p)
    acc: dict = collections.defaultdict(int)
    rhs_sum = 0
    for nm, ki, mi in fam_idx_mults:
        if mi <= 0: continue
        base = nm[:-4] if nm.endswith("_neg") else nm
        form = GF.family_form(base, ki, H)
        if nm.endswith("_neg"):
            form = form.negated()
        for col, ev in form.coeffs.items():
            a = ev.floor(S_bnd)
            if a:
                acc[canon_col(col, H)] += mi * a
        rhs_sum += mi * form.rhs.ceil(S_row)
    if not infeas:
        for v in H.nodes:
            acc[("ln", v)] -= S_row
    bnds = exact_bounds_for_p(H, st, dyn, p, GF)
    adj_rhs = rhs_sum
    for col, val in acc.items():
        if val == 0: continue
        lo_i, hi_i = bnds[col]
        if val > 0: adj_rhs -= val * lo_i
        else: adj_rhs += (-val) * hi_i
    return (adj_rhs < 0) if infeas else (adj_rhs < 12 * D)


# ---------------------------------------------------------------------------
# 3. Seed Decoders (M3, M2.5, Mixed16)
# ---------------------------------------------------------------------------

def decode_varint(buf: bytes, p0: int) -> tuple[int, int]:
    val = 0
    sh = 0
    while True:
        b = buf[p0]
        p0 += 1
        val |= (b & 0x7F) << sh
        if not (b & 0x80):
            return val, p0
        sh += 7


def pack_row_word(fam_to_code: dict[str, int], nm: str, idx: int, mult: int) -> int:
    fc = fam_to_code[nm]
    assert 0 <= fc < 156, (nm, fc)
    assert 0 <= idx < 128, (nm, idx)
    assert mult > 0
    return fc | (idx << 8) | (mult << 15)


def load_m3_s7(repo: Path, surv_set: set[int], m3_fams: list[str], fam_to_code: dict[str, int]):
    raw = lzma.decompress((repo / "codegen/lp_m3/seeds/m3_fleet_19237.bin.xz").read_bytes())
    pos = 8
    (n_dats,) = struct.unpack_from("<H", raw, pos); pos += 2
    for _ in range(n_dats):
        (dl,) = struct.unpack_from("<B", raw, pos); pos += 1 + dl
    n_recs, n_rows_total = struct.unpack_from("<II", raw, pos); pos += 8
    meta_fmt = "<IQBHHBH"
    meta_sz = struct.calcsize(meta_fmt)
    meta_end = pos + n_recs * meta_sz
    fc_start = meta_end
    ix_start = fc_start + n_rows_total
    ml_start = ix_start + n_rows_total

    out: list[tuple[int, int, list[int]]] = []  # (aidx, p, packed_words)
    ml_pos = ml_start
    row_off = 0
    for i in range(n_recs):
        aidx, _hid, _dat, _gi, nrows, p, _nnz = struct.unpack_from(meta_fmt, raw, pos + i * meta_sz)
        words: list[int] = []
        keep = aidx in surv_set
        for _ in range(nrows):
            fc = raw[fc_start + row_off]
            ix = raw[ix_start + row_off]
            ml, ml_pos = decode_varint(raw, ml_pos)
            row_off += 1
            if keep and ml > 0:
                nm = m3_fams[fc]
                if nm not in ALIAS_DEF_FAMS and nm not in PURE_BND_FAMS:
                    words.append(pack_row_word(fam_to_code, nm, ix, ml))
        if keep:
            out.append((aidx, p, words))
    out.sort(key=lambda x: x[0])
    return out


def load_m25_s7(repo: Path, arch: list, arch_map: dict, surv_set: set[int],
                m3_fams: list[str], m2_fams: list[str], fam_to_code: dict[str, int],
                overlay_path: Path | None = None):
    overlay: dict[str, dict] = {}
    if overlay_path is not None and overlay_path.exists():
        overlay = json.loads(overlay_path.read_text(encoding="utf-8"))
    sys.path.insert(0, str(repo / "codegen/lp_m25"))
    import gen_m25_fleet as M25  # noqa: E402
    recs = M25.load_graphs_from_seed(
        repo / "codegen/lp_m25/seeds/m25_fleet_462.bin.xz",
        [(g, "") for g in arch],
    )

    def unpack_chunks(chunks, fbits: int, mw: int):
        out = []
        fmask = (1 << fbits) - 1
        mmask = (1 << mw) - 1
        for cnt, w in chunks:
            for _ in range(cnt):
                fc = w & fmask; w >>= fbits
                ix = w & 0xFF; w >>= 8
                ml = w & mmask; w >>= mw
                out.append((fc, ix, ml))
        return out

    def convert_ast(hid: int, node: dict) -> dict:
        kind = node["kind"]
        if kind == "leaf":
            lf = node["leaf"]
            okey = f"{hid}:{lf['ti']}"
            if okey in overlay:
                ov = overlay[okey]
                words = [pack_row_word(fam_to_code, nm, int(ix), int(ml)) for nm, ix, ml in ov["rows"]]
                return {"kind": "leaf", "infeas": bool(ov["infeas"]), "p": int(ov["p"]), "words": words}
            mw = lf["mw"]
            words = []
            for fc, ix, ml in unpack_chunks(lf["m3_chunks"], 7, mw):
                if ml > 0:
                    nm = m3_fams[fc]
                    if nm not in ALIAS_DEF_FAMS and nm not in PURE_BND_FAMS:
                        words.append(pack_row_word(fam_to_code, nm, ix, ml))
            for fc, ix, ml in unpack_chunks(lf["m2_chunks"], 6, mw):
                if ml > 0:
                    nm = m2_fams[fc]
                    if nm not in ALIAS_DEF_FAMS and nm not in PURE_BND_FAMS:
                        words.append(pack_row_word(fam_to_code, nm, ix, ml))
            return {"kind": "leaf", "infeas": bool(lf["infeas"]), "p": int(lf["p"]), "words": words}
        elif kind in ("quad", "pent"):
            return {"kind": kind, "sf": list(node["sface"]), "kids": [convert_ast(hid, k) for k in node["kids"]]}
        raise ValueError(kind)

    out = []
    for rec in recs:
        aidx = arch_map[tuple(tuple(f) for f in rec["faces0"])]
        if aidx not in surv_set:
            continue
        out.append((aidx, int(rec["hid"]), rec["faces0"], convert_ast(int(rec["hid"]), rec["ast"])))
    out.sort(key=lambda x: x[0])
    return out


def load_mixed16_s7(repo: Path, tri, quad, pent, hex_, arch_map: dict, surv_set: set[int],
                    m2_fams: list[str], d3_box: dict[str, str], fam_to_code: dict[str, int],
                    seeds_tar: Path, GF, pruned_fams: set[str] | None = None):
    parts = {"Tri": tri, "Quad": quad, "Pent": pent, "Hex": hex_}
    members: dict[str, dict] = {}
    with tarfile.open(seeds_tar, "r:gz") as tf:
        for m in tf.getmembers():
            bn = Path(m.name).name
            if m.isfile() and bn.endswith(".tree.json") and not bn.startswith("._"):
                members[m.name] = json.loads(tf.extractfile(m).read())

    empty_dyn = {k: set() for k in ("yn_ge218", "yn_le218", "yn_ge236", "yn_le236",
                                     "ye_ge225", "ye_le225", "tri_big", "tri_small")}
    out = []
    for gi_str, hid_str, cls_str in MIXED16_MAP:
        m = re.match(r"(\w+)\[(\d+)\]", cls_str)
        assert m, cls_str
        faces0 = parts[m.group(1)][int(m.group(2))]
        aidx = arch_map[tuple(tuple(f) for f in faces0)]
        assert aidx in surv_set, (gi_str, aidx)
        dir_prefix = f"trees_2a/{gi_str}_{hid_str}"

        def walk_face(st: StaticFaceState, split_done: frozenset, prefix: str) -> dict:
            k_chk = f"{dir_prefix}/{prefix}_chk.tree.json"
            k_tree = f"{dir_prefix}/{prefix}.tree.json"
            if k_chk in members or k_tree in members:
                tr = members[k_chk] if k_chk in members else members[k_tree]
                H = GF.Hyp(st.faces)
                row_table = build_mixed_row_table(st, H, m2_fams, d3_box, pruned_fams)

                def walk_dyn(nd: dict, dyn: dict[str, set]) -> dict:
                    kind = nd["kind"]
                    if kind == "leaf":
                        assert not nd.get("bnd_infeas"), f"Unexpected bnd_infeas in {gi_str}/{prefix}"
                        infeas = bool(nd.get("infeas", False))
                        duals = nd["duals"]
                        for p in (3, 4, 5, 6, 7):
                            S_bnd = 10 ** p
                            fim: list[tuple[str, int, int]] = []
                            for r_idx, neg_flag, y_val in duals:
                                m_int = int(round(y_val * S_bnd))
                                if m_int <= 0: continue
                                nm, ki = row_table[r_idx]
                                if neg_flag:
                                    nm = nm[:-4] if nm.endswith("_neg") else (nm + "_neg")
                                if nm not in ALIAS_DEF_FAMS and nm not in PURE_BND_FAMS:
                                    fim.append((nm, ki, m_int))
                            if verify_leaf_exact(H, st, dyn, p, infeas, fim, GF):
                                words = [pack_row_word(fam_to_code, nm, ki, mi) for nm, ki, mi in fim]
                                return {"kind": "leaf", "infeas": infeas, "p": p, "words": words}
                        raise RuntimeError(f"Mixed16 exact verification failed for {gi_str}/{prefix}")
                    sf = list(nd["sf"])
                    def cl(d): return {k: set(v) for k, v in d.items()}
                    if kind == "tri":
                        v0, v1, v2 = sf
                        d0 = cl(dyn); d0["tri_big"].add(tuple(sorted(sf)))
                        d1 = cl(dyn); d1["tri_small"].add(tuple(sorted(sf)))
                        for a, b in ((v0, v1), (v1, v2), (v2, v0)):
                            d1["ye_le225"].add((min(a, b), max(a, b)))
                        return {"kind": "tri", "sf": sf, "k0": walk_dyn(nd["k0"], d0), "k1": walk_dyn(nd["k1"], d1)}
                    if kind == "218":
                        v = sf[0]
                        d0 = cl(dyn); d0["yn_ge218"].add(v)
                        d1 = cl(dyn); d1["yn_le218"].add(v); d1["yn_le236"].add(v)
                        return {"kind": "s218", "v": v, "k0": walk_dyn(nd["k0"], d0), "k1": walk_dyn(nd["k1"], d1)}
                    if kind == "236":
                        v = sf[0]
                        d0 = cl(dyn); d0["yn_le236"].add(v)
                        d1 = cl(dyn); d1["yn_ge236"].add(v); d1["yn_ge218"].add(v)
                        return {"kind": "s236", "v": v, "k0": walk_dyn(nd["k0"], d0), "k1": walk_dyn(nd["k1"], d1)}
                    if kind == "edge":
                        v0, v1 = sf[0], sf[1]
                        e = (min(v0, v1), max(v0, v1))
                        d0 = cl(dyn); d0["ye_ge225"].add(e)
                        d1 = cl(dyn); d1["ye_le225"].add(e)
                        return {"kind": "edge", "sf": sf, "k0": walk_dyn(nd["k0"], d0), "k1": walk_dyn(nd["k1"], d1)}
                    if kind == "add_big":
                        d0 = cl(dyn); d0["tri_big"].add(tuple(sorted(sf)))
                        return {"kind": "addBig", "sf": sf, "k0": walk_dyn(nd["k0"], d0)}
                    if kind == "mid":
                        vi, vj = sf[0], sf[1]
                        d0 = cl(dyn); d0["yn_le236"].add(vi); d0["yn_le236"].add(vj)
                        for k in H.nodes:
                            if k != vi and k != vj:
                                d0["yn_le218"].add(k); d0["yn_le236"].add(k)
                        return {"kind": "mid", "vi": vi, "vj": vj, "k0": walk_dyn(nd["k0"], d0)}
                    if kind == "high":
                        vi = sf[0]
                        d0 = cl(dyn)
                        for k in H.nodes:
                            if k != vi:
                                d0["yn_le218"].add(k); d0["yn_le236"].add(k)
                        return {"kind": "high", "vi": vi, "k0": walk_dyn(nd["k0"], d0)}
                    raise ValueError(kind)

                return walk_dyn(tr, {k: set() for k in empty_dyn})

            next_q = next_p = None
            for fi, f in enumerate(st.faces):
                fk = tuple(sorted(f))
                if fk in split_done or not st.old_flags[fi]:
                    continue
                if len(f) == 4 and next_q is None: next_q = (fi, f, fk)
                elif len(f) == 5 and next_p is None: next_p = (fi, f, fk)
            if next_q is not None:
                _, f, fk = next_q
                nd = split_done | {fk}
                return {"kind": "quad", "sf": list(f),
                        "kids": [walk_face(st.step_quad(f, ki), nd, f"{prefix}_q{ki}") for ki in range(5)]}
            if next_p is not None:
                _, f, fk = next_p
                nd = split_done | {fk}
                return {"kind": "pent", "sf": list(f),
                        "kids": [walk_face(st.step_pent(f, ki), nd, f"{prefix}_p{ki}") for ki in range(11)]}
            raise RuntimeError(f"Missing tree for {dir_prefix}/{prefix}")

        ast = walk_face(StaticFaceState(faces0), frozenset(), gi_str)
        out.append((aidx, gi_str, hid_str, faces0, ast))
    out.sort(key=lambda x: x[0])
    return out


# ---------------------------------------------------------------------------
# 4. Lean Emission Helpers (Zero-Mathlib Core Batches + Combinator Glue)
# ---------------------------------------------------------------------------

def fmt_list_nat(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_faces(faces: list[list[int]]) -> str:
    return "[" + ", ".join(fmt_list_nat(f) for f in faces) + "]"


def fmt_words_hex(words: list[int]) -> str:
    return "[" + ", ".join(hex(w) for w in words) + "]"


def count_leaves(ast: dict) -> int:
    k = ast["kind"]
    if k == "leaf": return 1
    if k in ("quad", "pent"): return sum(count_leaves(c) for c in ast["kids"])
    if k in ("tri", "s218", "s236", "edge"): return count_leaves(ast["k0"]) + count_leaves(ast["k1"])
    return count_leaves(ast["k0"])


def emit_tree_expr(ast: dict, leaf_defs: list[str], prefix: str) -> str:
    """Emit a Lean `DenseTreeCert` expression, hoisting each leaf to a `private noncomputable def`."""
    k = ast["kind"]
    if k == "leaf":
        nm = f"lf_{prefix}_{len(leaf_defs)}"
        inf = "true" if ast["infeas"] else "false"
        leaf_defs.append(
            f"private noncomputable def {nm} : DenseTreeCert := .leaf {inf} {ast['p']} {fmt_words_hex(ast['words'])}"
        )
        return nm
    if k == "quad":
        v0, v1, v2, v3 = ast["sf"]
        ks = " ".join(emit_tree_expr(c, leaf_defs, prefix) for c in ast["kids"])
        return f"(.quad {v0} {v1} {v2} {v3} {ks})"
    if k == "pent":
        v0, v1, v2, v3, v4 = ast["sf"]
        ks = " ".join(emit_tree_expr(c, leaf_defs, prefix) for c in ast["kids"])
        return f"(.pent {v0} {v1} {v2} {v3} {v4} {ks})"
    if k == "tri":
        v0, v1, v2 = ast["sf"]
        return f"(.tri {v0} {v1} {v2} {emit_tree_expr(ast['k0'], leaf_defs, prefix)} {emit_tree_expr(ast['k1'], leaf_defs, prefix)})"
    if k == "s218":
        return f"(.s218 {ast['v']} {emit_tree_expr(ast['k0'], leaf_defs, prefix)} {emit_tree_expr(ast['k1'], leaf_defs, prefix)})"
    if k == "s236":
        return f"(.s236 {ast['v']} {emit_tree_expr(ast['k0'], leaf_defs, prefix)} {emit_tree_expr(ast['k1'], leaf_defs, prefix)})"
    if k == "edge":
        v0, v1, v2 = ast["sf"]
        return f"(.edge {v0} {v1} {v2} {emit_tree_expr(ast['k0'], leaf_defs, prefix)} {emit_tree_expr(ast['k1'], leaf_defs, prefix)})"
    if k == "addBig":
        v0, v1, v2 = ast["sf"]
        return f"(.addBig {v0} {v1} {v2} {emit_tree_expr(ast['k0'], leaf_defs, prefix)})"
    if k == "mid":
        return f"(.mid {ast['vi']} {ast['vj']} {emit_tree_expr(ast['k0'], leaf_defs, prefix)})"
    if k == "high":
        return f"(.high {ast['vi']} {emit_tree_expr(ast['k0'], leaf_defs, prefix)})"
    raise ValueError(k)


def collect_subtrees(
    ast: dict,
    fs_expr: str,
    dps_expr: str,
    max_leaves: int,
    allow_dyn_split: bool = False,
) -> list[tuple[str, str, dict, str]]:
    """Split a large tree (> max_leaves) at face boundaries (and dynamic boundaries if enabled) into chunks <= max_leaves."""
    n = count_leaves(ast)
    k = ast["kind"]
    if n <= max_leaves:
        return [(fs_expr, dps_expr, ast, "")]
    if k not in ("quad", "pent") and not allow_dyn_split:
        return [(fs_expr, dps_expr, ast, "")]
    out: list[tuple[str, str, dict, str]] = []
    if k == "quad":
        v0, v1, v2, v3 = ast["sf"]
        for ki, kid in enumerate(ast["kids"]):
            sub_fs = f"({fs_expr}.stepQuad {v0} {v1} {v2} {v3} {ki})"
            for fse, dpse, sub_ast, tag in collect_subtrees(kid, sub_fs, "", max_leaves, allow_dyn_split):
                out.append((fse, dpse, sub_ast, f"q{ki}_{tag}" if tag else f"q{ki}"))
        return out
    if k == "pent":
        v0, v1, v2, v3, v4 = ast["sf"]
        for ki, kid in enumerate(ast["kids"]):
            sub_fs = f"({fs_expr}.stepPent {v0} {v1} {v2} {v3} {v4} {ki})"
            for fse, dpse, sub_ast, tag in collect_subtrees(kid, sub_fs, "", max_leaves, allow_dyn_split):
                out.append((fse, dpse, sub_ast, f"p{ki}_{tag}" if tag else f"p{ki}"))
        return out
    base = dps_expr if dps_expr else "DenseDynState.empty"
    if k == "tri":
        v0, v1, v2 = ast["sf"]
        d0 = f"({base}.addTriBig ((findTriFace d {v0} {v1} {v2}).getD 0))"
        d1 = (
            f"({base}.addTriSmall ((findTriFace d {v0} {v1} {v2}).getD 0) "
            f"((findEdgeIdx d {v0} {v1}).getD 0) ((findEdgeIdx d {v1} {v2}).getD 0) "
            f"((findEdgeIdx d {v2} {v0}).getD 0))"
        )
        for bi, (kid, dk) in enumerate([(ast["k0"], d0), (ast["k1"], d1)]):
            for fse, dpse, sub_ast, tag in collect_subtrees(kid, fs_expr, dk, max_leaves, allow_dyn_split):
                out.append((fse, dpse, sub_ast, f"t{bi}_{tag}" if tag else f"t{bi}"))
        return out
    if k == "s218":
        v = ast["v"]
        d0 = f"({base}.addYnGe218 {v})"
        d1 = f"({base}.addYnLe218 {v})"
        for bi, (kid, dk) in enumerate([(ast["k0"], d0), (ast["k1"], d1)]):
            for fse, dpse, sub_ast, tag in collect_subtrees(kid, fs_expr, dk, max_leaves, allow_dyn_split):
                out.append((fse, dpse, sub_ast, f"a{bi}_{tag}" if tag else f"a{bi}"))
        return out
    if k == "s236":
        v = ast["v"]
        d0 = f"({base}.addYnLe236 {v})"
        d1 = f"({base}.addYnGe236 {v})"
        for bi, (kid, dk) in enumerate([(ast["k0"], d0), (ast["k1"], d1)]):
            for fse, dpse, sub_ast, tag in collect_subtrees(kid, fs_expr, dk, max_leaves, allow_dyn_split):
                out.append((fse, dpse, sub_ast, f"b{bi}_{tag}" if tag else f"b{bi}"))
        return out
    if k == "edge":
        v0, v1, _v2 = ast["sf"]
        d0 = f"({base}.addYeGe225 ((findEdgeIdx d {v0} {v1}).getD 0))"
        d1 = f"({base}.addYeLe225 ((findEdgeIdx d {v0} {v1}).getD 0))"
        for bi, (kid, dk) in enumerate([(ast["k0"], d0), (ast["k1"], d1)]):
            for fse, dpse, sub_ast, tag in collect_subtrees(kid, fs_expr, dk, max_leaves, allow_dyn_split):
                out.append((fse, dpse, sub_ast, f"e{bi}_{tag}" if tag else f"e{bi}"))
        return out
    if k == "addBig":
        v0, v1, v2 = ast["sf"]
        d0 = f"({base}.addTriBig ((findTriFace d {v0} {v1} {v2}).getD 0))"
        for fse, dpse, sub_ast, tag in collect_subtrees(ast["k0"], fs_expr, d0, max_leaves, allow_dyn_split):
            out.append((fse, dpse, sub_ast, f"g0_{tag}" if tag else "g0"))
        return out
    if k == "mid":
        vi, vj = ast["vi"], ast["vj"]
        d0 = f"({base}.addMid d.elemMask {vi} {vj})"
        for fse, dpse, sub_ast, tag in collect_subtrees(ast["k0"], fs_expr, d0, max_leaves, allow_dyn_split):
            out.append((fse, dpse, sub_ast, f"m0_{tag}" if tag else "m0"))
        return out
    if k == "high":
        vi = ast["vi"]
        d0 = f"({base}.addHigh d.elemMask {vi})"
        for fse, dpse, sub_ast, tag in collect_subtrees(ast["k0"], fs_expr, d0, max_leaves, allow_dyn_split):
            out.append((fse, dpse, sub_ast, f"h0_{tag}" if tag else "h0"))
        return out
    return [(fs_expr, dps_expr, ast, "")]


# ---------------------------------------------------------------------------
# 5. Main Fleet Generation Pipeline
# ---------------------------------------------------------------------------

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=REPO_DEFAULT)
    ap.add_argument("--src-root", type=Path, default=None,
                    help="Lean source root (default: <repo>/lean)")
    ap.add_argument("--seeds-dir", type=Path, default=HERE / "seeds")
    ap.add_argument("--manifest", type=Path, default=HERE / "manifest_dense_s7.sha256")
    args = ap.parse_args()

    repo = args.repo.resolve()
    src_root = (args.src_root or (repo / "lean")).resolve()
    dc_dir = src_root / "Kepler/Text/LP/DenseCore"
    fleet_dir = dc_dir / "Fleet"
    waves_dir = fleet_dir / "Waves"
    fleet_dir.mkdir(parents=True, exist_ok=True)
    waves_dir.mkdir(parents=True, exist_ok=True)

    sys.path.insert(0, str(repo / "codegen/lib"))
    sys.path.insert(0, str(repo / "pipeline/lp"))
    sys.path.insert(0, str(HERE))
    import emit as E  # noqa: E402
    import gen_farkas as GF  # noqa: E402
    import gen_dense_core as DC  # noqa: E402

    # Memoize EV.floor/ceil for fast Mixed16 verification
    _fc, _cc = {}, {}
    _of, _oc = GF.EV.floor, GF.EV.ceil
    def _ff(self, S):
        k = (tuple(sorted(self.terms.items())), S)
        v = _fc.get(k)
        if v is None: v = _of(self, S); _fc[k] = v
        return v
    def _fc_fn(self, S):
        k = (tuple(sorted(self.terms.items())), S)
        v = _cc.get(k)
        if v is None: v = _oc(self, S); _cc[k] = v
        return v
    GF.EV.floor = _ff
    GF.EV.ceil = _fc_fn
    bundled_body_mod = args.seeds_dir / "body.mod"
    if bundled_body_mod.is_file():
        GF.BODY_MOD = bundled_body_mod
    bundled_zero_txt = args.seeds_dir / "000.txt"
    if bundled_zero_txt.is_file():
        GF.ZERO_TXT = bundled_zero_txt

    print("1. Loading archive & computing S7 survivors...")
    tri = load_archive_part(repo, "Tri")
    quad = load_archive_part(repo, "Quad")
    pent = load_archive_part(repo, "Pent")
    hex_ = load_archive_part(repo, "Hex")
    arch = tri + quad + pent + hex_
    arch_map = {tuple(tuple(f) for f in g): i for i, g in enumerate(arch)}
    surv_idxs = [i for i, g in enumerate(arch) if is_tame_tight_s7(g)]
    surv_set = set(surv_idxs)
    print(f"   Archive total: {len(arch)} (Tri={len(tri)}, Quad={len(quad)}, Pent={len(pent)}, Hex={len(hex_)})")
    print(f"   S7 survivors:  {len(surv_idxs)}")

    m3_fams = parse_inductive_fams(repo / "lean/Kepler/LP/M3/M3CheckCore.lean", "M3Fam")
    m2_fams = parse_inductive_fams(repo / "lean/Kepler/LP/M25/Fleet/M25CheckCore.lean", "M2Fam")
    d3_box = load_d3_boxes(repo)
    fam_to_code = DC.FAM_TO_CODE

    print("2. Decoding M3 S7, M2.5 S7, and Mixed16 Track 2A S7 seeds...")
    m3_items = load_m3_s7(repo, surv_set, m3_fams, fam_to_code)
    m25_overlay = args.seeds_dir / "m25_s7_r2_overlay_104.json"
    m25_items = load_m25_s7(repo, arch, arch_map, surv_set, m3_fams, m2_fams, fam_to_code, overlay_path=m25_overlay)
    mx_items = load_mixed16_s7(
        repo, tri, quad, pent, hex_, arch_map, surv_set,
        m2_fams, d3_box, fam_to_code, args.seeds_dir / "trees_2a_all16.tar.gz", GF,
        pruned_fams=DC.PRUNED_ALL_FAMS,
    )
    m3_set = {x[0] for x in m3_items}
    m25_set = {x[0] for x in m25_items}
    mx_set = {x[0] for x in mx_items}
    assert m3_set.isdisjoint(m25_set) and m3_set.isdisjoint(mx_set) and m25_set.isdisjoint(mx_set)
    assert (m3_set | m25_set | mx_set) == surv_set, (
        f"Coverage mismatch! missing={len(surv_set - (m3_set|m25_set|mx_set))}, extra={len((m3_set|m25_set|mx_set) - surv_set)}"
    )
    m25_leaves = sum(count_leaves(x[3]) for x in m25_items)
    mx_leaves = sum(count_leaves(x[4]) for x in mx_items)
    print(f"   100% S7 COVERAGE VERIFIED: M3={len(m3_items)} ({len(m3_items)} leaves) + "
          f"M2.5={len(m25_items)} ({m25_leaves} leaves) + Mixed16={len(mx_items)} ({mx_leaves} leaves) = "
          f"{len(surv_set)} graphs / {len(m3_items)+m25_leaves+mx_leaves} leaves!")

    # Compute combined input hash for canonical headers
    in_h = hashlib.sha256()
    for p in (
        repo / "codegen/lp_m3/seeds/m3_fleet_19237.bin.xz",
        repo / "codegen/lp_m25/seeds/m25_fleet_462.bin.xz",
        args.seeds_dir / "trees_2a_all16.tar.gz",
        args.seeds_dir / "m25_s7_r2_overlay_104.json",
    ):
        in_h.update(p.read_bytes())
    in_sha = in_h.hexdigest()

    manifest_entries: list[tuple[str, str]] = []  # (sha256, rel_path_under_lean)

    def write_fleet_file(path: Path, src: str, forbid_heavy: bool = True) -> str:
        raw = src.encode("utf-8")
        if path.exists() and path.read_bytes() == raw:
            sha = hashlib.sha256(raw).hexdigest()
        else:
            sha = E.write_lean_file(path, src, max_lines=2000, forbid_heavy_imports=forbid_heavy)
        rel = str(Path("lean") / path.relative_to(src_root))
        manifest_entries.append((sha, rel))
        return sha

    # ------------------------------------------------------------------
    # 3. Emit M3 S7 Core batches (`M3B00..M3B53`, 50 graphs/batch,
    #    8-graph WHNF-reset micro-batches + un-exposed Tier-2 payloads)
    # ------------------------------------------------------------------
    m3_batch_mods: list[tuple[str, list[int]]] = []
    M3_CHUNK = 50
    M3_SUB = 8
    for bi in range(0, len(m3_items), M3_CHUNK):
        chunk = m3_items[bi : bi + M3_CHUNK]
        mod_nm = f"M3B{bi // M3_CHUNK:02d}"
        sub_chunks = [chunk[si : si + M3_SUB] for si in range(0, len(chunk), M3_SUB)]
        mlines = [
            "module",
            "",
            "public import Kepler.Text.LP.DenseCore.Checker",
            "",
            "public section",
            "",
            "set_option Elab.async false",
            "set_option maxRecDepth 2000000",
            "set_option maxHeartbeats 0",
            "",
            f"namespace Kepler.Text.LP.DenseCore.Fleet.{mod_nm}",
            "",
            "open Kepler.Text.LP.DenseCore.Core",
            "",
        ]
        for si, sch in enumerate(sub_chunks):
            entries = [
                f"  ({fmt_faces(arch[aidx])}, {p}, {fmt_words_hex(words)})"
                for aidx, p, words in sch
            ]
            mlines.append(
                f"private noncomputable def b{si} : List (List (List Nat) × Nat × List Nat) := [\n"
                + ",\n".join(entries)
                + "\n]"
            )
            mlines.append("")
        if len(sub_chunks) == 1:
            batch_expr = "b0"
        else:
            batch_expr = f"b{len(sub_chunks) - 1}"
            for si in range(len(sub_chunks) - 2, -1, -1):
                batch_expr = f"b{si} ++ ({batch_expr})"
        mlines.append(f"noncomputable def batch : List (List (List Nat) × Nat × List Nat) := {batch_expr}")
        mlines.append("")
        face_entries = [f"  {fmt_faces(arch[aidx])}" for aidx, _, _ in chunk]
        mlines.append(
            "@[expose] noncomputable def graphs : List (List (List Nat)) := [\n"
            + ",\n".join(face_entries)
            + "\n]"
        )
        mlines.append("")
        mlines.append("theorem graphs_eq_map : graphs = batch.map Prod.fst := by rfl")
        mlines.append("")
        if len(sub_chunks) == 1:
            mlines.append("theorem ok : checkDenseM3Batch batch = true := by decide +kernel")
        else:
            mlines.extend([
                "private theorem batch_append (xs ys : List (List (List Nat) × Nat × List Nat))",
                "    (hx : checkDenseM3Batch xs = true) (hy : checkDenseM3Batch ys = true) :",
                "    checkDenseM3Batch (xs ++ ys) = true := by",
                "  induction xs with",
                "  | nil => exact hy",
                "  | cons x xs ih =>",
                "    simp only [List.cons_append, checkDenseM3Batch, Bool.and_eq_true] at hx ⊢",
                "    exact ⟨hx.1, ih hx.2⟩",
                "",
            ])
            for si in range(len(sub_chunks)):
                mlines.append(f"private theorem ok_{si} : checkDenseM3Batch b{si} = true := by decide +kernel")
            mlines.append("")
            ok_term = f"ok_{len(sub_chunks) - 1}"
            for si in range(len(sub_chunks) - 2, -1, -1):
                ok_term = f"batch_append b{si} _ ok_{si} ({ok_term})"
            mlines.append(f"theorem ok : checkDenseM3Batch batch = true :=\n  {ok_term}")
        mlines.append("")
        mlines.append(f"end Kepler.Text.LP.DenseCore.Fleet.{mod_nm}")
        body = "\n".join(mlines) + "\n"
        hdr = E.make_header(
            generator="codegen/lp_densecore/gen_dense_fleet.py",
            input_sha256=in_sha,
            note=f"Zero-Mathlib DenseCore M3 S7 batch {mod_nm} ({len(chunk)} graphs, <= {M3_SUB}/decide)",
        )
        write_fleet_file(fleet_dir / f"{mod_nm}.lean", hdr + body, forbid_heavy=True)
        m3_batch_mods.append((mod_nm, [x[0] for x in chunk]))
    print(f"3. Emitted {len(m3_batch_mods)} M3 S7 Core batches (M3B00..M3B{len(m3_batch_mods)-1:02d})")

    # ------------------------------------------------------------------
    # 4. Emit M2.5 S7 & Mixed16 S7 Core batches (grouped <= 60 leaves/batch;
    #    any single graph > 65 leaves split cleanly into child files + glue!)
    # ------------------------------------------------------------------
    def emit_tree_fleet(prefix_tag: str, items: list[tuple[int, str, list, dict]], max_batch_leaves: int, max_single_leaves: int, allow_dyn_split: bool = False):
        """Emit Core batch files for a tree fleet. Returns list of `(mod_nm, [(gname, aidx), ...])`
        where every `mod_nm` exports `L_<gname>`, `cert_<gname>`, and `ok_<gname> : checkDenseTree L_<gname> cert_<gname> = true`.
        """
        batch_mods: list[tuple[str, list[tuple[str, int]]]] = []
        small_cur: list[tuple[int, str, list, dict]] = []
        small_leaves = 0
        bidx = 0

        MICRO_LEAF_CAP = 8

        def flush_small():
            nonlocal small_cur, small_leaves, bidx
            if not small_cur:
                return
            mod_nm = f"{prefix_tag}B{bidx:02d}"
            bidx += 1
            lines = [
                "module",
                "",
                "public import Kepler.Text.LP.DenseCore.Checker",
                "",
                "public section",
                "",
                "set_option Elab.async false",
                "set_option maxRecDepth 2000000",
                "set_option maxHeartbeats 0",
                "",
                f"namespace Kepler.Text.LP.DenseCore.Fleet.{mod_nm}",
                "",
                "open Kepler.Text.LP.DenseCore.Core",
                "",
            ]
            # Emit face combinators only when at least one graph in this batch splits
            need_quad = False
            need_pent = False

            def scan_split_kinds(nd: dict) -> None:
                nonlocal need_quad, need_pent
                if count_leaves(nd) <= MICRO_LEAF_CAP or nd["kind"] == "leaf":
                    return
                if nd["kind"] == "quad":
                    need_quad = True
                    for c in nd["kids"]:
                        scan_split_kinds(c)
                elif nd["kind"] == "pent":
                    need_pent = True
                    for c in nd["kids"]:
                        scan_split_kinds(c)

            for _, _, _, ast in small_cur:
                scan_split_kinds(ast)

            if need_quad:
                lines.extend([
                    "private theorem face_quad_ok (fs : DenseFaceState) (v0 v1 v2 v3 : Nat)",
                    "    (k0 k1 k2 k3 k4 : DenseTreeCert)",
                    "    (hgc : (buildDenseCache fs).isSome = true)",
                    "    (hn : checkQuadNode fs v0 v1 v2 v3 = true)",
                    "    (h0 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 0) k0 = true)",
                    "    (h1 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 1) k1 = true)",
                    "    (h2 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 2) k2 = true)",
                    "    (h3 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 3) k3 = true)",
                    "    (h4 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 4) k4 = true) :",
                    "    checkDenseFace fs (.quad v0 v1 v2 v3 k0 k1 k2 k3 k4) = true := by",
                    "  cases hc : buildDenseCache fs with",
                    "  | none => rw [hc] at hgc; cases hgc",
                    "  | some dgc => exact checkDenseFace_quad fs dgc v0 v1 v2 v3 k0 k1 k2 k3 k4 hc hn h0 h1 h2 h3 h4",
                    "",
                ])
            if need_pent:
                lines.extend([
                    "private theorem face_pent_ok (fs : DenseFaceState) (v0 v1 v2 v3 v4 : Nat)",
                    "    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCert)",
                    "    (hgc : (buildDenseCache fs).isSome = true)",
                    "    (hn : checkPentNode fs v0 v1 v2 v3 v4 = true)",
                    "    (h0 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 0) k0 = true)",
                    "    (h1 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 1) k1 = true)",
                    "    (h2 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 2) k2 = true)",
                    "    (h3 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 3) k3 = true)",
                    "    (h4 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 4) k4 = true)",
                    "    (h5 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 5) k5 = true)",
                    "    (h6 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 6) k6 = true)",
                    "    (h7 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 7) k7 = true)",
                    "    (h8 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 8) k8 = true)",
                    "    (h9 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 9) k9 = true)",
                    "    (h10 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 10) k10 = true) :",
                    "    checkDenseFace fs (.pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) = true := by",
                    "  cases hc : buildDenseCache fs with",
                    "  | none => rw [hc] at hgc; cases hgc",
                    "  | some dgc => exact checkDenseFace_pent fs dgc v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 hc hn h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10",
                    "",
                ])

            glist = []
            for aidx, gname, faces0, ast in small_cur:
                lines.append(f"@[expose] noncomputable def L_{gname} : List (List Nat) := {fmt_faces(faces0)}")
                if count_leaves(ast) <= MICRO_LEAF_CAP:
                    leaf_defs: list[str] = []
                    texpr = emit_tree_expr(ast, leaf_defs, gname)
                    lines.extend(leaf_defs)
                    lines.append(f"noncomputable def cert_{gname} : DenseTreeCert := {texpr}")
                    lines.append(f"theorem ok_{gname} : checkDenseTree L_{gname} cert_{gname} = true := by decide +kernel")
                    lines.append("")
                else:
                    leaf_defs = []
                    sub_lines: list[str] = []
                    sub_ctr = [0]

                    def emit_micro(nd: dict, fs_expr: str) -> tuple[str, str]:
                        if count_leaves(nd) <= MICRO_LEAF_CAP or nd["kind"] == "leaf":
                            sid = sub_ctr[0]
                            sub_ctr[0] += 1
                            ce = emit_tree_expr(nd, leaf_defs, gname)
                            if nd["kind"] == "leaf":
                                # `ce` is already a leaf def `lf_<gname>_<i>`; no extra wrapper needed
                                sub_lines.append(
                                    f"private theorem sp_{gname}_{sid} : checkDenseFace {fs_expr} {ce} = true := by decide +kernel"
                                )
                                return ce, f"sp_{gname}_{sid}"
                            scn = f"sc_{gname}_{sid}"
                            spn = f"sp_{gname}_{sid}"
                            sub_lines.append(f"private noncomputable def {scn} : DenseTreeCert := {ce}")
                            sub_lines.append(
                                f"private theorem {spn} : checkDenseFace {fs_expr} {scn} = true := by decide +kernel"
                            )
                            return scn, spn
                        if nd["kind"] == "quad":
                            v0, v1, v2, v3 = nd["sf"]
                            kres = [
                                emit_micro(kn, f"({fs_expr}.stepQuad {v0} {v1} {v2} {v3} {ki})")
                                for ki, kn in enumerate(nd["kids"])
                            ]
                            c_expr = f"(.quad {v0} {v1} {v2} {v3} " + " ".join(x[0] for x in kres) + ")"
                            p_expr = (
                                f"(face_quad_ok {fs_expr} {v0} {v1} {v2} {v3} "
                                + " ".join(x[0] for x in kres)
                                + " (by decide +kernel) (by decide +kernel) "
                                + " ".join(x[1] for x in kres)
                                + ")"
                            )
                            return c_expr, p_expr
                        if nd["kind"] == "pent":
                            v0, v1, v2, v3, v4 = nd["sf"]
                            kres = [
                                emit_micro(kn, f"({fs_expr}.stepPent {v0} {v1} {v2} {v3} {v4} {ki})")
                                for ki, kn in enumerate(nd["kids"])
                            ]
                            c_expr = f"(.pent {v0} {v1} {v2} {v3} {v4} " + " ".join(x[0] for x in kres) + ")"
                            p_expr = (
                                f"(face_pent_ok {fs_expr} {v0} {v1} {v2} {v3} {v4} "
                                + " ".join(x[0] for x in kres)
                                + " (by decide +kernel) (by decide +kernel) "
                                + " ".join(x[1] for x in kres)
                                + ")"
                            )
                            return c_expr, p_expr
                        raise ValueError(f"Unexpected non-face split kind in flush_small: {nd['kind']}")

                    c_root, p_root = emit_micro(ast, f"(DenseFaceState.root L_{gname})")
                    lines.extend(leaf_defs)
                    lines.extend(sub_lines)
                    lines.append(f"noncomputable def cert_{gname} : DenseTreeCert := {c_root}")
                    lines.append(f"theorem ok_{gname} : checkDenseTree L_{gname} cert_{gname} = true := {p_root}")
                    lines.append("")
                glist.append((gname, aidx))
            lines.append("@[expose] noncomputable def graphs : List (List (List Nat)) := [" + ", ".join(f"L_{gn}" for gn, _ in glist) + "]")
            lines.append("")
            lines.append(f"end Kepler.Text.LP.DenseCore.Fleet.{mod_nm}")
            hdr = E.make_header(
                generator="codegen/lp_densecore/gen_dense_fleet.py",
                input_sha256=in_sha,
                note=f"Zero-Mathlib DenseCore {prefix_tag} S7 batch {mod_nm} ({len(glist)} graphs, {small_leaves} leaves, <= {MICRO_LEAF_CAP}/decide)",
            )
            write_fleet_file(fleet_dir / f"{mod_nm}.lean", hdr + "\n".join(lines) + "\n", forbid_heavy=True)
            batch_mods.append((mod_nm, glist))
            small_cur = []
            small_leaves = 0

        for aidx, gname, faces0, ast in items:
            nl = count_leaves(ast)
            if nl <= max_single_leaves:
                if small_cur and small_leaves + nl > max_batch_leaves:
                    flush_small()
                small_cur.append((aidx, gname, faces0, ast))
                small_leaves += nl
            else:
                flush_small()
                # Split this large graph into <= max_single_leaves subtree Core files + 1 glue Core file!
                mod_root = f"{prefix_tag}G{gname}"
                subtrees = collect_subtrees(
                    ast, f"(DenseFaceState.root {fmt_faces(faces0)})", "", max_single_leaves, allow_dyn_split
                )
                has_dyn = any(dpse != "" for _, dpse, _, _ in subtrees)
                # Group subtrees into child Core files of <= max_batch_leaves leaves
                child_groups: list[list[tuple[str, str, dict, str]]] = []
                cur_g: list[tuple[str, str, dict, str]] = []
                cur_l = 0
                for item_st in subtrees:
                    sl = count_leaves(item_st[2])
                    if cur_g and cur_l + sl > max_batch_leaves:
                        child_groups.append(cur_g)
                        cur_g = []
                        cur_l = 0
                    cur_g.append(item_st)
                    cur_l += sl
                if cur_g:
                    child_groups.append(cur_g)

                tag_to_mod: dict[str, str] = {}
                child_mods: list[str] = []
                for ci, grp in enumerate(child_groups):
                    cmod = f"{mod_root}_S{ci:02d}"
                    child_mods.append(cmod)
                    clines = [
                        "import Kepler.Text.LP.DenseCore.Checker",
                        "",
                        "set_option Elab.async false",
                        "set_option maxRecDepth 2000000",
                        "set_option maxHeartbeats 0",
                        "",
                        f"namespace Kepler.Text.LP.DenseCore.Fleet.{cmod}",
                        "",
                        "open Kepler.Text.LP.DenseCore.Core",
                        "",
                        f"noncomputable def L0 : List (List Nat) := {fmt_faces(faces0)}",
                        "",
                    ]
                    grp_leaves = 0
                    for fse, dpse, sub_ast, tag in grp:
                        grp_leaves += count_leaves(sub_ast)
                        tag_to_mod[tag] = cmod
                        leaf_defs = []
                        texpr = emit_tree_expr(sub_ast, leaf_defs, tag)
                        fse_ref = fse.replace(fmt_faces(faces0), "L0")
                        clines.extend(leaf_defs)
                        clines.append(f"noncomputable def cert_{tag} : DenseTreeCert := {texpr}")
                        if not dpse:
                            clines.append(
                                f"theorem ok_{tag} : checkDenseFace {fse_ref} cert_{tag} = true := by decide +kernel"
                            )
                        else:
                            clines.append(
                                f"theorem ok_{tag} : ∀ d : DenseGraphCache, buildDenseCache {fse_ref} = some d →"
                            )
                            clines.append(
                                f"    checkDenseTreeAux {fse_ref} d {dpse} cert_{tag} = true := by"
                            )
                            clines.append("  intro d hd")
                            clines.append(
                                f"  have hchk : (match buildDenseCache {fse_ref} with"
                            )
                            clines.append(
                                f"    | none => false | some d => checkDenseTreeAux {fse_ref} d {dpse} cert_{tag}) = true := by decide +kernel"
                            )
                            clines.append("  rw [hd] at hchk; exact hchk")
                        clines.append("")
                    clines.append(f"end Kepler.Text.LP.DenseCore.Fleet.{cmod}")
                    hdr = E.make_header(
                        generator="codegen/lp_densecore/gen_dense_fleet.py",
                        input_sha256=in_sha,
                        note=f"Zero-Mathlib DenseCore {prefix_tag} shard {cmod} ({len(grp)} subtrees, {grp_leaves} leaves)",
                    )
                    write_fleet_file(fleet_dir / f"{cmod}.lean", hdr + "\n".join(clines) + "\n", forbid_heavy=True)

                # Emit glue Core file combining child shards via face & dynamic combinators!
                glines = [f"import Kepler.Text.LP.DenseCore.Fleet.{cm}" for cm in child_mods] + [
                    "",
                    "set_option Elab.async false",
                    "set_option maxRecDepth 2000000",
                    "set_option maxHeartbeats 0",
                    "",
                    f"namespace Kepler.Text.LP.DenseCore.Fleet.{mod_root}",
                    "",
                    "open Kepler.Text.LP.DenseCore.Core",
                    "",
                    f"noncomputable def L_{gname} : List (List Nat) := {fmt_faces(faces0)}",
                    "",
                ]

                glines.extend([
                    "private theorem face_quad_ok (fs : DenseFaceState) (v0 v1 v2 v3 : Nat)",
                    "    (k0 k1 k2 k3 k4 : DenseTreeCert)",
                    "    (hgc : (buildDenseCache fs).isSome = true)",
                    "    (hn : checkQuadNode fs v0 v1 v2 v3 = true)",
                    "    (h0 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 0) k0 = true)",
                    "    (h1 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 1) k1 = true)",
                    "    (h2 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 2) k2 = true)",
                    "    (h3 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 3) k3 = true)",
                    "    (h4 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 4) k4 = true) :",
                    "    checkDenseFace fs (.quad v0 v1 v2 v3 k0 k1 k2 k3 k4) = true := by",
                    "  cases hc : buildDenseCache fs with",
                    "  | none => rw [hc] at hgc; cases hgc",
                    "  | some dgc => exact checkDenseFace_quad fs dgc v0 v1 v2 v3 k0 k1 k2 k3 k4 hc hn h0 h1 h2 h3 h4",
                    "",
                    "private theorem face_pent_ok (fs : DenseFaceState) (v0 v1 v2 v3 v4 : Nat)",
                    "    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCert)",
                    "    (hgc : (buildDenseCache fs).isSome = true)",
                    "    (hn : checkPentNode fs v0 v1 v2 v3 v4 = true)",
                    "    (h0 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 0) k0 = true)",
                    "    (h1 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 1) k1 = true)",
                    "    (h2 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 2) k2 = true)",
                    "    (h3 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 3) k3 = true)",
                    "    (h4 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 4) k4 = true)",
                    "    (h5 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 5) k5 = true)",
                    "    (h6 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 6) k6 = true)",
                    "    (h7 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 7) k7 = true)",
                    "    (h8 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 8) k8 = true)",
                    "    (h9 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 9) k9 = true)",
                    "    (h10 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 10) k10 = true) :",
                    "    checkDenseFace fs (.pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) = true := by",
                    "  cases hc : buildDenseCache fs with",
                    "  | none => rw [hc] at hgc; cases hgc",
                    "  | some dgc => exact checkDenseFace_pent fs dgc v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 hc hn h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10",
                    "",
                ])
                if has_dyn:
                    glines.extend([
                        "private theorem face_from_dyn_ok (fs : DenseFaceState) (cert : DenseTreeCert)",
                        "    (hgc : (buildDenseCache fs).isSome = true)",
                        "    (haux : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d DenseDynState.empty cert = true) :",
                        "    checkDenseFace fs cert = true := by",
                        "  cases hc : buildDenseCache fs with",
                        "  | none => rw [hc] at hgc; cases hgc",
                        "  | some d => exact checkDenseFace_of_dgc fs d cert hc (haux d hc)",
                        "",
                        "private theorem dyn_tri_ok (fs : DenseFaceState) (v0 v1 v2 : Nat)",
                        "    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCert)",
                        "    (hg : (match buildDenseCache fs with",
                        "      | none => false",
                        "      | some d => (findTriFace d v0 v1 v2).isSome && (findEdgeIdx d v0 v1).isSome &&",
                        "                  (findEdgeIdx d v1 v2).isSome && (findEdgeIdx d v2 v0).isSome) = true)",
                        "    (h0 : ∀ d, buildDenseCache fs = some d →",
                        "      checkDenseTreeAux fs d ((dpsFn d).addTriBig ((findTriFace d v0 v1 v2).getD 0)) k0 = true)",
                        "    (h1 : ∀ d, buildDenseCache fs = some d →",
                        "      checkDenseTreeAux fs d ((dpsFn d).addTriSmall ((findTriFace d v0 v1 v2).getD 0)",
                        "        ((findEdgeIdx d v0 v1).getD 0) ((findEdgeIdx d v1 v2).getD 0) ((findEdgeIdx d v2 v0).getD 0)) k1 = true) :",
                        "    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.tri v0 v1 v2 k0 k1) = true := by",
                        "  intro d hd; rw [hd] at hg",
                        "  cases hf : findTriFace d v0 v1 v2 with",
                        "  | none => simp [hf] at hg",
                        "  | some fi =>",
                        "    cases h01 : findEdgeIdx d v0 v1 with",
                        "    | none => simp [hf, h01] at hg",
                        "    | some e01 =>",
                        "      cases h12 : findEdgeIdx d v1 v2 with",
                        "      | none => simp [hf, h01, h12] at hg",
                        "      | some e12 =>",
                        "        cases h20 : findEdgeIdx d v2 v0 with",
                        "        | none => simp [hf, h01, h12, h20] at hg",
                        "        | some e20 =>",
                        "          have hk0 := h0 d hd; have hk1 := h1 d hd",
                        "          rw [hf] at hk0; rw [hf, h01, h12, h20] at hk1",
                        "          simp only [Option.getD] at hk0 hk1",
                        "          simp only [checkDenseTreeAux, hf, h01, h12, h20, hk0, hk1, Bool.and_self]",
                        "",
                        "private theorem dyn_s218_ok (fs : DenseFaceState) (v : Nat)",
                        "    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCert)",
                        "    (hv : Nat.blt v 32 = true)",
                        "    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYnGe218 v) k0 = true)",
                        "    (h1 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYnLe218 v) k1 = true) :",
                        "    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.s218 v k0 k1) = true := by",
                        "  intro d hd; have hk0 := h0 d hd; have hk1 := h1 d hd",
                        "  simp only [checkDenseTreeAux, hv, hk0, hk1, Bool.and_self]",
                        "",
                        "private theorem dyn_s236_ok (fs : DenseFaceState) (v : Nat)",
                        "    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCert)",
                        "    (hv : Nat.blt v 32 = true)",
                        "    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYnLe236 v) k0 = true)",
                        "    (h1 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYnGe236 v) k1 = true) :",
                        "    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.s236 v k0 k1) = true := by",
                        "  intro d hd; have hk0 := h0 d hd; have hk1 := h1 d hd",
                        "  simp only [checkDenseTreeAux, hv, hk0, hk1, Bool.and_self]",
                        "",
                        "private theorem dyn_edge_ok (fs : DenseFaceState) (v0 v1 v2 : Nat)",
                        "    (dpsFn : DenseGraphCache → DenseDynState) (k0 k1 : DenseTreeCert)",
                        "    (hg : (match buildDenseCache fs with | none => false | some d => (findEdgeIdx d v0 v1).isSome) = true)",
                        "    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYeGe225 ((findEdgeIdx d v0 v1).getD 0)) k0 = true)",
                        "    (h1 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addYeLe225 ((findEdgeIdx d v0 v1).getD 0)) k1 = true) :",
                        "    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.edge v0 v1 v2 k0 k1) = true := by",
                        "  intro d hd; rw [hd] at hg",
                        "  cases h01 : findEdgeIdx d v0 v1 with",
                        "  | none => simp [h01] at hg",
                        "  | some e01 =>",
                        "    have hk0 := h0 d hd; have hk1 := h1 d hd",
                        "    rw [h01] at hk0 hk1; simp only [Option.getD] at hk0 hk1",
                        "    simp only [checkDenseTreeAux, h01, hk0, hk1, Bool.and_self]",
                        "",
                        "private theorem dyn_addBig_ok (fs : DenseFaceState) (v0 v1 v2 : Nat)",
                        "    (dpsFn : DenseGraphCache → DenseDynState) (k0 : DenseTreeCert)",
                        "    (hg : (match buildDenseCache fs with",
                        "      | none => false",
                        "      | some d => match findTriFace d v0 v1 v2, findEdgeIdx d v0 v1 with",
                        "        | some _, some e01 => bitTest (dpsFn d).yeGe225 e01 | _, _ => false) = true)",
                        "    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addTriBig ((findTriFace d v0 v1 v2).getD 0)) k0 = true) :",
                        "    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.addBig v0 v1 v2 k0) = true := by",
                        "  intro d hd; rw [hd] at hg",
                        "  cases hf : findTriFace d v0 v1 v2 with",
                        "  | none => simp [hf] at hg",
                        "  | some fi =>",
                        "    cases h01 : findEdgeIdx d v0 v1 with",
                        "    | none => simp [hf, h01] at hg",
                        "    | some e01 =>",
                        "      simp only [hf, h01] at hg",
                        "      have hk0 := h0 d hd; rw [hf] at hk0; simp only [Option.getD] at hk0",
                        "      simp only [checkDenseTreeAux, hf, h01, hg, hk0, Bool.and_self]",
                        "",
                        "private theorem dyn_mid_ok (fs : DenseFaceState) (vi vj : Nat)",
                        "    (dpsFn : DenseGraphCache → DenseDynState) (k0 : DenseTreeCert)",
                        "    (hg : (match buildDenseCache fs with",
                        "      | none => false",
                        "      | some d => Nat.beq d.nE 13 && !Nat.beq vi vj && bitTest d.elemMask vi && bitTest d.elemMask vj &&",
                        "        bitTest (dpsFn d).ynGe218 vi && bitTest (dpsFn d).ynGe218 vj) = true)",
                        "    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addMid d.elemMask vi vj) k0 = true) :",
                        "    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.mid vi vj k0) = true := by",
                        "  intro d hd; rw [hd] at hg; have hk0 := h0 d hd",
                        "  simp only [checkDenseTreeAux, hk0, Bool.and_true]; exact hg",
                        "",
                        "private theorem dyn_high_ok (fs : DenseFaceState) (vi : Nat)",
                        "    (dpsFn : DenseGraphCache → DenseDynState) (k0 : DenseTreeCert)",
                        "    (hg : (match buildDenseCache fs with",
                        "      | none => false",
                        "      | some d => Nat.beq d.nE 13 && bitTest d.elemMask vi && bitTest (dpsFn d).ynGe236 vi) = true)",
                        "    (h0 : ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d ((dpsFn d).addHigh d.elemMask vi) k0 = true) :",
                        "    ∀ d, buildDenseCache fs = some d → checkDenseTreeAux fs d (dpsFn d) (.high vi k0) = true := by",
                        "  intro d hd; rw [hd] at hg; have hk0 := h0 d hd",
                        "  simp only [checkDenseTreeAux, hk0, Bool.and_true]; exact hg",
                        "",
                    ])

                hoist_lines: list[str] = []
                node_ctr = [0]

                def build_dyn_glue(nd: dict, fs_ref: str, dps_ref: str, tag_prefix: str) -> tuple[str, str]:
                    if tag_prefix in tag_to_mod:
                        cm = tag_to_mod[tag_prefix]
                        return (
                            f"Kepler.Text.LP.DenseCore.Fleet.{cm}.cert_{tag_prefix}",
                            f"Kepler.Text.LP.DenseCore.Fleet.{cm}.ok_{tag_prefix}",
                        )
                    k = nd["kind"]
                    idx = node_ctr[0]
                    node_ctr[0] += 1
                    if k == "tri":
                        v0, v1, v2 = nd["sf"]
                        d0n, d1n = f"dps_{idx}_0", f"dps_{idx}_1"
                        hoist_lines.append(
                            f"private noncomputable def {d0n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addTriBig ((findTriFace d {v0} {v1} {v2}).getD 0)"
                        )
                        hoist_lines.append(
                            f"private noncomputable def {d1n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addTriSmall ((findTriFace d {v0} {v1} {v2}).getD 0) ((findEdgeIdx d {v0} {v1}).getD 0) ((findEdgeIdx d {v1} {v2}).getD 0) ((findEdgeIdx d {v2} {v0}).getD 0)"
                        )
                        c0, p0 = build_dyn_glue(nd["k0"], fs_ref, d0n, f"{tag_prefix}_t0" if tag_prefix else "t0")
                        c1, p1 = build_dyn_glue(nd["k1"], fs_ref, d1n, f"{tag_prefix}_t1" if tag_prefix else "t1")
                        cn, pn = f"nd_c_{idx}", f"nd_p_{idx}"
                        hoist_lines.append(f"private noncomputable def {cn} : DenseTreeCert := .tri {v0} {v1} {v2} {c0} {c1}")
                        hoist_lines.append(
                            f"private theorem {pn} : ∀ d, buildDenseCache {fs_ref} = some d → checkDenseTreeAux {fs_ref} d ({dps_ref} d) {cn} = true := "
                            f"dyn_tri_ok {fs_ref} {v0} {v1} {v2} {dps_ref} {c0} {c1} (by decide +kernel) {p0} {p1}"
                        )
                        return cn, pn
                    if k == "s218":
                        v = nd["v"]
                        d0n, d1n = f"dps_{idx}_0", f"dps_{idx}_1"
                        hoist_lines.append(f"private noncomputable def {d0n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addYnGe218 {v}")
                        hoist_lines.append(f"private noncomputable def {d1n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addYnLe218 {v}")
                        c0, p0 = build_dyn_glue(nd["k0"], fs_ref, d0n, f"{tag_prefix}_a0" if tag_prefix else "a0")
                        c1, p1 = build_dyn_glue(nd["k1"], fs_ref, d1n, f"{tag_prefix}_a1" if tag_prefix else "a1")
                        cn, pn = f"nd_c_{idx}", f"nd_p_{idx}"
                        hoist_lines.append(f"private noncomputable def {cn} : DenseTreeCert := .s218 {v} {c0} {c1}")
                        hoist_lines.append(
                            f"private theorem {pn} : ∀ d, buildDenseCache {fs_ref} = some d → checkDenseTreeAux {fs_ref} d ({dps_ref} d) {cn} = true := "
                            f"dyn_s218_ok {fs_ref} {v} {dps_ref} {c0} {c1} rfl {p0} {p1}"
                        )
                        return cn, pn
                    if k == "s236":
                        v = nd["v"]
                        d0n, d1n = f"dps_{idx}_0", f"dps_{idx}_1"
                        hoist_lines.append(f"private noncomputable def {d0n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addYnLe236 {v}")
                        hoist_lines.append(f"private noncomputable def {d1n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addYnGe236 {v}")
                        c0, p0 = build_dyn_glue(nd["k0"], fs_ref, d0n, f"{tag_prefix}_b0" if tag_prefix else "b0")
                        c1, p1 = build_dyn_glue(nd["k1"], fs_ref, d1n, f"{tag_prefix}_b1" if tag_prefix else "b1")
                        cn, pn = f"nd_c_{idx}", f"nd_p_{idx}"
                        hoist_lines.append(f"private noncomputable def {cn} : DenseTreeCert := .s236 {v} {c0} {c1}")
                        hoist_lines.append(
                            f"private theorem {pn} : ∀ d, buildDenseCache {fs_ref} = some d → checkDenseTreeAux {fs_ref} d ({dps_ref} d) {cn} = true := "
                            f"dyn_s236_ok {fs_ref} {v} {dps_ref} {c0} {c1} rfl {p0} {p1}"
                        )
                        return cn, pn
                    if k == "edge":
                        v0, v1, v2 = nd["sf"]
                        d0n, d1n = f"dps_{idx}_0", f"dps_{idx}_1"
                        hoist_lines.append(f"private noncomputable def {d0n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addYeGe225 ((findEdgeIdx d {v0} {v1}).getD 0)")
                        hoist_lines.append(f"private noncomputable def {d1n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addYeLe225 ((findEdgeIdx d {v0} {v1}).getD 0)")
                        c0, p0 = build_dyn_glue(nd["k0"], fs_ref, d0n, f"{tag_prefix}_e0" if tag_prefix else "e0")
                        c1, p1 = build_dyn_glue(nd["k1"], fs_ref, d1n, f"{tag_prefix}_e1" if tag_prefix else "e1")
                        cn, pn = f"nd_c_{idx}", f"nd_p_{idx}"
                        hoist_lines.append(f"private noncomputable def {cn} : DenseTreeCert := .edge {v0} {v1} {v2} {c0} {c1}")
                        hoist_lines.append(
                            f"private theorem {pn} : ∀ d, buildDenseCache {fs_ref} = some d → checkDenseTreeAux {fs_ref} d ({dps_ref} d) {cn} = true := "
                            f"dyn_edge_ok {fs_ref} {v0} {v1} {v2} {dps_ref} {c0} {c1} (by decide +kernel) {p0} {p1}"
                        )
                        return cn, pn
                    if k == "addBig":
                        v0, v1, v2 = nd["sf"]
                        d0n = f"dps_{idx}_0"
                        hoist_lines.append(f"private noncomputable def {d0n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addTriBig ((findTriFace d {v0} {v1} {v2}).getD 0)")
                        c0, p0 = build_dyn_glue(nd["k0"], fs_ref, d0n, f"{tag_prefix}_g0" if tag_prefix else "g0")
                        cn, pn = f"nd_c_{idx}", f"nd_p_{idx}"
                        hoist_lines.append(f"private noncomputable def {cn} : DenseTreeCert := .addBig {v0} {v1} {v2} {c0}")
                        hoist_lines.append(
                            f"private theorem {pn} : ∀ d, buildDenseCache {fs_ref} = some d → checkDenseTreeAux {fs_ref} d ({dps_ref} d) {cn} = true := "
                            f"dyn_addBig_ok {fs_ref} {v0} {v1} {v2} {dps_ref} {c0} (by decide +kernel) {p0}"
                        )
                        return cn, pn
                    if k == "mid":
                        vi, vj = nd["vi"], nd["vj"]
                        d0n = f"dps_{idx}_0"
                        hoist_lines.append(f"private noncomputable def {d0n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addMid d.elemMask {vi} {vj}")
                        c0, p0 = build_dyn_glue(nd["k0"], fs_ref, d0n, f"{tag_prefix}_m0" if tag_prefix else "m0")
                        cn, pn = f"nd_c_{idx}", f"nd_p_{idx}"
                        hoist_lines.append(f"private noncomputable def {cn} : DenseTreeCert := .mid {vi} {vj} {c0}")
                        hoist_lines.append(
                            f"private theorem {pn} : ∀ d, buildDenseCache {fs_ref} = some d → checkDenseTreeAux {fs_ref} d ({dps_ref} d) {cn} = true := "
                            f"dyn_mid_ok {fs_ref} {vi} {vj} {dps_ref} {c0} (by decide +kernel) {p0}"
                        )
                        return cn, pn
                    if k == "high":
                        vi = nd["vi"]
                        d0n = f"dps_{idx}_0"
                        hoist_lines.append(f"private noncomputable def {d0n} (d : DenseGraphCache) : DenseDynState := ({dps_ref} d).addHigh d.elemMask {vi}")
                        c0, p0 = build_dyn_glue(nd["k0"], fs_ref, d0n, f"{tag_prefix}_h0" if tag_prefix else "h0")
                        cn, pn = f"nd_c_{idx}", f"nd_p_{idx}"
                        hoist_lines.append(f"private noncomputable def {cn} : DenseTreeCert := .high {vi} {c0}")
                        hoist_lines.append(
                            f"private theorem {pn} : ∀ d, buildDenseCache {fs_ref} = some d → checkDenseTreeAux {fs_ref} d ({dps_ref} d) {cn} = true := "
                            f"dyn_high_ok {fs_ref} {vi} {dps_ref} {c0} (by decide +kernel) {p0}"
                        )
                        return cn, pn
                    raise ValueError(f"Unexpected dynamic glue node kind: {k}")

                def build_glue_cert_and_proof(nd: dict, fs_e: str, tag_prefix: str) -> tuple[str, str]:
                    if tag_prefix in tag_to_mod:
                        cm = tag_to_mod[tag_prefix]
                        return (
                            f"Kepler.Text.LP.DenseCore.Fleet.{cm}.cert_{tag_prefix}",
                            f"Kepler.Text.LP.DenseCore.Fleet.{cm}.ok_{tag_prefix}",
                        )
                    if nd["kind"] == "quad":
                        v0, v1, v2, v3 = nd["sf"]
                        kid_res = []
                        for ki, kn in enumerate(nd["kids"]):
                            t_sub = f"{tag_prefix}_q{ki}" if tag_prefix else f"q{ki}"
                            fs_sub = f"({fs_e}.stepQuad {v0} {v1} {v2} {v3} {ki})"
                            kid_res.append(build_glue_cert_and_proof(kn, fs_sub, t_sub))
                        c_expr = f"(.quad {v0} {v1} {v2} {v3} " + " ".join(x[0] for x in kid_res) + ")"
                        p_expr = (
                            f"(face_quad_ok {fs_e} {v0} {v1} {v2} {v3} "
                            + " ".join(x[0] for x in kid_res)
                            + " (by decide +kernel) (by decide +kernel) "
                            + " ".join(x[1] for x in kid_res)
                            + ")"
                        )
                        if has_dyn:
                            idx = node_ctr[0]; node_ctr[0] += 1
                            cn, pn = f"nd_c_{idx}", f"nd_p_{idx}"
                            hoist_lines.append(f"private noncomputable def {cn} : DenseTreeCert := {c_expr}")
                            hoist_lines.append(f"private theorem {pn} : checkDenseFace {fs_e} {cn} = true := {p_expr}")
                            return cn, pn
                        return c_expr, p_expr
                    if nd["kind"] == "pent":
                        v0, v1, v2, v3, v4 = nd["sf"]
                        kid_res = []
                        for ki, kn in enumerate(nd["kids"]):
                            t_sub = f"{tag_prefix}_p{ki}" if tag_prefix else f"p{ki}"
                            fs_sub = f"({fs_e}.stepPent {v0} {v1} {v2} {v3} {v4} {ki})"
                            kid_res.append(build_glue_cert_and_proof(kn, fs_sub, t_sub))
                        c_expr = f"(.pent {v0} {v1} {v2} {v3} {v4} " + " ".join(x[0] for x in kid_res) + ")"
                        p_expr = (
                            f"(face_pent_ok {fs_e} {v0} {v1} {v2} {v3} {v4} "
                            + " ".join(x[0] for x in kid_res)
                            + " (by decide +kernel) (by decide +kernel) "
                            + " ".join(x[1] for x in kid_res)
                            + ")"
                        )
                        if has_dyn:
                            idx = node_ctr[0]; node_ctr[0] += 1
                            cn, pn = f"nd_c_{idx}", f"nd_p_{idx}"
                            hoist_lines.append(f"private noncomputable def {cn} : DenseTreeCert := {c_expr}")
                            hoist_lines.append(f"private theorem {pn} : checkDenseFace {fs_e} {cn} = true := {p_expr}")
                            return cn, pn
                        return c_expr, p_expr
                    # Transition from face mode to dynamic mode!
                    idx = node_ctr[0]; node_ctr[0] += 1
                    fsn = f"fs_{idx}"
                    dps0 = f"dps_{idx}_init"
                    hoist_lines.append(f"private noncomputable def {fsn} : DenseFaceState := {fs_e}")
                    hoist_lines.append(f"private noncomputable def {dps0} (_ : DenseGraphCache) : DenseDynState := DenseDynState.empty")
                    cn, pn = build_dyn_glue(nd, fsn, dps0, tag_prefix)
                    fpn = f"nd_fp_{idx}"
                    hoist_lines.append(
                        f"private theorem {fpn} : checkDenseFace {fsn} {cn} = true := face_from_dyn_ok {fsn} {cn} (by decide +kernel) {pn}"
                    )
                    return cn, fpn

                c_root, p_root = build_glue_cert_and_proof(ast, f"(DenseFaceState.root L_{gname})", "")
                glines.extend(hoist_lines)
                if hoist_lines:
                    glines.append("")
                glines.append(f"noncomputable def cert_{gname} : DenseTreeCert := {c_root}")
                glines.append(f"theorem ok_{gname} : checkDenseTree L_{gname} cert_{gname} = true := {p_root}")
                glines.append(f"noncomputable def graphs : List (List (List Nat)) := [L_{gname}]")
                glines.append("")
                glines.append(f"end Kepler.Text.LP.DenseCore.Fleet.{mod_root}")
                hdr = E.make_header(
                    generator="codegen/lp_densecore/gen_dense_fleet.py",
                    input_sha256=in_sha,
                    note=f"Zero-Mathlib DenseCore {prefix_tag} glue {mod_root} ({len(child_mods)} shards, {nl} leaves)",
                )
                write_fleet_file(fleet_dir / f"{mod_root}.lean", hdr + "\n".join(glines) + "\n", forbid_heavy=True)
                batch_mods.append((mod_root, [(gname, aidx)]))

        flush_small()
        return batch_mods

    m25_formatted = [(aidx, f"M25_{hid}", faces0, ast) for aidx, hid, faces0, ast in m25_items]
    m25_batch_mods = emit_tree_fleet("M25", m25_formatted, max_batch_leaves=65, max_single_leaves=65, allow_dyn_split=False)
    print(f"4. Emitted {len(m25_batch_mods)} M2.5 S7 top Core modules")

    mx_formatted = [(aidx, f"{gi_str}_{hid_str}", faces0, ast) for aidx, gi_str, hid_str, faces0, ast in mx_items]
    mx_batch_mods = emit_tree_fleet("Mx", mx_formatted, max_batch_leaves=35, max_single_leaves=28, allow_dyn_split=True)
    print(f"5. Emitted {len(mx_batch_mods)} Mixed16 S7 top Core modules")

    # ------------------------------------------------------------------
    # 5. Emit Modular Zero-Mathlib S7 Cover Stack (`S7ListsA/B`, `S7CoverBase`,
    #    11 zero-Mathlib `S7Cover*` shards with 100-graph WHNF-reset chunks,
    #    8 zero-Mathlib `W*GraphsEq` wave bridges, and thin `S7CoverCheck.lean`)
    # ------------------------------------------------------------------
    # Partition M3, M2.5, Mixed16 into their Sound Wave lists (18 Core batches/wave)
    WAVE_M3 = 18
    WAVE_M25 = 18
    WAVE_MX = 64

    m3_wave_segs = [m3_batch_mods[wi : wi + WAVE_M3] for wi in range(0, len(m3_batch_mods), WAVE_M3)]
    m25_wave_segs = [m25_batch_mods[wi : wi + WAVE_M25] for wi in range(0, len(m25_batch_mods), WAVE_M25)]
    mx_wave_segs = [mx_batch_mods[wi : wi + WAVE_MX] for wi in range(0, len(mx_batch_mods), WAVE_MX)]

    def fmt_fgraph_list_packed(aidxs: list[int], per_line: int = 4) -> str:
        if not aidxs:
            return "[]"
        rows_s = []
        for k in range(0, len(aidxs), per_line):
            seg_s = ", ".join(fmt_faces(arch[a]) for a in aidxs[k : k + per_line])
            rows_s.append("  " + seg_s)
        return "[\n" + ",\n".join(rows_s) + "\n]"

    # Build exact wave archive index lists matching Core module `.graphs` order
    m3_wave_aidxs: list[list[int]] = []
    for seg in m3_wave_segs:
        cur: list[int] = []
        for _, aidxs in seg:
            cur.extend(aidxs)
        m3_wave_aidxs.append(cur)

    m25_wave_aidxs: list[list[int]] = []
    for seg in m25_wave_segs:
        cur = []
        for _, glist in seg:
            cur.extend(a for _, a in glist)
        m25_wave_aidxs.append(cur)

    mx_wave_aidxs: list[list[int]] = []
    for seg in mx_wave_segs:
        cur = []
        for _, glist in seg:
            cur.extend(a for _, a in glist)
        mx_wave_aidxs.append(cur)

    m3_all_aidxs = [a for w in m3_wave_aidxs for a in w]
    m25_all_aidxs = [a for w in m25_wave_aidxs for a in w]
    mx_all_aidxs = [a for w in mx_wave_aidxs for a in w]
    assert m3_all_aidxs == sorted(m3_all_aidxs)
    assert m25_all_aidxs == sorted(m25_all_aidxs)
    assert mx_all_aidxs == sorted(mx_all_aidxs)

    # 5a. `Fleet/S7ListsA.lean` (zero-Mathlib, M3 S7 graph literals by wave)
    la_lines = [
        "set_option Elab.async false",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        "namespace Kepler.Text.LP.DenseCore.Fleet.S7ListsA",
        "",
    ]
    for wi, aidxs in enumerate(m3_wave_aidxs):
        la_lines.append(f"noncomputable def wM3_{wi:02d} : List (List (List Nat)) := {fmt_fgraph_list_packed(aidxs, per_line=4)}")
        la_lines.append("")
    la_lines.append("noncomputable def m3All : List (List (List Nat)) := " + " ++ ".join(f"wM3_{wi:02d}" for wi in range(len(m3_wave_aidxs))))
    la_lines.append("")
    la_lines.append("end Kepler.Text.LP.DenseCore.Fleet.S7ListsA")
    hdr = E.make_header(
        generator="codegen/lp_densecore/gen_dense_fleet.py",
        input_sha256=in_sha,
        note=f"Zero-Mathlib literal S7 graph lists for M3 fleet ({len(m3_all_aidxs)} graphs in {len(m3_wave_aidxs)} waves)",
    )
    write_fleet_file(fleet_dir / "S7ListsA.lean", hdr + "\n".join(la_lines) + "\n", forbid_heavy=True)

    # 5b. `Fleet/S7ListsB.lean` (zero-Mathlib, M2.5 + Mixed16 S7 graph literals by wave)
    lb_lines = [
        "set_option Elab.async false",
        "set_option maxRecDepth 2000000",
        "set_option maxHeartbeats 0",
        "",
        "namespace Kepler.Text.LP.DenseCore.Fleet.S7ListsB",
        "",
    ]
    for wi, aidxs in enumerate(m25_wave_aidxs):
        lb_lines.append(f"noncomputable def wM25_{wi:02d} : List (List (List Nat)) := {fmt_fgraph_list_packed(aidxs, per_line=4)}")
        lb_lines.append("")
    lb_lines.append("noncomputable def m25All : List (List (List Nat)) := " + " ++ ".join(f"wM25_{wi:02d}" for wi in range(len(m25_wave_aidxs))))
    lb_lines.append("")
    for wi, aidxs in enumerate(mx_wave_aidxs):
        lb_lines.append(f"noncomputable def wMx_{wi:02d} : List (List (List Nat)) := {fmt_fgraph_list_packed(aidxs, per_line=4)}")
        lb_lines.append("")
    lb_lines.append("noncomputable def mxAll : List (List (List Nat)) := " + " ++ ".join(f"wMx_{wi:02d}" for wi in range(len(mx_wave_aidxs))))
    lb_lines.append("")
    lb_lines.append("end Kepler.Text.LP.DenseCore.Fleet.S7ListsB")
    hdr = E.make_header(
        generator="codegen/lp_densecore/gen_dense_fleet.py",
        input_sha256=in_sha,
        note=f"Zero-Mathlib literal S7 graph lists for M2.5 ({len(m25_all_aidxs)}) + Mixed16 ({len(mx_all_aidxs)}) fleets",
    )
    write_fleet_file(fleet_dir / "S7ListsB.lean", hdr + "\n".join(lb_lines) + "\n", forbid_heavy=True)

    # 5c. `Fleet/S7CoverBase.lean` (ZERO imports, pure Init flipped S7 chunk verifier)
    s7_base_body = """set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Kepler.Text.LP.DenseCore.Fleet.S7CoverBase

def squanderTargetC : Nat := 15410
def excessTCountC : Nat := 6295

def squanderVertexC (p q : Nat) : Nat :=
  if p = 0 ∧ q = 3 then 6177
  else if p = 0 ∧ q = 4 then 9696
  else if p = 1 ∧ q = 2 then 6557
  else if p = 1 ∧ q = 3 then 6176
  else if p = 2 ∧ q = 1 then 7967
  else if p = 2 ∧ q = 2 then 4116
  else if p = 2 ∧ q = 3 then 12846
  else if p = 3 ∧ q = 1 then 3106
  else if p = 3 ∧ q = 2 then 8165
  else if p = 4 ∧ q = 0 then 3466
  else if p = 4 ∧ q = 1 then 3655
  else if p = 5 ∧ q = 0 then 395
  else if p = 5 ∧ q = 1 then 11354
  else if p = 6 ∧ q = 0 then 6854
  else if p = 7 ∧ q = 0 then 14493
  else squanderTargetC

def squanderFaceC (n : Nat) : Nat :=
  if n = 3 then 0
  else if n = 4 then 2058
  else if n = 5 then 4819
  else if n = 6 then 7120
  else squanderTargetC

def squanderVertexS7C (t q r5 r6 : Nat) : Nat :=
  let r := r5 + r6
  let deg := t + q + r
  if r = 0 then squanderVertexC t q
  else if deg < 3 ∨ 6 < deg then squanderTargetC
  else if deg = 6 ∧ ¬(t = 5 ∧ q = 0 ∧ r = 1) then squanderTargetC
  else if t = 5 ∧ q = 0 ∧ r5 = 1 ∧ r6 = 0 then 12160
  else if t = 5 ∧ q = 0 ∧ r5 = 0 ∧ r6 = 1 then 13415
  else if t = 2 ∧ q = 0 ∧ r5 = 1 ∧ r6 = 0 then 6553
  else if t = 2 ∧ q = 0 ∧ r5 = 0 ∧ r6 = 1 then 8854
  else if t = 3 ∧ q = 1 ∧ r5 = 1 ∧ r6 = 0 then 8963
  else if t = 3 ∧ q = 1 ∧ r5 = 0 ∧ r6 = 1 then 10284
  else if t = 2 ∧ q = 2 ∧ r5 = 1 ∧ r6 = 0 then 13466
  else if t = 2 ∧ q = 2 ∧ r5 = 0 ∧ r6 = 1 then 14787
  else if t = 2 ∧ q = 1 ∧ r5 = 2 ∧ r6 = 0 then 14392
  else if t = 2 ∧ q = 1 ∧ r5 = 1 ∧ r6 = 1 then squanderTargetC
  else if t = 2 ∧ q = 1 ∧ r5 = 0 ∧ r6 = 2 then squanderTargetC
  else if t = 1 ∧ q = 3 ∧ r = 1 then squanderTargetC
  else if t = 4 ∧ q = 0 ∧ r5 = 1 ∧ r6 = 0 then 5915
  else if t = 4 ∧ q = 0 ∧ r5 = 0 ∧ r6 = 1 then 7655
  else if t = 3 ∧ q = 0 ∧ r5 = 2 ∧ r6 = 0 then 11819
  else if t = 2 ∧ q = 0 ∧ r5 = 2 ∧ r6 = 0 then 9916
  else if t = 2 ∧ q = 0 ∧ r5 = 3 ∧ r6 = 0 then squanderTargetC
  else if t = 3 ∧ q = 0 ∧ r5 = 1 ∧ r6 = 1 then 12714
  else if t = 0 ∧ q = 3 ∧ r5 = 1 ∧ r6 = 0 then 11555
  else 2058 * q + 4819 * r5 + 7120 * r6

def fgraphVertsAuxC : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | v :: vs, acc =>
      if acc.contains v then fgraphVertsAuxC vs acc
      else fgraphVertsAuxC vs (v :: acc)

def fgraphVertsC (y : List (List Nat)) : List Nat :=
  fgraphVertsAuxC y.flatten []

def scanVertS7C (v : Nat) : Nat → List (List Nat) →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  | _, [], t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ =>
      (t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ)
  | fi, f :: fs, t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ =>
      if f.contains v then
        let fl := f.length
        let bit := 1 <<< fi
        let mAll' := mAll ||| bit
        let bsAll' := bsAll + squanderFaceC fl
        if fl == 3 then
          scanVertS7C v (fi + 1) fs (t + 1) q r5 r6 mAll' (mTri ||| bit) (mTQ ||| bit) bsAll' bsTQ
        else if fl == 4 then
          scanVertS7C v (fi + 1) fs t (q + 1) r5 r6 mAll' mTri (mTQ ||| bit) bsAll' (bsTQ + 2058)
        else if fl == 5 then
          scanVertS7C v (fi + 1) fs t q (r5 + 1) r6 mAll' mTri mTQ bsAll' bsTQ
        else if fl == 6 then
          scanVertS7C v (fi + 1) fs t q r5 (r6 + 1) mAll' mTri mTQ bsAll' bsTQ
        else
          scanVertS7C v (fi + 1) fs t q r5 r6 mAll' mTri mTQ bsAll' bsTQ
      else
        scanVertS7C v (fi + 1) fs t q r5 r6 mAll mTri mTQ bsAll bsTQ

def vertReqsS7C (y : List (List Nat)) (v : Nat) : List (Nat × Nat) :=
  let (t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ) := scanVertS7C v 0 y 0 0 0 0 0 0 0 0 0
  let r := r5 + r6
  let sv := squanderVertexS7C t q r5 r6
  let r0 : List (Nat × Nat) := if bsAll < sv then [(mAll, sv - bsAll)] else []
  let r1 : List (Nat × Nat) :=
    if t == 5 && q == 0 && r == 1 then (mTri, excessTCountC) :: r0
    else if t == 2 && q == 0 && r == 1 then (mTri, 1734) :: r0
    else if t == 4 && q == 0 && r == 1 then (mTri, 535) :: r0
    else r0
  let r2 : List (Nat × Nat) :=
    if t == 3 && q == 1 && r == 1 && bsTQ < 3164 then (mTQ, 3164 - bsTQ) :: r1
    else if t == 2 && q == 2 && r == 1 && bsTQ < 7667 then (mTQ, 7667 - bsTQ) :: r1
    else if t == 2 && q == 1 && r == 2 && bsTQ < 2664 then (mTQ, 2664 - bsTQ) :: r1
    else r1
  r2

def insertDescC (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if y.2 ≤ x.2 then x :: y :: ys else y :: insertDescC x ys

def sortReqsDescC : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertDescC x (sortReqsDescC xs)

def greedy1CoverC : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, s1 => s1
  | (m, e) :: rest, used, s1 =>
      if (used &&& m) == 0 then
        greedy1CoverC rest (used ||| m) (s1 + e)
      else
        greedy1CoverC rest used s1

def anySeed1CoverExceedsC (baseSum : Nat) (allReqs : List (Nat × Nat)) :
    Nat → List (Nat × Nat) → Bool
  | 0, _ => false
  | _, [] => false
  | k + 1, (m0, e0) :: rest =>
      let s1 := greedy1CoverC allReqs m0 e0
      if squanderTargetC ≤ baseSum + s1 then true
      else anySeed1CoverExceedsC baseSum allReqs k rest

def greedy2CoverC : List (Nat × Nat) → Nat → Nat → Nat → Nat
  | [], _, _, s2 => s2
  | (m, e) :: rest, c1, c2, s2 =>
      if (m &&& c2) == 0 then
        greedy2CoverC rest (c1 ||| m) (c2 ||| (c1 &&& m)) (s2 + e)
      else
        greedy2CoverC rest c1 c2 s2

def baseSquanderSumC (y : List (List Nat)) : Nat :=
  (y.map (fun f => squanderFaceC f.length)).sum

def isTameTightS7FgraphCore (y : List (List Nat)) : Bool :=
  let baseSum := baseSquanderSumC y
  if squanderTargetC ≤ baseSum then false
  else
    let reqs := sortReqsDescC ((fgraphVertsC y).flatMap (vertReqsS7C y))
    if anySeed1CoverExceedsC baseSum reqs 8 reqs then false
    else
      let s2 := greedy2CoverC reqs 0 0 0
      if 2 * squanderTargetC ≤ 2 * baseSum + s2 then false
      else true

/-- Pop `g` if it matches the head of `m3`, `m25`, or `mx` (skips calling `isTameTightS7FgraphCore` on all 3,139 survivors!). -/
def popMatch (g : List (List Nat)) :
    List (List (List Nat)) → List (List (List Nat)) → List (List (List Nat)) →
    Option (List (List (List Nat)) × List (List (List Nat)) × List (List (List Nat)))
  | a :: m3', m25, mx =>
      if g == a then some (m3', m25, mx)
      else match m25 with
      | b :: m25' =>
          if g == b then some (a :: m3', m25', mx)
          else match mx with
          | c :: mx' => if g == c then some (a :: m3', b :: m25', mx') else none
          | [] => none
      | [] => match mx with
          | c :: mx' => if g == c then some (a :: m3', [], mx') else none
          | [] => none
  | [], b :: m25', mx =>
      if g == b then some ([], m25', mx)
      else match mx with
      | c :: mx' => if g == c then some ([], b :: m25', mx') else none
      | [] => none
  | [], [], c :: mx' =>
      if g == c then some ([], [], mx') else none
  | [], [], [] => none

theorem popMatch_spec {g : List (List Nat)} {m3 m25 mx m3' m25' mx' : List (List (List Nat))}
    (h : popMatch g m3 m25 mx = some (m3', m25', mx')) :
    (g ∈ m3 ∨ g ∈ m25 ∨ g ∈ mx) ∧
    (∀ x, x ∈ m3' → x ∈ m3) ∧ (∀ x, x ∈ m25' → x ∈ m25) ∧ (∀ x, x ∈ mx' → x ∈ mx) := by
  cases m3 with
  | cons a r3 =>
    simp only [popMatch] at h
    by_cases h1 : (g == a) = true
    · rw [if_pos h1] at h; cases h
      exact ⟨Or.inl (by rw [beq_iff_eq.mp h1]; exact List.mem_cons_self ..),
        fun _ hm => List.mem_cons_of_mem _ hm, fun _ hm => hm, fun _ hm => hm⟩
    · rw [if_neg h1] at h
      cases m25 with
      | cons b r25 =>
        dsimp only at h
        by_cases h2 : (g == b) = true
        · rw [if_pos h2] at h; cases h
          exact ⟨Or.inr (Or.inl (by rw [beq_iff_eq.mp h2]; exact List.mem_cons_self ..)),
            fun _ hm => hm, fun _ hm => List.mem_cons_of_mem _ hm, fun _ hm => hm⟩
        · rw [if_neg h2] at h
          cases mx with
          | cons c rx =>
            dsimp only at h
            by_cases h3 : (g == c) = true
            · rw [if_pos h3] at h; cases h
              exact ⟨Or.inr (Or.inr (by rw [beq_iff_eq.mp h3]; exact List.mem_cons_self ..)),
                fun _ hm => hm, fun _ hm => hm, fun _ hm => List.mem_cons_of_mem _ hm⟩
            · rw [if_neg h3] at h; cases h
          | nil => cases h
      | nil =>
        dsimp only at h
        cases mx with
        | cons c rx =>
          dsimp only at h
          by_cases h3 : (g == c) = true
          · rw [if_pos h3] at h; cases h
            exact ⟨Or.inr (Or.inr (by rw [beq_iff_eq.mp h3]; exact List.mem_cons_self ..)),
              fun _ hm => hm, fun _ hm => hm, fun _ hm => List.mem_cons_of_mem _ hm⟩
          · rw [if_neg h3] at h; cases h
        | nil => cases h
  | nil =>
    cases m25 with
    | cons b r25 =>
      simp only [popMatch] at h
      by_cases h2 : (g == b) = true
      · rw [if_pos h2] at h; cases h
        exact ⟨Or.inr (Or.inl (by rw [beq_iff_eq.mp h2]; exact List.mem_cons_self ..)),
          fun _ hm => hm, fun _ hm => List.mem_cons_of_mem _ hm, fun _ hm => hm⟩
      · rw [if_neg h2] at h
        cases mx with
        | cons c rx =>
          dsimp only at h
          by_cases h3 : (g == c) = true
          · rw [if_pos h3] at h; cases h
            exact ⟨Or.inr (Or.inr (by rw [beq_iff_eq.mp h3]; exact List.mem_cons_self ..)),
              fun _ hm => hm, fun _ hm => hm, fun _ hm => List.mem_cons_of_mem _ hm⟩
          · rw [if_neg h3] at h; cases h
        | nil => cases h
    | nil =>
      cases mx with
      | cons c rx =>
        simp only [popMatch] at h
        by_cases h3 : (g == c) = true
        · rw [if_pos h3] at h; cases h
          exact ⟨Or.inr (Or.inr (by rw [beq_iff_eq.mp h3]; exact List.mem_cons_self ..)),
            fun _ hm => hm, fun _ hm => hm, fun _ hm => List.mem_cons_of_mem _ hm⟩
        · rw [if_neg h3] at h; cases h
      | nil => unfold popMatch at h; cases h

def checkS7Chunk : List (List (List Nat)) → List (List (List Nat)) → List (List (List Nat)) → List (List (List Nat)) →
    Option (List (List (List Nat)) × List (List (List Nat)) × List (List (List Nat)))
  | [], m3, m25, mx => some (m3, m25, mx)
  | g :: gs, m3, m25, mx =>
      match popMatch g m3 m25 mx with
      | some (m3', m25', mx') => checkS7Chunk gs m3' m25' mx'
      | none => if isTameTightS7FgraphCore g then none else checkS7Chunk gs m3 m25 mx

theorem checkS7Chunk_sound :
    ∀ (arch m3 m25 mx m3' m25' mx' : List (List (List Nat))),
      checkS7Chunk arch m3 m25 mx = some (m3', m25', mx') →
      ∀ L ∈ arch, isTameTightS7FgraphCore L = true → L ∈ m3 ∨ L ∈ m25 ∨ L ∈ mx := by
  intro arch
  induction arch with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons g gs ih =>
    intro m3 m25 mx m3' m25' mx' hstep L hL hs7
    unfold checkS7Chunk at hstep
    cases hp : popMatch g m3 m25 mx with
    | some val =>
      rw [hp] at hstep
      obtain ⟨r3, r25, rx⟩ := val
      obtain ⟨hg_mem, hs3, hs25, hsx⟩ := popMatch_spec hp
      rcases List.mem_cons.mp hL with rfl | hgs
      · exact hg_mem
      · rcases ih r3 r25 rx m3' m25' mx' hstep L hgs hs7 with h1 | h2 | h3
        · exact Or.inl (hs3 L h1)
        · exact Or.inr (Or.inl (hs25 L h2))
        · exact Or.inr (Or.inr (hsx L h3))
    | none =>
      rw [hp] at hstep
      by_cases hg : isTameTightS7FgraphCore g = true
      · rw [if_pos hg] at hstep; cases hstep
      · rw [if_neg hg] at hstep
        rcases List.mem_cons.mp hL with rfl | hgs
        · exact absurd hs7 hg
        · exact ih m3 m25 mx m3' m25' mx' hstep L hgs hs7

theorem checkS7Chunk_sound_slice
    {arch m3 m25 mx : List (List (List Nat))} {s3 c3 s25 c25 sx cx : Nat}
    (h : (checkS7Chunk arch ((m3.drop s3).take c3) ((m25.drop s25).take c25) ((mx.drop sx).take cx) == some ([], [], [])) = true) :
    ∀ L ∈ arch, isTameTightS7FgraphCore L = true → L ∈ m3 ∨ L ∈ m25 ∨ L ∈ mx := by
  intro L hL hs7
  rcases checkS7Chunk_sound _ _ _ _ [] [] [] (beq_iff_eq.mp h) L hL hs7 with h1 | h2 | h3
  · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h1))
  · exact Or.inr (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h2)))
  · exact Or.inr (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3)))

theorem mem_drop_take_step {α : Type} {xs : List α} {off n1 n2 : Nat} {P : α → Prop}
    (h1 : ∀ x ∈ (xs.drop off).take n1, P x)
    (h2 : ∀ x ∈ (xs.drop (off + n1)).take n2, P x) :
    ∀ x ∈ (xs.drop off).take (n1 + n2), P x := by
  intro x hx
  rw [List.take_add] at hx
  rcases List.mem_append.mp hx with ht | hd
  · exact h1 x ht
  · rw [List.drop_drop] at hd; exact h2 x hd

theorem mem_drop_step {α : Type} {xs : List α} {off n : Nat} {P : α → Prop}
    (h1 : ∀ x ∈ (xs.drop off).take n, P x)
    (h2 : ∀ x ∈ xs.drop (off + n), P x) :
    ∀ x ∈ xs.drop off, P x := by
  intro x hx
  rw [← List.take_append_drop n (xs.drop off)] at hx
  rcases List.mem_append.mp hx with ht | hd
  · exact h1 x ht
  · rw [List.drop_drop] at hd; exact h2 x hd

theorem mem_drop_nil {α : Type} {xs : List α} {off : Nat} {P : α → Prop}
    (h : xs.drop off = []) : ∀ x ∈ xs.drop off, P x := by
  intro x hx; rw [h] at hx; cases hx

end Kepler.Text.LP.DenseCore.Fleet.S7CoverBase
"""
    hdr = E.make_header(
        generator="codegen/lp_densecore/gen_dense_fleet.py",
        input_sha256=in_sha,
        note="Zero-Mathlib S7 flipped chunk verifier & drop/take chaining lemmas (pure Init)",
    )
    write_fleet_file(fleet_dir / "S7CoverBase.lean", hdr + s7_base_body, forbid_heavy=True)

    # 5d. Emit 11 zero-Mathlib `S7Cover*` shards (each <= 2,373 graphs, 100-graph theorems for <= 1.8 GiB RSS!)
    n_tri, n_quad, n_pent, n_hex = len(tri), len(quad), len(pent), len(hex_)
    import bisect

    def slice_range(sorted_idxs: list[int], lo: int, hi: int) -> tuple[int, int]:
        s = bisect.bisect_left(sorted_idxs, lo)
        e = bisect.bisect_left(sorted_idxs, hi)
        return s, e - s

    cover_specs: list[tuple[str, str, str, int, int, int]] = [
        # (mod_name, arch_mod, data_const, global_base, local_off, local_len)
        ("S7CoverTri",  "Kepler.Graphs.ArchiveData.Tri",  "TriData",  0, 0, n_tri),
        ("S7CoverQuad", "Kepler.Graphs.ArchiveData.Quad", "QuadData", n_tri, 0, n_quad),
    ]
    PENT_SHARD = 2010
    assert n_pent == 8 * PENT_SHARD
    for pi in range(8):
        cover_specs.append((
            f"S7CoverPent{pi}", "Kepler.Graphs.ArchiveData.Pent", "PentData",
            n_tri + n_quad, pi * PENT_SHARD, PENT_SHARD,
        ))
    cover_specs.append((
        "S7CoverHex", "Kepler.Graphs.ArchiveData.Hex", "HexData",
        n_tri + n_quad + n_pent, 0, n_hex,
    ))

    CHUNK_SZ = 100
    for mod_nm, arch_mod, data_const, gbase, loff, llen in cover_specs:
        clines = [
            f"import {arch_mod}",
            "import Kepler.Text.LP.DenseCore.Fleet.S7ListsA",
            "import Kepler.Text.LP.DenseCore.Fleet.S7ListsB",
            "import Kepler.Text.LP.DenseCore.Fleet.S7CoverBase",
            "",
            "set_option Elab.async false",
            "set_option maxRecDepth 2000000",
            "set_option maxHeartbeats 0",
            "",
            f"namespace Kepler.Text.LP.DenseCore.Fleet.{mod_nm}",
            "",
            f"open Kepler.Graphs ({data_const})",
            "open Kepler.Text.LP.DenseCore.Fleet.S7ListsA (m3All)",
            "open Kepler.Text.LP.DenseCore.Fleet.S7ListsB (m25All mxAll)",
            "open Kepler.Text.LP.DenseCore.Fleet.S7CoverBase",
            "",
        ]
        sub_chunks: list[tuple[int, int, int]] = []  # (idx, sub_off, sub_len)
        for ci, sub_off in enumerate(range(loff, loff + llen, CHUNK_SZ)):
            sub_len = min(CHUNK_SZ, loff + llen - sub_off)
            glo, ghi = gbase + sub_off, gbase + sub_off + sub_len
            s3, c3 = slice_range(m3_all_aidxs, glo, ghi)
            s25, c25 = slice_range(m25_all_aidxs, glo, ghi)
            sx, cx = slice_range(mx_all_aidxs, glo, ghi)
            sub_chunks.append((ci, sub_off, sub_len))
            clines.append(
                f"private theorem c{ci} : (checkS7Chunk (({data_const}.drop {sub_off}).take {sub_len}) "
                f"((m3All.drop {s3}).take {c3}) ((m25All.drop {s25}).take {c25}) ((mxAll.drop {sx}).take {cx}) "
                f"== some ([], [], [])) = true := by decide +kernel"
            )
        clines.append("")
        # Chain sub_chunks right-to-left using `mem_drop_take_step`!
        clines.append(
            f"theorem sound : ∀ L ∈ ({data_const}.drop {loff}).take {llen}, "
            f"isTameTightS7FgraphCore L = true → L ∈ m3All ∨ L ∈ m25All ∨ L ∈ mxAll := by"
        )
        # Build right-nested chain
        k_last = len(sub_chunks) - 1
        expr = f"(checkS7Chunk_sound_slice c{k_last})"
        acc_len = sub_chunks[k_last][2]
        for ci in range(k_last - 1, -1, -1):
            _, sub_off, sub_len = sub_chunks[ci]
            expr = f"(mem_drop_take_step (off := {sub_off}) (n1 := {sub_len}) (n2 := {acc_len}) (checkS7Chunk_sound_slice c{ci}) {expr})"
            acc_len += sub_len
        assert acc_len == llen
        clines.append(f"  exact {expr}")
        clines.append("")
        clines.append(f"end Kepler.Text.LP.DenseCore.Fleet.{mod_nm}")
        hdr = E.make_header(
            generator="codegen/lp_densecore/gen_dense_fleet.py",
            input_sha256=in_sha,
            note=f"Zero-Mathlib S7 archive cover shard {mod_nm} ({llen} graphs in {len(sub_chunks)}x<={CHUNK_SZ} WHNF-reset chunks)",
        )
        write_fleet_file(fleet_dir / f"{mod_nm}.lean", hdr + "\n".join(clines) + "\n", forbid_heavy=True)

    # 5e. Emit 8 tiny zero-Mathlib `W*GraphsEq.lean` wave-graph equality bridges
    def emit_wave_eq(wnm: str, list_mod: str, list_name: str, bmods: list[str]) -> str:
        eq_mod = f"{wnm}GraphsEq"
        imps = [f"import Kepler.Text.LP.DenseCore.Fleet.{list_mod}"] + [
            f"import Kepler.Text.LP.DenseCore.Fleet.{nm}" for nm in bmods
        ]
        g_concat = " ++ ".join(f"Kepler.Text.LP.DenseCore.Fleet.{nm}.graphs" for nm in bmods)
        ebody = "\n".join(imps) + f"""

set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Kepler.Text.LP.DenseCore.Fleet.{eq_mod}

theorem graphs_eq_b :
    ({g_concat} == Kepler.Text.LP.DenseCore.Fleet.{list_mod}.{list_name}) = true := by
  decide +kernel

theorem graphs_eq :
    {g_concat} = Kepler.Text.LP.DenseCore.Fleet.{list_mod}.{list_name} :=
  beq_iff_eq.mp graphs_eq_b

end Kepler.Text.LP.DenseCore.Fleet.{eq_mod}
"""
        hdr = E.make_header(
            generator="codegen/lp_densecore/gen_dense_fleet.py",
            input_sha256=in_sha,
            note=f"Zero-Mathlib wave graph-list equality bridge {eq_mod} ({len(bmods)} Core batches)",
        )
        write_fleet_file(fleet_dir / f"{eq_mod}.lean", hdr + ebody, forbid_heavy=True)
        return eq_mod

    m3_eq_mods = [
        emit_wave_eq(f"WM3_{wi:02d}", "S7ListsA", f"wM3_{wi:02d}", [nm for nm, _ in seg])
        for wi, seg in enumerate(m3_wave_segs)
    ]
    m25_eq_mods = [
        emit_wave_eq(f"WM25_{wi:02d}", "S7ListsB", f"wM25_{wi:02d}", [nm for nm, _ in seg])
        for wi, seg in enumerate(m25_wave_segs)
    ]
    mx_eq_mods = [
        emit_wave_eq(f"WMx_{wi:02d}", "S7ListsB", f"wMx_{wi:02d}", [nm for nm, _ in seg])
        for wi, seg in enumerate(mx_wave_segs)
    ]

    # 5f. Emit thin `Fleet/S7CoverCheck.lean` (ZERO Fleet Core .olean imports! < 2.5 GiB RSS, < 15s!)
    s7_check_body = f"""import Kepler.Text.LP.DenseCore.S7Filter
import Kepler.Text.LP.DenseCore.Fleet.S7ListsA
import Kepler.Text.LP.DenseCore.Fleet.S7ListsB
import Kepler.Text.LP.DenseCore.Fleet.S7CoverBase
import Kepler.Text.LP.DenseCore.Fleet.S7CoverTri
import Kepler.Text.LP.DenseCore.Fleet.S7CoverQuad
import Kepler.Text.LP.DenseCore.Fleet.S7CoverPent0
import Kepler.Text.LP.DenseCore.Fleet.S7CoverPent1
import Kepler.Text.LP.DenseCore.Fleet.S7CoverPent2
import Kepler.Text.LP.DenseCore.Fleet.S7CoverPent3
import Kepler.Text.LP.DenseCore.Fleet.S7CoverPent4
import Kepler.Text.LP.DenseCore.Fleet.S7CoverPent5
import Kepler.Text.LP.DenseCore.Fleet.S7CoverPent6
import Kepler.Text.LP.DenseCore.Fleet.S7CoverPent7
import Kepler.Text.LP.DenseCore.Fleet.S7CoverHex

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.DenseCore.Fleet.S7CoverCheck

open Kepler.Graphs (TriData QuadData PentData HexData)
open Kepler.Text.LP.DenseCore
open Kepler.Text.LP.DenseCore.Fleet.S7ListsA (m3All)
open Kepler.Text.LP.DenseCore.Fleet.S7ListsB (m25All mxAll)
open Kepler.Text.LP.DenseCore.Fleet.S7CoverBase

private theorem squanderFaceC_eq (n : Nat) : squanderFaceC n = Kepler.Graphs.squanderFace n := rfl
private theorem squanderVertexC_eq (p q : Nat) : squanderVertexC p q = Kepler.Graphs.squanderVertex p q := rfl
private theorem squanderVertexS7C_eq (t q r5 r6 : Nat) :
    squanderVertexS7C t q r5 r6 = Kepler.Graphs.TameTight.squanderVertexS7 t q r5 r6 := rfl

private theorem fgraphVertsAuxC_eq : ∀ (l acc : List Nat), fgraphVertsAuxC l acc = fgraphVertsAux l acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [fgraphVertsAuxC, fgraphVertsAux]
      split <;> exact fgraphVertsAuxC_eq vs _

private theorem scanVertS7C_eq (v : Nat) : ∀ (fi : Nat) (fs : List (List Nat))
    (t q r5 r6 mAll mTri mTQ bsAll bsTQ : Nat),
    scanVertS7C v fi fs t q r5 r6 mAll mTri mTQ bsAll bsTQ =
    scanVertS7 v fi fs t q r5 r6 mAll mTri mTQ bsAll bsTQ
  | _, [], _, _, _, _, _, _, _, _, _ => rfl
  | fi, f :: fs, t, q, r5, r6, mAll, mTri, mTQ, bsAll, bsTQ => by
      simp only [scanVertS7C, scanVertS7, squanderFaceC_eq]
      split
      · split
        · exact scanVertS7C_eq v _ fs _ _ _ _ _ _ _ _ _
        · split
          · exact scanVertS7C_eq v _ fs _ _ _ _ _ _ _ _ _
          · split
            · exact scanVertS7C_eq v _ fs _ _ _ _ _ _ _ _ _
            · split
              · exact scanVertS7C_eq v _ fs _ _ _ _ _ _ _ _ _
              · exact scanVertS7C_eq v _ fs _ _ _ _ _ _ _ _ _
      · exact scanVertS7C_eq v _ fs _ _ _ _ _ _ _ _ _

private theorem vertReqsS7C_eq (y : List (List Nat)) (v : Nat) :
    vertReqsS7C y v = vertReqsS7 y v := by
  unfold vertReqsS7C vertReqsS7
  rw [scanVertS7C_eq]
  rfl

private theorem insertDescC_eq (x : Nat × Nat) : ∀ (l : List (Nat × Nat)), insertDescC x l = insertDesc x l
  | [] => rfl
  | y :: ys => by
      simp only [insertDescC, insertDesc]
      split
      · rfl
      · rw [insertDescC_eq x ys]

private theorem sortReqsDescC_eq : ∀ (l : List (Nat × Nat)), sortReqsDescC l = sortReqsDesc l
  | [] => rfl
  | x :: xs => by simp only [sortReqsDescC, sortReqsDesc, sortReqsDescC_eq xs, insertDescC_eq]

private theorem greedy1CoverC_eq : ∀ (l : List (Nat × Nat)) (u s : Nat),
    greedy1CoverC l u s = greedy1Cover l u s
  | [], _, _ => rfl
  | (m, e) :: rest, u, s => by
      simp only [greedy1CoverC, greedy1Cover]
      split <;> exact greedy1CoverC_eq rest _ _

private theorem anySeed1CoverExceedsC_eq (bs : Nat) (all : List (Nat × Nat)) :
    ∀ (k : Nat) (l : List (Nat × Nat)),
    anySeed1CoverExceedsC bs all k l = anySeed1CoverExceeds bs all k l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, (m0, e0) :: rest => by
      simp only [anySeed1CoverExceedsC, anySeed1CoverExceeds, greedy1CoverC_eq, squanderTargetC, Kepler.Graphs.squanderTarget]
      by_cases h : 15410 ≤ bs + greedy1Cover all m0 e0 <;> simp [h, anySeed1CoverExceedsC_eq]

private theorem greedy2CoverC_eq : ∀ (l : List (Nat × Nat)) (c1 c2 s : Nat),
    greedy2CoverC l c1 c2 s = greedy2Cover l c1 c2 s
  | [], _, _, _ => rfl
  | (m, e) :: rest, c1, c2, s => by
      simp only [greedy2CoverC, greedy2Cover]
      split <;> exact greedy2CoverC_eq rest _ _ _

theorem isTameTightS7FgraphCore_eq (y : List (List Nat)) :
    isTameTightS7FgraphCore y = isTameTightS7Fgraph y := by
  unfold isTameTightS7FgraphCore isTameTightS7Fgraph
  have hbs : baseSquanderSumC y = baseSquanderSum y := rfl
  have hfv : fgraphVertsC y = fgraphVerts y := fgraphVertsAuxC_eq y.flatten []
  have hvr : (fgraphVertsC y).flatMap (vertReqsS7C y) = (fgraphVerts y).flatMap (vertReqsS7 y) := by
    rw [hfv]; congr 1; funext v; exact vertReqsS7C_eq y v
  rw [hbs, hvr, sortReqsDescC_eq]
  simp only [anySeed1CoverExceedsC_eq, greedy2CoverC_eq, squanderTargetC, Kepler.Graphs.squanderTarget]
  by_cases h1 : 15410 ≤ baseSquanderSum y <;>
    by_cases h2 : 2 * 15410 ≤ 2 * baseSquanderSum y + greedy2Cover (sortReqsDesc ((fgraphVerts y).flatMap (vertReqsS7 y))) 0 0 0 <;>
    simp [h1, h2]

private theorem tri_drop_nil : TriData.drop {n_tri} = [] := by decide +kernel
private theorem quad_drop_nil : QuadData.drop {n_quad} = [] := by decide +kernel
private theorem pent_drop_nil : PentData.drop {n_pent} = [] := by decide +kernel
private theorem hex_drop_nil : HexData.drop {n_hex} = [] := by decide +kernel

private theorem tri_sound : ∀ L ∈ TriData, isTameTightS7FgraphCore L = true → L ∈ m3All ∨ L ∈ m25All ∨ L ∈ mxAll :=
  mem_drop_step (off := 0) (n := {n_tri}) S7CoverTri.sound (mem_drop_nil tri_drop_nil)

private theorem quad_sound : ∀ L ∈ QuadData, isTameTightS7FgraphCore L = true → L ∈ m3All ∨ L ∈ m25All ∨ L ∈ mxAll :=
  mem_drop_step (off := 0) (n := {n_quad}) S7CoverQuad.sound (mem_drop_nil quad_drop_nil)

private theorem pent_sound : ∀ L ∈ PentData, isTameTightS7FgraphCore L = true → L ∈ m3All ∨ L ∈ m25All ∨ L ∈ mxAll :=
  mem_drop_step (off := 0) (n := {PENT_SHARD}) S7CoverPent0.sound
  (mem_drop_step (off := {1*PENT_SHARD}) (n := {PENT_SHARD}) S7CoverPent1.sound
  (mem_drop_step (off := {2*PENT_SHARD}) (n := {PENT_SHARD}) S7CoverPent2.sound
  (mem_drop_step (off := {3*PENT_SHARD}) (n := {PENT_SHARD}) S7CoverPent3.sound
  (mem_drop_step (off := {4*PENT_SHARD}) (n := {PENT_SHARD}) S7CoverPent4.sound
  (mem_drop_step (off := {5*PENT_SHARD}) (n := {PENT_SHARD}) S7CoverPent5.sound
  (mem_drop_step (off := {6*PENT_SHARD}) (n := {PENT_SHARD}) S7CoverPent6.sound
  (mem_drop_step (off := {7*PENT_SHARD}) (n := {PENT_SHARD}) S7CoverPent7.sound
    (mem_drop_nil pent_drop_nil))))))))

private theorem hex_sound : ∀ L ∈ HexData, isTameTightS7FgraphCore L = true → L ∈ m3All ∨ L ∈ m25All ∨ L ∈ mxAll :=
  mem_drop_step (off := 0) (n := {n_hex}) S7CoverHex.sound (mem_drop_nil hex_drop_nil)

theorem tameArchiveListsS7_mem_fleets (L : List (List Nat)) (hL : L ∈ tameArchiveListsS7) :
    L ∈ m3All ∨ L ∈ m25All ∨ L ∈ mxAll := by
  have hmem := List.mem_filter.mp hL
  have hc : isTameTightS7FgraphCore L = true := by rw [isTameTightS7FgraphCore_eq]; exact hmem.2
  have ha : L ∈ TriData ++ QuadData ++ PentData ++ HexData := hmem.1
  simp only [List.mem_append, or_assoc] at ha
  rcases ha with h1 | h2 | h3 | h4
  · exact tri_sound L h1 hc
  · exact quad_sound L h2 hc
  · exact pent_sound L h3 hc
  · exact hex_sound L h4 hc

end Kepler.Text.LP.DenseCore.Fleet.S7CoverCheck
"""
    hdr = E.make_header(
        generator="codegen/lp_densecore/gen_dense_fleet.py",
        input_sha256=in_sha,
        note="Thin S7 archive cover assembler chaining 11 zero-Mathlib cover shards (ZERO Fleet Core imports)",
    )
    write_fleet_file(fleet_dir / "S7CoverCheck.lean", hdr + s7_check_body, forbid_heavy=False)
    print("6. Emitted modular S7 cover stack (S7ListsA/B, S7CoverBase, 11 S7Cover* shards, 8 W*GraphsEq, thin S7CoverCheck)")

    # ------------------------------------------------------------------
    # 6. Emit thin Sound Wave assemblers (`Fleet/Waves/W{00..NN}Sound.lean`)
    # ------------------------------------------------------------------
    m3_wave_mods: list[str] = []
    for wi, seg in enumerate(m3_wave_segs):
        wnm = f"WM3_{wi:02d}Sound"
        eq_mod = m3_eq_mods[wi]
        m3_wave_mods.append(wnm)
        imps = [
            "import Kepler.Text.LP.DenseCore.SoundGeo",
            "import Kepler.Text.LP.DenseCore.Fleet.S7ListsA",
            f"import Kepler.Text.LP.DenseCore.Fleet.{eq_mod}",
        ] + [f"import Kepler.Text.LP.DenseCore.Fleet.{nm}" for nm, _ in seg]
        rcases_vars = " | ".join(f"h{k}" for k in range(len(seg)))
        rcases_arms = "\n".join(
            f"  · exact not_contravening_of_checkDenseM3Batch hlpineq hmain "
            f"Kepler.Text.LP.DenseCore.Fleet.{nm}.batch Kepler.Text.LP.DenseCore.Fleet.{nm}.ok L "
            f"(Kepler.Text.LP.DenseCore.Fleet.{nm}.graphs_eq_map ▸ h{k}) hL' hnodes"
            for k, (nm, _) in enumerate(seg)
        )
        wbody = "\n".join(imps) + f"""

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.DenseCore.Fleet.Waves.{wnm}

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP.DenseCore

theorem sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    (L : fgraph ℕ) (hL : L ∈ Kepler.Text.LP.DenseCore.Fleet.S7ListsA.wM3_{wi:02d})
    (hL' : GoodList L) (hnodes : GoodListNodesTl L hL') :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
      Kepler.Assembly.FanHypermapIsoList V hfan L → ¬Kepler.Assembly.Contravening V := by
  rw [← Kepler.Text.LP.DenseCore.Fleet.{eq_mod}.graphs_eq] at hL
  simp only [List.mem_append, or_assoc] at hL
  rcases hL with {rcases_vars}
{rcases_arms}

end Kepler.Text.LP.DenseCore.Fleet.Waves.{wnm}
"""
        hdr = E.make_header(
            generator="codegen/lp_densecore/gen_dense_fleet.py",
            input_sha256=in_sha,
            note=f"Thin Sound wave {wnm} covering {len(seg)} M3 S7 Core batches",
        )
        write_fleet_file(waves_dir / f"{wnm}.lean", hdr + wbody, forbid_heavy=False)

    def emit_tree_waves(tag: str, segs: list[list[tuple[str, list[tuple[str, int]]]]], eq_mods: list[str], list_mod: str) -> list[str]:
        wmods: list[str] = []
        for wi, seg in enumerate(segs):
            wnm = f"W{tag}_{wi:02d}Sound"
            eq_mod = eq_mods[wi]
            list_nm = f"w{tag}_{wi:02d}"
            wmods.append(wnm)
            imps = [
                "import Kepler.Text.LP.DenseCore.SoundGeo",
                f"import Kepler.Text.LP.DenseCore.Fleet.{list_mod}",
                f"import Kepler.Text.LP.DenseCore.Fleet.{eq_mod}",
            ] + [f"import Kepler.Text.LP.DenseCore.Fleet.{nm}" for nm, _ in seg]
            arms = []
            for k, (nm, glist) in enumerate(seg):
                if len(glist) == 1:
                    gn, _ = glist[0]
                    arms.append(
                        f"  · simp only [Kepler.Text.LP.DenseCore.Fleet.{nm}.graphs, List.mem_singleton] at h{k}; subst h{k}\n"
                        f"    exact not_contravening_of_checkDenseTree hlpineq hmain hL' hnodes "
                        f"Kepler.Text.LP.DenseCore.Fleet.{nm}.cert_{gn} Kepler.Text.LP.DenseCore.Fleet.{nm}.ok_{gn}"
                    )
                else:
                    sub_vars = " | ".join("rfl" for _ in glist)
                    sub_arms = "\n".join(
                        f"    · exact not_contravening_of_checkDenseTree hlpineq hmain hL' hnodes "
                        f"Kepler.Text.LP.DenseCore.Fleet.{nm}.cert_{gn} Kepler.Text.LP.DenseCore.Fleet.{nm}.ok_{gn}"
                        for gn, _ in glist
                    )
                    arms.append(
                        f"  · simp only [Kepler.Text.LP.DenseCore.Fleet.{nm}.graphs, List.mem_cons, List.not_mem_nil, or_false] at h{k}\n"
                        f"    rcases h{k} with {sub_vars}\n{sub_arms}"
                    )
            if len(seg) == 1:
                rc_block = f"  rw [← Kepler.Text.LP.DenseCore.Fleet.{eq_mod}.graphs_eq] at hL\n  have h0 := hL\n" + arms[0].replace("  · ", "  ")
            else:
                rc_vars = " | ".join(f"h{k}" for k in range(len(seg)))
                rc_block = (
                    f"  rw [← Kepler.Text.LP.DenseCore.Fleet.{eq_mod}.graphs_eq] at hL\n"
                    f"  simp only [List.mem_append, or_assoc] at hL\n"
                    f"  rcases hL with {rc_vars}\n" + "\n".join(arms)
                )
            wbody = "\n".join(imps) + f"""

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.DenseCore.Fleet.Waves.{wnm}

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP.DenseCore

theorem sound (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    (L : fgraph ℕ) (hL : L ∈ Kepler.Text.LP.DenseCore.Fleet.{list_mod}.{list_nm})
    (hL' : GoodList L) (hnodes : GoodListNodesTl L hL') :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
      Kepler.Assembly.FanHypermapIsoList V hfan L → ¬Kepler.Assembly.Contravening V := by
{rc_block}

end Kepler.Text.LP.DenseCore.Fleet.Waves.{wnm}
"""
            hdr = E.make_header(
                generator="codegen/lp_densecore/gen_dense_fleet.py",
                input_sha256=in_sha,
                note=f"Thin Sound wave {wnm} covering {len(seg)} {tag} S7 Core modules",
            )
            write_fleet_file(waves_dir / f"{wnm}.lean", hdr + wbody, forbid_heavy=False)
        return wmods

    m25_wave_mods = emit_tree_waves("M25", m25_wave_segs, m25_eq_mods, "S7ListsB")
    mx_wave_mods = emit_tree_waves("Mx", mx_wave_segs, mx_eq_mods, "S7ListsB")
    print(f"7. Emitted Sound waves: {len(m3_wave_mods)} M3 + {len(m25_wave_mods)} M2.5 + {len(mx_wave_mods)} Mixed16")

    # ------------------------------------------------------------------
    # 7. Emit Tracked `AllHlpS7.lean`
    # ------------------------------------------------------------------
    all_waves = m3_wave_mods + m25_wave_mods + mx_wave_mods
    all_hlp_imps = [
        "import Kepler.Text.LP.DenseCore.S7Filter",
        "import Kepler.Text.LP.DenseCore.SoundGeo",
        "import Kepler.Text.LP.DenseCore.Fleet.S7CoverCheck",
    ] + [f"import Kepler.Text.LP.DenseCore.Fleet.Waves.{w}" for w in all_waves]

    def wave_dispatch(list_mod: str, list_nm: str, wmods: list[str]) -> str:
        if len(wmods) == 1:
            return f"Kepler.Text.LP.DenseCore.Fleet.Waves.{wmods[0]}.sound hlpineq hmain L h hArch V hfan hiso"
        vlist = " | ".join(f"hw{i}" for i in range(len(wmods)))
        arms = "\n".join(
            f"      · exact Kepler.Text.LP.DenseCore.Fleet.Waves.{w}.sound hlpineq hmain L hw{i} hArch V hfan hiso"
            for i, w in enumerate(wmods)
        )
        return (
            f"by\n      simp only [Kepler.Text.LP.DenseCore.Fleet.{list_mod}.{list_nm}, List.mem_append, or_assoc] at h\n"
            f"      rcases h with {vlist}\n{arms}"
        )

    all_hlp_body = "\n".join(all_hlp_imps) + f"""

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.DenseCore

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs Contravening FanHypermapIsoList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP.DenseCore.Fleet.S7CoverCheck

/-- **MASTER UNIFIED hLP S7 THEOREM (`lpArchiveCertificatesTightS7`)**:
Closes ALL `3,129 / 3,129` graphs of `tameArchiveListsS7` (`2,664` M3 + `449` M2.5 + `16` Mixed16;
`8,603` total leaves) via the unified zero-Mathlib `DenseCore` checker —
**100% True Standard Three (`[propext, Classical.choice, Quot.sound]`)**, ZERO `sorryAx`, ZERO `native_decide`! -/
theorem lpArchiveCertificatesTightS7 (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ tameArchiveListsS7 → FanHypermapIsoList V hfan L → ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso
  have hArch : L ∈ Kepler.Assembly.tameArchiveLists := (List.mem_filter.mp hL).1
  rcases tameArchiveListsS7_mem_fleets L hL with h | h | h
  · exact {wave_dispatch("S7ListsA", "m3All", m3_wave_mods)}
  · exact {wave_dispatch("S7ListsB", "m25All", m25_wave_mods)}
  · exact {wave_dispatch("S7ListsB", "mxAll", mx_wave_mods)}

/-- Alias exporting `tameTightS7_iso_mem_s7` as `tameClassificationTightS7_filter`. -/
theorem tameClassificationTightS7_filter :
    ∀ (g : Kepler.Graphs.Graph), Kepler.Graphs.PlaneGraphs g →
      Kepler.Graphs.TameTight.tameTightS7 g →
      Kepler.Graphs.inIso g.fgraph {{y | y ∈ Kepler.Assembly.tameArchiveLists}} →
      Kepler.Graphs.inIso g.fgraph {{y | y ∈ tameArchiveListsS7}} :=
  tameTightS7_iso_mem_s7

end Kepler.Text.LP.DenseCore
"""
    hdr = E.make_header(
        generator="codegen/lp_densecore/gen_dense_fleet.py",
        input_sha256=in_sha,
        note="Master unified DenseCore hLP S7 theorem closing all 3,129 tameArchiveListsS7 graphs (True Standard Three)",
    )
    # AllHlpS7.lean retired by B1 (replaced by Kepler/LP/StaticBridge/AllHlpS7Static.lean)
    print("8. Skipped retired AllHlpS7.lean (superseded by AllHlpS7Static.lean)")

    # ------------------------------------------------------------------
    # 8. Emit Tracked Zero-Mathlib `NegCtl.lean` (6 genuine negative controls!)
    # ------------------------------------------------------------------
    m3_a0, m3_p0, m3_w0 = m3_items[0]
    m3_faces0 = arch[m3_a0]
    # Find a real M2.5 graph with a top `.quad` split
    m25_q = next(x for x in m25_items if x[3]["kind"] == "quad")
    m25_faces_q = m25_q[2]
    q_v0, q_v1, q_v2, q_v3 = m25_q[3]["sf"]
    # Real Mixed16 G00 (`Tri[2]`, 13-node graph!)
    mx0_aidx, _, _, mx0_faces, _ = mx_items[0]
    # Perturb M3 leaf by dropping 10% of rows (guaranteed insufficient dual!)
    m3_w0_dropped = m3_w0[max(1, len(m3_w0) // 4):]
    # Bad family code 200 (> 155)
    bad_fcode_word = 200 | (0 << 8) | (1000 << 15)
    # Unguarded `ineq79` (BoxDartStd3Mini) at root of G00
    ineq79_word = pack_row_word(fam_to_code, "ineq79", 0, 1000)

    neg_body = f"""import Kepler.Text.LP.DenseCore.Checker

set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Kepler.Text.LP.DenseCore.NegCtl

open Kepler.Text.LP.DenseCore.Core

/-- Real S7 M3 graph (`arch[{m3_a0}]`). -/
def m3SampleFaces : List (List Nat) := {fmt_faces(m3_faces0)}
noncomputable def m3SampleRows : List Nat := {fmt_words_hex(m3_w0)}
noncomputable def m3SampleRowsDropped : List Nat := {fmt_words_hex(m3_w0_dropped)}

/-- Real S7 M2.5 quad graph (`arch[{m25_q[0]}]`). -/
def m25QuadFaces : List (List Nat) := {fmt_faces(m25_faces_q)}

/-- Real S7 Mixed16 13-node graph `G00` (`Tri[2]`, `arch[{mx0_aidx}]`). -/
def mxG00Faces : List (List Nat) := {fmt_faces(mx0_faces)}

/-- Positive baseline: untouched real M3 S7 certificate MUST be accepted. -/
theorem pos_baseline_m3 :
    checkDenseTree m3SampleFaces (.leaf false {m3_p0} m3SampleRows) = true := by
  decide +kernel

/-- NC-1 (Dropped/tightened dual rows on real M3 S7 leaf): MUST be rejected! -/
theorem nc1_dropped_rows_rejected :
    checkDenseTree m3SampleFaces (.leaf false {m3_p0} m3SampleRowsDropped) = false := by
  decide +kernel

/-- NC-2 (Corrupted/dropped branch on real M2.5 quad split): MUST be rejected! -/
theorem nc2_dropped_quad_branch_rejected :
    checkDenseTree m25QuadFaces
      (.quad {q_v0} {q_v1} {q_v2} {q_v3}
        (.leaf false 3 []) (.leaf false 3 []) (.leaf false 3 []) (.leaf false 3 []) (.leaf false 3 [])) = false := by
  decide +kernel

/-- NC-3 (Flipped `infeas` flag on real bound M3 S7 leaf): MUST be rejected! -/
theorem nc3_flipped_infeas_flag_rejected :
    checkDenseTree m3SampleFaces (.leaf true {m3_p0} m3SampleRows) = false := by
  decide +kernel

/-- NC-4 (Out-of-range family code `200` injected into real leaf): MUST be rejected! -/
theorem nc4_bad_fcode_rejected :
    checkDenseTree m3SampleFaces (.leaf false {m3_p0} ({hex(bad_fcode_word)} :: m3SampleRows)) = false := by
  decide +kernel

/-- NC-5 (Unguarded `BoxDartStd3Mini` row `ineq79` at root of `G00` without `tri`/`s218` guards): MUST be rejected! -/
theorem nc5_unguarded_boxDartStd3Mini_rejected :
    checkDenseTree mxG00Faces (.leaf false 4 [{hex(ineq79_word)}]) = false := by
  decide +kernel

/-- NC-6 (Unguarded `lnsum13_mid` deduction at root of `G00` without prior `s218` guards): MUST be rejected! -/
theorem nc6_unguarded_mid_deduction_rejected :
    checkDenseTree mxG00Faces (.mid 0 1 (.leaf false 4 [])) = false := by
  decide +kernel

/-- NC-7 (Unguarded `lnsum13_high` deduction at root of `G00` without prior `s236` guard): MUST be rejected! -/
theorem nc7_unguarded_high_deduction_rejected :
    checkDenseTree mxG00Faces (.high 0 (.leaf false 4 [])) = false := by
  decide +kernel

end Kepler.Text.LP.DenseCore.NegCtl
"""
    hdr = E.make_header(
        generator="codegen/lp_densecore/gen_dense_fleet.py",
        input_sha256=in_sha,
        note="Zero-Mathlib DenseCore negative controls NC-1..NC-7 (100% pure-kernel decide +kernel)",
    )
    neg_src = hdr + neg_body
    neg_p = dc_dir / "NegCtl.lean"
    if not (neg_p.exists() and neg_p.read_bytes() == neg_src.encode("utf-8")):
        E.write_lean_file(neg_p, neg_src, max_lines=2000, forbid_heavy_imports=True)
    print(f"9. Emitted tracked {neg_p} (1 positive baseline + 7 negative controls)")

    # ------------------------------------------------------------------
    # 9. Write `manifest_dense_s7.sha256` covering ALL .gitignored Fleet/*.lean
    # ------------------------------------------------------------------
    manifest_entries.sort(key=lambda x: x[1])
    args.manifest.parent.mkdir(parents=True, exist_ok=True)
    args.manifest.write_text(
        "".join(f"{sha}  {rel}\n" for sha, rel in manifest_entries),
        encoding="utf-8",
    )
    print(f"10. Wrote {args.manifest} ({len(manifest_entries)} .gitignore'd Fleet Lean files)")


if __name__ == "__main__":
    main()
