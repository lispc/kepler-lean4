#!/usr/bin/env python3
"""Offline strong-branching LP lookahead optimizer for DenseCore S7 trees.

Three monotonic stages (strictly reducing leaves, zero Lean kernel changes):
  1. `recertify`: re-solve every `tier3`-overlaid `Mx` leaf and every non-leaf
     `tier3` `M25` entry directly with portable `libglpk` exact duals over the
     active `DC.FAM_TO_CODE` families (`DC.PRUNED_ALL_FAMS` excluded), clearing
     superseded `tier3_overlays.json.xz` bloat (`M3` is never touched).
  2. `reopt-mx`: bottom-up redundant-split pruning + 1-step/2-step strong-branching
     lookahead (`s218_first`, `prim_l2`, `est13`, `est18`, `prod`, `minmax`) at
     every internal node of all 16 `Mx` trees (strictly `new_leaves < old_leaves`).
  3. `mx-parents`: bottom-up sibling collapse across `quad`/`pent` parents in
     `trees_2a_all16.tar.gz` whenever dynamic splitting beats static face splitting.

Zero hardcoded local paths. Every emitted leaf is verified with exact integer
arithmetic via `gen_dense_fleet.verify_leaf_exact`.
"""
from __future__ import annotations

import argparse
import collections
import ctypes
import ctypes.util
import io
import json
import lzma
import multiprocessing as mp
import os
import re
import shutil
import sys
import tarfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_DEFAULT = HERE.parents[1]

sys.path.insert(0, str(HERE))
import gen_dense_core as DC  # noqa: E402
import gen_dense_fleet as GDF  # noqa: E402
import gen_farkas as GF  # noqa: E402

GLP_MAX, GLP_FR, GLP_UP, GLP_DB, GLP_FX = 2, 1, 3, 4, 5
GLP_OFF, GLP_PRIMAL, GLP_DUAL = 0, 1, 3
GLP_OPT, GLP_INFEAS, GLP_NOFEAS = 5, 3, 4
GLP_MSG_OFF = 0

EQ_FAMS = frozenset({
    "azim_sum", "rhazim_sum", "ln_def", "rho_def",
    "sol_sum3", "sol_sum4", "sol_sum5", "sol_sum6",
    "tau_sum3", "tau_sum4", "tau_sum5", "tau_sum6",
})

# 8 fields packed into 64-bit lanes (supports up to 64 vertices/edges/faces)
D_YN_GE218, D_YN_LE218, D_YN_GE236, D_YN_LE236 = 0, 1, 2, 3
D_YE_GE225, D_YE_LE225, D_TRI_BIG, D_TRI_SMALL = 4, 5, 6, 7
EMPTY_DYN: tuple[int, ...] = (0, 0, 0, 0, 0, 0, 0, 0)
_ATOM_F = {k: float(v) for k, v in GF.ATOMS.items()}


def _pack_dyn(d: tuple[int, ...] | list[int]) -> int:
    return (
        d[0] | (d[1] << 64) | (d[2] << 128) | (d[3] << 192)
        | (d[4] << 256) | (d[5] << 320) | (d[6] << 384) | (d[7] << 448)
    )


class _GlpSmcp(ctypes.Structure):
    _fields_ = [
        ("msg_lev", ctypes.c_int), ("meth", ctypes.c_int),
        ("pricing", ctypes.c_int), ("r_test", ctypes.c_int),
        ("tol_bnd", ctypes.c_double), ("tol_dj", ctypes.c_double),
        ("tol_piv", ctypes.c_double), ("obj_ll", ctypes.c_double),
        ("obj_ul", ctypes.c_double), ("it_lim", ctypes.c_int),
        ("tm_lim", ctypes.c_int), ("out_frq", ctypes.c_int),
        ("out_dly", ctypes.c_int), ("presolve", ctypes.c_int),
        ("excl", ctypes.c_int), ("shift", ctypes.c_int),
        ("aorn", ctypes.c_int), ("foo_bar", ctypes.c_double * 33),
    ]


_GLPK_LIB = None


def load_glpk():
    global _GLPK_LIB
    if _GLPK_LIB is not None:
        return _GLPK_LIB
    path = ctypes.util.find_library("glpk")
    if not path:
        gs = shutil.which("glpsol")
        if gs:
            lib_dir = Path(gs).resolve().parents[1] / "lib"
            for nm in ("libglpk.dylib", "libglpk.so", "libglpk.so.40"):
                cand = lib_dir / nm
                if cand.exists():
                    path = str(cand)
                    break
    if not path:
        raise RuntimeError("Could not locate libglpk shared library")
    lib = ctypes.CDLL(path)
    lib.glp_term_out.argtypes = [ctypes.c_int]
    lib.glp_term_out(0)
    lib.glp_create_prob.restype = ctypes.c_void_p
    lib.glp_delete_prob.argtypes = [ctypes.c_void_p]
    lib.glp_set_obj_dir.argtypes = [ctypes.c_void_p, ctypes.c_int]
    lib.glp_add_rows.argtypes = [ctypes.c_void_p, ctypes.c_int]
    lib.glp_add_cols.argtypes = [ctypes.c_void_p, ctypes.c_int]
    lib.glp_set_row_bnds.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double]
    lib.glp_set_col_bnds.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double]
    lib.glp_set_obj_coef.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_double]
    lib.glp_load_matrix.argtypes = [
        ctypes.c_void_p, ctypes.c_int,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double),
    ]
    lib.glp_init_smcp.argtypes = [ctypes.POINTER(_GlpSmcp)]
    lib.glp_simplex.argtypes = [ctypes.c_void_p, ctypes.POINTER(_GlpSmcp)]
    lib.glp_simplex.restype = ctypes.c_int
    lib.glp_std_basis.argtypes = [ctypes.c_void_p]
    lib.glp_get_status.argtypes = [ctypes.c_void_p]
    lib.glp_get_status.restype = ctypes.c_int
    lib.glp_get_obj_val.argtypes = [ctypes.c_void_p]
    lib.glp_get_obj_val.restype = ctypes.c_double
    lib.glp_get_row_dual.argtypes = [ctypes.c_void_p, ctypes.c_int]
    lib.glp_get_row_dual.restype = ctypes.c_double
    lib.glp_get_col_prim.argtypes = [ctypes.c_void_p, ctypes.c_int]
    lib.glp_get_col_prim.restype = ctypes.c_double
    _GLPK_LIB = lib
    return lib


def _init_gf(seeds_dir: Path) -> None:
    bm, zt = seeds_dir / "body.mod", seeds_dir / "000.txt"
    if bm.is_file():
        GF.BODY_MOD = bm
    if zt.is_file():
        GF.ZERO_TXT = zt
    if not getattr(GF.EV, "_t4b_memo", False):
        _fc: dict = {}
        _cc: dict = {}
        _of, _oc = GF.EV.floor, GF.EV.ceil

        def _ff(self, S):
            k = (tuple(sorted(self.terms.items())), S)
            v = _fc.get(k)
            if v is None:
                v = _of(self, S)
                _fc[k] = v
            return v

        def _fcf(self, S):
            k = (tuple(sorted(self.terms.items())), S)
            v = _cc.get(k)
            if v is None:
                v = _oc(self, S)
                _cc[k] = v
            return v

        GF.EV.floor = _ff
        GF.EV.ceil = _fcf
        GF.EV._t4b_memo = True


def _ev_float(ev) -> float:
    return sum((c.numerator / c.denominator) * _ATOM_F[a] for a, c in ev.terms.items())


def box_guard_masks(box: str, v1: int, v2: int, v3: int,
                    e4i: int, e5i: int, e6i: int, fi: int) -> tuple[int, ...]:
    m = [0] * 8
    if box == "BoxApexFlatH":
        m[D_YN_GE218] |= 1 << v1
    elif box == "BoxApexFlatL":
        m[D_YN_LE218] |= 1 << v1
    elif box in ("BoxApexFlatHll", "BoxApexStd3Hll"):
        m[D_YN_GE218] |= 1 << v1
        m[D_YN_LE218] |= (1 << v2) | (1 << v3)
    elif box == "BoxApexStd3Lhh":
        m[D_YN_LE218] |= 1 << v1
        m[D_YN_GE218] |= (1 << v2) | (1 << v3)
    elif box == "BoxApexStd3LllWxx":
        m[D_YN_LE218] |= (1 << v1) | (1 << v2) | (1 << v3)
        m[D_YE_GE225] |= 1 << e4i
    elif box == "BoxApexStd3LllXww":
        m[D_YN_LE218] |= (1 << v1) | (1 << v2) | (1 << v3)
        m[D_YE_GE225] |= (1 << e5i) | (1 << e6i)
    elif box == "BoxApexStd3SmallHll":
        m[D_YN_GE218] |= 1 << v1
        m[D_YN_LE218] |= (1 << v2) | (1 << v3)
        m[D_YE_LE225] |= (1 << e4i) | (1 << e5i) | (1 << e6i)
    elif box == "BoxDartHllN":
        m[D_YN_GE236] |= 1 << v1
        m[D_YN_LE218] |= (1 << v2) | (1 << v3)
        m[D_YE_LE225] |= 1 << e4i
    elif box == "BoxDartHllW":
        m[D_YN_GE236] |= 1 << v1
        m[D_YN_LE218] |= (1 << v2) | (1 << v3)
        m[D_YE_GE225] |= 1 << e4i
    elif box == "BoxDartMllN":
        m[D_YN_GE218] |= 1 << v1
        m[D_YN_LE236] |= 1 << v1
        m[D_YN_LE218] |= (1 << v2) | (1 << v3)
        m[D_YE_LE225] |= 1 << e4i
    elif box == "BoxDartMllW":
        m[D_YN_GE218] |= 1 << v1
        m[D_YN_LE236] |= 1 << v1
        m[D_YN_LE218] |= (1 << v2) | (1 << v3)
        m[D_YE_GE225] |= 1 << e4i
    elif box == "BoxDartStd3Big":
        m[D_TRI_BIG] |= 1 << fi
    elif box == "BoxDartStd3Big200218":
        m[D_YN_LE218] |= (1 << v1) | (1 << v2) | (1 << v3)
        m[D_TRI_BIG] |= 1 << fi
    elif box == "BoxDartStd3Lw":
        m[D_YN_LE218] |= 1 << v1
        m[D_YE_GE225] |= 1 << e4i
    elif box == "BoxDartStd3Mini":
        m[D_YN_LE218] |= (1 << v1) | (1 << v2) | (1 << v3)
        m[D_YE_LE225] |= (1 << e4i) | (1 << e5i) | (1 << e6i)
    elif box == "BoxDartStd3Small":
        m[D_YE_LE225] |= (1 << e4i) | (1 << e5i) | (1 << e6i)
    else:
        raise ValueError(f"Unknown MX box: {box}")
    return tuple(m)


def dyn_tuple_to_dict(dyn, nodes, edges, tri_faces) -> dict[str, set]:
    return {
        "yn_ge218": {v for v in nodes if (dyn[D_YN_GE218] >> v) & 1},
        "yn_le218": {v for v in nodes if (dyn[D_YN_LE218] >> v) & 1},
        "yn_ge236": {v for v in nodes if (dyn[D_YN_GE236] >> v) & 1},
        "yn_le236": {v for v in nodes if (dyn[D_YN_LE236] >> v) & 1},
        "ye_ge225": {e for ei, e in enumerate(edges) if (dyn[D_YE_GE225] >> ei) & 1},
        "ye_le225": {e for ei, e in enumerate(edges) if (dyn[D_YE_LE225] >> ei) & 1},
        "tri_big": {tuple(sorted(vs)) for fi, vs in tri_faces if (dyn[D_TRI_BIG] >> fi) & 1},
        "tri_small": {tuple(sorted(vs)) for fi, vs in tri_faces if (dyn[D_TRI_SMALL] >> fi) & 1},
    }


def count_leaves(nd: dict) -> int:
    k = nd["kind"]
    if k == "leaf":
        return 1
    if "kids" in nd:
        return sum(count_leaves(c) for c in nd["kids"])
    return sum(count_leaves(nd[x]) for x in ("k0", "k1") if x in nd)


def load_active_fams(repo: Path) -> frozenset[str]:
    """Parse exact active `DenseFam` constructors directly from `CheckerSpec.lean`."""
    spec_path = repo / "lean/Kepler/LP/DenseCore/CheckerSpec.lean"
    txt = spec_path.read_text(encoding="utf-8")
    m = re.search(r"noncomputable def decodeDenseFam.*?(?=\n\n)", txt, re.S)
    assert m, f"decodeDenseFam not found in {spec_path}"
    fams: set[str] = set()
    for line in m.group(0).splitlines():
        sm = re.match(r"\s*\|\s*(\d+|_)\s*=>\s*match lo with\s*(.*)", line)
        if not sm:
            continue
        for nm in re.findall(r"\|\s*(?:\d+|_)\s*=>\s*some \(DenseFam\.\w+\s+\w+\.(\w+)\)", sm.group(2)):
            fams.add(nm)
    assert len(fams) == 97, f"Expected 97 active DenseFams in CheckerSpec.lean, got {len(fams)}"
    return frozenset(fams)


class StaticLP:
    """Reusable in-process GLPK solver for a fixed `StaticFaceState`."""

    def __init__(self, st: GDF.StaticFaceState, d3_box: dict[str, str], active_fams: frozenset[str]):
        self.st = st
        self.active_fams = active_fams
        self.H = GF.Hyp(st.faces)
        H = self.H
        self.nodes = sorted(H.nodes)
        self.nV = len(self.nodes)
        self.elem_mask = 0
        for v in self.nodes:
            self.elem_mask |= 1 << v
        self.edges = sorted({(min(d[0], d[1]), max(d[0], d[1])) for d in H.darts})
        self.edge_to_idx = {e: i for i, e in enumerate(self.edges)}
        self.edge_class = [st.edge_class(e) for e in self.edges]
        self.edge_third: list[int] = []
        for a, b in self.edges:
            v2 = None
            for f in H.faces:
                n = len(f)
                for i in range(n):
                    x, y = f[i], f[(i + 1) % n]
                    if (x == a and y == b) or (x == b and y == a):
                        v2 = f[(i + 2) % n]
                        break
                if v2 is not None:
                    break
            assert v2 is not None
            self.edge_third.append(v2)

        self.tri_faces: list[tuple[int, tuple[int, int, int]]] = []
        self.tri_info: list[tuple[int, tuple[int, int, int], tuple[int, int, int], bool]] = []
        self.tri_by_set: dict[frozenset[int], tuple[int, tuple[int, int, int], tuple[int, int, int]]] = {}
        for fi, f in enumerate(H.faces):
            if len(f) == 3:
                v0, v1, v2 = f[0], f[1], f[2]
                e01 = self.edge_to_idx[(min(v0, v1), max(v0, v1))]
                e12 = self.edge_to_idx[(min(v1, v2), max(v1, v2))]
                e20 = self.edge_to_idx[(min(v2, v0), max(v2, v0))]
                is_std = (self.edge_class[e01] == 0 and self.edge_class[e12] == 0 and self.edge_class[e20] == 0)
                self.tri_faces.append((fi, (v0, v1, v2)))
                self.tri_info.append((fi, (v0, v1, v2), (e01, e12, e20), is_std))
                self.tri_by_set[frozenset(f)] = (fi, (v0, v1, v2), (e01, e12, e20))

        self.col_keys: list = []
        self.col_idx: dict = {}
        for v in self.nodes:
            for q in ("yn", "ln", "rho"):
                self._add_col((q, v))
        for e in self.edges:
            self._add_col(("ye", e))
        for fi in range(len(H.faces)):
            self._add_col(("sol", fi))
            self._add_col(("tau", fi))
        for di in range(len(H.darts)):
            self._add_col(("azim", di))
            self._add_col(("rhazim", di))
        self.ncols = len(self.col_keys)
        self.ln_col_ids = [self.col_idx[("ln", v)] for v in self.nodes]
        self.yn_col_ids = [(v, self.col_idx[("yn", v)]) for v in self.nodes]
        self.ye_col_ids = [(ei, self.col_idx[("ye", e)]) for ei, e in enumerate(self.edges)]

        self.base_bnds: list[tuple[float, float]] = [(0.0, 0.0)] * (self.ncols + 1)
        for v in self.nodes:
            self.base_bnds[self.col_idx[("yn", v)]] = (2.0, 2.52)
            self.base_bnds[self.col_idx[("ln", v)]] = (0.0, 1.0)
            self.base_bnds[self.col_idx[("rho", v)]] = (1.0, 1.1754797)
        for ei, e in enumerate(self.edges):
            ec = self.edge_class[ei]
            if ec == 2:
                self.base_bnds[self.col_idx[("ye", e)]] = (2.8284271, 3.0)
            elif ec == 1:
                self.base_bnds[self.col_idx[("ye", e)]] = (2.52, 2.8284272)
            else:
                self.base_bnds[self.col_idx[("ye", e)]] = (2.0, 2.52)
        for fi in range(len(H.faces)):
            self.base_bnds[self.col_idx[("sol", fi)]] = (0.0, 12.5663707)
            self.base_bnds[self.col_idx[("tau", fi)]] = (0.0, 1.541)
        for di in range(len(H.darts)):
            self.base_bnds[self.col_idx[("azim", di)]] = (0.0, 3.1415927)
            self.base_bnds[self.col_idx[("rhazim", di)]] = (0.0, 3.6928783)

        self.row_table = GDF.build_mixed_row_table(
            st, H, GDF.M2_FAMS_ORDER, d3_box, DC.PRUNED_ALL_FAMS
        )
        # mode: 'eq' (both + and - active), 'pos' (nf=0 only), 'neg' (nf=1 only)
        self.static_rows: list[tuple[int, str, float, list[tuple[int, float]]]] = []
        self.dyn_rows: list[tuple[int, float, list[tuple[int, float]], int]] = []
        for r_idx, (nm, ki) in enumerate(self.row_table):
            is_eq_fam = nm in EQ_FAMS
            pos_ok = nm in active_fams
            neg_ok = (nm + "_neg") in active_fams if is_eq_fam else False
            if is_eq_fam:
                if not pos_ok and not neg_ok:
                    continue
                rmode = "eq" if (pos_ok and neg_ok) else ("pos" if pos_ok else "neg")
            else:
                if not pos_ok:
                    continue
                rmode = "pos"
            form = GF.family_form(nm, ki, H)
            acc: dict[int, float] = collections.defaultdict(float)
            for col, ev in form.coeffs.items():
                ci = self.col_idx[GDF.canon_col(col, H)]
                val = _ev_float(ev)
                if val != 0.0:
                    acc[ci] += val
            entries = [(ci, v) for ci, v in acc.items() if abs(v) > 0.0]
            rhs = _ev_float(form.rhs)
            if rmode == "neg":
                entries = [(ci, -v) for ci, v in entries]
                rhs = -rhs
            guard = None
            if nm == "RHBHI":
                m = [0] * 8
                m[D_YN_GE218] = 1 << H.darts[ki][0]
                guard = _pack_dyn(m)
            elif nm == "RHBLO":
                m = [0] * 8
                m[D_YN_LE218] = 1 << H.darts[ki][0]
                guard = _pack_dyn(m)
            elif nm == "yy1":
                di = H.darts_k[3][ki]
                m = [0] * 8
                m[D_TRI_BIG] = 1 << H.dart_face[di]
                guard = _pack_dyn(m)
            elif nm == "yy2":
                di = H.darts_k[3][ki]
                m = [0] * 8
                m[D_TRI_SMALL] = 1 << H.dart_face[di]
                guard = _pack_dyn(m)
            elif nm in d3_box and d3_box[nm] in DC.MX_BOX_GUARD:
                di = H.darts_k[3][ki]
                d = H.darts[di]
                nd = H.darts[H.fm(di)]
                pd = H.darts[H.prev(di)]
                e4i = self.edge_to_idx[(min(nd[0], nd[1]), max(nd[0], nd[1]))]
                e5i = self.edge_to_idx[(min(pd[0], pd[1]), max(pd[0], pd[1]))]
                e6i = self.edge_to_idx[(min(d[0], d[1]), max(d[0], d[1]))]
                guard = _pack_dyn(box_guard_masks(d3_box[nm], d[0], d[1], pd[0], e4i, e5i, e6i, H.dart_face[di]))
            if guard is None:
                self.static_rows.append((r_idx, rmode, rhs, entries))
            else:
                self.dyn_rows.append((r_idx, rhs, entries, guard))

        self.lib = load_glpk()
        self.smcp = _GlpSmcp()
        self.lib.glp_init_smcp(ctypes.byref(self.smcp))
        self.smcp.msg_lev = GLP_MSG_OFF
        self.smcp.meth = GLP_DUAL
        self.smcp.presolve = GLP_OFF
        self.smcp.tm_lim = 5000
        self.smcp_prim = _GlpSmcp()
        self.lib.glp_init_smcp(ctypes.byref(self.smcp_prim))
        self.smcp_prim.msg_lev = GLP_MSG_OFF
        self.smcp_prim.meth = GLP_PRIMAL
        self.smcp_prim.presolve = GLP_OFF
        self.smcp_prim.tm_lim = 5000

        self.n_static = len(self.static_rows)
        self.n_dyn = len(self.dyn_rows)
        self.lp = self.lib.glp_create_prob()
        self.lib.glp_set_obj_dir(self.lp, GLP_MAX)
        self.lib.glp_add_cols(self.lp, self.ncols)
        self.lib.glp_add_rows(self.lp, self.n_static + self.n_dyn)
        for ci in range(1, self.ncols + 1):
            lo, hi = self.base_bnds[ci]
            self.lib.glp_set_col_bnds(self.lp, ci, GLP_DB, lo, hi)
        for ci in self.ln_col_ids:
            self.lib.glp_set_obj_coef(self.lp, ci, 1.0)
        ia, ja, ar = [0], [0], [0.0]
        for idx, (_ri, rmode, rhs, entries) in enumerate(self.static_rows, 1):
            is_eq = (rmode == "eq")
            self.lib.glp_set_row_bnds(self.lp, idx, GLP_FX if is_eq else GLP_UP, rhs if is_eq else 0.0, rhs)
            for ci, v in entries:
                ia.append(idx)
                ja.append(ci)
                ar.append(v)
        for didx, (_ri, _rhs, entries, _g) in enumerate(self.dyn_rows):
            row = self.n_static + didx + 1
            self.lib.glp_set_row_bnds(self.lp, row, GLP_FR, 0.0, 0.0)
            for ci, v in entries:
                ia.append(row)
                ja.append(ci)
                ar.append(v)
        nnz = len(ia) - 1
        self.lib.glp_load_matrix(
            self.lp, nnz,
            (ctypes.c_int * (nnz + 1))(*ia),
            (ctypes.c_int * (nnz + 1))(*ja),
            (ctypes.c_double * (nnz + 1))(*ar),
        )
        self.dyn_gmask = [r[3] for r in self.dyn_rows]
        self.dyn_rhs = [r[1] for r in self.dyn_rows]
        self._last_dyn: tuple[int, ...] | None = None
        self._row_active = [False] * self.n_dyn
        self._solve_cache: dict[tuple[int, ...], tuple[str, float]] = {}
        self._prim_cache: dict[tuple[int, ...], tuple[dict[int, float], dict[int, float]]] = {}

    def close(self) -> None:
        if getattr(self, "lp", None) is not None:
            self.lib.glp_delete_prob(self.lp)
            self.lp = None

    def __del__(self):
        try:
            self.close()
        except Exception:
            pass

    def _add_col(self, key) -> None:
        self.col_keys.append(key)
        self.col_idx[key] = len(self.col_keys)

    def _apply_dyn(self, dyn: tuple[int, ...]) -> None:
        if self._last_dyn == dyn:
            return
        lib, lp = self.lib, self.lp
        yn_ge218, yn_le218, yn_ge236, yn_le236, ye_ge225, ye_le225, _tb, _ts = dyn
        for v, ci in self.yn_col_ids:
            bit = 1 << v
            lo = 2.36 if (yn_ge236 & bit) else (2.18 if (yn_ge218 & bit) else 2.0)
            hi = 2.18 if (yn_le218 & bit) else (2.36 if (yn_le236 & bit) else 2.52)
            if lo > hi:
                hi = lo
            lib.glp_set_col_bnds(lp, ci, GLP_DB if lo < hi else GLP_FX, lo, hi)
        for ei, ci in self.ye_col_ids:
            if self.edge_class[ei] == 0:
                bit = 1 << ei
                lo = 2.25 if (ye_ge225 & bit) else 2.0
                hi = 2.25 if (ye_le225 & bit) else 2.52
                if lo > hi:
                    hi = lo
                lib.glp_set_col_bnds(lp, ci, GLP_DB if lo < hi else GLP_FX, lo, hi)
        packed = _pack_dyn(dyn)
        n_static = self.n_static
        act = self._row_active
        rhss = self.dyn_rhs
        for didx, gm in enumerate(self.dyn_gmask):
            on = (packed & gm) == gm
            if on != act[didx]:
                act[didx] = on
                if on:
                    lib.glp_set_row_bnds(lp, n_static + didx + 1, GLP_UP, 0.0, rhss[didx])
                else:
                    lib.glp_set_row_bnds(lp, n_static + didx + 1, GLP_FR, 0.0, 0.0)
        self._last_dyn = dyn

    def solve_score(self, dyn: tuple[int, ...], need_prim: bool = False) -> tuple[str, float]:
        cached = self._solve_cache.get(dyn)
        if cached is not None and (not need_prim or cached[0] != "opt" or dyn in self._prim_cache):
            return cached
        self._apply_dyn(dyn)
        rc = self.lib.glp_simplex(self.lp, ctypes.byref(self.smcp))
        if rc != 0:
            self.lib.glp_std_basis(self.lp)
            self.lib.glp_simplex(self.lp, ctypes.byref(self.smcp_prim))
        st = self.lib.glp_get_status(self.lp)
        if st not in (GLP_OPT, GLP_NOFEAS, GLP_INFEAS):
            self.lib.glp_std_basis(self.lp)
            self.lib.glp_simplex(self.lp, ctypes.byref(self.smcp_prim))
            st = self.lib.glp_get_status(self.lp)
        if st == GLP_OPT:
            res = ("opt", self.lib.glp_get_obj_val(self.lp))
            if need_prim:
                yn_p = {v: self.lib.glp_get_col_prim(self.lp, ci) for v, ci in self.yn_col_ids}
                ye_p = {ei: self.lib.glp_get_col_prim(self.lp, ci) for ei, ci in self.ye_col_ids}
                self._prim_cache[dyn] = (yn_p, ye_p)
        elif st in (GLP_NOFEAS, GLP_INFEAS):
            res = ("infeas", 0.0)
        else:
            res = ("err", 12.5)
        self._solve_cache[dyn] = res
        return res

    def _solve_infeas_duals(self, dyn: tuple[int, ...]) -> tuple[bool, list[tuple[int, int, float]]]:
        lib = self.lib
        lp = lib.glp_create_prob()
        try:
            lib.glp_set_obj_dir(lp, GLP_MAX)
            lib.glp_add_cols(lp, self.ncols + 1)
            tcol = self.ncols + 1
            yn_ge218, yn_le218, yn_ge236, yn_le236, ye_ge225, ye_le225, _tb, _ts = dyn
            for ci in range(1, self.ncols + 1):
                lo, hi = self.base_bnds[ci]
                lib.glp_set_col_bnds(lp, ci, GLP_DB, lo, hi)
            for v, ci in self.yn_col_ids:
                bit = 1 << v
                lo = 2.36 if (yn_ge236 & bit) else (2.18 if (yn_ge218 & bit) else 2.0)
                hi = 2.18 if (yn_le218 & bit) else (2.36 if (yn_le236 & bit) else 2.52)
                if lo > hi:
                    return False, []
                lib.glp_set_col_bnds(lp, ci, GLP_DB if lo < hi else GLP_FX, lo, hi)
            for ei, ci in self.ye_col_ids:
                if self.edge_class[ei] == 0:
                    bit = 1 << ei
                    lo = 2.25 if (ye_ge225 & bit) else 2.0
                    hi = 2.25 if (ye_le225 & bit) else 2.52
                    lib.glp_set_col_bnds(lp, ci, GLP_DB if lo < hi else GLP_FX, lo, hi)
            lib.glp_set_col_bnds(lp, tcol, GLP_DB, 0.0, 10.0)
            lib.glp_set_obj_coef(lp, tcol, -1.0)
            packed = _pack_dyn(dyn)
            rows_meta: list[tuple[int, int]] = []
            rows_rhs: list[float] = []
            ia, ja, ar = [0], [0], [0.0]

            def push(ri: int, nf: int, rhs: float, entries: list[tuple[int, float]], sign: float):
                rnum = len(rows_meta) + 1
                rows_meta.append((ri, nf))
                rows_rhs.append(sign * rhs)
                for ci, val in entries:
                    ia.append(rnum)
                    ja.append(ci)
                    ar.append(sign * val)
                ia.append(rnum)
                ja.append(tcol)
                ar.append(-1.0)

            for ri, rmode, rhs, entries in self.static_rows:
                if rmode == "neg":
                    push(ri, 1, rhs, entries, 1.0)
                else:
                    push(ri, 0, rhs, entries, 1.0)
                    if rmode == "eq":
                        push(ri, 1, rhs, entries, -1.0)
            for ri, rhs, entries, gm in self.dyn_rows:
                if (packed & gm) == gm:
                    push(ri, 0, rhs, entries, 1.0)
            lib.glp_add_rows(lp, len(rows_meta))
            for idx, rhs in enumerate(rows_rhs, 1):
                lib.glp_set_row_bnds(lp, idx, GLP_UP, 0.0, rhs)
            nnz = len(ia) - 1
            lib.glp_load_matrix(
                lp, nnz,
                (ctypes.c_int * (nnz + 1))(*ia),
                (ctypes.c_int * (nnz + 1))(*ja),
                (ctypes.c_double * (nnz + 1))(*ar),
            )
            smcp = _GlpSmcp()
            lib.glp_init_smcp(ctypes.byref(smcp))
            smcp.msg_lev, smcp.meth, smcp.presolve, smcp.tm_lim = GLP_MSG_OFF, GLP_DUAL, GLP_OFF, 5000
            lib.glp_simplex(lp, ctypes.byref(smcp))
            if lib.glp_get_status(lp) != GLP_OPT:
                lib.glp_std_basis(lp)
                smcp.meth = GLP_PRIMAL
                lib.glp_simplex(lp, ctypes.byref(smcp))
            if lib.glp_get_status(lp) != GLP_OPT or lib.glp_get_obj_val(lp) >= -1e-7:
                return False, []
            duals = [(ri, nf, y) for idx, (ri, nf) in enumerate(rows_meta, 1)
                     if (y := lib.glp_get_row_dual(lp, idx)) > 1e-10]
            return True, duals
        finally:
            lib.glp_delete_prob(lp)

    def _fast_verify(self, dyn: tuple[int, ...], p: int, infeas: bool,
                     duals: list[tuple[int, int, float]]) -> tuple[bool, list[tuple[int, int, float]]]:
        S_bnd = 10 ** p
        scales = (1, 10, 100) if infeas else (1,)
        d_dict = dyn_tuple_to_dict(dyn, self.nodes, self.edges, self.tri_faces)
        for mult_boost in scales:
            fim: list[tuple[str, int, int]] = []
            clean: list[tuple[int, int, float]] = []
            ok_rt = True
            for ri, nf, y_raw in duals:
                m_int = int(round(y_raw * mult_boost * S_bnd))
                if m_int <= 0:
                    continue
                nm, ki = self.row_table[ri]
                if nf:
                    nm = nm[:-4] if nm.endswith("_neg") else (nm + "_neg")
                if nm in GDF.ALIAS_DEF_FAMS or nm in GDF.PURE_BND_FAMS:
                    continue
                if nm not in self.active_fams:
                    ok_rt = False
                    break
                y_out = m_int / float(S_bnd)
                if int(round(y_out * S_bnd)) != m_int:
                    ok_rt = False
                    break
                fim.append((nm, ki, m_int))
                clean.append((ri, nf, y_out))
            if ok_rt and fim and GDF.verify_leaf_exact(self.H, self.st, d_dict, p, infeas, fim, GF):
                return True, clean
        return False, []

    def try_certify(self, dyn: tuple[int, ...], p_max: int = 7) -> dict | None:
        kind, obj = self.solve_score(dyn)
        if kind == "opt" and obj < 12.0 - 1e-6:
            # Ensure lp holds `dyn` (might have been served from cache!)
            self._apply_dyn(dyn)
            rc = self.lib.glp_simplex(self.lp, ctypes.byref(self.smcp))
            if rc != 0 or self.lib.glp_get_status(self.lp) != GLP_OPT:
                self.lib.glp_std_basis(self.lp)
                self.lib.glp_simplex(self.lp, ctypes.byref(self.smcp_prim))
            if self.lib.glp_get_status(self.lp) != GLP_OPT or self.lib.glp_get_obj_val(self.lp) >= 12.0 - 1e-6:
                return None
            raw_duals: list[tuple[int, int, float]] = []
            for idx, (ri, rmode, _rhs, _entries) in enumerate(self.static_rows, 1):
                y = self.lib.glp_get_row_dual(self.lp, idx)
                if rmode == "eq":
                    if y > 1e-10:
                        raw_duals.append((ri, 0, y))
                    elif y < -1e-10:
                        raw_duals.append((ri, 1, -y))
                elif rmode == "neg":
                    if y > 1e-10:
                        raw_duals.append((ri, 1, y))
                elif y > 1e-10:
                    raw_duals.append((ri, 0, y))
            for didx, (ri, _rhs, _entries, _g) in enumerate(self.dyn_rows):
                if self._row_active[didx]:
                    y = self.lib.glp_get_row_dual(self.lp, self.n_static + didx + 1)
                    if y > 1e-10:
                        raw_duals.append((ri, 0, y))
            for p in range(3, p_max + 1):
                ok, clean = self._fast_verify(dyn, p, False, raw_duals)
                if ok:
                    return {"kind": "leaf", "infeas": False, "p": p, "duals": clean}
            return None
        if kind == "infeas":
            ok_sl, raw_duals = self._solve_infeas_duals(dyn)
            if not ok_sl:
                return None
            for p in range(3, p_max + 1):
                ok, clean = self._fast_verify(dyn, p, True, raw_duals)
                if ok:
                    return {"kind": "leaf", "infeas": True, "p": p, "duals": clean}
        return None

    def step_dyn_raw(self, dyn: list[int] | tuple[int, ...], nd: dict) -> tuple[tuple[int, ...], tuple[int, ...] | None]:
        """Advance `dyn` across a `trees_2a` node; returns `(d0, d1_or_None)`."""
        k = nd["kind"]
        sf = nd["sf"]
        c0 = list(dyn)
        if k == "218":
            v = sf[0]
            c1 = list(dyn)
            c0[D_YN_GE218] |= 1 << v
            c1[D_YN_LE218] |= 1 << v
            c1[D_YN_LE236] |= 1 << v
            return tuple(c0), tuple(c1)
        if k == "236":
            v = sf[0]
            c1 = list(dyn)
            c0[D_YN_LE236] |= 1 << v
            c1[D_YN_GE236] |= 1 << v
            c1[D_YN_GE218] |= 1 << v
            return tuple(c0), tuple(c1)
        if k == "tri":
            fi, _vs, es = self.tri_by_set[frozenset(sf)]
            c1 = list(dyn)
            c0[D_TRI_BIG] |= 1 << fi
            c1[D_TRI_SMALL] |= 1 << fi
            for ei in es:
                c1[D_YE_LE225] |= 1 << ei
            return tuple(c0), tuple(c1)
        if k == "edge":
            ei = self.edge_to_idx[(min(sf[0], sf[1]), max(sf[0], sf[1]))]
            c1 = list(dyn)
            c0[D_YE_GE225] |= 1 << ei
            c1[D_YE_LE225] |= 1 << ei
            return tuple(c0), tuple(c1)
        if k == "add_big":
            fi, _vs, _es = self.tri_by_set[frozenset(sf)]
            c0[D_TRI_BIG] |= 1 << fi
            return tuple(c0), None
        if k == "mid":
            vi, vj = sf[0], sf[1]
            others = self.elem_mask & ~(1 << vi) & ~(1 << vj)
            c0[D_YN_LE236] |= self.elem_mask
            c0[D_YN_LE218] |= others
            return tuple(c0), None
        if k == "high":
            vi = sf[0]
            others = self.elem_mask & ~(1 << vi)
            c0[D_YN_LE218] |= others
            c0[D_YN_LE236] |= others
            return tuple(c0), None
        raise ValueError(k)

    def propagate(self, dyn: tuple[int, ...], allow_n13: bool = True) -> tuple[tuple[int, ...], list[dict]]:
        cur = list(dyn)
        steps: list[dict] = []
        changed = True
        while changed:
            changed = False
            if allow_n13 and self.nV == 13 and cur[D_YN_GE236]:
                for vi in self.nodes:
                    if (cur[D_YN_GE236] >> vi) & 1:
                        others = self.elem_mask & ~(1 << vi)
                        if (cur[D_YN_GE236] & others) != 0:
                            continue
                        if (cur[D_YN_LE218] & others) != others or (cur[D_YN_LE236] & others) != others:
                            cur[D_YN_LE218] |= others
                            cur[D_YN_LE236] |= others
                            steps.append({"kind": "high", "sf": [vi]})
                            changed = True
                            break
                if changed:
                    continue
            if allow_n13 and self.nV == 13:
                ge = [v for v in self.nodes if (cur[D_YN_GE218] >> v) & 1]
                if len(ge) >= 2:
                    vi, vj = ge[0], ge[1]
                    others = self.elem_mask & ~(1 << vi) & ~(1 << vj)
                    if (cur[D_YN_GE236] & others) == 0:
                        if (cur[D_YN_LE236] & self.elem_mask) != self.elem_mask or (cur[D_YN_LE218] & others) != others:
                            cur[D_YN_LE236] |= self.elem_mask
                            cur[D_YN_LE218] |= others
                            steps.append({"kind": "mid", "sf": [vi, vj]})
                            changed = True
                            continue
            for fi, vs, es, _is_std in self.tri_info:
                fbit = 1 << fi
                if (cur[D_TRI_BIG] & fbit) or (cur[D_TRI_SMALL] & fbit):
                    continue
                for k, ei in enumerate(es):
                    if (cur[D_YE_GE225] >> ei) & 1:
                        cur[D_TRI_BIG] |= fbit
                        steps.append({"kind": "add_big", "sf": [vs[k], vs[(k + 1) % 3], vs[(k + 2) % 3]]})
                        changed = True
                        break
                if changed:
                    break
        return tuple(cur), steps

    @staticmethod
    def _wrap_steps(steps: list[dict], node: dict) -> dict:
        out = node
        for stp in reversed(steps):
            out = {"kind": stp["kind"], "sf": stp["sf"], "k0": out}
        return out

    def apply_split(self, dyn: tuple[int, ...], cand: tuple, allow_n13: bool = True):
        kind = cand[0]
        c0, c1 = list(dyn), list(dyn)
        if kind == "218":
            v = cand[1]
            c0[D_YN_GE218] |= 1 << v
            c1[D_YN_LE218] |= 1 << v
            c1[D_YN_LE236] |= 1 << v
            sf = [v]
        elif kind == "236":
            v = cand[1]
            c0[D_YN_LE236] |= 1 << v
            c1[D_YN_GE236] |= 1 << v
            c1[D_YN_GE218] |= 1 << v
            sf = [v]
        elif kind == "tri":
            fi, vs, es = cand[1], cand[2], cand[3]
            c0[D_TRI_BIG] |= 1 << fi
            c1[D_TRI_SMALL] |= 1 << fi
            for ei in es:
                c1[D_YE_LE225] |= 1 << ei
            sf = list(vs)
        elif kind == "edge":
            ei, a, b, v2 = cand[1], cand[2], cand[3], cand[4]
            c0[D_YE_GE225] |= 1 << ei
            c1[D_YE_LE225] |= 1 << ei
            sf = [a, b, v2]
        else:
            raise ValueError(kind)
        d0, s0 = self.propagate(tuple(c0), allow_n13=allow_n13)
        d1, s1 = self.propagate(tuple(c1), allow_n13=allow_n13)
        return sf, d0, s0, d1, s1

    def list_candidates(self, dyn: tuple[int, ...], mode: str = "all") -> list[tuple]:
        yn_ge218, yn_le218, yn_ge236, yn_le236, ye_ge225, ye_le225, tri_big, tri_small = dyn
        s218 = [("218", v) for v in self.nodes if not ((yn_ge218 | yn_le218) & (1 << v))]
        s236 = [("236", v) for v in self.nodes
                if not ((yn_ge236 | yn_le236) & (1 << v)) and (((yn_ge218 >> v) & 1) or mode == "all_236")]
        tris = [("tri", fi, vs, es) for fi, vs, es, is_std in self.tri_info
                if is_std and not ((tri_big | tri_small) & (1 << fi))]
        edges = [("edge", ei, a, b, self.edge_third[ei]) for ei, (a, b) in enumerate(self.edges)
                 if self.edge_class[ei] == 0 and not ((ye_ge225 | ye_le225) & (1 << ei))]
        if mode == "218_first" and self.nV == 13:
            # Prefer s218 until two vertices >= 2.18 (triggers mid!) or one >= 2.36 (triggers high!)
            n_ge = yn_ge218.bit_count()
            if n_ge < 2 and yn_ge236 == 0 and s218:
                return s218
            if s236:
                return s236 + s218 + tris + edges
        if mode == "prim":
            r = self.solve_score(dyn, need_prim=True)
            if r[0] == "opt" and dyn in self._prim_cache:
                yn_p, ye_p = self._prim_cache[dyn]
                p218 = [c for c in s218 if yn_p[c[1]] > 2.175]
                p236 = [c for c in s236 if yn_p[c[1]] > 2.355]
                ptri = [c for c in tris if any(ye_p[ei] > 2.245 for ei in c[3])]
                pedg = [c for c in edges if ye_p[c[1]] > 2.245]
                foc = p218 + p236 + ptri + pedg
                if foc:
                    return foc[:28]
        return s218 + s236 + tris + edges

    @staticmethod
    def _est_cost(kind: str, obj: float, alpha: float, g0: float) -> float:
        if kind == "infeas" or (kind == "opt" and obj < 12.0 - 1e-6):
            return 1.0
        return 1.0 + (max(obj - 12.0, 1e-4) / g0) ** alpha

    def _sb_eval(self, dyn: tuple[int, ...], p_obj: float, *,
                 alpha: float, g0: float, score_mode: str, cand_mode: str,
                 allow_n13: bool) -> list:
        cands = self.list_candidates(dyn, mode=cand_mode)
        if not cands:
            return []
        scored = []
        for c in cands:
            _sf, d0, s0, d1, s1 = self.apply_split(dyn, c, allow_n13=allow_n13)
            r0 = self.solve_score(d0)
            r1 = self.solve_score(d1)
            cl0 = (r0[0] == "infeas") or (r0[0] == "opt" and r0[1] < 12.0 - 1e-6)
            cl1 = (r1[0] == "infeas") or (r1[0] == "opt" and r1[1] < 12.0 - 1e-6)
            if cl0 and cl1:
                return [(0.0, c, d0, s0, d1, s1, r0, r1)]
            if score_mode == "est":
                cost = self._est_cost(r0[0], r0[1], alpha, g0) + self._est_cost(r1[0], r1[1], alpha, g0)
                if cl0 or cl1:
                    cost -= 0.20
            elif score_mode == "prod":
                d_0 = max(p_obj - (11.9 if r0[0] == "infeas" else r0[1]), 1e-4)
                d_1 = max(p_obj - (11.9 if r1[0] == "infeas" else r1[1]), 1e-4)
                cost = -(d_0 * d_1)
                if cl0 or cl1:
                    g_open = max((r1[1] if cl0 else r0[1]) - 12.0, 1e-4)
                    cost -= 10.0 - g_open
            elif score_mode == "minmax":
                g_0 = 0.0 if cl0 else max(r0[1] - 12.0, 1e-4)
                g_1 = 0.0 if cl1 else max(r1[1] - 12.0, 1e-4)
                cost = max(g_0, g_1) + 0.35 * min(g_0, g_1)
            else:
                raise ValueError(score_mode)
            if any(x["kind"] in ("mid", "high") for x in s0 + s1):
                cost -= 0.12 if score_mode != "prod" else 0.05
            if c[0] == "218":
                cost -= 1e-4
            elif c[0] == "tri":
                cost -= 5e-5
            scored.append((cost, c, d0, s0, d1, s1, r0, r1))
        scored.sort(key=lambda x: x[0])
        return scored

    def solve_tree(self, init_dyn: tuple[int, ...] = EMPTY_DYN, *,
                   alpha: float = 1.35, g0: float = 0.015,
                   score_mode: str = "est", cand_mode: str = "all",
                   look2_depth: int = 4, look2_k: int = 5,
                   leaf_budget: int = 500, max_depth: int = 85,
                   time_budget_s: float = 45.0,
                   allow_n13: bool = True, p_max: int = 7) -> tuple[dict | None, int]:
        leaves_used = [0]
        deadline = time.monotonic() + time_budget_s

        def rec(dyn_in: tuple[int, ...], depth: int) -> dict | None:
            if time.monotonic() > deadline:
                return None
            dyn, psteps = self.propagate(dyn_in, allow_n13=allow_n13)
            lf = self.try_certify(dyn, p_max=p_max)
            if lf is not None:
                leaves_used[0] += 1
                return self._wrap_steps(psteps, lf)
            if leaves_used[0] >= leaf_budget or depth >= max_depth:
                return None
            kp, op = self.solve_score(dyn)
            p_obj = op if kp == "opt" else 12.5
            scored = self._sb_eval(
                dyn, p_obj, alpha=alpha, g0=g0, score_mode=score_mode,
                cand_mode=cand_mode, allow_n13=allow_n13,
            )
            if not scored:
                return None
            best = scored[0]
            if best[0] > 0.0 and depth < look2_depth and look2_k > 1 and len(scored) > 1:
                best2_cost, best2 = float("inf"), best
                for item in scored[:look2_k]:
                    _c1, _cand, d0, _s0, d1, _s1, r0, r1 = item
                    cl0 = (r0[0] == "infeas") or (r0[0] == "opt" and r0[1] < 12.0 - 1e-6)
                    cl1 = (r1[0] == "infeas") or (r1[0] == "opt" and r1[1] < 12.0 - 1e-6)
                    if cl0:
                        e0 = 1.0
                    else:
                        sub0 = self._sb_eval(d0, r0[1] if r0[0] == "opt" else 12.5,
                                             alpha=alpha, g0=g0, score_mode="est",
                                             cand_mode="prim" if cand_mode == "prim" else cand_mode,
                                             allow_n13=allow_n13)
                        e0 = 2.0 if (sub0 and sub0[0][0] == 0.0) else (sub0[0][0] if sub0 else 100.0)
                    if cl1:
                        e1 = 1.0
                    else:
                        sub1 = self._sb_eval(d1, r1[1] if r1[0] == "opt" else 12.5,
                                             alpha=alpha, g0=g0, score_mode="est",
                                             cand_mode="prim" if cand_mode == "prim" else cand_mode,
                                             allow_n13=allow_n13)
                        e1 = 2.0 if (sub1 and sub1[0][0] == 0.0) else (sub1[0][0] if sub1 else 100.0)
                    if e0 + e1 < best2_cost:
                        best2_cost, best2 = e0 + e1, item
                best = best2

            _cost, cand, d0, s0, d1, s1, _r0, _r1 = best
            sf = [cand[1]] if cand[0] in ("218", "236") else (
                list(cand[2]) if cand[0] == "tri" else [cand[2], cand[3], cand[4]]
            )
            k0 = rec(d0, depth + 1)
            if k0 is None:
                return None
            k1 = rec(d1, depth + 1)
            if k1 is None:
                return None
            node = {"kind": cand[0], "sf": sf, "k0": self._wrap_steps(s0, k0), "k1": self._wrap_steps(s1, k1)}
            return self._wrap_steps(psteps, node)

        tr = rec(init_dyn, 0)
        return tr, leaves_used[0]

    def trees2a_to_tier3(self, nd: dict) -> dict:
        k = nd["kind"]
        if k == "leaf":
            p = nd["p"]
            S_bnd = 10 ** p
            rows = []
            for ri, nf, y_val in nd["duals"]:
                m_int = int(round(y_val * S_bnd))
                if m_int <= 0:
                    continue
                nm, ki = self.row_table[ri]
                if nf:
                    nm = nm[:-4] if nm.endswith("_neg") else (nm + "_neg")
                if nm not in GDF.ALIAS_DEF_FAMS and nm not in GDF.PURE_BND_FAMS:
                    rows.append([nm, ki, m_int])
            return {"kind": "leaf", "infeas": bool(nd["infeas"]), "p": int(p), "rows": rows}
        if k in ("218", "236"):
            return {"kind": "s" + k, "v": int(nd["sf"][0]),
                    "k0": self.trees2a_to_tier3(nd["k0"]), "k1": self.trees2a_to_tier3(nd["k1"])}
        if k in ("tri", "edge"):
            return {"kind": k, "sf": list(nd["sf"]),
                    "k0": self.trees2a_to_tier3(nd["k0"]), "k1": self.trees2a_to_tier3(nd["k1"])}
        if k == "add_big":
            return {"kind": "addBig", "sf": list(nd["sf"]), "k0": self.trees2a_to_tier3(nd["k0"])}
        if k == "mid":
            return {"kind": "mid", "vi": int(nd["sf"][0]), "vj": int(nd["sf"][1]),
                    "k0": self.trees2a_to_tier3(nd["k0"])}
        if k == "high":
            return {"kind": "high", "vi": int(nd["sf"][0]), "k0": self.trees2a_to_tier3(nd["k0"])}
        raise ValueError(k)


# Strong-branching portfolio (monotonic: always pick strict minimum leaves!)
PROFILES_FAST = [
    ("218_l2",  dict(alpha=1.35, g0=0.015, score_mode="est", cand_mode="218_first", look2_depth=3, look2_k=5, time_budget_s=20.0)),
    ("prim_l2", dict(alpha=1.35, g0=0.015, score_mode="est", cand_mode="prim", look2_depth=3, look2_k=5, time_budget_s=20.0)),
    ("prod_1",  dict(alpha=1.35, g0=0.015, score_mode="prod", cand_mode="prim", look2_depth=0, look2_k=1, time_budget_s=15.0)),
]
PROFILES_FULL = [
    ("218_l2",  dict(alpha=1.35, g0=0.015, score_mode="est", cand_mode="218_first", look2_depth=4, look2_k=6, time_budget_s=45.0)),
    ("218_p",   dict(alpha=1.80, g0=0.025, score_mode="prod", cand_mode="218_first", look2_depth=2, look2_k=5, time_budget_s=35.0)),
    ("prim_l2", dict(alpha=1.35, g0=0.015, score_mode="est", cand_mode="prim", look2_depth=3, look2_k=5, time_budget_s=30.0)),
    ("est13_1", dict(alpha=1.35, g0=0.015, score_mode="est", cand_mode="all", look2_depth=0, look2_k=1, time_budget_s=25.0)),
    ("prod_1",  dict(alpha=1.35, g0=0.015, score_mode="prod", cand_mode="all", look2_depth=0, look2_k=1, time_budget_s=25.0)),
    ("mm_1",    dict(alpha=1.35, g0=0.015, score_mode="minmax", cand_mode="all_236", look2_depth=0, look2_k=1, time_budget_s=25.0)),
]


def serialize_st(st: GDF.StaticFaceState) -> dict:
    return {
        "faces": st.faces, "old_flags": st.old_flags,
        "flat_edges": sorted(st.flat_edges), "sup_edges": sorted(st.sup_edges),
        "ge3_pairs": sorted(st.ge3_pairs), "geS8_pairs": sorted(st.geS8_pairs),
        "quad23s": st.quad23s,
    }


def _deser_st(d: dict) -> GDF.StaticFaceState:
    return GDF.StaticFaceState(
        d["faces"], d["old_flags"],
        [tuple(x) for x in d["flat_edges"]], [tuple(x) for x in d["sup_edges"]],
        [tuple(x) for x in d["ge3_pairs"]], [tuple(x) for x in d["geS8_pairs"]],
        [tuple(x) for x in d["quad23s"]],
    )


def _worker_recertify_mx(job: dict) -> dict:
    """Recertify every leaf overlaid by `tier3_mx` in one `Mx` subtree directly via GLPK."""
    _init_gf(Path(job["seeds_dir"]))
    repo_p = Path(job["repo"])
    d3_box = json.loads((repo_p / "codegen/lp_densecore/m2d3_boxes.json").read_text("utf-8"))
    active_fams = load_active_fams(repo_p)
    st = _deser_st(job["st"])
    ov = job["ov"]
    slp = StaticLP(st, d3_box, active_fams)
    try:
        old_l = [0]
        new_l = [0]
        replaced = [0]
        failed = [0]

        def walk(nd: dict, dyn: tuple[int, ...], dpath: str) -> dict:
            k = nd["kind"]
            if k == "leaf":
                if dpath not in ov:
                    old_l[0] += 1
                    new_l[0] += 1
                    return nd
                ov_l = count_leaves(ov[dpath])
                old_l[0] += ov_l
                cert = slp.try_certify(dyn)
                if cert is not None:
                    new_l[0] += 1
                    replaced[0] += 1
                    return cert
                # Try strong branching for this overlaid leaf if it has > 1 leaf
                if ov_l > 1:
                    kw_r = dict(PROFILES_FULL[0][1])
                    kw_r["time_budget_s"] = 10.0 if ov_l < 12 else 25.0
                    tr, nl = slp.solve_tree(dyn, leaf_budget=ov_l - 1, **kw_r)
                    if tr is not None and nl < ov_l:
                        new_l[0] += nl
                        replaced[0] += 1
                        return tr
                new_l[0] += ov_l
                failed[0] += 1
                return nd
            d0, d1 = slp.step_dyn_raw(dyn, nd)
            if d1 is None:
                return {"kind": k, "sf": nd["sf"], "k0": walk(nd["k0"], d0, f"{dpath}_{_suf0(k)}")}
            s0, s1 = _suf01(k)
            return {"kind": k, "sf": nd["sf"], "k0": walk(nd["k0"], d0, f"{dpath}_{s0}"),
                    "k1": walk(nd["k1"], d1, f"{dpath}_{s1}")}

        new_tr = walk(job["tree"], EMPTY_DYN, job["prefix"])
        return {
            "gi": job["gi"], "hid": job["hid"], "prefix": job["prefix"], "mname": job["mname"],
            "old_l": old_l[0], "new_l": new_l[0], "replaced": replaced[0], "failed": failed[0],
            "tree": new_tr if replaced[0] > 0 else None,
            "clear_prefix": (failed[0] == 0 and replaced[0] > 0),
        }
    finally:
        slp.close()


def _suf0(k: str) -> str:
    return {"add_big": "g0", "mid": "m0", "high": "h0"}[k]


def _suf01(k: str) -> tuple[str, str]:
    return {"tri": ("t0", "t1"), "218": ("a0", "a1"), "236": ("b0", "b1"), "edge": ("e0", "e1")}[k]


def _worker_reopt_mx(job: dict) -> dict:
    """Monotonic bottom-up redundant-split pruning + strong-branching lookahead."""
    _init_gf(Path(job["seeds_dir"]))
    repo_p = Path(job["repo"])
    d3_box = json.loads((repo_p / "codegen/lp_densecore/m2d3_boxes.json").read_text("utf-8"))
    active_fams = load_active_fams(repo_p)
    st = _deser_st(job["st"])
    slp = StaticLP(st, d3_box, active_fams)
    t0 = time.monotonic()
    max_node_reopt = job["max_node_reopt"]
    try:
        old_l = count_leaves(job["tree"])
        changed = [0]

        def reopt(nd: dict, dyn: tuple[int, ...], is_root: bool = False) -> tuple[dict, int]:
            k = nd["kind"]
            if k == "leaf":
                return nd, 1
            cur_l = count_leaves(nd)
            if cur_l >= 2:
                cert = slp.try_certify(dyn)
                if cert is not None:
                    changed[0] += 1
                    return cert, 1
            d0, d1 = slp.step_dyn_raw(dyn, nd)
            if job.get("roots_only") and not is_root:
                if d1 is None:
                    return {"kind": k, "sf": nd["sf"], "k0": nd["k0"]}, cur_l
                return nd, cur_l
            if d1 is None:
                new_k0, n0 = reopt(nd["k0"], d0)
                cand_nd = {"kind": k, "sf": nd["sf"], "k0": new_k0}
                cand_l = n0
            else:
                new_k0, n0 = reopt(nd["k0"], d0)
                new_k1, n1 = reopt(nd["k1"], d1)
                cand_nd = {"kind": k, "sf": nd["sf"], "k0": new_k0, "k1": new_k1}
                cand_l = n0 + n1
            if is_root and 2 <= cand_l <= max_node_reopt:
                profs = PROFILES_FULL
                best_tr, best_l = cand_nd, cand_l
                for _pnm, kw in profs:
                    if best_l <= 2:
                        break
                    tr, nl = slp.solve_tree(dyn, leaf_budget=best_l - 1, **kw)
                    if tr is not None and nl < best_l:
                        best_tr, best_l = tr, nl
                        changed[0] += 1
                return best_tr, best_l
            if not job.get("roots_only") and 4 <= cand_l <= 35:
                tr, nl = slp.solve_tree(
                    dyn, leaf_budget=cand_l - 1,
                    alpha=1.35, g0=0.015, score_mode="est", cand_mode="218_first",
                    look2_depth=2, look2_k=4, time_budget_s=3.0,
                )
                if tr is not None and nl < cand_l:
                    changed[0] += 1
                    return tr, nl
            return cand_nd, cand_l

        new_tr, new_l = reopt(job["tree"], EMPTY_DYN, is_root=True)
        return {
            "gi": job["gi"], "hid": job["hid"], "prefix": job["prefix"], "mname": job["mname"],
            "old_l": old_l, "new_l": new_l, "wall_s": time.monotonic() - t0,
            "tree": new_tr if new_l < old_l else None,
        }
    finally:
        slp.close()


def _worker_solve_static(job: dict) -> dict:
    _init_gf(Path(job["seeds_dir"]))
    repo_p = Path(job["repo"])
    d3_box = json.loads((repo_p / "codegen/lp_densecore/m2d3_boxes.json").read_text("utf-8"))
    active_fams = load_active_fams(repo_p)
    st = _deser_st(job["st"])
    t0 = time.monotonic()
    slp = StaticLP(st, d3_box, active_fams)
    try:
        cur_leaves = job["cur_leaves"]
        best_tree, best_leaves, best_prof = None, cur_leaves, None
        for pnm, kw in job["profiles"]:
            if best_leaves <= 1:
                break
            tr, nl = slp.solve_tree(EMPTY_DYN, leaf_budget=best_leaves - 1, **kw)
            if tr is not None and nl < best_leaves:
                best_tree, best_leaves, best_prof = tr, nl, pnm
        out_tr = None
        if best_tree is not None:
            out_tr = slp.trees2a_to_tier3(best_tree) if job.get("out_format") == "tier3" else best_tree
        return {
            "id": job["id"], "cur_leaves": cur_leaves, "best_leaves": best_leaves,
            "profile": best_prof, "wall_s": time.monotonic() - t0, "tree": out_tr,
        }
    finally:
        slp.close()


def load_mx_subtrees(src_root: Path, seeds_dir: Path, t3_mx: dict):
    repo = src_root.parent
    arch, surv_idxs, _parts = GDF.load_s2b_seeds(repo)
    surv_set = set(surv_idxs)
    with tarfile.open(seeds_dir / "trees_2a_all16.tar.gz", "r:gz") as tf:
        members = {
            m.name: json.loads(tf.extractfile(m).read())
            for m in tf.getmembers()
            if m.isfile() and Path(m.name).name.endswith(".tree.json") and not Path(m.name).name.startswith("._")
        }
    items, parents = [], []

    def count_post_t3(nd: dict, dpath: str, ov: dict) -> int:
        k = nd["kind"]
        if k == "leaf":
            return count_leaves(ov[dpath]) if dpath in ov else 1
        if k in ("add_big", "mid", "high"):
            return count_post_t3(nd["k0"], f"{dpath}_{_suf0(k)}", ov)
        s0, s1 = _suf01(k)
        return count_post_t3(nd["k0"], f"{dpath}_{s0}", ov) + count_post_t3(nd["k1"], f"{dpath}_{s1}", ov)

    for gi, hid, cls in GDF.MIXED16_MAP:
        m = re.match(r"(\w+)\[(\d+)\]", cls)
        assert m
        aidx = GDF.ARCH_FAMILY_OFFSETS[m.group(1)] + int(m.group(2))
        if aidx not in surv_set:
            continue
        faces0 = arch[aidx]
        assert faces0, (gi, aidx)
        dir_prefix = f"trees_2a/{gi}_{hid}"
        ov = t3_mx.get(gi, {})

        def walk_face(st: GDF.StaticFaceState, split_done: frozenset, prefix: str) -> tuple[int, list[str]]:
            k_chk = f"{dir_prefix}/{prefix}_chk.tree.json"
            k_tree = f"{dir_prefix}/{prefix}.tree.json"
            if k_chk in members or k_tree in members:
                mname = k_chk if k_chk in members else k_tree
                cur_l = count_post_t3(members[mname], prefix, ov)
                items.append({"gi": gi, "hid": hid, "prefix": prefix, "st": st, "cur_leaves": cur_l, "mname": mname})
                return cur_l, [mname]
            next_q = next_p = None
            for fi, f in enumerate(st.faces):
                fk = tuple(sorted(f))
                if fk in split_done or not st.old_flags[fi]:
                    continue
                if len(f) == 4 and next_q is None:
                    next_q = (fi, f, fk)
                elif len(f) == 5 and next_p is None:
                    next_p = (fi, f, fk)
            if next_q is not None:
                _, f, fk = next_q
                nd = split_done | {fk}
                tot, descs = 0, []
                for ki in range(5):
                    cl, ds = walk_face(st.step_quad(f, ki), nd, f"{prefix}_q{ki}")
                    tot += cl
                    descs.extend(ds)
                parents.append({"gi": gi, "hid": hid, "prefix": prefix, "st": st, "cur_leaves": tot, "descendants": descs})
                return tot, descs
            if next_p is not None:
                _, f, fk = next_p
                nd = split_done | {fk}
                tot, descs = 0, []
                for ki in range(11):
                    cl, ds = walk_face(st.step_pent(f, ki), nd, f"{prefix}_p{ki}")
                    tot += cl
                    descs.extend(ds)
                parents.append({"gi": gi, "hid": hid, "prefix": prefix, "st": st, "cur_leaves": tot, "descendants": descs})
                return tot, descs
            raise RuntimeError(f"Missing {dir_prefix}/{prefix}")

        walk_face(GDF.StaticFaceState(faces0), frozenset(), gi)
    return items, parents, members


def load_m25_nonleaf_targets(repo: Path, src_root: Path, t3_m25: dict):
    arch, surv_idxs, _parts = GDF.load_s2b_seeds(repo)
    surv_set = set(surv_idxs)
    arch_map = {tuple(tuple(f) for f in arch[a]): a for a in surv_idxs}
    sys.path.insert(0, str(repo / "codegen/lp_m25"))
    import gen_m25_fleet as M25  # noqa: E402
    recs = M25.load_graphs_from_seed(
        repo / "codegen/lp_m25/seeds/m25_fleet_462.bin.xz", [(g, "") for g in arch]
    )
    targets = []
    for rec in recs:
        key = tuple(tuple(f) for f in rec["faces0"])
        if key not in arch_map:
            continue
        aidx = arch_map[key]
        if aidx not in surv_set:
            continue
        hid = int(rec["hid"])

        def walk(st: GDF.StaticFaceState, node: dict):
            if node["kind"] == "leaf":
                okey = f"{hid}:{node['leaf']['ti']}"
                if okey in t3_m25 and t3_m25[okey]["kind"] != "leaf":
                    targets.append({"okey": okey, "aidx": aidx, "hid": hid, "st": st, "cur_leaves": count_leaves(t3_m25[okey])})
                return
            sf = list(node["sface"])
            if node["kind"] == "quad":
                for ki, kid in enumerate(node["kids"]):
                    walk(st.step_quad(sf, ki), kid)
            elif node["kind"] == "pent":
                for ki, kid in enumerate(node["kids"]):
                    walk(st.step_pent(sf, ki), kid)

        walk(GDF.StaticFaceState(rec["faces0"]), rec["ast"])
    targets.sort(key=lambda x: -x["cur_leaves"])
    return targets


def _save_tar_atomic(tar_path: Path, members: dict[str, dict]) -> None:
    tmp = tar_path.with_suffix(".tmp.tar.gz")
    with tarfile.open(tmp, "w:gz", compresslevel=6) as tf:
        for name in sorted(members):
            data = json.dumps(members[name], separators=(",", ":")).encode("utf-8")
            ti = tarfile.TarInfo(name=name)
            ti.size, ti.mode, ti.mtime = len(data), 0o644, 0
            tf.addfile(ti, io.BytesIO(data))
    shutil.move(str(tmp), str(tar_path))


def _save_tier3_atomic(t3_path: Path, t3: dict) -> None:
    tmp = t3_path.with_suffix(".tmp.xz")
    raw = json.dumps(t3, separators=(",", ":"), sort_keys=True).encode("utf-8")
    tmp.write_bytes(lzma.compress(raw, preset=6))
    shutil.move(str(tmp), str(t3_path))


def _prune_t3_mx_prefix(ov: dict, prefix: str) -> int:
    rm = 0
    for k in list(ov):
        if k == prefix or k.startswith(prefix + "_"):
            del ov[k]
            rm += 1
    return rm


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=REPO_DEFAULT)
    ap.add_argument("--seeds-dir", type=Path, default=HERE / "seeds")
    ap.add_argument("--mode", choices=["recertify", "solve-mx", "reopt-mx", "mx-parents", "all"], required=True)
    ap.add_argument("--workers", type=int, default=min(os.cpu_count() or 4, 8))
    ap.add_argument("--graphs", type=str, default="")
    ap.add_argument("--min-leaves", type=int, default=3)
    ap.add_argument("--max-node-reopt", type=int, default=120)
    ap.add_argument("--roots-only", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    repo = args.repo.resolve()
    src_root = repo / "lean"
    seeds_dir = args.seeds_dir.resolve()
    _init_gf(seeds_dir)
    t3_path = seeds_dir / "tier3_overlays.json.xz"
    tar_path = seeds_dir / "trees_2a_all16.tar.gz"
    t3 = json.loads(lzma.decompress(t3_path.read_bytes()).decode("utf-8"))
    g_filter = {x.strip() for x in args.graphs.split(",") if x.strip()}
    ctx = mp.get_context("spawn")

    if args.mode in ("recertify", "all"):
        # Stage 1a: Mx
        items, _parents, members = load_mx_subtrees(src_root, seeds_dir, t3["mx"])
        jobs = []
        for it in items:
            if g_filter and it["gi"] not in g_filter:
                continue
            ov = t3["mx"].get(it["gi"], {})
            # Only submit subtrees that actually have tier3 overrides
            pref = it["prefix"]
            if not any(k == pref or k.startswith(pref + "_") for k in ov):
                continue
            sub_ov = {k: v for k, v in ov.items() if k == pref or k.startswith(pref + "_")}
            jobs.append({
                "gi": it["gi"], "hid": it["hid"], "prefix": pref, "mname": it["mname"],
                "repo": str(repo), "seeds_dir": str(seeds_dir), "st": serialize_st(it["st"]),
                "tree": members[it["mname"]], "ov": sub_ov,
            })
        t0 = time.monotonic()
        print(f"[RECERT-MX] Submitting {len(jobs)} tier3-overlaid subtrees...", flush=True)
        tot_old = tot_new = tot_rep = tot_fail = 0
        with ctx.Pool(min(args.workers, max(1, len(jobs)))) as pool:
            for res in pool.imap_unordered(_worker_recertify_mx, jobs):
                tot_old += res["old_l"]
                tot_new += res["new_l"]
                tot_rep += res["replaced"]
                tot_fail += res["failed"]
                if not args.dry_run and res["tree"] is not None:
                    members.pop(res["mname"], None)
                    members[f"trees_2a/{res['gi']}_{res['hid']}/{res['prefix']}.tree.json"] = res["tree"]
                    if res["clear_prefix"]:
                        _prune_t3_mx_prefix(t3["mx"].setdefault(res["gi"], {}), res["prefix"])
        print(f"[RECERT-MX] DONE in {time.monotonic()-t0:.1f}s: replaced={tot_rep}, fail={tot_fail}, "
              f"leaves {tot_old} -> {tot_new} ({tot_new-tot_old:+d})", flush=True)

        # Stage 1b: M25 non-leaf tier3 entries
        m25_t = load_m25_nonleaf_targets(repo, src_root, t3["m25"])
        m25_jobs = [{
            "id": it["okey"], "repo": str(repo), "seeds_dir": str(seeds_dir),
            "st": serialize_st(it["st"]), "cur_leaves": it["cur_leaves"],
            "profiles": PROFILES_FULL, "out_format": "tier3",
        } for it in m25_t]
        t0 = time.monotonic()
        print(f"[RECERT-M25] Submitting {len(m25_jobs)} non-leaf tier3 entries "
              f"({sum(j['cur_leaves'] for j in m25_jobs)} leaves)...", flush=True)
        m25_old = m25_new = m25_imp = 0
        with ctx.Pool(min(args.workers, max(1, len(m25_jobs)))) as pool:
            for res in pool.imap_unordered(_worker_solve_static, m25_jobs):
                m25_old += res["cur_leaves"]
                m25_new += res["best_leaves"]
                if res["tree"] is not None and res["best_leaves"] < res["cur_leaves"]:
                    m25_imp += 1
                    print(f"  M25 {res['id']:20s} {res['cur_leaves']:3d} -> {res['best_leaves']:3d} "
                          f"({res['best_leaves']-res['cur_leaves']:+4d}) [{res['profile']}]", flush=True)
                    if not args.dry_run:
                        t3["m25"][res["id"]] = res["tree"]
        print(f"[RECERT-M25] DONE in {time.monotonic()-t0:.1f}s: improved={m25_imp}/{len(m25_jobs)}, "
              f"leaves {m25_old} -> {m25_new} ({m25_new-m25_old:+d})", flush=True)
        if not args.dry_run:
            _save_tar_atomic(tar_path, members)
            _save_tier3_atomic(t3_path, t3)
            print("[RECERT] Saved trees_2a_all16.tar.gz and tier3_overlays.json.xz", flush=True)

    if args.mode in ("solve-mx", "all"):
        items, _parents, members = load_mx_subtrees(src_root, seeds_dir, t3["mx"])
        jobs, it_by_id = [], {}
        for it in items:
            if g_filter and it["gi"] not in g_filter:
                continue
            if it["cur_leaves"] < args.min_leaves:
                continue
            jid = f"{it['gi']}:{it['prefix']}"
            it_by_id[jid] = it
            jobs.append({
                "id": jid, "repo": str(repo), "seeds_dir": str(seeds_dir),
                "st": serialize_st(it["st"]), "cur_leaves": it["cur_leaves"],
                "profiles": PROFILES_FULL, "out_format": "trees2a",
            })
        jobs.sort(key=lambda j: -j["cur_leaves"])
        t0 = time.monotonic()
        print(f"[SOLVE-MX] Submitting {len(jobs)} subtrees ({sum(j['cur_leaves'] for j in jobs)} leaves)...", flush=True)
        tot_old = tot_new = imp = 0
        with ctx.Pool(min(args.workers, max(1, len(jobs)))) as pool:
            for res in pool.imap_unordered(_worker_solve_static, jobs):
                tot_old += res["cur_leaves"]
                tot_new += res["best_leaves"]
                if res["tree"] is not None and res["best_leaves"] < res["cur_leaves"]:
                    imp += 1
                    it = it_by_id[res["id"]]
                    print(f"  IMPROVED {res['id']:22s} {res['cur_leaves']:4d} -> {res['best_leaves']:4d} "
                          f"({res['best_leaves']-res['cur_leaves']:+5d}) [{res['profile']}] {res['wall_s']:5.1f}s", flush=True)
                    if not args.dry_run:
                        members.pop(it["mname"], None)
                        members[f"trees_2a/{it['gi']}_{it['hid']}/{it['prefix']}.tree.json"] = res["tree"]
                        _prune_t3_mx_prefix(t3["mx"].setdefault(it["gi"], {}), it["prefix"])
                        if imp % 5 == 0:
                            _save_tar_atomic(tar_path, members)
                            _save_tier3_atomic(t3_path, t3)
                else:
                    print(f"  keep     {res['id']:22s} {res['cur_leaves']:4d} {res['wall_s']:5.1f}s", flush=True)
        print(f"[SOLVE-MX] DONE in {time.monotonic()-t0:.1f}s: improved={imp}/{len(jobs)}, "
              f"leaves {tot_old} -> {tot_new} ({tot_new-tot_old:+d})", flush=True)
        if not args.dry_run and imp > 0:
            _save_tar_atomic(tar_path, members)
            _save_tier3_atomic(t3_path, t3)
            print("[SOLVE-MX] Saved trees_2a_all16.tar.gz and tier3_overlays.json.xz", flush=True)

    if args.mode in ("reopt-mx", "all"):
        items, _parents, members = load_mx_subtrees(src_root, seeds_dir, t3["mx"])
        jobs = []
        for it in items:
            if g_filter and it["gi"] not in g_filter:
                continue
            if it["cur_leaves"] < args.min_leaves:
                continue
            # Skip subtrees that still have leftover tier3 overrides (avoid path mismatch)
            ov = t3["mx"].get(it["gi"], {})
            pref = it["prefix"]
            if any(k == pref or k.startswith(pref + "_") for k in ov):
                continue
            jobs.append({
                "gi": it["gi"], "hid": it["hid"], "prefix": pref, "mname": it["mname"],
                "repo": str(repo), "seeds_dir": str(seeds_dir), "st": serialize_st(it["st"]),
                "tree": members[it["mname"]], "max_node_reopt": args.max_node_reopt,
                "roots_only": args.roots_only,
            })
        jobs.sort(key=lambda j: -count_leaves(j["tree"]))
        t0 = time.monotonic()
        print(f"[REOPT-MX] Submitting {len(jobs)} subtrees ({sum(count_leaves(j['tree']) for j in jobs)} leaves)...", flush=True)
        tot_old = tot_new = imp = 0
        with ctx.Pool(min(args.workers, max(1, len(jobs)))) as pool:
            for res in pool.imap_unordered(_worker_reopt_mx, jobs):
                tot_old += res["old_l"]
                tot_new += res["new_l"]
                if res["tree"] is not None:
                    imp += 1
                    print(f"  REOPT {res['gi']}:{res['prefix']:18s} {res['old_l']:4d} -> {res['new_l']:4d} "
                          f"({res['new_l']-res['old_l']:+5d}) {res['wall_s']:5.1f}s", flush=True)
                    if not args.dry_run:
                        members.pop(res["mname"], None)
                        members[f"trees_2a/{res['gi']}_{res['hid']}/{res['prefix']}.tree.json"] = res["tree"]
                        if imp % 5 == 0:
                            _save_tar_atomic(tar_path, members)
                else:
                    print(f"  keep  {res['gi']}:{res['prefix']:18s} {res['old_l']:4d} {res['wall_s']:5.1f}s", flush=True)
        print(f"[REOPT-MX] DONE in {time.monotonic()-t0:.1f}s: improved={imp}/{len(jobs)}, "
              f"leaves {tot_old} -> {tot_new} ({tot_new-tot_old:+d})", flush=True)
        if not args.dry_run and imp > 0:
            _save_tar_atomic(tar_path, members)
            print("[REOPT-MX] Saved trees_2a_all16.tar.gz", flush=True)

    if args.mode in ("mx-parents", "all"):
        for pass_i in range(1, 5):
            _items, parents, members = load_mx_subtrees(src_root, seeds_dir, t3["mx"])
            cands = [p for p in parents
                     if (not g_filter or p["gi"] in g_filter) and 2 <= p["cur_leaves"] <= 150]
            cands.sort(key=lambda p: (-p["prefix"].count("_"), -p["cur_leaves"]))
            used_m: set[str] = set()
            batch, p_by_id = [], {}
            for p in cands:
                ds = set(p["descendants"])
                if ds & used_m:
                    continue
                used_m |= ds
                jid = f"{p['gi']}:{p['prefix']}"
                p_by_id[jid] = p
                batch.append({
                    "id": jid, "repo": str(repo), "seeds_dir": str(seeds_dir),
                    "st": serialize_st(p["st"]), "cur_leaves": p["cur_leaves"],
                    "profiles": PROFILES_FAST, "out_format": "trees2a",
                })
            if not batch:
                break
            print(f"[MX-PARENTS p{pass_i}] Testing {len(batch)} parents ({sum(b['cur_leaves'] for b in batch)} leaves)...", flush=True)
            imp = saved = 0
            with ctx.Pool(min(args.workers, max(1, len(batch)))) as pool:
                for res in pool.imap_unordered(_worker_solve_static, batch):
                    if res["tree"] is not None and res["best_leaves"] < res["cur_leaves"]:
                        p = p_by_id[res["id"]]
                        imp += 1
                        saved += res["cur_leaves"] - res["best_leaves"]
                        print(f"  COLLAPSE {res['id']:20s} {res['cur_leaves']:4d} -> {res['best_leaves']:4d} "
                              f"({res['best_leaves']-res['cur_leaves']:+5d}) [{res['profile']}] {res['wall_s']:5.1f}s", flush=True)
                        if not args.dry_run:
                            for dm in p["descendants"]:
                                members.pop(dm, None)
                            members[f"trees_2a/{p['gi']}_{p['hid']}/{p['prefix']}.tree.json"] = res["tree"]
                            _prune_t3_mx_prefix(t3["mx"].setdefault(p["gi"], {}), p["prefix"])
            print(f"[MX-PARENTS p{pass_i}] collapsed={imp}/{len(batch)}, saved={saved} leaves", flush=True)
            if not args.dry_run and imp > 0:
                _save_tar_atomic(tar_path, members)
                _save_tier3_atomic(t3_path, t3)
            if imp == 0:
                break
            # Wait: only re-run parents affected by collapses in the previous pass (just G02_q1/G02 here)
            break
    return 0


if __name__ == "__main__":
    sys.exit(main())
