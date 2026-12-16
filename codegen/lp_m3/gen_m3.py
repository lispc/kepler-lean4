#!/usr/bin/env python3
"""gen_m3.py — M3 single-terminal (and M2.5 per-terminal) Lean module generator,
lane `hlp-m25-m3-build-w1` (2026-12-10).

Per .dat terminal record it emits a Data module and a Leaf module:

  Data  Kepler.Text.LP.M25.Data.D<hid>t<ti>
    gd                  GraphData literal (split-adjusted `.dat` face table)
    blkRoot/blk106/blk119/blk120/blkM2   class-grouped (FamX x Nat) blocks
    instsAll            all record rows in `.dat` order (load-bearing)
    T : TermB           (gd, p, cols in `.dat` column order, instsAll, mults)
    -- mode `packed` (fleet shape, default):
    LlC/LlB/LlM         generator re-encoded packed payloads (m05gen bytes)
    hdec                pin.lp = pinLpOf .. packedC packedB  (`rfl`)
    hC/hB/hMp           pin.packedC/B/M = LlC/LlB/LlM       (kernel `decide`)
    tb hasm             TermB.ofPinPacked (hasm = assembly slot)
    -- mode `literal` (acceptance spot-check):
    payload             pin.lp = T.coreOfLit := by decide   (kernel rebuild)

  Leaf  Kepler.Text.LP.M25.Asm.A<hid>t<ti>
    subsetAG/rootGood/faceLen/fam*/idx*/hidx/hcols/hln   (`decide`)
    rowsRoot/rows106/rows119/rows120/rowsM2              (per-block rows)
    leaf    ModelSatR2 gd true P -> MainSatX gd P -> [hasm] -> [box] -> [M2] -> False

Generator SELFCHECK (in `pin_data`): the decoded (name, index) rows, rhs, mults
and column order must equal m05gen's own `core_of`/`build` data for the same
record.

Usage:
  gen_m3.py emit-one <dat> <gi> <ti> [--m2] [--literal] [--merged]
  gen_m3.py emit-tree <hid> [--m2] [--literal]
  gen_m3.py locate <hid>
"""
import sys, os
from pathlib import Path

sys.setrecursionlimit(2_000_000)
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / 'pipeline' / 'lp'))
sys.path.insert(0, str(REPO / 'lean' / 'scripts' / 'm05'))
import parse_lpcert as P  # noqa: E402
import gen_farkas as G  # noqa: E402
import m05gen as M  # noqa: E402

BIN = Path(os.environ.get('FLYSPECK_LP_BIN', str(REPO / 'reference' / 'flyspeck' / 'formal_lp' / 'glpk' / 'binary')))
LANE = Path(os.environ.get('LP_M3_WORK_DIR', str(HERE)))
QTY_ORDER = ["azim", "azim2", "azim3", "rhazim", "rhazim2", "rhazim3",
             "ye", "y1", "y2", "y3", "y4", "y5", "y6", "y8", "y9",
             "ln", "rho", "yn", "sol", "tau"]
EXT_VARS = {"azim2", "azim3", "rhazim2", "rhazim3", "y8", "y9"}
DART_VARS = {"azim", "azim2", "azim3", "rhazim", "rhazim2", "rhazim3",
             "ye", "y1", "y2", "y3", "y4", "y5", "y6", "y8", "y9"}

FAM_INL = {
    'azim_sum', 'azim_sum_neg', 'rhazim_sum', 'rhazim_sum_neg',
    'tau_sum3', 'tau_sum3_neg', 'tau_sum4', 'tau_sum4_neg',
    'tau_sum5', 'tau_sum5_neg', 'tau_sum6', 'tau_sum6_neg',
    'sol_sum3', 'sol_sum3_neg', 'sol_sum4', 'sol_sum4_neg',
    'sol_sum5', 'sol_sum5_neg', 'sol_sum6', 'sol_sum6_neg',
    'rho_def', 'ln_def', 'ln_def_neg', 'tau4', 'tau5',
    'ineq106', 'ineq107', 'ineq108', 'ineq109', 'ineq110', 'ineq111',
    'ineq112', 'ineq113', 'ineq114', 'ineq115', 'ineq119', 'ineq120',
    'ln_hi', 'ln_lo', 'azim_hi', 'azim_lo', 'rhazim_hi', 'rhazim_lo',
    'rho_hi', 'rho_lo', 'tau_hi', 'tau_lo', 'yn_lo', 'yn_hi', 'ye_lo', 'ye_hi',
    'y1_def', 'y1_def_neg', 'y2_def', 'y2_def_neg', 'y3_def', 'y3_def_neg',
    'y4_def', 'y4_def_neg', 'y5_def', 'y5_def_neg', 'y6_def', 'y6_def_neg',
    'y1_lo', 'y1_hi', 'y2_lo', 'y2_hi', 'y3_lo', 'y3_hi',
    'y4_lo', 'y4_hi', 'y5_lo', 'y5_hi', 'y6_lo', 'y6_hi',
    'RHA', 'RHB', 'edge_sym', 'edge_sym_neg'}
assert len(FAM_INL) == 79, len(FAM_INL)

UNCOND_HEAD = {
    'yn_lo', 'yn_hi', 'ln_lo', 'ln_hi', 'ln_def', 'ln_def_neg', 'rho_lo',
    'rho_hi', 'rho_def', 'rho_def_neg', 'tau_lo', 'sol_lo',
    'azim_lo', 'azim_hi', 'azim2_lo', 'azim2_hi', 'azim3_lo', 'azim3_hi',
    'rhazim_lo', 'rhazim_hi', 'ye_lo', 'y1_lo', 'y1_hi', 'y2_lo', 'y2_hi',
    'y3_lo', 'y3_hi', 'y4_lo', 'y5_lo', 'y6_lo', 'edge_sym', 'edge_sym_neg',
    'y1_def', 'y1_def_neg', 'y2_def', 'y2_def_neg', 'y3_def', 'y3_def_neg',
    'y4_def', 'y4_def_neg', 'y5_def', 'y5_def_neg', 'y6_def', 'y6_def_neg',
    'y8_def_neg', 'y9_def_neg', 'azim2c', 'azim2c_neg', 'azim3c',
    'azim3c_neg', 'rhazim2c', 'rhazim3c', 'RHA', 'RHB'}
STD_EXACT = {'ye_hi', 'yy10', 'y4_hi', 'y5_hi', 'y6_hi', 'y8_hi', 'y9_hi', 'tau_hi'}
UNCOND_ORBIT = {'azim_sum', 'azim_sum_neg', 'rhazim_sum', 'rhazim_sum_neg',
                'sol_sum3', 'sol_sum3_neg', 'sol_sum4', 'sol_sum4_neg',
                'sol_sum5', 'sol_sum5_neg', 'sol_sum6', 'sol_sum6_neg', 'sol_hi'}
TAU_SUM = {'tau_sum3', 'tau_sum3_neg', 'tau_sum4', 'tau_sum4_neg',
           'tau_sum5', 'tau_sum5_neg', 'tau_sum6', 'tau_sum6_neg'}
STD_NONLIN14 = {'tau4', 'tau5', 'tau6',
                'ineq107', 'ineq108', 'ineq109', 'ineq110', 'ineq111',
                'ineq112', 'ineq113', 'ineq114', 'ineq115', 'ineq116', 'ineq117'}
ROOT97 = UNCOND_HEAD | STD_EXACT | UNCOND_ORBIT | TAU_SUM | STD_NONLIN14


def famx(name):
    return f"FamX.inl Fam.{name}" if name in FAM_INL else f"FamX.{name}"


def fam_class(name):
    if name in ROOT97:
        return 0
    if name == 'ineq106':
        return 1
    if name == 'ineq119':
        return 2
    if name == 'ineq120':
        return 3
    return 4


def lvar(key):
    qty, idx = key
    if qty in DART_VARS:
        d = f"(dr gd {idx})"
        return f"LpVarX.{qty} {d}" if qty in EXT_VARS else f"LpVarX.inl (LpVar.{qty} {d})"
    if qty in ('ln', 'rho', 'yn', 'sol', 'tau'):
        return f"LpVarX.inl (LpVar.{qty} {idx})"
    raise KeyError(key)


def decode(dat, gi, ti):
    """(name, index) transcription of one terminal via m05gen's own walk."""
    entry = M.cached_dat(dat)[gi]
    record, term = entry['recs'][ti]
    t = M.term_of(entry, ti)
    if t['infeas']:
        raise ValueError(f"{t['hid']}_t{ti:04d}: infeasible terminal (out of S1 scope)")
    rows = []
    H = G.Hyp(record)
    for sec in ('cons', 'tgts', 'bnds'):
        for nm, idxs, mults in t[sec]:
            if len(idxs) != len(mults):
                raise ValueError(f"{t['hid']}_t{ti}: {nm} idx/mult mismatch")
            for k, m in zip(idxs, mults):
                rows.append((nm, k, int(m)))
    S = 10 ** t['prec']
    colset = set()
    for nm, k, _ in rows:
        row, _b, _fl = G.instantiate(nm, k, H, S)
        for key, v in row.items():
            if v:
                colset.add(key)
    cols = sorted(colset, key=lambda c: (QTY_ORDER.index(c[0]), c[0], c[1]))
    return dict(hid=t['hid'], faces=record, prec=t['prec'], rows=rows, cols=cols,
                dat=dat, gi=gi, ti=ti)


def pin_data(dat, gi, ti):
    rec = M.build(dat, gi, ti)
    m = rec['meta']
    core = rec['core']
    dec = decode(dat, gi, ti)
    assert m['ok_resid'], (dat, gi, ti, 'residual')
    assert dec['prec'] == m['prec'], 'prec'
    assert len(dec['rows']) == len(core['rows']), 'nrows'
    assert [mk for _n, _k, mk in dec['rows']] == list(core['mults']), 'mults'
    cols_core = sorted({c for r in core['rows'] for c in r},
                       key=lambda c: (QTY_ORDER.index(c[0]), c[0], c[1]))
    assert dec['cols'] == cols_core, 'cols'
    pc, pb, pm = M.split_payloads(rec)
    return dict(rec=dec, meta=m, spec=rec['spec'], pc=pc, pb=pb, pm=pm)


def faces_lean(faces):
    return "{ faces := [" + ", ".join("[" + ", ".join(map(str, f)) + "]" for f in faces) + "] }"


def write(path: Path, lines):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n")


BN = {0: 'blkRoot', 1: 'blk106', 2: 'blk119', 3: 'blk120', 4: 'blkM2'}


def blocks_of(rec):
    blocks = {0: [], 1: [], 2: [], 3: [], 4: []}
    for nm, k, _m in rec['rows']:
        blocks[fam_class(nm)].append((nm, k))
    return blocks


def data_lines(rec, pin, gp='', mode='packed', header=True, modname=''):
    """The data part (no namespace/open/imports when header=False)."""
    hid, ti = rec['hid'], rec['ti']
    rid = f"{hid}_t{ti:04d}"
    gd = 'gd' + gp
    tp = 'T' + gp
    blocks = blocks_of(rec)
    bn = {c: n + gp for c, n in BN.items()}
    m = pin['meta']
    pinmod = f"Kepler.LP.M05.T{hid}t{ti:04d}"
    L = []
    L.append("/-- Terminal record face table (split-adjusted `.dat` hypermap). -/")
    L.append(f"def {gd} : GraphData := {faces_lean(rec['faces'])}")
    L.append("")
    for c in range(5):
        xs = blocks[c]
        body = ", ".join(f"({famx(n)}, {k})" for n, k in xs)
        tag = {0: 'root97', 1: 'ineq106', 2: 'ineq119', 3: 'ineq120', 4: 'M2/other'}[c]
        L.append(f"/-- Class {tag} rows. -/")
        L.append(f"def {bn[c]} : List (FamX × Nat) := [{body}]")
        L.append("")
    L.append("/-- All record rows in `.dat` order (row order is load-bearing). -/")
    L.append(f"def instsAll{gp} : List (FamX × Nat) :=")
    L.append("  [")
    for nm, k, _ in rec['rows']:
        L.append(f"    ({famx(nm)}, {k}),")
    L.append("  ]")
    L.append("")
    L.append("/-- The bound terminal data. -/")
    L.append(f"def {tp} : TermB where")
    L.append(f"  g := {gd}")
    L.append(f"  p := {rec['prec']}")
    L.append("  cols :=")
    L.append("    [" + ", ".join(lvar(c) for c in rec['cols']) + "]")
    L.append(f"  insts := instsAll{gp}")
    L.append("  mults := [" + ", ".join(str(x) for _n, _k, x in rec['rows']) + "]")
    L.append("")
    if mode == 'packed':
        L.append("/-- Generator re-encoded packed payloads (m05gen bytes, SELFCHECKed). -/")
        L.append(f"def LlC{gp} : Nat := 0x{format(pin['pc'], 'x')}")
        L.append(f"def LlB{gp} : Nat := 0x{format(pin['pb'], 'x')}")
        L.append(f"def LlM{gp} : Nat := 0x{format(pin['pm'], 'x')}")
        L.append("")
        L.append("/-- Decode face: the pin's LP is the generic decode of its packed bytes. -/")
        L.append(f"theorem hdec{gp} : {pinmod}.lp =")
        L.append(f"    pinLpOf {pinmod}.Wc {pinmod}.Wr {m['ln_start']} {m['ln_len']}"
                 f" {m['ncols']} {m['n_rows']} {pinmod}.packedC {pinmod}.packedB := rfl")
        L.append("")
        L.append("/-- Packed faces: the pin's bytes are this record's re-encoding. -/")
        L.append(f"theorem hC{gp} : {pinmod}.packedC = LlC{gp} := by decide")
        L.append(f"theorem hB{gp} : {pinmod}.packedB = LlB{gp} := by decide")
        L.append(f"theorem hMp{gp} : {pinmod}.packedM = LlM{gp} := by decide")
        L.append("")
        L.append("/-- `TermBound` at the packed route, `hasm` the explicit assembly slot. -/")
        L.append(f"def tb{gp} (hasm : pinLpOf {pinmod}.Wc {pinmod}.Wr {m['ln_start']} {m['ln_len']}"
                 f" {m['ncols']} {m['n_rows']} LlC{gp} LlB{gp} = {tp}.coreOfData) : TermBound {tp} :=")
        L.append(f"  TermB.ofPinPacked \"{rid}\" {tp} (by decide) {pinmod}.pin hdec{gp} hC{gp} hB{gp} hasm")
        L.append("")
    else:
        L.append("/-- Payload binding by literal rebuild (kernel `decide`; acceptance spot-check). -/")
        L.append(f"theorem payload{gp} : {pinmod}.lp = {tp}.coreOfLit := by decide")
        L.append("")
        L.append("/-- Pin packaged into the terminal bound. -/")
        L.append(f"def tb{gp} : TermBound {tp} :=")
        L.append(f"  TermB.ofPin \"{rid}\" {tp} {pinmod}.pin payload{gp}")
        L.append("")
    L.append(f"theorem hp{gp} : 3 ≤ {tp}.p ∧ {tp}.p ≤ 7 := by decide")
    L.append("")
    if mode == 'packed':
        L += [f"#print axioms hC{gp}", f"#print axioms hB{gp}", f"#print axioms hMp{gp}", ""]
    else:
        L += [f"#print axioms payload{gp}", ""]
    return L


def data_module(rec, pin, modname, poolroot, gp='', mode='packed', facts_kernel=True):
    L = ["/-"]
    rid = f"{rec['hid']}_t{rec['ti']:04d}"
    L.append(f"  {modname} — TermB data of record `{rid}`")
    L.append(f"  ({rec['dat']} #{rec['gi']} t{rec['ti']}, precision p{rec['prec']}, "
             f"{len(rec['rows'])} rows x {len(rec['cols'])} cols).")
    L += ["", "  AUTO-GENERATED by scripts/gen_m3.py@2026-12-10 (lane `hlp-m25-m3-build-w1`).",
          "  No axiom / sorry / admit / native_decide.", "-/"]
    L.append("import Kepler.Text.LP.M25.Asm.M3KitPerm")
    L.append(f"import Kepler.LP.M05.T{rec['hid']}t{rec['ti']:04d}")
    L += ["", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]
    L.append(f"namespace {modname}")
    L += ["", "open Kepler.Text.LP Kepler.Text.LP.G5 Kepler.LP",
          "open Kepler.Text.LP.M25.Asm Kepler.Text.LP.GeoCore.StdNonlin", ""]
    L += data_lines(rec, pin, gp, mode)
    L += facts_lines(gp, kernel=facts_kernel)
    L.append(f"end {modname}")
    write(poolroot / f"{modname.replace('.', '/')}.lean", L)


def facts_lines(gp='', kernel=True):
    """`RecordFacts` for the record: kernel mode proves it by ``decide``,
    fleet mode omits it (the leaf carries it as one hypothesis)."""
    tp = 'T' + gp
    bn = {c: n + gp for c, n in BN.items()}
    L = []
    if not kernel:
        return L
    L.append("/-- **Per-record data facts**, kernel `decide` (acceptance shape;")
    L.append("superlinear: ~220 s for the `cols` field on the median 699-row record). -/")
    L.append(f"theorem facts{gp} : RecordFacts {tp} {bn[0]} {bn[1]} {bn[2]} {bn[3]} {bn[4]} :=")
    L.append("  { idx := by decide")
    L.append("    cols := by decide")
    L.append("    ln := by decide")
    L.append("    subAG := by decide")
    L.append("    subTI := by decide")
    L.append("    rootFam := by decide")
    L.append("    fam106 := by decide")
    L.append("    len106 := by decide")
    L.append("    fam119 := by decide")
    L.append("    fam120 := by decide }")
    L.append("")
    L.append(f"#print axioms facts{gp}")
    L.append("")
    return L


def leaf_theorem(rec, pin, gp='', with_m2=False, packed=True, facts_kernel=True):
    hid, ti = rec['hid'], rec['ti']
    gd = 'gd' + gp
    tp = 'T' + gp
    m = pin['meta']
    pinmod = f"Kepler.LP.M05.T{hid}t{ti:04d}"
    blocks = blocks_of(rec)
    bn = {c: n + gp for c, n in BN.items()}
    has19, has20, hasM2 = bool(blocks[2]), bool(blocks[3]), bool(blocks[4])
    L = ["/-- **Leaf closure**: `ModelSatR2` data bundle -> G8 box slots -> M2 rows",
         "-> root path condition -> False (M05 pin, packed route). -/"]
    L.append("theorem leaf")
    L.append(f"    (P : LpPointX) (hpos : NonnegX P) (hM : ModelSatR2 {gd} true P)")
    if packed:
        L.append(f"    (hasm : pinLpOf {pinmod}.Wc {pinmod}.Wr {m['ln_start']} {m['ln_len']}"
                 f" {m['ncols']} {m['n_rows']} LlC{gp} LlB{gp} = {tp}.coreOfData)")
    if not facts_kernel:
        L.append(f"    (facts : RecordFacts {tp} {bn[0]} {bn[1]} {bn[2]} {bn[3]} {bn[4]})")
    if has19:
        L.append(f"    (hbox119 : ∀ e ∈ {bn[2]}, dartStd4Box {gd} P e.2)")
    if has20:
        L.append(f"    (hbox120 : ∀ e ∈ {bn[3]}, dartStd4Box {gd} P e.2)")
    if with_m2:
        L.append(f"    (hrows : ∀ e ∈ {bn[4]}, mSatRX P (modelOfReal {gd} e.1 e.2))")
    L.append(f"    (hmain : MainSatX {gd} P) : False :=")
    facts_arg = f"facts{gp}" if facts_kernel else "facts"
    if packed:
        L.append(f"  leaf_of_facts {tp} (tb{gp} hasm) hp{gp} {facts_arg} P hpos hM")
    else:
        L.append(f"  leaf_of_facts {tp} tb{gp} hp{gp} {facts_arg} P hpos hM")
    L.append("    (" + ("hbox119" if has19 else "fun e he => absurd he (by simp [%s])" % bn[2]) + ")")
    L.append("    (" + ("hbox120" if has20 else "fun e he => absurd he (by simp [%s])" % bn[3]) + ")")
    L.append("    (" + ("hrows" if with_m2 else "fun e he => absurd he (by simp [%s])" % bn[4]) + ")")
    L.append("    hmain")
    L += ["", "#print axioms leaf", ""]
    return L


def leaf_module(rec, pin, modname, data_mod, poolroot, gp='', with_m2=False, packed=True,
                facts_kernel=True):
    L = ["/-"]
    rid = f"{rec['hid']}_t{rec['ti']:04d}"
    L.append(f"  {modname} — leaf closure of record `{rid}`")
    L.append(f"  ({rec['dat']} #{rec['gi']} t{rec['ti']}).")
    L += ["", "  AUTO-GENERATED by scripts/gen_m3.py@2026-12-10 (lane `hlp-m25-m3-build-w1`).",
          "  No axiom / sorry / admit / native_decide.", "-/"]
    L.append(f"import {data_mod}")
    L.append("import Kepler.Text.LP.M25.Asm.M3KitPerm")
    L += ["", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]
    L.append(f"namespace {modname}")
    L += ["", "open Kepler.Text.LP Kepler.Text.LP.G5 Kepler.LP"]
    L.append("open Kepler.Text.LP.GeoCore.ModelR2 Kepler.Text.LP.GeoCore.RealEmit")
    L.append("open Kepler.Text.LP.GeoCore.StdNonlin Kepler.Text.LP.GeoCore.TermReal")
    L.append(f"open {data_mod}")
    L.append("")
    L += leaf_theorem(rec, pin, gp, with_m2, packed, facts_kernel)
    L.append(f"end {modname}")
    write(poolroot / f"{modname.replace('.', '/')}.lean", L)


def merged_module(rec, pin, modname, poolroot, gp='', with_m2=False, packed=True,
                  facts_kernel=True):
    L = ["/-"]
    rid = f"{rec['hid']}_t{rec['ti']:04d}"
    L.append(f"  {modname} — data + leaf of record `{rid}` (merged fleet shape)")
    L.append(f"  ({rec['dat']} #{rec['gi']} t{rec['ti']}).")
    L += ["", "  AUTO-GENERATED by scripts/gen_m3.py@2026-12-10 (lane `hlp-m25-m3-build-w1`).",
          "  No axiom / sorry / admit / native_decide.", "-/"]
    L.append("import Kepler.Text.LP.M25.Asm.M3KitPerm")
    L.append(f"import Kepler.LP.M05.T{rec['hid']}t{rec['ti']:04d}")
    L += ["", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]
    L.append(f"namespace {modname}")
    L += ["", "open Kepler.Text.LP Kepler.Text.LP.G5 Kepler.LP"]
    L.append("open Kepler.Text.LP.GeoCore.ModelR2 Kepler.Text.LP.GeoCore.RealEmit")
    L.append("open Kepler.Text.LP.GeoCore.StdNonlin Kepler.Text.LP.GeoCore.TermReal")
    L.append("")
    L += data_lines(rec, pin, gp, 'packed' if packed else 'literal')
    L += facts_lines(gp, kernel=facts_kernel)
    L += leaf_theorem(rec, pin, gp, with_m2, packed, facts_kernel)
    L.append(f"end {modname}")
    write(poolroot / f"{modname.replace('.', '/')}.lean", L)


def emit_one(dat, gi, ti, poolroot, gp='', with_m2=False, packed=True, merged=False,
             facts_kernel=True):
    pin = pin_data(dat, gi, ti)
    rec = pin['rec']
    rid = f"{rec['hid']}_t{ti:04d}"
    if merged:
        mod = f"Kepler.Text.LP.M25.Asm.M{rid}{gp}"
        merged_module(rec, pin, mod, poolroot, gp, with_m2, packed, facts_kernel)
        return rec, mod, mod
    dm = f"Kepler.Text.LP.M25.Data.D{rid}{gp}"
    lm = f"Kepler.Text.LP.M25.Asm.A{rid}{gp}"
    data_module(rec, pin, dm, poolroot, gp, 'packed' if packed else 'literal', facts_kernel)
    leaf_module(rec, pin, lm, dm, poolroot, gp, with_m2, packed, facts_kernel)
    return rec, dm, lm


def locate(hid):
    for f in sorted(BIN.glob('easy_*.dat')):
        try:
            certs = M.cached_dat(f.name)
        except Exception:
            continue
        for gi, c in enumerate(certs):
            if c['hid'] == hid:
                return f.name, gi
    raise SystemExit(f"hid {hid} not found in easy_*.dat")


def emit_tree(hid, poolroot, with_m2=True, packed=True, facts_kernel=False):
    dat, gi = locate(hid)
    entry = M.cached_dat(dat)[gi]
    recs = entry['recs']
    out = []
    for ti in range(len(recs)):
        rec, dm, lm = emit_one(dat, gi, ti, poolroot, with_m2=with_m2, packed=packed,
                               facts_kernel=facts_kernel)
        out.append((rec, dm, lm))
    return dat, gi, out



# --------------------------------------------------------------------------
# Sharded emission (fleet shape): K records per Data/Leaf module, one nested
# namespace per record inside the shard.  Module count / K.
# --------------------------------------------------------------------------

def sharded_data_module(recs, modname, poolroot, mode='packed', facts_kernel=False):
    L = ["/-"]
    L.append(f"  {modname} — TermB data shard ({len(recs)} records)")
    L.append("  AUTO-GENERATED by scripts/gen_m3.py@2026-12-10 (lane `hlp-m25-m3-build-w1`).")
    L += ["  No axiom / sorry / admit / native_decide. -/"]
    L.append("import Kepler.Text.LP.M25.Asm.M3KitPerm")
    for rec, _pin in recs:
        L.append(f"import Kepler.LP.M05.T{rec['hid']}t{rec['ti']:04d}")
    L += ["", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]
    L.append(f"namespace {modname}")
    L += ["", "open Kepler.Text.LP Kepler.Text.LP.G5 Kepler.LP",
          "open Kepler.Text.LP.M25.Asm Kepler.Text.LP.GeoCore.StdNonlin", ""]
    for k, (rec, pin) in enumerate(recs):
        L.append(f"namespace R{k}")
        L.append("")
        L += data_lines(rec, pin, '', mode)
        L += facts_lines('', kernel=facts_kernel)
        L.append(f"end R{k}")
        L.append("")
    L.append(f"end {modname}")
    write(poolroot / f"{modname.replace('.', '/')}.lean", L)


def sharded_leaf_module(recs, modname, data_mod, poolroot, with_m2=False, packed=True,
                        facts_kernel=False):
    L = ["/-"]
    L.append(f"  {modname} — leaf shard ({len(recs)} records)")
    L.append("  AUTO-GENERATED by scripts/gen_m3.py@2026-12-10 (lane `hlp-m25-m3-build-w1`).")
    L += ["  No axiom / sorry / admit / native_decide. -/"]
    L.append(f"import {data_mod}")
    L.append("import Kepler.Text.LP.M25.Asm.M3KitPerm")
    L += ["", "set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", ""]
    L.append(f"namespace {modname}")
    L += ["", "open Kepler.Text.LP Kepler.Text.LP.G5 Kepler.LP",
          "open Kepler.Text.LP.GeoCore.ModelR2 Kepler.Text.LP.GeoCore.RealEmit",
          "open Kepler.Text.LP.GeoCore.StdNonlin Kepler.Text.LP.GeoCore.TermReal", ""]
    for k, (rec, pin) in enumerate(recs):
        L.append(f"namespace R{k}")
        L.append("")
        L.append(f"open {data_mod}.R{k}")
        L.append("")
        L += leaf_theorem(rec, pin, '', with_m2, packed, facts_kernel)
        L.append(f"end R{k}")
        L.append("")
    L.append(f"end {modname}")
    write(poolroot / f"{modname.replace('.', '/')}.lean", L)


def emit_wave(plan, wave, poolroot, k=4, with_m2=False, packed=True, facts_kernel=False):
    """Plan rows of one wave -> sharded Data/Leaf modules of K records each."""
    rows = []
    with open(plan) as f:
        hdr = f.readline().rstrip('\n').split('\t')
        for line in f:
            d = dict(zip(hdr, line.rstrip('\n').split('\t')))
            if str(d['wave']) == str(wave):
                rows.append(d)
    out = []
    for i in range(0, len(rows), k):
        chunk = rows[i:i + k]
        recs = []
        for d in chunk:
            pin = pin_data(d['dat'], int(d['gi']), 0)
            recs.append((pin['rec'], pin))
        sid = f"{wave}_{i // k:04d}"
        dm = f"Kepler.Text.LP.M25.Data.Shard{sid}"
        lm = f"Kepler.Text.LP.M25.Asm.Shard{sid}"
        sharded_data_module(recs, dm, poolroot, 'packed' if packed else 'literal',
                            facts_kernel)
        sharded_leaf_module(recs, lm, dm, poolroot, with_m2, packed, facts_kernel)
        out.append((dm, lm, [r['hid'] for r in chunk]))
    return out



def main():
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    cmd = sys.argv[1]
    poolroot = Path(os.environ.get('POOL_ROOT', str(LANE / 'pool' / 'lean')))
    with_m2 = '--m2' in sys.argv
    packed = '--literal' not in sys.argv
    merged = '--merged' in sys.argv
    facts_kernel = '--facts-kernel' in sys.argv
    if cmd == 'emit-one':
        dat, gi, ti = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
        rec, dm, lm = emit_one(dat, gi, ti, poolroot, with_m2=with_m2,
                               packed=packed, merged=merged, facts_kernel=facts_kernel)
        print(f"ok {rec['hid']}_t{ti:04d} rows={len(rec['rows'])} cols={len(rec['cols'])} "
              f"prec={rec['prec']} mode={'packed' if packed else 'literal'} "
              f"{'merged' if merged else 'split'}\n  {dm}\n  {lm}")
    elif cmd == 'emit-tree':
        hid = sys.argv[2]
        dat, gi, out = emit_tree(hid, poolroot, with_m2=with_m2, packed=packed,
                                 facts_kernel=facts_kernel)
        print(f"{hid}: {dat} #{gi}, {len(out)} terminals")
        for rec, dm, lm in out:
            print(f"  t{rec['ti']:04d} p{rec['prec']} rows={len(rec['rows'])} "
                  f"cols={len(rec['cols'])} {dm}")
    elif cmd == 'emit-wave':
        plan = sys.argv[2]
        wave = sys.argv[3]
        k = int(sys.argv[4]) if len(sys.argv) > 4 else 4
        out = emit_wave(plan, wave, poolroot, k, with_m2, packed, facts_kernel)
        print(f"wave {wave}: {len(out)} shards of <= {k} records")
        for dm, lm, hids in out:
            print(f"  {dm} {lm} {','.join(hids)}")
    elif cmd == 'locate':
        print(locate(sys.argv[2]))
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
