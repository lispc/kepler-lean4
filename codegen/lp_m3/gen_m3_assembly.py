#!/usr/bin/env python3
"""Generate the 10 wave-level thin Sound assembly modules (`W00Sound.lean` .. `W09Sound.lean`)
and the top-level master module (`M3All19237.lean`) proving unconditional closure for all
19,237 single-terminal M3 archive graphs and exact alignment with `LpArchiveCertifiedR2`.
"""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

import os

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LANE = Path(os.environ.get("LP_M3_WORK_DIR", str(HERE)))
sys.path.insert(0, str(REPO / "codegen" / "lib"))
import emit as E  # noqa: E402

N_BATCHES = 962
N_ARCHIVE = 19715
WAVES = [
    (0, 0, 100),
    (1, 100, 200),
    (2, 200, 300),
    (3, 300, 400),
    (4, 400, 500),
    (5, 500, 600),
    (6, 600, 700),
    (7, 700, 800),
    (8, 800, 900),
    (9, 900, 962),
]


def load_fleet_index() -> list[dict]:
    rows = []
    for line in (LANE / "work/m3_fleet_index.tsv").read_text().splitlines()[1:]:
        p = line.split("\t")
        rows.append(dict(
            fleet_idx=int(p[0]),
            batch_idx=int(p[1]),
            rec_in_batch=int(p[2]),
            archive_idx=int(p[3]),
            hid=p[4],
        ))
    assert len(rows) == 19237
    return rows


def emit_wave_sound(
    w: int,
    b_start: int,
    b_end: int,
    n_graphs: int,
    arch_start: int,
    arch_end: int,
    rel_skips: list[int],
    out_path: Path,
) -> str:
    modname = f"Kepler.Text.LP.M3.Fleet.W{w:02d}Sound"
    in_hash = hashlib.sha256(
        f"W{w:02d}:{b_start}:{b_end}:{n_graphs}:{arch_start}:{arch_end}:{rel_skips}".encode()
    ).hexdigest()
    header = E.make_header(
        "hlp-m3-fleet-w1/gen/gen_m3_assembly.py",
        in_hash,
        f"Thin Sound assembly for M3 Wave {w:02d} (B{b_start:03d}Core..B{b_end-1:03d}Core, {n_graphs} graphs)",
    )
    L = [header.rstrip()]
    L += ["import Kepler.Text.LP.M3.M3CheckSound"]
    for b in range(b_start, b_end):
        L.append(f"import Kepler.Text.LP.M3.Fleet.B{b:03d}Core")
    L += [
        "",
        "set_option maxHeartbeats 4000000",
        "set_option maxRecDepth 1000000",
        "",
        f"namespace {modname}",
        "",
        "open Kepler.Text.LP Kepler.Text.LP.G5",
        "open Kepler.Text.LP.GeoCore.ModelR2",
        "open Kepler.Text.LP.M3.Core Kepler.Text.LP.M3.Sound",
        "",
        f"/-- All {b_end - b_start} Core batches in Wave {w:02d}. -/",
        "noncomputable def waveBatches : List (List M3Record) := [",
    ]
    for b in range(b_start, b_end):
        comma = "," if b + 1 < b_end else ""
        L.append(f"  Kepler.Text.LP.M3.Fleet.B{b:03d}Core.batchRecs{comma}")
    L += [
        "]",
        "",
        f"/-- All {n_graphs} M3 records in Wave {w:02d}. -/",
        "noncomputable def waveRecs : List M3Record := waveBatches.flatten",
        "",
        f"/-- All {n_graphs} tame archive face lists certified in Wave {w:02d}. -/",
        "noncomputable def waveFaces : List (List (List Nat)) := waveRecs.map (·.faces)",
        "",
        f"theorem waveFaces_length : waveFaces.length = {n_graphs} := by",
        "  decide +kernel",
        "",
        "theorem wave_batches_certified :",
        "    ∀ b ∈ waveBatches, ∀ r ∈ b, LpGraphCertifiedR2 ⟨r.faces⟩ := by",
        "  intro b hb",
        "  simp only [waveBatches, List.mem_cons, List.not_mem_nil, or_false] at hb",
    ]
    # Use clean sequential `rcases` chain to avoid deep nested `|` tactic blowup
    for b in range(b_start, b_end - 1):
        L.append("  rcases hb with rfl | hb")
        L.append(
            f"  · exact checkM3Batch_sound Kepler.Text.LP.M3.Fleet.B{b:03d}Core.batchRecs "
            f"Kepler.Text.LP.M3.Fleet.B{b:03d}Core.batch_ok"
        )
    last_b = b_end - 1
    L += [
        "  subst hb",
        f"  exact checkM3Batch_sound Kepler.Text.LP.M3.Fleet.B{last_b:03d}Core.batchRecs "
        f"Kepler.Text.LP.M3.Fleet.B{last_b:03d}Core.batch_ok",
        "",
        f"/-- **Unconditional M3 Wave {w:02d} record certificate** ({n_graphs} graphs, 0 hypotheses). -/",
        "theorem wave_certified : ∀ r ∈ waveRecs, LpGraphCertifiedR2 ⟨r.faces⟩ := by",
        "  intro r hr",
        "  rw [waveRecs, List.mem_flatten] at hr",
        "  rcases hr with ⟨b, hb, hrb⟩",
        "  exact wave_batches_certified b hb r hrb",
        "",
        f"/-- **Unconditional M3 Wave {w:02d} face-list certificate** ({n_graphs} graphs, 0 hypotheses). -/",
        "theorem wave_faces_certified : ∀ L ∈ waveFaces, LpGraphCertifiedR2 ⟨L⟩ := by",
        "  intro L hL",
        "  rw [waveFaces, List.mem_map] at hL",
        "  rcases hL with ⟨r, hr, rfl⟩",
        "  exact wave_certified r hr",
        "",
        f"/-- **Unconditional M3 Wave {w:02d} `TreeOKR2` terminal certificate** ({n_graphs} graphs). -/",
        "theorem wave_treeOKR2 (L : List (List Nat)) (hL : L ∈ waveFaces)",
        "    (bc : LpSplitNode → Nat → LpPointX → Prop)",
        "    (cg : LpSplitNode → Nat → GraphData → GraphData)",
        "    (term : LpTerminalCase) :",
        "    TreeOKR2 bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) (.terminal term) :=",
        "  TreeOKR2.terminal (wave_faces_certified L hL)",
        "",
        "#print axioms wave_certified",
        "#print axioms wave_faces_certified",
        "#print axioms wave_treeOKR2",
        "",
        f"end {modname}",
    ]
    src = "\n".join(L) + "\n"
    return E.write_lean_file(
        out_path, src, max_lines=2000, require_header=True, forbid_heavy_imports=False
    )


def emit_master(wave_meta: list[dict], non_m3_indices: list[int], out_path: Path) -> str:
    modname = "Kepler.Text.LP.M3.Fleet.M3All19237"
    in_hash = hashlib.sha256(
        f"M3All19237:{len(wave_meta)}:{non_m3_indices}".encode()
    ).hexdigest()
    header = E.make_header(
        "hlp-m3-fleet-w1/gen/gen_m3_assembly.py",
        in_hash,
        "Master unconditional M3 fleet closure for all 19,237 single-terminal tame archive graphs",
    )
    L = [header.rstrip()]
    L += [
        "import Kepler.Text.LP.GeoCore.LpGeoCoreR2",
    ]
    for w in range(len(wave_meta)):
        L.append(f"import Kepler.Text.LP.M3.Fleet.W{w:02d}Sound")
    L += [
        "",
        "set_option maxHeartbeats 8000000",
        "set_option maxRecDepth 1000000",
        "",
        f"namespace {modname}",
        "",
        "open Kepler.Graphs",
        "open Kepler.Text.LP Kepler.Text.LP.G5",
        "open Kepler.Text.LP.GeoCore.ModelR2",
        "open Kepler.Text.LP.GeoCore.GeoCoreR2",
        "open Kepler.Text.LP.M3.Core Kepler.Text.LP.M3.Sound",
        "",
        "/-! ## §1 Partition helpers for exact `tameArchiveLists` alignment -/",
        "",
        "/-- Remove elements at sorted 0-based indices `skip` from `xs` starting at `idx`. -/",
        "def dropAtSorted : Nat → List Nat → List α → List α",
        "  | _, [], xs => xs",
        "  | _, _, [] => []",
        "  | idx, s :: ss, x :: xs =>",
        "      if idx == s then dropAtSorted (idx + 1) ss xs",
        "      else x :: dropAtSorted (idx + 1) (s :: ss) xs",
        "",
        "/-- Pick elements at sorted 0-based indices `keep` from `xs` starting at `idx`. -/",
        "def pickAtSorted : Nat → List Nat → List α → List α",
        "  | _, [], _ => []",
        "  | _, _, [] => []",
        "  | idx, s :: ss, x :: xs =>",
        "      if idx == s then x :: pickAtSorted (idx + 1) ss xs",
        "      else pickAtSorted (idx + 1) (s :: ss) xs",
        "",
        "theorem mem_dropAtSorted_or_pickAtSorted {α : Type _} :",
        "    ∀ (xs : List α) (idx : Nat) (s : List Nat) {x : α},",
        "      x ∈ xs → x ∈ dropAtSorted idx s xs ∨ x ∈ pickAtSorted idx s xs",
        "  | [], _, _, _, hx => by cases hx",
        "  | y :: ys, idx, [], x, hx => Or.inl hx",
        "  | y :: ys, idx, s :: ss, x, hx => by",
        "      unfold dropAtSorted pickAtSorted",
        "      by_cases heq : (idx == s) = true",
        "      · simp only [heq, ↓reduceIte]",
        "        rcases List.mem_cons.mp hx with rfl | hmem",
        "        · exact Or.inr (List.mem_cons_self ..)",
        "        · rcases mem_dropAtSorted_or_pickAtSorted ys (idx + 1) ss hmem with h1 | h2",
        "          · exact Or.inl h1",
        "          · exact Or.inr (List.mem_cons_of_mem _ h2)",
        "      · simp only [heq, Bool.false_eq_true, ↓reduceIte]",
        "        rcases List.mem_cons.mp hx with rfl | hmem",
        "        · exact Or.inl (List.mem_cons_self ..)",
        "        · rcases mem_dropAtSorted_or_pickAtSorted ys (idx + 1) (s :: ss) hmem with h1 | h2",
        "          · exact Or.inl (List.mem_cons_of_mem _ h1)",
        "          · exact Or.inr h2",
        "",
        "private theorem mem_take_or_drop {α : Type _} (n : Nat) (xs : List α) {x : α}",
        "    (hx : x ∈ xs) : x ∈ xs.take n ∨ x ∈ xs.drop n := by",
        "  rw [← List.take_append_drop n xs, List.mem_append] at hx",
        "  exact hx",
        "",
        "/-! ## §2 Full 19,237-Graph Unconditional M3 Fleet Assembly -/",
        "",
        "/-- The 10 M3 waves covering all 19,237 single-terminal tame archive graphs. -/",
        "noncomputable def allM3Waves : List (List (List (List Nat))) := [",
    ]
    for w in range(len(wave_meta)):
        comma = "," if w + 1 < len(wave_meta) else ""
        L.append(f"  Kepler.Text.LP.M3.Fleet.W{w:02d}Sound.waveFaces{comma}")
    L += [
        "]",
        "",
        "/-- Flat list of all 19,237 certified single-terminal tame archive graphs. -/",
        "noncomputable def allM3Faces : List (fgraph ℕ) := allM3Waves.flatten",
        "",
        "theorem allM3Faces_length : allM3Faces.length = 19237 := by",
        "  simp only [allM3Faces, allM3Waves, List.length_flatten, List.map_cons, List.map_nil,",
        "    List.sum_cons, List.sum_nil,",
    ]
    L.append(
        "    "
        + ", ".join(f"Kepler.Text.LP.M3.Fleet.W{w:02d}Sound.waveFaces_length" for w in range(len(wave_meta)))
        + "]; rfl"
    )
    L += [
        "",
        "/-- **Master Unconditional M3 Graph Certificate (19,237 / 19,237)**:",
        "    ZERO `RecordFacts`, ZERO `hasm`, ZERO `hbox119/120`, ZERO `sorryAx`. -/",
        "theorem allM3Faces_certified : ∀ L ∈ allM3Faces, LpGraphCertifiedR2 ⟨L⟩ := by",
        "  intro L hL",
        "  rw [allM3Faces, List.mem_flatten] at hL",
        "  rcases hL with ⟨w, hw, hLw⟩",
        "  simp only [allM3Waves, List.mem_cons, List.not_mem_nil, or_false] at hw",
    ]
    for w in range(len(wave_meta) - 1):
        L.append("  rcases hw with rfl | hw")
        L.append(f"  · exact Kepler.Text.LP.M3.Fleet.W{w:02d}Sound.wave_faces_certified L hLw")
    L += [
        "  subst hw",
        f"  exact Kepler.Text.LP.M3.Fleet.W{len(wave_meta)-1:02d}Sound.wave_faces_certified L hLw",
        "",
        "/-- **Master Unconditional M3 `TreeOKR2` Certificate (19,237 / 19,237)**",
        "    in the exact existential shape of `LpArchiveCertifiedR2` (`LpGeoCoreR2.lean:76`). -/",
        "theorem allM3Faces_treeOKR2 (L : fgraph ℕ) (hL : L ∈ allM3Faces) :",
        "    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)",
        "      (cg : LpSplitNode → Nat → GraphData → GraphData),",
        "      TreeOKR2 bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t :=",
        "  ⟨.terminal ⟨.p3, false, [], [], []⟩, fun _ _ _ => True, fun _ _ g => g,",
        "   TreeOKR2.terminal (allM3Faces_certified L hL)⟩",
        "",
        "/-! ## §3 Exact Partition of `Kepler.Assembly.tameArchiveLists` (19,715 = 19,237 M3 + 478 M2.5/Mixed) -/",
        "",
    ]

    # Define 10 wave slices of tameArchiveLists via chained drop/take so `mem_take_or_drop` applies cleanly!
    # tail_0 = tameArchiveLists
    # slice_w = tail_w.take len_w, tail_{w+1} = tail_w.drop len_w
    L.append("def archTail0 : List (fgraph ℕ) := Kepler.Assembly.tameArchiveLists")
    for w, wm in enumerate(wave_meta):
        slen = wm["arch_end"] - wm["arch_start"]
        skips_str = "[" + ", ".join(map(str, wm["rel_skips"])) + "]"
        L.append(f"def archSlice{w:02d} : List (fgraph ℕ) := archTail{w}.take {slen}")
        if w + 1 < len(wave_meta):
            L.append(f"def archTail{w+1} : List (fgraph ℕ) := archTail{w}.drop {slen}")
        L.append(f"def skipIdx{w:02d} : List Nat := {skips_str}")
        L.append(f"def remSlice{w:02d} : List (fgraph ℕ) := pickAtSorted 0 skipIdx{w:02d} archSlice{w:02d}")
    L += [
        "",
        "theorem archTail9_exhausted : archTail9.drop "
        + str(wave_meta[-1]["arch_end"] - wave_meta[-1]["arch_start"])
        + " = [] := by decide +kernel",
        "",
    ]
    for w in range(len(wave_meta)):
        L += [
            f"theorem archSlice{w:02d}_m3_eq :",
            f"    dropAtSorted 0 skipIdx{w:02d} archSlice{w:02d} = Kepler.Text.LP.M3.Fleet.W{w:02d}Sound.waveFaces := by",
            "  decide +kernel",
            "",
        ]

    rem_list = ", ".join(f"remSlice{w:02d}" for w in range(len(wave_meta)))
    L += [
        "/-- Exact 478 remaining archive graphs (462 M2.5 face-only + 16 mixed). -/",
        f"def remaining478Faces : List (fgraph ℕ) := [{rem_list}].flatten",
        "",
        "theorem remaining478Faces_length : remaining478Faces.length = 478 := by",
        "  decide +kernel",
        "",
        "/-- Every tame archive graph is either one of the 478 remaining graphs (M2.5/mixed)",
        "    or unconditionally M3-certified (`LpGraphCertifiedR2`). -/",
        "theorem tameArchive_mem_remaining478_or_certified (L : fgraph ℕ)",
        "    (hL : L ∈ Kepler.Assembly.tameArchiveLists) :",
        "    L ∈ remaining478Faces ∨ LpGraphCertifiedR2 ⟨L⟩ := by",
        "  have h0 : L ∈ archTail0 := hL",
    ]
    for w in range(len(wave_meta)):
        slen = wave_meta[w]["arch_end"] - wave_meta[w]["arch_start"]
        if w + 1 < len(wave_meta):
            L.append(f"  rcases mem_take_or_drop {slen} archTail{w} h{w} with hs{w} | h{w+1}")
            L.append(f"  · rcases mem_dropAtSorted_or_pickAtSorted archSlice{w:02d} 0 skipIdx{w:02d} hs{w} with hm3 | hrem")
            L.append(f"    · rw [archSlice{w:02d}_m3_eq] at hm3")
            L.append(f"      exact Or.inr (Kepler.Text.LP.M3.Fleet.W{w:02d}Sound.wave_faces_certified L hm3)")
            L.append(f"    · exact Or.inl (List.mem_flatten.mpr ⟨remSlice{w:02d}, by simp, hrem⟩)")
        else:
            L.append(f"  rcases mem_take_or_drop {slen} archTail{w} h{w} with hs{w} | hnil")
            L.append(f"  · rcases mem_dropAtSorted_or_pickAtSorted archSlice{w:02d} 0 skipIdx{w:02d} hs{w} with hm3 | hrem")
            L.append(f"    · rw [archSlice{w:02d}_m3_eq] at hm3")
            L.append(f"      exact Or.inr (Kepler.Text.LP.M3.Fleet.W{w:02d}Sound.wave_faces_certified L hm3)")
            L.append(f"    · exact Or.inl (List.mem_flatten.mpr ⟨remSlice{w:02d}, by simp, hrem⟩)")
            L.append(f"  · rw [archTail9_exhausted] at hnil; cases hnil")

    L += [
        "",
        "/-- **Direct M4 Wiring Theorem (`LpArchiveCertifiedR2` modulo 478 remaining graphs)**:",
        "    Supplying tree certificates for ONLY the 478 remaining graphs (462 M2.5 + 16 mixed)",
        "    immediately discharges the FULL 19,715-graph `LpArchiveCertifiedR2` for `lpCoverBridgeR2`! -/",
        "theorem lpArchiveCertifiedR2_of_remaining478",
        "    (hrem : ∀ L ∈ remaining478Faces,",
        "      ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)",
        "        (cg : LpSplitNode → Nat → GraphData → GraphData),",
        "        TreeOKR2 bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t) :",
        "    LpArchiveCertifiedR2 := by",
        "  intro L hL",
        "  rcases tameArchive_mem_remaining478_or_certified L hL with hr | hc",
        "  · exact hrem L hr",
        "  · exact ⟨.terminal ⟨.p3, false, [], [], []⟩, fun _ _ _ => True, fun _ _ g => g, TreeOKR2.terminal hc⟩",
        "",
        "#print axioms allM3Faces_length",
        "#print axioms allM3Faces_certified",
        "#print axioms allM3Faces_treeOKR2",
        "#print axioms remaining478Faces_length",
        "#print axioms tameArchive_mem_remaining478_or_certified",
        "#print axioms lpArchiveCertifiedR2_of_remaining478",
        "",
        f"end {modname}",
    ]
    src = "\n".join(L) + "\n"
    return E.write_lean_file(
        out_path, src, max_lines=2000, require_header=True, forbid_heavy_imports=False
    )


def main() -> None:
    rows = load_fleet_index()
    non_m3 = [int(x) for x in (LANE / "work/non_m3_archive_indices.tsv").read_text().splitlines()[1:]]
    non_m3_set = set(non_m3)
    assert len(non_m3) == 478

    out_dir = LANE / "src/Kepler/Text/LP/M3/Fleet"
    wave_meta = []
    # Partition archive [0, 19715) across the 10 waves so each wave slice [arch_start, arch_end)
    # contains EXACTLY that wave's M3 graphs (plus any non-M3 indices inside that span).
    cur_start = 0
    for w, b_start, b_end in WAVES:
        w_rows = [r for r in rows if b_start <= r["batch_idx"] < b_end]
        assert w_rows
        arch_end = N_ARCHIVE if w == len(WAVES) - 1 else (w_rows[-1]["archive_idx"] + 1)
        rel_skips = [i - cur_start for i in range(cur_start, arch_end) if i in non_m3_set]
        # Verify exact count: (arch_end - cur_start) - len(rel_skips) == len(w_rows)
        assert (arch_end - cur_start) - len(rel_skips) == len(w_rows), (w, cur_start, arch_end, len(rel_skips), len(w_rows))
        wave_meta.append(dict(
            w=w,
            b_start=b_start,
            b_end=b_end,
            n_graphs=len(w_rows),
            arch_start=cur_start,
            arch_end=arch_end,
            rel_skips=rel_skips,
        ))
        emit_wave_sound(
            w, b_start, b_end, len(w_rows), cur_start, arch_end, rel_skips,
            out_dir / f"W{w:02d}Sound.lean",
        )
        cur_start = arch_end

    assert cur_start == N_ARCHIVE
    assert sum(len(wm["rel_skips"]) for wm in wave_meta) == 478
    emit_master(wave_meta, non_m3, out_dir / "M3All19237.lean")
    print(f"Generated 10 wave Sound files + M3All19237.lean (total M3=19237, non-M3=478, archive=19715).")


if __name__ == "__main__":
    main()
