"""Deterministic Lean 4.36+ `module` & 5-pillar post-processor for generated shards.

Transforms raw certificate shards emitted by `codegen/<family>/` generators into
the verified Lean `v4.36.0 + module` 5-pillar layout:
  1. Relocates pre-5-pillar output paths (`lean/Kepler/Text/LP/`,
     `lean/Kepler/Nli/<Family>/`) into their canonical 5-pillar paths while
     never overwriting git-tracked files and removing retired non-manifest shards.
  2. Rewrites `import` statements ONLY (preserving comments, `namespace`,
     `open`, and proof bodies untouched).
  3. Injects Lean `v4.36.0` `module` headers (`module`, `public import`, and
     `@[expose] public section` for Tier 1 / `public section` for Tier 2).
  4. Un-privatizes `private [noncomputable] def/abbrev` declarations so public
     theorems never reference private constants, while keeping large Tier-2
     certificate payloads un-exposed in `.olean.private` and marking small
     downstream-unfolded Tier-2 signature definitions `@[expose]`.

Pure Python stdlib, zero Lean/Lake calls, zero author-local paths.
"""
from __future__ import annotations

import os
import re
import subprocess
from collections import deque
from dataclasses import dataclass
from pathlib import Path

# Pre-5-pillar -> 5-pillar directory prefix remappings for generated cert trees
GENERATED_DIR_PREFIX_MAP: tuple[tuple[str, str], ...] = (
    ("lean/Kepler/Text/LP/", "lean/Kepler/LP/"),
    ("lean/Kepler/Nli/Backport3/", "lean/Kepler/Nli/Certs/Backport3/"),
    ("lean/Kepler/Nli/DihT2/", "lean/Kepler/Nli/Certs/DihT2/"),
    ("lean/Kepler/Nli/Gamma23/", "lean/Kepler/Nli/Certs/Gamma23/"),
    ("lean/Kepler/Nli/Has140/", "lean/Kepler/Nli/Certs/Has140/"),
    ("lean/Kepler/Nli/Kc/", "lean/Kepler/Nli/Certs/Kc/"),
    ("lean/Kepler/Nli/LpCompact/", "lean/Kepler/Nli/Certs/LpCompact/"),
    ("lean/Kepler/Nli/OxCompact/", "lean/Kepler/Nli/Certs/OxCompact/"),
    ("lean/Kepler/Nli/RestCompact/", "lean/Kepler/Nli/Certs/RestCompact/"),
    ("lean/Kepler/Nli/Rqwuddu/", "lean/Kepler/Nli/Certs/Rqwuddu/"),
    ("lean/Kepler/Nli/Slim/", "lean/Kepler/Nli/Certs/Slim/"),
    ("lean/Kepler/Nli/T11Direct/", "lean/Kepler/Nli/Certs/T11Direct/"),
    ("lean/Kepler/Nli/Tier1Diet/", "lean/Kepler/Nli/Certs/Tier1Diet/"),
    ("lean/Kepler/Nli/TskCell3/", "lean/Kepler/Nli/Certs/TskCell3/"),
)

GENERATED_MOD_PREFIX_MAP: tuple[tuple[str, str], ...] = tuple(
    (
        old[len("lean/") : -1].replace("/", ".") + ".",
        new[len("lean/") : -1].replace("/", ".") + ".",
    )
    for old, new in GENERATED_DIR_PREFIX_MAP
)

# Exact tracked-module renames referenced by generated shard imports
EXTRA_EXACT_MOD_MAP: dict[str, str] = {
    "Kepler.Assembly.LpIneqProps": "Kepler.LP.StaticBridge.LpIneqProps",
    "Kepler.Text.PackingAuto21": "Kepler.Text.Packing.PA21.Tsk034Capstone",
}

IMPORT_LINE_RE = re.compile(
    r"^(\s*)((?:(?:public|private)\s+)?(?:meta\s+)?)import(\s+(?:all\s+)?)([A-Za-z0-9_.'«»]+)(.*)$"
)
BLOCK_COMMENT_RE = re.compile(r"/-.*?-/", re.S)
LINE_COMMENT_RE = re.compile(r"--[^\n]*")

PRIVATE_DEF_RE = re.compile(r"^(\s*)private\s+(noncomputable\s+)?(def|abbrev)\s+")
PUBLIC_DEF_RE = re.compile(
    r"^(\s*)(noncomputable\s+)?(def|abbrev)\s+([A-Za-z0-9_']+)(.*?):="
)
DECL_BOUNDARY_RE = re.compile(
    r"^(?:@\[|private |noncomputable |def |abbrev |theorem |lemma |end )"
)

MATHLIB_TOP = frozenset({"Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible"})
EXTERNAL_TOP = MATHLIB_TOP | frozenset({"Init", "Std", "Lean", "Cli"})


def remap_rel_path(rel_posix: str) -> str:
    """Map a repo-relative pre-5-pillar shard path to its canonical 5-pillar path."""
    for old_pref, new_pref in GENERATED_DIR_PREFIX_MAP:
        if rel_posix.startswith(old_pref):
            return new_pref + rel_posix[len(old_pref) :]
    return rel_posix


def rewrite_module_name(mod: str) -> str:
    if mod in EXTRA_EXACT_MOD_MAP:
        return EXTRA_EXACT_MOD_MAP[mod]
    for old_pref, new_pref in GENERATED_MOD_PREFIX_MAP:
        if mod.startswith(old_pref):
            return new_pref + mod[len(old_pref) :]
    return mod


def rewrite_lean_imports(text: str) -> str:
    """Rewrite import lines to 5-pillar module paths without touching comments or proof bodies."""
    out_lines: list[str] = []
    block_depth = 0
    for line in text.splitlines(keepends=True):
        if block_depth == 0:
            m = IMPORT_LINE_RE.match(line)
            if m:
                indent, mods, sp, target, rest = m.groups()
                new_target = rewrite_module_name(target)
                if new_target != target:
                    nl = "\n" if line.endswith("\n") else ""
                    out_lines.append(f"{indent}{mods}import{sp}{new_target}{rest}{nl}")
                    continue
        i, n = 0, len(line)
        while i < n - 1:
            if block_depth == 0 and line[i : i + 2] == "--":
                break
            if line[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif block_depth > 0 and line[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                i += 1
        out_lines.append(line)
    return "".join(out_lines)


def parse_imports_from_text(text: str) -> list[str]:
    """Extract leading Lean 4 imports from source text (handles comments and `module` syntax)."""
    imports: list[str] = []
    block_depth = 0
    for line in text.splitlines():
        s = line.strip()
        if block_depth > 0 or "/-" in s:
            i, n = 0, len(line)
            clean: list[str] = []
            while i < n:
                ch = line[i]
                nxt = line[i + 1] if i + 1 < n else ""
                if block_depth > 0:
                    if ch == "/" and nxt == "-":
                        block_depth += 1
                        i += 2
                    elif ch == "-" and nxt == "/":
                        block_depth -= 1
                        i += 2
                    else:
                        i += 1
                else:
                    if ch == "/" and nxt == "-":
                        block_depth = 1
                        i += 2
                    elif ch == "-" and nxt == "-":
                        break
                    else:
                        clean.append(ch)
                        i += 1
            s = "".join(clean).strip()
        elif s.startswith("--"):
            continue
        elif "--" in s:
            s = s.split("--", 1)[0].strip()
        if not s or s in ("prelude", "module"):
            continue
        m = IMPORT_LINE_RE.match(s)
        if m:
            imports.append(m.group(4))
            continue
        break
    return imports


def _find_header_span(lines: list[str]) -> tuple[bool, int | None, int | None]:
    """Return `(already_module, first_import_idx, last_import_idx)`."""
    block_depth = 0
    first_imp: int | None = None
    last_imp: int | None = None
    for idx, line in enumerate(lines):
        s = line.strip()
        if block_depth > 0 or "/-" in s:
            i, n = 0, len(line)
            clean: list[str] = []
            while i < n:
                ch = line[i]
                nxt = line[i + 1] if i + 1 < n else ""
                if block_depth > 0:
                    if ch == "/" and nxt == "-":
                        block_depth += 1
                        i += 2
                    elif ch == "-" and nxt == "/":
                        block_depth -= 1
                        i += 2
                    else:
                        i += 1
                else:
                    if ch == "/" and nxt == "-":
                        block_depth = 1
                        i += 2
                    elif ch == "-" and nxt == "-":
                        break
                    else:
                        clean.append(ch)
                        i += 1
            s = "".join(clean).strip()
        elif s.startswith("--"):
            continue
        elif "--" in s:
            s = s.split("--", 1)[0].strip()
        if not s:
            continue
        if s == "module" or s.startswith("module "):
            return True, None, None
        if s == "prelude":
            continue
        if IMPORT_LINE_RE.match(s):
            if first_imp is None:
                first_imp = idx
            last_imp = idx
            continue
        break
    return False, first_imp, last_imp


def should_expose_tier2_def(rel_posix: str, ty: str, char_len: int) -> bool:
    """Return True iff a raw-public `def`/`abbrev` in a Tier-2 leaf shard needs `@[expose]`.

    Large tree payloads stay un-exposed (so their multi-MB ASTs remain solely in
    `.olean.private`), while small signature definitions (`CBox6`, `seeds_*`,
    `StripParams`, aggregator `abbrev`s, small 2D cover trees) are exposed so
    downstream `Chain`/`Close` proofs unfold cleanly.
    """
    if ty == "BiefTree":
        return False
    if ty == "RestTree" and (re.search(r"_S\d+\.lean$", rel_posix) or "/TskCell3/" in rel_posix):
        return False
    if ty == "LpTreeL2Plus" and (
        "/LpCompact/" in rel_posix
        or "/L2Omk/" in rel_posix
        or rel_posix.endswith(("IxpotpaFlat56Cert.lean", "IyouSharpV2Cert.lean"))
    ):
        return False
    if ty == "MatanTree" and "/W64b5b/" in rel_posix:
        return False
    if ty in ("Tree2D", "CompactTree") and char_len > 2000:
        return False
    return True


def transform_shard(raw_text: str, *, rel_posix: str, is_tier1: bool) -> str:
    """Transform a raw v4.32.2 generated shard into its exact v4.36.0 + module + 5-pillar bytes."""
    text = rewrite_lean_imports(raw_text)
    lines = text.splitlines(keepends=True)
    already_mod, first_imp, last_imp = _find_header_span(lines)
    if already_mod:
        return text

    out: list[str] = []
    if first_imp is None:
        insert_at = 0
        block_depth = 0
        for idx, line in enumerate(lines):
            s = line.strip()
            if block_depth > 0 or "/-" in s:
                i, n = 0, len(line)
                while i < n - 1:
                    if block_depth == 0 and line[i : i + 2] == "--":
                        break
                    if line[i : i + 2] == "/-":
                        block_depth += 1
                        i += 2
                    elif block_depth > 0 and line[i : i + 2] == "-/":
                        block_depth -= 1
                        i += 2
                    else:
                        i += 1
                insert_at = idx + 1
                continue
            if not s or s.startswith("--"):
                insert_at = idx + 1
                continue
            break
        section_hdr = "@[expose] public section\n\n" if is_tier1 else "public section\n\n"
        out.extend(lines[:insert_at])
        out.append("module\n\n")
        out.append(section_hdr)
        body_lines = lines[insert_at:]
    else:
        assert last_imp is not None
        out.extend(lines[:first_imp])
        out.append("module\n\n")
        for idx in range(first_imp, last_imp + 1):
            line = lines[idx]
            m = IMPORT_LINE_RE.match(line)
            if m:
                indent, mods, sp, target, rest = m.groups()
                nl = "\n" if line.endswith("\n") else ""
                if mods.strip():
                    out.append(line)
                elif target == "Lean" or target.startswith("Lean."):
                    out.append(f"{indent}public meta import{sp}{target}{rest}{nl}")
                else:
                    out.append(f"{indent}public import{sp}{target}{rest}{nl}")
            else:
                out.append(line)
        section_hdr = "@[expose] public section" if is_tier1 else "public section"
        out.append(f"\n{section_hdr}\n")
        body_lines = lines[last_imp + 1 :]

    # Body pass: un-privatize every `private [noncomputable] (def|abbrev)`,
    # and in Tier-2 shards add `@[expose]` to non-payload raw-public defs.
    stripped_lines = [ln.rstrip("\r\n") for ln in body_lines]
    n_body = len(body_lines)
    for i, line in enumerate(body_lines):
        pm = PRIVATE_DEF_RE.match(line)
        if pm:
            indent, noncomp, kw = pm.groups()
            out.append(f"{indent}{noncomp or ''}{kw} {line[pm.end():]}")
            continue
        if "@[expose]" not in line:
            dm = PUBLIC_DEF_RE.match(line)
            if dm:
                indent = dm.group(1)
                sig = dm.group(5).strip()
                ty = sig.lstrip(":").strip().split()[0] if sig.startswith(":") else "OTHER"
                if not is_tier1:
                    j = i + 1
                    while j < n_body and stripped_lines[j].strip() and not DECL_BOUNDARY_RE.match(stripped_lines[j]):
                        j += 1
                    char_len = sum(len(stripped_lines[k]) for k in range(i, j))
                    if should_expose_tier2_def(rel_posix, ty, char_len):
                        out.append(f"{indent}@[expose] {line[len(indent):]}")
                        continue
                elif "/RestCompact/Shards/" in rel_posix and re.search(r"_S\d+\.lean$", rel_posix) and ty == "CBox6":
                    out.append(f"{indent}@[expose] {line[len(indent):]}")
                    continue
        out.append(line)

    return "".join(out)


def _is_explicit_tier1_shard(rel_posix: str) -> bool:
    """Shards promoted to `@[expose] public section` for downstream kernel unfolding."""
    if rel_posix.endswith(("IxpotpaFlat56Core.lean", "IyouSharpV2Core.lean")):
        return True
    if "/LpCompact/W2/Cert_nliLp_7931207804_" in rel_posix or "/LpCompact/W2/Cert_nliLp_8248508703_" in rel_posix:
        return True
    return False


@dataclass
class TrackedContext:
    tracked_rels: frozenset[str]
    tracked_mods: dict[str, list[str]]
    tracked_decide: frozenset[str]
    tracked_mathlib_direct: frozenset[str]


# Tracked Tier1Diet assembly/core files also listed in manifest_tier1_diet.sha256
# (protected from overwrite even in `.git`-less source tarball checkouts).
TRACKED_IN_MANIFEST_RELS: frozenset[str] = frozenset({
    "lean/Kepler/Nli/Certs/Tier1Diet/BernPolyHelpersCore.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/BernPolyHelpersSound.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/BiefRoot.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/IntervalClose.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/IntervalOmkClose.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/IntervalPolyClose.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/IntervalPolyCore.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/IntervalTrans1D2DClose.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/IntervalTrans1D2DCore.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/LpDisjExtCore.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/LpDisjExtSound.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/LpPolyClose.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/LpPolyCore.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/LpTaumClose.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/LpWhalesClose.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/T11PolyClose.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/T11PolyCore.lean",
    "lean/Kepler/Nli/Certs/Tier1Diet/T11TaumClose.lean",
})


def build_tracked_context(repo: Path, manifest_all_rels: set[str] | None = None) -> TrackedContext:
    """Scan tracked `lean/Kepler/**/*.lean` files once for Tier-1/Tier-2 classification."""
    tracked: set[str] = set()
    if (repo / ".git").exists():
        try:
            out = subprocess.check_output(["git", "-C", str(repo), "ls-files"], text=True)
            tracked = {ln for ln in out.splitlines() if ln}
        except Exception:
            tracked = set()

    if not tracked:
        # Clean-clone tarball without `.git/`: every existing `.lean` file not in active
        # generated manifests (plus tracked files listed in manifests) is treated as tracked.
        man = (manifest_all_rels or set()) - TRACKED_IN_MANIFEST_RELS
        for p in (repo / "lean" / "Kepler").rglob("*.lean"):
            rel = p.relative_to(repo).as_posix()
            if rel not in man:
                tracked.add(rel)

    tracked_mods: dict[str, list[str]] = {}
    tracked_decide: set[str] = set()
    tracked_mathlib_direct: set[str] = set()

    for rel in sorted(tracked):
        if not (rel.startswith("lean/Kepler/") and rel.endswith(".lean")):
            continue
        p = repo / rel
        if not p.is_file():
            continue
        mod = rel[len("lean/") : -5].replace("/", ".")
        raw = p.read_text(encoding="utf-8", errors="replace")
        imps = parse_imports_from_text(raw)
        tracked_mods[mod] = imps
        if any(i.split(".")[0] in MATHLIB_TOP for i in imps):
            tracked_mathlib_direct.add(mod)
        # Exclude out-of-cone negative-control test files, CloseW0C2, CloseW3, and CloseW3Cos
        # (whose local `decide +kernel` checks box bounds without unfolding shard payloads)
        # from decide-ancestor propagation.
        if (
            "NegCtl" not in mod
            and "NegControl" not in mod
            and mod
            not in (
                "Kepler.Nli.Certs.RestCompact.CloseW0C2",
                "Kepler.Nli.Certs.RestCompact.CloseW3",
                "Kepler.Nli.Certs.LpCompact.W3.CloseW3Cos",
            )
        ):
            clean = LINE_COMMENT_RE.sub("", BLOCK_COMMENT_RE.sub("", raw))
            if "decide +kernel" in clean:
                tracked_decide.add(mod)

    return TrackedContext(
        tracked_rels=frozenset(tracked),
        tracked_mods=tracked_mods,
        tracked_decide=frozenset(tracked_decide),
        tracked_mathlib_direct=frozenset(tracked_mathlib_direct),
    )


def classify_family_tiers(
    family_rewritten: dict[str, str],
    ctx: TrackedContext,
) -> dict[str, bool]:
    """Return `{rel_posix: is_tier1}` for all generated shards in a family."""
    fam_mods: dict[str, list[str]] = {}
    fam_decide: set[str] = set()
    fam_mathlib_direct: set[str] = set()

    for rel, txt in family_rewritten.items():
        mod = rel[len("lean/") : -5].replace("/", ".")
        imps = parse_imports_from_text(txt)
        fam_mods[mod] = imps
        if any(i.split(".")[0] in MATHLIB_TOP for i in imps):
            fam_mathlib_direct.add(mod)
        clean = LINE_COMMENT_RE.sub("", BLOCK_COMMENT_RE.sub("", txt))
        if "decide +kernel" in clean:
            fam_decide.add(mod)

    all_mods = {**ctx.tracked_mods, **fam_mods}

    ancestors_of_decide: set[str] = set()
    dq: deque[str] = deque(ctx.tracked_decide | fam_decide)
    while dq:
        u = dq.popleft()
        for imp in all_mods.get(u, []):
            if imp in all_mods and imp not in ancestors_of_decide:
                ancestors_of_decide.add(imp)
                dq.append(imp)

    has_mathlib: dict[str, bool] = {}

    def uses_mathlib(m: str) -> bool:
        if m in has_mathlib:
            return has_mathlib[m]
        has_mathlib[m] = False
        if m in ctx.tracked_mathlib_direct or m in fam_mathlib_direct:
            has_mathlib[m] = True
            return True
        for imp in all_mods.get(m, []):
            if imp in all_mods and uses_mathlib(imp):
                has_mathlib[m] = True
                return True
        return False

    tiers: dict[str, bool] = {}
    for rel in family_rewritten:
        mod = rel[len("lean/") : -5].replace("/", ".")
        tiers[rel] = (
            (mod in ancestors_of_decide)
            or uses_mathlib(mod)
            or _is_explicit_tier1_shard(rel)
        )
    return tiers


def snapshot_lean_tree(repo: Path) -> dict[str, tuple[int, int]]:
    """Snapshot `(mtime_ns, size)` of all `.lean` files under `lean/Kepler/`."""
    snap: dict[str, tuple[int, int]] = {}
    root = repo / "lean" / "Kepler"
    if not root.is_dir():
        return snap
    for dp, _, fns in os.walk(root):
        for fn in fns:
            if not fn.endswith(".lean"):
                continue
            p = Path(dp) / fn
            st = p.stat()
            snap[p.relative_to(repo).as_posix()] = (st.st_mtime_ns, st.st_size)
    return snap


def postprocess_family_outputs(
    repo: Path,
    before_snap: dict[str, tuple[int, int]],
    expected_rels: set[str],
    ctx: TrackedContext,
) -> int:
    """Relocate, import-rewrite, and inject `v4.36.0 + module` headers for one family.

    - Discovers every `.lean` file written/modified under `lean/Kepler/` since `before_snap`
      (plus any file already at an `expected_rels` path that lacks a `module` header).
    - Relocates pre-5-pillar paths to canonical 5-pillar paths without ever overwriting
      git-tracked files.
    - Removes retired/non-manifest `.lean` shards newly emitted by legacy raw emitters
      and prunes empty pre-5-pillar directories.
    - Returns the count of transformed shards written.
    """
    after_snap = snapshot_lean_tree(repo)
    touched_rels: set[str] = set()
    for rel, meta in after_snap.items():
        if before_snap.get(rel) != meta:
            touched_rels.add(rel)

    # Map canonical 5-pillar destination -> source path on disk
    dest_to_src: dict[str, Path] = {}
    extra_to_remove: list[Path] = []

    for rel in sorted(touched_rels):
        src = repo / rel
        if not src.is_file():
            continue
        dst_rel = remap_rel_path(rel)
        if dst_rel in ctx.tracked_rels:
            # Never overwrite tracked files; if emitted to an old pre-5-pillar path, remove the stray copy.
            if rel != dst_rel:
                extra_to_remove.append(src)
            continue
        if dst_rel not in expected_rels:
            # Retired shard not in this family's active manifest (e.g. replaced by FermatPoly/FhbM0).
            if rel not in before_snap:
                extra_to_remove.append(src)
            continue
        dest_to_src[dst_rel] = src

    # Also catch any expected non-tracked shard that had identical size/mtime_ns (fast rewrite)
    for dst_rel in sorted(expected_rels):
        if dst_rel in ctx.tracked_rels or dst_rel in dest_to_src:
            continue
        p = repo / dst_rel
        if p.is_file():
            head = p.read_text(encoding="utf-8", errors="replace")[:400]
            if "\nmodule\n" not in ("\n" + head):
                dest_to_src[dst_rel] = p

    raw_texts: dict[str, str] = {}
    rewritten_texts: dict[str, str] = {}
    for dst_rel, src in dest_to_src.items():
        raw = src.read_text(encoding="utf-8")
        raw_texts[dst_rel] = raw
        rewritten_texts[dst_rel] = rewrite_lean_imports(raw)

    tiers = classify_family_tiers(rewritten_texts, ctx)

    written = 0
    for dst_rel, raw in raw_texts.items():
        src = dest_to_src[dst_rel]
        final_text = transform_shard(raw, rel_posix=dst_rel, is_tier1=tiers[dst_rel])
        dst = repo / dst_rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        tmp = dst.with_suffix(dst.suffix + f".tmp.{os.getpid()}")
        tmp.write_bytes(final_text.encode("utf-8"))
        tmp.replace(dst)
        if src.resolve() != dst.resolve() and src.exists():
            src.unlink()
        written += 1

    for p in extra_to_remove:
        if p.exists():
            p.unlink()

    # Prune empty pre-5-pillar directories left behind under lean/Kepler/
    for old_pref, _ in GENERATED_DIR_PREFIX_MAP:
        old_dir = repo / old_pref.rstrip("/")
        if not old_dir.is_dir():
            continue
        for dp, _, _ in os.walk(old_dir, topdown=False):
            d = Path(dp)
            try:
                if not any(d.iterdir()):
                    d.rmdir()
            except OSError:
                pass

    return written
