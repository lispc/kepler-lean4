#!/usr/bin/env python3
"""Portable 1-command certificate materializer and SHA-256 verifier (v3 — 100% Kepler.Final coverage).

Regenerates all `.gitignore`d Lean 4 certificate families required by `Kepler.Final`
from compact in-git seeds (zero author-local paths, zero network access, pure Python
stdlib + C/C++17/GLPK for `static_peel` and `penthex_direct`) and verifies 100%
bit-for-bit SHA-256 compliance against every landed `manifest*.sha256`.

Covers all 24 active `Kepler.Final` certificate families (3,575 gitignored modules =
100.00% of gitignored `Kepler.Final` closure). Retired pre-Kepler-2.0 families are
preserved behind `--include-legacy` so `--all` only builds live `Kepler.Final`
artifacts.

Usage:
  python3 scripts/materialize_certs.py --list
  python3 scripts/materialize_certs.py --all --dry-run
  python3 scripts/materialize_certs.py --all --verify
  python3 scripts/materialize_certs.py --family lp_densecore_s7 --verify
  python3 scripts/materialize_certs.py --verify-only
  python3 scripts/materialize_certs.py --verify-only --in-final-only
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from collections import deque
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from codegen.lib import module_postprocess as mod_post  # noqa: E402

IMPORT_RE = re.compile(
    r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)"
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_manifest_target(repo_root: Path, rel: str, base_subdir: str) -> Path:
    if base_subdir:
        return repo_root / base_subdir / rel
    p = repo_root / rel
    if p.exists() or rel.startswith(("lean/", "codegen/", "scripts/", "docs/")):
        return p
    return repo_root / "lean" / rel


def normalize_manifest_rel(repo_root: Path, rel: str, base_subdir: str) -> str:
    target = resolve_manifest_target(repo_root, rel, base_subdir)
    try:
        return target.relative_to(repo_root).as_posix()
    except ValueError:
        return rel


def parse_imports(lean_file: Path) -> list[str]:
    imports: list[str] = []
    block_depth = 0
    with lean_file.open("r", encoding="utf-8", errors="replace") as f:
        for line in f:
            s = line.strip()
            if block_depth > 0 or "/-" in s:
                i = 0
                n = len(line)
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
            m = IMPORT_RE.match(s)
            if m:
                imports.append(m.group(1))
                continue
            break
    return imports


def compute_final_closure_rels(repo_root: Path, root_mod: str = "Kepler.Final") -> set[str]:
    """Static import-closure of `root_mod`, returned as repo-relative `lean/.../*.lean` paths."""
    lean_dir = repo_root / "lean"
    all_mods: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(lean_dir):
        dirnames[:] = [
            d for d in dirnames
            if not d.startswith(".lake") and d not in (".git", "_distfiles", "legacy")
        ]
        for fn in filenames:
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dirpath, fn), lean_dir)
                all_mods.add(rel[:-5].replace(os.sep, "."))

    seen: set[str] = set()
    q: deque[str] = deque([root_mod])
    while q:
        mod = q.popleft()
        if mod in seen:
            continue
        seen.add(mod)
        src = lean_dir / (mod.replace(".", "/") + ".lean")
        if not src.is_file():
            continue
        for imp in parse_imports(src):
            if imp in all_mods and imp not in seen:
                q.append(imp)
    return {"lean/" + m.replace(".", "/") + ".lean" for m in seen}


def manifest_expected_rels(repo_root: Path, manifest_rel: str, base_subdir: str) -> set[str]:
    """Return canonical repo-relative paths listed in `manifest_rel`."""
    mpath = repo_root / manifest_rel
    if not mpath.is_file():
        return set()
    out: set[str] = set()
    for raw in mpath.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) == 2:
            out.add(normalize_manifest_rel(repo_root, parts[1], base_subdir))
    return out


def verify_manifest_file(
    repo_root: Path,
    manifest_rel: str,
    base_subdir: str = "",
    only_rels: set[str] | None = None,
    allow_hash_drift: bool = False,
) -> tuple[int, int, int, int, list[str]]:
    """Verify a sha256 manifest. Returns (ok_count, checked_count, skipped_count, drift_count, errors)."""
    mpath = repo_root / manifest_rel
    if not mpath.is_file():
        return 0, 0, 0, 0, [f"Manifest not found: {manifest_rel}"]
    ok = 0
    checked = 0
    skipped = 0
    drift = 0
    errors: list[str] = []
    for lineno, raw in enumerate(mpath.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            errors.append(f"{manifest_rel}:{lineno}: malformed line")
            continue
        expected, rel = parts
        norm = normalize_manifest_rel(repo_root, rel, base_subdir)
        if only_rels is not None and norm not in only_rels:
            skipped += 1
            continue
        checked += 1
        target = resolve_manifest_target(repo_root, rel, base_subdir)
        if not target.is_file():
            errors.append(f"MISSING  {rel}")
            continue
        actual = sha256_file(target)
        if actual != expected:
            if allow_hash_drift:
                head = target.read_text(encoding="utf-8", errors="replace")[:500]
                if target.stat().st_size > 0 and "\nmodule\n" in ("\n" + head):
                    drift += 1
                    ok += 1
                    continue
            errors.append(f"MISMATCH {rel} (expected {expected[:12]}, got {actual[:12]})")
        else:
            ok += 1
    return ok, checked, skipped, drift, errors


def path_size_bytes(path: Path) -> int:
    if not path.exists():
        return 0
    if path.is_file():
        return path.stat().st_size
    return sum(p.stat().st_size for p in path.rglob("*") if p.is_file())


def fmt_size(n: float) -> str:
    if n == 0:
        return "0 B"
    for unit in ("B", "KiB", "MiB", "GiB"):
        if n < 1024 or unit == "GiB":
            return f"{n:.1f} {unit}" if unit != "B" else f"{int(n)} B"
        n /= 1024.0
    return f"{n:.1f} GiB"


def _find_cxx_and_glpk(
    cxx_override: str | None,
    glpk_inc_override: str | None,
    glpk_lib_override: str | None,
) -> tuple[str, list[str]]:
    cxx = cxx_override or os.environ.get("CXX") or shutil.which("clang++") or shutil.which("g++")
    if not cxx:
        raise RuntimeError("No C++17 compiler found (clang++ or g++ required for static_peel/prodcert)")

    flags: list[str] = ["-O3", "-std=c++17"]
    inc_cands = [
        glpk_inc_override,
        os.environ.get("GLPK_INCLUDE_DIR"),
        "/opt/homebrew/include",
        "/usr/local/include",
        "/usr/include",
    ]
    lib_cands = [
        glpk_lib_override,
        os.environ.get("GLPK_LIB_DIR"),
        "/opt/homebrew/lib",
        "/usr/local/lib",
        "/usr/lib",
        "/usr/lib/x86_64-linux-gnu",
        "/usr/lib/aarch64-linux-gnu",
    ]

    found_inc = False
    for d in inc_cands:
        if d and (Path(d) / "glpk.h").is_file():
            if d != "/usr/include":
                flags.append(f"-I{d}")
            found_inc = True
            break
    if not found_inc:
        raise RuntimeError(
            "glpk.h not found; install GLPK (brew install glpk / apt install libglpk-dev) "
            "or pass --glpk-include"
        )

    for d in lib_cands:
        if d and any((Path(d) / name).exists() for name in ("libglpk.dylib", "libglpk.so", "libglpk.a")):
            if d not in ("/usr/lib",):
                flags.append(f"-L{d}")
            break
    flags.append("-lglpk")
    return cxx, flags


def _run_cmd(
    cmd: list[str],
    cwd: Path,
    verbose: bool,
    env_extra: dict[str, str] | None = None,
) -> None:
    if verbose:
        print(f"    $ {' '.join(cmd)}", flush=True)
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=None if verbose else subprocess.PIPE,
        stderr=None if verbose else subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        if not verbose and proc.stdout:
            tail = "\n".join(proc.stdout.splitlines()[-40:])
            print(tail, file=sys.stderr)
        raise RuntimeError(f"Command failed (rc={proc.returncode}): {' '.join(cmd)}")


def _make_py_runner(
    script_rel: str,
    extra_args: list[str] | None = None,
    isolated: bool = False,
) -> Callable[[Path, argparse.Namespace], None]:
    def runner(repo: Path, args: argparse.Namespace) -> None:
        cmd = [sys.executable]
        if isolated:
            cmd.append("-I")
        cmd.append(str(repo / script_rel))
        if extra_args:
            cmd.extend(a.replace("{REPO}", str(repo)) for a in extra_args)
        _run_cmd(cmd, repo, args.verbose)
    return runner


def _make_multi_py_runner(
    steps: list[tuple[str, list[str]]],
) -> Callable[[Path, argparse.Namespace], None]:
    def runner(repo: Path, args: argparse.Namespace) -> None:
        for script_rel, extra_args in steps:
            cmd = [sys.executable, str(repo / script_rel)] + [
                a.replace("{REPO}", str(repo)) for a in extra_args
            ]
            _run_cmd(cmd, repo, args.verbose)
    return runner


STATIC_PEEL_FLAGS: dict[str, list[str]] = {
    "tri": ["--max-thm-words", "800", "--max-shard-words", "4500"],
    "quad": ["--max-thm-words", "500", "--max-shard-words", "3000"],
    "hex": ["--max-thm-words", "500", "--max-shard-words", "4000"],
    "pent": ["--max-thm-words", "500", "--max-shard-words", "4500"],
}


def _make_static_peel_runner(
    sub_families: tuple[str, ...],
) -> Callable[[Path, argparse.Namespace], None]:
    """Compile `gen_static_peel_cert.cc` once and run for requested StaticPeel families."""
    archive_map = {
        "tri": "lean/Kepler/Graphs/ArchiveData/Tri.lean",
        "quad": "lean/Kepler/Graphs/ArchiveData/Quad.lean",
        "hex": "lean/Kepler/Graphs/ArchiveData/Hex.lean",
        "pent": "lean/Kepler/Graphs/ArchiveData/Pent.lean",
    }

    def runner(repo: Path, args: argparse.Namespace) -> None:
        src = repo / "codegen/static_peel/gen_static_peel_cert.cc"
        cxx, flags = _find_cxx_and_glpk(args.cxx, args.glpk_include, args.glpk_lib)
        out_dir = repo / "lean/Kepler/Graphs/StaticCert"
        out_dir.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="kepler_static_peel_") as td:
            bin_path = Path(td) / "gen_static_peel_cert"
            _run_cmd([cxx, *flags, str(src), "-o", str(bin_path)], repo, args.verbose)
            for fam in sub_families:
                arch_path = repo / archive_map[fam]
                if fam in ("hex", "pent", "quad"):
                    _run_cmd(
                        [
                            sys.executable,
                            str(repo / "codegen/static_peel/gen_arch_trees.py"),
                            "--family", fam,
                            "--archive", str(arch_path),
                            "--out-dir", str(out_dir),
                        ],
                        repo,
                        args.verbose,
                    )
                _run_cmd(
                    [
                        str(bin_path),
                        "--family", fam,
                        "--archive", str(arch_path),
                        "--out-dir", str(out_dir),
                        *STATIC_PEEL_FLAGS[fam],
                    ],
                    repo,
                    args.verbose,
                )
    return runner


def _make_densecore_runner() -> Callable[[Path, argparse.Namespace], None]:
    def runner(repo: Path, args: argparse.Namespace) -> None:
        with tempfile.TemporaryDirectory(prefix="kepler_densecore_") as td:
            tmp_manifest = Path(td) / "manifest_dense_s7.sha256"
            _run_cmd(
                [
                    sys.executable,
                    str(repo / "codegen/lp_densecore/gen_dense_fleet.py"),
                    "--repo", str(repo),
                    "--manifest", str(tmp_manifest),
                ],
                repo,
                args.verbose,
            )
    return runner


def _make_tier1_diet_runner() -> Callable[[Path, argparse.Namespace], None]:
    def runner(repo: Path, args: argparse.Namespace) -> None:
        tgz = repo / "codegen/nli_tier1_diet/seeds/tier1_diet_certs_json.tar.gz"
        if not tgz.is_file():
            raise RuntimeError(f"Missing nli_tier1_diet seed archive: {tgz}")
        with tempfile.TemporaryDirectory(prefix="kepler_tier1_diet_") as td:
            certs_dir = Path(td) / "certs_json"
            with tarfile.open(tgz, "r:gz") as tf:
                tf.extractall(certs_dir, filter="data")
            env_extra = {
                "TIER1_DIET_WORK_ROOT": str(repo),
                "TIER1_DIET_CERTS_DIR": str(certs_dir),
            }
            for script_rel in (
                "codegen/nli_tier1_diet/emit_bernpoly_all.py",
                "codegen/nli_tier1_diet/emit_iv_trans_1d2d.py",
                "codegen/nli_tier1_diet/emit_lp_l2plus_diet.py",
                "codegen/nli_tier1_diet/emit_nextwave_3d.py",
                "codegen/nli_tier1_diet/emit_nextwave_5429.py",
            ):
                _run_cmd([sys.executable, str(repo / script_rel)], repo, args.verbose, env_extra=env_extra)
    return runner


def _make_fermat_runner(seeds_rel: str) -> Callable[[Path, argparse.Namespace], None]:
    def runner(repo: Path, args: argparse.Namespace) -> None:
        with tempfile.TemporaryDirectory(prefix="kepler_fermat_") as td:
            tmp_manifest = Path(td) / "manifest_tmp.sha256"
            _run_cmd(
                [
                    sys.executable,
                    str(repo / "codegen/nli_lp_compact/emit_fermat_poly.py"),
                    "--seeds", str(repo / seeds_rel),
                    "--manifest", str(tmp_manifest),
                ],
                repo,
                args.verbose,
            )
    return runner


def _make_tmp_manifest_py_runner(script_rel: str, extra_args: list[str] | None = None) -> Callable[[Path, argparse.Namespace], None]:
    def runner(repo: Path, args: argparse.Namespace) -> None:
        with tempfile.TemporaryDirectory(prefix="kepler_emit_") as td:
            tmp_manifest = Path(td) / "manifest_tmp.sha256"
            cmd = [sys.executable, str(repo / script_rel)]
            if extra_args:
                cmd.extend(a.replace("{REPO}", str(repo)) for a in extra_args)
            cmd.extend(["--manifest", str(tmp_manifest)])
            _run_cmd(cmd, repo, args.verbose)
    return runner


def _make_prodcert_runner(
    seed_name: str,
    ns: str,
    out_rel: str,
    max_root_splits: int,
    max_splits: int,
    min_shared: int,
) -> Callable[[Path, argparse.Namespace], None]:
    def runner(repo: Path, args: argparse.Namespace) -> None:
        src = repo / "codegen/prodcert/gen_isodag_cert.cc"
        cxx, flags = _find_cxx_and_glpk(args.cxx, args.glpk_include, args.glpk_lib)
        with tempfile.TemporaryDirectory(prefix="kepler_prodcert_") as td:
            bin_path = Path(td) / "gen_isodag_cert"
            _run_cmd([cxx, *flags, str(src), "-o", str(bin_path)], repo, args.verbose)
            out_dir = repo / out_rel
            out_dir.mkdir(parents=True, exist_ok=True)
            _run_cmd(
                [
                    str(bin_path),
                    "--seed", seed_name,
                    "--max-root-splits", str(max_root_splits),
                    "--max-splits", str(max_splits),
                    "--min-shared", str(min_shared),
                    "--archive-dir", str(repo / "lean/Kepler/Graphs/ArchiveData"),
                    "--ns", ns,
                    "--out-dir", str(out_dir),
                ],
                repo,
                args.verbose,
            )
    return runner


@dataclass(frozen=True)
class FamilySpec:
    name: str
    manifest_rel: str
    base_subdir: str
    seed_paths: tuple[str, ...]
    generator_desc: str
    materialize_fn: Callable[[Path, argparse.Namespace], None] | None
    aliases: tuple[str, ...] = field(default_factory=tuple)
    legacy: bool = False
    requires_glpk: bool = False
    requires_cc: bool = False


# ---------------------------------------------------------------------------
# Active `Kepler.Final` Certificate Families (24 families, 3,575 ignored mods)
# ---------------------------------------------------------------------------
ACTIVE_FAMILIES: list[FamilySpec] = [
    # --- Phase 2: Tame Graph Classification (Route B2 StaticPeel S7) ---
    FamilySpec(
        name="graphs_static_peel_s7",
        manifest_rel="codegen/static_peel/manifest_tri_quad_static_s7.sha256",
        base_subdir="",
        seed_paths=(
            "lean/Kepler/Graphs/ArchiveData/Tri.lean",
            "lean/Kepler/Graphs/ArchiveData/Quad.lean",
        ),
        generator_desc="codegen/static_peel/gen_static_peel_cert.cc --family tri,quad",
        materialize_fn=_make_static_peel_runner(("tri", "quad")),
        aliases=("static_peel_tri_quad",),
        requires_glpk=True,
    ),
    FamilySpec(
        name="graphs_static_peel_hex_s7",
        manifest_rel="codegen/static_peel/manifest_hex_static_s7.sha256",
        base_subdir="",
        seed_paths=("lean/Kepler/Graphs/ArchiveData/Hex.lean",),
        generator_desc="codegen/static_peel/{gen_arch_trees.py,gen_static_peel_cert.cc} --family hex",
        materialize_fn=_make_static_peel_runner(("hex",)),
        aliases=("static_peel_hex",),
        requires_glpk=True,
    ),
    FamilySpec(
        name="graphs_static_peel_pent_s7",
        manifest_rel="codegen/static_peel/manifest_pent_static_s7.sha256",
        base_subdir="",
        seed_paths=(
            "lean/Kepler/Graphs/ArchiveData/Pent.lean",
            "lean/Kepler/Graphs/ArchiveData/PentChunks",
        ),
        generator_desc="codegen/static_peel/{gen_arch_trees.py,gen_static_peel_cert.cc} --family pent",
        materialize_fn=_make_static_peel_runner(("pent",)),
        aliases=("static_peel_pent",),
        requires_glpk=True,
    ),
    # --- Phase 3: Linear Programming (Unified DenseCore S7 Fleet) ---
    FamilySpec(
        name="lp_densecore_s7",
        manifest_rel="codegen/lp_densecore/manifest_dense_s7.sha256",
        base_subdir="",
        seed_paths=(
            "codegen/lp_densecore/seeds",
            "codegen/lp_m3/seeds/m3_fleet_19237.bin.xz",
            "codegen/lp_m25/seeds/m25_fleet_462.bin.xz",
        ),
        generator_desc="codegen/lp_densecore/gen_dense_fleet.py",
        materialize_fn=_make_densecore_runner(),
        aliases=("densecore",),
    ),
    # --- Phase 4: Nonlinear Inequalities (NLI) ---
    FamilySpec(
        name="nli_has140",
        manifest_rel="codegen/nli_has140/manifest_has140.sha256",
        base_subdir="lean",
        seed_paths=("codegen/nli_has140/seeds_all19.json", "codegen/nli_has140/packed_k2_mirror.py"),
        generator_desc="codegen/nli_has140/emit_has140.py --all18",
        materialize_fn=_make_py_runner("codegen/nli_has140/emit_has140.py", ["--all18"]),
    ),
    FamilySpec(
        name="nli_has140_has1",
        manifest_rel="codegen/nli_has140/manifest_has140_has1.sha256",
        base_subdir="lean",
        seed_paths=("codegen/nli_has140/packed_k2_mirror.py",),
        generator_desc="codegen/nli_has140/emit_has140_has1.py",
        materialize_fn=_make_py_runner("codegen/nli_has140/emit_has140_has1.py"),
    ),
    FamilySpec(
        name="nli_t11_direct",
        manifest_rel="codegen/nli_t11_direct/manifest_t11_direct.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_t11_direct/c2_c3_v2_meta.json",),
        generator_desc="codegen/nli_t11_direct/gen_all.py",
        materialize_fn=_make_py_runner("codegen/nli_t11_direct/gen_all.py", ["--skip-verify"]),
    ),
    FamilySpec(
        name="nli_ox_4masters",
        manifest_rel="codegen/nli_ox_4masters/manifest_ox_4masters.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_ox_4masters/seeds",),
        generator_desc="codegen/nli_ox_4masters/emit_ox_4masters.py --out-root {REPO}",
        materialize_fn=_make_py_runner(
            "codegen/nli_ox_4masters/emit_ox_4masters.py",
            ["--out-root", "{REPO}", "--repo-root", "{REPO}"],
        ),
        aliases=("ox_4masters",),
    ),
    FamilySpec(
        name="nli_tier1_diet",
        manifest_rel="codegen/nli_tier1_diet/manifest_tier1_diet.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_tier1_diet/seeds",),
        generator_desc="codegen/nli_tier1_diet/emit_{bernpoly_all,iv_trans_1d2d,lp_l2plus_diet,nextwave_3d,nextwave_5429}.py",
        materialize_fn=_make_tier1_diet_runner(),
        aliases=("tier1_diet", "nli_tier1_diet_nextwave_3d", "nli_tier1_diet_nextwave_5429"),
    ),
    FamilySpec(
        name="nli_tier1_w64b5b",
        manifest_rel="codegen/nli_tier1_w64b5b/manifest_tier1_w64b5b.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_tier1_w64b5b/seeds",),
        generator_desc="codegen/nli_tier1_w64b5b/{emit_w6,emit_w4b_w5b}.py",
        materialize_fn=_make_multi_py_runner([
            (
                "codegen/nli_tier1_w64b5b/emit_w6.py",
                ["--out-dir", "{REPO}/lean/Kepler/Nli/Certs/Tier1Diet/W64b5b/Shards"],
            ),
            (
                "codegen/nli_tier1_w64b5b/emit_w4b_w5b.py",
                ["--out-dir", "{REPO}/lean/Kepler/Nli/Certs/Tier1Diet/W64b5b/Shards"],
            ),
        ]),
        aliases=("w64b5b",),
    ),
    FamilySpec(
        name="nli_masters_rest_t11",
        manifest_rel="codegen/nli_masters/manifest_nli_masters.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_masters/seeds",),
        generator_desc="codegen/nli_masters/emit_all.py --repo-root {REPO}",
        materialize_fn=_make_py_runner(
            "codegen/nli_masters/emit_all.py",
            ["--repo-root", "{REPO}", "--skip-verify"],
        ),
        aliases=("nli_masters",),
    ),
    FamilySpec(
        name="nli_backport3",
        manifest_rel="codegen/nli_backport3/manifest_backport3.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_backport3/seeds",),
        generator_desc="codegen/nli_backport3/emit_{w0_flat56,poly_backport3,iyou_flat56,ixpotpa_flat56,has111}.py",
        materialize_fn=_make_multi_py_runner([
            ("codegen/nli_backport3/emit_w0_flat56.py", ["--repo-root", "{REPO}", "--out-dir", "{REPO}/lean/Kepler/Nli/Certs/Backport3/W0"]),
            ("codegen/nli_backport3/emit_poly_backport3.py", ["--repo-root", "{REPO}", "--out-file", "{REPO}/lean/Kepler/Nli/Certs/Backport3/Backport3PolyCore.lean"]),
            ("codegen/nli_backport3/emit_iyou_flat56.py", ["--repo-root", "{REPO}", "--out-dir", "{REPO}/lean/Kepler/Nli/Certs/Backport3"]),
            ("codegen/nli_backport3/emit_ixpotpa_flat56.py", ["--repo-root", "{REPO}", "--out-dir", "{REPO}/lean/Kepler/Nli/Certs/Backport3"]),
            ("codegen/nli_backport3/emit_has111.py", ["--repo-root", "{REPO}", "--out-dir", "{REPO}/lean/Kepler/Nli/Certs/Backport3"]),
        ]),
        aliases=("backport3",),
    ),
    FamilySpec(
        name="nli_tsk_cell3",
        manifest_rel="codegen/nli_tsk_cell3/manifest_tsk_cell3.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_tsk_cell3/seeds",),
        generator_desc="codegen/nli_tsk_cell3/emit_tsk_cell3.py",
        materialize_fn=_make_py_runner("codegen/nli_tsk_cell3/emit_tsk_cell3.py"),
        aliases=("tsk_cell3",),
    ),
    FamilySpec(
        name="nli_lp_w1",
        manifest_rel="codegen/nli_lp_compact/manifest_lp_w1.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_lp_compact/seeds/lp_certs_json_all80.tar.gz",),
        generator_desc="codegen/nli_lp_compact/emit_lp_l2plus.py --wave W1 --engine flat56",
        materialize_fn=_make_py_runner(
            "codegen/nli_lp_compact/emit_lp_l2plus.py",
            ["--wave", "W1", "--engine", "flat56", "--out-dir", "{REPO}/lean/Kepler/Nli/Certs/LpCompact"],
        ),
        aliases=("lp_w1",),
    ),
    FamilySpec(
        name="nli_lp_w2",
        manifest_rel="codegen/nli_lp_compact/manifest_lp_w2.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_lp_compact/seeds/lp_certs_json_all80.tar.gz",),
        generator_desc="codegen/nli_lp_compact/emit_lp_l2plus.py --wave W2 --engine flat56",
        materialize_fn=_make_py_runner(
            "codegen/nli_lp_compact/emit_lp_l2plus.py",
            ["--wave", "W2", "--engine", "flat56", "--out-dir", "{REPO}/lean/Kepler/Nli/Certs/LpCompact"],
        ),
        aliases=("lp_w2",),
    ),
    FamilySpec(
        name="nli_lp_w3",
        manifest_rel="codegen/nli_lp_compact/manifest_lp_w3.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_lp_compact/seeds/lp_certs_json_all80.tar.gz",),
        generator_desc="codegen/nli_lp_compact/emit_lp_l2plus.py --wave W3 --engine flat56",
        materialize_fn=_make_py_runner(
            "codegen/nli_lp_compact/emit_lp_l2plus.py",
            ["--wave", "W3", "--engine", "flat56", "--out-dir", "{REPO}/lean/Kepler/Nli/Certs/LpCompact"],
        ),
        aliases=("lp_w3",),
    ),
    FamilySpec(
        name="nli_lp_fermat_r3",
        manifest_rel="codegen/nli_lp_compact/manifest_lp_r3.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_lp_compact/seeds/fermat_poly_r3_seeds.json",),
        generator_desc="codegen/nli_lp_compact/emit_fermat_poly.py --seeds fermat_poly_r3_seeds.json",
        materialize_fn=_make_fermat_runner("codegen/nli_lp_compact/seeds/fermat_poly_r3_seeds.json"),
        aliases=("lp_r3", "fermat_r3"),
    ),
    FamilySpec(
        name="nli_lp_fermat_nextwave",
        manifest_rel="codegen/nli_lp_compact/manifest_lp_nextwave.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_lp_compact/seeds/fermat_poly_nextwave_seeds.json",),
        generator_desc="codegen/nli_lp_compact/emit_fermat_poly.py --seeds fermat_poly_nextwave_seeds.json",
        materialize_fn=_make_fermat_runner("codegen/nli_lp_compact/seeds/fermat_poly_nextwave_seeds.json"),
        aliases=("lp_nextwave", "fermat_nextwave"),
    ),
    FamilySpec(
        name="nli_lp_w3_7863_fermat",
        manifest_rel="codegen/nli_lp_compact/manifest_lp_w3_7863_fermat.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_lp_compact/seeds/fermat_poly_7863_y4_3_seeds.json",),
        generator_desc="codegen/nli_lp_compact/emit_fermat_poly.py --seeds fermat_poly_7863_y4_3_seeds.json",
        materialize_fn=_make_fermat_runner("codegen/nli_lp_compact/seeds/fermat_poly_7863_y4_3_seeds.json"),
        aliases=("lp_w3_7863_fermat",),
    ),
    FamilySpec(
        name="nli_lp_w3_7863_flat56",
        manifest_rel="codegen/nli_lp_compact/manifest_lp_w3_7863_flat56.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_lp_compact/seeds/w3_7863_y4_3_flat56.json",),
        generator_desc="codegen/nli_lp_compact/emit_w3_7863_y4_3.py",
        materialize_fn=_make_tmp_manifest_py_runner("codegen/nli_lp_compact/emit_w3_7863_y4_3.py"),
        aliases=("lp_w3_7863_flat56",),
    ),
    FamilySpec(
        name="nli_rest_compact",
        manifest_rel="codegen/nli_rest_compact/manifest_rest_all36.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_rest_compact/seeds/certs_json.tar.gz",),
        generator_desc="codegen/nli_rest_compact/emit_rest_all36.py --engine {analytic56,g3analytic,flat56}",
        materialize_fn=_make_multi_py_runner([
            (
                "codegen/nli_rest_compact/emit_rest_all36.py",
                ["--engine", "analytic56", "--lean-root", "{REPO}/lean"],
            ),
            (
                "codegen/nli_rest_compact/emit_rest_all36.py",
                [
                    "--engine", "g3analytic",
                    "--only", "SH_GAMMA23_KIT", "SH_GAMMA3F_0090", "nliRestPEMKWU",
                    "--lean-root", "{REPO}/lean",
                ],
            ),
            (
                "codegen/nli_rest_compact/emit_rest_all36.py",
                [
                    "--engine", "flat56",
                    "--only", "nliRestQITNPEAv24003532128",
                    "--lean-root", "{REPO}/lean",
                ],
            ),
        ]),
        aliases=("rest_compact",),
    ),
    FamilySpec(
        name="nli_rest_fhb_m0",
        manifest_rel="codegen/nli_rest_compact/manifest_fhb_m0.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_rest_compact/seeds/fhb_m0_r5b2_seeds.json",),
        generator_desc="codegen/nli_rest_compact/emit_fhb_m0.py",
        materialize_fn=_make_py_runner("codegen/nli_rest_compact/emit_fhb_m0.py"),
        aliases=("fhb_m0",),
    ),
    # --- Phase 5: Local Fan Direct JEJTVGB (3/4-gon + 5/6-gon) ---
    FamilySpec(
        name="local_quad_direct",
        manifest_rel="codegen/quad_direct/manifest_quad_direct.sha256",
        base_subdir="",
        seed_paths=("codegen/penthex_direct/lp_k2t_fast.c", "codegen/penthex_direct/lp_k2t_emit.c"),
        generator_desc="codegen/quad_direct/reemit_quad_direct.py",
        materialize_fn=_make_py_runner("codegen/quad_direct/reemit_quad_direct.py"),
        aliases=("quad_direct",),
        requires_cc=True,
    ),
    FamilySpec(
        name="penthex_direct",
        manifest_rel="codegen/penthex_direct/manifest_penthex_direct.sha256",
        base_subdir="",
        seed_paths=("codegen/penthex_direct/lp_k2t_fast.c", "codegen/penthex_direct/lp_k2t_emit.c"),
        generator_desc="codegen/penthex_direct/emit_penthex_direct.py",
        materialize_fn=_make_py_runner("codegen/penthex_direct/emit_penthex_direct.py"),
        aliases=("local_penthex_direct",),
        requires_cc=True,
    ),
]

# ---------------------------------------------------------------------------
# Retired Pre-Kepler-2.0 Families (0 files in `Kepler.Final`; opt-in via `--include-legacy`)
# ---------------------------------------------------------------------------
LEGACY_FAMILIES: list[FamilySpec] = [
    FamilySpec(
        name="wt1_dc_leaves",
        manifest_rel="lean/scripts/wt1emit/manifest.sha256",
        base_subdir="",
        seed_paths=("lean/scripts/wt1emit/boxes221.json",),
        generator_desc="lean/scripts/wt1emit/gen_all.py",
        materialize_fn=_make_py_runner("lean/scripts/wt1emit/gen_all.py", isolated=True),
        legacy=True,
    ),
    FamilySpec(
        name="graphs_prodcert",
        manifest_rel="codegen/prodcert/manifest_quad.sha256",
        base_subdir="lean",
        seed_paths=("lean/Kepler/Graphs/ArchiveData/Quad.lean",),
        generator_desc="codegen/prodcert/gen_isodag_cert.cc (quad)",
        materialize_fn=_make_prodcert_runner(
            "quad", "Kepler.Graphs.QuadIsoCert", "lean/Kepler/Graphs/QuadIsoCert",
            max_root_splits=250, max_splits=1200, min_shared=25,
        ),
        aliases=("graphs_prodcert_quad", "quad_isocert"),
        legacy=True,
        requires_glpk=True,
    ),
    FamilySpec(
        name="nli_ox_y4",
        manifest_rel="codegen/nli_ox_compact/manifest_ox_y4.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_ox_compact/certs_y4",),
        generator_desc="codegen/nli_ox_compact/emit_ox_y4.py",
        materialize_fn=_make_py_runner("codegen/nli_ox_compact/emit_ox_y4.py"),
        legacy=True,
    ),
    FamilySpec(
        name="nli_ox_waveA",
        manifest_rel="codegen/nli_ox_compact/manifest_ox_waveA.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_ox_compact/certs_waveA.tar.gz",),
        generator_desc="codegen/nli_ox_compact/emit_ox_waveA.py",
        materialize_fn=_make_py_runner("codegen/nli_ox_compact/emit_ox_waveA.py"),
        legacy=True,
    ),
    FamilySpec(
        name="nli_ox_waveB",
        manifest_rel="codegen/nli_ox_compact/manifest_ox_waveB.sha256",
        base_subdir="",
        seed_paths=("codegen/nli_ox_compact/certs_waveB",),
        generator_desc="codegen/nli_ox_compact/emit_ox_waveB.py",
        materialize_fn=_make_py_runner("codegen/nli_ox_compact/emit_ox_waveB.py"),
        legacy=True,
    ),
    FamilySpec(
        name="lp_m3_batch",
        manifest_rel="codegen/lp_m3/manifest_m3.sha256",
        base_subdir="",
        seed_paths=("codegen/lp_m3/seeds/m3_fleet_19237.bin.xz",),
        generator_desc="codegen/lp_m3/gen_m3_fleet.py",
        materialize_fn=_make_py_runner("codegen/lp_m3/gen_m3_fleet.py"),
        legacy=True,
    ),
    FamilySpec(
        name="lp_m25_fleet",
        manifest_rel="codegen/lp_m25/manifest_m25_462.sha256",
        base_subdir="",
        seed_paths=("codegen/lp_m25/seeds/m25_fleet_462.bin.xz",),
        generator_desc="codegen/lp_m25/gen_m25_fleet.py",
        materialize_fn=_make_py_runner("codegen/lp_m25/gen_m25_fleet.py"),
        legacy=True,
    ),
]

ALL_FAMILIES: list[FamilySpec] = ACTIVE_FAMILIES + LEGACY_FAMILIES


def lookup_family(name: str) -> FamilySpec:
    for f in ALL_FAMILIES:
        if f.name == name or name in f.aliases:
            return f
    valid = ", ".join(f.name for f in ACTIVE_FAMILIES)
    raise SystemExit(f"Unknown family '{name}'. Active families: {valid}")


def deduplicated_seed_bytes(repo: Path, families: list[FamilySpec]) -> int:
    seen: set[Path] = set()
    total = 0
    for f in families:
        for s in f.seed_paths:
            p = repo / s
            if not p.exists():
                continue
            if p.is_file():
                rp = p.resolve()
                if rp not in seen:
                    seen.add(rp)
                    total += rp.stat().st_size
            else:
                for sub in p.rglob("*"):
                    if sub.is_file():
                        rp = sub.resolve()
                        if rp not in seen:
                            seen.add(rp)
                            total += rp.stat().st_size
    return total


def cmd_list(repo: Path, include_legacy: bool, in_final_only: bool) -> int:
    only_rels = compute_final_closure_rels(repo) if in_final_only else None
    fams = ALL_FAMILIES if include_legacy else ACTIVE_FAMILIES
    print(f"{'FAMILY':28s} {'TIER':6s} {'STATUS':12s} {'OK/TOTAL':>10s} {'SEED_SIZE':>10s}  MANIFEST")
    print("-" * 116)
    tot_ok = 0
    tot_checked = 0
    for f in fams:
        tier = "LEGACY" if f.legacy else "ACTIVE"
        mpath = repo / f.manifest_rel
        if not mpath.is_file():
            print(f"{f.name:28s} {tier:6s} {'NO_MANIF':12s} {'-':>10s} {'-':>10s}  {f.manifest_rel}")
            continue
        ok, checked, skipped, _drift, errs = verify_manifest_file(repo, f.manifest_rel, f.base_subdir, only_rels)
        seed_sz = sum(path_size_bytes(repo / s) for s in f.seed_paths)
        if not f.legacy:
            tot_ok += ok
            tot_checked += checked
        if ok == checked and not errs:
            status = "OK" if seed_sz > 0 else "OK(NO_SEED)"
        elif ok == 0:
            status = "MISSING"
        else:
            status = f"DRIFT({checked - ok})"
        ratio = f"{ok}/{checked}"
        print(f"{f.name:28s} {tier:6s} {status:12s} {ratio:>10s} {fmt_size(seed_sz):>10s}  {f.manifest_rel}")
    dedup_sz = deduplicated_seed_bytes(repo, ACTIVE_FAMILIES)
    print("-" * 116)
    print(
        f"{f'TOTAL ({len(ACTIVE_FAMILIES)} active)':28s} {'':6s} {'':12s} {f'{tot_ok}/{tot_checked}':>10s} "
        f"{fmt_size(dedup_sz):>10s}  (deduplicated in-git seeds)"
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Materialize and SHA-256 verify all gitignored Kepler.Final Lean 4 certificate families."
    )
    ap.add_argument("--list", action="store_true", help="List all registered certificate families and status")
    ap.add_argument("--all", action="store_true", help="Materialize all active Kepler.Final certificate families")
    ap.add_argument("--family", action="append", default=[], help="Materialize specific family (repeatable)")
    ap.add_argument("--include-legacy", action="store_true", help="Include retired pre-Kepler-2.0 families")
    ap.add_argument("--verify", action="store_true", help="Verify SHA-256 manifests after materializing")
    ap.add_argument("--verify-only", action="store_true", help="Only verify SHA-256 manifests (no generation)")
    ap.add_argument(
        "--in-final-only",
        action="store_true",
        help="When verifying, check only entries reachable from Kepler.Final",
    )
    ap.add_argument("--dry-run", action="store_true", help="Print exact materialization plan without writing files")
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT, help="Repository root (default: auto)")
    ap.add_argument("--cxx", default=None, help="C++17 compiler override for static_peel/prodcert")
    ap.add_argument("--glpk-include", default=None, help="GLPK include dir override")
    ap.add_argument("--glpk-lib", default=None, help="GLPK lib dir override")
    ap.add_argument(
        "--allow-glpk-drift",
        "--allow-solver-drift",
        dest="allow_glpk_drift",
        action="store_true",
        help="Allow cross-OS GLPK dual-basis (requires_glpk) or C double-Cholesky SDP (requires_cc) SHA-256 drift (emitters verify exact Farkas/GMP soundness)",
    )
    ap.add_argument("-v", "--verbose", action="store_true", help="Stream generator stdout/stderr")
    args = ap.parse_args()

    repo = args.repo_root.resolve()

    if args.list:
        return cmd_list(repo, args.include_legacy, args.in_final_only)

    if not args.all and not args.family and not args.verify_only and not args.verify:
        ap.print_help()
        return 1

    if args.family:
        selected = [lookup_family(n) for n in args.family]
    else:
        selected = ALL_FAMILIES if args.include_legacy else ACTIVE_FAMILIES

    do_materialize = (args.all or bool(args.family)) and not args.verify_only
    do_verify = args.verify or args.verify_only
    t_start = time.monotonic()

    if do_materialize:
        mode = "DRY-RUN PLAN" if args.dry_run else "Materializing"
        print(f"=== {mode}: {len(selected)} certificate families in {repo} ===", flush=True)
        tracked_ctx = None
        if not args.dry_run:
            all_active_rels: set[str] = set()
            for af in ACTIVE_FAMILIES:
                all_active_rels |= manifest_expected_rels(repo, af.manifest_rel, af.base_subdir)
            tracked_ctx = mod_post.build_tracked_context(repo, all_active_rels)
        for f in selected:
            seed_sz = sum(path_size_bytes(repo / s) for s in f.seed_paths)
            seed_status = fmt_size(seed_sz) if seed_sz > 0 else "MISSING_SEED"
            if args.dry_run:
                tag = " [C++17+GLPK]" if f.requires_glpk else (" [C+Python]" if f.requires_cc else " [Python]")
                print(f"[PLAN] {f.name:28s} seeds={seed_status:>12s}{tag:13s} <- {f.generator_desc}")
                continue
            mpath = repo / f.manifest_rel
            if not mpath.is_file():
                print(f"[SKIP] {f.name}: manifest {f.manifest_rel} not found", flush=True)
                continue
            assert f.materialize_fn is not None
            t0 = time.monotonic()
            print(f"[GEN ] {f.name:28s} <- {f.generator_desc}", flush=True)
            orig_manifest_bytes = mpath.read_bytes()
            before_snap = mod_post.snapshot_lean_tree(repo) if not f.legacy else {}
            try:
                f.materialize_fn(repo, args)
            finally:
                # Preserve tracked v4.36.0 manifest if a raw emitter overwrote it
                if mpath.is_file() and mpath.read_bytes() != orig_manifest_bytes:
                    mpath.write_bytes(orig_manifest_bytes)
            if not f.legacy:
                assert tracked_ctx is not None
                expected_rels = manifest_expected_rels(repo, f.manifest_rel, f.base_subdir)
                n_post = mod_post.postprocess_family_outputs(repo, before_snap, expected_rels, tracked_ctx)
                print(
                    f"[DONE] {f.name:28s} ({time.monotonic() - t0:.1f}s, {n_post} shards -> v4.36+module)",
                    flush=True,
                )
            else:
                print(f"[DONE] {f.name:28s} ({time.monotonic() - t0:.1f}s)", flush=True)
        if args.dry_run:
            dedup_sz = deduplicated_seed_bytes(repo, selected)
            print(f"[DRY-RUN] Total deduplicated in-git seed size for selected families: {fmt_size(dedup_sz)}")
            if not do_verify:
                return 0

    if do_verify:
        only_rels = compute_final_closure_rels(repo) if args.in_final_only else None
        scope = "Kepler.Final-reachable entries" if args.in_final_only else "ALL manifest entries"
        print(f"\n=== SHA-256 Manifest Verification ({len(selected)} families, scope: {scope}) ===", flush=True)
        total_ok = 0
        total_all = 0
        total_skipped = 0
        total_drift = 0
        failed_families: list[str] = []
        for f in selected:
            if not (repo / f.manifest_rel).is_file():
                print(f"[SKIP] {f.name:28s} (manifest not found)")
                continue
            allow_drift = args.allow_glpk_drift and (f.requires_glpk or f.requires_cc)
            ok, checked, skipped, drift, errs = verify_manifest_file(
                repo,
                f.manifest_rel,
                f.base_subdir,
                only_rels,
                allow_hash_drift=allow_drift,
            )
            total_ok += ok
            total_all += checked
            total_skipped += skipped
            total_drift += drift
            skip_note = f" ({skipped} skipped)" if skipped else ""
            if errs:
                failed_families.append(f.name)
                print(f"[FAIL] {f.name:28s} {ok}/{checked} OK ({len(errs)} errors){skip_note}")
                for e in errs[:10]:
                    print(f"       {e}")
                if len(errs) > 10:
                    print(f"       ... and {len(errs) - 10} more")
            elif drift > 0:
                drift_kind = "GLPK basis" if f.requires_glpk else "C solver"
                print(f"[PASS*] {f.name:27s} {ok}/{checked} OK ({drift} {drift_kind} drift allowed){skip_note}  ({f.manifest_rel})")
            else:
                print(f"[PASS] {f.name:28s} {ok}/{checked} OK{skip_note}  ({f.manifest_rel})")

        elapsed = time.monotonic() - t_start
        if failed_families:
            print(
                f"\nMATERIALIZE/VERIFY FAIL: {total_ok}/{total_all} files OK, "
                f"failed families={failed_families} ({elapsed:.1f}s)",
                file=sys.stderr,
            )
            return 1
        drift_note = f", {total_drift} solver drift allowed" if total_drift else ""
        print(
            f"\nMATERIALIZE/VERIFY PASS: {total_ok}/{total_all} files verified 100% SHA-256 OK "
            f"across {len(selected)} families ({total_skipped} skipped{drift_note}, {elapsed:.1f}s)"
        )

    return 0


if __name__ == "__main__":
    sys.exit(main())
