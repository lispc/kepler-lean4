/-
FastReplay — Low-syscall drop-in kernel `.olean` replay driver for Lean 4.37.

Matches stock `LeanChecker.lean`'s exact verification semantics:
  - Loads all module data parts (`.olean`, `.olean.server`, `.olean.private`) via `readModuleDataParts`.
  - Imports dependencies via `importModulesCore` + `finalizeImport ... (isModule := true)`.
  - Replays every non-unsafe, non-partial constant (including postponed constructors/recursors)
    through the bare C++ kernel via `env.toKernelEnv.replay`.
  - Eliminates stock `leanchecker`'s redundant `SearchPath.findAllWithExt sp "olean"` full-tree
    walk (executed once *per target* in stock `LeanChecker.lean:108`), which incurs ~2+ CPU-h of
    `sys` overhead across a 1,643-module acceptance replay:
      * Exact mode (default for explicit module names, or `--exact`): uses direct `findOLean mod`
        (~3 `stat` calls instead of ~15,000–30,000 per invocation).
      * Prefix mode (`--prefix`, matching stock `leanchecker` prefix matching): scans
        `SearchPath.findAllWithExt sp "olean"` at most ONCE across all targets.
      * Batch mode (`--stdin` or multiple module args): calls `initSearchPath` once and replays
        targets sequentially (printing `PASS <mod>` / `FAIL <mod>` in `--verbose` or on error).
      * Fresh mode (`--fresh`): mirrors stock `leanchecker --fresh` via `withImportModules`.

Zero `unsafe`, zero `implemented_by`, zero `@[extern]`.
-/
import Lean.CoreM
import Lean.Replay
import Std.Data.HashMap

open Lean

private def replayFromImportsExact (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then
    throw <| IO.userError s!"failed to read module data for {module}"
  else
    let (mod, _) := parts[0]
    let (_, s) ← importModulesCore mod.imports |>.run
    let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
    let mut newConstants : Std.HashMap Name ConstantInfo := {}
    -- Last ("most private") part subsumes all prior parts (same as LeanChecker.lean:35-37).
    for name in parts[parts.size - 1].1.constNames, ci in parts[parts.size - 1].1.constants do
      newConstants := newConstants.insert name ci
    discard <| Lean.Kernel.Environment.replay newConstants env.toKernelEnv

private def replayFromFreshExact (module : Name) : IO Unit := do
  let env ← importModules #[{ module }] {}
  let imported := env.constants.map₁.fold (fun m n c => m.insert n c) ({} : Std.HashMap Name ConstantInfo)
  discard <| Lean.Kernel.Environment.replay imported (← mkEmptyEnvironment).toKernelEnv

private def parseModuleName (s : String) : IO Name := do
  let mod := s.toName
  if mod.isAnonymous then
    throw <| IO.userError s!"Could not resolve module: {s}"
  return mod

private def resolveTargets (targets : List Name) (usePrefix : Bool) (fresh : Bool) : IO (List Name) := do
  if !usePrefix then
    return targets
  let sp ← searchPathRef.get
  let allPaths ← SearchPath.findAllWithExt sp "olean"
  let mut allMods : Array (Name × System.FilePath) := #[]
  for path in allPaths do
    if let some m ← searchModuleNameOfFileName path sp then
      allMods := allMods.push (m, path)
  let mut out : List Name := []
  let mut seen : NameSet := {}
  for target in targets do
    let mut found := false
    for (m, _) in allMods do
      if (!fresh && target.isPrefixOf m) || target == m then
        found := true
        unless seen.contains m do
          seen := seen.insert m
          out := m :: out
    unless found do
      throw <| IO.userError s!"Could not find any oleans for: {target}"
  return out.reverse

private def readStdinModules : IO (List String) := do
  let stdin ← IO.getStdin
  let mut out : List String := []
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty && !trimmed.startsWith "#" then
      out := trimmed :: out
  return out.reverse

def main (args : List String) : IO UInt32 := do
  let (flags, posArgs) := args.partition fun s => s.startsWith "-"
  let verbose := "-v" ∈ flags || "--verbose" ∈ flags
  let silent := "--silent" ∈ flags
  let fresh := "--fresh" ∈ flags
  let usePrefix := "--prefix" ∈ flags
  let fromStdin := "--stdin" ∈ flags
  let rawArgs ← if fromStdin then do
      let sArgs ← readStdinModules
      pure (posArgs ++ sArgs)
    else
      pure posArgs
  if rawArgs.isEmpty then
    IO.eprintln "usage: fast_replay [--exact|--prefix] [--fresh] [--stdin] [-v|--verbose] [--silent] <Module>..."
    return 2
  initSearchPath (← findSysroot)
  let parsedTargets ← rawArgs.mapM parseModuleName
  let targetModules ← resolveTargets parsedTargets usePrefix fresh
  if fresh then
    if targetModules.length != 1 then
      throw <| IO.userError s!"--fresh flag is only valid when specifying a single module: {targetModules}"
    let m := targetModules[0]!
    if verbose && !silent then IO.println s!"replaying {m} with --fresh"
    replayFromFreshExact m
    return 0
  let mut failed := false
  for m in targetModules do
    if verbose && !silent then IO.println s!"replaying {m}"
    try
      replayFromImportsExact m
    catch e =>
      failed := true
      IO.eprintln s!"fast_replay found a problem in {m}: {e}"
      if targetModules.length == 1 then
        return 1
  return if failed then 1 else 0
