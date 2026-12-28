import Lean
import Lean.Replay

/-!
Use the pinned kernel to recheck project modules in import order. Only
external imports are in the initial environment. This is same-kernel replay.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PolymerGas }] {} (loadExts := false)
  let mut external : Array Import := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if Name.isPrefixOf `PolymerGas mod then
      for dep in data.imports do
        unless Name.isPrefixOf `PolymerGas dep.module || external.any (·.module == dep.module) do
          external := external.push { module := dep.module }
  let mut checked ← importModules external {} (loadExts := false)
  if checked.header.moduleNames.any (Name.isPrefixOf `PolymerGas) then
    throw <| IO.userError "Project module in external environment"
  let helpers := #[`PolymerGas.Gauge.firstOr._unsafe_rec, `PolymerGas.Cluster.treeCoeff._unsafe_rec,
    `PolymerGas.Percolation.sample._unsafe_rec, `PolymerGas.Percolation.path._unsafe_rec]
  let mut omitted : NameSet := {}
  let mut entries := 0
  let mut copies := 0
  let mut mods := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if Name.isPrefixOf `PolymerGas mod then
      mods := mods + 1
      let mut decls : Std.HashMap Name ConstantInfo := {}
      for c in data.constants do
        if c.isPartial && helpers.contains c.name && !omitted.contains c.name then
          IO.println s!"Omitting compiler-only partial helper {c.name}"
          omitted := omitted.insert c.name
          continue
        if c.isAxiom || c.isUnsafe || c.isPartial then
          throw <| IO.userError s!"Disallowed declaration {c.name} in {mod}"
        entries := entries + 1
        -- Separate modules can generate proofs of the same equation. Keep
        -- the first name and send each additional proof to the kernel too.
        if let some prev := checked.toKernelEnv.find? c.name then
          match prev, c with
          | .thmInfo a, .thmInfo b =>
            unless a.levelParams == b.levelParams && a.type == b.type do
              throw <| IO.userError s!"Different theorem types for {c.name} in {mod}"
            let fresh := Name.num `ReplayCopy entries
            decls := decls.insert fresh (.thmInfo { b with name := fresh, all := [fresh] })
            copies := copies + 1
          | _, _ => throw <| IO.userError s!"Repeated non-theorem {c.name} in {mod}"
        else
          if decls.contains c.name then throw <| IO.userError s!"Duplicate name in {mod}"
          decls := decls.insert c.name c
      -- Private source names can be reused in different modules. Retain
      -- the checked kernel environment and reset the per-module name table.
      let next ← Environment.replay decls checked
      checked := Environment.ofKernelEnv next.toKernelEnv
      for (n, _) in decls.toList do
        unless (checked.toKernelEnv.find? n).isSome do
          throw <| IO.userError s!"Missing after replay: {n}"
  unless mods == 979 && entries == 8940 && helpers.all (fun n => omitted.contains n) do
    throw <| IO.userError s!"Unexpected inventory of {entries} checked entries in {mods} modules"
  IO.println s!"Replayed {entries} entries in {mods} modules including {copies} additional theorem copies."
