import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Optional post-build audit. Run with `lake env lean --run Verify.lean`.
This executable is separate from the proof. The replay environment starts
with only the external dependencies, with no BinaryPoly or Main imports.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main}] {}
  let mods := [`BinaryPoly.Geometry, `BinaryPoly.Pivot, `BinaryPoly.Distance,
    `BinaryPoly.Dimension, `BinaryPoly.Simplex, `BinaryPoly.Cube,
    `BinaryPoly.Intrinsic, `Main]
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut codegen := 0
  for m in mods do
    let some idx := env.getModuleIdx? m | throw <| IO.userError s!"Missing module {m}"
    let data := env.header.moduleData[idx]!
    for imp in data.imports do
      unless mods.contains imp.module || deps.any (·.module == imp.module) do
        deps := deps.push imp
    let mut names := #[]
    for ci in data.constants do
      if ci.isPartial then throw <| IO.userError s!"Partial declaration {ci.name}"
      -- Environment.replay also omits the compiler's executable artifacts.
      if ci.isUnsafe then
        unless ci.name.isInternal do
          throw <| IO.userError s!"Unexpected executable declaration {ci.name}"
        codegen := codegen + 1
      else
        decls := decls.insert ci.name ci
        names := names.push ci.name
    if names.isEmpty then throw <| IO.userError s!"Empty module {m}"
    let (_, s) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
    for a in s.axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throw <| IO.userError s!"Unexpected dependency of {m} on {a}"
    IO.println s!"{m}: {names.size} declarations, dependencies {s.axioms}"
  let base ← importModules deps {}
  for m in mods do
    if (base.getModuleIdx? m).isSome then
      throw <| IO.userError s!"Unexpected import {m} in base environment"
  let checked ← base.replay decls
  for (name, _) in decls do
    unless checked.contains name do throw <| IO.userError s!"Missing declaration {name}"
  unless checked.contains `TLMC.P00000001467.main do
    throw <| IO.userError "Missing main theorem"
  IO.println s!"Kernel replay passed for {decls.size} declarations in {mods.length} modules."
  IO.println s!"Compiler runtime artifacts outside the proof: {codegen}."
