/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
import Lean

open Lean

private def isLibraryModule (module : Name) : Bool :=
  (`CslibFrontier).isPrefixOf module || (`Cslib).isPrefixOf module

/-- Recheck the cslib and cslib-frontier layer of a built module closure in Lean's kernel. -/
unsafe def main (args : List String) : IO UInt32 := do
  let moduleList :: declarations := args
    | throw (IO.userError "Usage: Replay.lean Module1,Module2 Declaration1 [Declaration2 ...]")
  if declarations.isEmpty then
    throw (IO.userError "Replay requires at least one declaration")
  initSearchPath (← findSysroot)
  let targets := (moduleList.splitOn ",").toArray.map fun name =>
    ({ module := name.toName } : Import)
  let env ← importModules targets {}
  let modules := env.header.moduleNames
  let library : Std.HashMap Name ConstantInfo :=
    env.constants.map₁.fold (init := {}) fun acc name info =>
      match env.getModuleIdxFor? name with
      | some idx => if isLibraryModule modules[idx.toNat]! then acc.insert name info else acc
      | none => acc
  let baseImports := (modules.filter fun name => !isLibraryModule name).map fun name =>
    ({ module := name } : Import)
  let base ← importModules baseImports {}
  if base.header.moduleNames.any isLibraryModule then
    throw (IO.userError "Replay base already contains library modules")
  let replayed ← base.toKernelEnv.replay library
  for declaration in declarations do
    let name := declaration.toName
    unless library.contains name && (replayed.find? name).isSome do
      throw (IO.userError s!"Missing replayed declaration: {declaration}")
  let moduleCount := (modules.filter isLibraryModule).size
  IO.println s!"Replay passed: {moduleCount} library modules, {library.size} selected constants, \
    {declarations.length} requested declarations present."
  return 0
