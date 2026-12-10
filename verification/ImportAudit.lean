module

import Lean

/-! Check the resolved transitive imports, not just the text of the direct imports. -/

open Lean

private def isUnder (root path : System.FilePath) : Bool :=
  (root.toString ++ "/").isPrefixOf path.toString

public def main (allowedPaths : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let allowed ← allowedPaths.mapM (fun s => IO.FS.realPath (System.FilePath.mk s))
  let challenge ← importModules #[{ module := `Challenge }] {}
  let mut count := 0
  for mod in challenge.allImportedModuleNames do
    if mod != `Challenge then
      let path ← IO.FS.realPath (← findOLean mod)
      unless allowed.any (fun root => isUnder root path) do
        throw (IO.userError s!"Challenge depends on {mod} outside Lean and pinned Mathlib packages: {path}")
      count := count + 1
  let solution ← importModules #[{ module := `Solution }] {}
  if solution.allImportedModuleNames.contains `Challenge then
    throw (IO.userError "Solution must not import Challenge, even indirectly")
  IO.println s!"Import audit passed: {count} transitive Challenge dependencies; Solution is independent."
