import Lean
import Lean.Replay

/-!
Optional extra validation, separate from the theorem imports.
Read ordinary .olean files, import their dependencies, and replay declarations
using Lean 4.24's own kernel. This is a second invocation of the same kernel.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw <| IO.userError "Specify the modules to replay."
  let selected := args.map String.toName
  let mut mods : Array (Name × ModuleData) := #[]
  for n in selected do
    let (md, _) ← readModuleData (← findOLean n)
    mods := mods.push (n,md)
  let some (_, first) := mods[0]? | throw <| IO.userError "No modules."
  let env ← importModules first.imports {}
  for (n, md) in mods do
    if md.imports != first.imports then
      throw <| IO.userError "A batch must have the same imports. Check other files separately."
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut ignored := 0
    for c in md.constants do
      if c.isUnsafe || c.isPartial then
        IO.println s!"SKIP {n} {c.name}"
        ignored := ignored + 1
      else
        if let .axiomInfo _ := c then
          throw <| IO.userError s!"unexpected axiom {c.name} in {n}"
        if env.contains c.name then
          throw <| IO.userError s!"already imported {c.name} in {n}"
        batch := batch.insert c.name c
    -- Each module is replayed into its own copy of the common import environment.
    -- Private declarations in different files may share the same local name.
    let _ ← Environment.replay batch env
    IO.println s!"OK {n} ({batch.size} checked, {ignored} unsafe or partial skipped)"
