import Lean
import Lean.Replay

/-!
# Independent Lean 4.35 Kernel Replay & Axiom Verifier

Replays the full `.olean` constant closure of one or more target modules into a fresh
`Lean.Kernel.Environment` via `Lean.Kernel.Environment.replay` (the same kernel replay engine
used by `lean4checker --fresh`), then walks `Expr.getUsedConstants` directly on the replayed
`Kernel.Environment` (never trusting cached `.olean` axiom metadata) to verify that every
non-private theorem in each target module depends exclusively on
`{propext, Classical.choice, Quot.sound}`.

Usage (from repository root after `lake build`):
  `lake env lean --run tools/replay_kernel_check.lean DATG.Targets.CH.UpperHalfPlane`
-/

open Lean

private def parseModuleName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

private partial def collectKernelAxioms (kenv : Kernel.Environment) (root : Name) :
    NameSet :=
  let rec go (c : Name) (seen : NameSet) (axs : NameSet) : NameSet × NameSet :=
    if seen.contains c then
      (seen, axs)
    else
      let seen := seen.insert c
      let walkExpr (e : Expr) (st : NameSet × NameSet) : NameSet × NameSet :=
        e.getUsedConstants.foldl (fun acc n => go n acc.1 acc.2) st
      match kenv.find? c with
      | some (ConstantInfo.axiomInfo v) =>
          walkExpr v.type (seen, axs.insert c)
      | some (ConstantInfo.defnInfo v) =>
          walkExpr v.value (walkExpr v.type (seen, axs))
      | some (ConstantInfo.thmInfo v) =>
          walkExpr v.value (walkExpr v.type (seen, axs))
      | some (ConstantInfo.opaqueInfo v) =>
          walkExpr v.value (walkExpr v.type (seen, axs))
      | some (ConstantInfo.ctorInfo v) =>
          walkExpr v.type (seen, axs)
      | some (ConstantInfo.recInfo v) =>
          walkExpr v.type (seen, axs)
      | some (ConstantInfo.inductInfo v) =>
          v.ctors.foldl (fun acc n => go n acc.1 acc.2) (walkExpr v.type (seen, axs))
      | _ => (seen, axs)
  (go root {} {}).2

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "Usage: lake env lean --run tools/replay_kernel_check.lean <ModuleName> ..."
    return 2
  initSearchPath (← findSysroot)
  let modNames := args.map parseModuleName
  let imports : Array Import := modNames.toArray.map fun m => { module := m }
  let env ← importModules imports {} (loadExts := false)

  let mut constMap : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in env.constants.map₁ do
    constMap := constMap.insert n ci
  for (n, ci) in env.constants.map₂ do
    constMap := constMap.insert n ci

  let emptyKernelEnv ← mkEmptyEnvironment
  let replayedKernelEnv ← emptyKernelEnv.toKernelEnv.replay constMap
  IO.println s!"[KERNEL REPLAY PASS] replayed {constMap.size} constants into fresh Kernel.Environment (modules={args})"

  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let prefixes := args.map (· ++ ".")
  let mut checked : Nat := 0
  let mut used : List Name := []
  let mut bad : List String := []

  for (n, ci) in constMap do
    match ci with
    | ConstantInfo.thmInfo _ =>
      let ns := n.toString
      if prefixes.any (fun p => ns.startsWith p) && !n.isInternalDetail && !isPrivateName n then
        checked := checked + 1
        let axs := collectKernelAxioms replayedKernelEnv n
        for ax in axs do
          if !used.contains ax then
            used := used ++ [ax]
          if !allowed.contains ax then
            bad := bad ++ [s!"{n} uses forbidden axiom {ax}"]
    | _ => pure ()

  IO.println s!"[REPLAY AXIOM AUDIT] public_thms={checked} used={used} bad={bad.length}"
  if checked == 0 then
    IO.eprintln "Error: no public theorems matched the requested module prefixes."
    return 1
  if !bad.isEmpty then
    for b in bad.take 10 do
      IO.eprintln s!"  BAD: {b}"
    return 1
  return 0
