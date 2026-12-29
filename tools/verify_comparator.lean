import Lean
import Lean.Replay

/-!
# Independent Lean 4.35 Kernel Comparator (`Challenge.lean` vs `DATG.ChallengeSolutions`)

Reads `comparator.json` (or a path passed as CLI arg), loads `challenge_module` and
`solution_module` separately, and independently kernel-verifies:
1. `solution_module`'s transitive import graph does NOT contain `challenge_module`.
2. Replays the FULL `.olean` constant closure of `solution_module` into a fresh
   `Lean.Kernel.Environment` via `Lean.Kernel.Environment.replay`.
3. For every theorem `name` listed in `theorem_names`:
   - `name` is a `thmInfo` in BOTH `challenge_module` and the replayed `solution_module` kernel env;
   - `levelParams` and `type` are syntactically identical (`==`);
   - Every constant transitively referenced in `type` (in particular every `Challenge.*` structure,
     constructor, recursor, and definition) exists in both environments with identical `levelParams`,
     `type`, and structural definition / body (`defnInfo.value`, `inductInfo` metadata, etc.);
   - Walking `Expr.getUsedConstants` directly on the replayed `Kernel.Environment` confirms the
     proof uses strictly axioms `⊆ {propext, Classical.choice, Quot.sound}` (`0` `sorryAx`).

Usage (after `lake build DATG` and `lake build Challenge`):
  `lake env lean --run tools/verify_comparator.lean`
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

private partial def verifyReferencedConst
    (cenv : Environment) (senv : Kernel.Environment) (challengePrefix : String)
    (n : Name) (verified : NameSet) (errs : Array String) : NameSet × Array String :=
  if verified.contains n then
    (verified, errs)
  else
    let verified := verified.insert n
    match cenv.find? n, senv.find? n with
    | none, _ =>
        (verified, errs.push s!"constant {n} missing in challenge environment")
    | _, none =>
        (verified, errs.push s!"constant {n} missing in replayed solution environment")
    | some ci, some si =>
        let isLocal := n.toString.startsWith challengePrefix
        let walkExpr (e : Expr) (st : NameSet × Array String) : NameSet × Array String :=
          e.getUsedConstants.foldl (fun acc m => verifyReferencedConst cenv senv challengePrefix m acc.1 acc.2) st
        match ci, si with
        | ConstantInfo.defnInfo cv, ConstantInfo.defnInfo sv =>
            if cv.levelParams != sv.levelParams || cv.type != sv.type || cv.value != sv.value then
              (verified, errs.push s!"definition mismatch for {n}")
            else if isLocal then
              walkExpr cv.value (walkExpr cv.type (verified, errs))
            else
              (verified, errs)
        | ConstantInfo.inductInfo cv, ConstantInfo.inductInfo sv =>
            if cv.levelParams != sv.levelParams || cv.type != sv.type ||
               cv.numParams != sv.numParams || cv.numIndices != sv.numIndices ||
               cv.ctors != sv.ctors then
              (verified, errs.push s!"inductive mismatch for {n}")
            else if isLocal then
              let st := walkExpr cv.type (verified, errs)
              cv.ctors.foldl (fun acc m => verifyReferencedConst cenv senv challengePrefix m acc.1 acc.2) st
            else
              (verified, errs)
        | ConstantInfo.ctorInfo cv, ConstantInfo.ctorInfo sv =>
            if cv.levelParams != sv.levelParams || cv.type != sv.type ||
               cv.induct != sv.induct || cv.cidx != sv.cidx ||
               cv.numParams != sv.numParams || cv.numFields != sv.numFields then
              (verified, errs.push s!"constructor mismatch for {n}")
            else if isLocal then
              walkExpr cv.type (verified, errs)
            else
              (verified, errs)
        | ConstantInfo.recInfo cv, ConstantInfo.recInfo sv =>
            if cv.levelParams != sv.levelParams || cv.type != sv.type ||
               cv.numParams != sv.numParams || cv.numIndices != sv.numIndices ||
               cv.numMotives != sv.numMotives || cv.numMinors != sv.numMinors then
              (verified, errs.push s!"recursor mismatch for {n}")
            else if isLocal then
              walkExpr cv.type (verified, errs)
            else
              (verified, errs)
        | ConstantInfo.thmInfo cv, ConstantInfo.thmInfo sv =>
            if cv.levelParams != sv.levelParams || cv.type != sv.type then
              (verified, errs.push s!"referenced theorem type mismatch for {n}")
            else if isLocal then
              walkExpr cv.type (verified, errs)
            else
              (verified, errs)
        | ConstantInfo.axiomInfo cv, ConstantInfo.axiomInfo sv =>
            if isLocal then
              (verified, errs.push s!"local axiom not permitted in challenge namespace: {n}")
            else if cv.levelParams != sv.levelParams || cv.type != sv.type then
              (verified, errs.push s!"axiom mismatch for {n}")
            else
              (verified, errs)
        | ConstantInfo.quotInfo cv, ConstantInfo.quotInfo sv =>
            if cv.levelParams != sv.levelParams || cv.type != sv.type || cv.kind != sv.kind then
              (verified, errs.push s!"quot mismatch for {n}")
            else
              (verified, errs)
        | _, _ =>
            (verified, errs.push s!"constant kind mismatch for {n}")

def main (args : List String) : IO UInt32 := do
  let cfgPath : System.FilePath :=
    match args with
    | [p] => p
    | _ => "comparator.json"
  let raw ← IO.FS.readFile cfgPath
  let json ←
    match Json.parse raw with
    | .ok j => pure j
    | .error e =>
        IO.eprintln s!"[COMPARATOR FAIL] Could not parse {cfgPath}: {e}"
        return 2
  let challengeModStr ←
    match json.getObjValAs? String "challenge_module" with
    | .ok s => pure s
    | .error e =>
        IO.eprintln s!"[COMPARATOR FAIL] Missing challenge_module: {e}"
        return 2
  let solutionModStr ←
    match json.getObjValAs? String "solution_module" with
    | .ok s => pure s
    | .error e =>
        IO.eprintln s!"[COMPARATOR FAIL] Missing solution_module: {e}"
        return 2
  let thmStrs ←
    match json.getObjValAs? (Array String) "theorem_names" with
    | .ok arr => pure arr
    | .error e =>
        IO.eprintln s!"[COMPARATOR FAIL] Missing theorem_names: {e}"
        return 2
  if thmStrs.isEmpty then
    IO.eprintln "[COMPARATOR FAIL] theorem_names is empty."
    return 2

  initSearchPath (← findSysroot)
  let challengeMod := parseModuleName challengeModStr
  let solutionMod := parseModuleName solutionModStr
  let challengeEnv ← importModules #[{ module := challengeMod }] {} (loadExts := false)
  let solutionEnv ← importModules #[{ module := solutionMod }] {} (loadExts := false)

  -- 1. Confirm `solution_module` never imports `challenge_module` (directly or transitively).
  if solutionEnv.header.moduleNames.contains challengeMod then
    IO.eprintln s!"[COMPARATOR FAIL] {solutionModStr} transitively imports {challengeModStr}!"
    return 1

  -- 2. Replay the full constant closure of `solution_module` into a fresh `Kernel.Environment`.
  let mut constMap : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in solutionEnv.constants.map₁ do
    constMap := constMap.insert n ci
  for (n, ci) in solutionEnv.constants.map₂ do
    constMap := constMap.insert n ci
  let emptyKernelEnv ← mkEmptyEnvironment
  let replayedKernelEnv ← emptyKernelEnv.toKernelEnv.replay constMap

  -- 3. Verify every declared theorem name, its referenced `Challenge.*` definitions, and its axioms.
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let challengePrefix := challengeModStr ++ "."
  let mut verifiedConsts : NameSet := {}
  let mut errs : Array String := #[]
  let mut usedAxioms : List Name := []
  let mut checkedThms : Nat := 0

  for s in thmStrs do
    let thmName := parseModuleName s
    match challengeEnv.find? thmName, replayedKernelEnv.find? thmName with
    | some (ConstantInfo.thmInfo cinfo), some (ConstantInfo.thmInfo sinfo) =>
        if cinfo.levelParams != sinfo.levelParams then
          errs := errs.push s!"{s}: levelParams mismatch ({cinfo.levelParams} vs {sinfo.levelParams})"
        else if cinfo.type != sinfo.type then
          errs := errs.push s!"{s}: theorem type mismatch"
        else
          checkedThms := checkedThms + 1
          let (v', e') := cinfo.type.getUsedConstants.foldl
            (fun acc m => verifyReferencedConst challengeEnv replayedKernelEnv challengePrefix m acc.1 acc.2)
            (verifiedConsts, errs)
          verifiedConsts := v'
          errs := e'
          let axs := collectKernelAxioms replayedKernelEnv thmName
          for ax in axs do
            if !usedAxioms.contains ax then
              usedAxioms := usedAxioms ++ [ax]
            if !allowed.contains ax then
              errs := errs.push s!"{s}: uses forbidden axiom {ax}"
    | none, _ =>
        errs := errs.push s!"{s}: missing in {challengeModStr}"
    | some _, none =>
        errs := errs.push s!"{s}: missing in replayed {solutionModStr}"
    | some _, some _ =>
        errs := errs.push s!"{s}: not a theorem in both {challengeModStr} and {solutionModStr}"

  if !errs.isEmpty then
    IO.eprintln s!"[COMPARATOR FAIL] {errs.size} error(s):"
    for e in errs.take 20 do
      IO.eprintln s!"  FAIL: {e}"
    return 1

  let mut localDefCount : Nat := 0
  for n in verifiedConsts do
    if n.toString.startsWith challengePrefix then
      localDefCount := localDefCount + 1

  IO.println s!"[COMPARATOR PASS] challenge={challengeModStr} solution={solutionModStr} import_isolation=ok replayed_consts={constMap.size} verified_thms={checkedThms}/{thmStrs.size} verified_challenge_defs={localDefCount} axioms={usedAxioms} bad=0"
  return 0
