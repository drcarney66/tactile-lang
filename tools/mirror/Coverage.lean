/- The commands `Mirror.lean` and `Extract.lean` end with: constructor order, coverage of the unit,
and the axioms of theorems. -/
import Lean
import Replay

open Lean Meta Elab Command

namespace TlMirror

/-- Lean's three standard axioms, the only ones a mirror or extraction theorem may use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms of theorem `n` beyond the standard ones (`sorryAx` among them, if it was not proved). -/
def otherAxioms (n : Name) : CommandElabM (List Name) := do
  return (← liftCoreM <| collectAxioms n).toList.filter (!standardAxioms.contains ·)

/-- A message for each declaration of the module being elaborated that uses an axiom beyond the
standard ones, directly or through an imported declaration. A use of another declaration of the module
is reported at that one, so no theorem of the module, listed or not, rests on an unseen `sorry`. -/
def auditModule : CommandElabM (Array MessageData) := do
  let env ← getEnv
  let mut errors := #[]
  for (n, ci) in env.checked.get.constants.foldStage2 (fun a n ci => a.push (n, ci)) #[] do
    let mut bad : List Name := []
    if let .axiomInfo _ := ci then
      unless standardAxioms.contains n do bad := [n]
    for c in ci.getUsedConstantsAsSet do
      if (env.getModuleIdxFor? c).isSome then bad := bad ++ (← otherAxioms c)
    unless bad.isEmpty do errors := errors.push m!"`{n}` uses {bad.eraseDups}"
  return errors

/-- `tl_standard_axioms a b ..`: these theorems, and every declaration of the module, use no axiom
beyond the standard ones. -/
syntax (name := tlStandardAxioms) "tl_standard_axioms" (ppSpace ident)+ : command

@[command_elab tlStandardAxioms] def elabStandardAxioms : CommandElab := fun stx => do
  let ids := stx[1].getArgs
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverload id
    let bad ← otherAxioms n
    unless bad.isEmpty do throwErrorAt id "`{n}` uses {bad}"
  let errors ← auditModule
  unless errors.isEmpty do throwError MessageData.joinSep errors.toList "\n"
  logInfo m!"extract: {ids.size} kernel soundness theorems over lean4lean, standard axioms only"

/-- The last component of a constructor name, without the `r#` of a tl raw identifier. -/
def ctorName (n : Name) : String :=
  let s := n.getString!
  if s.startsWith "r#" then (s.drop 2).toString else s

/-- `tl_same_ctors T L`: the tl inductive `T` has `L`'s constructors, by name and in order. -/
syntax (name := tlSameCtors) "tl_same_ctors " ident ident : command

@[command_elab tlSameCtors] def elabSameCtors : CommandElab := fun stx => do
  let tl ← liftCoreM <| realizeGlobalConstNoOverload stx[1]
  let l4l ← liftCoreM <| realizeGlobalConstNoOverload stx[2]
  let ctors (n : Name) : CommandElabM (List String) := do
    let .inductInfo i ← getConstInfo n | throwError "`{n}` is not an inductive"
    return i.ctors.map ctorName
  let (a, b) := (← ctors tl, ← ctors l4l)
  unless a == b do throwError "DRIFT: the constructors of `{tl}` are {a}, those of `{l4l}` are {b}"

/-- The inductives and definitions of the unit named by `var`, with the unit prefix. -/
def unitNames (var : String) : CommandElabM (Array Name) := do
  let some path ← IO.getEnv var | throwError "the environment variable `{var}` is not set"
  match Tcb.Replay.parseNdjsonStream path (← IO.FS.readBinFile path) with
  | .error e => throwError e
  | .ok ps =>
    return ps.decls.flatMap fun
      | .induct types _ _ => types.toArray.map (·.name)
      | .defn v => #[v.name]
      | .opaqueD v => #[v.name]
      | _ => #[]

/-- `tl_coverage "VAR" tl_only [..] pending [..]`: every inductive and definition of the unit is
mirrored, by a theorem `TlMirror.<name>_mirror` that mentions it and uses no axiom beyond Lean's
three standard ones (so no `sorryAx` and no `native_decide`), or is listed. A listed name that is
mirrored or absent is an error too, and so is such an axiom under any declaration of the module. -/
syntax (name := tlCoverage) "tl_coverage " str " tl_only " "[" ident,* "]" " pending " "[" ident,* "]" : command

@[command_elab tlCoverage] def elabCoverage : CommandElab := fun stx => do
  let some var := stx[1].isStrLit? | throwUnsupportedSyntax
  let names ← unitNames var
  let listed (i : Nat) : Array Name := stx[i].getSepArgs.map (·.getId)
  let (tlOnly, open_) := (listed 4, listed 8)
  let mut errors : Array MessageData := #[]
  let mut seen : NameSet := {}
  let mut mirrored : Nat := 0
  for full in names do
    let n := full.replacePrefix full.getRoot .anonymous
    seen := seen.insert n
    let thm := `TlMirror ++ n.appendAfter "_mirror"
    let isListed := tlOnly.contains n || open_.contains n
    match (← getEnv).find? thm with
    | none => unless isListed do errors := errors.push m!"`{n}` is neither mirrored nor listed"
    | some ci =>
      mirrored := mirrored + 1
      if isListed then errors := errors.push m!"`{n}` is mirrored and listed: remove the listing"
      unless ci.type.getUsedConstants.contains full do
        errors := errors.push m!"`{thm}` does not mention `{full}`"
      let bad ← otherAxioms thm
      unless bad.isEmpty do errors := errors.push m!"`{thm}` uses {bad}"
  for n in tlOnly ++ open_ do
    unless seen.contains n do errors := errors.push m!"`{n}` is listed but not in the unit"
  errors := errors ++ (← auditModule)
  unless errors.isEmpty do
    throwError MessageData.joinSep errors.toList "\n"
  logInfo m!"mirror: {mirrored} of {names.size} inductives and definitions mirrored, {tlOnly.size} tl-only, {open_.size} pending"

end TlMirror
