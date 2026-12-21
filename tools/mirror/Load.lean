/- `tl_unit "VAR"` adds the declarations of the `tlc` proof unit named by the environment variable
`VAR` (lean4export NDJSON relative to Init, parsed by `tcb/replay/Replay.lean`) to the environment.
Lean's kernel checks every declaration. The usual auxiliary definitions are generated for the
inductives, so that ordinary Lean code can match on them. -/
import Lean
import Replay

open Lean Meta Elab Command

namespace TlMirror

/-- Kernel-check `d` and add it. -/
def add (d : Declaration) (what : Name) : CoreM Unit := do
  match (← getEnv).addDeclCore 0 (cancelTk? := none) (maxRecDepth := 4096) d with
  | .ok env => setEnv env
  | .error e => throwError "kernel rejected `{what}`: {e.toMessageData (← getOptions)}"

def addUnitDecl : Tcb.Replay.ParsedDecl → MetaM Unit
  | .induct types ctors _ => do
    let some first := types.head? | throwError "empty inductive block"
    let mut rest := ctors
    let mut block : List InductiveType := []
    for t in types do
      let mine := rest.take t.ctors.length
      rest := rest.drop t.ctors.length
      block := block ++ [{ name := t.name, type := t.type,
                           ctors := mine.map fun k => { name := k.name, type := k.type } }]
    add (.inductDecl first.levelParams first.numParams block false) first.name
    -- as Lean's own elaborator does: compile the types, then build the auxiliary definitions, in
    -- its order; `injection` and `cases` on constructor equalities rely on them
    compileDecls (block.map (·.name)).toArray
    for t in types do
      mkCasesOn t.name
      mkRecOn t.name
      mkCtorIdx t.name
      mkCtorElim t.name
      mkNoConfusion t.name
      mkBelow t.name
    for t in types do
      mkBRecOn t.name
  | .defn v => add (.defnDecl v) v.name
  | .thm v => add (.thmDecl v) v.name
  | .opaqueD v => add (.opaqueDecl v) v.name
  | .axiomD v => throwError "the unit declares the axiom `{v.name}`"
  | .quot v => throwError "the unit declares the quotient constant `{v.name}`"

syntax (name := tlUnit) "tl_unit " str : command

@[command_elab tlUnit] def elabTlUnit : CommandElab := fun stx => do
  let some var := stx[1].isStrLit? | throwUnsupportedSyntax
  let some path ← IO.getEnv var | throwError "the environment variable `{var}` is not set"
  match Tcb.Replay.parseNdjsonStream path (← IO.FS.readBinFile path) with
  | .error e => throwError e
  | .ok ps => liftTermElabM do for d in ps.decls do addUnitDecl d

end TlMirror
