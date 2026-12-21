/- The text of everything of this repository that the meaning of a constant rests on: one
   line `name<TAB>rendering` per definition (type and body) and inductive type (type and
   constructor types), sorted by name. Theorems are left out, proofs carry no meaning;
   binder names too. Lean's own constants are pinned by the toolchain and the base.

   lean --run Golden.lean MODULE CONSTANT -/
import Lean
open Lean

partial def render : Expr → String
  | .bvar i => s!"#{i}"
  | .sort l => s!"(Sort {l})"
  | .const n us => s!"{n}{us}"
  | .app f a => s!"({render f} {render a})"
  | .lam _ t b _ => s!"(fun {render t} => {render b})"
  | .forallE _ t b _ => s!"(forall {render t}, {render b})"
  | .letE _ t v b _ => s!"(let {render t} := {render v}; {render b})"
  | .lit (.natVal v) => s!"{v}"
  | .lit (.strVal s) => s!"{repr s}"
  | .proj s i e => s!"(proj {s} {i} {render e})"
  | .mdata _ e => render e
  | e => s!"(?{e})"

def ours (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    m == `SumSpec || (`machine).isPrefixOf m || (`pcb).isPrefixOf m
  | none => false

/-- What `n` means: the terms to render, and further constants to follow. -/
def parts (env : Environment) (n : Name) : Option (String × List Expr × List Name) :=
  match env.find? n with
  | some (.defnInfo v) => some ("def", [v.type, v.value], [])
  | some (.opaqueInfo v) => some ("opaque", [v.type], [])
  | some (.inductInfo v) =>
    some ("inductive", v.type :: v.ctors.filterMap (fun c => (env.find? c).map (·.type)), v.all)
  | some (.ctorInfo v) => some ("ctor", [], [v.induct])
  | some (.recInfo v) => some ("rec", [], v.all)
  | some (.axiomInfo v) => some ("axiom", [v.type], [])
  | some (.quotInfo v) => some ("quot", [v.type], [])
  | some (.thmInfo _) => none
  | none => none

def main (args : List String) : IO Unit := do
  let [module, root] := args | throw <| IO.userError "usage: Golden.lean MODULE CONSTANT"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := module.toName }] {}
  unless env.contains root.toName do throw <| IO.userError s!"no constant {root}"
  let mut seen : NameSet := {}
  let mut lines : Array (String × String) := #[]
  let mut todo := #[root.toName]
  while !todo.isEmpty do
    let n := todo.back!; todo := todo.pop
    if seen.contains n || !ours env n then continue
    seen := seen.insert n
    let some (kind, es, more) := parts env n | continue
    if kind == "def" || kind == "opaque" || kind == "inductive" || kind == "axiom" then
      lines := lines.push (n.toString, s!"{kind} {" | ".intercalate (es.map render)}")
    for e in es do todo := todo ++ e.getUsedConstants
    todo := todo ++ more.toArray
  for (n, text) in lines.qsort (fun a b => a.1 < b.1) do
    IO.println s!"{n}\t{text}"
