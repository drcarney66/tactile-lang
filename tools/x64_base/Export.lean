/- Base-relative lean4export-3.1.0 writer for the x86_64 base.

   lean --run Export.lean INIT.ndjson OUT.ndjson MODULE,.. CONSTANT,.. [--unit]

   OUT is INIT byte for byte (so its declarations keep their pinned hashes, and every
   consumer of the Init base accepts it) followed by each declaration in the closure of
   the CONSTANTs that INIT does not declare.  Name, level and expression ids continue
   INIT's and no record is written twice (nanoda refuses duplicates).  Declarations are
   written as Lean elaborated them.  Axioms and unsafe or partial declarations outside
   INIT are refused.

   With --unit, OUT is instead a unit to replay on top of INIT (`--base INIT`): a meta
   line and the new declarations, with ids of their own. -/
import Lean
open Lean

namespace X64Base

structure Key where e : Expr
instance : BEq Key := ⟨fun a b => Expr.equal a.e b.e⟩
instance : Hashable Key := ⟨fun a => a.e.hash⟩

structure St where
  env : Environment
  /-- every name, level and expression record written so far, without its id -/
  records : Std.HashMap String Nat := {}
  nextName : Nat := 1
  nextLevel : Nat := 1
  nextExpr : Nat := 0
  -- caches
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  exprs : Std.HashMap Key Nat := {}
  out : Array String := #[]
  done : NameSet := {}
  busy : NameSet := {}
  ndecls : Nat := 0

abbrev M := StateT St IO

def fail {α} (msg : String) : M α := throw <| IO.userError msg

/-! ## What INIT already has -/

def readInit (text : String) (st : St) : IO St := do
  let mut st := st
  let mut names : Array Name := #[.anonymous]
  let nat (j : Json) (k : String) : IO Nat := IO.ofExcept (j.getObjValAs? Nat k)
  let name (names : Array Name) (j : Json) : IO Name := do
    let i ← nat j "name"
    let some n := names[i]? | throw <| IO.userError s!"INIT: unknown name id {i}"
    return n
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let j ← IO.ofExcept (Json.parse line)
    let .obj kvs := j | throw <| IO.userError "INIT: not an object"
    let record (idKey : String) (i next : Nat) : IO String := do
      unless i == next do throw <| IO.userError s!"INIT: {idKey} {i} where {next} was expected"
      return (Json.obj (kvs.erase idKey)).compress
    if let .ok i := j.getObjValAs? Nat "in" then
      st := { st with records := st.records.insert (← record "in" i st.nextName) i, nextName := i + 1 }
      if let .ok s := j.getObjVal? "str" then
        names := names.push (.str names[← nat s "pre"]! (← IO.ofExcept (s.getObjValAs? String "str")))
      else
        let s ← IO.ofExcept (j.getObjVal? "num")
        names := names.push (.num names[← nat s "pre"]! (← nat s "i"))
    else if let .ok i := j.getObjValAs? Nat "il" then
      st := { st with records := st.records.insert (← record "il" i st.nextLevel) i, nextLevel := i + 1 }
    else if let .ok i := j.getObjValAs? Nat "ie" then
      st := { st with records := st.records.insert (← record "ie" i st.nextExpr) i, nextExpr := i + 1 }
    else
      for k in ["def", "thm", "axiom", "opaque", "quot"] do
        if let .ok d := j.getObjVal? k then st := { st with done := st.done.insert (← name names d) }
      if let .ok ind := j.getObjVal? "inductive" then
        for k in ["types", "ctors", "recs"] do
          for d in ← IO.ofExcept (ind.getObjValAs? (Array Json) k) do
            st := { st with done := st.done.insert (← name names d) }
  return st

/-! ## Writing -/

def line (j : Json) : M Unit := modify fun s => { s with out := s.out.push j.compress }

/-- The id of the record `{tag: payload}`, writing it with the next id if it is new. -/
def record (idKey : String) (next : St → Nat) (bump : St → St) (tag : String) (payload : Json) :
    M Nat := do
  let content := (Json.mkObj [(tag, payload)]).compress
  if let some i := (← get).records[content]? then return i
  let i := next (← get)
  line (Json.mkObj [(idKey, toJson i), (tag, payload)])
  modify fun s => bump { s with records := s.records.insert content i }
  return i

def nameRecord := record "in" (·.nextName) (fun s => { s with nextName := s.nextName + 1 })
def levelRecord := record "il" (·.nextLevel) (fun s => { s with nextLevel := s.nextLevel + 1 })
def exprRecord := record "ie" (·.nextExpr) (fun s => { s with nextExpr := s.nextExpr + 1 })

partial def nameId (n : Name) : M Nat := do
  if let some i := (← get).names[n]? then return i
  let i ← match n with
    | .anonymous => pure 0
    | .str p s => nameRecord "str" (Json.mkObj [("pre", toJson (← nameId p)), ("str", toJson s)])
    | .num p k => nameRecord "num" (Json.mkObj [("pre", toJson (← nameId p)), ("i", toJson k)])
  modify fun st => { st with names := st.names.insert n i }
  return i

partial def levelId (l : Level) : M Nat := do
  if let some i := (← get).levels[l]? then return i
  let i ← match l with
    | .zero => pure 0
    | .succ a => levelRecord "succ" (toJson (← levelId a))
    | .max a b => levelRecord "max" (toJson [← levelId a, ← levelId b])
    | .imax a b => levelRecord "imax" (toJson [← levelId a, ← levelId b])
    | .param n => levelRecord "param" (toJson (← nameId n))
    | .mvar _ => fail "level metavariable"
  modify fun st => { st with levels := st.levels.insert l i }
  return i

def biStr : BinderInfo → String
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"

partial def exprId (e : Expr) : M Nat := do
  if let .mdata _ b := e then return ← exprId b
  if let some i := (← get).exprs[(⟨e⟩ : Key)]? then return i
  let binding (tag : String) (n : Name) (t b : Expr) (bi : BinderInfo) : M Nat := do
    let ni ← nameId n; let ti ← exprId t; let bdi ← exprId b
    exprRecord tag (Json.mkObj [("name", toJson ni), ("type", toJson ti), ("body", toJson bdi),
      ("binderInfo", toJson (biStr bi))])
  let i ← match e with
    | .bvar k => exprRecord "bvar" (toJson k)
    | .sort l => exprRecord "sort" (toJson (← levelId l))
    | .const n us =>
      let ni ← nameId n; let ls ← us.mapM levelId
      exprRecord "const" (Json.mkObj [("name", toJson ni), ("us", toJson ls)])
    | .app f a =>
      let fi ← exprId f; let ai ← exprId a
      exprRecord "app" (Json.mkObj [("fn", toJson fi), ("arg", toJson ai)])
    | .lam n t b bi => binding "lam" n t b bi
    | .forallE n t b bi => binding "forallE" n t b bi
    | .letE n t v b nd =>
      let ni ← nameId n; let ti ← exprId t; let vi ← exprId v; let bdi ← exprId b
      exprRecord "letE" (Json.mkObj [("name", toJson ni), ("type", toJson ti), ("value", toJson vi),
        ("body", toJson bdi), ("nondep", toJson nd)])
    | .proj s idx b =>
      let si ← nameId s; let bdi ← exprId b
      exprRecord "proj" (Json.mkObj [("typeName", toJson si), ("idx", toJson idx), ("struct", toJson bdi)])
    | .lit (.natVal v) => exprRecord "natVal" (toJson (toString v))
    | .lit (.strVal s) => exprRecord "strVal" (toJson s)
    | _ => fail s!"unexpected expression {e}"
  modify fun st => { st with exprs := st.exprs.insert ⟨e⟩ i }
  return i

/-- Constants and projected structures in `e`. -/
def usedIn (e : Expr) : Array Name := Id.run do
  let mut acc : NameSet := {}
  let mut arr : Array Name := #[]
  let mut visited : Std.HashSet Key := {}
  let mut stack := #[e]
  while !stack.isEmpty do
    let x := stack.back!; stack := stack.pop
    if visited.contains ⟨x⟩ then continue
    visited := visited.insert ⟨x⟩
    match x with
    | .const n _ => if !acc.contains n then acc := acc.insert n; arr := arr.push n
    | .app f a => stack := (stack.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push t).push b
    | .letE _ t v b _ => stack := ((stack.push t).push v).push b
    | .mdata _ b => stack := stack.push b
    | .proj s _ b =>
      if !acc.contains s then acc := acc.insert s; arr := arr.push s
      stack := stack.push b
    | _ => pure ()
  return arr

def nameIds (l : List Name) : M Json := return toJson (← l.mapM nameId)

def hdr (ci : ConstantInfo) : M (List (String × Json)) := do
  let n ← nameId ci.name
  let ps ← nameIds ci.levelParams
  let t ← exprId ci.type
  return [("name", toJson n), ("levelParams", ps), ("type", toJson t)]

def hintsJson : ReducibilityHints → Json
  | .opaque => "opaque" | .abbrev => "abbrev"
  | .regular h => Json.mkObj [("regular", toJson h.toNat)]

def decl (kind : String) (fields : Json) : M Unit := do
  line (Json.mkObj [(kind, fields)])
  modify fun s => { s with ndecls := s.ndecls + 1 }

/-- Write `c` after everything it mentions. -/
partial def emit (c : Name) : M Unit := do
  if (← get).done.contains c then return
  if (← get).busy.contains c then fail s!"dependency cycle at {c}"
  let some ci := (← get).env.find? c | fail s!"unknown constant {c}"
  -- a constructor or recursor is written by its inductive block
  match ci with
  | .ctorInfo v => emit v.induct; return
  | .recInfo v => emit (v.all.headD c); return
  | .inductInfo v => if v.all.headD c != c then emit (v.all.headD c); return
  | .axiomInfo _ => fail s!"axiom outside INIT: {c}"
  | .quotInfo _ => fail s!"quotient constant outside INIT: {c}"
  | _ => pure ()
  modify fun s => { s with busy := s.busy.insert c }
  let deps (es : List Expr) : M Unit := do
    for e in es do
      for d in usedIn e do if d != c then emit d
  match ci with
  | .defnInfo v =>
    unless v.safety matches .safe do fail s!"unsafe or partial definition: {c}"
    deps [v.type, v.value]
    let h ← hdr ci; let vi ← exprId v.value; let al ← nameIds v.all
    decl "def" (Json.mkObj (h ++ [("value", toJson vi), ("hints", hintsJson v.hints),
      ("safety", "safe"), ("all", al)]))
  | .thmInfo v =>
    deps [v.type, v.value]
    let h ← hdr ci; let vi ← exprId v.value; let al ← nameIds [c]
    decl "thm" (Json.mkObj (h ++ [("value", toJson vi), ("all", al)]))
  | .opaqueInfo v =>
    if v.isUnsafe then fail s!"unsafe opaque: {c}"
    deps [v.type, v.value]
    let h ← hdr ci; let vi ← exprId v.value; let al ← nameIds [c]
    decl "opaque" (Json.mkObj (h ++ [("value", toJson vi), ("isUnsafe", false), ("all", al)]))
  | .inductInfo v0 =>
    let env := (← get).env
    let mut types : List InductiveVal := []
    let mut ctors : List ConstructorVal := []
    for t in v0.all do
      let some (.inductInfo ti) := env.find? t | fail s!"missing inductive {t}"
      if ti.isUnsafe then fail s!"unsafe inductive: {t}"
      types := types ++ [ti]
      for k in ti.ctors do
        let some (.ctorInfo ki) := env.find? k | fail s!"missing constructor {k}"
        ctors := ctors ++ [ki]
    let block : NameSet := (v0.all ++ ctors.map (·.name)).foldl (·.insert ·) {}
    for e in types.map (·.type) ++ ctors.map (·.type) do
      for d in usedIn e do if !block.contains d then emit d
    let recNames := v0.all.map (Name.str · "rec")
      ++ (List.range v0.numNested).map (fun i => Name.str c s!"rec_{i+1}")
    let mut recs : List RecursorVal := []
    for r in recNames do
      let some (.recInfo ri) := env.find? r | fail s!"missing recursor {r}"
      recs := recs ++ [ri]
    let tj ← types.mapM fun t => do
      let h ← hdr (.inductInfo t); let al ← nameIds t.all; let cs ← nameIds t.ctors
      return Json.mkObj (h ++ [("numParams", toJson t.numParams), ("numIndices", toJson t.numIndices),
        ("all", al), ("ctors", cs), ("numNested", toJson t.numNested), ("isRec", toJson t.isRec),
        ("isUnsafe", false), ("isReflexive", toJson t.isReflexive)])
    let cj ← ctors.mapM fun k => do
      let h ← hdr (.ctorInfo k); let ind ← nameId k.induct
      return Json.mkObj (h ++ [("induct", toJson ind), ("cidx", toJson k.cidx),
        ("numParams", toJson k.numParams), ("numFields", toJson k.numFields), ("isUnsafe", false)])
    let rj ← recs.mapM fun r => do
      let h ← hdr (.recInfo r); let al ← nameIds r.all
      let rules ← r.rules.mapM fun rl => do
        let cn ← nameId rl.ctor; let rhs ← exprId rl.rhs
        return Json.mkObj [("ctor", toJson cn), ("nfields", toJson rl.nfields), ("rhs", toJson rhs)]
      return Json.mkObj (h ++ [("all", al), ("numParams", toJson r.numParams),
        ("numIndices", toJson r.numIndices), ("numMotives", toJson r.numMotives),
        ("numMinors", toJson r.numMinors), ("rules", Json.arr rules.toArray), ("k", toJson r.k),
        ("isUnsafe", false)])
    decl "inductive" (Json.mkObj [("types", Json.arr tj.toArray), ("ctors", Json.arr cj.toArray),
      ("recs", Json.arr rj.toArray)])
    modify fun s => { s with done := (block.toList ++ recNames).foldl (·.insert ·) s.done }
  | _ => fail s!"unexpected constant {c}"
  modify fun s => { s with done := s.done.insert c, busy := s.busy.erase c }

def splitNames (arg : String) : List Name :=
  (arg.splitOn ",").filter (!·.isEmpty) |>.map String.toName

end X64Base

open X64Base in
def main (args : List String) : IO Unit := do
  let (args, unit) := (args.filter (· != "--unit"), args.contains "--unit")
  let [init, out, mods, roots] := args
    | throw <| IO.userError "usage: Export.lean INIT.ndjson OUT.ndjson MODULE,.. CONSTANT,.. [--unit]"
  initSearchPath (← findSysroot)
  let env ← importModules ((splitNames mods).eraseDups.toArray.map fun m => { module := m }) {}
  let text ← IO.FS.readFile init
  unless text.endsWith "\n" do throw <| IO.userError "INIT does not end with a newline"
  let mut st ← readInit text { env }
  let inInit := st.done.toList.length
  let mut head := text
  if unit then
    st := { env, done := st.done }
    head := (text.splitOn "\n").head! ++ "\n"
  let (_, s) ← (for r in splitNames roots do emit r).run st
  IO.FS.writeFile out (head ++ "\n".intercalate s.out.toList ++ "\n")
  IO.println s!"init_consts={inInit} new_records={s.out.size} new_decls={s.ndecls}"
