import Lean

/-! Minimal lean4export 3.1.0 writer for the kernel fuzzer (`tools/fuzz-kernel/kernel.py`).

`exportUnits out base roots` writes, for each root name, a self-contained unit stream with the
root's dependency closure, leaving out constants named in `base` (the pinned Init closure, which
every checker loads first). Roots that failed to elaborate are skipped.

With `forceSafe` the `isUnsafe` flags are written as `false`: an `unsafe inductive` then exports as a
safe non-positive inductive with its Lean-derived recursor, which every kernel must refuse. -/

open Lean

namespace FuzzExport

structure St where
  names : Std.HashMap Name Nat := Std.HashMap.ofList [(Name.anonymous, 0)]
  levels : Std.HashMap Level Nat := Std.HashMap.ofList [(Level.zero, 0)]
  exprs : Std.HashMap Expr Nat := {}
  lines : Array String := #[]
  visited : NameSet := {}

structure Ctx where
  env : Environment
  base : NameSet
  forceSafe : Bool

abbrev M := ReaderT Ctx (StateT St (Except String))

def emit (line : String) : M Unit := modify fun s => { s with lines := s.lines.push line }

def js (s : String) : String := Json.compress (Json.str s)
def jl (xs : List Nat) : String := "[" ++ ",".intercalate (xs.map toString) ++ "]"
def jb (b : Bool) : String := if b then "true" else "false"

partial def nameId (n : Name) : M Nat := do
  if let some i := (← get).names[n]? then return i
  let line ← match n with
    | .anonymous => pure none
    | .str p s => let pi ← nameId p; pure (some (fun (i : Nat) => s!"\{\"in\":{i},\"str\":\{\"pre\":{pi},\"str\":{js s}}}"))
    | .num p k => let pi ← nameId p; pure (some (fun (i : Nat) => s!"\{\"in\":{i},\"num\":\{\"i\":{k},\"pre\":{pi}}}"))
  let i := (← get).names.size
  modify fun s => { s with names := s.names.insert n i }
  if let some f := line then emit (f i)
  return i

partial def levelId (l : Level) : M Nat := do
  if let some i := (← get).levels[l]? then return i
  let body ← match l with
    | .zero => pure "\"succ\":0"
    | .succ a => pure s!"\"succ\":{← levelId a}"
    | .max a b => let x ← levelId a; let y ← levelId b; pure s!"\"max\":[{x},{y}]"
    | .imax a b => let x ← levelId a; let y ← levelId b; pure s!"\"imax\":[{x},{y}]"
    | .param n => pure s!"\"param\":{← nameId n}"
    | .mvar _ => throw "level mvar"
  let i := (← get).levels.size
  modify fun s => { s with levels := s.levels.insert l i }
  emit s!"\{\"il\":{i},{body}}"
  return i

def biName : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

partial def exprId (e : Expr) : M Nat := do
  let e := e.consumeMData
  if let some i := (← get).exprs[e]? then return i
  let body ← match e with
    | .bvar k => pure s!"\"bvar\":{k}"
    | .sort l => pure s!"\"sort\":{← levelId l}"
    | .const n us => do
      let x ← nameId n
      let ls ← us.mapM levelId
      pure s!"\"const\":\{\"name\":{x},\"us\":{jl ls}}"
    | .app f a => let x ← exprId f; let y ← exprId a; pure s!"\"app\":\{\"arg\":{y},\"fn\":{x}}"
    | .lam n t b bi | .forallE n t b bi => do
      let x ← nameId n; let y ← exprId t; let z ← exprId b
      let tag := if e.isLambda then "lam" else "forallE"
      pure s!"\"{tag}\":\{\"binderInfo\":\"{biName bi}\",\"body\":{z},\"name\":{x},\"type\":{y}}"
    | .letE n t v b nd => do
      let x ← nameId n; let y ← exprId t; let z ← exprId v; let w ← exprId b
      pure s!"\"letE\":\{\"body\":{w},\"name\":{x},\"nondep\":{jb nd},\"type\":{y},\"value\":{z}}"
    | .proj tn k s => do
      let x ← nameId tn; let y ← exprId s
      pure s!"\"proj\":\{\"idx\":{k},\"struct\":{y},\"typeName\":{x}}"
    | .lit (.natVal v) => pure s!"\"natVal\":\"{v}\""
    | .lit (.strVal v) => pure s!"\"strVal\":{js v}"
    | .mdata .. | .fvar .. | .mvar .. => throw s!"unexportable expression"
  let i := (← get).exprs.size
  modify fun s => { s with exprs := s.exprs.insert e i }
  emit s!"\{\"ie\":{i},{body}}"
  return i

def header (n : Name) (lps : List Name) (ty : Expr) : M (Nat × String × Nat) := do
  let x ← nameId n
  let ls ← lps.mapM nameId
  let t ← exprId ty
  return (x, jl ls, t)

def namesJ (ns : List Name) : M String := do return jl (← ns.mapM nameId)

def hintsJ : ReducibilityHints → String
  | .opaque => "\"opaque\""
  | .abbrev => "\"abbrev\""
  | .regular h => s!"\{\"regular\":{h}}"

partial def visit (n : Name) : M Unit := do
  if (← get).visited.contains n || (← read).base.contains n then return
  let env := (← read).env
  let force := (← read).forceSafe
  let some ci := env.find? n | throw s!"missing constant {n}"
  let mark (ns : List Name) : M Unit := modify fun s => { s with visited := ns.foldl (·.insert ·) s.visited }
  let deps (e : Expr) : M Unit := e.getUsedConstants.forM visit
  match ci with
  | .axiomInfo v => throw s!"axiom {v.name}"
  | .defnInfo v =>
    mark [n]; deps v.type; deps v.value
    let (x, ls, t) ← header n v.levelParams v.type
    let val ← exprId v.value
    let safety := match v.safety with
      | .safe => "safe" | .unsafe => (if force then "safe" else "unsafe") | .partial => "partial"
    emit s!"\{\"def\":\{\"all\":{← namesJ [n]},\"hints\":{hintsJ v.hints},\"levelParams\":{ls},\"name\":{x},\"safety\":\"{safety}\",\"type\":{t},\"value\":{val}}}"
  | .thmInfo v =>
    mark [n]; deps v.type; deps v.value
    let (x, ls, t) ← header n v.levelParams v.type
    let val ← exprId v.value
    emit s!"\{\"thm\":\{\"all\":{← namesJ [n]},\"levelParams\":{ls},\"name\":{x},\"type\":{t},\"value\":{val}}}"
  | .opaqueInfo v =>
    mark [n]; deps v.type; deps v.value
    let (x, ls, t) ← header n v.levelParams v.type
    let val ← exprId v.value
    emit s!"\{\"opaque\":\{\"all\":{← namesJ [n]},\"isUnsafe\":{jb (v.isUnsafe && !force)},\"levelParams\":{ls},\"name\":{x},\"type\":{t},\"value\":{val}}}"
  | .quotInfo _ =>
    let qs : List Name := [`Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
    mark qs
    for q in qs do
      let some (.quotInfo v) := env.find? q | throw "quot"
      deps v.type
      let (x, ls, t) ← header q v.levelParams v.type
      let kind := match v.kind with | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
      emit s!"\{\"quot\":\{\"kind\":\"{kind}\",\"levelParams\":{ls},\"name\":{x},\"type\":{t}}}"
  | .ctorInfo v => visit v.induct
  | .recInfo v => visit v.all.head!
  | .inductInfo v =>
    let types := v.all
    let ivs ← types.mapM fun t => do
      let some (.inductInfo i) := env.find? t | throw "inductive"
      pure i
    let ctorNames := ivs.flatMap (·.ctors)
    let nested := v.numNested
    let recNames := types.map (Name.str · "rec") ++ (List.range nested).map (fun i => Name.str types.head! s!"rec_{i + 1}")
    mark (types ++ ctorNames ++ recNames)
    let cvs ← ctorNames.mapM fun c => do
      let some (.ctorInfo c) := env.find? c | throw "ctor"
      pure c
    let rvs ← recNames.mapM fun r => do
      let some (.recInfo r) := env.find? r | throw s!"recursor {r}"
      pure r
    ivs.forM fun i => deps i.type
    cvs.forM fun c => deps c.type
    rvs.forM fun r => do
      deps r.type
      r.rules.forM fun rl => deps rl.rhs
    let tjs ← ivs.mapM fun i => do
      let (x, ls, t) ← header i.name i.levelParams i.type
      pure s!"\{\"all\":{← namesJ i.all},\"ctors\":{← namesJ i.ctors},\"isRec\":{jb i.isRec},\"isReflexive\":{jb i.isReflexive},\"isUnsafe\":{jb (i.isUnsafe && !force)},\"levelParams\":{ls},\"name\":{x},\"numIndices\":{i.numIndices},\"numNested\":{i.numNested},\"numParams\":{i.numParams},\"type\":{t}}"
    let cjs ← cvs.mapM fun c => do
      let (x, ls, t) ← header c.name c.levelParams c.type
      pure s!"\{\"cidx\":{c.cidx},\"induct\":{← nameId c.induct},\"isUnsafe\":{jb (c.isUnsafe && !force)},\"levelParams\":{ls},\"name\":{x},\"numFields\":{c.numFields},\"numParams\":{c.numParams},\"type\":{t}}"
    let rjs ← rvs.mapM fun r => do
      let (x, ls, t) ← header r.name r.levelParams r.type
      let rules ← r.rules.mapM fun rl => do
        pure s!"\{\"ctor\":{← nameId rl.ctor},\"nfields\":{rl.nfields},\"rhs\":{← exprId rl.rhs}}"
      pure s!"\{\"all\":{← namesJ r.all},\"isUnsafe\":{jb (r.isUnsafe && !force)},\"k\":{jb r.k},\"levelParams\":{ls},\"name\":{x},\"numIndices\":{r.numIndices},\"numMinors\":{r.numMinors},\"numMotives\":{r.numMotives},\"numParams\":{r.numParams},\"rules\":[{",".intercalate rules}],\"type\":{t}}"
    emit s!"\{\"inductive\":\{\"ctors\":[{",".intercalate cjs}],\"recs\":[{",".intercalate rjs}],\"types\":[{",".intercalate tjs}]}}"

def meta_ : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"\",\"version\":\"4.35.0\"}}}"

def unitFor (env : Environment) (base : NameSet) (forceSafe : Bool) (roots : List Name) : Except String String := do
  let ctx : Ctx := { env, base, forceSafe }
  let (_, st) ← (roots.forM visit).run ctx |>.run {}
  return "\n".intercalate (meta_ :: st.lines.toList) ++ "\n"

/-- Writes `out/<k>.ndjson` for the k-th group of roots; groups with a missing root are skipped. -/
def exportUnits (out : String) (basePath : String) (groups : List (Bool × List Name)) : CoreM Unit := do
  let env ← getEnv
  let baseText ← IO.FS.readFile basePath
  let base : NameSet := baseText.splitOn "\n" |>.foldl (fun s l => if l.isEmpty then s else s.insert l.toName) {}
  let mut k := 0
  for (forceSafe, roots) in groups do
    if roots.all env.contains then
      match unitFor env base forceSafe roots with
      | .ok text => IO.FS.writeFile s!"{out}/{k}.ndjson" text
      | .error e => IO.println s!"export {k} {roots}: {e}"
    k := k + 1

end FuzzExport
