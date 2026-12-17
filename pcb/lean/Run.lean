/-
  pcb/lean/Run.lean
  Tactile Core Calculus (L2 `pcb`): Fuel-Indexed Block Evaluator & Metatheory.

  - `Out`: finished run outcome (`Ret`, `Trapped`, `Exhausted`, `Stuck`).
  - Single tagged `Nat.rec` fuel evaluator `runCore` projecting `run_fun`,
    `run_block`, and `run_insts`, storing block environments (parameters followed
    by instruction results) in a fixed-depth 16-way `Radix D.Val`.
  - Full machine-checked proofs of `run_mono`, `run_det` (same-fuel and cross-fuel),
    and per-instruction / per-terminator unfolding equations.

  Zero nested inductives, zero `sorry`, zero `axiom`, zero `partial`/`unsafe`.
-/

import pcb.lean.Blk

namespace Pcb
noncomputable section

/-! ## Run Outcomes & Block Environment Helpers -/

/-- Terminal outcome of a finished run (`None` from `run_fun` means out of fuel). -/
inductive Out (D : Dialect) : Type where
  | Ret       : List D.Val → D.St → Out D
  | Trapped   : TrapCode → Out D
  | Exhausted : Out D
  | Stuck     : Out D

/-- Total number of result slots produced by a block's straight-line instruction list. -/
def countBlockRes {D : Dialect} : List (Inst D × List D.Ty) → Nat
  | [] => 0
  | (_, resTys) :: rest => resTys.length + countBlockRes rest

/-- Read a block-local operand from `env: Radix D.Val` (`0..numParams-1` are parameters,
    `numParams..numParams+numRes-1` are instruction results in order). -/
def evalOpnd {D : Dialect} (numParams numRes : Nat) (env : Radix D.Val) : Opnd D → Option D.Val
  | .Param k => if natBlt k numParams then env.get k else none
  | .Res k   => if natBlt k numRes then env.get (numParams + k) else none
  | .Lit v   => some v

/-- Evaluate a list of operands left-to-right against the block's `Radix` environment. -/
def evalOpnds {D : Dialect} (numParams numRes : Nat) (env : Radix D.Val) :
    List (Opnd D) → Option (List D.Val)
  | [] => some []
  | o :: os =>
    match evalOpnd numParams numRes env o with
    | none => none
    | some v =>
      match evalOpnds numParams numRes env os with
      | none => none
      | some vs => some (v :: vs)

/-- Insert instruction results sequentially into the block's fixed-depth `Radix` environment. -/
def bindResults {D : Dialect} (envDepth : Nat) : Nat → List D.Val → Radix D.Val → Radix D.Val
  | _, [], env => env
  | slot, v :: vs, env => bindResults envDepth (slot + 1) vs (env.putDepth envDepth slot v)

/-- Locate the site id mapped to program point `pt` in `fd.sites` (spec-only, invoked on trap; direct `@Tree.rec`). -/
def findSite (sites : Tree Nat Pt) (pt : Pt) : Option Nat :=
  @Tree.rec Nat Pt (fun _ => Option Nat)
    none
    (fun _ siteId sitePt _ ihL ihR =>
      match ihL with
      | some s => some s
      | none =>
        match Pt.beq sitePt pt with
        | true => some siteId
        | false => ihR)
    sites

/-- Pack a program point `(blk, at)` into a `Nat` key (`blk <<< 32 + at`). -/
@[inline] def packPt (pt : Pt) : Nat :=
  Nat.shiftLeft pt.blk 32 + pt.«at»

/-- Verify in one O(|sites| log |sites|) pass that `ptIdx : Tree Nat Nat` is an exact reverse
    index of `sites : Tree Nat Pt`. -/
def sitesIndexOk (sites : Tree Nat Pt) (ptIdx : Tree Nat Nat) : Bool :=
  sites.all (fun sId pt =>
    match ptIdx.getNat (packPt pt), sites.getNat sId with
    | some sId', some pt' => Nat.beq sId' sId && Pt.beq pt' pt
    | _, _ => false)

/-- O(log |sites|) verified reverse lookup `pt ↦ siteId` backed by `sitesIndexOk`. -/
@[inline] def lookupSiteFast (sites : Tree Nat Pt) (ptIdx : Tree Nat Nat) (pt : Pt) : Option Nat :=
  match ptIdx.getNat (packPt pt) with
  | none => none
  | some sId =>
    match sites.getNat sId with
    | some pt' => if Pt.beq pt' pt then some sId else none
    | none => none

private theorem pt_eq_of_beq {a b : Pt} (h : Pt.beq a b = true) : a = b := by
  cases a with | mk ab aa =>
  cases b with | mk bb ba =>
  unfold Pt.beq at h
  cases h1 : Nat.beq ab bb with
  | false => rw [h1] at h; nomatch h
  | true =>
    rw [h1] at h; dsimp only at h
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h]

private theorem findSite_node (l : Tree Nat Pt) (k : Nat) (v : Pt) (r : Tree Nat Pt) (pt : Pt) :
    findSite (.node l k v r) pt =
      (match findSite l pt with
       | some s => some s
       | none => match Pt.beq v pt with | true => some k | false => findSite r pt) := rfl

private theorem findSite_some_of_getNat {sites : Tree Nat Pt} {sId : Nat} {pt : Pt}
    (hGet : sites.getNat sId = some pt) :
    ∃ sId', findSite sites pt = some sId' := by
  induction sites with
  | leaf => nomatch hGet
  | node l k v r ihL ihR =>
    rw [findSite_node]
    cases hL : findSite l pt with
    | some s => exact ⟨s, rfl⟩
    | none =>
      rw [Tree.getNat, Tree.getBy_node] at hGet
      cases hEq : Nat.beq sId k with
      | true =>
        rw [hEq] at hGet; injection hGet with hv; subst hv
        have hPt : Pt.beq v v = true := by
          cases v with | mk b a => simp [Pt.beq]
        rw [hPt]; exact ⟨k, rfl⟩
      | false =>
        rw [hEq] at hGet
        cases hLt : natBlt sId k with
        | true =>
          rw [hLt] at hGet
          rcases ihL hGet with ⟨s, hs⟩
          rw [hL] at hs; nomatch hs
        | false =>
          rw [hLt] at hGet
          cases hPt : Pt.beq v pt with
          | true => exact ⟨k, rfl⟩
          | false => exact ihR hGet

private theorem findSite_mem_all {sites : Tree Nat Pt} {p : Nat → Pt → Bool} {pt : Pt} {sId : Nat}
    (hAll : sites.all p = true) (hFind : findSite sites pt = some sId) :
    p sId pt = true := by
  induction sites with
  | leaf => nomatch hFind
  | node l k v r ihL ihR =>
    rw [Tree.all_node_iff] at hAll
    rcases hAll with ⟨hpkv, hAllL, hAllR⟩
    rw [findSite_node] at hFind
    cases hL : findSite l pt with
    | some s =>
      rw [hL] at hFind; injection hFind with hs; subst hs
      exact ihL hAllL hL
    | none =>
      rw [hL] at hFind
      cases hPt : Pt.beq v pt with
      | true =>
        rw [hPt] at hFind; injection hFind with hs; subst hs
        have hEqPt := pt_eq_of_beq hPt
        subst hEqPt; exact hpkv
      | false =>
        rw [hPt] at hFind
        exact ihR hAllR hFind

theorem lookupSiteFast_eq_findSite {sites : Tree Nat Pt} {ptIdx : Tree Nat Nat}
    (hOk : sitesIndexOk sites ptIdx = true) (pt : Pt) :
    lookupSiteFast sites ptIdx pt = findSite sites pt := by
  cases hF : findSite sites pt with
  | some sId =>
    have hEntry := findSite_mem_all hOk hF
    unfold lookupSiteFast
    cases hIdx : ptIdx.getNat (packPt pt) with
    | none => rw [hIdx] at hEntry; nomatch hEntry
    | some sId' =>
      rw [hIdx] at hEntry
      cases hGet : sites.getNat sId with
      | none => rw [hGet] at hEntry; nomatch hEntry
      | some pt' =>
        rw [hGet] at hEntry
        simp only [Bool.and_eq_true] at hEntry
        have hEqS : sId' = sId := Nat.eq_of_beq_eq_true hEntry.1
        subst hEqS
        dsimp only
        rw [hGet]; dsimp only
        rw [hEntry.2]; rfl
  | none =>
    unfold lookupSiteFast
    cases hIdx : ptIdx.getNat (packPt pt) with
    | none => rfl
    | some sId =>
      dsimp only
      cases hGet : sites.getNat sId with
      | none => rfl
      | some pt' =>
        dsimp only
        cases hPt : Pt.beq pt' pt with
        | false => rfl
        | true =>
          have hEqPt := pt_eq_of_beq hPt
          subst hEqPt
          rcases findSite_some_of_getNat hGet with ⟨s, hs⟩
          rw [hF] at hs; nomatch hs

/-! ## Single Tagged `Nat.rec` Fuel Evaluator (`run_fun`, `run_block`, `run_insts`) -/

/-- Selector tag unifying `run_fun`, `run_block`, and `run_insts` into one `Nat.rec`. -/
inductive RunTag (D : Dialect) : Type where
  | fun_  : FunId → List D.Val → D.St → RunTag D
  | block : FunId → Nat → List D.Val → D.St → RunTag D
  | insts : FunId → Fun D → Nat → Block D →
            Nat → Nat → Nat → Nat → Radix D.Val →
            List (Inst D × List D.Ty) → D.St → RunTag D

/-- Execute a block terminator at fuel `n + 1`, charging one fuel unit via `prev` on block
    transfers and function calls. -/
def runTermStep {D : Dialect} (p : Prog D) (prev : RunTag D → Option (Out D))
    (f : FunId) (fd : Fun D) (b atIdx numParams numRes : Nat)
    (env : Radix D.Val) (term : Term D) (s : D.St) : Option (Out D) :=
  match term with
  | .Jump edge =>
    match evalOpnds numParams numRes env edge.args with
    | none => some .Stuck
    | some edgeVals => prev (.block f edge.to edgeVals s)
  | .Branch cond tEdge fEdge =>
    match evalOpnd numParams numRes env cond with
    | none => some .Stuck
    | some cv =>
      match D.test cv with
      | some true =>
        match evalOpnds numParams numRes env tEdge.args with
        | none => some .Stuck
        | some edgeVals => prev (.block f tEdge.to edgeVals s)
      | some false =>
        match evalOpnds numParams numRes env fEdge.args with
        | none => some .Stuck
        | some edgeVals => prev (.block f fEdge.to edgeVals s)
      | none => some .Stuck
  | .Switch scrut cases dflt =>
    match evalOpnd numParams numRes env scrut with
    | none => some .Stuck
    | some sv =>
      match D.key sv with
      | none => some .Stuck
      | some k =>
        let edge := match cases.getNat k with | some e => e | none => dflt
        match evalOpnds numParams numRes env edge.args with
        | none => some .Stuck
        | some edgeVals => prev (.block f edge.to edgeVals s)
  | .TailCall callee argOpnds =>
    match evalOpnds numParams numRes env argOpnds with
    | none => some .Stuck
    | some callArgs =>
      match callee with
      | .Direct fid => prev (.fun_ fid callArgs s)
      | .Extern eid =>
        match p.externs.get eid with
        | none => some .Stuck
        | some sig =>
          match Nat.beq callArgs.length sig.arity with
          | false => some .Stuck
          | true =>
            match D.extCall eid callArgs s with
            | .Next resVals s' => some (.Ret resVals s')
            | .Trap kind =>
              match findSite fd.sites { blk := b, «at» := atIdx } with
              | some siteId => some (.Trapped { kind := kind, «fun» := f, site := siteId })
              | none => some .Stuck
            | .Exhausted => some .Exhausted
            | .Stuck => some .Stuck
  | .Return retOpnds =>
    match evalOpnds numParams numRes env retOpnds with
    | none => some .Stuck
    | some retVals => some (.Ret retVals s)
  | .Trap code => some (.Trapped code)

/-- Execute straight-line instructions inside one fuel level by structural recursion on `rem`,
    calling `prev` (`fuel - 1`) on function calls. -/
def runInstsStep {D : Dialect} (p : Prog D) (prev : RunTag D → Option (Out D))
    (f : FunId) (fd : Fun D) (b : Nat) (blk : Block D)
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (rem : List (Inst D × List D.Ty)) (s : D.St) : Option (Out D) :=
  match rem with
  | [] => runTermStep p prev f fd b atIdx numParams numRes env blk.term s
  | (inst, resTys) :: rest =>
    match inst with
    | .Op o argOpnds =>
      match evalOpnds numParams numRes env argOpnds with
      | none => some .Stuck
      | some argVals =>
        match D.op o argVals s with
        | .Next resVals s' =>
          match Nat.beq resVals.length resTys.length with
          | false => some .Stuck
          | true =>
            let env' := bindResults envDepth (numParams + numRes) resVals env
            runInstsStep p prev f fd b blk (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
        | .Trap kind =>
          match findSite fd.sites { blk := b, «at» := atIdx } with
          | some siteId => some (.Trapped { kind := kind, «fun» := f, site := siteId })
          | none => some .Stuck
        | .Exhausted => some .Exhausted
        | .Stuck => some .Stuck
    | .Call callee argOpnds =>
      match evalOpnds numParams numRes env argOpnds with
      | none => some .Stuck
      | some argVals =>
        match callee with
        | .Direct fid =>
          match prev (.fun_ fid argVals s) with
          | none => none
          | some (.Ret resVals s') =>
            match Nat.beq resVals.length resTys.length with
            | false => some .Stuck
            | true =>
              let env' := bindResults envDepth (numParams + numRes) resVals env
              runInstsStep p prev f fd b blk (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
          | some (.Trapped code) => some (.Trapped code)
          | some .Exhausted => some .Exhausted
          | some .Stuck => some .Stuck
        | .Extern eid =>
          match p.externs.get eid with
          | none => some .Stuck
          | some sig =>
            match Nat.beq argVals.length sig.arity with
            | false => some .Stuck
            | true =>
              match D.extCall eid argVals s with
              | .Next resVals s' =>
                match Nat.beq resVals.length resTys.length with
                | false => some .Stuck
                | true =>
                  let env' := bindResults envDepth (numParams + numRes) resVals env
                  runInstsStep p prev f fd b blk (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
              | .Trap kind =>
                match findSite fd.sites { blk := b, «at» := atIdx } with
                | some siteId => some (.Trapped { kind := kind, «fun» := f, site := siteId })
                | none => some .Stuck
              | .Exhausted => some .Exhausted
              | .Stuck => some .Stuck
    | .CallInd fnOpnd argOpnds =>
      match evalOpnd numParams numRes env fnOpnd, evalOpnds numParams numRes env argOpnds with
      | some fnVal, some argVals =>
        match D.fnTarget fnVal with
        | none => some .Stuck
        | some fid =>
          match prev (.fun_ fid argVals s) with
          | none => none
          | some (.Ret resVals s') =>
            match Nat.beq resVals.length resTys.length with
            | false => some .Stuck
            | true =>
              let env' := bindResults envDepth (numParams + numRes) resVals env
              runInstsStep p prev f fd b blk (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
          | some (.Trapped code) => some (.Trapped code)
          | some .Exhausted => some .Exhausted
          | some .Stuck => some .Stuck
      | _, _ => some .Stuck

/-- Enter block `b` of `fd` at the current fuel level, initializing its `Radix` environment. -/
@[inline] def enterBlockStep {D : Dialect} (p : Prog D) (prev : RunTag D → Option (Out D))
    (f : FunId) (fd : Fun D) (b : Nat) (ps : List D.Val) (s : D.St) : Option (Out D) :=
  match fd.blocks.getNat b with
  | none => some .Stuck
  | some blk =>
    match Nat.beq ps.length blk.params.length with
    | false => some .Stuck
    | true =>
      let d := Radix.depthFor (ps.length + countBlockRes blk.body)
      let env := Radix.ofListDepth d ps
      runInstsStep p prev f fd b blk 0 ps.length 0 d env blk.body s

/-- One fuel-level dispatch over `RunTag D`. -/
def runStep {D : Dialect} (p : Prog D) (prev : RunTag D → Option (Out D))
    (tag : RunTag D) : Option (Out D) :=
  match tag with
  | .fun_ f args s =>
    match p.funs.get f with
    | none => some .Stuck
    | some fd =>
      match Nat.beq args.length fd.arity with
      | false => some .Stuck
      | true => enterBlockStep p prev f fd fd.entry args s
  | .block f b ps s =>
    match p.funs.get f with
    | none => some .Stuck
    | some fd => enterBlockStep p prev f fd b ps s
  | .insts f fd b blk atIdx numParams numRes envDepth env rem s =>
    runInstsStep p prev f fd b blk atIdx numParams numRes envDepth env rem s

/-- Single tagged `Nat.rec` fuel evaluator for every dialect `D`. -/
def runCore {D : Dialect} (p : Prog D) (n : Nat) : RunTag D → Option (Out D) :=
  @Nat.rec (fun _ => RunTag D → Option (Out D))
    (fun _ => none)
    (fun _ prev => runStep p prev)
    n

/-- Evaluate function `f` in program `p` with fuel `n`, arguments `args`, and state `s`. -/
def run_fun {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (args : List D.Val) (s : D.St) :
    Option (Out D) :=
  runCore p n (.fun_ f args s)

/-- Evaluate block `b` of function `f` in program `p` with fuel `n` and block parameters `ps`. -/
def run_block {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (b : Nat)
    (ps : List D.Val) (s : D.St) : Option (Out D) :=
  runCore p n (.block f b ps s)

/-- Evaluate remaining instructions `rem` of block `blk` with fuel `n` and `Radix` environment `env`. -/
def run_insts {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D) (b : Nat) (blk : Block D)
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (rem : List (Inst D × List D.Ty)) (s : D.St) : Option (Out D) :=
  runCore p n (.insts f fd b blk atIdx numParams numRes envDepth env rem s)

/-! ## Per-Entry, Per-Instruction & Per-Terminator Unfolding Equations -/

@[simp] theorem runCore_zero {D : Dialect} (p : Prog D) (tag : RunTag D) :
    runCore p 0 tag = none := rfl

@[simp] theorem runCore_succ {D : Dialect} (p : Prog D) (n : Nat) (tag : RunTag D) :
    runCore p (n + 1) tag = runStep p (runCore p n) tag := rfl

@[simp] theorem run_fun_zero {D : Dialect} (p : Prog D) (f : FunId) (args : List D.Val) (s : D.St) :
    run_fun p 0 f args s = none := rfl

@[simp] theorem run_block_zero {D : Dialect} (p : Prog D) (f : FunId) (b : Nat)
    (ps : List D.Val) (s : D.St) :
    run_block p 0 f b ps s = none := rfl

@[simp] theorem run_insts_zero {D : Dialect} (p : Prog D) (f : FunId) (fd : Fun D) (b : Nat)
    (blk : Block D) (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (rem : List (Inst D × List D.Ty)) (s : D.St) :
    run_insts p 0 f fd b blk atIdx numParams numRes envDepth env rem s = none := rfl

theorem run_fun_succ {D : Dialect} (p : Prog D) (n : Nat) (f : FunId)
    (args : List D.Val) (s : D.St) :
    run_fun p (n + 1) f args s =
      match p.funs.get f with
      | none => some .Stuck
      | some fd =>
        match Nat.beq args.length fd.arity with
        | false => some .Stuck
        | true => run_block p (n + 1) f fd.entry args s := by
  simp only [run_fun, run_block, runCore_succ, runStep]
  cases p.funs.get f <;> rfl

theorem run_block_succ {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (b : Nat)
    (ps : List D.Val) (s : D.St) :
    run_block p (n + 1) f b ps s =
      match p.funs.get f with
      | none => some .Stuck
      | some fd =>
        match fd.blocks.getNat b with
        | none => some .Stuck
        | some blk =>
          match Nat.beq ps.length blk.params.length with
          | false => some .Stuck
          | true =>
            let d := Radix.depthFor (ps.length + countBlockRes blk.body)
            run_insts p (n + 1) f fd b blk 0 ps.length 0 d (Radix.ofListDepth d ps) blk.body s := rfl

/-! ### Terminator Unfolding Equations (`rem = []`) -/

theorem run_insts_nil_jump {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (params : List D.Ty) (body : List (Inst D × List D.Ty)) (edge : Edge D)
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val) (s : D.St) :
    run_insts p (n + 1) f fd b { params := params, body := body, term := .Jump edge }
      atIdx numParams numRes envDepth env [] s =
      match evalOpnds numParams numRes env edge.args with
      | none => some .Stuck
      | some edgeVals => run_block p n f edge.to edgeVals s := rfl

theorem run_insts_nil_branch {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (params : List D.Ty) (body : List (Inst D × List D.Ty))
    (cond : Opnd D) (tEdge fEdge : Edge D)
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val) (s : D.St) :
    run_insts p (n + 1) f fd b { params := params, body := body, term := .Branch cond tEdge fEdge }
      atIdx numParams numRes envDepth env [] s =
      match evalOpnd numParams numRes env cond with
      | none => some .Stuck
      | some cv =>
        match D.test cv with
        | some true =>
          match evalOpnds numParams numRes env tEdge.args with
          | none => some .Stuck
          | some edgeVals => run_block p n f tEdge.to edgeVals s
        | some false =>
          match evalOpnds numParams numRes env fEdge.args with
          | none => some .Stuck
          | some edgeVals => run_block p n f fEdge.to edgeVals s
        | none => some .Stuck := rfl

theorem run_insts_nil_switch {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (params : List D.Ty) (body : List (Inst D × List D.Ty))
    (scrut : Opnd D) (cases : Tree Nat (Edge D)) (dflt : Edge D)
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val) (s : D.St) :
    run_insts p (n + 1) f fd b { params := params, body := body, term := .Switch scrut cases dflt }
      atIdx numParams numRes envDepth env [] s =
      match evalOpnd numParams numRes env scrut with
      | none => some .Stuck
      | some sv =>
        match D.key sv with
        | none => some .Stuck
        | some k =>
          let edge := match cases.getNat k with | some e => e | none => dflt
          match evalOpnds numParams numRes env edge.args with
          | none => some .Stuck
          | some edgeVals => run_block p n f edge.to edgeVals s := rfl

theorem run_insts_nil_tailcall_direct {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (params : List D.Ty) (body : List (Inst D × List D.Ty))
    (fid : FunId) (argOpnds : List (Opnd D))
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val) (s : D.St) :
    run_insts p (n + 1) f fd b
      { params := params, body := body, term := .TailCall (.Direct fid) argOpnds }
      atIdx numParams numRes envDepth env [] s =
      match evalOpnds numParams numRes env argOpnds with
      | none => some .Stuck
      | some callArgs => run_fun p n fid callArgs s := rfl

theorem run_insts_nil_tailcall_extern {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (params : List D.Ty) (body : List (Inst D × List D.Ty))
    (eid : ExternId) (argOpnds : List (Opnd D))
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val) (s : D.St) :
    run_insts p (n + 1) f fd b
      { params := params, body := body, term := .TailCall (.Extern eid) argOpnds }
      atIdx numParams numRes envDepth env [] s =
      match evalOpnds numParams numRes env argOpnds with
      | none => some .Stuck
      | some callArgs =>
        match p.externs.get eid with
        | none => some .Stuck
        | some sig =>
          match Nat.beq callArgs.length sig.arity with
          | false => some .Stuck
          | true =>
            match D.extCall eid callArgs s with
            | .Next resVals s' => some (.Ret resVals s')
            | .Trap kind =>
              match findSite fd.sites { blk := b, «at» := atIdx } with
              | some siteId => some (.Trapped { kind := kind, «fun» := f, site := siteId })
              | none => some .Stuck
            | .Exhausted => some .Exhausted
            | .Stuck => some .Stuck := rfl

theorem run_insts_nil_return {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (params : List D.Ty) (body : List (Inst D × List D.Ty))
    (retOpnds : List (Opnd D))
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val) (s : D.St) :
    run_insts p (n + 1) f fd b { params := params, body := body, term := .Return retOpnds }
      atIdx numParams numRes envDepth env [] s =
      match evalOpnds numParams numRes env retOpnds with
      | none => some .Stuck
      | some retVals => some (.Ret retVals s) := rfl

theorem run_insts_nil_trap {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (params : List D.Ty) (body : List (Inst D × List D.Ty)) (code : TrapCode)
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val) (s : D.St) :
    run_insts p (n + 1) f fd b { params := params, body := body, term := .Trap code }
      atIdx numParams numRes envDepth env [] s =
      some (.Trapped code) := rfl

/-! ### Instruction Unfolding Equations (`rem = (inst, resTys) :: rest`) -/

theorem run_insts_cons_op {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (blk : Block D) (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (o : D.Op) (argOpnds : List (Opnd D)) (resTys : List D.Ty)
    (rest : List (Inst D × List D.Ty)) (s : D.St) :
    run_insts p (n + 1) f fd b blk atIdx numParams numRes envDepth env
      ((.Op o argOpnds, resTys) :: rest) s =
      match evalOpnds numParams numRes env argOpnds with
      | none => some .Stuck
      | some argVals =>
        match D.op o argVals s with
        | .Next resVals s' =>
          match Nat.beq resVals.length resTys.length with
          | false => some .Stuck
          | true =>
            let env' := bindResults envDepth (numParams + numRes) resVals env
            run_insts p (n + 1) f fd b blk (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
        | .Trap kind =>
          match findSite fd.sites { blk := b, «at» := atIdx } with
          | some siteId => some (.Trapped { kind := kind, «fun» := f, site := siteId })
          | none => some .Stuck
        | .Exhausted => some .Exhausted
        | .Stuck => some .Stuck := rfl

theorem run_insts_cons_call_direct {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (blk : Block D) (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (fid : FunId) (argOpnds : List (Opnd D)) (resTys : List D.Ty)
    (rest : List (Inst D × List D.Ty)) (s : D.St) :
    run_insts p (n + 1) f fd b blk atIdx numParams numRes envDepth env
      ((.Call (.Direct fid) argOpnds, resTys) :: rest) s =
      match evalOpnds numParams numRes env argOpnds with
      | none => some .Stuck
      | some argVals =>
        match run_fun p n fid argVals s with
        | none => none
        | some (.Ret resVals s') =>
          match Nat.beq resVals.length resTys.length with
          | false => some .Stuck
          | true =>
            let env' := bindResults envDepth (numParams + numRes) resVals env
            run_insts p (n + 1) f fd b blk (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
        | some (.Trapped code) => some (.Trapped code)
        | some .Exhausted => some .Exhausted
        | some .Stuck => some .Stuck := rfl

theorem run_insts_cons_call_extern {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (blk : Block D) (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (eid : ExternId) (argOpnds : List (Opnd D)) (resTys : List D.Ty)
    (rest : List (Inst D × List D.Ty)) (s : D.St) :
    run_insts p (n + 1) f fd b blk atIdx numParams numRes envDepth env
      ((.Call (.Extern eid) argOpnds, resTys) :: rest) s =
      match evalOpnds numParams numRes env argOpnds with
      | none => some .Stuck
      | some argVals =>
        match p.externs.get eid with
        | none => some .Stuck
        | some sig =>
          match Nat.beq argVals.length sig.arity with
          | false => some .Stuck
          | true =>
            match D.extCall eid argVals s with
            | .Next resVals s' =>
              match Nat.beq resVals.length resTys.length with
              | false => some .Stuck
              | true =>
                let env' := bindResults envDepth (numParams + numRes) resVals env
                run_insts p (n + 1) f fd b blk (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
            | .Trap kind =>
              match findSite fd.sites { blk := b, «at» := atIdx } with
              | some siteId => some (.Trapped { kind := kind, «fun» := f, site := siteId })
              | none => some .Stuck
            | .Exhausted => some .Exhausted
            | .Stuck => some .Stuck := rfl

theorem run_insts_cons_call_ind {D : Dialect} (p : Prog D) (n : Nat) (f : FunId) (fd : Fun D)
    (b : Nat) (blk : Block D) (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (fnOpnd : Opnd D) (argOpnds : List (Opnd D)) (resTys : List D.Ty)
    (rest : List (Inst D × List D.Ty)) (s : D.St) :
    run_insts p (n + 1) f fd b blk atIdx numParams numRes envDepth env
      ((.CallInd fnOpnd argOpnds, resTys) :: rest) s =
      match evalOpnd numParams numRes env fnOpnd, evalOpnds numParams numRes env argOpnds with
      | some fnVal, some argVals =>
        match D.fnTarget fnVal with
        | none => some .Stuck
        | some fid =>
          match run_fun p n fid argVals s with
          | none => none
          | some (.Ret resVals s') =>
            match Nat.beq resVals.length resTys.length with
            | false => some .Stuck
            | true =>
              let env' := bindResults envDepth (numParams + numRes) resVals env
              run_insts p (n + 1) f fd b blk (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
          | some (.Trapped code) => some (.Trapped code)
          | some .Exhausted => some .Exhausted
          | some .Stuck => some .Stuck
      | _, _ => some .Stuck := rfl

/-! ## Fuel Monotonicity (`run_mono`) & Determinism (`run_det`) -/

private theorem runTermStep_mono {D : Dialect} (p : Prog D)
    {prev1 prev2 : RunTag D → Option (Out D)}
    (hPrev : ∀ tag out, prev1 tag = some out → prev2 tag = some out)
    (f : FunId) (fd : Fun D) (b atIdx numParams numRes : Nat)
    (env : Radix D.Val) (term : Term D) (s : D.St) {out : Out D} :
    runTermStep p prev1 f fd b atIdx numParams numRes env term s = some out →
    runTermStep p prev2 f fd b atIdx numParams numRes env term s = some out := by
  cases term with
  | Jump edge =>
    simp only [runTermStep]
    cases evalOpnds numParams numRes env edge.args <;> dsimp only
    · exact id
    · exact hPrev _ _
  | Branch cond tEdge fEdge =>
    simp only [runTermStep]
    cases evalOpnd numParams numRes env cond with
    | none => exact id
    | some cv =>
      dsimp only
      cases D.test cv with
      | none => exact id
      | some bval =>
        cases bval <;> dsimp only
        · cases evalOpnds numParams numRes env fEdge.args <;> dsimp only
          · exact id
          · exact hPrev _ _
        · cases evalOpnds numParams numRes env tEdge.args <;> dsimp only
          · exact id
          · exact hPrev _ _
  | Switch scrut casesTree dflt =>
    simp only [runTermStep]
    cases evalOpnd numParams numRes env scrut with
    | none => exact id
    | some sv =>
      dsimp only
      cases D.key sv with
      | none => exact id
      | some k =>
        dsimp only
        cases evalOpnds numParams numRes env (match casesTree.getNat k with | some e => e | none => dflt).args <;> dsimp only
        · exact id
        · exact hPrev _ _
  | TailCall callee argOpnds =>
    simp only [runTermStep]
    cases evalOpnds numParams numRes env argOpnds with
    | none => exact id
    | some callArgs =>
      dsimp only
      cases callee with
      | Direct fid => exact hPrev _ _
      | Extern eid => exact id
  | Return retOpnds => exact id
  | Trap code => exact id

private theorem runInstsStep_mono {D : Dialect} (p : Prog D)
    {prev1 prev2 : RunTag D → Option (Out D)}
    (hPrev : ∀ tag out, prev1 tag = some out → prev2 tag = some out)
    (f : FunId) (fd : Fun D) (b : Nat) (blk : Block D)
    (rem : List (Inst D × List D.Ty)) :
    ∀ (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val) (s : D.St) {out : Out D},
      runInstsStep p prev1 f fd b blk atIdx numParams numRes envDepth env rem s = some out →
      runInstsStep p prev2 f fd b blk atIdx numParams numRes envDepth env rem s = some out := by
  induction rem with
  | nil =>
    intro atIdx numParams numRes envDepth env s out
    exact runTermStep_mono p hPrev f fd b atIdx numParams numRes env blk.term s
  | cons head rest ih =>
    rcases head with ⟨inst, resTys⟩
    intro atIdx numParams numRes envDepth env s out
    cases inst with
    | Op o argOpnds =>
      simp only [runInstsStep]
      cases evalOpnds numParams numRes env argOpnds with
      | none => exact id
      | some argVals =>
        dsimp only
        cases D.op o argVals s with
        | Next resVals s' =>
          dsimp only
          cases Nat.beq resVals.length resTys.length <;> dsimp only
          · exact id
          · exact ih _ _ _ _ _ _
        | Trap _ => exact id
        | Exhausted => exact id
        | Stuck => exact id
    | Call callee argOpnds =>
      simp only [runInstsStep]
      cases evalOpnds numParams numRes env argOpnds with
      | none => exact id
      | some argVals =>
        dsimp only
        cases callee with
        | Direct fid =>
          dsimp only
          intro h
          cases hCall : prev1 (.fun_ fid argVals s) with
          | none => rw [hCall] at h; contradiction
          | some callOut =>
            rw [hCall] at h
            rw [hPrev _ _ hCall]
            cases callOut with
            | Ret resVals s' =>
              revert h
              dsimp only
              cases Nat.beq resVals.length resTys.length <;> dsimp only
              · exact id
              · exact ih _ _ _ _ _ _
            | Trapped _ => exact h
            | Exhausted => exact h
            | Stuck => exact h
        | Extern eid =>
          dsimp only
          cases p.externs.get eid with
          | none => exact id
          | some sig =>
            dsimp only
            cases Nat.beq argVals.length sig.arity with
            | false => exact id
            | true =>
              dsimp only
              cases D.extCall eid argVals s with
              | Next resVals s' =>
                dsimp only
                cases Nat.beq resVals.length resTys.length <;> dsimp only
                · exact id
                · exact ih _ _ _ _ _ _
              | Trap _ => exact id
              | Exhausted => exact id
              | Stuck => exact id
    | CallInd fnOpnd argOpnds =>
      simp only [runInstsStep]
      cases evalOpnd numParams numRes env fnOpnd with
      | none => exact id
      | some fnVal =>
        cases evalOpnds numParams numRes env argOpnds with
        | none => exact id
        | some argVals =>
          dsimp only
          cases D.fnTarget fnVal with
          | none => exact id
          | some fid =>
            dsimp only
            intro h
            cases hCall : prev1 (.fun_ fid argVals s) with
            | none => rw [hCall] at h; contradiction
            | some callOut =>
              rw [hCall] at h
              rw [hPrev _ _ hCall]
              cases callOut with
              | Ret resVals s' =>
                revert h
                dsimp only
                cases Nat.beq resVals.length resTys.length <;> dsimp only
                · exact id
                · exact ih _ _ _ _ _ _
              | Trapped _ => exact h
              | Exhausted => exact h
              | Stuck => exact h

private theorem runStep_mono {D : Dialect} (p : Prog D)
    {prev1 prev2 : RunTag D → Option (Out D)}
    (hPrev : ∀ tag out, prev1 tag = some out → prev2 tag = some out)
    (tag : RunTag D) {out : Out D} :
    runStep p prev1 tag = some out →
    runStep p prev2 tag = some out := by
  cases tag with
  | fun_ f args s =>
    simp only [runStep, enterBlockStep]
    cases p.funs.get f with
    | none => exact id
    | some fd =>
      dsimp only
      cases Nat.beq args.length fd.arity with
      | false => exact id
      | true =>
        dsimp only
        cases fd.blocks.getNat fd.entry with
        | none => exact id
        | some blk =>
          dsimp only
          cases Nat.beq args.length blk.params.length <;> dsimp only
          · exact id
          · exact runInstsStep_mono p hPrev f fd fd.entry blk blk.body _ _ _ _ _ _
  | block f b ps s =>
    simp only [runStep, enterBlockStep]
    cases p.funs.get f with
    | none => exact id
    | some fd =>
      dsimp only
      cases fd.blocks.getNat b with
      | none => exact id
      | some blk =>
        dsimp only
        cases Nat.beq ps.length blk.params.length <;> dsimp only
        · exact id
        · exact runInstsStep_mono p hPrev f fd b blk blk.body _ _ _ _ _ _
  | insts f fd b blk atIdx numParams numRes envDepth env rem s =>
    simp only [runStep]
    exact runInstsStep_mono p hPrev f fd b blk rem atIdx numParams numRes envDepth env s

/-- Unified fuel monotonicity across all `RunTag` entry points. -/
theorem runCore_mono {D : Dialect} (p : Prog D) :
    ∀ {n m : Nat}, n ≤ m → ∀ (tag : RunTag D) {out : Out D},
      runCore p n tag = some out → runCore p m tag = some out
  | 0, _, _, _, _, h => nomatch h
  | n + 1, m, hle, tag, _, h => by
    cases m with
    | zero => nomatch hle
    | succ m' =>
      have hle' : n ≤ m' := Nat.le_of_succ_le_succ hle
      exact runStep_mono p (fun t _ ht => runCore_mono p hle' t ht) tag h

/-- Fuel monotonicity for `run_fun`: more fuel never alters a finished outcome. -/
theorem run_mono {D : Dialect} (p : Prog D) {n m : Nat} (hle : n ≤ m)
    (f : FunId) (args : List D.Val) (s : D.St) {out : Out D}
    (h : run_fun p n f args s = some out) :
    run_fun p m f args s = some out :=
  runCore_mono p hle (.fun_ f args s) h

/-- Fuel monotonicity for `run_block`. -/
theorem run_block_mono {D : Dialect} (p : Prog D) {n m : Nat} (hle : n ≤ m)
    (f : FunId) (b : Nat) (ps : List D.Val) (s : D.St) {out : Out D}
    (h : run_block p n f b ps s = some out) :
    run_block p m f b ps s = some out :=
  runCore_mono p hle (.block f b ps s) h

/-- Fuel monotonicity for `run_insts`. -/
theorem run_insts_mono {D : Dialect} (p : Prog D) {n m : Nat} (hle : n ≤ m)
    (f : FunId) (fd : Fun D) (b : Nat) (blk : Block D)
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (rem : List (Inst D × List D.Ty)) (s : D.St) {out : Out D}
    (h : run_insts p n f fd b blk atIdx numParams numRes envDepth env rem s = some out) :
    run_insts p m f fd b blk atIdx numParams numRes envDepth env rem s = some out :=
  runCore_mono p hle (.insts f fd b blk atIdx numParams numRes envDepth env rem s) h

/-- Determinism of `run_fun` across arbitrary fuel bounds `n1` and `n2`:
    any two terminating runs from the same inputs yield the exact same outcome. -/
theorem run_det {D : Dialect} (p : Prog D) {n1 n2 : Nat}
    (f : FunId) (args : List D.Val) (s : D.St) {o1 o2 : Out D}
    (h1 : run_fun p n1 f args s = some o1)
    (h2 : run_fun p n2 f args s = some o2) :
    o1 = o2 := by
  have hm1 : run_fun p (n1 + n2) f args s = some o1 :=
    run_mono p (Nat.le_add_right n1 n2) f args s h1
  have hm2 : run_fun p (n1 + n2) f args s = some o2 :=
    run_mono p (Nat.le_add_left n2 n1) f args s h2
  rw [hm1] at hm2
  injection hm2

/-- Determinism of `run_block` across arbitrary fuel bounds `n1` and `n2`. -/
theorem run_block_det {D : Dialect} (p : Prog D) {n1 n2 : Nat}
    (f : FunId) (b : Nat) (ps : List D.Val) (s : D.St) {o1 o2 : Out D}
    (h1 : run_block p n1 f b ps s = some o1)
    (h2 : run_block p n2 f b ps s = some o2) :
    o1 = o2 := by
  have hm1 := run_block_mono p (Nat.le_add_right n1 n2) f b ps s h1
  have hm2 := run_block_mono p (Nat.le_add_left n2 n1) f b ps s h2
  rw [hm1] at hm2
  injection hm2

/-- Determinism of `run_insts` across arbitrary fuel bounds `n1` and `n2`. -/
theorem run_insts_det {D : Dialect} (p : Prog D) {n1 n2 : Nat}
    (f : FunId) (fd : Fun D) (b : Nat) (blk : Block D)
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (rem : List (Inst D × List D.Ty)) (s : D.St) {o1 o2 : Out D}
    (h1 : run_insts p n1 f fd b blk atIdx numParams numRes envDepth env rem s = some o1)
    (h2 : run_insts p n2 f fd b blk atIdx numParams numRes envDepth env rem s = some o2) :
    o1 = o2 := by
  have hm1 := run_insts_mono p (Nat.le_add_right n1 n2) f fd b blk atIdx numParams numRes envDepth env rem s h1
  have hm2 := run_insts_mono p (Nat.le_add_left n2 n1) f fd b blk atIdx numParams numRes envDepth env rem s h2
  rw [hm1] at hm2
  injection hm2

end
end Pcb
