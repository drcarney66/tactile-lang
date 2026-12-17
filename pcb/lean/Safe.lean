/-
  pcb/lean/Safe.lean
  Tactile Core Calculus (L2 `pcb`): Fuel-Recursive Requirement Safety (`safe_req`)
  and Step / Monotonicity Metatheory.:


  - `safeReqCore`: fuel-recursive requirement safety matching `runCore` (`Nat.rec`),
    asserting no step is `Stuck` and every reached call satisfies its callee's `requires`.
  - `subcallsReqCore` & `subcalls_req_upto`: reached sub-call requirement satisfaction.
  - `safe_req_upto` & `safe_req`: per-function requirement safety across all fuel bounds.
  - Downward fuel monotonicity (`safeReqCore_anti`, `subcallsReqCore_anti`) via `runCore_mono`.
  - Exact characterization (`safe_req_iff`):
      `safe_req p f a s ↔ progReq p f a s ∧ (∀ n, run_fun p n f a s ≠ some .Stuck) ∧ (∀ n, subcalls_req_upto p n f a s)`
  - `SafeAllFuel`: execution-stepping invariant propagating `safe_req` into every reached
    direct, indirect, and tail call and across block transfers and call continuations.

  Zero nested inductives, zero `sorry`, zero `axiom`, zero `Classical`, zero `partial`/`unsafe`.
-/

import pcb.lean.Rel

namespace Pcb
noncomputable section

/-! ## 1. Fuel-Recursive `safeReqCore` (Matching `runCore` in `Run.lean`) -/

/-- Requirement safety of a block terminator at fuel `n + 1`. -/
def safeTermStep {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (prevSafe : RunTag D → Prop)
    (f : FunId) (fd : Fun D) (b atIdx numParams numRes : Nat)
    (env : Radix D.Val) (term : Term D) (s : D.St) : Prop :=
  match term with
  | .Jump edge =>
    match evalOpnds numParams numRes env edge.args with
    | none => False
    | some edgeVals => prevSafe (.block f edge.to edgeVals s)
  | .Branch cond tEdge fEdge =>
    match evalOpnd numParams numRes env cond with
    | none => False
    | some cv =>
      match D.test cv with
      | some true =>
        match evalOpnds numParams numRes env tEdge.args with
        | none => False
        | some edgeVals => prevSafe (.block f tEdge.to edgeVals s)
      | some false =>
        match evalOpnds numParams numRes env fEdge.args with
        | none => False
        | some edgeVals => prevSafe (.block f fEdge.to edgeVals s)
      | none => False
  | .Switch scrut casesTree dflt =>
    match evalOpnd numParams numRes env scrut with
    | none => False
    | some sv =>
      match D.key sv with
      | none => False
      | some k =>
        let edge := match casesTree.getNat k with | some e => e | none => dflt
        match evalOpnds numParams numRes env edge.args with
        | none => False
        | some edgeVals => prevSafe (.block f edge.to edgeVals s)
  | .TailCall callee argOpnds =>
    match evalOpnds numParams numRes env argOpnds with
    | none => False
    | some callArgs =>
      match callee with
      | .Direct fid => req fid callArgs s ∧ prevSafe (.fun_ fid callArgs s)
      | .Extern eid =>
        match p.externs.get eid with
        | none => False
        | some sig =>
          Nat.beq callArgs.length sig.arity = true ∧
          match D.extCall eid callArgs s with
          | .Next _ _ => True
          | .Trap _ =>
            match findSite fd.sites { blk := b, «at» := atIdx } with
            | some _ => True
            | none => False
          | .Exhausted => True
          | .Stuck => False
  | .Return retOpnds =>
    match evalOpnds numParams numRes env retOpnds with
    | none => False
    | some _ => True
  | .Trap _ => True

/-- Requirement safety of straight-line instructions inside one fuel level. -/
def safeInstsStep {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (prevRun : RunTag D → Option (Out D)) (prevSafe : RunTag D → Prop)
    (f : FunId) (fd : Fun D) (b : Nat) (blk : Block D)
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (rem : List (Inst D × List D.Ty)) (s : D.St) : Prop :=
  match rem with
  | [] => safeTermStep p req prevSafe f fd b atIdx numParams numRes env blk.term s
  | (inst, resTys) :: rest =>
    match inst with
    | .Op o argOpnds =>
      match evalOpnds numParams numRes env argOpnds with
      | none => False
      | some argVals =>
        match D.op o argVals s with
        | .Next resVals s' =>
          Nat.beq resVals.length resTys.length = true ∧
          let env' := bindResults envDepth (numParams + numRes) resVals env
          safeInstsStep p req prevRun prevSafe f fd b blk
            (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
        | .Trap _ =>
          match findSite fd.sites { blk := b, «at» := atIdx } with
          | some _ => True
          | none => False
        | .Exhausted => True
        | .Stuck => False
    | .Call callee argOpnds =>
      match evalOpnds numParams numRes env argOpnds with
      | none => False
      | some argVals =>
        match callee with
        | .Direct fid =>
          req fid argVals s ∧
          prevSafe (.fun_ fid argVals s) ∧
          match prevRun (.fun_ fid argVals s) with
          | none => True
          | some (.Ret resVals s') =>
            Nat.beq resVals.length resTys.length = true ∧
            let env' := bindResults envDepth (numParams + numRes) resVals env
            safeInstsStep p req prevRun prevSafe f fd b blk
              (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
          | some (.Trapped _) => True
          | some .Exhausted => True
          | some .Stuck => False
        | .Extern eid =>
          match p.externs.get eid with
          | none => False
          | some sig =>
            Nat.beq argVals.length sig.arity = true ∧
            match D.extCall eid argVals s with
            | .Next resVals s' =>
              Nat.beq resVals.length resTys.length = true ∧
              let env' := bindResults envDepth (numParams + numRes) resVals env
              safeInstsStep p req prevRun prevSafe f fd b blk
                (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
            | .Trap _ =>
              match findSite fd.sites { blk := b, «at» := atIdx } with
              | some _ => True
              | none => False
            | .Exhausted => True
            | .Stuck => False
    | .CallInd fnOpnd argOpnds =>
      match evalOpnd numParams numRes env fnOpnd, evalOpnds numParams numRes env argOpnds with
      | some fnVal, some argVals =>
        match D.fnTarget fnVal with
        | none => False
        | some fid =>
          req fid argVals s ∧
          prevSafe (.fun_ fid argVals s) ∧
          match prevRun (.fun_ fid argVals s) with
          | none => True
          | some (.Ret resVals s') =>
            Nat.beq resVals.length resTys.length = true ∧
            let env' := bindResults envDepth (numParams + numRes) resVals env
            safeInstsStep p req prevRun prevSafe f fd b blk
              (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
          | some (.Trapped _) => True
          | some .Exhausted => True
          | some .Stuck => False
      | _, _ => False

@[inline] def enterBlockSafeStep {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (prevRun : RunTag D → Option (Out D)) (prevSafe : RunTag D → Prop)
    (f : FunId) (fd : Fun D) (b : Nat) (ps : List D.Val) (s : D.St) : Prop :=
  match fd.blocks.getNat b with
  | none => False
  | some blk =>
    Nat.beq ps.length blk.params.length = true ∧
    let d := Radix.depthFor (ps.length + countBlockRes blk.body)
    let env := Radix.ofListDepth d ps
    safeInstsStep p req prevRun prevSafe f fd b blk 0 ps.length 0 d env blk.body s

def safeStep {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (prevRun : RunTag D → Option (Out D)) (prevSafe : RunTag D → Prop)
    (tag : RunTag D) : Prop :=
  match tag with
  | .fun_ f args s =>
    req f args s ∧
    match p.funs.get f with
    | none => False
    | some fd =>
      Nat.beq args.length fd.arity = true ∧
      enterBlockSafeStep p req prevRun prevSafe f fd fd.entry args s
  | .block f b ps s =>
    match p.funs.get f with
    | none => False
    | some fd => enterBlockSafeStep p req prevRun prevSafe f fd b ps s
  | .insts f fd b blk atIdx numParams numRes envDepth env rem s =>
    safeInstsStep p req prevRun prevSafe f fd b blk atIdx numParams numRes envDepth env rem s

/-- Single `Nat.rec` fuel-recursive requirement safety predicate matching `runCore`. -/
def safeReqCore {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (n : Nat) : RunTag D → Prop :=
  @Nat.rec (fun _ => RunTag D → Prop)
    (fun _ => True)
    (fun k prevSafe => safeStep p req (runCore p k) prevSafe)
    n

@[simp] theorem safeReqCore_zero {D : Dialect} (p : Prog D)
    (req : FunId → List D.Val → D.St → Prop) (tag : RunTag D) :
    safeReqCore p req 0 tag = True := rfl

@[simp] theorem safeReqCore_succ {D : Dialect} (p : Prog D)
    (req : FunId → List D.Val → D.St → Prop) (n : Nat) (tag : RunTag D) :
    safeReqCore p req (n + 1) tag = safeStep p req (runCore p n) (safeReqCore p req n) tag := rfl

/-- Fuel-bounded requirement safety of function `f` in program `p` up to fuel `n`. -/
def safe_req_upto {A : Dialect} [DialectReq A]
    (p : Prog A) (n : Nat) (f : FunId) (a : List A.Val) (s : A.St) : Prop :=
  safeReqCore p (progReq p) n (.fun_ f a s)

/-- **`safe_req`**:
    From `(f, a, s)`, no run at any fuel is `Stuck`, `f`'s own `requires` holds, and every
    call reached at any depth satisfies its callee's `requires`. -/
def safe_req {A : Dialect} [DialectReq A]
    (p : Prog A) (f : FunId) (a : List A.Val) (s : A.St) : Prop :=
  ∀ n : Nat, safe_req_upto p n f a s

/-! ## 2. Sub-Call Requirement Predicate (`subcallsReqCore` & `subcalls_req_upto`) -/

/-- Reached sub-call requirement satisfaction for a terminator (ignoring `Stuck` and root `req`). -/
def subcallsTermStep {D : Dialect} (req : FunId → List D.Val → D.St → Prop)
    (prevSub : RunTag D → Prop)
    (f : FunId) (numParams numRes : Nat) (env : Radix D.Val) (term : Term D) (s : D.St) : Prop :=
  match term with
  | .Jump edge =>
    match evalOpnds numParams numRes env edge.args with
    | none => True
    | some edgeVals => prevSub (.block f edge.to edgeVals s)
  | .Branch cond tEdge fEdge =>
    match evalOpnd numParams numRes env cond with
    | none => True
    | some cv =>
      match D.test cv with
      | some true =>
        match evalOpnds numParams numRes env tEdge.args with
        | none => True
        | some edgeVals => prevSub (.block f tEdge.to edgeVals s)
      | some false =>
        match evalOpnds numParams numRes env fEdge.args with
        | none => True
        | some edgeVals => prevSub (.block f fEdge.to edgeVals s)
      | none => True
  | .Switch scrut casesTree dflt =>
    match evalOpnd numParams numRes env scrut with
    | none => True
    | some sv =>
      match D.key sv with
      | none => True
      | some k =>
        let edge := match casesTree.getNat k with | some e => e | none => dflt
        match evalOpnds numParams numRes env edge.args with
        | none => True
        | some edgeVals => prevSub (.block f edge.to edgeVals s)
  | .TailCall callee argOpnds =>
    match evalOpnds numParams numRes env argOpnds with
    | none => True
    | some callArgs =>
      match callee with
      | .Direct fid => req fid callArgs s ∧ prevSub (.fun_ fid callArgs s)
      | .Extern _ => True
  | .Return _ => True
  | .Trap _ => True

def subcallsInstsStep {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (prevRun : RunTag D → Option (Out D)) (prevSub : RunTag D → Prop)
    (f : FunId) (fd : Fun D) (b : Nat) (blk : Block D)
    (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val)
    (rem : List (Inst D × List D.Ty)) (s : D.St) : Prop :=
  match rem with
  | [] => subcallsTermStep req prevSub f numParams numRes env blk.term s
  | (inst, resTys) :: rest =>
    match inst with
    | .Op o argOpnds =>
      match evalOpnds numParams numRes env argOpnds with
      | none => True
      | some argVals =>
        match D.op o argVals s with
        | .Next resVals s' =>
          match Nat.beq resVals.length resTys.length with
          | false => True
          | true =>
            let env' := bindResults envDepth (numParams + numRes) resVals env
            subcallsInstsStep p req prevRun prevSub f fd b blk
              (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
        | _ => True
    | .Call callee argOpnds =>
      match evalOpnds numParams numRes env argOpnds with
      | none => True
      | some argVals =>
        match callee with
        | .Direct fid =>
          req fid argVals s ∧
          prevSub (.fun_ fid argVals s) ∧
          match prevRun (.fun_ fid argVals s) with
          | some (.Ret resVals s') =>
            match Nat.beq resVals.length resTys.length with
            | false => True
            | true =>
              let env' := bindResults envDepth (numParams + numRes) resVals env
              subcallsInstsStep p req prevRun prevSub f fd b blk
                (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
          | _ => True
        | .Extern eid =>
          match p.externs.get eid with
          | none => True
          | some sig =>
            match Nat.beq argVals.length sig.arity with
            | false => True
            | true =>
              match D.extCall eid argVals s with
              | .Next resVals s' =>
                match Nat.beq resVals.length resTys.length with
                | false => True
                | true =>
                  let env' := bindResults envDepth (numParams + numRes) resVals env
                  subcallsInstsStep p req prevRun prevSub f fd b blk
                    (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
              | _ => True
    | .CallInd fnOpnd argOpnds =>
      match evalOpnd numParams numRes env fnOpnd, evalOpnds numParams numRes env argOpnds with
      | some fnVal, some argVals =>
        match D.fnTarget fnVal with
        | none => True
        | some fid =>
          req fid argVals s ∧
          prevSub (.fun_ fid argVals s) ∧
          match prevRun (.fun_ fid argVals s) with
          | some (.Ret resVals s') =>
            match Nat.beq resVals.length resTys.length with
            | false => True
            | true =>
              let env' := bindResults envDepth (numParams + numRes) resVals env
              subcallsInstsStep p req prevRun prevSub f fd b blk
                (atIdx + 1) numParams (numRes + resVals.length) envDepth env' rest s'
          | _ => True
      | _, _ => True

@[inline] def enterBlockSubcallsStep {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (prevRun : RunTag D → Option (Out D)) (prevSub : RunTag D → Prop)
    (f : FunId) (fd : Fun D) (b : Nat) (ps : List D.Val) (s : D.St) : Prop :=
  match fd.blocks.getNat b with
  | none => True
  | some blk =>
    match Nat.beq ps.length blk.params.length with
    | false => True
    | true =>
      let d := Radix.depthFor (ps.length + countBlockRes blk.body)
      let env := Radix.ofListDepth d ps
      subcallsInstsStep p req prevRun prevSub f fd b blk 0 ps.length 0 d env blk.body s

def subcallsStep {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (prevRun : RunTag D → Option (Out D)) (prevSub : RunTag D → Prop)
    (tag : RunTag D) : Prop :=
  match tag with
  | .fun_ f args s =>
    match p.funs.get f with
    | none => True
    | some fd =>
      match Nat.beq args.length fd.arity with
      | false => True
      | true => enterBlockSubcallsStep p req prevRun prevSub f fd fd.entry args s
  | .block f b ps s =>
    match p.funs.get f with
    | none => True
    | some fd => enterBlockSubcallsStep p req prevRun prevSub f fd b ps s
  | .insts f fd b blk atIdx numParams numRes envDepth env rem s =>
    subcallsInstsStep p req prevRun prevSub f fd b blk atIdx numParams numRes envDepth env rem s

/-- Fuel-recursive reached sub-call requirement satisfaction (depth ≥ 1 calls within `n` steps). -/
def subcallsReqCore {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (n : Nat) : RunTag D → Prop :=
  @Nat.rec (fun _ => RunTag D → Prop)
    (fun _ => True)
    (fun k prevSub => subcallsStep p req (runCore p k) prevSub)
    n

@[simp] theorem subcallsReqCore_zero {D : Dialect} (p : Prog D)
    (req : FunId → List D.Val → D.St → Prop) (tag : RunTag D) :
    subcallsReqCore p req 0 tag = True := rfl

@[simp] theorem subcallsReqCore_succ {D : Dialect} (p : Prog D)
    (req : FunId → List D.Val → D.St → Prop) (n : Nat) (tag : RunTag D) :
    subcallsReqCore p req (n + 1) tag = subcallsStep p req (runCore p n) (subcallsReqCore p req n) tag := rfl

/-- Every strict sub-call reached within `n` steps from `(f, a, s)` satisfies `progReq p`. -/
def subcalls_req_upto {A : Dialect} [DialectReq A]
    (p : Prog A) (n : Nat) (f : FunId) (a : List A.Val) (s : A.St) : Prop :=
  subcallsReqCore p (progReq p) n (.fun_ f a s)

/-! ## 3. Non-Stuckness, Exact Characterization (`safe_req_iff`), and Downward Monotonicity -/

private theorem safeTerm_iff {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (prevRun : RunTag D → Option (Out D)) (prevSafe prevSub : RunTag D → Prop)
    (hBlock : ∀ f b ps s, prevSafe (.block f b ps s) ↔
      (prevRun (.block f b ps s) ≠ some .Stuck ∧ prevSub (.block f b ps s)))
    (hFun : ∀ fid args s, req fid args s →
      (prevSafe (.fun_ fid args s) ↔
        (prevRun (.fun_ fid args s) ≠ some .Stuck ∧ prevSub (.fun_ fid args s))))
    (f : FunId) (fd : Fun D) (b atIdx numParams numRes : Nat)
    (env : Radix D.Val) (term : Term D) (s : D.St) :
    safeTermStep p req prevSafe f fd b atIdx numParams numRes env term s ↔
      (runTermStep p prevRun f fd b atIdx numParams numRes env term s ≠ some .Stuck ∧
       subcallsTermStep req prevSub f numParams numRes env term s) := by
  cases term with
  | Jump edge =>
    simp only [safeTermStep, runTermStep, subcallsTermStep]
    cases evalOpnds numParams numRes env edge.args <;> dsimp only
    · simp
    · exact hBlock f edge.to _ s
  | Branch cond tEdge fEdge =>
    simp only [safeTermStep, runTermStep, subcallsTermStep]
    cases evalOpnd numParams numRes env cond <;> dsimp only
    · simp
    · next cv =>
      cases D.test cv with
      | none => simp
      | some bv =>
        cases bv <;> dsimp only
        · cases evalOpnds numParams numRes env fEdge.args <;> dsimp only
          · simp
          · exact hBlock f fEdge.to _ s
        · cases evalOpnds numParams numRes env tEdge.args <;> dsimp only
          · simp
          · exact hBlock f tEdge.to _ s
  | Switch scrut casesTree dflt =>
    simp only [safeTermStep, runTermStep, subcallsTermStep]
    cases evalOpnd numParams numRes env scrut <;> dsimp only
    · simp
    · next sv =>
      cases D.key sv <;> dsimp only
      · simp
      · next k =>
        cases evalOpnds numParams numRes env (match casesTree.getNat k with | some e => e | none => dflt).args <;> dsimp only
        · simp
        · exact hBlock f _ _ s
  | TailCall callee argOpnds =>
    simp only [safeTermStep, runTermStep, subcallsTermStep]
    cases evalOpnds numParams numRes env argOpnds <;> dsimp only
    · simp
    · next callArgs =>
      cases callee <;> dsimp only
      · next fid =>
        constructor
        · rintro ⟨hReq, hPS⟩
          have ⟨hNotStuck, hPSub⟩ := (hFun fid callArgs s hReq).mp hPS
          exact ⟨hNotStuck, hReq, hPSub⟩
        · rintro ⟨hNotStuck, hReq, hPSub⟩
          exact ⟨hReq, (hFun fid callArgs s hReq).mpr ⟨hNotStuck, hPSub⟩⟩
      · next eid =>
        cases p.externs.get eid <;> dsimp only
        · simp
        · next sig =>
          cases Nat.beq callArgs.length sig.arity <;> dsimp only
          · simp
          · cases D.extCall eid callArgs s <;> dsimp only
            · simp
            · cases findSite fd.sites { blk := b, «at» := atIdx } <;> simp
            · simp
            · simp
  | Return retOpnds =>
    simp only [safeTermStep, runTermStep, subcallsTermStep]
    cases evalOpnds numParams numRes env retOpnds <;> simp
  | Trap _ =>
    simp [safeTermStep, runTermStep, subcallsTermStep]

private theorem safeInsts_iff {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (prevRun : RunTag D → Option (Out D)) (prevSafe prevSub : RunTag D → Prop)
    (hBlock : ∀ f b ps s, prevSafe (.block f b ps s) ↔
      (prevRun (.block f b ps s) ≠ some .Stuck ∧ prevSub (.block f b ps s)))
    (hFun : ∀ fid args s, req fid args s →
      (prevSafe (.fun_ fid args s) ↔
        (prevRun (.fun_ fid args s) ≠ some .Stuck ∧ prevSub (.fun_ fid args s))))
    (f : FunId) (fd : Fun D) (b : Nat) (blk : Block D)
    (rem : List (Inst D × List D.Ty)) :
    ∀ (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val) (s : D.St),
      safeInstsStep p req prevRun prevSafe f fd b blk atIdx numParams numRes envDepth env rem s ↔
        (runInstsStep p prevRun f fd b blk atIdx numParams numRes envDepth env rem s ≠ some .Stuck ∧
         subcallsInstsStep p req prevRun prevSub f fd b blk atIdx numParams numRes envDepth env rem s) := by
  induction rem with
  | nil =>
    intro atIdx numParams numRes envDepth env s
    exact safeTerm_iff p req prevRun prevSafe prevSub hBlock hFun f fd b atIdx numParams numRes env blk.term s
  | cons head rest ih =>
    rcases head with ⟨inst, resTys⟩
    intro atIdx numParams numRes envDepth env s
    cases inst with
    | Op o argOpnds =>
      simp only [safeInstsStep, runInstsStep, subcallsInstsStep]
      cases evalOpnds numParams numRes env argOpnds <;> dsimp only
      · simp
      · next argVals =>
        cases D.op o argVals s <;> dsimp only
        · next resVals s' =>
          cases Nat.beq resVals.length resTys.length <;> dsimp only
          · simp
          · simp only [true_and]; exact ih _ _ _ _ _ _
        · cases findSite fd.sites { blk := b, «at» := atIdx } <;> simp
        · simp
        · simp
    | Call callee argOpnds =>
      simp only [safeInstsStep, runInstsStep, subcallsInstsStep]
      cases evalOpnds numParams numRes env argOpnds <;> dsimp only
      · simp
      · next argVals =>
        cases callee <;> dsimp only
        · next fid =>
          cases hOut : prevRun (.fun_ fid argVals s) with
          | none =>
            dsimp only
            constructor
            · rintro ⟨hReq, hPS, _⟩
              have ⟨_, hPSub⟩ := (hFun fid argVals s hReq).mp hPS
              exact ⟨by simp, hReq, hPSub, trivial⟩
            · rintro ⟨_, hReq, hPSub, _⟩
              have hNot : prevRun (.fun_ fid argVals s) ≠ some .Stuck := by rw [hOut]; simp
              exact ⟨hReq, (hFun fid argVals s hReq).mpr ⟨hNot, hPSub⟩, trivial⟩
          | some callOut =>
            cases callOut <;> dsimp only
            · next resVals s' =>
              cases hBeq : Nat.beq resVals.length resTys.length <;> dsimp only
              · simp
              · constructor
                · rintro ⟨hReq, hPS, _, hRestSafe⟩
                  have ⟨_, hPSub⟩ := (hFun fid argVals s hReq).mp hPS
                  have ⟨hRestNot, hRestSub⟩ := (ih _ _ _ _ _ _).mp hRestSafe
                  exact ⟨hRestNot, hReq, hPSub, hRestSub⟩
                · rintro ⟨hRestNot, hReq, hPSub, hRestSub⟩
                  have hNot : prevRun (.fun_ fid argVals s) ≠ some .Stuck := by rw [hOut]; simp
                  exact ⟨hReq, (hFun fid argVals s hReq).mpr ⟨hNot, hPSub⟩, rfl,
                         (ih _ _ _ _ _ _).mpr ⟨hRestNot, hRestSub⟩⟩
            · constructor
              · rintro ⟨hReq, hPS, _⟩
                have ⟨_, hPSub⟩ := (hFun fid argVals s hReq).mp hPS
                exact ⟨by simp, hReq, hPSub, trivial⟩
              · rintro ⟨_, hReq, hPSub, _⟩
                have hNot : prevRun (.fun_ fid argVals s) ≠ some .Stuck := by rw [hOut]; simp
                exact ⟨hReq, (hFun fid argVals s hReq).mpr ⟨hNot, hPSub⟩, trivial⟩
            · constructor
              · rintro ⟨hReq, hPS, _⟩
                have ⟨_, hPSub⟩ := (hFun fid argVals s hReq).mp hPS
                exact ⟨by simp, hReq, hPSub, trivial⟩
              · rintro ⟨_, hReq, hPSub, _⟩
                have hNot : prevRun (.fun_ fid argVals s) ≠ some .Stuck := by rw [hOut]; simp
                exact ⟨hReq, (hFun fid argVals s hReq).mpr ⟨hNot, hPSub⟩, trivial⟩
            · simp
        · next eid =>
          cases p.externs.get eid <;> dsimp only
          · simp
          · next sig =>
            cases Nat.beq argVals.length sig.arity <;> dsimp only
            · simp
            · cases D.extCall eid argVals s <;> dsimp only
              · next resVals s' =>
                cases Nat.beq resVals.length resTys.length <;> dsimp only
                · simp
                · simp only [true_and]; exact ih _ _ _ _ _ _
              · cases findSite fd.sites { blk := b, «at» := atIdx } <;> simp
              · simp
              · simp
    | CallInd fnOpnd argOpnds =>
      simp only [safeInstsStep, runInstsStep, subcallsInstsStep]
      cases evalOpnd numParams numRes env fnOpnd with
      | none => simp
      | some fnVal =>
        cases evalOpnds numParams numRes env argOpnds <;> dsimp only
        · simp
        · next argVals =>
          cases D.fnTarget fnVal <;> dsimp only
          · simp
          · next fid =>
            cases hOut : prevRun (.fun_ fid argVals s) with
            | none =>
              dsimp only
              constructor
              · rintro ⟨hReq, hPS, _⟩
                have ⟨_, hPSub⟩ := (hFun fid argVals s hReq).mp hPS
                exact ⟨by simp, hReq, hPSub, trivial⟩
              · rintro ⟨_, hReq, hPSub, _⟩
                have hNot : prevRun (.fun_ fid argVals s) ≠ some .Stuck := by rw [hOut]; simp
                exact ⟨hReq, (hFun fid argVals s hReq).mpr ⟨hNot, hPSub⟩, trivial⟩
            | some callOut =>
              cases callOut <;> dsimp only
              · next resVals s' =>
                cases hBeq : Nat.beq resVals.length resTys.length <;> dsimp only
                · simp
                · constructor
                  · rintro ⟨hReq, hPS, _, hRestSafe⟩
                    have ⟨_, hPSub⟩ := (hFun fid argVals s hReq).mp hPS
                    have ⟨hRestNot, hRestSub⟩ := (ih _ _ _ _ _ _).mp hRestSafe
                    exact ⟨hRestNot, hReq, hPSub, hRestSub⟩
                  · rintro ⟨hRestNot, hReq, hPSub, hRestSub⟩
                    have hNot : prevRun (.fun_ fid argVals s) ≠ some .Stuck := by rw [hOut]; simp
                    exact ⟨hReq, (hFun fid argVals s hReq).mpr ⟨hNot, hPSub⟩, rfl,
                           (ih _ _ _ _ _ _).mpr ⟨hRestNot, hRestSub⟩⟩
              · constructor
                · rintro ⟨hReq, hPS, _⟩
                  have ⟨_, hPSub⟩ := (hFun fid argVals s hReq).mp hPS
                  exact ⟨by simp, hReq, hPSub, trivial⟩
                · rintro ⟨_, hReq, hPSub, _⟩
                  have hNot : prevRun (.fun_ fid argVals s) ≠ some .Stuck := by rw [hOut]; simp
                  exact ⟨hReq, (hFun fid argVals s hReq).mpr ⟨hNot, hPSub⟩, trivial⟩
              · constructor
                · rintro ⟨hReq, hPS, _⟩
                  have ⟨_, hPSub⟩ := (hFun fid argVals s hReq).mp hPS
                  exact ⟨by simp, hReq, hPSub, trivial⟩
                · rintro ⟨_, hReq, hPSub, _⟩
                  have hNot : prevRun (.fun_ fid argVals s) ≠ some .Stuck := by rw [hOut]; simp
                  exact ⟨hReq, (hFun fid argVals s hReq).mpr ⟨hNot, hPSub⟩, trivial⟩
              · simp

private theorem enterBlockSafe_iff {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (prevRun : RunTag D → Option (Out D)) (prevSafe prevSub : RunTag D → Prop)
    (hBlock : ∀ f b ps s, prevSafe (.block f b ps s) ↔
      (prevRun (.block f b ps s) ≠ some .Stuck ∧ prevSub (.block f b ps s)))
    (hFun : ∀ fid args s, req fid args s →
      (prevSafe (.fun_ fid args s) ↔
        (prevRun (.fun_ fid args s) ≠ some .Stuck ∧ prevSub (.fun_ fid args s))))
    (f : FunId) (fd : Fun D) (b : Nat) (ps : List D.Val) (s : D.St) :
    enterBlockSafeStep p req prevRun prevSafe f fd b ps s ↔
      (enterBlockStep p prevRun f fd b ps s ≠ some .Stuck ∧
       enterBlockSubcallsStep p req prevRun prevSub f fd b ps s) := by
  simp only [enterBlockSafeStep, enterBlockStep, enterBlockSubcallsStep]
  cases fd.blocks.getNat b <;> dsimp only
  · simp
  · next blk =>
    cases Nat.beq ps.length blk.params.length <;> dsimp only
    · simp
    · simp only [true_and]
      exact safeInsts_iff p req prevRun prevSafe prevSub hBlock hFun f fd b blk blk.body _ _ _ _ _ _

/-- Simultaneous inductive characterization of `safeReqCore` at fuel `n` across all `RunTag`s. -/
theorem safeReqCore_char {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop) :
    ∀ (n : Nat),
      (∀ f b ps s,
        safeReqCore p req n (.block f b ps s) ↔
          (runCore p n (.block f b ps s) ≠ some .Stuck ∧
           subcallsReqCore p req n (.block f b ps s))) ∧
      (∀ f fd b blk atIdx np nr d env rem s,
        safeReqCore p req n (.insts f fd b blk atIdx np nr d env rem s) ↔
          (runCore p n (.insts f fd b blk atIdx np nr d env rem s) ≠ some .Stuck ∧
           subcallsReqCore p req n (.insts f fd b blk atIdx np nr d env rem s))) ∧
      (∀ f args s,
        req f args s →
          (safeReqCore p req n (.fun_ f args s) ↔
            (runCore p n (.fun_ f args s) ≠ some .Stuck ∧
             subcallsReqCore p req n (.fun_ f args s))))
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro f b ps s; simp
    · intro f fd b blk atIdx np nr d env rem s; simp
    · intro f args s _; simp
  | n + 1 => by
    rcases safeReqCore_char p req n with ⟨ihBlk, _, ihFun⟩
    refine ⟨?_, ?_, ?_⟩
    · intro f b ps s
      simp only [safeReqCore_succ, runCore_succ, subcallsReqCore_succ, safeStep, runStep, subcallsStep]
      cases p.funs.get f <;> dsimp only
      · simp
      · next fd =>
        exact enterBlockSafe_iff p req (runCore p n) (safeReqCore p req n) (subcallsReqCore p req n) ihBlk ihFun f fd b ps s
    · intro f fd b blk atIdx np nr d env rem s
      simp only [safeReqCore_succ, runCore_succ, subcallsReqCore_succ, safeStep, runStep, subcallsStep]
      exact safeInsts_iff p req (runCore p n) (safeReqCore p req n) (subcallsReqCore p req n) ihBlk ihFun f fd b blk rem atIdx np nr d env s
    · intro f args s hReq
      simp only [safeReqCore_succ, runCore_succ, subcallsReqCore_succ, safeStep, runStep, subcallsStep]
      cases p.funs.get f <;> dsimp only
      · simp
      · next fd =>
        cases Nat.beq args.length fd.arity <;> dsimp only
        · simp
        · have hE := enterBlockSafe_iff p req (runCore p n) (safeReqCore p req n) (subcallsReqCore p req n) ihBlk ihFun f fd fd.entry args s
          constructor
          · rintro ⟨_, _, hEnter⟩
            exact hE.mp hEnter
          · intro hR
            exact ⟨hReq, rfl, hE.mpr hR⟩

theorem safeReqCore_fun_succ_iff {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (n : Nat) (f : FunId) (args : List D.Val) (s : D.St) :
    safeReqCore p req (n + 1) (.fun_ f args s) ↔
      (req f args s ∧
       runCore p (n + 1) (.fun_ f args s) ≠ some .Stuck ∧
       subcallsReqCore p req (n + 1) (.fun_ f args s)) := by
  constructor
  · intro hS
    have hReq : req f args s := hS.1
    have ⟨hNot, hSub⟩ := ((safeReqCore_char p req (n + 1)).2.2 f args s hReq).mp hS
    exact ⟨hReq, hNot, hSub⟩
  · rintro ⟨hReq, hNot, hSub⟩
    exact ((safeReqCore_char p req (n + 1)).2.2 f args s hReq).mpr ⟨hNot, hSub⟩

theorem safeReqCore_not_stuck {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    (n : Nat) (tag : RunTag D) (h : safeReqCore p req n tag) :
    runCore p n tag ≠ some .Stuck := by
  cases tag with
  | block f b ps s => exact ((safeReqCore_char p req n).1 f b ps s).mp h |>.1
  | insts f fd b blk atIdx np nr d env rem s =>
    exact ((safeReqCore_char p req n).2.1 f fd b blk atIdx np nr d env rem s).mp h |>.1
  | fun_ f args s =>
    cases n with
    | zero => simp
    | succ k => exact (safeReqCore_fun_succ_iff p req k f args s).mp h |>.2.1

/-- **Exact Characterization of `safe_req` (`safe_req_iff`)**:
    `safe_req p f a s` holds iff `f`'s own `requires` holds at `(a, s)`, no run at any
    fuel is `Stuck`, and every reached sub-call at any depth satisfies its callee's `requires`. -/
theorem safe_req_iff {A : Dialect} [DialectReq A]
    (p : Prog A) (f : FunId) (a : List A.Val) (s : A.St) :
    safe_req p f a s ↔
      (progReq p f a s ∧
       (∀ n : Nat, run_fun p n f a s ≠ some .Stuck) ∧
       (∀ n : Nat, subcalls_req_upto p n f a s)) := by
  constructor
  · intro hSafe
    have h1 := (safeReqCore_fun_succ_iff p (progReq p) 0 f a s).mp (hSafe 1)
    refine ⟨h1.1, ?_, ?_⟩
    · intro n
      exact safeReqCore_not_stuck p (progReq p) n (.fun_ f a s) (hSafe n)
    · intro n
      cases n with
      | zero => trivial
      | succ k => exact (safeReqCore_fun_succ_iff p (progReq p) k f a s).mp (hSafe (k + 1)) |>.2.2
  · rintro ⟨hReq, hNotStuck, hSub⟩ n
    cases n with
    | zero => trivial
    | succ k =>
      exact (safeReqCore_fun_succ_iff p (progReq p) k f a s).mpr
        ⟨hReq, hNotStuck (k + 1), hSub (k + 1)⟩

theorem safe_req_entry_req {A : Dialect} [DialectReq A]
    {p : Prog A} {f : FunId} {a : List A.Val} {s : A.St}
    (h : safe_req p f a s) : progReq p f a s :=
  (safe_req_iff p f a s).mp h |>.1

theorem safe_req_not_stuck {A : Dialect} [DialectReq A]
    {p : Prog A} {f : FunId} {a : List A.Val} {s : A.St}
    (h : safe_req p f a s) (n : Nat) : run_fun p n f a s ≠ some .Stuck :=
  (safe_req_iff p f a s).mp h |>.2.1 n

theorem safe_req_subcalls {A : Dialect} [DialectReq A]
    {p : Prog A} {f : FunId} {a : List A.Val} {s : A.St}
    (h : safe_req p f a s) (n : Nat) : subcalls_req_upto p n f a s :=
  (safe_req_iff p f a s).mp h |>.2.2 n

/-! ## 4. Downward Fuel Monotonicity (`subcallsReqCore_anti` & `safeReqCore_anti`) -/

private theorem subcallsTerm_anti {D : Dialect} (req : FunId → List D.Val → D.St → Prop)
    {sub1 sub2 : RunTag D → Prop}
    (hSub : ∀ tag, sub2 tag → sub1 tag)
    (f : FunId) (numParams numRes : Nat) (env : Radix D.Val) (term : Term D) (s : D.St) :
    subcallsTermStep req sub2 f numParams numRes env term s →
    subcallsTermStep req sub1 f numParams numRes env term s := by
  cases term with
  | Jump edge =>
    simp only [subcallsTermStep]
    cases evalOpnds numParams numRes env edge.args <;> dsimp only
    · exact id
    · exact hSub _
  | Branch cond tEdge fEdge =>
    simp only [subcallsTermStep]
    cases evalOpnd numParams numRes env cond <;> dsimp only
    · exact id
    · next cv =>
      cases D.test cv with
      | none => exact id
      | some bv =>
        cases bv <;> dsimp only
        · cases evalOpnds numParams numRes env fEdge.args <;> dsimp only
          · exact id
          · exact hSub _
        · cases evalOpnds numParams numRes env tEdge.args <;> dsimp only
          · exact id
          · exact hSub _
  | Switch scrut casesTree dflt =>
    simp only [subcallsTermStep]
    cases evalOpnd numParams numRes env scrut <;> dsimp only
    · exact id
    · next sv =>
      cases D.key sv <;> dsimp only
      · exact id
      · next k =>
        cases evalOpnds numParams numRes env (match casesTree.getNat k with | some e => e | none => dflt).args <;> dsimp only
        · exact id
        · exact hSub _
  | TailCall callee argOpnds =>
    simp only [subcallsTermStep]
    cases evalOpnds numParams numRes env argOpnds <;> dsimp only
    · exact id
    · next callArgs =>
      cases callee <;> dsimp only
      · rintro ⟨hR, hS⟩; exact ⟨hR, hSub _ hS⟩
      · exact id
  | Return _ => exact id
  | Trap _ => exact id

private theorem subcallsInsts_anti {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    {run1 run2 : RunTag D → Option (Out D)}
    {sub1 sub2 : RunTag D → Prop}
    (hRun : ∀ tag out, run1 tag = some out → run2 tag = some out)
    (hSub : ∀ tag, sub2 tag → sub1 tag)
    (f : FunId) (fd : Fun D) (b : Nat) (blk : Block D)
    (rem : List (Inst D × List D.Ty)) :
    ∀ (atIdx numParams numRes envDepth : Nat) (env : Radix D.Val) (s : D.St),
      subcallsInstsStep p req run2 sub2 f fd b blk atIdx numParams numRes envDepth env rem s →
      subcallsInstsStep p req run1 sub1 f fd b blk atIdx numParams numRes envDepth env rem s := by
  induction rem with
  | nil =>
    intro atIdx numParams numRes envDepth env s
    exact subcallsTerm_anti req hSub f numParams numRes env blk.term s
  | cons head rest ih =>
    rcases head with ⟨inst, resTys⟩
    intro atIdx numParams numRes envDepth env s
    cases inst with
    | Op o argOpnds =>
      simp only [subcallsInstsStep]
      cases evalOpnds numParams numRes env argOpnds <;> dsimp only
      · exact id
      · next argVals =>
        cases D.op o argVals s <;> dsimp only
        · next resVals s' =>
          cases Nat.beq resVals.length resTys.length <;> dsimp only
          · exact id
          · exact ih _ _ _ _ _ _
        · exact id
        · exact id
        · exact id
    | Call callee argOpnds =>
      simp only [subcallsInstsStep]
      cases evalOpnds numParams numRes env argOpnds <;> dsimp only
      · exact id
      · next argVals =>
        cases callee <;> dsimp only
        · next fid =>
          rintro ⟨hR, hS2, hCont2⟩
          refine ⟨hR, hSub _ hS2, ?_⟩
          cases hR1 : run1 (.fun_ fid argVals s) with
          | none => trivial
          | some out1 =>
            rw [hRun _ _ hR1] at hCont2
            cases out1 with
            | Ret resVals s' =>
              cases hBeq : Nat.beq resVals.length resTys.length with
              | false => simp only [hBeq]
              | true =>
                simp only [hBeq] at hCont2 ⊢
                exact ih _ _ _ _ _ _ hCont2
            | _ => trivial
        · next eid =>
          cases p.externs.get eid <;> dsimp only
          · exact id
          · next sig =>
            cases Nat.beq argVals.length sig.arity <;> dsimp only
            · exact id
            · cases D.extCall eid argVals s <;> dsimp only
              · next resVals s' =>
                cases Nat.beq resVals.length resTys.length <;> dsimp only
                · exact id
                · exact ih _ _ _ _ _ _
              · exact id
              · exact id
              · exact id
    | CallInd fnOpnd argOpnds =>
      simp only [subcallsInstsStep]
      cases evalOpnd numParams numRes env fnOpnd with
      | none => exact id
      | some fnVal =>
        cases evalOpnds numParams numRes env argOpnds <;> dsimp only
        · exact id
        · next argVals =>
          cases D.fnTarget fnVal <;> dsimp only
          · exact id
          · next fid =>
            rintro ⟨hR, hS2, hCont2⟩
            refine ⟨hR, hSub _ hS2, ?_⟩
            cases hR1 : run1 (.fun_ fid argVals s) with
            | none => trivial
            | some out1 =>
              rw [hRun _ _ hR1] at hCont2
              cases out1 with
              | Ret resVals s' =>
                cases hBeq : Nat.beq resVals.length resTys.length with
                | false => simp only [hBeq]
                | true =>
                  simp only [hBeq] at hCont2 ⊢
                  exact ih _ _ _ _ _ _ hCont2
              | _ => trivial

/-- Downward fuel monotonicity of `subcallsReqCore`: sub-call requirement safety at `m`
    implies sub-call requirement safety at any smaller fuel `n ≤ m` (via `runCore_mono`). -/
theorem subcallsReqCore_anti {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop) :
    ∀ {n m : Nat}, n ≤ m → ∀ (tag : RunTag D),
      subcallsReqCore p req m tag → subcallsReqCore p req n tag
  | 0, _, _, _, _ => trivial
  | n + 1, m, hle, tag, hM => by
    cases m with
    | zero => nomatch hle
    | succ m' =>
      have hle' : n ≤ m' := Nat.le_of_succ_le_succ hle
      have hRun : ∀ t out, runCore p n t = some out → runCore p m' t = some out :=
        fun t _ ht => runCore_mono p hle' t ht
      have hSub : ∀ t, subcallsReqCore p req m' t → subcallsReqCore p req n t :=
        fun t ht => subcallsReqCore_anti p req hle' t ht
      cases tag with
      | fun_ f args s =>
        simp only [subcallsReqCore_succ, subcallsStep, enterBlockSubcallsStep] at hM ⊢
        cases hGF : p.funs.get f with
        | none => trivial
        | some fd =>
          simp only [hGF] at hM ⊢
          cases hAr : Nat.beq args.length fd.arity with
          | false => trivial
          | true =>
            simp only [hAr] at hM ⊢
            cases hGB : fd.blocks.getNat fd.entry with
            | none => trivial
            | some blk =>
              simp only [hGB] at hM ⊢
              cases hBP : Nat.beq args.length blk.params.length with
              | false => trivial
              | true =>
                simp only [hBP] at hM ⊢
                exact subcallsInsts_anti p req hRun hSub f fd fd.entry blk blk.body _ _ _ _ _ _ hM
      | block f b ps s =>
        simp only [subcallsReqCore_succ, subcallsStep, enterBlockSubcallsStep] at hM ⊢
        cases hGF : p.funs.get f with
        | none => trivial
        | some fd =>
          simp only [hGF] at hM ⊢
          cases hGB : fd.blocks.getNat b with
          | none => trivial
          | some blk =>
            simp only [hGB] at hM ⊢
            cases hBP : Nat.beq ps.length blk.params.length with
            | false => trivial
            | true =>
              simp only [hBP] at hM ⊢
              exact subcallsInsts_anti p req hRun hSub f fd b blk blk.body _ _ _ _ _ _ hM
      | insts f fd b blk atIdx np nr d env rem s =>
        simp only [subcallsReqCore_succ, subcallsStep] at hM ⊢
        exact subcallsInsts_anti p req hRun hSub f fd b blk rem atIdx np nr d env s hM

theorem subcalls_req_upto_anti {A : Dialect} [DialectReq A] (p : Prog A)
    {n m : Nat} (hle : n ≤ m) (f : FunId) (a : List A.Val) (s : A.St)
    (h : subcalls_req_upto p m f a s) :
    subcalls_req_upto p n f a s :=
  subcallsReqCore_anti p (progReq p) hle (.fun_ f a s) h

/-- Downward fuel monotonicity of `safeReqCore`: safety at fuel `m` implies safety at all `n ≤ m`. -/
theorem safeReqCore_anti {D : Dialect} (p : Prog D) (req : FunId → List D.Val → D.St → Prop)
    {n m : Nat} (hle : n ≤ m) (tag : RunTag D)
    (h : safeReqCore p req m tag) :
    safeReqCore p req n tag := by
  cases n with
  | zero => trivial
  | succ n' =>
    cases m with
    | zero => nomatch hle
    | succ m' =>
      have hNotM : runCore p (m' + 1) tag ≠ some .Stuck :=
        safeReqCore_not_stuck p req (m' + 1) tag h
      have hNotN : runCore p (n' + 1) tag ≠ some .Stuck := by
        intro hStuck
        exact hNotM (runCore_mono p hle tag hStuck)
      cases tag with
      | block f b ps s =>
        have hSubM := ((safeReqCore_char p req (m' + 1)).1 f b ps s).mp h |>.2
        have hSubN := subcallsReqCore_anti p req hle (.block f b ps s) hSubM
        exact ((safeReqCore_char p req (n' + 1)).1 f b ps s).mpr ⟨hNotN, hSubN⟩
      | insts f fd b blk atIdx np nr d env rem s =>
        have hSubM := ((safeReqCore_char p req (m' + 1)).2.1 f fd b blk atIdx np nr d env rem s).mp h |>.2
        have hSubN := subcallsReqCore_anti p req hle _ hSubM
        exact ((safeReqCore_char p req (n' + 1)).2.1 f fd b blk atIdx np nr d env rem s).mpr ⟨hNotN, hSubN⟩
      | fun_ f args s =>
        have ⟨hReq, _, hSubM⟩ := (safeReqCore_fun_succ_iff p req m' f args s).mp h
        have hSubN := subcallsReqCore_anti p req hle (.fun_ f args s) hSubM
        exact (safeReqCore_fun_succ_iff p req n' f args s).mpr ⟨hReq, hNotN, hSubN⟩

/-! ## 5. Execution-Stepping Invariant (`SafeAllFuel`) for Simulation Proofs -/

/-- All-fuel requirement safety from arbitrary `RunTag` configurations (`fun_`, `block`, `insts`). -/
def SafeAllFuel {A : Dialect} [DialectReq A] (p : Prog A) (tag : RunTag A) : Prop :=
  ∀ m : Nat, safeReqCore p (progReq p) (m + 1) tag

theorem safe_req_iff_safeAllFuel {A : Dialect} [DialectReq A]
    (p : Prog A) (f : FunId) (a : List A.Val) (s : A.St) :
    safe_req p f a s ↔ SafeAllFuel p (.fun_ f a s) := by
  constructor
  · intro h m; exact h (m + 1)
  · intro h n
    cases n with
    | zero => trivial
    | succ m => exact h m

theorem SafeAllFuel.not_stuck {A : Dialect} [DialectReq A]
    {p : Prog A} {tag : RunTag A} (h : SafeAllFuel p tag) (n : Nat) :
    runCore p n tag ≠ some .Stuck := by
  cases n with
  | zero => simp
  | succ m => exact safeReqCore_not_stuck p (progReq p) (m + 1) tag (h m)

theorem SafeAllFuel.step_fun {A : Dialect} [DialectReq A]
    {p : Prog A} {f : FunId} {args : List A.Val} {s : A.St}
    (h : SafeAllFuel p (.fun_ f args s)) :
    ∃ fd : Fun A,
      p.funs.get f = some fd ∧
      Nat.beq args.length fd.arity = true ∧
      funReq fd args s ∧
      SafeAllFuel p (.block f fd.entry args s) := by
  have h0 := h 0
  simp only [safeReqCore_succ, safeStep] at h0
  rcases h0 with ⟨hReq0, hMatch⟩
  cases hGet : p.funs.get f with
  | none => rw [hGet] at hMatch; exact False.elim hMatch
  | some fd =>
    rw [hGet] at hMatch
    rcases hMatch with ⟨hArity, _⟩
    rw [progReq_of_get hGet] at hReq0
    refine ⟨fd, rfl, hArity, hReq0, ?_⟩
    intro m
    have hm := h m
    simp only [safeReqCore_succ, safeStep, hGet] at hm ⊢
    exact hm.2.2

theorem SafeAllFuel.step_block {A : Dialect} [DialectReq A]
    {p : Prog A} {f : FunId} {fd : Fun A} {b : Nat} {ps : List A.Val} {s : A.St}
    (hGetF : p.funs.get f = some fd)
    (h : SafeAllFuel p (.block f b ps s)) :
    ∃ blk : Block A,
      fd.blocks.getNat b = some blk ∧
      Nat.beq ps.length blk.params.length = true ∧
      let d := Radix.depthFor (ps.length + countBlockRes blk.body)
      SafeAllFuel p (.insts f fd b blk 0 ps.length 0 d (Radix.ofListDepth d ps) blk.body s) := by
  have h0 := h 0
  simp only [safeReqCore_succ, safeStep, hGetF, enterBlockSafeStep] at h0
  cases hGetB : fd.blocks.getNat b with
  | none => rw [hGetB] at h0; exact False.elim h0
  | some blk =>
    rw [hGetB] at h0
    refine ⟨blk, rfl, h0.1, ?_⟩
    dsimp only
    intro m
    have hm := h m
    simp only [safeReqCore_succ, safeStep, hGetF, enterBlockSafeStep, hGetB] at hm ⊢
    exact hm.2

theorem SafeAllFuel.step_op {A : Dialect} [DialectReq A]
    {p : Prog A} {f : FunId} {fd : Fun A} {b : Nat} {blk : Block A}
    {atIdx np nr d : Nat} {env : Radix A.Val}
    {o : A.Op} {argOpnds : List (Opnd A)} {resTys : List A.Ty}
    {rest : List (Inst A × List A.Ty)} {s : A.St}
    (h : SafeAllFuel p (.insts f fd b blk atIdx np nr d env ((.Op o argOpnds, resTys) :: rest) s)) :
    ∃ argVals : List A.Val,
      evalOpnds np nr env argOpnds = some argVals ∧
      A.op o argVals s ≠ .Stuck ∧
      (∀ kind, A.op o argVals s = .Trap kind →
        ∃ siteId, findSite fd.sites { blk := b, «at» := atIdx } = some siteId) ∧
      (∀ resVals s', A.op o argVals s = .Next resVals s' →
        Nat.beq resVals.length resTys.length = true ∧
        SafeAllFuel p (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
          (bindResults d (np + nr) resVals env) rest s')) := by
  have h0 := h 0
  simp only [safeReqCore_succ, safeStep, safeInstsStep] at h0
  cases hEv : evalOpnds np nr env argOpnds with
  | none => simp only [hEv] at h0
  | some argVals =>
    simp only [hEv] at h0
    refine ⟨argVals, rfl, ?_, ?_, ?_⟩
    · intro hStuck; simp only [hStuck] at h0
    · intro kind hTrap
      simp only [hTrap] at h0
      cases hSite : findSite fd.sites { blk := b, «at» := atIdx } with
      | none => simp only [hSite] at h0
      | some sid => exact ⟨sid, rfl⟩
    · intro resVals s' hNext
      simp only [hNext] at h0
      refine ⟨h0.1, ?_⟩
      intro m
      have hm := h m
      simp only [safeReqCore_succ, safeStep, safeInstsStep, hEv, hNext] at hm ⊢
      exact hm.2

theorem SafeAllFuel.step_call_direct {A : Dialect} [DialectReq A]
    {p : Prog A} {f : FunId} {fd : Fun A} {b : Nat} {blk : Block A}
    {atIdx np nr d : Nat} {env : Radix A.Val}
    {fid : FunId} {argOpnds : List (Opnd A)} {resTys : List A.Ty}
    {rest : List (Inst A × List A.Ty)} {s : A.St}
    (h : SafeAllFuel p (.insts f fd b blk atIdx np nr d env ((.Call (.Direct fid) argOpnds, resTys) :: rest) s)) :
    ∃ argVals : List A.Val,
      evalOpnds np nr env argOpnds = some argVals ∧
      safe_req p fid argVals s ∧
      (∀ mCallee resVals s',
        run_fun p mCallee fid argVals s = some (.Ret resVals s') →
        Nat.beq resVals.length resTys.length = true ∧
        SafeAllFuel p (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
          (bindResults d (np + nr) resVals env) rest s')) := by
  have h0 := h 0
  simp only [safeReqCore_succ, safeStep, safeInstsStep] at h0
  cases hEv : evalOpnds np nr env argOpnds with
  | none => simp only [hEv] at h0
  | some argVals =>
    simp only [hEv] at h0
    refine ⟨argVals, rfl, ?_, ?_⟩
    · rw [safe_req_iff_safeAllFuel]
      intro m
      have hm := h (m + 1)
      simp only [safeReqCore_succ, safeStep, safeInstsStep, hEv] at hm
      exact hm.2.1
    · intro mCallee resVals s' hRet
      have hAtCallee := h mCallee
      simp only [safeReqCore_succ, safeStep, safeInstsStep, hEv] at hAtCallee
      have hRetMono0 : runCore p mCallee (.fun_ fid argVals s) = some (.Ret resVals s') := hRet
      simp only [hRetMono0] at hAtCallee
      refine ⟨hAtCallee.2.2.1, ?_⟩
      intro m
      have hBig := h (mCallee + (m + 1))
      simp only [safeReqCore_succ, safeStep, safeInstsStep, hEv] at hBig
      have hRetBig : runCore p (mCallee + (m + 1)) (.fun_ fid argVals s) = some (.Ret resVals s') :=
        runCore_mono p (Nat.le_add_right mCallee (m + 1)) _ hRetMono0
      simp only [hRetBig] at hBig
      have hRestBig : safeReqCore p (progReq p) ((mCallee + (m + 1)) + 1)
          (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
            (bindResults d (np + nr) resVals env) rest s') := hBig.2.2.2
      exact safeReqCore_anti p (progReq p) (by omega) _ hRestBig

theorem SafeAllFuel.step_call_ind {A : Dialect} [DialectReq A]
    {p : Prog A} {f : FunId} {fd : Fun A} {b : Nat} {blk : Block A}
    {atIdx np nr d : Nat} {env : Radix A.Val}
    {fnOpnd : Opnd A} {argOpnds : List (Opnd A)} {resTys : List A.Ty}
    {rest : List (Inst A × List A.Ty)} {s : A.St}
    (h : SafeAllFuel p (.insts f fd b blk atIdx np nr d env ((.CallInd fnOpnd argOpnds, resTys) :: rest) s)) :
    ∃ (fnVal : A.Val) (argVals : List A.Val) (fid : FunId),
      evalOpnd np nr env fnOpnd = some fnVal ∧
      evalOpnds np nr env argOpnds = some argVals ∧
      A.fnTarget fnVal = some fid ∧
      safe_req p fid argVals s ∧
      (∀ mCallee resVals s',
        run_fun p mCallee fid argVals s = some (.Ret resVals s') →
        Nat.beq resVals.length resTys.length = true ∧
        SafeAllFuel p (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
          (bindResults d (np + nr) resVals env) rest s')) := by
  have h0 := h 0
  simp only [safeReqCore_succ, safeStep, safeInstsStep] at h0
  cases hEvFn : evalOpnd np nr env fnOpnd with
  | none => simp only [hEvFn] at h0
  | some fnVal =>
    cases hEvArgs : evalOpnds np nr env argOpnds with
    | none => simp only [hEvFn, hEvArgs] at h0
    | some argVals =>
      simp only [hEvFn, hEvArgs] at h0
      cases hTgt : A.fnTarget fnVal with
      | none => simp only [hTgt] at h0
      | some fid =>
        simp only [hTgt] at h0
        refine ⟨fnVal, argVals, fid, rfl, rfl, hTgt, ?_, ?_⟩
        · rw [safe_req_iff_safeAllFuel]
          intro m
          have hm := h (m + 1)
          simp only [safeReqCore_succ, safeStep, safeInstsStep, hEvFn, hEvArgs, hTgt] at hm
          exact hm.2.1
        · intro mCallee resVals s' hRet
          have hAtCallee := h mCallee
          simp only [safeReqCore_succ, safeStep, safeInstsStep, hEvFn, hEvArgs, hTgt] at hAtCallee
          have hRetMono0 : runCore p mCallee (.fun_ fid argVals s) = some (.Ret resVals s') := hRet
          simp only [hRetMono0] at hAtCallee
          refine ⟨hAtCallee.2.2.1, ?_⟩
          intro m
          have hBig := h (mCallee + (m + 1))
          simp only [safeReqCore_succ, safeStep, safeInstsStep, hEvFn, hEvArgs, hTgt] at hBig
          have hRetBig : runCore p (mCallee + (m + 1)) (.fun_ fid argVals s) = some (.Ret resVals s') :=
            runCore_mono p (Nat.le_add_right mCallee (m + 1)) _ hRetMono0
          simp only [hRetBig] at hBig
          have hRestBig : safeReqCore p (progReq p) ((mCallee + (m + 1)) + 1)
              (.insts f fd b blk (atIdx + 1) np (nr + resVals.length) d
                (bindResults d (np + nr) resVals env) rest s') := hBig.2.2.2
          exact safeReqCore_anti p (progReq p) (by omega) _ hRestBig

theorem SafeAllFuel.step_jump {A : Dialect} [DialectReq A]
    {p : Prog A} {f : FunId} {fd : Fun A} {b : Nat}
    {params : List A.Ty} {body : List (Inst A × List A.Ty)} {edge : Edge A}
    {atIdx np nr d : Nat} {env : Radix A.Val} {s : A.St}
    (h : SafeAllFuel p (.insts f fd b { params := params, body := body, term := .Jump edge } atIdx np nr d env [] s)) :
    ∃ edgeVals : List A.Val,
      evalOpnds np nr env edge.args = some edgeVals ∧
      SafeAllFuel p (.block f edge.to edgeVals s) := by
  have h0 := h 0
  simp only [safeReqCore_succ, safeStep, safeInstsStep, safeTermStep] at h0
  cases hEv : evalOpnds np nr env edge.args with
  | none => rw [hEv] at h0; exact False.elim h0
  | some edgeVals =>
    refine ⟨edgeVals, rfl, ?_⟩
    intro m
    have hm := h (m + 1)
    simp only [safeReqCore_succ, safeStep, safeInstsStep, safeTermStep, hEv] at hm
    exact hm

theorem SafeAllFuel.step_tailcall_direct {A : Dialect} [DialectReq A]
    {p : Prog A} {f : FunId} {fd : Fun A} {b : Nat}
    {params : List A.Ty} {body : List (Inst A × List A.Ty)}
    {fid : FunId} {argOpnds : List (Opnd A)}
    {atIdx np nr d : Nat} {env : Radix A.Val} {s : A.St}
    (h : SafeAllFuel p (.insts f fd b
      { params := params, body := body, term := .TailCall (.Direct fid) argOpnds }
      atIdx np nr d env [] s)) :
    ∃ callArgs : List A.Val,
      evalOpnds np nr env argOpnds = some callArgs ∧
      safe_req p fid callArgs s := by
  have h0 := h 0
  simp only [safeReqCore_succ, safeStep, safeInstsStep, safeTermStep] at h0
  cases hEv : evalOpnds np nr env argOpnds with
  | none => rw [hEv] at h0; exact False.elim h0
  | some callArgs =>
    refine ⟨callArgs, rfl, ?_⟩
    rw [safe_req_iff_safeAllFuel]
    intro m
    have hm := h (m + 1)
    simp only [safeReqCore_succ, safeStep, safeInstsStep, safeTermStep, hEv] at hm
    exact hm.2

end
end Pcb
