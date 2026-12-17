/-
  pcb/lean/Rel.lean
  Tactile Core Calculus (L2 `pcb`): Joint Refinement Relations, `MachIface`,
  `iface_rel`, `Composes` (`compose_canonical`), and Relation Combinators.:


  - `NatInf`: finite or infinite stack/resource bound (`Fin`, `Inf`).
  - `BoundaryLoc` & `MachIface`: first-order machine interface record.
  - `DialectReq` & `DialectBoundary`: dialect requirement and boundary representation classes,
    with canonical instance for `CoreD Wo X` interpreting `Contract.pre` over exact `Int`
    arithmetic (`Int.tdiv`/`Int.tmod`, `Int.ediv`/`Int.emod`, `FreshTok`).
  - `Rel A B`: joint initial `(args, state)` relation and two-initial-state outcome relation.
  - `out_stuck_reflect`, `out_nonstuck`, and `init_req` laws.
  - `iface_rel`: canonical boundary relation per `MachIface`, with proofs of all 3 laws.
  - `Composes` (`compose_canonical`): skipping an intermediate dialect `D` across `Rel.then`,
    proved generally for realizable return-deterministic dialects and instantiated for `CoreD`.
  - Relation combinators (`Rel.then`, `Rel.frame`, `Rel.retFrame`, `Rel.ofRepr`, `Rel.id`)
    with complete proofs preserving `out_stuck_reflect`, `out_nonstuck`, and `init_req`.

  Zero nested inductives, zero `sorry`, zero `axiom`, zero `Classical`, zero `partial`/`unsafe`.
-/

import pcb.lean.Radix
import pcb.lean.Blk
import pcb.lean.Run
import pcb.lean.Wf

namespace Pcb
noncomputable section

/-! ## 1. Extended Naturals `NatInf` -/

/-- A static bound that may be infinite (e.g. `stack_need` on recursive call graphs). -/
inductive NatInf : Type where
  | Fin : Nat → NatInf
  | Inf : NatInf
  deriving DecidableEq, Repr

@[inline] def NatInf.beq : NatInf → NatInf → Bool
  | .Fin a, .Fin b => Nat.beq a b
  | .Inf, .Inf => true
  | _, _ => false

theorem NatInf.eq_of_beq {a b : NatInf} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> simp [NatInf.beq] at h ⊢
  exact h

@[inline] def NatInf.add : NatInf → NatInf → NatInf
  | .Fin a, .Fin b => .Fin (a + b)
  | _, _ => .Inf

@[inline] def NatInf.max : NatInf → NatInf → NatInf
  | .Fin a, .Fin b => .Fin (if natBlt a b then b else a)
  | _, _ => .Inf

@[inline] def NatInf.le : NatInf → NatInf → Bool
  | .Fin a, .Fin b => Nat.ble a b
  | _, .Inf => true
  | .Inf, .Fin _ => false

@[inline] def NatInf.lt : NatInf → NatInf → Bool
  | .Fin a, .Fin b => natBlt a b
  | .Fin _, .Inf => true
  | .Inf, _ => false

theorem NatInf.le_refl (x : NatInf) : x.le x = true := by
  cases x with
  | Fin n => simp [NatInf.le, Nat.ble_eq]
  | Inf => rfl

theorem NatInf.le_trans {x y z : NatInf} (hxy : x.le y = true) (hyz : y.le z = true) :
    x.le z = true := by
  cases x <;> cases y <;> cases z <;> simp [NatInf.le, Nat.ble_eq] at hxy hyz ⊢
  omega

theorem NatInf.add_comm (x y : NatInf) : x.add y = y.add x := by
  cases x <;> cases y <;> simp [NatInf.add, Nat.add_comm]

theorem NatInf.add_assoc (x y z : NatInf) : (x.add y).add z = x.add (y.add z) := by
  cases x <;> cases y <;> cases z <;> simp [NatInf.add, Nat.add_assoc]

/-! ## 2. Boundary Locations & `MachIface` -/

/-- ABI boundary placement for one logical argument or return value under an ISA convention. -/
inductive BoundaryLoc : Type where
  | Reg       : Nat → BoundaryLoc          -- physical/ABI register index
  | StackSlot : Nat → Nat → BoundaryLoc    -- caller/frame byte offset and byte size
  | IndPtr: Nat → Nat → BoundaryLoc    -- indirect pointer in register + byte size (large aggregates)
  | Ghost     : BoundaryLoc                -- erased linear ghost token at boundary
  deriving DecidableEq, Repr

@[inline] def BoundaryLoc.beq : BoundaryLoc → BoundaryLoc → Bool
  | .Reg r1, .Reg r2 => Nat.beq r1 r2
  | .StackSlot o1 s1, .StackSlot o2 s2 => Nat.beq o1 o2 && Nat.beq s1 s2
  | .IndPtr r1 s1, .IndPtr r2 s2 => Nat.beq r1 r2 && Nat.beq s1 s2
  | .Ghost, .Ghost => true
  | _, _ => false

theorem BoundaryLoc.eq_of_beq {a b : BoundaryLoc} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> simp [BoundaryLoc.beq] at h ⊢
  · exact h
  · exact h
  · exact h

def boundaryLocsBeq : List BoundaryLoc → List BoundaryLoc → Bool
  | [], [] => true
  | a :: as_, b :: bs =>
    match a.beq b with
    | false => false
    | true => boundaryLocsBeq as_ bs
  | _, _ => false

theorem boundaryLocs_eq_of_beq {xs ys : List BoundaryLoc}
    (h : boundaryLocsBeq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [boundaryLocsBeq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [boundaryLocsBeq] at h
    | cons y ys =>
      unfold boundaryLocsBeq at h
      cases hxy : x.beq y with
      | false => simp [hxy] at h
      | true =>
        simp [hxy] at h
        rw [BoundaryLoc.eq_of_beq hxy, ih h]

/-- First-order machine interface of a function.
    At exported boundaries (`exported = true`), `abiId = 0` denotes the canonical platform
    convention (AAPCS64 / SysV); internal functions (`exported = false`) may carry arbitrary
    `abiId` conventions eliminated at link time by `refines_link`. -/
structure MachIface : Type where
  arity        : Nat
  retArity     : Nat
  preClauses   : List Clause := []
  argLocs      : List BoundaryLoc := []
  retLocs      : List BoundaryLoc := []
  calleeSaved  : Nat := 0          -- packed Nat bitset of callee-saved registers/slots
  footprint    : Nat := 0          -- packed Nat region/capability footprint mask
  stackBound   : NatInf := .Fin 0  -- certified local stack frame bound
  contractHash : UInt64 := 0       -- content digest of model contract
  exported: Bool := false     -- true if exported under canonical platform ABI
  abiId        : UInt64 := 0       -- 0 = canonical platform ABI; >0 = internal ABI convention

/-- Structural comparison of the machine-level ABI fields of two `MachIface`s. -/
def MachIface.abiBeq (a b : MachIface) : Bool :=
  Nat.beq a.arity b.arity &&
  Nat.beq a.retArity b.retArity &&
  boundaryLocsBeq a.argLocs b.argLocs &&
  boundaryLocsBeq a.retLocs b.retLocs &&
  Nat.beq a.calleeSaved b.calleeSaved &&
  Nat.beq a.footprint b.footprint &&
  a.stackBound.beq b.stackBound &&
  Nat.beq a.contractHash.toNat b.contractHash.toNat &&
  Bool.beq a.exported b.exported &&
  Nat.beq a.abiId.toNat b.abiId.toNat

/-! ## 3. Core Specification Precondition Evaluation (`CoreExpr` -> `Prop`) -/

/-- Specification value domain for evaluating `CoreExpr` clauses over exact `Int` arithmetic
    and word-typed Core operations. -/
inductive SpecVal : Type where
  | prop : Bool → SpecVal
  | int  : Int → SpecVal
  | word : W → Nat → SpecVal
  | core : Val → SpecVal

def valToSpecVal : Val → SpecVal
  | .Bool b => .prop b
  | .Word w n => .word w (n % w.modulus)
  | v => .core v

@[inline] def specValToInt : SpecVal → Option Int
  | .int i => some i
  | .word w n => some (Int.ofNat (n % w.modulus))
  | _ => none

@[inline] def specValToCore : SpecVal → Option Val
  | .prop b => some (.Bool b)
  | .word w n => some (.Word w (n % w.modulus))
  | .core v => some v
  | .int i =>
    if decide (0 ≤ i ∧ i < Int.ofNat W.W64.modulus) then
      some (.Word .W64 i.toNat)
    else none

def specValsToCore : List SpecVal → Option (List Val)
  | [] => some []
  | sv :: svs =>
    match specValToCore sv with
    | none => none
    | some v =>
      match specValsToCore svs with
      | none => none
      | some vs => some (v :: vs)

/- Structural equality on token-free runtime `Val`s for `SpecOp.Eq` / `SpecOp.Ne`. -/
mutual

def valSpecBeq : Val → Val → Bool
  | .Unit, .Unit => true
  | .Bool a, .Bool b => Bool.beq a b
  | .Word w1 n1, .Word w2 n2 => W.beq w1 w2 && Nat.beq (n1 % w1.modulus) (n2 % w2.modulus)
  | .Ptr p1, .Ptr p2 => Nat.beq p1 p2
  | .Fn f1, .Fn f2 => FunId.beq f1 f2
  | .Agg t1 r1, .Agg t2 r2 => Nat.beq t1 t2 && valRadixSpecBeq r1 r2
  | .Arr r1, .Arr r2 => valRadixSpecBeq r1 r2
  | _, _ => false

def valRadixSpecBeq : ValRadix → ValRadix → Bool
  | .empty, .empty => true
  | .leaf v1, .leaf v2 => valSpecBeq v1 v2
  | .node sz1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
    .node sz2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
    Nat.beq sz1 sz2 &&
    valRadixSpecBeq a0 b0 && valRadixSpecBeq a1 b1 &&
    valRadixSpecBeq a2 b2 && valRadixSpecBeq a3 b3 &&
    valRadixSpecBeq a4 b4 && valRadixSpecBeq a5 b5 &&
    valRadixSpecBeq a6 b6 && valRadixSpecBeq a7 b7 &&
    valRadixSpecBeq a8 b8 && valRadixSpecBeq a9 b9 &&
    valRadixSpecBeq a10 b10 && valRadixSpecBeq a11 b11 &&
    valRadixSpecBeq a12 b12 && valRadixSpecBeq a13 b13 &&
    valRadixSpecBeq a14 b14 && valRadixSpecBeq a15 b15
  | _, _ => false

end

/- Total structural evaluation of `CoreExpr` / `CoreExprs` entry preconditions.
   Uses truncating `Int.tdiv`/`Int.tmod` for `/` and `%`, and Euclidean `Int.ediv`/`Int.emod`
   for `div_euclid`/`rem_euclid`, while preserving `W` widths for `WordOp`. -/
mutual

def evalPreExpr (args : Radix Val) (numArgs : Nat) : CoreExpr → Option SpecVal
  | .Val opnd =>
    match opnd with
    | .Param k =>
      if natBlt k numArgs then
        match args.get k with
        | some v => some (valToSpecVal v)
        | none => none
      else none
    | .Res _ => none
    | .Lit v => some (valToSpecVal v)
  | .Old k =>
    if natBlt k numArgs then
      match args.get k with
      | some v => some (valToSpecVal v)
      | none => none
    else none
  | .Result _ => none
  | .Call _ _ => some (.prop true)
  | .Op op es =>
    match evalPreExprs args numArgs es with
    | none => none
    | some vs =>
      match op, vs with
      | .IntAdd, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => some (.int (a + b))
        | _, _ => none
      | .IntSub, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => some (.int (a - b))
        | _, _ => none
      | .IntMul, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => some (.int (a * b))
        | _, _ => none
      | .IntTDiv, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => if decide (b = 0) then none else some (.int (Int.tdiv a b))
        | _, _ => none
      | .IntTMod, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => if decide (b = 0) then none else some (.int (Int.tmod a b))
        | _, _ => none
      | .IntEDiv, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => if decide (b = 0) then none else some (.int (Int.ediv a b))
        | _, _ => none
      | .IntEMod, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => if decide (b = 0) then none else some (.int (Int.emod a b))
        | _, _ => none
      | .IntNeg, [v1] =>
        match specValToInt v1 with
        | some a => some (.int (-a))
        | none => none
      | .Lt, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => some (.prop (decide (a < b)))
        | _, _ => none
      | .Le, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => some (.prop (decide (a ≤ b)))
        | _, _ => none
      | .Eq, [.prop a, .prop b] => some (.prop (Bool.beq a b))
      | .Eq, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => some (.prop (decide (a = b)))
        | _, _ =>
          match specValToCore v1, specValToCore v2 with
          | some c1, some c2 => some (.prop (valSpecBeq c1 c2))
          | _, _ => none
      | .Ne, [.prop a, .prop b] => some (.prop (!(Bool.beq a b)))
      | .Ne, [v1, v2] =>
        match specValToInt v1, specValToInt v2 with
        | some a, some b => some (.prop (decide (a ≠ b)))
        | _, _ =>
          match specValToCore v1, specValToCore v2 with
          | some c1, some c2 => some (.prop (!(valSpecBeq c1 c2)))
          | _, _ => none
      | .And, [.prop a, .prop b] => some (.prop (a && b))
      | .Or, [.prop a, .prop b] => some (.prop (a || b))
      | .Not, [.prop a] => some (.prop (!a))
      | .Implies, [.prop a, .prop b] => some (.prop ((!a) || b))
      | .Iff, [.prop a, .prop b] => some (.prop (Bool.beq a b))
      | .WordOp cop, argSvs =>
        match specValsToCore argSvs with
        | none => none
        | some coreArgs =>
          match coreStepOp { eval := fun _ _ => none } { op := cop, tag := .AggMake } coreArgs [] with
          | .Next [rv] _ => some (valToSpecVal rv)
          | _ => none
      | .FreshTok, _ => some (.prop true)
      | _, _ => none

def evalPreExprs (args : Radix Val) (numArgs : Nat) : CoreExprs → Option (List SpecVal)
  | .nil => some []
  | .cons e es =>
    match evalPreExpr args numArgs e with
    | none => none
    | some v =>
      match evalPreExprs args numArgs es with
      | none => none
      | some vs => some (v :: vs)

end

/-- Proposition denoted by a list of `requires` clauses on `(args, tr)`. -/
def evalPreClausesAux (argMap : Radix Val) (numArgs : Nat) : List Clause → Prop
  | [] => True
  | cl :: cls =>
    evalPreExpr argMap numArgs cl.expr = some (.prop true) ∧
    evalPreClausesAux argMap numArgs cls

def evalPreClauses (clauses : List Clause) (args : List Val) (_tr : CoreTrace) : Prop :=
  match clauses with
  | [] => True
  | _ => evalPreClausesAux (Radix.ofList args) args.length clauses

@[simp] theorem evalPreClauses_nil (args : List Val) (tr : CoreTrace) :
    evalPreClauses [] args tr = True := rfl

/-! ## 4. Dialect Requirement Class (`DialectReq`) -/

/-- Dialect-specific interpretation of a function's `D.Spec` as an entry `requires` predicate. -/
class DialectReq (D : Dialect) : Type where
  req : D.Spec → List D.Val → D.St → Prop

/-- Trivial requirement helper for target dialects without source-level preconditions. -/
@[instance_reducible] def DialectReq.trivial (D : Dialect) : DialectReq D :=
  { req := fun _ _ _ => True }

/-- Single-function requirement predicate `funReq fa args s`. -/
@[inline] def funReq {D : Dialect} [DialectReq D] (fd : Fun D) (args : List D.Val) (s : D.St) : Prop :=
  DialectReq.req fd.spec args s

/-- Program-level requirement lookup `progReq p f args s`.
    Returns `True` when `f` is absent from `p.funs` (`run_fun` returns `.Stuck` there, so
    `safe_req` still rejects missing functions while `Rel.init_req` remains independent of
    unmentioned `FunId`s). -/
def progReq {D : Dialect} [DialectReq D] (p : Prog D) (f : FunId) (args : List D.Val) (s : D.St) : Prop :=
  match p.funs.get f with
  | some fd => DialectReq.req fd.spec args s
  | none => True

@[simp] theorem progReq_of_get {D : Dialect} [DialectReq D]
    {p : Prog D} {f : FunId} {fd : Fun D} (h : p.funs.get f = some fd)
    (args : List D.Val) (s : D.St) :
    progReq p f args s = funReq fd args s := by
  simp [progReq, funReq, h]

/-- Canonical `DialectReq` instance for `CoreD Wo X`: evaluates `fd.spec.contract.pre`. -/
instance coreDialectReq (Wo : Oracle) (X : Exts) : DialectReq (CoreD Wo X) where
  req := fun spec args tr => evalPreClauses spec.contract.pre args tr

/-! ## 5. Joint Refinement Relations (`Rel A B`) -/

/-- Whether an outcome is `.Stuck`. -/
@[inline] def Out.isStuck {D : Dialect} : Out D → Bool
  | .Stuck => true
  | _ => false

theorem Out.eq_stuck_iff_isStuck {D : Dialect} (o : Out D) :
    o = .Stuck ↔ o.isStuck = true := by
  cases o <;> simp [Out.isStuck]

/-- Joint refinement relation between dialects `A` and `B`:
    - `funs` maps source `FunId`s to target `FunId`s;
    - `init` jointly relates source `(a, s)` and target `(b, t)` (supporting pointer arguments
      whose referent lives in target memory `t`, and carrying source `requires` via `init_req`);
    - `out` relates finished outcomes `Out A` and `Out B` taking BOTH initial configurations
      `(a, s)` and `(b, t)` for two-state frame preservation. -/
structure Rel (A B : Dialect) : Type where
  funs : FunId → FunId
  init : FunId → List A.Val → A.St → List B.Val → B.St → Prop
  out  : FunId → List A.Val → A.St → List B.Val → B.St → Out A → Out B → Prop

/-- Refinement relation implication `r1.implies r2` (`Composes::compose_canonical`):
    if `p` refines `q` under `r1`, then `p` refines `q` under `r2` (contravariant on `init`,
    covariant on `out`). -/
def Rel.implies {A B : Dialect} (r1 r2 : Rel A B) : Prop :=
  (∀ f, r1.funs f = r2.funs f) ∧
  (∀ f a s b t, r2.init f a s b t → r1.init f a s b t) ∧
  (∀ f a s b t o1 o2, r1.out f a s b t o1 o2 → r2.out f a s b t o1 o2)

theorem Rel.implies_refl {A B : Dialect} (r : Rel A B) : r.implies r :=
  ⟨fun _ => rfl, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩

theorem Rel.implies_trans {A B : Dialect} {r1 r2 r3 : Rel A B}
    (h12 : r1.implies r2) (h23 : r2.implies r3) : r1.implies r3 := by
  rcases h12 with ⟨hf12, hi12, ho12⟩
  rcases h23 with ⟨hf23, hi23, ho23⟩
  refine ⟨fun f => Eq.trans (hf12 f) (hf23 f), ?_, ?_⟩
  · intro f a s b t h3
    exact hi12 f a s b t (hi23 f a s b t h3)
  · intro f a s b t o1 o2 ho1
    exact ho23 f a s b t o1 o2 (ho12 f a s b t o1 o2 ho1)

/-- Law 1 (`out_stuck_reflect`): a target `Stuck` relates only to a source `Stuck`. -/
def Rel.out_stuck_reflect {A B : Dialect} (r : Rel A B) : Prop :=
  ∀ f a s b t o1, r.out f a s b t o1 .Stuck → o1 = .Stuck

/-- Law 2 (`out_nonstuck`): a non-`Stuck` source outcome relates only to non-`Stuck`
    target outcomes. -/
def Rel.out_nonstuck {A B : Dialect} (r : Rel A B) : Prop :=
  ∀ f a s b t o1 o2, o1 ≠ .Stuck → r.out f a s b t o1 o2 → o2 ≠ .Stuck

/-- Constructive equivalence of `out_nonstuck` and `out_stuck_reflect` (zero `Classical`). -/
theorem Rel.out_nonstuck_iff_stuck_reflect {A B : Dialect} (r : Rel A B) :
    r.out_nonstuck ↔ r.out_stuck_reflect := by
  constructor
  · intro hNon f a s b t o1 hOut
    cases o1 with
    | Stuck => rfl
    | Ret _ _ => exact False.elim (hNon f a s b t _ .Stuck (by intro h; nomatch h) hOut rfl)
    | Trapped _ => exact False.elim (hNon f a s b t _ .Stuck (by intro h; nomatch h) hOut rfl)
    | Exhausted => exact False.elim (hNon f a s b t _ .Stuck (by intro h; nomatch h) hOut rfl)
  · intro hRefl f a s b t o1 o2 hNotStuck hOut hEq2
    subst hEq2
    exact hNotStuck (hRefl f a s b t o1 hOut)

/-- Law 3 (`init_req`): `r.init` implies the source precondition family `pre`. -/
def Rel.init_req_for {A B : Dialect} (r : Rel A B)
    (pre : FunId → List A.Val → A.St → Prop) : Prop :=
  ∀ f a s b t, r.init f a s b t → pre f a s

/-- Program-level `init_req`: `r.init` implies `progReq p` for every function in `p`. -/
@[inline] def Rel.init_req {A B : Dialect} [DialectReq A] (p : Prog A) (r : Rel A B) : Prop :=
  r.init_req_for (progReq p)

/-- Single-function `init_req`: `r.init fid` implies `funReq fa`. -/
def Rel.fun_init_req {A B : Dialect} [DialectReq A]
    (fid : FunId) (fa : Fun A) (r : Rel A B) : Prop :=
  ∀ a s b t, r.init fid a s b t → funReq fa a s

/-! ## 6. Relation Combinators & Law Preservation -/

/-- **Combinator 1: Sequential Composition (`Rel.then`)**:
    One existential over the intermediate arguments `b` and state `t`, passed jointly
    to both halves of `init` and to both halves of `out`. -/
def Rel.then {A B C : Dialect} (x : Rel A B) (y : Rel B C) : Rel A C where
  funs := fun f => y.funs (x.funs f)
  init := fun f a s c u =>
    ∃ (b : List B.Val) (t : B.St),
      x.init f a s b t ∧ y.init (x.funs f) b t c u
  out := fun f a s c u o1 o3 =>
    ∃ (b : List B.Val) (t : B.St) (o2 : Out B),
      x.out f a s b t o1 o2 ∧ y.out (x.funs f) b t c u o2 o3

theorem Rel.then_out_stuck_reflect {A B C : Dialect} {x : Rel A B} {y : Rel B C}
    (hx : x.out_stuck_reflect) (hy : y.out_stuck_reflect) :
    (x.then y).out_stuck_reflect := by
  intro f a s c u o1 hOut
  rcases hOut with ⟨b, t, o2, hxOut, hyOut⟩
  have ho2 : o2 = .Stuck := hy (x.funs f) b t c u o2 hyOut
  subst ho2
  exact hx f a s b t o1 hxOut

theorem Rel.then_out_nonstuck {A B C : Dialect} {x : Rel A B} {y : Rel B C}
    (hx : x.out_nonstuck) (hy : y.out_nonstuck) :
    (x.then y).out_nonstuck := by
  intro f a s c u o1 o3 hNot1 hOut
  rcases hOut with ⟨b, t, o2, hxOut, hyOut⟩
  have hNot2 : o2 ≠ .Stuck := hx f a s b t o1 o2 hNot1 hxOut
  exact hy (x.funs f) b t c u o2 o3 hNot2 hyOut

theorem Rel.then_init_req_for {A B C : Dialect} {x : Rel A B} (y : Rel B C)
    {pre : FunId → List A.Val → A.St → Prop}
    (hx : x.init_req_for pre) :
    (x.then y).init_req_for pre := by
  intro f a s c u hInit
  rcases hInit with ⟨b, t, hxInit, _⟩
  exact hx f a s b t hxInit

theorem Rel.then_init_req {A B C : Dialect} [DialectReq A] {p : Prog A}
    {x : Rel A B} (y : Rel B C) (hx : x.init_req p) :
    (x.then y).init_req p :=
  Rel.then_init_req_for y hx

theorem Rel.then_fun_init_req {A B C : Dialect} [DialectReq A]
    {fid : FunId} {fa : Fun A} {x : Rel A B} (y : Rel B C)
    (hx : x.fun_init_req fid fa) :
    (x.then y).fun_init_req fid fa := by
  intro a s c u hInit
  rcases hInit with ⟨b, t, hxInit, _⟩
  exact hx a s b t hxInit

theorem Rel.then_implies_mono {A B C : Dialect}
    {x1 x2 : Rel A B} {y1 y2 : Rel B C}
    (hx : x1.implies x2) (hy : y1.implies y2) :
    (x1.then y1).implies (x2.then y2) := by
  rcases hx with ⟨hfx, hix, hox⟩
  rcases hy with ⟨hfy, hiy, hoy⟩
  refine ⟨fun f => by dsimp [Rel.then]; rw [hfx f, hfy (x2.funs f)], ?_, ?_⟩
  · intro f a s c u ⟨b, t, hx2, hy2⟩
    refine ⟨b, t, hix f a s b t hx2, ?_⟩
    rw [hfx f]
    exact hiy (x2.funs f) b t c u hy2
  · intro f a s c u o1 o3 ⟨b, t, o2, hox1, hoy1⟩
    refine ⟨b, t, o2, hox f a s b t o1 o2 hox1, ?_⟩
    rw [← hfx f]
    exact hoy (x1.funs f) b t c u o2 o3 hoy1

theorem Rel.then_assoc_implies {A B C D : Dialect}
    (x : Rel A B) (y : Rel B C) (z : Rel C D) :
    ((x.then y).then z).implies (x.then (y.then z)) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro f a s d v ⟨b, t, hx, ⟨c, u, hy, hz⟩⟩
    exact ⟨c, u, ⟨b, t, hx, hy⟩, hz⟩
  · intro f a s d v o1 o4 ⟨c, u, o3, ⟨b, t, o2, hox, hoy⟩, hoz⟩
    exact ⟨b, t, o2, hox, ⟨c, u, o3, hoy, hoz⟩⟩

/-- **Combinator 2: Frame Extension (`Rel.frame` & `Rel.retFrame`)**:
    Conjoins a joint initial frame hypothesis `initFrame` and a two-initial-state outcome
    frame invariant `outFrame` (e.g. preserving callee-saved registers and memory outside
    the callee's footprint). Preserves `out_stuck_reflect`, `out_nonstuck`, and `init_req`
    unconditionally! -/
def Rel.frame {A B : Dialect} (r : Rel A B)
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (outFrame : FunId → List A.Val → A.St → List B.Val → B.St → Out A → Out B → Prop) :
    Rel A B where
  funs := r.funs
  init := fun f a s b t => r.init f a s b t ∧ initFrame f a s b t
  out  := fun f a s b t o1 o2 => r.out f a s b t o1 o2 ∧ outFrame f a s b t o1 o2

theorem Rel.frame_out_stuck_reflect {A B : Dialect} {r : Rel A B}
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (outFrame : FunId → List A.Val → A.St → List B.Val → B.St → Out A → Out B → Prop)
    (hr : r.out_stuck_reflect) :
    (r.frame initFrame outFrame).out_stuck_reflect := by
  intro f a s b t o1 hOut
  exact hr f a s b t o1 hOut.1

theorem Rel.frame_out_nonstuck {A B : Dialect} {r : Rel A B}
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (outFrame : FunId → List A.Val → A.St → List B.Val → B.St → Out A → Out B → Prop)
    (hr : r.out_nonstuck) :
    (r.frame initFrame outFrame).out_nonstuck := by
  intro f a s b t o1 o2 hNot1 hOut
  exact hr f a s b t o1 o2 hNot1 hOut.1

theorem Rel.frame_init_req_for {A B : Dialect} {r : Rel A B}
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (outFrame : FunId → List A.Val → A.St → List B.Val → B.St → Out A → Out B → Prop)
    {pre : FunId → List A.Val → A.St → Prop}
    (hr : r.init_req_for pre) :
    (r.frame initFrame outFrame).init_req_for pre := by
  intro f a s b t hInit
  exact hr f a s b t hInit.1

theorem Rel.frame_init_req {A B : Dialect} [DialectReq A] {p : Prog A} {r : Rel A B}
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (outFrame : FunId → List A.Val → A.St → List B.Val → B.St → Out A → Out B → Prop)
    (hr : r.init_req p) :
    (r.frame initFrame outFrame).init_req p :=
  Rel.frame_init_req_for initFrame outFrame hr

/-- Two-state normal-return specialization of `Rel.frame` (`retFrame`), constraining `.Ret`
    outcomes against both initial states `(a, s, b, t)`. -/
def Rel.retFrame {A B : Dialect} (r : Rel A B)
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (retPred : FunId → List A.Val → A.St → List B.Val → B.St →
               List A.Val → A.St → List B.Val → B.St → Prop) :
    Rel A B :=
  r.frame initFrame (fun f a s b t o1 o2 =>
    match o1, o2 with
    | .Ret rA s', .Ret rB t' => retPred f a s b t rA s' rB t'
    | _, _ => True)

theorem Rel.retFrame_out_stuck_reflect {A B : Dialect} {r : Rel A B}
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (retPred : FunId → List A.Val → A.St → List B.Val → B.St →
               List A.Val → A.St → List B.Val → B.St → Prop)
    (hr : r.out_stuck_reflect) :
    (r.retFrame initFrame retPred).out_stuck_reflect :=
  Rel.frame_out_stuck_reflect initFrame _ hr

theorem Rel.retFrame_out_nonstuck {A B : Dialect} {r : Rel A B}
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (retPred : FunId → List A.Val → A.St → List B.Val → B.St →
               List A.Val → A.St → List B.Val → B.St → Prop)
    (hr : r.out_nonstuck) :
    (r.retFrame initFrame retPred).out_nonstuck :=
  Rel.frame_out_nonstuck initFrame _ hr

theorem Rel.retFrame_init_req {A B : Dialect} [DialectReq A] {p : Prog A} {r : Rel A B}
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (retPred : FunId → List A.Val → A.St → List B.Val → B.St →
               List A.Val → A.St → List B.Val → B.St → Prop)
    (hr : r.init_req p) :
    (r.retFrame initFrame retPred).init_req p :=
  Rel.frame_init_req initFrame _ hr

/-- Pointwise binary relation over two lists of equal length (structural recursion). -/
def ListRel2 {α : Type u} {β : Type v} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as_, b :: bs => R a b ∧ ListRel2 R as_ bs
  | _, _ => False

theorem ListRel2.refl {α : Type u} {R : α → α → Prop} (hR : ∀ x, R x x) :
    ∀ xs : List α, ListRel2 R xs xs
  | [] => trivial
  | x :: xs => ⟨hR x, ListRel2.refl hR xs⟩

theorem ListRel2.eq_iff {α : Type u} :
    ∀ (xs ys : List α), ListRel2 (fun a b => a = b) xs ys ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => trivial⟩
  | [], _ :: _ => ⟨fun h => False.elim h, fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => False.elim h, fun h => nomatch h⟩
  | x :: xs, y :: ys => by
    simp only [ListRel2]
    constructor
    · rintro ⟨rfl, hRest⟩
      rw [(ListRel2.eq_iff xs ys).mp hRest]
    · intro hEq
      injection hEq with hHead hTail
      exact ⟨hHead, (ListRel2.eq_iff xs ys).mpr hTail⟩

/-- **Combinator 3: Argument-Wise `Repr` Lifting (`Rel.ofRepr`)**:
    Lifts a value representation `valRepr: A.Val → B.Val → B.St → Prop` (where target values
    may point into target memory `B.St`) and a state relation `stRepr: A.St → B.St → Prop`
    pointwise across argument and return lists under source precondition `pre`.
    When `allowExhaust = true` (MIR -> `a64.phys` step), permits target `.Exhausted`
    against any non-`Stuck` source outcome. -/
def Rel.ofRepr {A B : Dialect}
    (funs : FunId → FunId)
    (pre : FunId → List A.Val → A.St → Prop)
    (valRepr : A.Val → B.Val → B.St → Prop)
    (stRepr : A.St → B.St → Prop)
    (allowExhaust : Bool := false) : Rel A B where
  funs := funs
  init := fun f a s b t =>
    pre f a s ∧ stRepr s t ∧ ListRel2 (fun vA vB => valRepr vA vB t) a b
  out := fun _ _ _ _ _ oA oB =>
    match oA, oB with
    | .Stuck, .Stuck => True
    | .Trapped cA, .Trapped cB => cA = cB
    | .Exhausted, .Exhausted => True
    | _, .Exhausted => oA ≠ .Stuck ∧ allowExhaust = true
    | .Ret rA s', .Ret rB t' =>
      stRepr s' t' ∧ ListRel2 (fun vA vB => valRepr vA vB t') rA rB
    | _, _ => False

theorem Rel.ofRepr_out_stuck_reflect {A B : Dialect}
    (funs : FunId → FunId)
    (pre : FunId → List A.Val → A.St → Prop)
    (valRepr : A.Val → B.Val → B.St → Prop)
    (stRepr : A.St → B.St → Prop)
    (allowExhaust : Bool := false) :
    (Rel.ofRepr funs pre valRepr stRepr allowExhaust).out_stuck_reflect := by
  intro f a s b t o1 hOut
  cases o1 <;> first | rfl | exact False.elim hOut

theorem Rel.ofRepr_out_nonstuck {A B : Dialect}
    (funs : FunId → FunId)
    (pre : FunId → List A.Val → A.St → Prop)
    (valRepr : A.Val → B.Val → B.St → Prop)
    (stRepr : A.St → B.St → Prop)
    (allowExhaust : Bool := false) :
    (Rel.ofRepr funs pre valRepr stRepr allowExhaust).out_nonstuck :=
  (Rel.out_nonstuck_iff_stuck_reflect _).mpr
    (Rel.ofRepr_out_stuck_reflect funs pre valRepr stRepr allowExhaust)

theorem Rel.ofRepr_init_req_for {A B : Dialect}
    (funs : FunId → FunId)
    (pre : FunId → List A.Val → A.St → Prop)
    (valRepr : A.Val → B.Val → B.St → Prop)
    (stRepr : A.St → B.St → Prop)
    (allowExhaust : Bool := false) :
    (Rel.ofRepr funs pre valRepr stRepr allowExhaust).init_req_for pre := by
  intro _ _ _ _ _ hInit
  exact hInit.1

theorem Rel.ofRepr_init_req {A B : Dialect} [DialectReq A] (p : Prog A)
    (funs : FunId → FunId)
    (valRepr : A.Val → B.Val → B.St → Prop)
    (stRepr : A.St → B.St → Prop)
    (allowExhaust : Bool := false) :
    (Rel.ofRepr funs (progReq p) valRepr stRepr allowExhaust).init_req p :=
  Rel.ofRepr_init_req_for funs (progReq p) valRepr stRepr allowExhaust

/-- Identity refinement relation on program `p : Prog A` (guarded by `progReq p`). -/
def Rel.id {A : Dialect} [DialectReq A] (p : Prog A) : Rel A A :=
  Rel.ofRepr (fun f => f) (progReq p) (fun v1 v2 _ => v1 = v2) (fun s1 s2 => s1 = s2) false

theorem Rel.id_out_stuck_reflect {A : Dialect} [DialectReq A] (p : Prog A) :
    (Rel.id p).out_stuck_reflect :=
  Rel.ofRepr_out_stuck_reflect _ _ _ _ false

theorem Rel.id_out_nonstuck {A : Dialect} [DialectReq A] (p : Prog A) :
    (Rel.id p).out_nonstuck :=
  Rel.ofRepr_out_nonstuck _ _ _ _ false

theorem Rel.id_init_req {A : Dialect} [DialectReq A] (p : Prog A) :
    (Rel.id p).init_req p :=
  Rel.ofRepr_init_req p _ _ _ false

/-! ## 7. `DialectBoundary`, Canonical `iface_rel`, and `Composes` -/

/-- Per-dialect boundary projection into canonical `(List Val, CoreTrace)` observations
    under a `MachIface`. -/
class DialectBoundary (D : Dialect) : Type extends DialectReq D where
  /-- Relate `(i, f, args, st)` at entry to canonical `(absArgs, absTrace)`, enforcing
      `D`'s ABI placement (`i.abiId`, `i.argLocs`) and requirement. -/
  entryRepr : MachIface → FunId → List D.Val → D.St → List Val → CoreTrace → Prop
  /-- Relate `(i, f, initArgs, initSt, retVals, retSt)` at normal return to canonical
      `(absRet, absTrace')`, enforcing `D`'s return ABI placement and frame preservation
      (`i.calleeSaved`, memory outside `i.footprint`). -/
  retRepr   : MachIface → FunId → List D.Val → D.St → List D.Val → D.St → List Val → CoreTrace → Prop
  /-- Whether `D` is a physical/machine dialect that admits `Out.Exhausted`. -/
  mayExhaust : Bool := false
  /-- Whether function `fd` matches interface `i`'s specification metadata. -/
  specMatchesIface : Fun D → MachIface → Prop
  /-- Entry representation under `i` establishes `fd`'s requirement `DialectReq.req`. -/
  entry_implies_req :
    ∀ (fd : Fun D) (i : MachIface) (f : FunId) (args : List D.Val) (s : D.St)
      (absArgs : List Val) (tr : CoreTrace),
      specMatchesIface fd i →
      entryRepr i f args s absArgs tr →
      DialectReq.req fd.spec args s

/-- Canonical `DialectBoundary` instance for `CoreD Wo X`. -/
instance coreDialectBoundary (Wo : Oracle) (X : Exts) : DialectBoundary (CoreD Wo X) where
  req := (coreDialectReq Wo X).req
  entryRepr := fun i _ args tr absArgs absTr =>
    args = absArgs ∧ tr = absTr ∧ args.length = i.arity ∧ evalPreClauses i.preClauses absArgs absTr
  retRepr := fun i _ _ _ retVals retTr absRet absTr' =>
    retVals = absRet ∧ retTr = absTr' ∧ retVals.length = i.retArity
  mayExhaust := false
  specMatchesIface := fun fd i =>
    fd.arity = i.arity ∧ fd.spec.contract.pre = i.preClauses
  entry_implies_req := by
    intro fd i _ args s absArgs tr ⟨_, hPreEq⟩ ⟨hArgs, hTr, _, hPre⟩
    subst hArgs; subst hTr
    change evalPreClauses fd.spec.contract.pre args s
    rw [hPreEq]
    exact hPre

/-- Extract the canonical `MachIface` of a Core function `fa`. -/
def coreFunIface {Wo : Oracle} {X : Exts}
    (fa : Fun (CoreD Wo X)) (retArity : Nat := 1)
    (exported : Bool := false) (abiId : UInt64 := 0) : MachIface :=
  { arity := fa.arity
    retArity := retArity
    preClauses := fa.spec.contract.pre
    exported := exported
    abiId := if exported then 0 else abiId }

theorem coreFunIface_matches {Wo : Oracle} {X : Exts}
    (fa : Fun (CoreD Wo X)) (retArity : Nat) (exported : Bool) (abiId : UInt64) :
    DialectBoundary.specMatchesIface fa (coreFunIface fa retArity exported abiId) :=
  ⟨rfl, rfl⟩

/-- **Canonical Machine-Interface Relation (`iface_rel`)**:
    Fixed by `pcb` per `MachIface` `i` so every checker meets its neighbours at one boundary
    relation and consecutive steps compose via `Composes.compose_canonical`. -/
def iface_rel {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (i : MachIface) : Rel A B where
  funs := fun f => f
  init := fun f a s b t =>
    ∃ (absArgs : List Val) (tr : CoreTrace),
      absArgs.length = i.arity ∧
      evalPreClauses i.preClauses absArgs tr ∧
      bA.entryRepr i f a s absArgs tr ∧
      bB.entryRepr i f b t absArgs tr
  out := fun f a s b t oA oB =>
    match oA, oB with
    | .Stuck, .Stuck => True
    | .Trapped cA, .Trapped cB => cA = cB
    | .Exhausted, .Exhausted => True
    | _, .Exhausted =>
      oA ≠ .Stuck ∧ bB.mayExhaust = true
    | .Ret rA s', .Ret rB t' =>
      ∃ (absRet : List Val) (tr' : CoreTrace),
        absRet.length = i.retArity ∧
        bA.retRepr i f a s rA s' absRet tr' ∧
        bB.retRepr i f b t rB t' absRet tr'
    | _, _ => False

theorem iface_rel_out_stuck_reflect {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B] (i : MachIface) :
    (iface_rel (A := A) (B := B) i).out_stuck_reflect := by
  intro f a s b t o1 hOut
  cases o1 <;> first | rfl | exact False.elim hOut

theorem iface_rel_out_nonstuck {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B] (i : MachIface) :
    (iface_rel (A := A) (B := B) i).out_nonstuck :=
  (Rel.out_nonstuck_iff_stuck_reflect _).mpr (iface_rel_out_stuck_reflect i)

theorem iface_rel_fun_init_req {A B : Dialect}
    [bA : DialectBoundary A] [DialectBoundary B]
    {fid : FunId} {fa : Fun A} {i : MachIface}
    (hMatch : bA.specMatchesIface fa i) :
    (iface_rel (A := A) (B := B) i).fun_init_req fid fa := by
  intro a s b t ⟨absArgs, tr, _, _, hEntryA, _⟩
  exact bA.entry_implies_req fa i fid a s absArgs tr hMatch hEntryA

theorem iface_rel_init_req {A B : Dialect}
    [bA : DialectBoundary A] [DialectBoundary B]
    {p : Prog A} {i : MachIface}
    (hAll : ∀ f fa, p.funs.get f = some fa → bA.specMatchesIface fa i) :
    (iface_rel (A := A) (B := B) i).init_req p := by
  intro f a s b t ⟨absArgs, tr, _, _, hEntryA, _⟩
  unfold progReq
  cases hGet : p.funs.get f with
  | none => trivial
  | some fa =>
    exact bA.entry_implies_req fa i f a s absArgs tr (hAll f fa hGet) hEntryA

/-- **`Composes` (`compose_canonical`)**:
    Proved once per intermediate dialect `D`. Relations meeting at `iface_rel i` on both
    sides of `D` compose to `iface_rel i` directly between `A` and `B`. -/
class Composes (D : Dialect) [DialectBoundary D] : Prop where
  compose_canonical :
    ∀ {A B : Dialect} [DialectBoundary A] [DialectBoundary B] (i : MachIface),
      ((iface_rel (A := A) (B := D) i).then (iface_rel (A := D) (B := B) i)).implies
        (iface_rel (A := A) (B := B) i)

/-- General criterion establishing `Composes D` for any non-exhausting intermediate dialect `D`
    whose boundary `entryRepr` is realizable and whose `retRepr` uniquely determines
    the canonical `(absRet, tr')` observation. -/
theorem Composes.ofRealizableDet (D : Dialect) [bD : DialectBoundary D]
    (hNoExhaust : bD.mayExhaust = false)
    (hRealize : ∀ (i : MachIface) (f : FunId) (absArgs : List Val) (tr : CoreTrace),
      absArgs.length = i.arity →
      evalPreClauses i.preClauses absArgs tr →
      ∃ (dArgs : List D.Val) (dSt : D.St), bD.entryRepr i f dArgs dSt absArgs tr)
    (hRetDet : ∀ (i : MachIface) (f : FunId) (b : List D.Val) (t : D.St)
      (rD : List D.Val) (t' : D.St)
      (absRet1 absRet2 : List Val) (tr1 tr2 : CoreTrace),
      bD.retRepr i f b t rD t' absRet1 tr1 →
      bD.retRepr i f b t rD t' absRet2 tr2 →
      absRet1 = absRet2 ∧ tr1 = tr2) :
    Composes D where
  compose_canonical := by
    intro A B bA bB i
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro f a s c u ⟨absArgs, tr, hLen, hPre, hEA, hEB⟩
      rcases hRealize i f absArgs tr hLen hPre with ⟨b, t, hED⟩
      exact ⟨b, t, ⟨absArgs, tr, hLen, hPre, hEA, hED⟩, ⟨absArgs, tr, hLen, hPre, hED, hEB⟩⟩
    · intro f a s c u oA oB ⟨b, t, oD, hOut1, hOut2⟩
      dsimp only [iface_rel] at hOut1 hOut2 ⊢
      cases oA with
      | Stuck =>
        cases oD with
        | Stuck =>
          cases oB with
          | Stuck => trivial
          | Exhausted => exact False.elim (hOut2.1 rfl)
          | Ret _ _ | Trapped _ => exact False.elim hOut2
        | Exhausted =>
          have hEx1 := hOut1.2
          rw [hNoExhaust] at hEx1
          nomatch hEx1
        | Ret _ _ | Trapped _ => exact False.elim hOut1
      | Trapped cA =>
        cases oD with
        | Trapped cD =>
          have hc1 : cA = cD := hOut1
          subst hc1
          cases oB with
          | Trapped cB => exact hOut2
          | Exhausted =>
            refine And.intro (fun h => nomatch h) hOut2.2
          | Ret _ _ | Stuck => exact False.elim hOut2
        | Exhausted =>
          have hEx1 := hOut1.2
          rw [hNoExhaust] at hEx1
          nomatch hEx1
        | Ret _ _ | Stuck => exact False.elim hOut1
      | Exhausted =>
        cases oD with
        | Exhausted =>
          cases oB with
          | Exhausted => trivial
          | Ret _ _ | Trapped _ | Stuck => exact False.elim hOut2
        | Ret _ _ | Trapped _ | Stuck => exact False.elim hOut1
      | Ret rA s' =>
        cases oD with
        | Ret rD t' =>
          rcases hOut1 with ⟨absRet1, tr1, hLen1, hRA, hRD1⟩
          cases oB with
          | Ret rB u' =>
            rcases hOut2 with ⟨absRet2, tr2, _, hRD2, hRB⟩
            rcases hRetDet i f b t rD t' absRet1 absRet2 tr1 tr2 hRD1 hRD2 with ⟨rfl, rfl⟩
            exact ⟨absRet1, tr1, hLen1, hRA, hRB⟩
          | Exhausted =>
            exact And.intro (fun h => nomatch h) hOut2.2
          | Trapped _ | Stuck => exact False.elim hOut2
        | Exhausted =>
          have hEx1 := hOut1.2
          rw [hNoExhaust] at hEx1
          nomatch hEx1
        | Trapped _ | Stuck => exact False.elim hOut1

/-- `CoreD Wo X` implements `Composes` (`compose_canonical`). -/
instance coreComposes (Wo : Oracle) (X : Exts) : Composes (CoreD Wo X) :=
  Composes.ofRealizableDet (CoreD Wo X)
    rfl
    (fun _ _ absArgs tr hLen hPre => ⟨absArgs, tr, rfl, rfl, hLen, hPre⟩)
    (fun _ _ _ _ _ _ _ _ _ _ ⟨hR1, hT1, _⟩ ⟨hR2, hT2, _⟩ =>
      ⟨Eq.trans hR1.symm hR2, Eq.trans hT1.symm hT2⟩)

end
end Pcb

