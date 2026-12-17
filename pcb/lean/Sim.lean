/-
  pcb/lean/Sim.lean
  Tactile Core Calculus (L2 `pcb`): Simulation Witnesses, Reflective & Proved Rules,
  `SymCorr`, Single-Pass Generic Simulation Checker (`sim_check_fun`), Soundness (`Sim.sound_fun`),
  and Core-to-Core `corr_core`.:


  - Data types (`numNested = 0`): `Placement`, `Loc`, `HeadMap`, `CallMap`, `FactUse`,
    `RegionFacts`, `LiveSet`, `SymOp`, mutual `SymPat`/`SymPats`, `Rule`, `WalkEntry`, `SimWitness`.
  - Symbolic semantics (`SymEnv`, `symEvalOp`, `sym_eval`, `rule_valid`) over masked `Nat` + `Radix`,
    reflective normalizer `rule_check`, and machine-checked `rule_check_sound`.
  - `no_trap`, `ReachesFrom`, `Fact`, `Cites`, `cites_hold_prog`, `cites_hold`, and `Checker`.
  - `ScalarSort`, `Interior`, `ReprLaw`, and `SymCorr` with its 3 laws (`sym_a_sound`,
    `sym_b_sound`, `repr_sound`).
  - `sim_check_fun`: single linear block walk over `fb.blocks` consuming `w.walk` and `w.facts`
    sequentially in order, bit-testing packed `RegionFacts` and store kill masks, verifying
    post-fixpoint `LiveSet` liveness, and checking target & source cut-set acyclicity.
  - `Sim.sound_prog`, `Sim.sound_fun`, and `Sim K: Checker A B`, proved from `K`'s 3 laws.
  - Core-to-Core `corr_core` (`SymCorr (CoreD Wo X) (CoreD Wo X)`) with full proofs of
    `evalChkBin_next_eq_evalWrapBin`, `sym_a_sound`, `sym_b_sound`, and `repr_sound`.

  Zero nested inductives, zero `sorry`, zero `axiom`, zero `Classical`, zero `partial`/`unsafe`.
-/

import pcb.lean.Trans

namespace Pcb
noncomputable section

/-! ## 1. Simulation Witness Data Structures (`numNested = 0`) -/

/-- Target storage placement of a value-numbered node. -/
inductive Placement : Type where
  | Slot   : Nat → Placement         -- SSA / closed-block local slot
  | Reg    : Nat → Placement         -- physical or virtual machine register
  | Frame  : Nat → Nat → Placement   -- stack frame byte offset and byte size
  | Slice  : Nat → Nat → Placement   -- fat-pointer pair (ptr placement, len placement)
  | Region : Nat → Placement         -- linear token memory region bit index
  | Erased : Placement               -- ghost token erased at runtime
  deriving DecidableEq, Repr

@[inline] def Placement.beq : Placement → Placement → Bool
  | .Slot a, .Slot b => Nat.beq a b
  | .Reg a, .Reg b => Nat.beq a b
  | .Frame o1 s1, .Frame o2 s2 => Nat.beq o1 o2 && Nat.beq s1 s2
  | .Slice p1 l1, .Slice p2 l2 => Nat.beq p1 p2 && Nat.beq l1 l2
  | .Region a, .Region b => Nat.beq a b
  | .Erased, .Erased => true
  | _, _ => false

theorem Placement.eq_of_beq {a b : Placement} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> simp [Placement.beq] at h ⊢ <;> exact h

/-- Location record for a value-numbered walk entry (`CertErr`):
    names the corresponding source symbolic DAG node ID in `srcBlk` and its target `Placement`. -/
structure Loc : Type where
  srcNode   : Nat
  placement : Placement := .Slot 0
  deriving DecidableEq, Repr

@[inline] def Loc.beq (a b : Loc) : Bool :=
  Nat.beq a.srcNode b.srcNode && a.placement.beq b.placement

theorem Loc.eq_of_beq {a b : Loc} (h : a.beq b = true) : a = b := by
  cases a with | mk sn1 pl1 =>
  cases b with | mk sn2 pl2 =>
  simp [Loc.beq] at h
  rw [h.1, Placement.eq_of_beq h.2]

/-- Per-target-block mapping to its source block and parameter source node IDs. -/
structure HeadMap : Type where
  srcBlk     : Nat
  paramNodes : List Nat
  paramLocs  : List Loc := []
  isCut      : Bool := false
  lockstep   : Bool := false
  deriving DecidableEq, Repr

/-- Target call point to source call point correspondence. -/
structure CallMap : Type where
  tgtPt    : Pt
  srcBlk   : Nat
  srcAt    : Nat
  argLocs  : List Loc := []
  retLocs  : List Loc := []
  savedSet : Nat := 0
  deriving DecidableEq, Repr

/-- A cited safety fact in walk order: target point, source point whose check is dropped,
    and numbered `NoTrap` site ID in `fa.sites`. -/
structure FactUse : Type where
  tgtPt : Pt
  srcPt : Pt
  site  : Nat
  deriving DecidableEq, Repr

/-- Per-block packed token-region fact mask and sequential store kill masks. -/
structure RegionFacts : Type where
  entryMask  : Nat
  storeKills : List Nat := []
  deriving DecidableEq, Repr

/-- Per-block packed `Nat` liveness sets verified as a backward post-fixpoint. -/
structure LiveSet : Type where
  liveIn      : Nat
  liveOut     : Nat
  instLiveOut : List Nat := []
  deriving DecidableEq, Repr

/-- Symbolic operation vocabulary into which dialects map their operations.
    Includes the `Word`, `Cmp`, `Conv`, `Field`, `Elem`, `Load`, `Store`, `Ext`
    plus signed/structural Core constructors so `Chk`/`Wrap` and `Index`/`IndexU` share readings. -/
inductive SymOp : Type where
  | Word     : Bin → W → SymOp
  | WordSg   : Bin → Sg → W → SymOp
  | Cmp      : CmpRel → Sg → W → SymOp
  | Conv     : Sg → W → W → SymOp
  | Trunc    : W → W → SymOp
  | Narrow   : Sg → W → Sg → W → SymOp
  | BitNot   : W → SymOp
  | BoolNot  : SymOp
  | Select   : SymOp
  | Field    : Nat → SymOp
  | Take     : Nat → SymOp
  | SetField : Nat → SymOp
  | Make     : Nat → Nat → SymOp
  | Tag      : SymOp
  | ArrSplat : Nat → SymOp
  | Elem     : SymOp
  | ElemUpd  : SymOp
  | Len      : SymOp
  | SubSlice : SymOp
  | Load     : Nat → SymOp
  | Store    : Nat → SymOp
  | PtrAdd   : Nat → SymOp
  | TokOp    : TokPrim → SymOp
  | SliceOf  : Nat → SymOp
  | FnRef    : FunId → SymOp
  | Ext      : OpKey → SymOp
  deriving DecidableEq, Repr

/-- Direct single-level flat equality on `SymOp` (avoids giant 26×26 `match_1` kernel reduction). -/
def SymOp.beq (a b : SymOp) : Bool :=
  match a with
  | .Word b1 w1 => match b with | .Word b2 w2 => Bin.beq b1 b2 && W.beq w1 w2 | _ => false
  | .WordSg b1 s1 w1 => match b with | .WordSg b2 s2 w2 => Bin.beq b1 b2 && Sg.beq s1 s2 && W.beq w1 w2 | _ => false
  | .Cmp r1 s1 w1 => match b with | .Cmp r2 s2 w2 => CmpRel.beq r1 r2 && Sg.beq s1 s2 && W.beq w1 w2 | _ => false
  | .Conv s1 f1 t1 => match b with | .Conv s2 f2 t2 => Sg.beq s1 s2 && W.beq f1 f2 && W.beq t1 t2 | _ => false
  | .Trunc f1 t1 => match b with | .Trunc f2 t2 => W.beq f1 f2 && W.beq t1 t2 | _ => false
  | .Narrow sf1 wf1 st1 wt1 =>
    match b with
    | .Narrow sf2 wf2 st2 wt2 => Sg.beq sf1 sf2 && W.beq wf1 wf2 && Sg.beq st1 st2 && W.beq wt1 wt2
    | _ => false
  | .BitNot w1 => match b with | .BitNot w2 => W.beq w1 w2 | _ => false
  | .BoolNot => match b with | .BoolNot => true | _ => false
  | .Select => match b with | .Select => true | _ => false
  | .Make ty1 tg1 => match b with | .Make ty2 tg2 => Nat.beq ty1 ty2 && Nat.beq tg1 tg2 | _ => false
  | .Field i1 => match b with | .Field i2 => Nat.beq i1 i2 | _ => false
  | .Take i1 => match b with | .Take i2 => Nat.beq i1 i2 | _ => false
  | .Tag => match b with | .Tag => true | _ => false
  | .SetField i1 => match b with | .SetField i2 => Nat.beq i1 i2 | _ => false
  | .ArrSplat i1 => match b with | .ArrSplat i2 => Nat.beq i1 i2 | _ => false
  | .Elem => match b with | .Elem => true | _ => false
  | .ElemUpd => match b with | .ElemUpd => true | _ => false
  | .Len => match b with | .Len => true | _ => false
  | .SubSlice => match b with | .SubSlice => true | _ => false
  | .Load i1 => match b with | .Load i2 => Nat.beq i1 i2 | _ => false
  | .Store i1 => match b with | .Store i2 => Nat.beq i1 i2 | _ => false
  | .PtrAdd i1 => match b with | .PtrAdd i2 => Nat.beq i1 i2 | _ => false
  | .TokOp tp1 => match b with | .TokOp tp2 => TokPrim.beq tp1 tp2 | _ => false
  | .SliceOf i1 => match b with | .SliceOf i2 => Nat.beq i1 i2 | _ => false
  | .FnRef f1 => match b with | .FnRef f2 => FunId.beq f1 f2 | _ => false
  | .Ext k1 => match b with | .Ext k2 => OpKey.beq k1 k2 | _ => false

theorem Bin.eq_of_beq {a b : Bin} (h : Bin.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem Sg.eq_of_beq {a b : Sg} (h : Sg.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem CmpRel.eq_of_beq {a b : CmpRel} (h : CmpRel.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem TokPrim.eq_of_beq {a b : TokPrim} (h : TokPrim.beq a b = true) : a = b := by
  cases a <;> cases b <;> simp [TokPrim.beq] at h ⊢ <;> exact h

theorem SymOp.eq_of_beq {a b : SymOp} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> simp only [SymOp.beq, Bool.and_eq_true] at h
  all_goals try contradiction
  all_goals try rfl
  · rw [Bin.eq_of_beq h.1, W.eq_of_beq h.2]
  · rw [Bin.eq_of_beq h.1.1, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [CmpRel.eq_of_beq h.1.1, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [Sg.eq_of_beq h.1.1, W.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [W.eq_of_beq h.1, W.eq_of_beq h.2]
  · rw [Sg.eq_of_beq h.1.1.1, W.eq_of_beq h.1.1.2, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [W.eq_of_beq h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [TokPrim.eq_of_beq h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [FunId.eq_of_beq h]
  · rw [OpKey.eq_of_beq h]

/-- Direct `@List.rec` structural `List Nat` equality helper (zero `List.brecOn`). -/
def natListBeq (xs ys : List Nat) : Bool :=
  @List.rec Nat (fun _ => List Nat → Bool)
    (fun bs => match bs with | [] => true | _ :: _ => false)
    (fun x _ ih bs =>
      match bs with
      | [] => false
      | y :: ys =>
        match Nat.beq x y with
        | false => false
        | true => ih ys)
    xs ys

theorem natList_eq_of_beq {xs ys : List Nat} (h : natListBeq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [natListBeq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [natListBeq] at h
    | cons y ys =>
      change (match Nat.beq x y with | false => false | true => natListBeq xs ys) = true at h
      cases hxy : Nat.beq x y with
      | false => rw [hxy] at h; nomatch h
      | true =>
        rw [hxy] at h; dsimp only at h
        rw [Nat.eq_of_beq_eq_true hxy, ih h]

/-
  Mutual inductive pair `SymPat` / `SymPats` avoiding `List SymPat` nesting (`numNested = 0`).
-/
mutual

inductive SymPat : Type where
  | Var  : Nat → SymPat
  | Lit  : Nat → SymPat
  | Op   : SymOp → SymPats → SymPat
  | Calc : ExtRef → List Nat → SymPat

inductive SymPats : Type where
  | nil  : SymPats
  | cons : SymPat → SymPats → SymPats

end

@[inline] def ExtRef.beq (a b : ExtRef) : Bool :=
  Nat.beq a.raw.toNat b.raw.toNat

theorem ExtRef.eq_of_beq {a b : ExtRef} (h : ExtRef.beq a b = true) : a = b := by
  cases a with | mk ra =>
  cases b with | mk rb =>
  have hn : ra.toNat = rb.toNat := Nat.eq_of_beq_eq_true h
  have hu : ra = rb := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  subst hu; rfl

mutual

def SymPat.beq : SymPat → SymPat → Bool
  | .Var i, .Var j => Nat.beq i j
  | .Lit a, .Lit b => Nat.beq a b
  | .Op op1 ps1, .Op op2 ps2 =>
    match op1.beq op2 with
    | false => false
    | true => SymPats.beq ps1 ps2
  | .Calc r1 vs1, .Calc r2 vs2 => ExtRef.beq r1 r2 && natListBeq vs1 vs2
  | _, _ => false

def SymPats.beq : SymPats → SymPats → Bool
  | .nil, .nil => true
  | .cons p1 ps1, .cons p2 ps2 =>
    match p1.beq p2 with
    | false => false
    | true => SymPats.beq ps1 ps2
  | _, _ => false

end

mutual

theorem SymPat.eq_of_beq : ∀ {p1 p2 : SymPat}, p1.beq p2 = true → p1 = p2
  | .Var i, .Var j, h => by
    simp [SymPat.beq] at h; rw [h]
  | .Lit a, .Lit b, h => by
    simp [SymPat.beq] at h; rw [h]
  | .Op op1 ps1, .Op op2 ps2, h => by
    unfold SymPat.beq at h
    cases hop : op1.beq op2 with
    | false => simp [hop] at h
    | true =>
      simp [hop] at h
      rw [SymOp.eq_of_beq hop, SymPats.eq_of_beq h]
  | .Calc r1 vs1, .Calc r2 vs2, h => by
    simp [SymPat.beq] at h
    rw [ExtRef.eq_of_beq h.1, natList_eq_of_beq h.2]
  | .Var _, .Lit _, h | .Var _, .Op _ _, h | .Var _, .Calc _ _, h
  | .Lit _, .Var _, h | .Lit _, .Op _ _, h | .Lit _, .Calc _ _, h
  | .Op _ _, .Var _, h | .Op _ _, .Lit _, h | .Op _ _, .Calc _ _, h
  | .Calc _ _, .Var _, h | .Calc _ _, .Lit _, h | .Calc _ _, .Op _ _, h => by
    simp [SymPat.beq] at h

theorem SymPats.eq_of_beq : ∀ {ps1 ps2 : SymPats}, ps1.beq ps2 = true → ps1 = ps2
  | .nil, .nil, _ => rfl
  | .cons p1 ps1, .cons p2 ps2, h => by
    unfold SymPats.beq at h
    cases hp : p1.beq p2 with
    | false => simp [hp] at h
    | true =>
      simp [hp] at h
      rw [SymPat.eq_of_beq hp, SymPats.eq_of_beq h]
  | .nil, .cons _ _, h | .cons _ _, .nil, h => by
    simp [SymPats.beq] at h

end

/-- Symbolic rewrite / instruction-selection rule. -/
structure Rule : Type where
  lhs  : SymPat
  rhs  : SymPat
  side : Option ExtRef := none

/-- One value-numbered target instruction entry in `SimWitness.walk`. -/
structure WalkEntry : Type where
  op   : SymOp
  args : List Nat
  loc  : Loc
  rule : Option Rule := none

/-- Per-function simulation witness. -/
structure SimWitness : Type where
  heads       : Tree Nat HeadMap
  calls       : Tree Nat CallMap
  walk        : List WalkEntry
  facts       : List FactUse
  regions     : Radix RegionFacts
  live        : Radix LiveSet
  srcPtSite   : Tree Nat Nat := .leaf
  tgtPtSite   : Tree Nat Nat := .leaf
  srcTopoRank : Tree Nat Nat := .leaf
  tgtTopoRank : Tree Nat Nat := .leaf
  srcCutSet   : Tree Nat Bool := .leaf

/-! ## 2. Symbolic Semantics (`sym_eval`, `rule_valid`, `rule_check`, `rule_check_sound`) -/

/-- Scalar sort discipline for symbolic `Rule` rewrites (`Word w`, `anyWord` shift amount, or `Bool`). -/
inductive ScalarSort : Type where
  | word    : W → ScalarSort
  | anyWord : ScalarSort
  | bool    : ScalarSort
  deriving DecidableEq, Repr

@[inline] def ScalarSort.beq : ScalarSort → ScalarSort → Bool
  | .word w1, .word w2 => W.beq w1 w2
  | .anyWord, .anyWord => true
  | .bool, .bool => true
  | _, _ => false

@[inline] def ScalarSort.isConcrete : ScalarSort → Bool
  | .word _ | .bool => true
  | .anyWord => false

/-- Subsumption `lhsSort ⊑ rhsSort` (any concrete `.word w` can feed `.anyWord` shift amount). -/
@[inline] def ScalarSort.subsumes : ScalarSort → ScalarSort → Bool
  | .word _, .anyWord => true
  | s1, s2 => s1.beq s2

theorem ScalarSort.eq_of_beq {a b : ScalarSort} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> simp [ScalarSort.beq] at h ⊢
  exact W.eq_of_beq h

/-- Interpretation of userland `#[ext_op]` scalar definitions, `Calc` constants, and side conditions. -/
structure SymEnv : Type where
  ext             : OpKey → List Nat → Option Nat := fun _ _ => none
  extSorts        : OpKey → Option (List ScalarSort × ScalarSort) := fun _ => none
  calcFn          : ExtRef → List Nat → Option Nat := fun _ _ => none
  side            : ExtRef → Radix Nat → Prop := fun _ _ => False
  checkSide       : ExtRef → Radix Nat → Bool := fun _ _ => false
  checkSide_sound :
    ∀ (ref : ExtRef) (litEnv valEnv : Radix Nat),
      (∀ v c, litEnv.get v = some c → valEnv.get v = some c) →
      checkSide ref litEnv = true →
      side ref valEnv := by
    intro _ _ _ _ h; nomatch h

/-- Pure computational projection of `SymEnv` (zero `Prop` / proof fields) for `SymCorrData`. -/
structure SymEnvData : Type where
  extSorts  : OpKey → Option (List ScalarSort × ScalarSort) := fun _ => none
  calcFn    : ExtRef → List Nat → Option Nat := fun _ _ => none
  checkSide : ExtRef → Radix Nat → Bool := fun _ _ => false

@[inline] def SymEnv.toData (E : SymEnv) : SymEnvData :=
  { extSorts := E.extSorts, calcFn := E.calcFn, checkSide := E.checkSide }

/-- Derive a scalar `SymEnv` from a Core `Exts` table for single-word / boolean extension ops. -/
def SymEnv.ofExts (X : Exts) (wDefault : W := .W64) : SymEnv where
  ext := fun key ns =>
    let vs := ns.map (fun n => Val.Word wDefault (n % wDefault.modulus))
    match X.eval key vs with
    | some [.Word w out] => some (out % w.modulus)
    | some [.Bool b] => some (if b then 1 else 0)
    | _ => none

/-- Masked-`Nat` evaluation of one `SymOp`. -/
def symEvalOp (E : SymEnv) (op : SymOp) (args : List Nat) : Option Nat :=
  match op, args with
  | .Word b w, [x, y] => evalWrapBin b w (.ArithWrap b .U w) x y
  | .WordSg b sg w, [x, y] => evalWrapBin b w (.ArithWrap b sg w) x y
  | .Cmp rel sg w, [x, y] => some (if evalCmp rel sg w x y then 1 else 0)
  | .Conv sg wFrom wTo, [x] => evalWiden sg wFrom wTo x
  | .Trunc wFrom wTo, [x] =>
    if Nat.ble wTo.bits wFrom.bits then some ((x % wFrom.modulus) % wTo.modulus) else none
  | .Narrow sg1 w1 sg2 w2, [x] => evalNarrow sg1 w1 sg2 w2 x
  | .BitNot w, [x] => some (w.maxVal - (x % w.modulus))
  | .BoolNot, [x] => if Nat.ble x 1 then some (1 - x) else none
  | .Select, [c, v1, v2] =>
    if Nat.beq c 1 then some v1 else if Nat.beq c 0 then some v2 else none
  | .Ext key, xs => E.ext key xs
  | _, _ => none

/-- Look up a list of variable indices in `env : Radix Nat` via O(log_16 N) `Radix.get`. -/
def lookupSymVars (env : Radix Nat) : List Nat → Option (List Nat)
  | [] => some []
  | v :: vs =>
    match env.get v with
    | none => none
    | some val =>
      match lookupSymVars env vs with
      | none => none
      | some rest => some (val :: rest)

/- **`sym_eval`**:
   Total structural evaluation of `SymPat` / `SymPats` over `Radix Nat`. -/
mutual

def sym_eval (E : SymEnv) (pat : SymPat) (env : Radix Nat) : Option Nat :=
  match pat with
  | .Var i => env.get i
  | .Lit c => some c
  | .Op sop pats =>
    match sym_eval_list E pats env with
    | none => none
    | some vs => symEvalOp E sop vs
  | .Calc ref vars =>
    match lookupSymVars env vars with
    | none => none
    | some vs => E.calcFn ref vs

def sym_eval_list (E : SymEnv) (pats : SymPats) (env : Radix Nat) : Option (List Nat) :=
  match pats with
  | .nil => some []
  | .cons p ps =>
    match sym_eval E p env with
    | none => none
    | some v =>
      match sym_eval_list E ps env with
      | none => none
      | some vs => some (v :: vs)

end

/-- Optional side condition of a `Rule`. -/
def ruleSideHolds (E : SymEnv) (side : Option ExtRef) (env : Radix Nat) : Prop :=
  match side with
  | none => True
  | some ref => E.side ref env

/-- **`rule_valid`**:
    For every valuation `env: Radix Nat` satisfying `r.side`, `r.lhs` and `r.rhs` evaluate
    to the exact same masked-`Nat` result. -/
def rule_valid (E : SymEnv) (r : Rule) : Prop :=
  ∀ env : Radix Nat,
    ruleSideHolds E r.side env →
    sym_eval E r.lhs env = sym_eval E r.rhs env

/-! ### Reflective Rule Normalizer (`rule_check`) & `rule_check_sound` -/

/-- Whether a `Bin` operator is commutative on `w`-bit words. -/
@[inline] def Bin.isComm : Bin → Bool
  | .Add | .Mul | .And | .Or | .Xor => true
  | _ => false

/-- Syntactic test guaranteeing that whenever `sym_eval E p env = some v`, `v < w.modulus`. -/
def patIsMaskedAt (w : W) : SymPat → Bool
  | .Lit c => natBlt c w.modulus
  | .Op (.Word b w') _ =>
    W.beq w' w &&
    match b with
    | .Add | .Sub | .Mul | .And | .Or | .Xor | .Shl | .Div | .Rem => true
    | .Shr => false
  | .Op (.BitNot w') _ => W.beq w' w
  | .Op (.Trunc _ wTo) _ => W.beq wTo w
  | .Op (.Narrow _ _ _ wTo) _ => W.beq wTo w
  | _ => false

theorem patIsMaskedAt_lt {E : SymEnv} {w : W} {p : SymPat} {env : Radix Nat} {v : Nat}
    (hMask : patIsMaskedAt w p = true)
    (hEval : sym_eval E p env = some v) :
    v < w.modulus := by
  have hModPos : 0 < w.modulus := W.modulus_pos w
  cases p with
  | Var _ => simp [patIsMaskedAt] at hMask
  | Calc _ _ => simp [patIsMaskedAt] at hMask
  | Lit c =>
    simp [sym_eval] at hEval
    subst hEval
    simp [patIsMaskedAt, natBlt_eq_true] at hMask
    exact hMask
  | Op sop sub =>
    cases sop with
    | Word b w' =>
      simp only [patIsMaskedAt, Bool.and_eq_true] at hMask
      have hw : w' = w := W.eq_of_beq hMask.1
      subst hw
      simp only [sym_eval] at hEval
      cases hList : sym_eval_list E sub env with
      | none => simp [hList] at hEval
      | some vs =>
        rw [hList] at hEval
        cases vs with
        | nil => simp [symEvalOp] at hEval
        | cons x xs =>
          cases xs with
          | nil => simp [symEvalOp] at hEval
          | cons y ys =>
            cases ys with
            | cons _ _ => simp [symEvalOp] at hEval
            | nil =>
              cases b <;> simp only [symEvalOp, evalWrapBin, PrimKey.isSigned] at hMask hEval
              · simp at hEval; subst hEval; exact Nat.mod_lt _ hModPos
              · simp at hEval; subst hEval; exact Nat.mod_lt _ hModPos
              · simp at hEval; subst hEval; exact Nat.mod_lt _ hModPos
              · split at hEval
                · nomatch hEval
                · simp at hEval; subst hEval
                  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ hModPos)
              · split at hEval
                · next h0 => nomatch hEval
                · next h0 =>
                  simp at hEval; subst hEval
                  simp [Nat.beq_eq] at h0
                  exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ hModPos)
              · simp at hEval; subst hEval
                exact Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ hModPos)
              · simp at hEval; subst hEval
                have hx : x % w'.modulus < 2 ^ w'.bits := by
                  rw [← W.modulus_eq_pow]; exact Nat.mod_lt _ hModPos
                have hy : y % w'.modulus < 2 ^ w'.bits := by
                  rw [← W.modulus_eq_pow]; exact Nat.mod_lt _ hModPos
                exact Nat.lt_of_lt_of_eq (Nat.or_lt_two_pow hx hy) (W.modulus_eq_pow w').symm
              · simp at hEval; subst hEval
                have hx : x % w'.modulus < 2 ^ w'.bits := by
                  rw [← W.modulus_eq_pow]; exact Nat.mod_lt _ hModPos
                have hy : y % w'.modulus < 2 ^ w'.bits := by
                  rw [← W.modulus_eq_pow]; exact Nat.mod_lt _ hModPos
                exact Nat.lt_of_lt_of_eq (Nat.xor_lt_two_pow hx hy) (W.modulus_eq_pow w').symm
              · simp at hEval; subst hEval; exact Nat.mod_lt _ hModPos
              · nomatch hMask.2
    | BitNot w' =>
      simp only [patIsMaskedAt] at hMask
      have hw : w' = w := W.eq_of_beq hMask
      subst hw
      simp only [sym_eval] at hEval
      cases hList : sym_eval_list E sub env with
      | none => simp [hList] at hEval
      | some vs =>
        rw [hList] at hEval
        cases vs with
        | nil => simp [symEvalOp] at hEval
        | cons x xs =>
          cases xs with
          | cons _ _ => simp [symEvalOp] at hEval
          | nil =>
            simp [symEvalOp] at hEval
            subst hEval
            have hMaxLt : w'.maxVal < w'.modulus := by cases w' <;> decide
            omega
    | Trunc wFrom wTo =>
      simp only [patIsMaskedAt] at hMask
      have hw : wTo = w := W.eq_of_beq hMask
      subst hw
      simp only [sym_eval] at hEval
      cases hList : sym_eval_list E sub env with
      | none => simp [hList] at hEval
      | some vs =>
        rw [hList] at hEval
        cases vs with
        | nil => simp [symEvalOp] at hEval
        | cons x xs =>
          cases xs with
          | cons _ _ => simp [symEvalOp] at hEval
          | nil =>
            simp only [symEvalOp] at hEval
            split at hEval <;> simp at hEval
            subst hEval
            exact Nat.mod_lt _ hModPos
    | Narrow sg1 w1 sg2 wTo =>
      simp only [patIsMaskedAt] at hMask
      have hw : wTo = w := W.eq_of_beq hMask
      subst hw
      simp only [sym_eval] at hEval
      cases hList : sym_eval_list E sub env with
      | none => simp [hList] at hEval
      | some vs =>
        rw [hList] at hEval
        cases vs with
        | nil => simp [symEvalOp] at hEval
        | cons x xs =>
          cases xs with
          | cons _ _ => simp [symEvalOp] at hEval
          | nil =>
            simp only [symEvalOp, evalNarrow] at hEval
            have hHalfLt : wTo.half < wTo.modulus := by cases wTo <;> decide
            cases sg1 <;> cases sg2 <;> simp only at hEval
            · split at hEval <;> simp at hEval
              next hc => subst hEval; exact natBlt_eq_true.mp hc
            · split at hEval <;> simp at hEval
              next hc => subst hEval; exact Nat.lt_trans (natBlt_eq_true.mp hc) hHalfLt
            · split at hEval <;> simp at hEval
              next hc =>
                subst hEval
                simp [Bool.and_eq_true, natBlt_eq_true] at hc
                exact hc.2
            · split at hEval
              · split at hEval <;> simp at hEval
                next hc2 => subst hEval; exact Nat.lt_trans (natBlt_eq_true.mp hc2) hHalfLt
              · split at hEval <;> simp at hEval
                next hle =>
                  subst hEval
                  have hMod1 : x % w1.modulus < w1.modulus := Nat.mod_lt _ (W.modulus_pos w1)
                  omega
    | _ => simp [patIsMaskedAt] at hMask

/-- Detect exact power-of-two exponent `k < bound` (`c == 2^k`). -/
def findPow2Below (c : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if Nat.beq c (Nat.shiftLeft 1 k) then some k
    else findPow2Below c k

theorem findPow2Below_spec {c bound k : Nat} (h : findPow2Below c bound = some k) :
    k < bound ∧ c = 2 ^ k := by
  induction bound with
  | zero => simp [findPow2Below] at h
  | succ b ih =>
    unfold findPow2Below at h
    cases hEq : Nat.beq c (Nat.shiftLeft 1 b) with
    | true =>
      rw [hEq] at h; simp at h
      subst k
      have hc : c = Nat.shiftLeft 1 b := Nat.eq_of_beq_eq_true hEq
      have hShift : Nat.shiftLeft 1 b = 2 ^ b := by simp [Nat.shiftLeft_eq]
      exact ⟨Nat.lt_succ_self b, by rw [hc, hShift]⟩
    | false =>
      rw [hEq] at h; simp at h
      have ⟨hlt, hpow⟩ := ih h
      exact ⟨Nat.lt_succ_of_lt hlt, hpow⟩

/-- Ordering key for canonicalizing commutative binary patterns. -/
def symPatRank : SymPat → Nat
  | .Lit c => c
  | .Var v => 1000000 + v
  | .Calc r _ => 2000000 + r.raw.toNat
  | .Op _ _ => 3000000

/-- Normalize one `(SymOp, SymPats)` node after its children are normalized:
    constant folding, strength-reduction `p * 2^k -> p << k`, masked identities, and commutativity. -/
def symNormOp (sop : SymOp) (args : SymPats) : SymPat :=
  match sop, args with
  | .Word b w, .cons (.Lit x) (.cons (.Lit y) .nil) =>
    match evalWrapBin b w (.ArithWrap b .U w) x y with
    | some z => .Lit z
    | none => .Op sop args
  | .Cmp rel sg w, .cons (.Lit x) (.cons (.Lit y) .nil) =>
    .Lit (if evalCmp rel sg w x y then 1 else 0)
  | .BitNot w, .cons (.Lit x) .nil =>
    .Lit (w.maxVal - (x % w.modulus))
  | .Word .Mul w, .cons p (.cons (.Lit c) .nil) =>
    if Nat.beq c 1 && patIsMaskedAt w p then p
    else
      match findPow2Below c w.bits with
      | some k =>
        if Nat.beq k 0 && patIsMaskedAt w p then p
        else .Op (.Word .Shl w) (.cons p (.cons (.Lit k) .nil))
      | none =>
        if natBlt (symPatRank (.Lit c)) (symPatRank p) then
          .Op (.Word .Mul w) (.cons (.Lit c) (.cons p .nil))
        else .Op (.Word .Mul w) (.cons p (.cons (.Lit c) .nil))
  | .Word .Mul w, .cons (.Lit c) (.cons p .nil) =>
    if Nat.beq c 1 && patIsMaskedAt w p then p
    else
      match findPow2Below c w.bits with
      | some k =>
        if Nat.beq k 0 && patIsMaskedAt w p then p
        else .Op (.Word .Shl w) (.cons p (.cons (.Lit k) .nil))
      | none =>
        if natBlt (symPatRank p) (symPatRank (.Lit c)) then
          .Op (.Word .Mul w) (.cons p (.cons (.Lit c) .nil))
        else .Op (.Word .Mul w) (.cons (.Lit c) (.cons p .nil))
  | .Word .Add w, .cons p (.cons (.Lit 0) .nil) =>
    if patIsMaskedAt w p then p
    else if natBlt (symPatRank (.Lit 0)) (symPatRank p) then
      .Op (.Word .Add w) (.cons (.Lit 0) (.cons p .nil))
    else .Op (.Word .Add w) (.cons p (.cons (.Lit 0) .nil))
  | .Word .Add w, .cons (.Lit 0) (.cons p .nil) =>
    if patIsMaskedAt w p then p
    else .Op (.Word .Add w) (.cons (.Lit 0) (.cons p .nil))
  | .Word .Sub w, .cons p (.cons (.Lit 0) .nil) =>
    if patIsMaskedAt w p then p else .Op (.Word .Sub w) (.cons p (.cons (.Lit 0) .nil))
  | .Word .Shl w, .cons p (.cons (.Lit 0) .nil) =>
    if patIsMaskedAt w p then p else .Op (.Word .Shl w) (.cons p (.cons (.Lit 0) .nil))
  | .Word b w, .cons p1 (.cons p2 .nil) =>
    if b.isComm && natBlt (symPatRank p2) (symPatRank p1) then
      .Op (.Word b w) (.cons p2 (.cons p1 .nil))
    else .Op (.Word b w) (.cons p1 (.cons p2 .nil))
  | _, _ => .Op sop args

mutual

def symNorm : SymPat → SymPat
  | .Var i => .Var i
  | .Lit c => .Lit c
  | .Calc ref vs => .Calc ref vs
  | .Op sop ps => symNormOp sop (symNormList ps)

def symNormList : SymPats → SymPats
  | .nil => .nil
  | .cons p ps => .cons (symNorm p) (symNormList ps)

end

private theorem evalWrapBin_comm (b : Bin) (w : W) (x y : Nat) (hComm : b.isComm = true) :
    evalWrapBin b w (.ArithWrap b .U w) x y = evalWrapBin b w (.ArithWrap b .U w) y x := by
  cases b <;> simp [Bin.isComm] at hComm
  · simp [evalWrapBin, Nat.add_comm]
  · simp [evalWrapBin, Nat.mul_comm]
  · simp [evalWrapBin, Nat.and_comm]
  · simp [evalWrapBin, Nat.or_comm]
  · simp [evalWrapBin, Nat.xor_comm]

private theorem pow2_pos : ∀ (n : Nat), 0 < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by rw [Nat.pow_succ]; have := pow2_pos n; omega

private theorem pow2_lt_pow2 : ∀ {a b : Nat}, a < b → 2 ^ a < 2 ^ b
  | _, 0, h => nomatch h
  | a, b + 1, h => by
    have hStep : 2 ^ b < 2 ^ (b + 1) := by rw [Nat.pow_succ]; have := pow2_pos b; omega
    by_cases hab : a = b
    · subst hab; exact hStep
    · exact Nat.lt_trans (pow2_lt_pow2 (by omega)) hStep

private theorem evalWrapBin_mul_pow2_eq_shl (w : W) (x k : Nat) (hk : k < w.bits) :
    evalWrapBin .Mul w (.ArithWrap .Mul .U w) x (2 ^ k) =
      evalWrapBin .Shl w (.ArithWrap .Shl .U w) x k := by
  simp only [evalWrapBin]
  have hPowLt : 2 ^ k < w.modulus := by
    rw [W.modulus_eq_pow]
    exact pow2_lt_pow2 hk
  have hModPow : (2 ^ k) % w.modulus = 2 ^ k := Nat.mod_eq_of_lt hPowLt
  have hModK : k % w.bits = k := Nat.mod_eq_of_lt hk
  have hShift : Nat.shiftLeft (x % w.modulus) k = (x % w.modulus) * (2 ^ k) := by
    change (x % w.modulus) <<< k = (x % w.modulus) * (2 ^ k)
    exact Nat.shiftLeft_eq (x % w.modulus) k
  rw [hModPow, hModK, hShift]

private theorem symNormOp_mul_lit_right (E : SymEnv) (env : Radix Nat) (w : W) (p : SymPat) (c : Nat) :
    sym_eval E
      (if Nat.beq c 1 && patIsMaskedAt w p then p
       else match findPow2Below c w.bits with
       | some k =>
         if Nat.beq k 0 && patIsMaskedAt w p then p
         else .Op (.Word .Shl w) (.cons p (.cons (.Lit k) .nil))
       | none =>
         if natBlt (symPatRank (.Lit c)) (symPatRank p) then
           .Op (.Word .Mul w) (.cons (.Lit c) (.cons p .nil))
         else .Op (.Word .Mul w) (.cons p (.cons (.Lit c) .nil))) env =
    sym_eval E (.Op (.Word .Mul w) (.cons p (.cons (.Lit c) .nil))) env := by
  have hMulOne : patIsMaskedAt w p = true →
      sym_eval E p env = sym_eval E (.Op (.Word .Mul w) (.cons p (.cons (.Lit 1) .nil))) env := by
    intro hM
    cases hp : sym_eval E p env with
    | none => simp [sym_eval, sym_eval_list, hp]
    | some v =>
      have hv : v < w.modulus := patIsMaskedAt_lt hM hp
      have h1 : 1 < w.modulus := by cases w <;> decide
      simp [sym_eval, sym_eval_list, hp, symEvalOp, evalWrapBin, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt h1]
  cases h1 : (Nat.beq c 1 && patIsMaskedAt w p)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hPow : findPow2Below c w.bits with
    | none =>
      dsimp only
      split
      · simp only [sym_eval, sym_eval_list]
        cases sym_eval E p env <;> simp [symEvalOp, evalWrapBin, Nat.mul_comm]
      · rfl
    | some k =>
      dsimp only
      rcases findPow2Below_spec hPow with ⟨hk, rfl⟩
      cases h0 : (Nat.beq k 0 && patIsMaskedAt w p)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [sym_eval, sym_eval_list]
        cases sym_eval E p env <;> simp [symEvalOp]
        exact (evalWrapBin_mul_pow2_eq_shl w _ k hk).symm
      · simp only [↓reduceIte]
        simp [Bool.and_eq_true] at h0
        rw [h0.1]; simp [Nat.pow_zero]
        exact hMulOne h0.2
  · simp only [↓reduceIte]
    simp [Bool.and_eq_true] at h1
    rw [h1.1]
    exact hMulOne h1.2

private theorem symNormOp_mul_lit_left (E : SymEnv) (env : Radix Nat) (w : W) (c : Nat) (p : SymPat) :
    sym_eval E
      (if Nat.beq c 1 && patIsMaskedAt w p then p
       else match findPow2Below c w.bits with
       | some k =>
         if Nat.beq k 0 && patIsMaskedAt w p then p
         else .Op (.Word .Shl w) (.cons p (.cons (.Lit k) .nil))
       | none =>
         if natBlt (symPatRank p) (symPatRank (.Lit c)) then
           .Op (.Word .Mul w) (.cons p (.cons (.Lit c) .nil))
         else .Op (.Word .Mul w) (.cons (.Lit c) (.cons p .nil))) env =
    sym_eval E (.Op (.Word .Mul w) (.cons (.Lit c) (.cons p .nil))) env := by
  have hFlip : sym_eval E (.Op (.Word .Mul w) (.cons p (.cons (.Lit c) .nil))) env =
      sym_eval E (.Op (.Word .Mul w) (.cons (.Lit c) (.cons p .nil))) env := by
    simp only [sym_eval, sym_eval_list]
    cases sym_eval E p env <;> simp [symEvalOp, evalWrapBin, Nat.mul_comm]
  have hMulOne : patIsMaskedAt w p = true →
      sym_eval E p env = sym_eval E (.Op (.Word .Mul w) (.cons p (.cons (.Lit 1) .nil))) env := by
    intro hM
    cases hp : sym_eval E p env with
    | none => simp [sym_eval, sym_eval_list, hp]
    | some v =>
      have hv : v < w.modulus := patIsMaskedAt_lt hM hp
      have h1 : 1 < w.modulus := by cases w <;> decide
      simp [sym_eval, sym_eval_list, hp, symEvalOp, evalWrapBin, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt h1]
  cases h1 : (Nat.beq c 1 && patIsMaskedAt w p)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hPow : findPow2Below c w.bits with
    | none =>
      dsimp only
      split
      · exact hFlip
      · rfl
    | some k =>
      dsimp only
      rcases findPow2Below_spec hPow with ⟨hk, rfl⟩
      cases h0 : (Nat.beq k 0 && patIsMaskedAt w p)
      · simp only [Bool.false_eq_true, ↓reduceIte, ← hFlip]
        simp only [sym_eval, sym_eval_list]
        cases sym_eval E p env <;> simp [symEvalOp]
        exact (evalWrapBin_mul_pow2_eq_shl w _ k hk).symm
      · simp only [↓reduceIte, ← hFlip]
        simp [Bool.and_eq_true] at h0
        rw [h0.1]; simp [Nat.pow_zero]
        exact hMulOne h0.2
  · simp only [↓reduceIte, ← hFlip]
    simp [Bool.and_eq_true] at h1
    rw [h1.1]
    exact hMulOne h1.2

private theorem symNormOp_sound (E : SymEnv) (sop : SymOp) (args : SymPats) (env : Radix Nat) :
    sym_eval E (symNormOp sop args) env = sym_eval E (.Op sop args) env := by
  have hCommPair : ∀ (b : Bin) (w : W) (p1 p2 : SymPat),
      b.isComm = true →
      sym_eval E (.Op (.Word b w) (.cons p2 (.cons p1 .nil))) env =
        sym_eval E (.Op (.Word b w) (.cons p1 (.cons p2 .nil))) env := by
    intro b w p1 p2 hC
    simp only [sym_eval, sym_eval_list]
    cases sym_eval E p1 env <;> cases sym_eval E p2 env <;> simp [symEvalOp]
    exact evalWrapBin_comm b w _ _ hC
  have hAddZero : ∀ (w : W) (p : SymPat),
      patIsMaskedAt w p = true →
      sym_eval E p env = sym_eval E (.Op (.Word .Add w) (.cons p (.cons (.Lit 0) .nil))) env := by
    intro w p hM
    cases hp : sym_eval E p env with
    | none => simp [sym_eval, sym_eval_list, hp]
    | some v =>
      have hv : v < w.modulus := patIsMaskedAt_lt hM hp
      simp [sym_eval, sym_eval_list, hp, symEvalOp, evalWrapBin, Nat.mod_eq_of_lt hv]
  have hSubZero : ∀ (w : W) (p : SymPat),
      patIsMaskedAt w p = true →
      sym_eval E p env = sym_eval E (.Op (.Word .Sub w) (.cons p (.cons (.Lit 0) .nil))) env := by
    intro w p hM
    cases hp : sym_eval E p env with
    | none => simp [sym_eval, sym_eval_list, hp]
    | some v =>
      have hv : v < w.modulus := patIsMaskedAt_lt hM hp
      simp [sym_eval, sym_eval_list, hp, symEvalOp, evalWrapBin, Nat.mod_eq_of_lt hv]
  have hShlZero : ∀ (w : W) (p : SymPat),
      patIsMaskedAt w p = true →
      sym_eval E p env = sym_eval E (.Op (.Word .Shl w) (.cons p (.cons (.Lit 0) .nil))) env := by
    intro w p hM
    cases hp : sym_eval E p env with
    | none => simp [sym_eval, sym_eval_list, hp]
    | some v =>
      have hv : v < w.modulus := patIsMaskedAt_lt hM hp
      simp [sym_eval, sym_eval_list, hp, symEvalOp, evalWrapBin, Nat.mod_eq_of_lt hv]
  unfold symNormOp
  split
  · split
    · next hEv => simp [sym_eval, sym_eval_list, symEvalOp, hEv]
    · rfl
  · simp [sym_eval, sym_eval_list, symEvalOp]
  · simp [sym_eval, sym_eval_list, symEvalOp]
  · exact symNormOp_mul_lit_right E env _ _ _
  · exact symNormOp_mul_lit_left E env _ _ _
  · split
    · next hM => exact hAddZero _ _ hM
    · split
      · exact hCommPair .Add _ _ (.Lit 0) rfl
      · rfl
  · split
    · next hM => rw [hAddZero _ _ hM]; exact hCommPair .Add _ (.Lit 0) _ rfl
    · rfl
  · split
    · next hM => exact hSubZero _ _ hM
    · rfl
  · split
    · next hM => exact hShlZero _ _ hM
    · rfl
  · split
    · next hCond =>
      simp [Bool.and_eq_true] at hCond
      exact hCommPair _ _ _ _ hCond.1
    · rfl
  · rfl

mutual

theorem symNorm_sound (E : SymEnv) (env : Radix Nat) :
    ∀ (p : SymPat), sym_eval E (symNorm p) env = sym_eval E p env
  | .Var _ => rfl
  | .Lit _ => rfl
  | .Calc _ _ => rfl
  | .Op sop ps => by
    simp only [symNorm]
    rw [symNormOp_sound]
    simp only [sym_eval, symNormList_sound E env ps]

theorem symNormList_sound (E : SymEnv) (env : Radix Nat) :
    ∀ (ps : SymPats), sym_eval_list E (symNormList ps) env = sym_eval_list E ps env
  | .nil => rfl
  | .cons p ps => by
    simp only [symNormList, sym_eval_list, symNorm_sound E env p, symNormList_sound E env ps]

end

/-- **`rule_check`**:
    Reflective rule decision procedure checking side-free equality after `symNorm` normalization. -/
def rule_check (r : Rule) : Bool :=
  r.side.isNone && SymPat.beq (symNorm r.lhs) (symNorm r.rhs)

/-- **`rule_check_sound`**:
    Every rule accepted by `rule_check` is semantically valid (`rule_valid E r`) for every `SymEnv`. -/
theorem rule_check_sound (E : SymEnv) (r : Rule) (h : rule_check r = true) :
    rule_valid E r := by
  unfold rule_check at h
  simp only [Bool.and_eq_true] at h
  have hEq : symNorm r.lhs = symNorm r.rhs := SymPat.eq_of_beq h.2
  intro env _
  rw [← symNorm_sound E env r.lhs, hEq, symNorm_sound E env r.rhs]

/-! ## 3. `no_trap`, `ReachesFrom`, `Fact`, `Cites`, `cites_hold`, and `Checker` -/

/-- **`no_trap`**:
    From any requirement-safe initial configuration `(a, s)` of `nt.fun` in `p`,
    no run at any fuel ends in `.Trapped { kind, «fun» := nt.«fun», site := nt.site }`. -/
def no_trap {A : Dialect} [DialectReq A] (p : Prog A) (nt : NoTrap) : Prop :=
  ∀ (a : List A.Val) (s : A.St) (m : Nat) (kind : TrapKind),
    safe_req p nt.«fun» a s →
    run_fun p m nt.«fun» a s ≠ some (.Trapped { kind := kind, «fun» := nt.«fun», site := nt.site })

/-- Execution-prefix forwarding invariant from root entry `(fid, a0, s0)` to `tag`:
    every finished outcome produced from `tag` is produced by `run_fun p M fid a0 s0` at some `M`. -/
def ReachesFrom {D : Dialect} (p : Prog D) (fid : FunId) (a0 : List D.Val) (s0 : D.St)
    (tag : RunTag D) : Prop :=
  ∀ (m : Nat) (out : Out D),
    runCore p m tag = some out →
    ∃ M : Nat, run_fun p M fid a0 s0 = some out

theorem ReachesFrom.refl {D : Dialect} (p : Prog D) (fid : FunId) (a0 : List D.Val) (s0 : D.St) :
    ReachesFrom p fid a0 s0 (.fun_ fid a0 s0) :=
  fun m _ h => ⟨m, h⟩

theorem ReachesFrom.step_fun {D : Dialect}
    {p : Prog D} {fid : FunId} {a0 : List D.Val} {s0 : D.St} {fd : Fun D}
    (hGetF : p.funs.get fid = some fd)
    (hArity : Nat.beq a0.length fd.arity = true)
    (hReach : ReachesFrom p fid a0 s0 (.fun_ fid a0 s0)) :
    ReachesFrom p fid a0 s0 (.block fid fd.entry a0 s0) := by
  intro m out hBlk
  cases m with
  | zero => nomatch hBlk
  | succ m' =>
    have hFun : run_fun p (m' + 1) fid a0 s0 = some out := by
      simp only [run_fun_succ, hGetF, hArity]
      exact hBlk
    exact hReach (m' + 1) out hFun

theorem ReachesFrom.step_block {D : Dialect}
    {p : Prog D} {fid : FunId} {a0 : List D.Val} {s0 : D.St}
    {fd : Fun D} {b : Nat} {blk : Block D} {ps : List D.Val} {s : D.St}
    (hGetF : p.funs.get fid = some fd)
    (hGetB : fd.blocks.getNat b = some blk)
    (hParams : Nat.beq ps.length blk.params.length = true)
    (hReach : ReachesFrom p fid a0 s0 (.block fid b ps s)) :
    let d := Radix.depthFor (ps.length + countBlockRes blk.body)
    ReachesFrom p fid a0 s0 (.insts fid fd b blk 0 ps.length 0 d (Radix.ofListDepth d ps) blk.body s) := by
  dsimp only
  intro m out hInsts
  cases m with
  | zero => nomatch hInsts
  | succ m' =>
    have hBlk : run_block p (m' + 1) fid b ps s = some out := by
      simp only [run_block_succ, hGetF, hGetB, hParams]
      exact hInsts
    exact hReach (m' + 1) out hBlk

theorem ReachesFrom.step_op {D : Dialect}
    {p : Prog D} {fid : FunId} {a0 : List D.Val} {s0 : D.St}
    {fd : Fun D} {b : Nat} {blk : Block D}
    {atIdx np nr d : Nat} {env : Radix D.Val}
    {o : D.Op} {argOpnds : List (Opnd D)} {resTys : List D.Ty}
    {rest : List (Inst D × List D.Ty)} {s s' : D.St}
    {argVals resVals : List D.Val}
    (hEv : evalOpnds np nr env argOpnds = some argVals)
    (hOp : D.op o argVals s = .Next resVals s')
    (hLen : Nat.beq resVals.length resTys.length = true)
    (hReach : ReachesFrom p fid a0 s0
      (.insts fid fd b blk atIdx np nr d env ((.Op o argOpnds, resTys) :: rest) s)) :
    ReachesFrom p fid a0 s0
      (.insts fid fd b blk (atIdx + 1) np (nr + resVals.length) d
        (bindResults d (np + nr) resVals env) rest s') := by
  intro m out hNext
  cases m with
  | zero => nomatch hNext
  | succ m' =>
    have hCur : run_insts p (m' + 1) fid fd b blk atIdx np nr d env ((.Op o argOpnds, resTys) :: rest) s = some out := by
      simp only [run_insts_cons_op, hEv, hOp, hLen]
      exact hNext
    exact hReach (m' + 1) out hCur

theorem ReachesFrom.step_call_direct {D : Dialect}
    {p : Prog D} {fid : FunId} {a0 : List D.Val} {s0 : D.St}
    {fd : Fun D} {b : Nat} {blk : Block D}
    {atIdx np nr d : Nat} {env : Radix D.Val}
    {g : FunId} {argOpnds : List (Opnd D)} {resTys : List D.Ty}
    {rest : List (Inst D × List D.Ty)} {s s' : D.St}
    {argVals resVals : List D.Val} {mCallee : Nat}
    (hEv : evalOpnds np nr env argOpnds = some argVals)
    (hCall : run_fun p mCallee g argVals s = some (.Ret resVals s'))
    (hLen : Nat.beq resVals.length resTys.length = true)
    (hReach : ReachesFrom p fid a0 s0
      (.insts fid fd b blk atIdx np nr d env ((.Call (.Direct g) argOpnds, resTys) :: rest) s)) :
    ReachesFrom p fid a0 s0
      (.insts fid fd b blk (atIdx + 1) np (nr + resVals.length) d
        (bindResults d (np + nr) resVals env) rest s') := by
  intro m out hNext
  have hCallBig : run_fun p (mCallee + m) g argVals s = some (.Ret resVals s') :=
    run_mono p (Nat.le_add_right mCallee m) g argVals s hCall
  have hNextBig : run_insts p (mCallee + m + 1) fid fd b blk (atIdx + 1) np (nr + resVals.length) d
      (bindResults d (np + nr) resVals env) rest s' = some out :=
    run_insts_mono p (by omega) fid fd b blk _ np _ d _ rest s' hNext
  have hCur : run_insts p (mCallee + m + 1) fid fd b blk atIdx np nr d env
      ((.Call (.Direct g) argOpnds, resTys) :: rest) s = some out := by
    simp only [run_insts_cons_call_direct, hEv, hCallBig, hLen]
    exact hNextBig
  exact hReach (mCallee + m + 1) out hCur

theorem ReachesFrom.step_call_extern {D : Dialect}
    {p : Prog D} {fid : FunId} {a0 : List D.Val} {s0 : D.St}
    {fd : Fun D} {b : Nat} {blk : Block D}
    {atIdx np nr d : Nat} {env : Radix D.Val}
    {eid : ExternId} {sig : ExternSig} {argOpnds : List (Opnd D)} {resTys : List D.Ty}
    {rest : List (Inst D × List D.Ty)} {s s' : D.St}
    {argVals resVals : List D.Val}
    (hEv : evalOpnds np nr env argOpnds = some argVals)
    (hExt : p.externs.get eid = some sig)
    (hAr : Nat.beq argVals.length sig.arity = true)
    (hStep : D.extCall eid argVals s = .Next resVals s')
    (hLen : Nat.beq resVals.length resTys.length = true)
    (hReach : ReachesFrom p fid a0 s0
      (.insts fid fd b blk atIdx np nr d env ((.Call (.Extern eid) argOpnds, resTys) :: rest) s)) :
    ReachesFrom p fid a0 s0
      (.insts fid fd b blk (atIdx + 1) np (nr + resVals.length) d
        (bindResults d (np + nr) resVals env) rest s') := by
  intro m out hNext
  cases m with
  | zero => nomatch hNext
  | succ m' =>
    have hCur : run_insts p (m' + 1) fid fd b blk atIdx np nr d env
        ((.Call (.Extern eid) argOpnds, resTys) :: rest) s = some out := by
      simp only [run_insts_cons_call_extern, hEv, hExt, hAr, hStep, hLen]
      exact hNext
    exact hReach (m' + 1) out hCur

theorem ReachesFrom.step_call_ind {D : Dialect}
    {p : Prog D} {fid : FunId} {a0 : List D.Val} {s0 : D.St}
    {fd : Fun D} {b : Nat} {blk : Block D}
    {atIdx np nr d : Nat} {env : Radix D.Val}
    {fnOpnd : Opnd D} {argOpnds : List (Opnd D)} {resTys : List D.Ty}
    {rest : List (Inst D × List D.Ty)} {s s' : D.St}
    {fnVal : D.Val} {g : FunId} {argVals resVals : List D.Val} {mCallee : Nat}
    (hEvFn : evalOpnd np nr env fnOpnd = some fnVal)
    (hEvArgs : evalOpnds np nr env argOpnds = some argVals)
    (hTgt : D.fnTarget fnVal = some g)
    (hCall : run_fun p mCallee g argVals s = some (.Ret resVals s'))
    (hLen : Nat.beq resVals.length resTys.length = true)
    (hReach : ReachesFrom p fid a0 s0
      (.insts fid fd b blk atIdx np nr d env ((.CallInd fnOpnd argOpnds, resTys) :: rest) s)) :
    ReachesFrom p fid a0 s0
      (.insts fid fd b blk (atIdx + 1) np (nr + resVals.length) d
        (bindResults d (np + nr) resVals env) rest s') := by
  intro m out hNext
  have hCallBig : run_fun p (mCallee + m) g argVals s = some (.Ret resVals s') :=
    run_mono p (Nat.le_add_right mCallee m) g argVals s hCall
  have hNextBig : run_insts p (mCallee + m + 1) fid fd b blk (atIdx + 1) np (nr + resVals.length) d
      (bindResults d (np + nr) resVals env) rest s' = some out :=
    run_insts_mono p (by omega) fid fd b blk _ np _ d _ rest s' hNext
  have hCur : run_insts p (mCallee + m + 1) fid fd b blk atIdx np nr d env
      ((.CallInd fnOpnd argOpnds, resTys) :: rest) s = some out := by
    simp only [run_insts_cons_call_ind, hEvFn, hEvArgs, hTgt, hCallBig, hLen]
    exact hNextBig
  exact hReach (mCallee + m + 1) out hCur

/-- Refute `.Trap kind` at a reachable source `.Op` using a cited `no_trap` fact. -/
theorem ReachesFrom.no_trap_at_op {A : Dialect} [DialectReq A]
    {p : Prog A} {fid : FunId} {a0 : List A.Val} {s0 : A.St}
    {fa : Fun A} {bSrc : Nat} {blkA : Block A}
    {atIdx np nr d : Nat} {envA : Radix A.Val}
    {oA : A.Op} {argOpndsA : List (Opnd A)} {resTysA : List A.Ty}
    {restA : List (Inst A × List A.Ty)} {s : A.St}
    {argValsA : List A.Val} {siteId : Nat} {kind : TrapKind}
    (hSafe0 : safe_req p fid a0 s0)
    (hReach : ReachesFrom p fid a0 s0
      (.insts fid fa bSrc blkA atIdx np nr d envA ((.Op oA argOpndsA, resTysA) :: restA) s))
    (hEv : evalOpnds np nr envA argOpndsA = some argValsA)
    (hSite : findSite fa.sites { blk := bSrc, «at» := atIdx } = some siteId)
    (hNoTrap : no_trap p { «fun» := fid, site := siteId }) :
    A.op oA argValsA s ≠ .Trap kind := by
  intro hTrap
  have hRun1 : run_insts p 1 fid fa bSrc blkA atIdx np nr d envA
      ((.Op oA argOpndsA, resTysA) :: restA) s =
      some (.Trapped { kind := kind, «fun» := fid, site := siteId }) := by
    simp only [run_insts_cons_op, hEv, hTrap, hSite]
  rcases hReach 1 _ hRun1 with ⟨M, hRunM⟩
  exact hNoTrap a0 s0 M kind hSafe0 hRunM

/-- **`Fact`**:
    Extensible trait of source-program facts a checker may cite (`NoTrap` is the first instance). -/
class Fact (A : Dialect) (F : Type) : Type where
  holds : Prog A → FunId → F → Prop

instance instFactNoTrap (A : Dialect) [DialectReq A] : Fact A NoTrap where
  holds := fun p _ nt => no_trap p nt

instance instFactUse (A : Dialect) [DialectReq A] : Fact A FactUse where
  holds := fun p fid fu => no_trap p { «fun» := fid, site := fu.site }

/-- **`Cites`**:
    The facts and rewrite rules a simulation witness relies on. -/
structure Cites : Type where
  facts : List FactUse
  rules : List Rule

/-- Program-scoped citation validity (`no_trap p { fid, fu.site }` for each fact, `rule_valid E r` for each rule). -/
def cites_hold_prog {A : Dialect} [DialectReq A]
    (E : SymEnv) (p : Prog A) (fid : FunId) (c : Cites) : Prop :=
  (∀ fu, fu ∈ c.facts → Fact.holds (A := A) p fid fu) ∧
  (∀ r, r ∈ c.rules → rule_valid E r)

/-- **`cites_hold`**:
    Per-function citation validity over `fa: Fun A`. -/
def cites_hold {A : Dialect} [DialectReq A]
    (E : SymEnv) (fa : Fun A) (c : Cites) : Prop :=
  (∀ (p : Prog A) (fid : FunId), p.funs.get fid = some fa →
    ∀ fu, fu ∈ c.facts → Fact.holds (A := A) p fid fu) ∧
  (∀ r, r ∈ c.rules → rule_valid E r)

theorem cites_hold.to_prog {A : Dialect} [DialectReq A]
    {E : SymEnv} {fa : Fun A} {c : Cites} {p : Prog A} {fid : FunId}
    (hCites : cites_hold E fa c) (hGet : p.funs.get fid = some fa) :
    cites_hold_prog E p fid c :=
  ⟨hCites.1 p fid hGet, hCites.2⟩

/-- **`Checker`**:
    Uniform per-function certificate checker interface meeting `pcb` at `iface_rel`. -/
structure Checker (A B : Dialect) [bA : DialectBoundary A] [bB : DialectBoundary B] : Type 1 where
  W         : Type
  symEnv    : SymEnv
  check_fun : Fun A → Fun B → MachIface → W → Tree FunId MachIface → Bool
  cites     : W → Cites
  sound_fun :
    ∀ (fa : Fun A) (fb : Fun B) (fi : MachIface) (w : W)
      (callees : Tree FunId MachIface) (n : Nat),
      bA.specMatchesIface fa fi →
      bB.specMatchesIface fb fi →
      check_fun fa fb fi w callees = true →
      cites_hold (A := A) symEnv fa (cites w) →
      fun_refines_upto fa fb callees (iface_rel (A := A) (B := B) fi) n

/-- Package a passing `Checker` run directly into a `FunCert A B` for `refines_link`. -/
def Checker.toFunCert {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (chk : Checker A B) (fa : Fun A) (fb : Fun B) (fi : MachIface) (w : chk.W)
    (callees : Tree FunId MachIface)
    (hMatchA : bA.specMatchesIface fa fi)
    (hMatchB : bB.specMatchesIface fb fi)
    (hCheck : chk.check_fun fa fb fi w callees = true)
    (hCites : cites_hold (A := A) chk.symEnv fa (chk.cites w)) :
    FunCert A B where
  fa          := fa
  fb          := fb
  iface       := fi
  callees     := callees
  src_matches := hMatchA
  tgt_matches := hMatchB
  sound       := fun n => chk.sound_fun fa fb fi w callees n hMatchA hMatchB hCheck hCites

/-! ## 4. `ScalarSort`, `Interior`, and `SymCorr A B` -/

/-- Argument sorts and output sort of a scalar `SymOp` in a `Rule` (pure computational data). -/
def symOpSortsData (E : SymEnvData) : SymOp → Option (List ScalarSort × ScalarSort)
  | .Word b w =>
    match b with
    | .Shl | .Shr => some ([.word w, .anyWord], .word w)
    | _ => some ([.word w, .word w], .word w)
  | .WordSg b _ w =>
    match b with
    | .Shl | .Shr => some ([.word w, .anyWord], .word w)
    | _ => some ([.word w, .word w], .word w)
  | .Cmp _ _ w => some ([.word w, .word w], .bool)
  | .Conv _ wFrom wTo =>
    if Nat.ble wFrom.bits wTo.bits then some ([.word wFrom], .word wTo) else none
  | .Trunc wFrom wTo =>
    if Nat.ble wTo.bits wFrom.bits then some ([.word wFrom], .word wTo) else none
  | .Narrow _ wFrom _ wTo => some ([.word wFrom], .word wTo)
  | .BitNot w => some ([.word w], .word w)
  | .BoolNot => some ([.bool], .bool)
  | .Ext k =>
    match E.extSorts k with
    | some (argSorts, outSort) => if outSort.isConcrete then some (argSorts, outSort) else none
    | none => none
  | _ => none

/-- Argument sorts and output sort of a scalar `SymOp` in a `Rule` (including `#[ext_op]` via `E.extSorts`). -/
abbrev symOpSorts (E : SymEnv) (sop : SymOp) : Option (List ScalarSort × ScalarSort) :=
  symOpSortsData E.toData sop

theorem symOpSorts_out_concrete {E : SymEnv} {sop : SymOp}
    {argSorts : List ScalarSort} {outSort : ScalarSort}
    (h : symOpSorts E sop = some (argSorts, outSort)) :
    outSort.isConcrete = true := by
  cases sop with
  | Word b w => simp only [symOpSorts, symOpSortsData] at h; cases b <;> simp at h <;> rcases h with ⟨_, rfl⟩ <;> rfl
  | WordSg b sg w => simp only [symOpSorts, symOpSortsData] at h; cases b <;> simp at h <;> rcases h with ⟨_, rfl⟩ <;> rfl
  | Cmp _ _ _ | Narrow _ _ _ _ | BitNot _ | BoolNot =>
    simp [symOpSorts, symOpSortsData] at h; rcases h with ⟨_, rfl⟩; rfl
  | Conv _ _ _ | Trunc _ _ =>
    simp only [symOpSorts, symOpSortsData] at h; split at h <;> simp at h; rcases h with ⟨_, rfl⟩; rfl
  | Ext k =>
    simp only [symOpSorts, symOpSortsData, SymEnv.toData] at h
    cases hExt : E.extSorts k with
    | none => rw [hExt] at h; contradiction
    | some pair =>
      rcases pair with ⟨ins, out⟩
      rw [hExt] at h; dsimp only at h
      cases hC : out.isConcrete with
      | false => rw [hC] at h; simp at h
      | true => rw [hC] at h; simp at h; rcases h with ⟨_, rfl⟩; exact hC
  | _ => simp [symOpSorts, symOpSortsData] at h

@[inline] def litFitsSort : ScalarSort → Nat → Bool
  | .word w, n => natBlt n w.modulus
  | .anyWord, n => natBlt n W.W64.modulus
  | .bool, n => Nat.ble n 1

/-- Ternary pointwise relation relating `(sorts, vals, rawNats)` for `sym_a_sound` / `sym_b_sound`. -/
def ListRel3 {α β γ : Type} (R : α → β → γ → Prop) : List α → List β → List γ → Prop
  | [], [], [] => True
  | a :: as_, b :: bs, c :: cs => R a b c ∧ ListRel3 R as_ bs cs
  | _, _, _ => False

/-- Classification of source operations for pure DAG advancement vs barrier synchronization. -/
inductive SrcOpKind : Type where
  | pureTotal   : SrcOpKind   -- 1-result, never traps, never exhausts, preserves `A.St`
  | pureMayTrap : SrcOpKind   -- 1-result, preserves `A.St` on `.Next`, never exhausts, may `.Trap`
  | sync        : SrcOpKind   -- barrier op (multi-result, state-changing, or uncited trapping)
  deriving DecidableEq, Repr

/-- **`Interior A B`**:
    Interior value and two-state representation invariant maintained between boundaries. -/
structure Interior (A B : Dialect) [bA : DialectBoundary A] [bB : DialectBoundary B] : Type where
  valRel : A.Val → B.Val → B.St → Prop
  stRel  : MachIface → FunId → List A.Val → A.St → List B.Val → B.St → A.St → B.St → Prop
  entry_sound :
    ∀ (fi : MachIface) (fid : FunId) (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St),
      (iface_rel (A := A) (B := B) fi).init fid a0 s0 b0 t0 →
      stRel fi fid a0 s0 b0 t0 s0 t0 ∧
      ListRel2 (fun vA vB => valRel vA vB t0) a0 b0
  return_sound :
    ∀ (fi : MachIface) (fid : FunId) (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
      (rA : List A.Val) (s : A.St) (rB : List B.Val) (t : B.St),
      rA.length = fi.retArity →
      rB.length = fi.retArity →
      stRel fi fid a0 s0 b0 t0 s t →
      ListRel2 (fun vA vB => valRel vA vB t) rA rB →
      (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 (.Ret rA s) (.Ret rB t)
  call_init_sound :
    ∀ (fi gi : MachIface) (fid g : FunId) (ga : Fun A)
      (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
      (argsA : List A.Val) (s : A.St) (argsB : List B.Val) (t : B.St),
      bA.specMatchesIface ga gi →
      bA.req ga.spec argsA s →
      argsA.length = ga.arity →
      argsB.length = ga.arity →
      stRel fi fid a0 s0 b0 t0 s t →
      ListRel2 (fun vA vB => valRel vA vB t) argsA argsB →
      (iface_rel (A := A) (B := B) gi).init g argsA s argsB t
  call_ret_sound :
    ∀ (fi gi : MachIface) (fid g : FunId)
      (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
      (argsA : List A.Val) (s : A.St) (argsB : List B.Val) (t : B.St)
      (resA : List A.Val) (s' : A.St) (resB : List B.Val) (t' : B.St),
      stRel fi fid a0 s0 b0 t0 s t →
      (iface_rel (A := A) (B := B) gi).out g argsA s argsB t (.Ret resA s') (.Ret resB t') →
      stRel fi fid a0 s0 b0 t0 s' t' ∧
      ListRel2 (fun vA vB => valRel vA vB t') resA resB ∧
      (∀ v1 v2, valRel v1 v2 t → valRel v1 v2 t')
  tailcall_ret_sound :
    ∀ (fi gi : MachIface) (fid g : FunId)
      (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
      (argsA : List A.Val) (s : A.St) (argsB : List B.Val) (t : B.St)
      (oA : Out A) (oB : Out B),
      gi.retArity = fi.retArity →
      stRel fi fid a0 s0 b0 t0 s t →
      (iface_rel (A := A) (B := B) gi).out g argsA s argsB t oA oB →
      (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB
  extCall_sound :
    ∀ (fi : MachIface) (fid : FunId) (eid : ExternId)
      (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
      (argsA : List A.Val) (s : A.St) (argsB : List B.Val) (t : B.St),
      A.extCall eid argsA s ≠ .Stuck →
      stRel fi fid a0 s0 b0 t0 s t →
      ListRel2 (fun vA vB => valRel vA vB t) argsA argsB →
      (∃ resA s' resB t',
        A.extCall eid argsA s = .Next resA s' ∧
        B.extCall eid argsB t = .Next resB t' ∧
        resA.length = resB.length ∧
        stRel fi fid a0 s0 b0 t0 s' t' ∧
        ListRel2 (fun vA vB => valRel vA vB t') resA resB ∧
        (∀ v1 v2, valRel v1 v2 t → valRel v1 v2 t')) ∨
      (∃ kind, A.extCall eid argsA s = .Trap kind ∧ B.extCall eid argsB t = .Trap kind) ∨
      (A.extCall eid argsA s = .Exhausted ∧ B.extCall eid argsB t = .Exhausted)
  test_sound :
    ∀ (vA : A.Val) (vB : B.Val) (t : B.St) (b : Bool),
      valRel vA vB t → A.test vA = some b → B.test vB = some b
  key_sound :
    ∀ (vA : A.Val) (vB : B.Val) (t : B.St) (k : Nat),
      valRel vA vB t → A.key vA = some k → B.key vB = some k
  fnTarget_sound :
    ∀ (vA : A.Val) (vB : B.Val) (t : B.St) (g : FunId),
      valRel vA vB t → A.fnTarget vA = some g → B.fnTarget vB = some g

/-- Bundled statement of `SymCorr.repr_sound` covering pure DAG ops, synchronized ops, and literals. -/
structure ReprLaw {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (inv : SimWitness → Interior A B)
    (opKindA : A.Op → SrcOpKind)
    (checkPureOpPair : A.Op → B.Op → Bool)
    (checkSyncOpPair : A.Op → B.Op → Bool)
    (litEq : A.Val → B.Val → Bool)
    (w : SimWitness) : Prop where
  pure_src_step :
    ∀ (oA : A.Op) (argsA : List A.Val) (s : A.St),
      (opKindA oA = .pureTotal ∨ opKindA oA = .pureMayTrap) →
      A.op oA argsA s ≠ .Stuck →
      (opKindA oA = .pureTotal → ∀ kind, A.op oA argsA s ≠ .Trap kind) ∧
      (∀ resA s', A.op oA argsA s = .Next resA s' → s' = s) ∧
      A.op oA argsA s ≠ .Exhausted
  pure_pair_sound :
    ∀ (oA : A.Op) (oB : B.Op) (argsA : List A.Val) (argsB : List B.Val)
      (vA : A.Val) (s : A.St) (t : B.St),
      checkPureOpPair oA oB = true →
      ListRel2 (fun xA xB => (inv w).valRel xA xB t) argsA argsB →
      A.op oA argsA s = .Next [vA] s →
      ∃ vB : B.Val,
        B.op oB argsB t = .Next [vB] t ∧
        (inv w).valRel vA vB t
  sync_pair_sound :
    ∀ (fi : MachIface) (fid : FunId) (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
      (oA : A.Op) (oB : B.Op) (argsA : List A.Val) (argsB : List B.Val)
      (s : A.St) (t : B.St),
      checkSyncOpPair oA oB = true →
      (inv w).stRel fi fid a0 s0 b0 t0 s t →
      ListRel2 (fun xA xB => (inv w).valRel xA xB t) argsA argsB →
      A.op oA argsA s ≠ .Stuck →
      (∃ resA s' resB t',
        A.op oA argsA s = .Next resA s' ∧
        B.op oB argsB t = .Next resB t' ∧
        resA.length = resB.length ∧
        (inv w).stRel fi fid a0 s0 b0 t0 s' t' ∧
        ListRel2 (fun xA xB => (inv w).valRel xA xB t') resA resB ∧
        (∀ v1 v2, (inv w).valRel v1 v2 t → (inv w).valRel v1 v2 t')) ∨
      (∃ kind, A.op oA argsA s = .Trap kind ∧ B.op oB argsB t = .Trap kind) ∨
      (A.op oA argsA s = .Exhausted ∧ B.op oB argsB t = .Exhausted)
  lit_eq_sound :
    ∀ (vA : A.Val) (vB : B.Val) (t : B.St),
      litEq vA vB = true → (inv w).valRel vA vB t

/-- Single-match fused operation-pair classifier for lockstep verification (eliminates 3× op matching). -/
inductive PairKind : Type where
  | bad         : PairKind
  | pureTotal   : PairKind
  | pureMayTrap : PairKind
  | sync        : PairKind
  deriving DecidableEq, Repr

/-- Default `classifyPair` derived from `isPureB`, `opKindA`, `checkPureOpPair`, and `checkSyncOpPair`. -/
def defaultClassifyPair {A B : Dialect}
    (isPureB : B.Op → Bool) (opKindA : A.Op → SrcOpKind)
    (checkPureOpPair checkSyncOpPair : A.Op → B.Op → Bool)
    (oA : A.Op) (oB : B.Op) : PairKind :=
  if isPureB oB then
    if checkPureOpPair oA oB then
      match opKindA oA with
      | .pureTotal => .pureTotal
      | .pureMayTrap => .pureMayTrap
      | .sync => .bad
    else .bad
  else if checkSyncOpPair oA oB then .sync else .bad

theorem defaultClassifyPair_sound {A B : Dialect}
    (isPureB : B.Op → Bool) (opKindA : A.Op → SrcOpKind)
    (checkPureOpPair checkSyncOpPair : A.Op → B.Op → Bool)
    (oA : A.Op) (oB : B.Op) :
    (defaultClassifyPair isPureB opKindA checkPureOpPair checkSyncOpPair oA oB = .pureTotal →
      isPureB oB = true ∧ opKindA oA = .pureTotal ∧ checkPureOpPair oA oB = true) ∧
    (defaultClassifyPair isPureB opKindA checkPureOpPair checkSyncOpPair oA oB = .pureMayTrap →
      isPureB oB = true ∧ opKindA oA = .pureMayTrap ∧ checkPureOpPair oA oB = true) ∧
    (defaultClassifyPair isPureB opKindA checkPureOpPair checkSyncOpPair oA oB = .sync →
      isPureB oB = false ∧ checkSyncOpPair oA oB = true) := by
  unfold defaultClassifyPair
  cases hp : isPureB oB <;> cases hcp : checkPureOpPair oA oB <;>
    cases hcs : checkSyncOpPair oA oB <;> cases hk : opKindA oA <;>
    simp

/-- Pure computational correspondence data for `sim_check_fun` (ZERO `Prop`, ZERO proofs,
    ZERO `DialectBoundary` instances — keeps closed-stream certificate exports tiny!). -/
structure SymCorrData (A B : Dialect) : Type where
  symEnvData      : SymEnvData := {}
  mayExhaustB     : Bool := false
  sym_a           : A.Op → SymOp
  sym_b           : B.Op → SymOp
  opKindA         : A.Op → SrcOpKind
  isPureB         : B.Op → Bool
  supportsRuleA   : A.Op → Bool
  supportsRuleB   : B.Op → Bool
  checkPureOpPair : A.Op → B.Op → Bool
  checkSyncOpPair : A.Op → B.Op → Bool
  classifyPair    : A.Op → B.Op → PairKind :=
    defaultClassifyPair isPureB opKindA checkPureOpPair checkSyncOpPair
  litSymA         : A.Val → Option Nat
  litSymB         : B.Val → Option Nat
  litEq           : A.Val → B.Val → Bool
  checkLitSortB   : ScalarSort → B.Val → Nat → Bool
  checkLoadRegion : SymOp → Loc → Nat → Bool := fun _ loc mask =>
    match loc.placement with
    | .Region bit => bitsTest mask bit
    | _ => true
  checkStoreKill  : SymOp → Loc → Nat → Bool := fun _ loc kill =>
    match loc.placement with
    | .Region bit => bitsTest kill bit
    | _ => true

/-- Proof bundle for `SymCorrData A B`: interior invariant `inv`, scalar symbolic interpretations,
    and the three soundness laws (`sym_a_sound`, `sym_b_sound`, `repr_sound`). -/
structure SymCorrProof {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (D : SymCorrData A B) : Type where
  symEnv          : SymEnv
  symEnv_eq       : D.symEnvData = symEnv.toData := by rfl
  mayExhaust_eq   : D.mayExhaustB = bB.mayExhaust := by rfl
  classifyPair_sound :
    ∀ (oA : A.Op) (oB : B.Op),
      (D.classifyPair oA oB = .pureTotal → D.isPureB oB = true ∧ D.opKindA oA = .pureTotal ∧ D.checkPureOpPair oA oB = true) ∧
      (D.classifyPair oA oB = .pureMayTrap → D.isPureB oB = true ∧ D.opKindA oA = .pureMayTrap ∧ D.checkPureOpPair oA oB = true) ∧
      (D.classifyPair oA oB = .sync → D.isPureB oB = false ∧ D.checkSyncOpPair oA oB = true)
  inv             : SimWitness → Interior A B
  valSymA         : ScalarSort → A.Val → Nat → Prop
  valSymB         : ScalarSort → B.Val → Nat → Prop
  valSymA_det     : ∀ sc v n1 n2, valSymA sc v n1 → valSymA sc v n2 → n1 = n2
  valSymA_sub     : ∀ sc1 sc2 v n, sc1.subsumes sc2 = true → valSymA sc1 v n → valSymA sc2 v n
  litSymA_sound   : ∀ sc v c n, D.litSymA v = some c → valSymA sc v n → n = c
  litSymB_sound   : ∀ sc v c, D.checkLitSortB sc v c = true → valSymB sc v c
  valRel_sym      : ∀ w sc vA vB t n, (inv w).valRel vA vB t → valSymA sc vA n → valSymB sc vB n
  valRel_of_sym   : ∀ w sc vA vB t n, sc.isConcrete = true → valSymA sc vA n → valSymB sc vB n → (inv w).valRel vA vB t
  /-- **Law 1 (`sym_a_sound`)**: `sym_a` computes `A.op` through `symEvalOp`. -/
  sym_a_sound :
    ∀ (oA : A.Op) (argsA : List A.Val) (s s' : A.St) (vA : A.Val)
      (argSorts : List ScalarSort) (outSort : ScalarSort),
      D.supportsRuleA oA = true →
      symOpSorts symEnv (D.sym_a oA) = some (argSorts, outSort) →
      A.op oA argsA s = .Next [vA] s' →
      ∃ (rawArgs : List Nat) (resNat : Nat),
        ListRel3 valSymA argSorts argsA rawArgs ∧
        symEvalOp symEnv (D.sym_a oA) rawArgs = some resNat ∧
        valSymA outSort vA resNat
  /-- **Law 2 (`sym_b_sound`)**: `sym_b` computes `B.op` through `symEvalOp`. -/
  sym_b_sound :
    ∀ (oB : B.Op) (argsB : List B.Val) (t : B.St)
      (argSorts : List ScalarSort) (outSort : ScalarSort)
      (rawArgs : List Nat) (resNat : Nat),
      D.supportsRuleB oB = true →
      symOpSorts symEnv (D.sym_b oB) = some (argSorts, outSort) →
      ListRel3 valSymB argSorts argsB rawArgs →
      symEvalOp symEnv (D.sym_b oB) rawArgs = some resNat →
      ∃ vB : B.Val,
        B.op oB argsB t = .Next [vB] t ∧
        valSymB outSort vB resNat
  /-- **Law 3 (`repr_sound`)**: values related by the interior invariant stay related. -/
  repr_sound :
    ∀ (w : SimWitness),
      ReprLaw inv D.opKindA D.checkPureOpPair D.checkSyncOpPair D.litEq w

/-- **`SymCorr A B`**:
    Split into pure computational `data: SymCorrData A B` and proof bundle `proof: SymCorrProof data`. -/
structure SymCorr (A B : Dialect) [bA : DialectBoundary A] [bB : DialectBoundary B] : Type where
  data  : SymCorrData A B
  proof : SymCorrProof data

namespace SymCorr
section Accessors
variable {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B] (K : SymCorr A B)
abbrev symEnv          : SymEnv := K.proof.symEnv
abbrev sym_a           : A.Op → SymOp := K.data.sym_a
abbrev sym_b           : B.Op → SymOp := K.data.sym_b
abbrev inv             : SimWitness → Interior A B := K.proof.inv
abbrev opKindA         : A.Op → SrcOpKind := K.data.opKindA
abbrev isPureB         : B.Op → Bool := K.data.isPureB
abbrev supportsRuleA   : A.Op → Bool := K.data.supportsRuleA
abbrev supportsRuleB   : B.Op → Bool := K.data.supportsRuleB
abbrev checkPureOpPair : A.Op → B.Op → Bool := K.data.checkPureOpPair
abbrev checkSyncOpPair : A.Op → B.Op → Bool := K.data.checkSyncOpPair
abbrev litSymA         : A.Val → Option Nat := K.data.litSymA
abbrev litSymB         : B.Val → Option Nat := K.data.litSymB
abbrev litEq           : A.Val → B.Val → Bool := K.data.litEq
abbrev checkLitSortB   : ScalarSort → B.Val → Nat → Bool := K.data.checkLitSortB
abbrev checkLoadRegion : SymOp → Loc → Nat → Bool := K.data.checkLoadRegion
abbrev checkStoreKill  : SymOp → Loc → Nat → Bool := K.data.checkStoreKill
abbrev valSymA         : ScalarSort → A.Val → Nat → Prop := K.proof.valSymA
abbrev valSymB         : ScalarSort → B.Val → Nat → Prop := K.proof.valSymB
abbrev valSymA_det     := K.proof.valSymA_det
abbrev valSymA_sub     := K.proof.valSymA_sub
abbrev litSymA_sound   := K.proof.litSymA_sound
abbrev litSymB_sound   := K.proof.litSymB_sound
abbrev valRel_sym      := K.proof.valRel_sym
abbrev valRel_of_sym   := K.proof.valRel_of_sym
abbrev sym_a_sound     := K.proof.sym_a_sound
abbrev sym_b_sound     := K.proof.sym_b_sound
abbrev repr_sound      := K.proof.repr_sound
end Accessors
end SymCorr

/-! ## 5. `sim_check_fun`: Cut-Set Acyclicity, Post-Fixpoint `LiveSet`, `RegionFacts` & Single-Pass Block Walk -/

/-! ### 5.1. Target & Source Cut-Set Acyclicity -/

/-- Test whether every outgoing edge of `term` EITHER targets a cut block (`isCut e.to`)
    OR strictly decreases the producer-emitted topological rank `topoRank` (O(deg * log |B|)). -/
def termNonCutSuccsDecreasing {D : Dialect}
    (isCut : Nat → Bool) (topoRank : Tree Nat Nat) (srcRank : Nat) (term : Term D) : Bool :=
  let edgeOk (e : Edge D) : Bool :=
    isCut e.to ||
    match topoRank.getNat e.to with
    | some dstRank => natBlt dstRank srcRank
    | none => false
  match term with
  | .Jump e => edgeOk e
  | .Branch _ eT eF => edgeOk eT && edgeOk eF
  | .Switch _ casesTree dflt => edgeOk dflt && casesTree.all (fun _ e => edgeOk e)
  | .TailCall _ _ | .Return _ | .Trap _ => true

/-- Check cut-set acyclicity in ONE O(|B| log |B|) `@Tree.rec` pass via producer-emitted `topoRank`
    with zero `Tree.brecOn` and zero in-kernel `Radix` construction. -/
def checkGraphAcyclicByRank {D : Dialect}
    (blocks : Tree Nat (Block D)) (isCut : Nat → Bool) (topoRank : Tree Nat Nat) : Bool :=
  @Tree.rec Nat (Block D) (fun _ => Bool)
    true
    (fun _ bId blk _ ihL ihR =>
      if ihL then
        match topoRank.getNat bId with
        | none => false
        | some r => if termNonCutSuccsDecreasing isCut topoRank r blk.term then ihR else false
      else false)
    blocks

/-- Zero-`ite` `@Tree.rec` `Tree Nat` lookup (`Bool.casesOn` + `Nat.ble`, proved equal to `Tree.getNat`). -/
def simGetNatFast {V : Type} (t : Tree Nat V) (key : Nat) : Option V :=
  @Tree.rec Nat V (fun _ => Option V)
    none
    (fun _ k v _ ihL ihR =>
      match Nat.beq key k with
      | true => some v
      | false =>
        match Nat.ble key k with
        | true => ihL
        | false => ihR)
    t

theorem simGetNatFast_eq {V : Type} (t : Tree Nat V) (key : Nat) :
    simGetNatFast t key = t.getNat key := by
  induction t with
  | leaf => rfl
  | node l k v r ihl ihr =>
    change (match Nat.beq key k with | true => some v | false => match Nat.ble key k with | true => simGetNatFast l key | false => simGetNatFast r key) =
      (match Nat.beq key k with | true => some v | false => match natBlt key k with | true => l.getNat key | false => r.getNat key)
    cases hEq : Nat.beq key k with
    | true => rfl
    | false =>
      have hNe : key ≠ k := fun h => by subst h; simp at hEq
      have hLt : Nat.ble key k = natBlt key k := by
        unfold natBlt
        cases h1 : Nat.ble key k <;> cases h2 : Nat.ble (key + 1) k
        · rfl
        · have := Nat.le_of_ble_eq_true h2; have : Nat.ble key k = true := Nat.ble_eq.mpr (by omega); rw [h1] at this; nomatch this
        · have hLe := Nat.le_of_ble_eq_true h1
          have hSucc : key + 1 ≤ k := by omega
          have : Nat.ble (key + 1) k = true := Nat.ble_eq.mpr hSucc
          rw [h2] at this; nomatch this
        · rfl
      rw [hLt, ihl, ihr]

/-- Single-node BST-bound + reverse-index check for `sitesIndexOkBst`. -/
def sitesIndexCheckNode (ptIdx : Tree Nat Nat) (lo : Nat) (hasHi : Bool) (hi sId : Nat) (pt : Pt) : Bool :=
  match Nat.ble lo sId with
  | false => false
  | true =>
    match (match hasHi with | false => true | true => Nat.blt sId hi) with
    | false => false
    | true =>
      match simGetNatFast ptIdx (packPt pt) with
      | none => false
      | some sId' => Nat.beq sId' sId

/-- Single-pass O(M log M) BST + reverse-index check for `sites`:
    replaces `M` redundant `sites.getNat sId` lookups with O(1) BST bounds `(lo ≤ sId < hi)`. -/
def sitesIndexOkBstGo (ptIdx : Tree Nat Nat) (t : Tree Nat Pt) : Nat → Bool → Nat → Bool :=
  @Tree.rec Nat Pt (fun _ => Nat → Bool → Nat → Bool)
    (fun _ _ _ => true)
    (fun _ sId pt _ ihL ihR lo hasHi hi =>
      match sitesIndexCheckNode ptIdx lo hasHi hi sId pt with
      | false => false
      | true =>
        match ihL lo true sId with
        | false => false
        | true => ihR (Nat.add sId 1) hasHi hi)
    t

def sitesIndexOkBst (sites : Tree Nat Pt) (ptIdx : Tree Nat Nat) : Bool :=
  sitesIndexOkBstGo ptIdx sites 0 false 0

private inductive TreeEntryIn (k : Nat) (v : Pt) : Tree Nat Pt → Prop
  | root (l r : Tree Nat Pt) : TreeEntryIn k v (.node l k v r)
  | left {l r : Tree Nat Pt} {k0 : Nat} {v0 : Pt} : TreeEntryIn k v l → TreeEntryIn k v (.node l k0 v0 r)
  | right {l r : Tree Nat Pt} {k0 : Nat} {v0 : Pt} : TreeEntryIn k v r → TreeEntryIn k v (.node l k0 v0 r)

private theorem sitesIndexOkBstGo_sound (ptIdx : Tree Nat Nat) :
    ∀ (t : Tree Nat Pt) (lo : Nat) (hasHi : Bool) (hi : Nat),
      sitesIndexOkBstGo ptIdx t lo hasHi hi = true →
      (∀ k v, TreeEntryIn k v t → lo ≤ k ∧ (hasHi = true → k < hi) ∧ ptIdx.getNat (packPt v) = some k) ∧
      (∀ k v, TreeEntryIn k v t → t.getNat k = some v)
  | .leaf, _, _, _, _ => ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | .node l sId pt r, lo, hasHi, hi, h => by
    change (match sitesIndexCheckNode ptIdx lo hasHi hi sId pt with
      | false => false
      | true =>
        match sitesIndexOkBstGo ptIdx l lo true sId with
        | false => false
        | true => sitesIndexOkBstGo ptIdx r (Nat.add sId 1) hasHi hi) = true at h
    cases hN : sitesIndexCheckNode ptIdx lo hasHi hi sId pt with
    | false => rw [hN] at h; nomatch h
    | true =>
      rw [hN] at h; dsimp only at h
      cases hL : sitesIndexOkBstGo ptIdx l lo true sId with
      | false => rw [hL] at h; nomatch h
      | true =>
        rw [hL] at h; dsimp only at h
        unfold sitesIndexCheckNode at hN
        cases hLo : Nat.ble lo sId with | false => rw [hLo] at hN; nomatch hN | true =>
        rw [hLo] at hN; dsimp only at hN
        have hLo' : lo ≤ sId := Nat.le_of_ble_eq_true hLo
        cases hHi : (match hasHi with | false => true | true => Nat.blt sId hi) with | false => rw [hHi] at hN; nomatch hN | true =>
        rw [hHi] at hN; dsimp only at hN
        have hHi' : hasHi = true → sId < hi := by
          intro hh; subst hh; exact Nat.le_of_ble_eq_true hHi
        rw [simGetNatFast_eq] at hN
        cases hP : ptIdx.getNat (packPt pt) with | none => rw [hP] at hN; nomatch hN | some sId' =>
        rw [hP] at hN; dsimp only at hN
        have hEqS : sId' = sId := Nat.eq_of_beq_eq_true hN
        subst sId'
        have ⟨hLKeys, hLGet⟩ := sitesIndexOkBstGo_sound ptIdx l lo true sId hL
        have ⟨hRKeys, hRGet⟩ := sitesIndexOkBstGo_sound ptIdx r (Nat.add sId 1) hasHi hi h
        constructor
        · intro k v hIn
          cases hIn with
          | root => exact ⟨hLo', hHi', hP⟩
          | left hInL =>
            rcases hLKeys k v hInL with ⟨h1, h2, h3⟩
            have hKlt : k < sId := h2 rfl
            exact ⟨h1, fun hh => Nat.lt_trans hKlt (hHi' hh), h3⟩
          | right hInR =>
            rcases hRKeys k v hInR with ⟨h1, h2, h3⟩
            exact ⟨by change sId + 1 ≤ k at h1; omega, h2, h3⟩
        · intro k v hIn
          have hStep : (Tree.node l sId pt r).getNat k =
            (match Nat.beq k sId with | true => some pt | false => match natBlt k sId with | true => l.getNat k | false => r.getNat k) := rfl
          rw [hStep]
          cases hIn with
          | root => simp only [Nat.beq_refl]
          | left hInL =>
            have hKlt : k < sId := (hLKeys k v hInL).2.1 rfl
            have hNe : Nat.beq k sId = false := by cases he : Nat.beq k sId with | false => rfl | true => have := Nat.eq_of_beq_eq_true he; omega
            have hLt : natBlt k sId = true := natBlt_eq_true.mpr hKlt
            rw [hNe, hLt]; exact hLGet k v hInL
          | right hInR =>
            have hKgt : sId < k := by have h1 := (hRKeys k v hInR).1; change sId + 1 ≤ k at h1; omega
            have hNe : Nat.beq k sId = false := by cases he : Nat.beq k sId with | false => rfl | true => have := Nat.eq_of_beq_eq_true he; omega
            have hNotLt : natBlt k sId = false := by cases hl : natBlt k sId with | false => rfl | true => have := natBlt_eq_true.mp hl; omega
            rw [hNe, hNotLt]; exact hRGet k v hInR

private theorem tree_all_of_entries {p : Nat → Pt → Bool} :
    ∀ (t : Tree Nat Pt), (∀ k v, TreeEntryIn k v t → p k v = true) → t.all p = true
  | .leaf, _ => rfl
  | .node l k v r, h => by
    have hNode : (Tree.node l k v r).all p =
      (match p k v with | false => false | true => match l.all p with | false => false | true => r.all p) := rfl
    rw [hNode, h k v (.root l r), tree_all_of_entries l (fun k' v' hi => h k' v' (.left hi)),
        tree_all_of_entries r (fun k' v' hi => h k' v' (.right hi))]

theorem sitesIndexOkBst_implies (sites : Tree Nat Pt) (ptIdx : Tree Nat Nat)
    (h : sitesIndexOkBst sites ptIdx = true) :
    sitesIndexOk sites ptIdx = true := by
  have ⟨hKeys, hGet⟩ := sitesIndexOkBstGo_sound ptIdx sites 0 false 0 h
  unfold sitesIndexOk
  refine tree_all_of_entries sites (fun sId pt hIn => ?_)
  rw [(hKeys sId pt hIn).2.2, hGet sId pt hIn]
  dsimp only
  have hPtRefl : Pt.beq pt pt = true := by cases pt; simp [Pt.beq]
  simp only [Nat.beq_refl, hPtRefl, Bool.and_true]

/-- Cut-free acyclic rank check (zero-`ite`, `simGetNatFast`, `Nat.blt`; used when `w.srcCutSet = .leaf`). -/
def checkGraphAcyclicNoCut {D : Dialect}
    (blocks : Tree Nat (Block D)) (topoRank : Tree Nat Nat) : Bool :=
  @Tree.rec Nat (Block D) (fun _ => Bool)
    true
    (fun _ bId blk _ ihL ihR =>
      match ihL with
      | false => false
      | true =>
        match simGetNatFast topoRank bId with
        | none => false
        | some r =>
          match (match blk.term with
            | .Jump e =>
              match simGetNatFast topoRank e.to with | some r' => Nat.blt r' r | none => false
            | .Branch _ eT eF =>
              match simGetNatFast topoRank eT.to with
              | none => false
              | some rT =>
                match Nat.blt rT r with
                | false => false
                | true => match simGetNatFast topoRank eF.to with | some rF => Nat.blt rF r | none => false
            | .Switch _ cs dflt =>
              match simGetNatFast topoRank dflt.to with
              | none => false
              | some rD =>
                match Nat.blt rD r with
                | false => false
                | true => cs.all (fun _ e => match simGetNatFast topoRank e.to with | some r' => Nat.blt r' r | none => false)
            | .Return _ | .TailCall _ _ | .Trap _ => true) with
          | true => ihR
          | false => false)
    blocks

/-- Verify both target cut-set acyclicity and source cut-set acyclicity in O(|B| log |B|)
    using producer-emitted topological ranks `w.tgtTopoRank`/`w.srcTopoRank` and `w.srcCutSet`
    (zero `Tree.brecOn`, zero in-kernel `Radix` map building, zero-`ite` cut-free fast path when `w.srcCutSet = .leaf`). -/
def checkSimCutSets {A B : Dialect} (fa : Fun A) (fb : Fun B) (w : SimWitness) : Bool :=
  match w.srcCutSet with
  | .leaf =>
    match (@Tree.rec Nat HeadMap (fun _ => Bool)
        true
        (fun _ bTgt hm _ ihL ihR =>
          match ihL with
          | false => false
          | true =>
            match hm.isCut with
            | true => false
            | false =>
              match simGetNatFast fb.blocks bTgt with
              | none => false
              | some _ =>
                match simGetNatFast fa.blocks hm.srcBlk with
                | none => false
                | some _ => ihR)
        w.heads) with
    | false => false
    | true =>
      match checkGraphAcyclicNoCut fb.blocks w.tgtTopoRank with
      | false => false
      | true => checkGraphAcyclicNoCut fa.blocks w.srcTopoRank
  | _ =>
    let headsValid :=
      @Tree.rec Nat HeadMap (fun _ => Bool)
        true
        (fun _ bTgt hm _ ihL ihR =>
          if ihL then
            if (fb.blocks.getNat bTgt).isSome && (fa.blocks.getNat hm.srcBlk).isSome &&
               (if hm.isCut then
                  match w.srcCutSet.getNat hm.srcBlk with | some true => true | _ => false
                else true) then ihR else false
          else false)
        w.heads
    let tgtIsCut (b : Nat) : Bool :=
      match w.heads.getNat b with | some hm => hm.isCut | none => false
    let srcIsCut (b : Nat) : Bool :=
      match w.srcCutSet.getNat b with | some true => true | _ => false
    headsValid &&
    checkGraphAcyclicByRank fb.blocks tgtIsCut w.tgtTopoRank &&
    checkGraphAcyclicByRank fa.blocks srcIsCut w.srcTopoRank

/-! ### 5.2. Packed `Nat` Post-Fixpoint `LiveSet` Verification -/

@[inline] def opndUseBit {D : Dialect} (numParams : Nat) : Opnd D → Nat
  | .Res k => bitsBit (numParams + k)
  | .Param k => bitsBit k
  | .Lit _ => 0

/-- Direct `@List.rec` operand use bitmask (zero `List.brecOn`). -/
def opndsUseMask {D : Dialect} (numParams : Nat) (os : List (Opnd D)) : Nat :=
  @List.rec (Opnd D) (fun _ => Nat)
    0
    (fun o _ ih => Nat.lor (opndUseBit numParams o) ih)
    os

def instUseMask {D : Dialect} (numParams : Nat) : Inst D → Nat
  | .Op _ args => opndsUseMask numParams args
  | .Call _ args => opndsUseMask numParams args
  | .CallInd fnOp args => Nat.lor (opndUseBit numParams fnOp) (opndsUseMask numParams args)

/-- Direct `@Nat.rec` bitmask for `[startSlot, startSlot + k)`. -/
def defRangeMask (startSlot k : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat)
    (fun _ => 0)
    (fun _ ih s => Nat.lor (ih (Nat.add s 1)) (Nat.shiftLeft 1 s))
    k startSlot

def termDirectUseMask {D : Dialect} (numParams : Nat) : Term D → Nat
  | .Jump _ => 0
  | .Branch cond _ _ => opndUseBit numParams cond
  | .Switch scrut _ _ => opndUseBit numParams scrut
  | .TailCall _ args => opndsUseMask numParams args
  | .Return rets => opndsUseMask numParams rets
  | .Trap _ => 0

/-- Direct `@List.rec` edge operand liveness check (zero `List.brecOn`). -/
def checkEdgeLiveArgs {D : Dialect} (numParams curLiveOut succLiveIn : Nat)
    (j : Nat) (os : List (Opnd D)) : Bool :=
  @List.rec (Opnd D) (fun _ => Nat → Bool)
    (fun _ => true)
    (fun o _ ih j =>
      (if bitsTest succLiveIn j then bitsSubset (opndUseBit numParams o) curLiveOut else true) &&
      ih (Nat.add j 1))
    os j

def checkEdgeLive {D : Dialect} (liveMap : Radix LiveSet) (numParams curLiveOut : Nat)
    (e : Edge D) : Bool :=
  match liveMap.get e.to with
  | none => false
  | some succLs => checkEdgeLiveArgs numParams curLiveOut succLs.liveIn 0 e.args

/-- Single-step helper for `checkInstsLivePostFixpoint` (zero `Prod` allocation). -/
def checkInstLiveStep {D : Dialect} (numParams curSlot curLive : Nat)
    (head : Inst D × List D.Ty) (restAfter : List Nat)
    (ih : Nat → Nat → List Nat → Option Nat) : Option Nat :=
  match restAfter with
  | [] => none
  | afterLive :: tailAfter =>
    match head.2 with
    | [] =>
      let needed := Nat.lor (instUseMask numParams head.1) (bitsDiff afterLive 0)
      if bitsSubset needed curLive then ih curSlot afterLive tailAfter else none
    | _ :: tl =>
      match tl with
      | [] =>
        let needed := Nat.lor (instUseMask numParams head.1) (bitsDiff afterLive (Nat.shiftLeft 1 curSlot))
        if bitsSubset needed curLive then ih (Nat.add curSlot 1) afterLive tailAfter else none
      | _ =>
        let len := head.2.length
        let needed := Nat.lor (instUseMask numParams head.1) (bitsDiff afterLive (defRangeMask curSlot len))
        if bitsSubset needed curLive then ih (Nat.add curSlot len) afterLive tailAfter else none

/-- Direct `@List.rec` post-fixpoint liveness check (zero `List.brecOn`). -/
def checkInstsLivePostFixpoint {D : Dialect} (numParams curSlot curLive : Nat)
    (insts : List (Inst D × List D.Ty)) (afterLives : List Nat) : Option Nat :=
  @List.rec (Inst D × List D.Ty) (fun _ => Nat → Nat → List Nat → Option Nat)
    (fun _ curLive afters => match afters with | [] => some curLive | _ :: _ => none)
    (fun head _ ih curSlot curLive afters => checkInstLiveStep numParams curSlot curLive head afters ih)
    insts curSlot curLive afterLives

def checkBlockLiveness {D : Dialect} (liveMap : Radix LiveSet) (bTgt : Nat) (blk : Block D) : Bool :=
  match liveMap.get bTgt with
  | none => false
  | some ls =>
    let np := blk.params.length
    match checkInstsLivePostFixpoint np np ls.liveIn blk.body ls.instLiveOut with
    | none => false
    | some endLive =>
      bitsSubset ls.liveOut endLive &&
      bitsSubset (termDirectUseMask np blk.term) ls.liveOut &&
      match blk.term with
      | .Jump e => checkEdgeLive liveMap np ls.liveOut e
      | .Branch _ eT eF =>
        checkEdgeLive liveMap np ls.liveOut eT && checkEdgeLive liveMap np ls.liveOut eF
      | .Switch _ casesTree dflt =>
        checkEdgeLive liveMap np ls.liveOut dflt &&
        casesTree.all (fun _ e => checkEdgeLive liveMap np ls.liveOut e)
      | .TailCall _ _ | .Return _ | .Trap _ => true

/-- Direct `@Tree.rec` post-fixpoint function liveness check (zero `Tree.brecOn`). -/
def checkFunctionLiveness {D : Dialect} (fb : Fun D) (liveMap : Radix LiveSet) : Bool :=
  @Tree.rec Nat (Block D) (fun _ => Bool)
    true
    (fun _ bTgt blk _ ihL ihR =>
      if ihL then if checkBlockLiveness liveMap bTgt blk then ihR else false else false)
    fb.blocks

/-! ### 5.3. Packed `RegionFacts` & Store Kill-Mask Verification -/

def checkEdgeRegionFacts {D : Dialect} (regionsMap : Radix RegionFacts) (curMask : Nat)
    (e : Edge D) : Bool :=
  match regionsMap.get e.to with
  | none => true
  | some succRf => bitsSubset succRf.entryMask curMask

def checkTermRegionFacts {D : Dialect} (regionsMap : Radix RegionFacts) (curMask : Nat)
    (term : Term D) : Bool :=
  match regionsMap with
  | .empty => true
  | _ =>
    match term with
    | .Jump e => checkEdgeRegionFacts regionsMap curMask e
    | .Branch _ eT eF =>
      checkEdgeRegionFacts regionsMap curMask eT && checkEdgeRegionFacts regionsMap curMask eF
    | .Switch _ casesTree dflt =>
      checkEdgeRegionFacts regionsMap curMask dflt &&
      casesTree.all (fun _ e => checkEdgeRegionFacts regionsMap curMask e)
    | .TailCall _ _ | .Return _ | .Trap _ => true

@[inline] def stepEntryRegionFacts {A B : Dialect}
    (K : SymCorrData A B) (entry : WalkEntry) (curMask : Nat) (remKills : List Nat) :
    Option (Nat × List Nat) :=
  match entry.op with
  | .Load _ =>
    if K.checkLoadRegion entry.op entry.loc curMask then some (curMask, remKills) else none
  | .Store _ =>
    match remKills with
    | [] => none
    | killMask :: restKills =>
      if K.checkStoreKill entry.op entry.loc killMask then
        some (bitsDiff curMask killMask, restKills)
      else none
  | _ => some (curMask, remKills)

/-! ### 5.4. Block-Local Symbolic DAG (`Radix SymNode`) & Rule Pattern Matching -/

/-- Node stored in the per-block fixed-depth `Radix` symbolic DAG (`numNested = 0`). -/
inductive SymNode (A B : Dialect) : Type where
  | param  : Nat → SymNode A B
  | op1    : SymOp → List Nat → A.Op → SymNode A B
  | opaque : SymNode A B
  | litA   : A.Val → Option Nat → SymNode A B
  | litB   : B.Val → Option Nat → SymNode A B

def countOpndsLits {D : Dialect} : List (Opnd D) → Nat
  | [] => 0
  | (.Lit _) :: os => 1 + countOpndsLits os
  | _ :: os => countOpndsLits os

def countInstsLits {D : Dialect} : List (Inst D × List D.Ty) → Nat
  | [] => 0
  | (.Op _ args, _) :: rest => countOpndsLits args + countInstsLits rest
  | (.Call _ args, _) :: rest => countOpndsLits args + countInstsLits rest
  | (.CallInd fnOp args, _) :: rest => countOpndsLits [fnOp] + countOpndsLits args + countInstsLits rest

def countTermLits {D : Dialect} : Term D → Nat
  | .Jump e => countOpndsLits e.args
  | .Branch cond eT eF => countOpndsLits [cond] + countOpndsLits eT.args + countOpndsLits eF.args
  | .Switch scrut casesTree dflt =>
    countOpndsLits [scrut] + countOpndsLits dflt.args +
    casesTree.fold 0 (fun acc _ e => acc + countOpndsLits e.args)
  | .TailCall _ args => countOpndsLits args
  | .Return rets => countOpndsLits rets
  | .Trap _ => 0

def countBlockLits {D : Dialect} (blk : Block D) : Nat :=
  countInstsLits blk.body + countTermLits blk.term

def initSrcParamsDag {A B : Dialect} (dSym : Nat) : Nat → Nat → Radix (SymNode A B) → Radix (SymNode A B)
  | 0, _, acc => acc
  | rem + 1, idx, acc => initSrcParamsDag dSym rem (idx + 1) (acc.putDepth dSym idx (.param idx))

def bindOpaqueSrcSlots {A B : Dialect} (dSym srcCap : Nat) :
    Nat → Nat → Radix (SymNode A B) → Option (Radix (SymNode A B))
  | _, 0, dag => some dag
  | slot, k + 1, dag =>
    if natBlt slot srcCap then
      bindOpaqueSrcSlots dSym srcCap (slot + 1) k (dag.putDepth dSym slot .opaque)
    else none

def bindSyncTgtSlots (dTgt tgtCap : Nat) :
    Nat → Nat → Nat → Radix Nat → Option (Radix Nat)
  | _, _, 0, tgtSlots => some tgtSlots
  | tgtSlot, srcSlot, k + 1, tgtSlots =>
    if natBlt tgtSlot tgtCap then
      bindSyncTgtSlots dTgt tgtCap (tgtSlot + 1) (srcSlot + 1) k
        (tgtSlots.putDepth dTgt tgtSlot srcSlot)
    else none

def resolveSrcOpnd {A B : Dialect} (litSymA : A.Val → Option Nat)
    (dSym npA nrA litCap : Nat) (dag : Radix (SymNode A B)) (nextLit : Nat) :
    Opnd A → Option (Nat × Radix (SymNode A B) × Nat)
  | .Param k =>
    match natBlt k npA with | true => some (k, dag, nextLit) | false => none
  | .Res k =>
    match natBlt k nrA with | true => some (Nat.add npA k, dag, nextLit) | false => none
  | .Lit vA =>
    match natBlt nextLit litCap with
    | true =>
      let dag' := dag.putDepth dSym nextLit (.litA vA (litSymA vA))
      some (nextLit, dag', Nat.add nextLit 1)
    | false => none

/-- Direct `@List.rec` source operand list resolver (zero `List.brecOn`). -/
def resolveSrcOpnds {A B : Dialect} (litSymA : A.Val → Option Nat)
    (dSym npA nrA litCap : Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
    (os : List (Opnd A)) : Option (List Nat × Radix (SymNode A B) × Nat) :=
  @List.rec (Opnd A)
    (fun _ => Radix (SymNode A B) → Nat → Option (List Nat × Radix (SymNode A B) × Nat))
    (fun d nl => some ([], d, nl))
    (fun o _ ih d nl =>
      match resolveSrcOpnd litSymA dSym npA nrA litCap d nl o with
      | none => none
      | some (nid, d1, nl1) =>
        match ih d1 nl1 with
        | none => none
        | some (ids, d2, nl2) => some (nid :: ids, d2, nl2))
    os dag nextLit

def resolveTgtOpnd {A B : Dialect} (litSymB : B.Val → Option Nat)
    (dSym npB nrB litCap : Nat) (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat) :
    Opnd B → Option (Nat × Radix (SymNode A B) × Nat)
  | .Param k =>
    match natBlt k npB with
    | true =>
      match tgtSlots.get k with
      | some nid => some (nid, dag, nextLit)
      | none => none
    | false => none
  | .Res k =>
    match natBlt k nrB with
    | true =>
      match tgtSlots.get (Nat.add npB k) with
      | some nid => some (nid, dag, nextLit)
      | none => none
    | false => none
  | .Lit vB =>
    match natBlt nextLit litCap with
    | true =>
      let dag' := dag.putDepth dSym nextLit (.litB vB (litSymB vB))
      some (nextLit, dag', Nat.add nextLit 1)
    | false => none

/-- Direct `@List.rec` target operand list resolver (zero `List.brecOn`). -/
def resolveTgtOpnds {A B : Dialect} (litSymB : B.Val → Option Nat)
    (dSym npB nrB litCap : Nat) (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
    (os : List (Opnd B)) : Option (List Nat × Radix (SymNode A B) × Nat) :=
  @List.rec (Opnd B)
    (fun _ => Radix (SymNode A B) → Nat → Option (List Nat × Radix (SymNode A B) × Nat))
    (fun d nl => some ([], d, nl))
    (fun o _ ih d nl =>
      match resolveTgtOpnd litSymB dSym npB nrB litCap tgtSlots d nl o with
      | none => none
      | some (nid, d1, nl1) =>
        match ih d1 nl1 with
        | none => none
        | some (ids, d2, nl2) => some (nid :: ids, d2, nl2))
    os dag nextLit

def nodesEquiv {A B : Dialect} (litEq : A.Val → B.Val → Bool)
    (dag : Radix (SymNode A B)) (idA idB : Nat) : Bool :=
  match Nat.beq idA idB with
  | true => true
  | false =>
    match dag.get idA, dag.get idB with
    | some (.litA vA _), some (.litB vB _) => litEq vA vB
    | _, _ => false

/-- Direct `@List.rec` node equivalence list check (zero `List.brecOn`). -/
def nodesEquivList {A B : Dialect} (litEq : A.Val → B.Val → Bool)
    (dag : Radix (SymNode A B)) (as_ bs : List Nat) : Bool :=
  @List.rec Nat (fun _ => List Nat → Bool)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun a _ ih ys =>
      match ys with
      | [] => false
      | b :: bs =>
        match nodesEquiv litEq dag a b with
        | false => false
        | true => ih bs)
    as_ bs

/-- Single-step helper for `advancePureSrc` (keeps `@List.rec` minor premise tiny for fast kernel β-reduction). -/
def advancePureSrcStep {A B : Dialect}
    (K : SymCorrData A B) (sitesA : Tree Nat Pt) (srcPtSite : Tree Nat Nat)
    (bSrc bTgt dSym npA srcCap litCap : Nat)
    (head : Inst A × List A.Ty) (restA : List (Inst A × List A.Ty))
    (ih : Nat → Nat → Radix (SymNode A B) → Nat → List FactUse →
      Option (Nat × Nat × Radix (SymNode A B) × Nat × List FactUse × List (Inst A × List A.Ty)))
    (srcAt nrA : Nat) (dag : Radix (SymNode A B)) (nextLit : Nat) (remFacts : List FactUse) :
    Option (Nat × Nat × Radix (SymNode A B) × Nat × List FactUse × List (Inst A × List A.Ty)) :=
  match head with
  | (instA, resTysA) =>
    match instA with
    | .Call _ _ | .CallInd _ _ =>
      some (srcAt, nrA, dag, nextLit, remFacts, (instA, resTysA) :: restA)
    | .Op oA argOpndsA =>
      match K.opKindA oA with
      | .sync =>
        some (srcAt, nrA, dag, nextLit, remFacts, (instA, resTysA) :: restA)
      | .pureTotal =>
        if Nat.beq resTysA.length 1 && natBlt (npA + nrA) srcCap then
          match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
          | none => none
          | some (argIds, dag1, next1) =>
            let slot := npA + nrA
            let dag2 := dag1.putDepth dSym slot (.op1 (K.sym_a oA) argIds oA)
            ih (srcAt + 1) (nrA + 1) dag2 next1 remFacts
        else none
      | .pureMayTrap =>
        match remFacts with
        | fu :: restFacts =>
          if Pt.beq fu.srcPt { blk := bSrc, «at» := srcAt } then
            if Nat.beq fu.tgtPt.blk bTgt &&
               (match lookupSiteFast sitesA srcPtSite { blk := bSrc, «at» := srcAt } with
                | some sid => Nat.beq sid fu.site
                | none => false) &&
               Nat.beq resTysA.length 1 &&
               natBlt (npA + nrA) srcCap then
              match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
              | none => none
              | some (argIds, dag1, next1) =>
                let slot := npA + nrA
                let dag2 := dag1.putDepth dSym slot (.op1 (K.sym_a oA) argIds oA)
                ih (srcAt + 1) (nrA + 1) dag2 next1 restFacts
            else none
          else
            some (srcAt, nrA, dag, nextLit, remFacts, (instA, resTysA) :: restA)
        | [] =>
          some (srcAt, nrA, dag, nextLit, [], (instA, resTysA) :: restA)

/-- Direct `@List.rec` advance of pure trap-free source `.Op`s (and cited `NoTrap` `.Op`s)
    into `dag : Radix (SymNode A B)` using O(log N) `lookupSiteFast`. -/
def advancePureSrc {A B : Dialect}
    (K : SymCorrData A B) (sitesA : Tree Nat Pt) (srcPtSite : Tree Nat Nat)
    (bSrc bTgt dSym npA srcCap litCap : Nat)
    (srcAt nrA : Nat) (dag : Radix (SymNode A B)) (nextLit : Nat) (remFacts : List FactUse)
    (remA : List (Inst A × List A.Ty)) :
    Option (Nat × Nat × Radix (SymNode A B) × Nat × List FactUse × List (Inst A × List A.Ty)) :=
  @List.rec (Inst A × List A.Ty)
    (fun _ => Nat → Nat → Radix (SymNode A B) → Nat → List FactUse →
      Option (Nat × Nat × Radix (SymNode A B) × Nat × List FactUse × List (Inst A × List A.Ty)))
    (fun srcAt nrA dag nextLit remFacts =>
      some (srcAt, nrA, dag, nextLit, remFacts, []))
    (fun head restA ih srcAt nrA dag nextLit remFacts =>
      advancePureSrcStep K sitesA srcPtSite bSrc bTgt dSym npA srcCap litCap
        head restA ih srcAt nrA dag nextLit remFacts)
    remA srcAt nrA dag nextLit remFacts

private theorem advancePureSrc_nil {A B : Dialect}
    (K : SymCorrData A B) (sitesA : Tree Nat Pt) (srcPtSite : Tree Nat Nat)
    (bSrc bTgt dSym npA srcCap litCap srcAt nrA : Nat)
    (dag : Radix (SymNode A B)) (nextLit : Nat) (remFacts : List FactUse) :
    advancePureSrc K sitesA srcPtSite bSrc bTgt dSym npA srcCap litCap srcAt nrA dag nextLit remFacts [] =
      some (srcAt, nrA, dag, nextLit, remFacts, []) := rfl

private theorem advancePureSrc_cons {A B : Dialect}
    (K : SymCorrData A B) (sitesA : Tree Nat Pt) (srcPtSite : Tree Nat Nat)
    (bSrc bTgt dSym npA srcCap litCap srcAt nrA : Nat)
    (dag : Radix (SymNode A B)) (nextLit : Nat) (remFacts : List FactUse)
    (instA : Inst A) (resTysA : List A.Ty) (restA : List (Inst A × List A.Ty)) :
    advancePureSrc K sitesA srcPtSite bSrc bTgt dSym npA srcCap litCap srcAt nrA dag nextLit remFacts
      ((instA, resTysA) :: restA) =
      (match instA with
       | .Call _ _ | .CallInd _ _ =>
         some (srcAt, nrA, dag, nextLit, remFacts, (instA, resTysA) :: restA)
       | .Op oA argOpndsA =>
         match K.opKindA oA with
         | .sync =>
           some (srcAt, nrA, dag, nextLit, remFacts, (instA, resTysA) :: restA)
         | .pureTotal =>
           if Nat.beq resTysA.length 1 && natBlt (npA + nrA) srcCap then
             match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
             | none => none
             | some (argIds, dag1, next1) =>
               let slot := npA + nrA
               let dag2 := dag1.putDepth dSym slot (.op1 (K.sym_a oA) argIds oA)
               advancePureSrc K sitesA srcPtSite bSrc bTgt dSym npA srcCap litCap
                 (srcAt + 1) (nrA + 1) dag2 next1 remFacts restA
           else none
         | .pureMayTrap =>
           match remFacts with
           | fu :: restFacts =>
             if Pt.beq fu.srcPt { blk := bSrc, «at» := srcAt } then
               if Nat.beq fu.tgtPt.blk bTgt &&
                  (match lookupSiteFast sitesA srcPtSite { blk := bSrc, «at» := srcAt } with
                   | some sid => Nat.beq sid fu.site
                   | none => false) &&
                  Nat.beq resTysA.length 1 &&
                  natBlt (npA + nrA) srcCap then
                 match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
                 | none => none
                 | some (argIds, dag1, next1) =>
                   let slot := npA + nrA
                   let dag2 := dag1.putDepth dSym slot (.op1 (K.sym_a oA) argIds oA)
                   advancePureSrc K sitesA srcPtSite bSrc bTgt dSym npA srcCap litCap
                     (srcAt + 1) (nrA + 1) dag2 next1 restFacts restA
               else none
             else
               some (srcAt, nrA, dag, nextLit, remFacts, (instA, resTysA) :: restA)
           | [] =>
             some (srcAt, nrA, dag, nextLit, [], (instA, resTysA) :: restA)) := rfl

/-! ### 5.5. Inline `Rule` Pattern Matching Over Flat Assoc Subst (Zero `Radix.putDepth`) -/

/-- Tiny flat substitution list for inline `Rule` matching (1–4 variables; zero `Radix.putDepth`). -/
abbrev RuleSubst := List (Nat × Nat × ScalarSort × Option Nat)

def ruleSubstGet (v : Nat) : RuleSubst → Option (Nat × ScalarSort × Option Nat)
  | [] => none
  | (k, nid, sc, optC) :: rest =>
    if Nat.beq k v then some (nid, sc, optC) else ruleSubstGet v rest

def ruleSubstLookupLits (subst : RuleSubst) : List Nat → Option (List Nat)
  | [] => some []
  | v :: vs =>
    match ruleSubstGet v subst with
    | some (_, _, some c) =>
      match ruleSubstLookupLits subst vs with
      | some cs => some (c :: cs)
      | none => none
    | _ => none

def ruleSubstToLitRadix : RuleSubst → Radix Nat
  | [] => .empty
  | (k, _, _, some c) :: rest => (ruleSubstToLitRadix rest).putDepth 2 k c
  | (_, _, _, none) :: rest => ruleSubstToLitRadix rest

mutual

def matchLhsChild {A B : Dialect}
    (K : SymCorrData A B) (dag : Radix (SymNode A B))
    (subst : RuleSubst)
    (pat : SymPat) (expectedSort : ScalarSort) (dagId : Nat) :
    Option RuleSubst :=
  match pat with
  | .Var v =>
    if natBlt v 256 then
      match ruleSubstGet v subst with
      | none =>
        let optC :=
          match dag.get dagId with
          | some (.litA _ (some cNode)) => some cNode
          | _ => none
        some ((v, dagId, expectedSort, optC) :: subst)
      | some (prevId, prevSort, _) =>
        if Nat.beq prevId dagId && prevSort.beq expectedSort then
          some subst
        else none
    else none
  | .Lit c =>
    match dag.get dagId with
    | some (.litA _ (some cNode)) =>
      if Nat.beq c cNode then some subst else none
    | _ => none
  | .Op sop subPats =>
    match dag.get dagId, symOpSortsData K.symEnvData sop with
    | some (.op1 nodeOp nodeArgs oA), some (childSorts, outSort) =>
      if sop.beq nodeOp && outSort.subsumes expectedSort && K.supportsRuleA oA then
        matchLhsChildren K dag subst subPats childSorts nodeArgs
      else none
    | _, _ => none
  | .Calc ref vars =>
    match ruleSubstLookupLits subst vars, dag.get dagId with
    | some argNats, some (.litA _ (some cNode)) =>
      match K.symEnvData.calcFn ref argNats with
      | some c => if Nat.beq c cNode then some subst else none
      | none => none
    | _, _ => none

def matchLhsChildren {A B : Dialect}
    (K : SymCorrData A B) (dag : Radix (SymNode A B))
    (subst : RuleSubst) :
    SymPats → List ScalarSort → List Nat → Option RuleSubst
  | .nil, [], [] => some subst
  | .cons p ps, sc :: scs, nid :: ids =>
    match matchLhsChild K dag subst p sc nid with
    | none => none
    | some subst1 =>
      matchLhsChildren K dag subst1 ps scs ids
  | _, _, _ => none

end

def matchRuleLhsRoot {A B : Dialect}
    (K : SymCorrData A B) (dag : Radix (SymNode A B)) (lhs : SymPat) (rootId : Nat) :
    Option (ScalarSort × RuleSubst) :=
  match lhs with
  | .Op sop subPats =>
    match dag.get rootId, symOpSortsData K.symEnvData sop with
    | some (.op1 nodeOp nodeArgs oA), some (childSorts, outSort) =>
      if sop.beq nodeOp && K.supportsRuleA oA then
        match matchLhsChildren K dag [] subPats childSorts nodeArgs with
        | none => none
        | some subst => some (outSort, subst)
      else none
    | _, _ => none
  | _ => none

def matchRhsLeaves {A B : Dialect}
    (K : SymCorrData A B) (dag : Radix (SymNode A B))
    (subst : RuleSubst) :
    SymPats → List ScalarSort → List Nat → Bool
  | .nil, [], [] => true
  | .cons (.Var v) ps, sc :: scs, tgtId :: ids =>
    let ok :=
      match ruleSubstGet v subst with
      | some (srcId, vSort, _) => Nat.beq srcId tgtId && vSort.subsumes sc
      | none => false
    ok && matchRhsLeaves K dag subst ps scs ids
  | .cons (.Lit c) ps, sc :: scs, tgtId :: ids =>
    let ok :=
      litFitsSort sc c &&
      match dag.get tgtId with
      | some (.litB vB (some cB)) => Nat.beq c cB && K.checkLitSortB sc vB c
      | _ => false
    ok && matchRhsLeaves K dag subst ps scs ids
  | .cons (.Calc ref vars) ps, sc :: scs, tgtId :: ids =>
    let ok :=
      match ruleSubstLookupLits subst vars with
      | none => false
      | some argNats =>
        match K.symEnvData.calcFn ref argNats with
        | none => false
        | some c =>
          litFitsSort sc c &&
          match dag.get tgtId with
          | some (.litB vB (some cB)) => Nat.beq c cB && K.checkLitSortB sc vB c
          | _ => false
    ok && matchRhsLeaves K dag subst ps scs ids
  | _, _, _ => false

def checkInlineRule {A B : Dialect}
    (K : SymCorrData A B) (dag : Radix (SymNode A B))
    (oB : B.Op) (entry : WalkEntry) (r : Rule) : Bool :=
  K.supportsRuleB oB &&
  match matchRuleLhsRoot K dag r.lhs entry.loc.srcNode, r.rhs, symOpSortsData K.symEnvData entry.op with
  | some (lhsOutSort, subst), .Op rhsOp rhsLeaves, some (rhsArgSorts, rhsOutSort) =>
    let sideOk :=
      match r.side with
      | none => true
      | some ref => K.symEnvData.checkSide ref (ruleSubstToLitRadix subst)
    sideOk &&
    rhsOp.beq entry.op &&
    lhsOutSort.beq rhsOutSort &&
    matchRhsLeaves K dag subst rhsLeaves rhsArgSorts entry.args
  | _, _, _ => false

/-! ### 5.6. Single-Pass Instruction, Terminator & Block-Tree Walk (`sim_check_fun`) -/

@[inline] def optNatBeq : Option Nat → Option Nat → Bool
  | none, none => true
  | some a, some b => Nat.beq a b
  | _, _ => false

theorem optNat_eq_of_beq {a b : Option Nat} (h : optNatBeq a b = true) : a = b := by
  cases a <;> cases b <;> simp [optNatBeq] at h ⊢
  exact h

@[inline] def Callee.beq : Callee → Callee → Bool
  | .Direct f1, .Direct f2 => FunId.beq f1 f2
  | .Extern e1, .Extern e2 => ExternId.beq e1 e2
  | _, _ => false

theorem Callee.eq_of_beq {a b : Callee} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> simp [Callee.beq] at h ⊢
  · exact FunId.eq_of_beq h
  · exact ExternId.eq_of_beq h

@[inline] def TrapKind.beq : TrapKind → TrapKind → Bool
  | .Overflow, .Overflow | .Bounds, .Bounds | .DivZero, .DivZero
  | .Narrow, .Narrow | .Unreachable, .Unreachable | .Requires, .Requires => true
  | .Abort a, .Abort b => Nat.beq a.toNat b.toNat
  | _, _ => false

theorem TrapKind.eq_of_beq {a b : TrapKind} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> simp [TrapKind.beq] at h ⊢
  exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

@[inline] def TrapCode.beq (a b : TrapCode) : Bool :=
  a.kind.beq b.kind && FunId.beq a.«fun» b.«fun» && Nat.beq a.site b.site

theorem TrapCode.eq_of_beq {a b : TrapCode} (h : a.beq b = true) : a = b := by
  cases a with | mk ka fa sa =>
  cases b with | mk kb fb sb =>
  simp [TrapCode.beq] at h
  rw [TrapKind.eq_of_beq h.1.1, FunId.eq_of_beq h.1.2, h.2]

def allNodesBelow (npA : Nat) : List Nat → Bool
  | [] => true
  | p :: ps => natBlt p npA && allNodesBelow npA ps

def isIdentityNodes : Nat → Nat → List Nat → Bool
  | _, 0, [] => true
  | idx, k + 1, x :: xs => Nat.beq x idx && isIdentityNodes (idx + 1) k xs
  | _, _, _ => false

def checkParamMapArgs {A B : Dialect} (litEq : A.Val → B.Val → Bool)
    (dag : Radix (SymNode A B)) (srcIds : List Nat) (numSrcArgs : Nat) :
    List Nat → List Nat → Bool
  | [], [] => true
  | srcParamIdx :: pRest, tgtId :: tRest =>
    if natBlt srcParamIdx numSrcArgs then
      match listNth srcIds srcParamIdx with
      | none => false
      | some srcId =>
        nodesEquiv litEq dag srcId tgtId &&
        checkParamMapArgs litEq dag srcIds numSrcArgs pRest tRest
    else false
  | _, _ => false

def checkSimEdge {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (heads : Tree Nat HeadMap)
    (dSym npA nrA npB nrB litCap : Nat) (tgtSlots : Radix Nat)
    (dag : Radix (SymNode A B)) (nextLit : Nat)
    (eA : Edge A) (eB : Edge B) : Option (Radix (SymNode A B) × Nat) :=
  match heads.getNat eB.to, fa.blocks.getNat eA.to, fb.blocks.getNat eB.to with
  | some succHm, some succBlkA, some succBlkB =>
    if Nat.beq succHm.srcBlk eA.to &&
       Nat.beq eA.args.length succBlkA.params.length &&
       Nat.beq eB.args.length succBlkB.params.length &&
       Nat.beq succHm.paramNodes.length succBlkB.params.length then
      match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit eA.args with
      | none => none
      | some (srcIds, dag1, next1) =>
        match resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 eB.args with
        | none => none
        | some (tgtIds, dag2, next2) =>
          let argsOk :=
            if isIdentityNodes 0 srcIds.length succHm.paramNodes then
              nodesEquivList K.litEq dag2 srcIds tgtIds
            else
              checkParamMapArgs K.litEq dag2 srcIds srcIds.length succHm.paramNodes tgtIds
          if argsOk then
            some (dag2, next2)
          else none
    else none
  | _, _, _ => none

def checkSwitchCases {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (heads : Tree Nat HeadMap)
    (dSym npA nrA npB nrB litCap : Nat) (tgtSlots : Radix Nat) :
    Tree Nat (Edge A) → Tree Nat (Edge B) → Radix (SymNode A B) → Nat →
    Option (Radix (SymNode A B) × Nat)
  | .leaf, .leaf, dag, nextLit => some (dag, nextLit)
  | .node lA kA eA rA, .node lB kB eB rB, dag, nextLit =>
    if Nat.beq kA kB then
      match checkSwitchCases K fa fb heads dSym npA nrA npB nrB litCap tgtSlots lA lB dag nextLit with
      | none => none
      | some (dag1, next1) =>
        match checkSimEdge K fa fb heads dSym npA nrA npB nrB litCap tgtSlots dag1 next1 eA eB with
        | none => none
        | some (dag2, next2) =>
          checkSwitchCases K fa fb heads dSym npA nrA npB nrB litCap tgtSlots rA rB dag2 next2
    else none
  | _, _, _, _ => none

def checkSimTerm {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (heads : Tree Nat HeadMap) (callees : Tree FunId MachIface)
    (_bSrc _srcAt _bTgt _tgtAt dSym npA nrA npB nrB litCap : Nat)
    (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
    (termA : Term A) (termB : Term B) : Bool :=
  match termA, termB with
  | .Jump eA, .Jump eB =>
    (checkSimEdge K fa fb heads dSym npA nrA npB nrB litCap tgtSlots dag nextLit eA eB).isSome
  | .Branch condA tA fA, .Branch condB tB fB =>
    match resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit condA with
    | none => false
    | some (idA, dag1, next1) =>
      match resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 condB with
      | none => false
      | some (idB, dag2, next2) =>
        nodesEquiv K.litEq dag2 idA idB &&
        match checkSimEdge K fa fb heads dSym npA nrA npB nrB litCap tgtSlots dag2 next2 tA tB with
        | none => false
        | some (dag3, next3) =>
          (checkSimEdge K fa fb heads dSym npA nrA npB nrB litCap tgtSlots dag3 next3 fA fB).isSome
  | .Switch scrutA casesA dfltA, .Switch scrutB casesB dfltB =>
    match resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit scrutA with
    | none => false
    | some (idA, dag1, next1) =>
      match resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 scrutB with
      | none => false
      | some (idB, dag2, next2) =>
        nodesEquiv K.litEq dag2 idA idB &&
        match checkSimEdge K fa fb heads dSym npA nrA npB nrB litCap tgtSlots dag2 next2 dfltA dfltB with
        | none => false
        | some (dag3, next3) =>
          (checkSwitchCases K fa fb heads dSym npA nrA npB nrB litCap tgtSlots casesA casesB dag3 next3).isSome
  | .TailCall (.Direct gA) argsA, .TailCall (.Direct gB) argsB =>
    FunId.beq gA gB &&
    match callees.get gB with
    | none => false
    | some gi =>
      Nat.beq argsB.length gi.arity &&
      Nat.beq gi.retArity fi.retArity &&
      match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argsA with
      | none => false
      | some (idsA, dag1, next1) =>
        match resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 argsB with
        | none => false
        | some (idsB, dag2, _) =>
          nodesEquivList K.litEq dag2 idsA idsB
  | .Return retsA, .Return retsB =>
    Nat.beq retsA.length fi.retArity &&
    Nat.beq retsB.length fi.retArity &&
    match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit retsA with
    | none => false
    | some (idsA, dag1, next1) =>
      match resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 retsB with
      | none => false
      | some (idsB, dag2, _) =>
        nodesEquivList K.litEq dag2 idsA idsB
  | .Trap codeA, .Trap codeB =>
    codeA.beq codeB
  | _, _ => false

/-- Factored pure-`.Op` step helper for `walkTgtInsts` (tiny body for fast kernel β-reduction). -/
def walkTgtPureOp {A B : Dialect}
    (K : SymCorrData A B) (dTgt npB tgtCap : Nat)
    (oB : B.Op) (resTysB : List B.Ty) (entry : WalkEntry)
    (ih : Nat → Nat → List (Inst A × List A.Ty) →
      Nat → Nat → Radix Nat → Radix (SymNode A B) → Nat →
      Nat → List Nat → List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (srcAt nrA : Nat) (remA : List (Inst A × List A.Ty))
    (tgtAt nrB : Nat) (tgtSlots : Radix Nat) (dag1 : Radix (SymNode A B)) (next1 : Nat)
    (regMask' : Nat) (remKills' : List Nat) (restWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  if Nat.beq resTysB.length 1 && natBlt (npB + nrB) tgtCap then
    let ruleOrDirectOk :=
      match entry.rule with
      | none =>
        match dag1.get entry.loc.srcNode with
        | some (.op1 srcSymOp srcArgs srcOpA) =>
          srcSymOp.beq entry.op &&
          K.checkPureOpPair srcOpA oB &&
          nodesEquivList K.litEq dag1 srcArgs entry.args
        | _ => false
      | some r =>
        checkInlineRule K dag1 oB entry r
    if ruleOrDirectOk then
      let tgtSlots' := tgtSlots.putDepth dTgt (npB + nrB) entry.loc.srcNode
      ih srcAt nrA remA (tgtAt + 1) (nrB + 1) tgtSlots' dag1 next1
        regMask' remKills' restWalk remFacts
    else none
  else none

/-- Factored sync-`.Op` step helper for `walkTgtInsts`. -/
def walkTgtSyncOp {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (w : SimWitness)
    (bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap : Nat)
    (oB : B.Op) (resTysB : List B.Ty) (entry : WalkEntry)
    (ih : Nat → Nat → List (Inst A × List A.Ty) →
      Nat → Nat → Radix Nat → Radix (SymNode A B) → Nat →
      Nat → List Nat → List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (srcAt nrA : Nat) (remA : List (Inst A × List A.Ty))
    (tgtAt nrB : Nat) (tgtSlots : Radix Nat) (dag1 : Radix (SymNode A B)) (next1 : Nat)
    (regMask' : Nat) (remKills' : List Nat) (restWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  match remA, entry.rule with
  | (.Op oA argOpndsA, resTysA) :: afterA, none =>
    if Nat.beq entry.loc.srcNode (npA + nrA) &&
       (K.sym_a oA).beq entry.op &&
       Nat.beq resTysA.length resTysB.length &&
       K.checkSyncOpPair oA oB &&
       optNatBeq (lookupSiteFast fa.sites w.srcPtSite { blk := bSrc, «at» := srcAt })
                 (lookupSiteFast fb.sites w.tgtPtSite { blk := bTgt, «at» := tgtAt }) then
      match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag1 next1 argOpndsA with
      | none => none
      | some (argIdsA, dag2, next2) =>
        if nodesEquivList K.litEq dag2 argIdsA entry.args then
          match bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag2,
                bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
          | some dag3, some tgtSlots' =>
            match advancePureSrc K fa.sites w.srcPtSite bSrc bTgt dSym npA srcCap litCap
                    (srcAt + 1) (nrA + resTysA.length) dag3 next2 remFacts afterA with
            | none => none
            | some (srcAt', nrA', dag4, next3, remFacts', remA') =>
              ih srcAt' nrA' remA' (tgtAt + 1) (nrB + resTysB.length)
                tgtSlots' dag4 next3 regMask' remKills' restWalk remFacts'
          | _, _ => none
        else none
    else none
  | _, _ => none

/-- Factored `.Op` dispatcher for `walkTgtInsts`. -/
def walkTgtOp {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (w : SimWitness)
    (bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap : Nat)
    (oB : B.Op) (argOpndsB : List (Opnd B)) (resTysB : List B.Ty)
    (ih : Nat → Nat → List (Inst A × List A.Ty) →
      Nat → Nat → Radix Nat → Radix (SymNode A B) → Nat →
      Nat → List Nat → List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (srcAt nrA : Nat) (remA : List (Inst A × List A.Ty))
    (tgtAt nrB : Nat) (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
    (regMask : Nat) (remKills : List Nat) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  match remWalk with
  | [] => none
  | entry :: restWalk =>
    if !(entry.op.beq (K.sym_b oB)) then none
    else
      match stepEntryRegionFacts K entry regMask remKills,
            resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag nextLit argOpndsB with
      | some (regMask', remKills'), some (argIdsB, dag1, next1) =>
        if !(natListBeq argIdsB entry.args) then none
        else if K.isPureB oB && natBlt entry.loc.srcNode (npA + nrA) then
          walkTgtPureOp K dTgt npB tgtCap oB resTysB entry ih
            srcAt nrA remA tgtAt nrB tgtSlots dag1 next1 regMask' remKills' restWalk remFacts
        else
          walkTgtSyncOp K fa fb w bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap oB resTysB entry ih
            srcAt nrA remA tgtAt nrB tgtSlots dag1 next1 regMask' remKills' restWalk remFacts
      | _, _ => none

/-- Factored `.Call` step helper for `walkTgtInsts`. -/
def walkTgtCall {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap : Nat)
    (calleeB : Callee) (argOpndsB : List (Opnd B)) (resTysB : List B.Ty)
    (ih : Nat → Nat → List (Inst A × List A.Ty) →
      Nat → Nat → Radix Nat → Radix (SymNode A B) → Nat →
      Nat → List Nat → List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (srcAt nrA : Nat) (remA : List (Inst A × List A.Ty))
    (tgtAt nrB : Nat) (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
    (regMask : Nat) (remKills : List Nat) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  match remA, w.calls.getNat (packPt { blk := bTgt, «at» := tgtAt }) with
  | (.Call calleeA argOpndsA, resTysA) :: afterA, some cm =>
    if Pt.beq cm.tgtPt { blk := bTgt, «at» := tgtAt } &&
       Nat.beq cm.srcBlk bSrc && Nat.beq cm.srcAt srcAt &&
       calleeA.beq calleeB &&
       Nat.beq resTysA.length resTysB.length then
      match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
      | none => none
      | some (argIdsA, dag1, next1) =>
        match resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 argOpndsB with
        | none => none
        | some (argIdsB, dag2, next2) =>
          let calleeOk :=
            match calleeB with
            | .Direct g =>
              match callees.get g with
              | none => false
              | some gi =>
                Nat.beq argOpndsB.length gi.arity && Nat.beq resTysB.length gi.retArity
            | .Extern _ =>
              optNatBeq (lookupSiteFast fa.sites w.srcPtSite { blk := bSrc, «at» := srcAt })
                        (lookupSiteFast fb.sites w.tgtPtSite { blk := bTgt, «at» := tgtAt })
          if nodesEquivList K.litEq dag2 argIdsA argIdsB && calleeOk then
            match bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag2,
                  bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
            | some dag3, some tgtSlots' =>
              match advancePureSrc K fa.sites w.srcPtSite bSrc bTgt dSym npA srcCap litCap
                      (srcAt + 1) (nrA + resTysA.length) dag3 next2 remFacts afterA with
              | none => none
              | some (srcAt', nrA', dag4, next3, remFacts', remA') =>
                ih srcAt' nrA' remA' (tgtAt + 1) (nrB + resTysB.length)
                  tgtSlots' dag4 next3 regMask remKills remWalk remFacts'
            | _, _ => none
          else none
    else none
  | _, _ => none

/-- Factored `.CallInd` step helper for `walkTgtInsts`. -/
def walkTgtCallInd {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (w : SimWitness)
    (bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap : Nat)
    (fnOpndB : Opnd B) (argOpndsB : List (Opnd B)) (resTysB : List B.Ty)
    (ih : Nat → Nat → List (Inst A × List A.Ty) →
      Nat → Nat → Radix Nat → Radix (SymNode A B) → Nat →
      Nat → List Nat → List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (srcAt nrA : Nat) (remA : List (Inst A × List A.Ty))
    (tgtAt nrB : Nat) (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
    (regMask : Nat) (remKills : List Nat) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  match remA, w.calls.getNat (packPt { blk := bTgt, «at» := tgtAt }) with
  | (.CallInd fnOpndA argOpndsA, resTysA) :: afterA, some cm =>
    if Pt.beq cm.tgtPt { blk := bTgt, «at» := tgtAt } &&
       Nat.beq cm.srcBlk bSrc && Nat.beq cm.srcAt srcAt &&
       Nat.beq resTysA.length resTysB.length then
      match resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit fnOpndA with
      | none => none
      | some (fnIdA, dag1, next1) =>
        match resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 fnOpndB with
        | none => none
        | some (fnIdB, dag2, next2) =>
          match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag2 next2 argOpndsA with
          | none => none
          | some (argIdsA, dag3, next3) =>
            match resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag3 next3 argOpndsB with
            | none => none
            | some (argIdsB, dag4, next4) =>
              if nodesEquiv K.litEq dag4 fnIdA fnIdB &&
                 nodesEquivList K.litEq dag4 argIdsA argIdsB then
                match bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag4,
                      bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
                | some dag5, some tgtSlots' =>
                  match advancePureSrc K fa.sites w.srcPtSite bSrc bTgt dSym npA srcCap litCap
                          (srcAt + 1) (nrA + resTysA.length) dag5 next4 remFacts afterA with
                  | none => none
                  | some (srcAt', nrA', dag6, next5, remFacts', remA') =>
                    ih srcAt' nrA' remA' (tgtAt + 1) (nrB + resTysB.length)
                      tgtSlots' dag6 next5 regMask remKills remWalk remFacts'
                | _, _ => none
              else none
    else none
  | _, _ => none

/-- Direct `@List.rec` walk over `remB : List (Inst B × List B.Ty)` inside target block `bTgt`,
    consuming `remWalk` and `remFacts` sequentially with factored per-kind step helpers. -/
def walkTgtInsts {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap : Nat)
    (termA : Term A) (termB : Term B)
    (srcAt nrA : Nat) (remA : List (Inst A × List A.Ty))
    (tgtAt nrB : Nat) (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
    (regMask : Nat) (remKills : List Nat)
    (remWalk : List WalkEntry) (remFacts : List FactUse)
    (remB : List (Inst B × List B.Ty)) :
    Option (List WalkEntry × List FactUse) :=
  @List.rec (Inst B × List B.Ty)
    (fun _ =>
      Nat → Nat → List (Inst A × List A.Ty) →
      Nat → Nat → Radix Nat → Radix (SymNode A B) → Nat →
      Nat → List Nat →
      List WalkEntry → List FactUse →
      Option (List WalkEntry × List FactUse))
    (fun srcAt nrA remA tgtAt nrB tgtSlots dag nextLit regMask remKills remWalk remFacts =>
      match remA, remKills with
      | [], [] =>
        if checkTermRegionFacts w.regions regMask termB &&
           checkSimTerm K fa fb fi w.heads callees bSrc srcAt bTgt tgtAt
             dSym npA nrA npB nrB litCap tgtSlots dag nextLit termA termB then
          some (remWalk, remFacts)
        else none
      | _, _ => none)
    (fun headB _ ih srcAt nrA remA tgtAt nrB tgtSlots dag nextLit regMask remKills remWalk remFacts =>
      match headB with
      | (instB, resTysB) =>
        match instB with
        | .Op oB argOpndsB =>
          walkTgtOp K fa fb w bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap
            oB argOpndsB resTysB ih srcAt nrA remA tgtAt nrB tgtSlots dag nextLit regMask remKills remWalk remFacts
        | .Call calleeB argOpndsB =>
          walkTgtCall K fa fb w callees bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap
            calleeB argOpndsB resTysB ih srcAt nrA remA tgtAt nrB tgtSlots dag nextLit regMask remKills remWalk remFacts
        | .CallInd fnOpndB argOpndsB =>
          walkTgtCallInd K fa w bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap
            fnOpndB argOpndsB resTysB ih srcAt nrA remA tgtAt nrB tgtSlots dag nextLit regMask remKills remWalk remFacts)
    remB srcAt nrA remA tgtAt nrB tgtSlots dag nextLit regMask remKills remWalk remFacts

private theorem walkTgtInsts_nil {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap : Nat)
    (termA : Term A) (termB : Term B)
    (srcAt nrA : Nat) (remA : List (Inst A × List A.Ty))
    (tgtAt nrB : Nat) (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
    (regMask : Nat) (remKills : List Nat) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    walkTgtInsts K fa fb fi w callees bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap
      termA termB srcAt nrA remA tgtAt nrB tgtSlots dag nextLit regMask remKills remWalk remFacts [] =
      (match remA, remKills with
       | [], [] =>
         if checkTermRegionFacts w.regions regMask termB &&
            checkSimTerm K fa fb fi w.heads callees bSrc srcAt bTgt tgtAt
              dSym npA nrA npB nrB litCap tgtSlots dag nextLit termA termB then
           some (remWalk, remFacts)
         else none
       | _, _ => none) := rfl

private theorem walkTgtInsts_cons {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap : Nat)
    (termA : Term A) (termB : Term B)
    (srcAt nrA : Nat) (remA : List (Inst A × List A.Ty))
    (tgtAt nrB : Nat) (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
    (regMask : Nat) (remKills : List Nat) (remWalk : List WalkEntry) (remFacts : List FactUse)
    (instB : Inst B) (resTysB : List B.Ty) (restB : List (Inst B × List B.Ty)) :
    walkTgtInsts K fa fb fi w callees bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap
      termA termB srcAt nrA remA tgtAt nrB tgtSlots dag nextLit regMask remKills remWalk remFacts
      ((instB, resTysB) :: restB) =
      (match instB with
       | .Op oB argOpndsB =>
         match remWalk with
         | [] => none
         | entry :: restWalk =>
           if !(entry.op.beq (K.sym_b oB)) then none
           else
             match stepEntryRegionFacts K entry regMask remKills,
                   resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag nextLit argOpndsB with
             | some (regMask', remKills'), some (argIdsB, dag1, next1) =>
               if !(natListBeq argIdsB entry.args) then none
               else if K.isPureB oB && natBlt entry.loc.srcNode (npA + nrA) then
                 if Nat.beq resTysB.length 1 && natBlt (npB + nrB) tgtCap then
                   let ruleOrDirectOk :=
                     match entry.rule with
                     | none =>
                       match dag1.get entry.loc.srcNode with
                       | some (.op1 srcSymOp srcArgs srcOpA) =>
                         srcSymOp.beq entry.op &&
                         K.checkPureOpPair srcOpA oB &&
                         nodesEquivList K.litEq dag1 srcArgs entry.args
                       | _ => false
                     | some r =>
                       checkInlineRule K dag1 oB entry r
                   if ruleOrDirectOk then
                     let tgtSlots' := tgtSlots.putDepth dTgt (npB + nrB) entry.loc.srcNode
                     walkTgtInsts K fa fb fi w callees bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap
                       termA termB srcAt nrA remA (tgtAt + 1) (nrB + 1) tgtSlots' dag1 next1
                       regMask' remKills' restWalk remFacts restB
                   else none
                 else none
               else
                 match remA, entry.rule with
                 | (.Op oA argOpndsA, resTysA) :: afterA, none =>
                   if Nat.beq entry.loc.srcNode (npA + nrA) &&
                      (K.sym_a oA).beq entry.op &&
                      Nat.beq resTysA.length resTysB.length &&
                      K.checkSyncOpPair oA oB &&
                      optNatBeq (lookupSiteFast fa.sites w.srcPtSite { blk := bSrc, «at» := srcAt })
                                (lookupSiteFast fb.sites w.tgtPtSite { blk := bTgt, «at» := tgtAt }) then
                     match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag1 next1 argOpndsA with
                     | none => none
                     | some (argIdsA, dag2, next2) =>
                       if nodesEquivList K.litEq dag2 argIdsA entry.args then
                         match bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag2,
                               bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
                         | some dag3, some tgtSlots' =>
                           match advancePureSrc K fa.sites w.srcPtSite bSrc bTgt dSym npA srcCap litCap
                                   (srcAt + 1) (nrA + resTysA.length) dag3 next2 remFacts afterA with
                           | none => none
                           | some (srcAt', nrA', dag4, next3, remFacts', remA') =>
                             walkTgtInsts K fa fb fi w callees bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap
                               termA termB srcAt' nrA' remA' (tgtAt + 1) (nrB + resTysB.length)
                               tgtSlots' dag4 next3 regMask' remKills' restWalk remFacts' restB
                         | _, _ => none
                       else none
                   else none
                 | _, _ => none
             | _, _ => none
       | .Call calleeB argOpndsB =>
         match remA, w.calls.getNat (packPt { blk := bTgt, «at» := tgtAt }) with
         | (.Call calleeA argOpndsA, resTysA) :: afterA, some cm =>
           if Pt.beq cm.tgtPt { blk := bTgt, «at» := tgtAt } &&
              Nat.beq cm.srcBlk bSrc && Nat.beq cm.srcAt srcAt &&
              calleeA.beq calleeB &&
              Nat.beq resTysA.length resTysB.length then
             match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
             | none => none
             | some (argIdsA, dag1, next1) =>
               match resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 argOpndsB with
               | none => none
               | some (argIdsB, dag2, next2) =>
                 let calleeOk :=
                   match calleeB with
                   | .Direct g =>
                     match callees.get g with
                     | none => false
                     | some gi =>
                       Nat.beq argOpndsB.length gi.arity && Nat.beq resTysB.length gi.retArity
                   | .Extern _ =>
                     optNatBeq (lookupSiteFast fa.sites w.srcPtSite { blk := bSrc, «at» := srcAt })
                               (lookupSiteFast fb.sites w.tgtPtSite { blk := bTgt, «at» := tgtAt })
                 if nodesEquivList K.litEq dag2 argIdsA argIdsB && calleeOk then
                   match bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag2,
                         bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
                   | some dag3, some tgtSlots' =>
                     match advancePureSrc K fa.sites w.srcPtSite bSrc bTgt dSym npA srcCap litCap
                             (srcAt + 1) (nrA + resTysA.length) dag3 next2 remFacts afterA with
                     | none => none
                     | some (srcAt', nrA', dag4, next3, remFacts', remA') =>
                       walkTgtInsts K fa fb fi w callees bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap
                         termA termB srcAt' nrA' remA' (tgtAt + 1) (nrB + resTysB.length)
                         tgtSlots' dag4 next3 regMask remKills remWalk remFacts' restB
                   | _, _ => none
                 else none
           else none
         | _, _ => none
       | .CallInd fnOpndB argOpndsB =>
         match remA, w.calls.getNat (packPt { blk := bTgt, «at» := tgtAt }) with
         | (.CallInd fnOpndA argOpndsA, resTysA) :: afterA, some cm =>
           if Pt.beq cm.tgtPt { blk := bTgt, «at» := tgtAt } &&
              Nat.beq cm.srcBlk bSrc && Nat.beq cm.srcAt srcAt &&
              Nat.beq resTysA.length resTysB.length then
             match resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit fnOpndA with
             | none => none
             | some (fnIdA, dag1, next1) =>
               match resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 fnOpndB with
               | none => none
               | some (fnIdB, dag2, next2) =>
                 match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag2 next2 argOpndsA with
                 | none => none
                 | some (argIdsA, dag3, next3) =>
                   match resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag3 next3 argOpndsB with
                   | none => none
                   | some (argIdsB, dag4, next4) =>
                     if nodesEquiv K.litEq dag4 fnIdA fnIdB &&
                        nodesEquivList K.litEq dag4 argIdsA argIdsB then
                       match bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag4,
                             bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
                       | some dag5, some tgtSlots' =>
                         match advancePureSrc K fa.sites w.srcPtSite bSrc bTgt dSym npA srcCap litCap
                                 (srcAt + 1) (nrA + resTysA.length) dag5 next4 remFacts afterA with
                         | none => none
                         | some (srcAt', nrA', dag6, next5, remFacts', remA') =>
                           walkTgtInsts K fa fb fi w callees bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap
                             termA termB srcAt' nrA' remA' (tgtAt + 1) (nrB + resTysB.length)
                             tgtSlots' dag6 next5 regMask remKills remWalk remFacts' restB
                       | _, _ => none
                     else none
           else none
         | _, _ => none) := rfl

/-! ### 5.7. Zero-`Radix.putDepth` Lockstep Block Walk (Fast Path) -/

@[inline] def isSingletonList {α : Type} : List α → Bool
  | [_] => true
  | _ => false

/-- Flat single-level lockstep operand equality (zero `natBlt`, zero `np`/`nr`: bounds come from `SafeAllFuel`). -/
@[inline] def opndMatchLockstep {A B : Dialect} (litEq : A.Val → B.Val → Bool)
    (oA : Opnd A) (oB : Opnd B) : Bool :=
  match oA with
  | .Res k1 => match oB with | .Res k2 => Nat.beq k1 k2 | _ => false
  | .Param k1 => match oB with | .Param k2 => Nat.beq k1 k2 | _ => false
  | .Lit vA => match oB with | .Lit vB => litEq vA vB | _ => false

/-- Direct `@List.rec` tail loop for `opndsMatchLockstep` (zero `ite`, for `≥ 3` operands, zero `List.brecOn`). -/
def opndsMatchLockstepLoop {A B : Dialect} (litEq : A.Val → B.Val → Bool)
    (as_ : List (Opnd A)) (bs : List (Opnd B)) : Bool :=
  @List.rec (Opnd A) (fun _ => List (Opnd B) → Bool)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun a _ ih ys =>
      match ys with
      | [] => false
      | b :: bs => match opndMatchLockstep litEq a b with | true => ih bs | false => false)
    as_ bs

/-- 0/1/2-operand unrolled lockstep operand-list equality with inline operand match
    (zero `@List.rec`, zero `ite`, zero `opndMatchLockstep` unfold on binary/unary ops;
    falls back to `opndsMatchLockstepLoop` for `≥ 3` operands). -/
def opndsMatchLockstep {A B : Dialect} (litEq : A.Val → B.Val → Bool)
    (as_ : List (Opnd A)) (bs : List (Opnd B)) : Bool :=
  match as_ with
  | [] => match bs with | [] => true | _ => false
  | a0 :: as1 =>
    match bs with
    | [] => false
    | b0 :: bs1 =>
      match (match a0 with
             | .Res k1 => match b0 with | .Res k2 => Nat.beq k1 k2 | _ => false
             | .Param k1 => match b0 with | .Param k2 => Nat.beq k1 k2 | _ => false
             | .Lit vA => match b0 with | .Lit vB => litEq vA vB | _ => false) with
      | false => false
      | true =>
        match as1 with
        | [] => match bs1 with | [] => true | _ => false
        | a1 :: as2 =>
          match bs1 with
          | [] => false
          | b1 :: bs2 =>
            match (match a1 with
                   | .Res k1 => match b1 with | .Res k2 => Nat.beq k1 k2 | _ => false
                   | .Param k1 => match b1 with | .Param k2 => Nat.beq k1 k2 | _ => false
                   | .Lit vA => match b1 with | .Lit vB => litEq vA vB | _ => false) with
            | false => false
            | true =>
              match as2 with
              | [] => match bs2 with | [] => true | _ => false
              | _ => opndsMatchLockstepLoop litEq as2 bs2

/-- Tiny flat substitution list for general lockstep 1-op inline `Rule` matching (zero `Radix.putDepth`,
    zero `np`/`nr`): `optSlot = some (true, k)` for `.Param k`, `some (false, k)` for `.Res k`, `none` for `.Lit`. -/
abbrev LockSubst := List (Nat × Option (Bool × Nat) × ScalarSort × Option Nat)

def lockSubstGet (v : Nat) : LockSubst → Option (Option (Bool × Nat) × ScalarSort × Option Nat)
  | [] => none
  | (k, optSlot, sc, optC) :: rest =>
    if Nat.beq k v then some (optSlot, sc, optC) else lockSubstGet v rest

def lockSubstLookupLits (subst : LockSubst) : List Nat → Option (List Nat)
  | [] => some []
  | v :: vs =>
    match lockSubstGet v subst with
    | some (_, _, some c) =>
      match lockSubstLookupLits subst vs with
      | some cs => some (c :: cs)
      | none => none
    | _ => none

def lockSubstToLitRadix : LockSubst → Radix Nat
  | [] => .empty
  | (k, _, _, some c) :: rest => (lockSubstToLitRadix rest).putDepth 2 k c
  | (_, _, _, none) :: rest => lockSubstToLitRadix rest

@[inline] def optNatEq : Option Nat → Option Nat → Bool
  | none, none => true
  | some a, some b => Nat.beq a b
  | _, _ => false

@[inline] def optSlotEq : Option (Bool × Nat) → Option (Bool × Nat) → Bool
  | none, none => true
  | some (b1, k1), some (b2, k2) => Bool.beq b1 b2 && Nat.beq k1 k2
  | _, _ => false

/-- Direct `@List.rec` general lockstep LHS pattern matcher (zero `SymPats.brecOn`, zero `np`/`nr`). -/
def matchLockstepLhs {A B : Dialect} (K : SymCorrData A B)
    (subst : LockSubst) (pats : SymPats) (sorts : List ScalarSort) (argsA : List (Opnd A)) :
    Option LockSubst :=
  @List.rec (Opnd A) (fun _ => LockSubst → SymPats → List ScalarSort → Option LockSubst)
    (fun subst pats sorts =>
      match pats with
      | .nil => match sorts with | [] => some subst | _ => none
      | .cons _ _ => none)
    (fun opA _ ih subst pats sorts =>
      match pats with
      | .nil => none
      | .cons p ps =>
        match sorts with
        | [] => none
        | sc :: scs =>
          match p with
          | .Var v =>
            if natBlt v 256 then
              let binding : Option (Option (Bool × Nat) × Option Nat) :=
                match opA with
                | .Param k => some (some (true, k), none)
                | .Res k => some (some (false, k), none)
                | .Lit vA => match K.litSymA vA with | some c => some (none, some c) | none => none
              match binding with
              | none => none
              | some (optSlot, optC) =>
                match lockSubstGet v subst with
                | none => ih ((v, optSlot, sc, optC) :: subst) ps scs
                | some (prevSlot, prevSort, prevC) =>
                  if optSlotEq prevSlot optSlot && prevSort.beq sc && optNatEq prevC optC then
                    ih subst ps scs
                  else none
            else none
          | .Lit c =>
            match opA with
            | .Lit vA =>
              match K.litSymA vA with
              | some cNode => if Nat.beq c cNode then ih subst ps scs else none
              | none => none
            | _ => none
          | .Calc ref vars =>
            match opA with
            | .Lit vA =>
              match lockSubstLookupLits subst vars with
              | none => none
              | some argNats =>
                match K.litSymA vA with
                | none => none
                | some cNode =>
                  match K.symEnvData.calcFn ref argNats with
                  | some c => if Nat.beq c cNode then ih subst ps scs else none
                  | none => none
            | _ => none
          | .Op _ _ => none)
    argsA subst pats sorts

/-- Direct `@List.rec` general lockstep RHS pattern matcher (zero `SymPats.brecOn`, zero `np`/`nr`). -/
def matchLockstepRhs {A B : Dialect} (K : SymCorrData A B)
    (subst : LockSubst) (pats : SymPats) (sorts : List ScalarSort) (argsB : List (Opnd B)) : Bool :=
  @List.rec (Opnd B) (fun _ => SymPats → List ScalarSort → Bool)
    (fun pats sorts =>
      match pats with
      | .nil => match sorts with | [] => true | _ => false
      | .cons _ _ => false)
    (fun opB _ ih pats sorts =>
      match pats with
      | .nil => false
      | .cons p ps =>
        match sorts with
        | [] => false
        | sc :: scs =>
          let ok :=
            match p with
            | .Var v =>
              match lockSubstGet v subst with
              | none => false
              | some (optSlot, vSort, optC) =>
                vSort.subsumes sc &&
                match optSlot with
                | some (true, srcK) =>
                  match opB with | .Param k => Nat.beq k srcK | _ => false
                | some (false, srcK) =>
                  match opB with | .Res k => Nat.beq k srcK | _ => false
                | none =>
                  match opB with
                  | .Lit vB =>
                    match optC with
                    | some c =>
                      match K.litSymB vB with
                      | some cB => Nat.beq c cB && K.checkLitSortB sc vB c
                      | none => false
                    | none => false
                  | _ => false
            | .Lit c =>
              match opB with
              | .Lit vB =>
                litFitsSort sc c &&
                match K.litSymB vB with
                | some cB => Nat.beq c cB && K.checkLitSortB sc vB c
                | none => false
              | _ => false
            | .Calc ref vars =>
              match opB with
              | .Lit vB =>
                match lockSubstLookupLits subst vars with
                | none => false
                | some argNats =>
                  match K.symEnvData.calcFn ref argNats with
                  | none => false
                  | some c =>
                    litFitsSort sc c &&
                    match K.litSymB vB with
                    | some cB => Nat.beq c cB && K.checkLitSortB sc vB c
                    | none => false
              | _ => false
            | .Op _ _ => false
          if ok then ih ps scs else false)
    argsB pats sorts

/-- General lockstep 1-op inline rule fallback (arbitrary arity, literals, `Calc`, side conditions). -/
def checkLockstepRuleGeneral {A B : Dialect} (K : SymCorrData A B)
    (lhsOp rhsOp : SymOp) (lhsPats rhsPats : SymPats) (side : Option ExtRef)
    (argsA : List (Opnd A)) (argsB : List (Opnd B)) : Bool :=
  match symOpSortsData K.symEnvData lhsOp with
  | none => false
  | some (lhsArgSorts, lhsOutSort) =>
    match symOpSortsData K.symEnvData rhsOp with
    | none => false
    | some (rhsArgSorts, rhsOutSort) =>
      if lhsOutSort.beq rhsOutSort then
        match matchLockstepLhs K [] lhsPats lhsArgSorts argsA with
        | none => false
        | some subst =>
          let sideOk :=
            match side with
            | none => true
            | some ref => K.symEnvData.checkSide ref (lockSubstToLitRadix subst)
          sideOk && matchLockstepRhs K subst rhsPats rhsArgSorts argsB
      else false

/-- Check whether a binary `SymOp` has two equal input sorts (fast-pathing `.Word _ _` without `symOpSortsData` allocation). -/
@[inline] def symOpHasEqual2Sorts (env : SymEnvData) (op : SymOp) : Bool :=
  match op with
  | .Word b _ => match b with | .Shl | .Shr => false | _ => true
  | _ =>
    match symOpSortsData env op with
    | some ([s0, s1], _) => s0.beq s1
    | _ => false

/-- Fast-path + general lockstep 1-op inline rule checker:
    - Fast path for 2-variable equal-sort side-free rules (e.g. commutativity `op(v0, v1) -> op(v1, v0)`):
      ZERO `LockSubst`, ZERO `Option`/`Prod` boxing, single `symOpSortsData` lookup!
    - General `@List.rec` fallback (`checkLockstepRuleGeneral`) for all other rules. -/
def checkLockstepRule {A B : Dialect} (K : SymCorrData A B)
    (oA : A.Op) (argsA : List (Opnd A)) (oB : B.Op) (argsB : List (Opnd B)) (r : Rule) : Bool :=
  match K.supportsRuleA oA && K.supportsRuleB oB with
  | false => false
  | true =>
    match r.lhs with
    | .Op lhsOp lhsPats =>
      match r.rhs with
      | .Op rhsOp rhsPats =>
        match lhsOp.beq (K.sym_a oA) && rhsOp.beq (K.sym_b oB) with
        | false => false
        | true =>
          match r.side with
          | none =>
            match lhsPats with
            | .cons (.Var v0) (.cons (.Var v1) .nil) =>
              match rhsPats with
              | .cons (.Var w0) (.cons (.Var w1) .nil) =>
                match !(Nat.beq v0 v1) && Nat.blt v0 256 && Nat.blt v1 256 && lhsOp.beq rhsOp with
                | false => checkLockstepRuleGeneral K lhsOp rhsOp lhsPats rhsPats none argsA argsB
                | true =>
                  match argsA with
                  | a0 :: ta =>
                    match ta with
                    | a1 :: ta2 =>
                      match ta2 with
                      | [] =>
                        match argsB with
                        | b0 :: tb =>
                          match tb with
                          | b1 :: tb2 =>
                            match tb2 with
                            | [] =>
                              match symOpHasEqual2Sorts K.symEnvData lhsOp with
                              | false => checkLockstepRuleGeneral K lhsOp rhsOp lhsPats rhsPats none argsA argsB
                              | true =>
                                match (match Nat.beq w0 v0 with
                                  | true => opndMatchLockstep K.litEq a0 b0
                                  | false => match Nat.beq w0 v1 with | true => opndMatchLockstep K.litEq a1 b0 | false => false) with
                                | false => false
                                | true =>
                                  match Nat.beq w1 v0 with
                                  | true => opndMatchLockstep K.litEq a0 b1
                                  | false => match Nat.beq w1 v1 with | true => opndMatchLockstep K.litEq a1 b1 | false => false
                            | _ => false
                          | _ => false
                        | _ => false
                      | _ => false
                    | _ => false
                  | _ => false
              | _ => checkLockstepRuleGeneral K lhsOp rhsOp lhsPats rhsPats none argsA argsB
            | _ => checkLockstepRuleGeneral K lhsOp rhsOp lhsPats rhsPats none argsA argsB
          | some ref => checkLockstepRuleGeneral K lhsOp rhsOp lhsPats rhsPats (some ref) argsA argsB
      | _ => false
    | _ => false

def checkLockstepParamArgs {A B : Dialect} (litEq : A.Val → B.Val → Bool)
    (argsA : List (Opnd A)) (paramNodes : List Nat) (argsB : List (Opnd B)) : Bool :=
  @List.rec Nat (fun _ => List (Opnd B) → Bool)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun pIdx _ ih ys =>
      match ys with
      | [] => false
      | oB :: restB =>
        match listNth argsA pIdx with
        | none => false
        | some oA => match opndMatchLockstep litEq oA oB with | true => ih restB | false => false)
    paramNodes argsB

def checkLockstepEdge {A B : Dialect}
    (litEq : A.Val → B.Val → Bool) (fa : Fun A) (fb : Fun B) (heads : Tree Nat HeadMap)
    (eA : Edge A) (eB : Edge B) : Bool :=
  match simGetNatFast heads eB.to with
  | none => false
  | some succHm =>
    match simGetNatFast fa.blocks eA.to with
    | none => false
    | some succBlkA =>
      match simGetNatFast fb.blocks eB.to with
      | none => false
      | some succBlkB =>
        Nat.beq succHm.srcBlk eA.to &&
        Nat.beq eA.args.length succBlkA.params.length &&
        Nat.beq eB.args.length succBlkB.params.length &&
        Nat.beq succHm.paramNodes.length succBlkB.params.length &&
        (match isIdentityNodes 0 eA.args.length succHm.paramNodes with
         | true => opndsMatchLockstep litEq eA.args eB.args
         | false => checkLockstepParamArgs litEq eA.args succHm.paramNodes eB.args)

def checkLockstepSwitchCases {A B : Dialect}
    (litEq : A.Val → B.Val → Bool) (fa : Fun A) (fb : Fun B) (heads : Tree Nat HeadMap) :
    Tree Nat (Edge A) → Tree Nat (Edge B) → Bool
  | .leaf, .leaf => true
  | .node lA kA eA rA, .node lB kB eB rB =>
    Nat.beq kA kB &&
    checkLockstepSwitchCases litEq fa fb heads lA lB &&
    checkLockstepEdge litEq fa fb heads eA eB &&
    checkLockstepSwitchCases litEq fa fb heads rA rB
  | _, _ => false

def checkLockstepTerm {A B : Dialect}
    (litEq : A.Val → B.Val → Bool) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (heads : Tree Nat HeadMap) (callees : Tree FunId MachIface)
    (termA : Term A) (termB : Term B) : Bool :=
  match termA with
  | .Jump eA =>
    match termB with | .Jump eB => checkLockstepEdge litEq fa fb heads eA eB | _ => false
  | .Branch condA tA fA =>
    match termB with
    | .Branch condB tB fB =>
      opndMatchLockstep litEq condA condB &&
      checkLockstepEdge litEq fa fb heads tA tB &&
      checkLockstepEdge litEq fa fb heads fA fB
    | _ => false
  | .Switch scrutA casesA dfltA =>
    match termB with
    | .Switch scrutB casesB dfltB =>
      opndMatchLockstep litEq scrutA scrutB &&
      checkLockstepEdge litEq fa fb heads dfltA dfltB &&
      checkLockstepSwitchCases litEq fa fb heads casesA casesB
    | _ => false
  | .TailCall calleeA argsA =>
    match termB with
    | .TailCall calleeB argsB =>
      match calleeA with
      | .Direct gA =>
        match calleeB with
        | .Direct gB =>
          FunId.beq gA gB &&
          match callees.get gB with
          | none => false
          | some gi =>
            Nat.beq argsB.length gi.arity &&
            Nat.beq gi.retArity fi.retArity &&
            opndsMatchLockstep litEq argsA argsB
        | .Extern _ => false
      | .Extern _ => false
    | _ => false
  | .Return retsA =>
    match termB with
    | .Return retsB =>
      Nat.beq retsA.length fi.retArity &&
      Nat.beq retsB.length fi.retArity &&
      opndsMatchLockstep litEq retsA retsB
    | _ => false
  | .Trap codeA =>
    match termB with | .Trap codeB => codeA.beq codeB | _ => false

/-- Direct 1-lookup `NoTrap` site verification (`simGetNatFast fa.sites fu.site`, zero-`ite`, backed by `sitesIndexOk`). -/
def checkLockstepNoTrap {A : Dialect} (fa : Fun A) (bSrc bTgt atIdx : Nat) (remFacts : List FactUse) :
    Option (List FactUse) :=
  match remFacts with
  | [] => none
  | fu :: restF =>
    match Nat.beq fu.srcPt.blk bSrc with
    | false => none
    | true =>
      match Nat.beq fu.srcPt.«at» atIdx with
      | false => none
      | true =>
        match Nat.beq fu.tgtPt.blk bTgt with
        | false => none
        | true =>
          match simGetNatFast fa.sites fu.site with
          | none => none
          | some pt =>
            match Nat.beq pt.blk bSrc with
            | false => none
            | true =>
              match Nat.beq pt.«at» atIdx with
              | false => none
              | true => some restF

/-- Cold helper checking `.Call` in lockstep (separate definition so hot `.Op` path never substitutes into it;
    no `w.calls` lookup needed because lockstep already pairs `hdA` and `hdB` 1-to-1 at `atIdx`). -/
def checkLockstepCallCold {A B : Dialect} (litEq : A.Val → B.Val → Bool)
    (fa : Fun A) (fb : Fun B) (w : SimWitness) (callees : Tree FunId MachIface)
    (bSrc bTgt atIdx : Nat) (calleeA calleeB : Callee)
    (argsA : List (Opnd A)) (argsB : List (Opnd B)) (resTysA : List A.Ty) (resTysB : List B.Ty) : Bool :=
  calleeA.beq calleeB &&
  Nat.beq resTysA.length resTysB.length &&
  opndsMatchLockstep litEq argsA argsB &&
  match calleeB with
  | .Direct g =>
    match callees.get g with
    | none => false
    | some gi => Nat.beq argsB.length gi.arity && Nat.beq resTysB.length gi.retArity
  | .Extern _ =>
    optNatBeq (lookupSiteFast fa.sites w.srcPtSite { blk := bSrc, «at» := atIdx })
              (lookupSiteFast fb.sites w.tgtPtSite { blk := bTgt, «at» := atIdx })

/-- Cold helper checking `.CallInd` in lockstep (no `w.calls` lookup needed in lockstep). -/
def checkLockstepCallIndCold {A B : Dialect} (litEq : A.Val → B.Val → Bool)
    (fnOpndA : Opnd A) (argsA : List (Opnd A)) (fnOpndB : Opnd B) (argsB : List (Opnd B))
    (resTysA : List A.Ty) (resTysB : List B.Ty) : Bool :=
  Nat.beq resTysA.length resTysB.length &&
  opndMatchLockstep litEq fnOpndA fnOpndB &&
  opndsMatchLockstep litEq argsA argsB

/-- Cold helper checking `.sync` op in lockstep (sites + region facts). -/
def checkLockstepSyncCold {A B : Dialect} (K : SymCorrData A B) (litEq : A.Val → B.Val → Bool)
    (fa : Fun A) (fb : Fun B) (w : SimWitness) (bSrc bTgt atIdx : Nat)
    (oB : B.Op) (argsA : List (Opnd A)) (argsB : List (Opnd B))
    (resTysA : List A.Ty) (resTysB : List B.Ty) (entry : WalkEntry)
    (regMask : Nat) (remKills : List Nat) : Option (Nat × List Nat) :=
  if entry.op.beq (K.sym_b oB) &&
     Nat.beq resTysA.length resTysB.length &&
     optNatBeq (lookupSiteFast fa.sites w.srcPtSite { blk := bSrc, «at» := atIdx })
               (lookupSiteFast fb.sites w.tgtPtSite { blk := bTgt, «at» := atIdx }) &&
     opndsMatchLockstep litEq argsA argsB then
    stepEntryRegionFacts K entry regMask remKills
  else none

/-- Cold helper checking rule-rewritten pure op in lockstep (zero-`ite`, supports both `pureTotal` and `pureMayTrap`). -/
def checkLockstepRuleOpCold {A B : Dialect} (K : SymCorrData A B)
    (fa : Fun A) (bSrc bTgt atIdx : Nat)
    (oA : A.Op) (argsA : List (Opnd A)) (oB : B.Op) (argsB : List (Opnd B))
    (resTysA : List A.Ty) (resTysB : List B.Ty) (r : Rule) (remFacts : List FactUse) :
    Option (List FactUse) :=
  match K.isPureB oB && isSingletonList resTysA && isSingletonList resTysB with
  | false => none
  | true =>
    match K.opKindA oA with
    | .pureTotal =>
      match checkLockstepRule K oA argsA oB argsB r with
      | true => some remFacts
      | false => none
    | .pureMayTrap =>
      match checkLockstepNoTrap fa bSrc bTgt atIdx remFacts with
      | none => none
      | some rf' =>
        match checkLockstepRule K oA argsA oB argsB r with
        | true => some rf'
        | false => none
    | .sync => none

/-- Static per-function context packed into 1 argument for `walkLockstepStepFast`
    (keeps cold fields out of the hot instruction step's beta-reduction spine). -/
structure LockCtx (A B : Dialect) where
  K       : SymCorrData A B
  fa      : Fun A
  fb      : Fun B
  fi      : MachIface
  w       : SimWitness
  callees : Tree FunId MachIface

/-- Store-free fast-path lockstep instruction step (4-arg `@List.rec`: `atIdx, remA, remWalk, remFacts`,
    single-level flat `match`, single-match `classify`, unpacked `classify`/`litEq`, packed cold `LockCtx`). -/
def walkLockstepStepFast {A B : Dialect}
    (classify : A.Op → B.Op → PairKind) (litEq : A.Val → B.Val → Bool)
    (ctx : LockCtx A B) (bSrc bTgt regMask0 : Nat)
    (hdB : Inst B × List B.Ty)
    (ih : Nat → List (Inst A × List A.Ty) → List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (atIdx : Nat) (remA : List (Inst A × List A.Ty))
    (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  match remA with
  | [] => none
  | hdA :: restA =>
    match hdB.1 with
    | .Op oB argOpndsB =>
      match hdA.1 with
      | .Op oA argOpndsA =>
        match remWalk with
        | [] => none
        | entry :: restWalk =>
          match entry.rule with
          | none =>
            match classify oA oB with
            | .pureTotal =>
              if opndsMatchLockstep litEq argOpndsA argOpndsB then
                match hdA.2 with
                | [_] => match hdB.2 with | [_] => ih (Nat.add atIdx 1) restA restWalk remFacts | _ => none
                | _ => none
              else none
            | .pureMayTrap =>
              match checkLockstepNoTrap ctx.fa bSrc bTgt atIdx remFacts with
              | none => none
              | some rf' =>
                if opndsMatchLockstep litEq argOpndsA argOpndsB then
                  match hdA.2 with
                  | [_] => match hdB.2 with | [_] => ih (Nat.add atIdx 1) restA restWalk rf' | _ => none
                  | _ => none
                else none
            | .sync =>
              match checkLockstepSyncCold ctx.K litEq ctx.fa ctx.fb ctx.w bSrc bTgt atIdx oB argOpndsA argOpndsB hdA.2 hdB.2 entry regMask0 [] with
              | some (rm', []) =>
                if Nat.beq rm' regMask0 then ih (Nat.add atIdx 1) restA restWalk remFacts else none
              | _ => none
            | .bad => none
          | some r =>
            match checkLockstepRuleOpCold ctx.K ctx.fa bSrc bTgt atIdx oA argOpndsA oB argOpndsB hdA.2 hdB.2 r remFacts with
            | none => none
            | some rf' => ih (Nat.add atIdx 1) restA restWalk rf'
      | _ => none
    | .Call calleeB argOpndsB =>
      match hdA.1 with
      | .Call calleeA argOpndsA =>
        if checkLockstepCallCold litEq ctx.fa ctx.fb ctx.w ctx.callees bSrc bTgt atIdx calleeA calleeB argOpndsA argOpndsB hdA.2 hdB.2 then
          ih (Nat.add atIdx 1) restA remWalk remFacts
        else none
      | _ => none
    | .CallInd fnOpndB argOpndsB =>
      match hdA.1 with
      | .CallInd fnOpndA argOpndsA =>
        if checkLockstepCallIndCold litEq fnOpndA argOpndsA fnOpndB argOpndsB hdA.2 hdB.2 then
          ih (Nat.add atIdx 1) restA remWalk remFacts
        else none
      | _ => none

/-- General stateful lockstep instruction step (handles blocks with non-empty `storeKills` and mutable `regMask`). -/
def walkLockstepStepStateful {A B : Dialect}
    (classify : A.Op → B.Op → PairKind) (litEq : A.Val → B.Val → Bool)
    (ctx : LockCtx A B) (bSrc bTgt : Nat)
    (hdB : Inst B × List B.Ty)
    (ih : Nat → List (Inst A × List A.Ty) → Nat → List Nat →
      List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (atIdx : Nat) (remA : List (Inst A × List A.Ty))
    (regMask : Nat) (remKills : List Nat) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  match remA with
  | [] => none
  | hdA :: restA =>
    match hdB.1 with
    | .Op oB argOpndsB =>
      match hdA.1 with
      | .Op oA argOpndsA =>
        match remWalk with
        | [] => none
        | entry :: restWalk =>
          match entry.rule with
          | none =>
            match classify oA oB with
            | .pureTotal =>
              if opndsMatchLockstep litEq argOpndsA argOpndsB then
                match hdA.2 with
                | [_] => match hdB.2 with | [_] => ih (Nat.add atIdx 1) restA regMask remKills restWalk remFacts | _ => none
                | _ => none
              else none
            | .pureMayTrap =>
              match checkLockstepNoTrap ctx.fa bSrc bTgt atIdx remFacts with
              | none => none
              | some rf' =>
                if opndsMatchLockstep litEq argOpndsA argOpndsB then
                  match hdA.2 with
                  | [_] => match hdB.2 with | [_] => ih (Nat.add atIdx 1) restA regMask remKills restWalk rf' | _ => none
                  | _ => none
                else none
            | .sync =>
              match checkLockstepSyncCold ctx.K litEq ctx.fa ctx.fb ctx.w bSrc bTgt atIdx oB argOpndsA argOpndsB hdA.2 hdB.2 entry regMask remKills with
              | none => none
              | some (regMask', remKills') =>
                ih (Nat.add atIdx 1) restA regMask' remKills' restWalk remFacts
            | .bad => none
          | some r =>
            match checkLockstepRuleOpCold ctx.K ctx.fa bSrc bTgt atIdx oA argOpndsA oB argOpndsB hdA.2 hdB.2 r remFacts with
            | none => none
            | some rf' => ih (Nat.add atIdx 1) restA regMask remKills restWalk rf'
      | _ => none
    | .Call calleeB argOpndsB =>
      match hdA.1 with
      | .Call calleeA argOpndsA =>
        if checkLockstepCallCold litEq ctx.fa ctx.fb ctx.w ctx.callees bSrc bTgt atIdx calleeA calleeB argOpndsA argOpndsB hdA.2 hdB.2 then
          ih (Nat.add atIdx 1) restA regMask remKills remWalk remFacts
        else none
      | _ => none
    | .CallInd fnOpndB argOpndsB =>
      match hdA.1 with
      | .CallInd fnOpndA argOpndsA =>
        if checkLockstepCallIndCold litEq fnOpndA argOpndsA fnOpndB argOpndsB hdA.2 hdB.2 then
          ih (Nat.add atIdx 1) restA regMask remKills remWalk remFacts
        else none
      | _ => none

/-- Store-free fast-path `@List.rec` lockstep walk (4 accumulator args: `atIdx, remA, remWalk, remFacts`). -/
def walkLockstepInstsFast {A B : Dialect}
    (classify : A.Op → B.Op → PairKind) (litEq : A.Val → B.Val → Bool)
    (ctx : LockCtx A B) (bSrc bTgt regMask0 : Nat) (termA : Term A) (termB : Term B)
    (atIdx : Nat) (remA : List (Inst A × List A.Ty))
    (remWalk : List WalkEntry) (remFacts : List FactUse)
    (remB : List (Inst B × List B.Ty)) :
    Option (List WalkEntry × List FactUse) :=
  @List.rec (Inst B × List B.Ty)
    (fun _ =>
      Nat → List (Inst A × List A.Ty) → List WalkEntry → List FactUse →
      Option (List WalkEntry × List FactUse))
    (fun _ remA remWalk remFacts =>
      match remA with
      | [] =>
        if checkTermRegionFacts ctx.w.regions regMask0 termB &&
           checkLockstepTerm litEq ctx.fa ctx.fb ctx.fi ctx.w.heads ctx.callees termA termB then
          some (remWalk, remFacts)
        else none
      | _ => none)
    (fun headB _ ih atIdx remA remWalk remFacts =>
      walkLockstepStepFast classify litEq ctx bSrc bTgt regMask0 headB ih atIdx remA remWalk remFacts)
    remB atIdx remA remWalk remFacts

/-- Direct `@List.rec` stateful lockstep walk over `blkA.body` and `blkB.body` (handles stores & `storeKills`). -/
def walkLockstepInsts {A B : Dialect}
    (classify : A.Op → B.Op → PairKind) (litEq : A.Val → B.Val → Bool)
    (ctx : LockCtx A B) (bSrc bTgt : Nat) (termA : Term A) (termB : Term B)
    (atIdx : Nat) (remA : List (Inst A × List A.Ty))
    (regMask : Nat) (remKills : List Nat)
    (remWalk : List WalkEntry) (remFacts : List FactUse)
    (remB : List (Inst B × List B.Ty)) :
    Option (List WalkEntry × List FactUse) :=
  @List.rec (Inst B × List B.Ty)
    (fun _ =>
      Nat → List (Inst A × List A.Ty) → Nat → List Nat →
      List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (fun _ remA regMask remKills remWalk remFacts =>
      match remA with
      | [] =>
        match remKills with
        | [] =>
          if checkTermRegionFacts ctx.w.regions regMask termB &&
             checkLockstepTerm litEq ctx.fa ctx.fb ctx.fi ctx.w.heads ctx.callees termA termB then
            some (remWalk, remFacts)
          else none
        | _ => none
      | _ => none)
    (fun headB _ ih atIdx remA regMask remKills remWalk remFacts =>
      walkLockstepStepStateful classify litEq ctx bSrc bTgt headB ih atIdx remA regMask remKills remWalk remFacts)
    remB atIdx remA regMask remKills remWalk remFacts

private theorem walkLockstepInsts_nil {A B : Dialect}
    (classify : A.Op → B.Op → PairKind) (litEq : A.Val → B.Val → Bool)
    (ctx : LockCtx A B) (bSrc bTgt : Nat) (termA : Term A) (termB : Term B)
    (atIdx : Nat) (remA : List (Inst A × List A.Ty))
    (regMask : Nat) (remKills : List Nat) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    walkLockstepInsts classify litEq ctx bSrc bTgt termA termB
      atIdx remA regMask remKills remWalk remFacts [] =
      (match remA with
       | [] =>
         match remKills with
         | [] =>
           if checkTermRegionFacts ctx.w.regions regMask termB &&
              checkLockstepTerm litEq ctx.fa ctx.fb ctx.fi ctx.w.heads ctx.callees termA termB then
             some (remWalk, remFacts)
           else none
         | _ => none
       | _ => none) := rfl

private theorem walkLockstepInsts_cons {A B : Dialect}
    (classify : A.Op → B.Op → PairKind) (litEq : A.Val → B.Val → Bool)
    (ctx : LockCtx A B) (bSrc bTgt : Nat) (termA : Term A) (termB : Term B)
    (atIdx : Nat) (remA : List (Inst A × List A.Ty))
    (regMask : Nat) (remKills : List Nat) (remWalk : List WalkEntry) (remFacts : List FactUse)
    (headB : Inst B × List B.Ty) (restB : List (Inst B × List B.Ty)) :
    walkLockstepInsts classify litEq ctx bSrc bTgt termA termB
      atIdx remA regMask remKills remWalk remFacts (headB :: restB) =
      walkLockstepStepStateful classify litEq ctx bSrc bTgt headB
        (fun a rA rm rk rw rf =>
          walkLockstepInsts classify litEq ctx bSrc bTgt termA termB a rA rm rk rw rf restB)
        atIdx remA regMask remKills remWalk remFacts := rfl

private theorem walkLockstepInstsFast_to_stateful {A B : Dialect}
    {classify : A.Op → B.Op → PairKind} {litEq : A.Val → B.Val → Bool}
    {ctx : LockCtx A B} {bSrc bTgt regMask0 : Nat} {termA : Term A} {termB : Term B} :
    ∀ {remB : List (Inst B × List B.Ty)} {atIdx : Nat} {remA : List (Inst A × List A.Ty)}
      {remWalk : List WalkEntry} {remFacts : List FactUse} {res : List WalkEntry × List FactUse},
      walkLockstepInstsFast classify litEq ctx bSrc bTgt regMask0
        termA termB atIdx remA remWalk remFacts remB = some res →
      walkLockstepInsts classify litEq ctx bSrc bTgt termA termB
        atIdx remA regMask0 [] remWalk remFacts remB = some res
  | [], _, remA, _, _, _, h => by
    rw [walkLockstepInsts_nil]; exact h
  | headB :: restB, atIdx, remA, remWalk, remFacts, res, h => by
    rw [walkLockstepInsts_cons]
    change walkLockstepStepFast classify litEq ctx bSrc bTgt regMask0 headB
      (fun a rA rw rf => walkLockstepInstsFast classify litEq ctx bSrc bTgt regMask0
        termA termB a rA rw rf restB) atIdx remA remWalk remFacts = some res at h
    unfold walkLockstepStepFast at h
    unfold walkLockstepStepStateful
    cases remA with
    | nil => nomatch h
    | cons hdA restA =>
      rcases headB with ⟨instB, resTysB⟩
      rcases hdA with ⟨instA, resTysA⟩
      dsimp only at h ⊢
      cases instB with
      | Op oB argOpndsB =>
        dsimp only at h ⊢
        cases instA with
        | Call _ _ | CallInd _ _ => nomatch h
        | Op oA argOpndsA =>
          dsimp only at h ⊢
          cases remWalk with
          | nil => nomatch h
          | cons entry restWalk =>
            dsimp only at h ⊢
            cases hRule : entry.rule with
            | none =>
              rw [hRule] at h; dsimp only at h ⊢
              cases hCls : classify oA oB with
              | bad => rw [hCls] at h; nomatch h
              | pureTotal =>
                rw [hCls] at h; dsimp only at h ⊢
                split at h
                · next hc =>
                  simp only [hc, ↓reduceIte]
                  cases resTysA with
                  | nil => nomatch h
                  | cons _ tlA =>
                    cases tlA with
                    | cons _ _ => nomatch h
                    | nil =>
                      cases resTysB with
                      | nil => nomatch h
                      | cons _ tlB =>
                        cases tlB with
                        | cons _ _ => nomatch h
                        | nil => exact walkLockstepInstsFast_to_stateful h
                · nomatch h
              | pureMayTrap =>
                rw [hCls] at h; dsimp only at h ⊢
                cases hNT : checkLockstepNoTrap ctx.fa bSrc bTgt atIdx remFacts with
                | none => rw [hNT] at h; nomatch h
                | some rf' =>
                  rw [hNT] at h; dsimp only at h
                  split at h
                  · next hc =>
                    simp only [hc, ↓reduceIte]
                    cases resTysA with
                    | nil => nomatch h
                    | cons _ tlA =>
                      cases tlA with
                      | cons _ _ => nomatch h
                      | nil =>
                        cases resTysB with
                        | nil => nomatch h
                        | cons _ tlB =>
                          cases tlB with
                          | cons _ _ => nomatch h
                          | nil => exact walkLockstepInstsFast_to_stateful h
                  · nomatch h
              | sync =>
                rw [hCls] at h; dsimp only at h ⊢
                cases hSy : checkLockstepSyncCold ctx.K litEq ctx.fa ctx.fb ctx.w bSrc bTgt atIdx oB argOpndsA argOpndsB resTysA resTysB entry regMask0 [] with
                | none => rw [hSy] at h; nomatch h
                | some pr =>
                  rcases pr with ⟨rm', rk'⟩
                  rw [hSy] at h
                  cases rk' with
                  | cons _ _ => nomatch h
                  | nil =>
                    dsimp only at h
                    cases hEqRm : Nat.beq rm' regMask0 with
                    | false => rw [hEqRm] at h; nomatch h
                    | true =>
                      rw [hEqRm] at h; simp only [↓reduceIte] at h
                      have hRm : rm' = regMask0 := Nat.eq_of_beq_eq_true hEqRm
                      subst hRm; exact walkLockstepInstsFast_to_stateful h
            | some r =>
              rw [hRule] at h; dsimp only at h ⊢
              cases hROp : checkLockstepRuleOpCold ctx.K ctx.fa bSrc bTgt atIdx oA argOpndsA oB argOpndsB resTysA resTysB r remFacts with
              | none => rw [hROp] at h; nomatch h
              | some rf' => rw [hROp] at h; dsimp only at h ⊢; exact walkLockstepInstsFast_to_stateful h
      | Call calleeB argOpndsB =>
        dsimp only at h ⊢
        cases instA with
        | Op _ _ | CallInd _ _ => nomatch h
        | Call calleeA argOpndsA =>
          dsimp only at h ⊢
          split at h
          · next hc => simp only [hc, ↓reduceIte]; exact walkLockstepInstsFast_to_stateful h
          · nomatch h
      | CallInd fnOpndB argOpndsB =>
        dsimp only at h ⊢
        cases instA with
        | Op _ _ | Call _ _ => nomatch h
        | CallInd fnOpndA argOpndsA =>
          dsimp only at h ⊢
          split at h
          · next hc => simp only [hc, ↓reduceIte]; exact walkLockstepInstsFast_to_stateful h
          · nomatch h

def checkLockstepBlockWith {A B : Dialect}
    (classify : A.Op → B.Op → PairKind) (litEq : A.Val → B.Val → Bool)
    (ctx : LockCtx A B) (hm : HeadMap) (bTgt : Nat) (blkA : Block A) (blkB : Block B)
    (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  let np := blkA.params.length
  if Nat.beq blkB.params.length np && isIdentityNodes 0 np hm.paramNodes then
    match ctx.w.regions.get bTgt with
    | some rf =>
      match rf.storeKills with
      | [] =>
        walkLockstepInstsFast classify litEq ctx hm.srcBlk bTgt rf.entryMask
          blkA.term blkB.term 0 blkA.body remWalk remFacts blkB.body
      | ks =>
        walkLockstepInsts classify litEq ctx hm.srcBlk bTgt blkA.term blkB.term
          0 blkA.body rf.entryMask ks remWalk remFacts blkB.body
    | none =>
      walkLockstepInstsFast classify litEq ctx hm.srcBlk bTgt 0
        blkA.term blkB.term 0 blkA.body remWalk remFacts blkB.body
  else none

def checkLockstepBlock {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (hm : HeadMap) (bTgt : Nat) (blkA : Block A) (blkB : Block B)
    (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  checkLockstepBlockWith K.classifyPair K.litEq ⟨K, fa, fb, fi, w, callees⟩ hm bTgt blkA blkB remWalk remFacts

def checkSimBlock {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (bTgt : Nat) (blkB : Block B)
    (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  match w.heads.getNat bTgt with
  | none => none
  | some hm =>
    match fa.blocks.getNat hm.srcBlk with
    | none => none
    | some blkA =>
      if hm.lockstep then
        checkLockstepBlock K fa fb fi w callees hm bTgt blkA blkB remWalk remFacts
      else
        let npA := blkA.params.length
        let npB := blkB.params.length
        if !(Nat.beq hm.paramNodes.length npB) || !(allNodesBelow npA hm.paramNodes) then none
        else
          let srcCap := npA + countBlockRes blkA.body
          let tgtCap := npB + countBlockRes blkB.body
          let litCap := srcCap + countBlockLits blkA + countBlockLits blkB + 1
          let dSym := Radix.depthFor litCap
          let dTgt := Radix.depthFor tgtCap
          let dag0 := initSrcParamsDag (A := A) (B := B) dSym npA 0 .empty
          let tgtSlots0 := Radix.ofListDepth dTgt hm.paramNodes
          let (regMask0, storeKills0) :=
            match w.regions.get bTgt with
            | some rf => (rf.entryMask, rf.storeKills)
            | none => (0, [])
          match advancePureSrc K fa.sites w.srcPtSite hm.srcBlk bTgt dSym npA srcCap litCap
                  0 0 dag0 srcCap remFacts blkA.body with
          | none => none
          | some (srcAt1, nrA1, dag1, next1, remFacts1, remA1) =>
            walkTgtInsts K fa fb fi w callees hm.srcBlk bTgt dSym dTgt npA srcCap npB tgtCap litCap
              blkA.term blkB.term srcAt1 nrA1 remA1 0 0 tgtSlots0 dag1 next1
              regMask0 storeKills0 remWalk remFacts1 blkB.body

/-- Lockstep-only block check (zero reference to general DAG checker — minimizes NDJSON preamble). -/
def checkSimBlockLockstepOnly {A B : Dialect}
    (classify : A.Op → B.Op → PairKind) (litEq : A.Val → B.Val → Bool)
    (ctx : LockCtx A B) (bTgt : Nat) (blkB : Block B)
    (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  match ctx.w.heads.getNat bTgt with
  | none => none
  | some hm =>
    if hm.lockstep then
      match ctx.fa.blocks.getNat hm.srcBlk with
      | none => none
      | some blkA =>
        checkLockstepBlockWith classify litEq ctx hm bTgt blkA blkB remWalk remFacts
    else none

/-- Direct `@Tree.rec` in-order walk over `fb.blocks` (zero `Tree.brecOn`). -/
def walkBlocksTree {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (t : Tree Nat (Block B)) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  @Tree.rec Nat (Block B)
    (fun _ => List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (fun rw rf => some (rw, rf))
    (fun _ bTgt blkB _ ihL ihR rw rf =>
      match ihL rw rf with
      | none => none
      | some (w1, f1) =>
        match checkSimBlock K fa fb fi w callees bTgt blkB w1 f1 with
        | none => none
        | some (w2, f2) => ihR w2 f2)
    t remWalk remFacts

/-- Direct `@Tree.rec` lockstep-only block walk with explicit unpacked `classify`/`litEq`
    (zero DAG checker closure in NDJSON preamble; avoids re-projecting `K` per instruction). -/
def walkBlocksTreeLockstepWith {A B : Dialect}
    (classify : A.Op → B.Op → PairKind) (litEq : A.Val → B.Val → Bool)
    (ctx : LockCtx A B)
    (t : Tree Nat (Block B)) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  @Tree.rec Nat (Block B)
    (fun _ => List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (fun rw rf => some (rw, rf))
    (fun _ bTgt blkB _ ihL ihR rw rf =>
      match ihL rw rf with
      | none => none
      | some (w1, f1) =>
        match checkSimBlockLockstepOnly classify litEq ctx bTgt blkB w1 f1 with
        | none => none
        | some (w2, f2) => ihR w2 f2)
    t remWalk remFacts

def walkBlocksTreeLockstep {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (t : Tree Nat (Block B)) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  walkBlocksTreeLockstepWith K.classifyPair K.litEq ⟨K, fa, fb, fi, w, callees⟩ t remWalk remFacts

private theorem walkBlocksTree_leaf {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (remWalk : List WalkEntry) (remFacts : List FactUse) :
    walkBlocksTree K fa fb fi w callees .leaf remWalk remFacts = some (remWalk, remFacts) := rfl

private theorem walkBlocksTree_node {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (l : Tree Nat (Block B)) (bTgt : Nat) (blkB : Block B) (r : Tree Nat (Block B))
    (remWalk : List WalkEntry) (remFacts : List FactUse) :
    walkBlocksTree K fa fb fi w callees (.node l bTgt blkB r) remWalk remFacts =
      (match walkBlocksTree K fa fb fi w callees l remWalk remFacts with
       | none => none
       | some (w1, f1) =>
         match checkSimBlock K fa fb fi w callees bTgt blkB w1 f1 with
         | none => none
         | some (w2, f2) => walkBlocksTree K fa fb fi w callees r w2 f2) := rfl

private theorem walkBlocksTreeLockstepWith_implies {A B : Dialect}
    {K : SymCorrData A B} {fa : Fun A} {fb : Fun B} {fi : MachIface}
    {w : SimWitness} {callees : Tree FunId MachIface} :
    ∀ {t : Tree Nat (Block B)} {rw : List WalkEntry} {rf : List FactUse} {res},
      walkBlocksTreeLockstepWith K.classifyPair K.litEq ⟨K, fa, fb, fi, w, callees⟩ t rw rf = some res →
      walkBlocksTree K fa fb fi w callees t rw rf = some res
  | .leaf, _, _, _, h => h
  | .node l bTgt blkB r, rw, rf, res, h => by
    rw [walkBlocksTree_node]
    change (match walkBlocksTreeLockstepWith K.classifyPair K.litEq ⟨K, fa, fb, fi, w, callees⟩ l rw rf with
            | none => none
            | some (w1, f1) =>
              match checkSimBlockLockstepOnly K.classifyPair K.litEq ⟨K, fa, fb, fi, w, callees⟩ bTgt blkB w1 f1 with
              | none => none
              | some (w2, f2) => walkBlocksTreeLockstepWith K.classifyPair K.litEq ⟨K, fa, fb, fi, w, callees⟩ r w2 f2) = some res at h
    cases hL : walkBlocksTreeLockstepWith K.classifyPair K.litEq ⟨K, fa, fb, fi, w, callees⟩ l rw rf with
    | none => rw [hL] at h; nomatch h
    | some p1 =>
      rcases p1 with ⟨w1, f1⟩
      rw [hL] at h; dsimp only at h
      rw [walkBlocksTreeLockstepWith_implies hL]; dsimp only
      cases hB : checkSimBlockLockstepOnly K.classifyPair K.litEq ⟨K, fa, fb, fi, w, callees⟩ bTgt blkB w1 f1 with
      | none => rw [hB] at h; nomatch h
      | some p2 =>
        rcases p2 with ⟨w2, f2⟩
        rw [hB] at h; dsimp only at h
        have hBFull : checkSimBlock K fa fb fi w callees bTgt blkB w1 f1 = some (w2, f2) := by
          unfold checkSimBlockLockstepOnly at hB
          unfold checkSimBlock
          cases hHm : w.heads.getNat bTgt with
          | none => rw [hHm] at hB; nomatch hB
          | some hm =>
            rw [hHm] at hB; dsimp only at hB ⊢
            cases hLs : hm.lockstep with
            | false => rw [hLs] at hB; nomatch hB
            | true =>
              rw [hLs] at hB; simp only [↓reduceIte] at hB
              cases hA : fa.blocks.getNat hm.srcBlk with
              | none => rw [hA] at hB; nomatch hB
              | some blkA => rw [hA] at hB; dsimp only at hB ⊢; simp only [↓reduceIte]; exact hB
        rw [hBFull]; dsimp only
        exact walkBlocksTreeLockstepWith_implies h

def collectWalkRules : List WalkEntry → List Rule
  | [] => []
  | e :: es =>
    match e.rule with
    | none => collectWalkRules es
    | some r => r :: collectWalkRules es

/-- **`simCites`**:
    Collects the `FactUse`s and `Rule`s cited by `w: SimWitness`. -/
def simCites (w : SimWitness) : Cites :=
  { facts := w.facts
    rules := collectWalkRules w.walk }

/-- **`sim_check_fun`**:
    Single-pass per-function simulation checker taking pure computational `SymCorrData` ONLY
    (zero proofs, zero `DialectBoundary` instances, zero `Radix.putDepth` on lockstep blocks). -/
def sim_check_fun {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface) : Bool :=
  (!K.mayExhaustB) &&
  Nat.beq fa.arity fi.arity &&
  Nat.beq fb.arity fi.arity &&
  sitesIndexOk fa.sites w.srcPtSite &&
  sitesIndexOk fb.sites w.tgtPtSite &&
  (match w.heads.getNat fb.entry, fa.blocks.getNat fa.entry, fb.blocks.getNat fb.entry with
   | some entryHm, some entryBlkA, some entryBlkB =>
     Nat.beq entryHm.srcBlk fa.entry &&
     Nat.beq entryBlkA.params.length fi.arity &&
     Nat.beq entryBlkB.params.length fi.arity &&
     isIdentityNodes 0 fi.arity entryHm.paramNodes
   | _, _, _ => false) &&
  (match w.srcCutSet with | .leaf => true | _ => checkSimCutSets fa fb w) &&
  (match w.live with | .empty => true | _ => checkFunctionLiveness fb w.live) &&
  match walkBlocksTree K fa fb fi w callees fb.blocks w.walk w.facts with
  | some ([], []) => true
  | _ => false

/-- Lockstep-only pure-data simulation checker with explicit unpacked `classify`/`litEq`
    (zero DAG checker closure in NDJSON certificates, zero per-op `K` unfolding). -/
def sim_check_fun_lockstep_with {A B : Dialect}
    (K : SymCorrData A B) (classify : A.Op → B.Op → PairKind) (litEq : A.Val → B.Val → Bool)
    (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface) : Bool :=
  match (!K.mayExhaustB) &&
     Nat.beq fa.arity fi.arity &&
     Nat.beq fb.arity fi.arity &&
     sitesIndexOk fa.sites w.srcPtSite &&
     sitesIndexOk fb.sites w.tgtPtSite &&
     (match simGetNatFast w.heads fb.entry, simGetNatFast fa.blocks fa.entry, simGetNatFast fb.blocks fb.entry with
      | some entryHm, some entryBlkA, some entryBlkB =>
        Nat.beq entryHm.srcBlk fa.entry &&
        Nat.beq entryBlkA.params.length fi.arity &&
        Nat.beq entryBlkB.params.length fi.arity &&
        isIdentityNodes 0 fi.arity entryHm.paramNodes
      | _, _, _ => false) &&
     (match w.srcCutSet with | .leaf => true | _ => checkSimCutSets fa fb w) &&
     (match w.live with | .empty => true | _ => checkFunctionLiveness fb w.live) with
  | false => false
  | true =>
    match walkBlocksTreeLockstepWith classify litEq ⟨K, fa, fb, fi, w, callees⟩ fb.blocks w.walk w.facts with
    | some ([], []) => true
    | _ => false

def sim_check_fun_lockstep {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface) : Bool :=
  sim_check_fun_lockstep_with K K.classifyPair K.litEq fa fb fi w callees

theorem sim_check_fun_of_lockstep {A B : Dialect}
    (K : SymCorrData A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (h : sim_check_fun_lockstep K fa fb fi w callees = true) :
    sim_check_fun K fa fb fi w callees = true := by
  unfold sim_check_fun_lockstep sim_check_fun_lockstep_with at h
  simp only [simGetNatFast_eq] at h
  unfold sim_check_fun
  cases hHdr : ((!K.mayExhaustB) &&
     Nat.beq fa.arity fi.arity &&
     Nat.beq fb.arity fi.arity &&
     sitesIndexOk fa.sites w.srcPtSite &&
     sitesIndexOk fb.sites w.tgtPtSite &&
     (match w.heads.getNat fb.entry, fa.blocks.getNat fa.entry, fb.blocks.getNat fb.entry with
      | some entryHm, some entryBlkA, some entryBlkB =>
        Nat.beq entryHm.srcBlk fa.entry &&
        Nat.beq entryBlkA.params.length fi.arity &&
        Nat.beq entryBlkB.params.length fi.arity &&
        isIdentityNodes 0 fi.arity entryHm.paramNodes
      | _, _, _ => false) &&
     (match w.srcCutSet with | .leaf => true | _ => checkSimCutSets fa fb w) &&
     (match w.live with | .empty => true | _ => checkFunctionLiveness fb w.live)) with
  | false => rw [hHdr] at h; nomatch h
  | true =>
    rw [hHdr] at h; dsimp only at h
    rw [Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    cases hW : walkBlocksTreeLockstepWith K.classifyPair K.litEq ⟨K, fa, fb, fi, w, callees⟩ fb.blocks w.walk w.facts with
    | none => rw [hW] at h; nomatch h
    | some res =>
      rw [hW] at h
      rw [walkBlocksTreeLockstepWith_implies hW]
      exact h

/-! ## 6. Generic Simulation Soundness (`Sim.sound_prog`, `Sim.sound_fun`, `Sim`) -/

/-! ### 6.1. Sublist & Tree Lookup Lemmas -/

private theorem ite_opt_eq_some {α : Type} {c : Bool} {mx : Option α} {y : α}
    (h : (if c then mx else none) = some y) : c = true ∧ mx = some y := by
  cases c with
  | false => contradiction
  | true => exact ⟨rfl, h⟩

private theorem advancePureSrc_sublist {A B : Dialect}
    {K : SymCorrData A B} {sitesA : Tree Nat Pt} {srcPtSite : Tree Nat Nat}
    {bSrc bTgt dSym npA srcCap litCap : Nat}
    {srcAt nrA : Nat} {dag : Radix (SymNode A B)} {nextLit : Nat} {remFacts : List FactUse}
    {remA : List (Inst A × List A.Ty)}
    {srcAt' nrA' : Nat} {dag' : Radix (SymNode A B)} {nextLit' : Nat}
    {remFacts' : List FactUse} {remA' : List (Inst A × List A.Ty)}
    (h : advancePureSrc K sitesA srcPtSite bSrc bTgt dSym npA srcCap litCap
          srcAt nrA dag nextLit remFacts remA =
         some (srcAt', nrA', dag', nextLit', remFacts', remA')) :
    ∀ fu, fu ∈ remFacts' → fu ∈ remFacts := by
  induction remA generalizing srcAt nrA dag nextLit remFacts with
  | nil =>
    rw [advancePureSrc_nil] at h; injection h with hEq
    rcases hEq with ⟨_, _, _, _, rfl, _⟩
    exact fun _ hIn => hIn
  | cons head rest ih =>
    rcases head with ⟨instA, resTysA⟩
    cases instA with
    | Call _ _ | CallInd _ _ =>
      rw [advancePureSrc_cons] at h; dsimp only at h; injection h with hEq
      rcases hEq with ⟨_, _, _, _, rfl, _⟩
      exact fun _ hIn => hIn
    | Op oA argOpndsA =>
      rw [advancePureSrc_cons] at h; dsimp only at h
      cases hk : K.opKindA oA <;> rw [hk] at h <;> dsimp only at h
      · have h := (ite_opt_eq_some h).2
        cases hRes : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
        | none => rw [hRes] at h; contradiction
        | some triple =>
          rcases triple with ⟨argIds, dag1, next1⟩
          rw [hRes] at h; dsimp only at h
          exact ih h
      · cases remFacts with
        | nil =>
          simp at h; rcases h with ⟨_, _, _, _, rfl, _⟩; exact fun _ hIn => hIn
        | cons fu0 restF =>
          dsimp only at h
          cases hPt : Pt.beq fu0.srcPt { blk := bSrc, «at» := srcAt } with
          | false =>
            rw [hPt] at h; simp at h; rcases h with ⟨_, _, _, _, rfl, _⟩; exact fun _ hIn => hIn
          | true =>
            rw [hPt] at h; simp only [↓reduceIte] at h
            have h := (ite_opt_eq_some h).2
            cases hRes : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
            | none => rw [hRes] at h; contradiction
            | some triple =>
              rcases triple with ⟨argIds, dag1, next1⟩
              rw [hRes] at h; dsimp only at h
              intro fu hIn
              exact List.mem_cons_of_mem fu0 (ih h fu hIn)
      · simp at h; rcases h with ⟨_, _, _, _, rfl, _⟩; exact fun _ hIn => hIn

private theorem walkTgtInsts_sublist {A B : Dialect}
    {K : SymCorrData A B} {fa : Fun A} {fb : Fun B} {fi : MachIface}
    {w : SimWitness} {callees : Tree FunId MachIface}
    {bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap : Nat}
    {termA : Term A} {termB : Term B}
    {srcAt nrA : Nat} {remA : List (Inst A × List A.Ty)}
    {tgtAt nrB : Nat} {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {nextLit : Nat}
    {regMask : Nat} {remKills : List Nat}
    {remWalk : List WalkEntry} {remFacts : List FactUse}
    {remB : List (Inst B × List B.Ty)}
    {wOut : List WalkEntry} {fOut : List FactUse}
    (h : walkTgtInsts K fa fb fi w callees bSrc bTgt dSym dTgt npA srcCap npB tgtCap litCap
          termA termB srcAt nrA remA tgtAt nrB tgtSlots dag nextLit regMask remKills
          remWalk remFacts remB = some (wOut, fOut)) :
    (∀ e, e ∈ wOut → e ∈ remWalk) ∧ (∀ fu, fu ∈ fOut → fu ∈ remFacts) := by
  induction remB generalizing srcAt nrA remA tgtAt nrB tgtSlots dag nextLit regMask remKills remWalk remFacts with
  | nil =>
    rw [walkTgtInsts_nil] at h
    cases remA <;> cases remKills <;> simp at h
    rcases h with ⟨_, rfl, rfl⟩
    exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  | cons headB restB ih =>
    rcases headB with ⟨instB, resTysB⟩
    cases instB with
    | Op oB argOpndsB =>
      rw [walkTgtInsts_cons] at h; dsimp only at h
      cases remWalk with
      | nil => nomatch h
      | cons entry restWalk =>
        dsimp only at h
        split at h
        · nomatch h
        · cases hReg : stepEntryRegionFacts K entry regMask remKills with
          | none => rw [hReg] at h; nomatch h
          | some regPair =>
            rcases regPair with ⟨regMask', remKills'⟩
            cases hResB : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag nextLit argOpndsB with
            | none => rw [hReg, hResB] at h; nomatch h
            | some resBPair =>
              rcases resBPair with ⟨argIdsB, dag1, next1⟩
              rw [hReg, hResB] at h; dsimp only at h
              split at h
              · nomatch h
              · split at h
                · -- pure
                  have h := (ite_opt_eq_some h).2
                  have h := (ite_opt_eq_some h).2
                  have ⟨hwSub, hfSub⟩ := ih h
                  exact ⟨fun e he => List.mem_cons_of_mem entry (hwSub e he), hfSub⟩
                · -- sync
                  cases remA with
                  | nil => contradiction
                  | cons headA afterA =>
                    rcases headA with ⟨instA, resTysA⟩
                    cases instA with
                    | Call _ _ | CallInd _ _ => contradiction
                    | Op oA argOpndsA =>
                      cases hRule : entry.rule with
                      | some _ => rw [hRule] at h; contradiction
                      | none =>
                        rw [hRule] at h; dsimp only at h
                        have h := (ite_opt_eq_some h).2
                        cases hResA : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag1 next1 argOpndsA with
                        | none => rw [hResA] at h; contradiction
                        | some resAPair =>
                          rcases resAPair with ⟨argIdsA, dag2, next2⟩
                          rw [hResA] at h; dsimp only at h
                          have h := (ite_opt_eq_some h).2
                          cases hBO : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag2 with
                          | none => rw [hBO] at h; contradiction
                          | some dag3 =>
                            cases hBT : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
                            | none => rw [hBO, hBT] at h; contradiction
                            | some tgtSlots' =>
                              rw [hBO, hBT] at h; dsimp only at h
                              cases hAdv : advancePureSrc K fa.sites w.srcPtSite bSrc bTgt dSym npA srcCap litCap
                                  (srcAt + 1) (nrA + resTysA.length) dag3 next2 remFacts afterA with
                              | none => rw [hAdv] at h; contradiction
                              | some advTuple =>
                                rcases advTuple with ⟨sAt', nA', d4, nx3, rf', rA'⟩
                                rw [hAdv] at h; dsimp only at h
                                have ⟨hwSub, hfSub⟩ := ih h
                                have hfAdv := advancePureSrc_sublist hAdv
                                exact ⟨fun e he => List.mem_cons_of_mem entry (hwSub e he),
                                       fun fu hfu => hfAdv fu (hfSub fu hfu)⟩
    | Call calleeB argOpndsB =>
      rw [walkTgtInsts_cons] at h; dsimp only at h
      cases remA with
      | nil => contradiction
      | cons headA afterA =>
        rcases headA with ⟨instA, resTysA⟩
        cases instA with
        | Op _ _ | CallInd _ _ => contradiction
        | Call calleeA argOpndsA =>
          cases hCm : w.calls.getNat (packPt { blk := bTgt, «at» := tgtAt }) with
          | none => rw [hCm] at h; contradiction
          | some cm =>
            rw [hCm] at h; dsimp only at h
            have h := (ite_opt_eq_some h).2
            cases hRA : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
            | none => rw [hRA] at h; contradiction
            | some raPair =>
              rcases raPair with ⟨_, dag1, next1⟩
              rw [hRA] at h; dsimp only at h
              cases hRB : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 argOpndsB with
              | none => rw [hRB] at h; contradiction
              | some rbPair =>
                rcases rbPair with ⟨_, dag2, next2⟩
                rw [hRB] at h; dsimp only at h
                have h := (ite_opt_eq_some h).2
                cases hBO : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag2 with
                | none => rw [hBO] at h; contradiction
                | some dag3 =>
                  cases hBT : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
                  | none => rw [hBO, hBT] at h; contradiction
                  | some tgtSlots' =>
                    rw [hBO, hBT] at h; dsimp only at h
                    cases hAdv : advancePureSrc K fa.sites w.srcPtSite bSrc bTgt dSym npA srcCap litCap
                        (srcAt + 1) (nrA + resTysA.length) dag3 next2 remFacts afterA with
                    | none => rw [hAdv] at h; contradiction
                    | some advTuple =>
                      rcases advTuple with ⟨_, _, _, _, _, _⟩
                      rw [hAdv] at h; dsimp only at h
                      have ⟨hwSub, hfSub⟩ := ih h
                      have hfAdv := advancePureSrc_sublist hAdv
                      exact ⟨hwSub, fun fu hfu => hfAdv fu (hfSub fu hfu)⟩
    | CallInd fnOpndB argOpndsB =>
      rw [walkTgtInsts_cons] at h; dsimp only at h
      cases remA with
      | nil => contradiction
      | cons headA afterA =>
        rcases headA with ⟨instA, resTysA⟩
        cases instA with
        | Op _ _ | Call _ _ => contradiction
        | CallInd fnOpndA argOpndsA =>
          cases hCm : w.calls.getNat (packPt { blk := bTgt, «at» := tgtAt }) with
          | none => rw [hCm] at h; contradiction
          | some cm =>
            rw [hCm] at h; dsimp only at h
            have h := (ite_opt_eq_some h).2
            cases hFA : resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit fnOpndA with
            | none => rw [hFA] at h; contradiction
            | some faPair =>
              rcases faPair with ⟨_, dag1, next1⟩
              rw [hFA] at h; dsimp only at h
              cases hFB : resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 fnOpndB with
              | none => rw [hFB] at h; contradiction
              | some fbPair =>
                rcases fbPair with ⟨_, dag2, next2⟩
                rw [hFB] at h; dsimp only at h
                cases hRA : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag2 next2 argOpndsA with
                | none => rw [hRA] at h; contradiction
                | some raPair =>
                  rcases raPair with ⟨_, dag3, next3⟩
                  rw [hRA] at h; dsimp only at h
                  cases hRB : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag3 next3 argOpndsB with
                  | none => rw [hRB] at h; contradiction
                  | some rbPair =>
                    rcases rbPair with ⟨_, dag4, next4⟩
                    rw [hRB] at h; dsimp only at h
                    have h := (ite_opt_eq_some h).2
                    cases hBO : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag4 with
                    | none => rw [hBO] at h; contradiction
                    | some dag5 =>
                      cases hBT : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
                      | none => rw [hBO, hBT] at h; contradiction
                      | some tgtSlots' =>
                        rw [hBO, hBT] at h; dsimp only at h
                        cases hAdv : advancePureSrc K fa.sites w.srcPtSite bSrc bTgt dSym npA srcCap litCap
                            (srcAt + 1) (nrA + resTysA.length) dag5 next4 remFacts afterA with
                        | none => rw [hAdv] at h; contradiction
                        | some advTuple =>
                          rcases advTuple with ⟨_, _, _, _, _, _⟩
                          rw [hAdv] at h; dsimp only at h
                          have ⟨hwSub, hfSub⟩ := ih h
                          have hfAdv := advancePureSrc_sublist hAdv
                          exact ⟨hwSub, fun fu hfu => hfAdv fu (hfSub fu hfu)⟩

private theorem checkLockstepNoTrap_sublist {A : Dialect}
    {fa : Fun A} {bSrc bTgt atIdx : Nat} {remFacts rf' : List FactUse}
    (h : checkLockstepNoTrap fa bSrc bTgt atIdx remFacts = some rf') :
    ∀ fu, fu ∈ rf' → fu ∈ remFacts := by
  unfold checkLockstepNoTrap at h
  cases remFacts with
  | nil => nomatch h
  | cons fu0 restF =>
    dsimp only at h
    cases h1 : Nat.beq fu0.srcPt.blk bSrc with | false => rw [h1] at h; nomatch h | true =>
    rw [h1] at h; dsimp only at h
    cases h2 : Nat.beq fu0.srcPt.«at» atIdx with | false => rw [h2] at h; nomatch h | true =>
    rw [h2] at h; dsimp only at h
    cases h3 : Nat.beq fu0.tgtPt.blk bTgt with | false => rw [h3] at h; nomatch h | true =>
    rw [h3] at h; dsimp only at h
    cases h4 : simGetNatFast fa.sites fu0.site with | none => rw [h4] at h; nomatch h | some pt =>
    rw [h4] at h; dsimp only at h
    cases h5 : Nat.beq pt.blk bSrc with | false => rw [h5] at h; nomatch h | true =>
    rw [h5] at h; dsimp only at h
    cases h6 : Nat.beq pt.«at» atIdx with | false => rw [h6] at h; nomatch h | true =>
    rw [h6] at h; injection h with hEq; subst hEq
    exact fun fu hfu => List.mem_cons_of_mem fu0 hfu

private theorem checkLockstepRuleOpCold_sublist {A B : Dialect}
    {K : SymCorrData A B} {fa : Fun A} {bSrc bTgt atIdx : Nat}
    {oA : A.Op} {argsA : List (Opnd A)} {oB : B.Op} {argsB : List (Opnd B)}
    {resTysA : List A.Ty} {resTysB : List B.Ty} {r : Rule} {remFacts rf' : List FactUse}
    (h : checkLockstepRuleOpCold K fa bSrc bTgt atIdx oA argsA oB argsB resTysA resTysB r remFacts = some rf') :
    ∀ fu, fu ∈ rf' → fu ∈ remFacts := by
  unfold checkLockstepRuleOpCold at h
  cases hC : (K.isPureB oB && isSingletonList resTysA && isSingletonList resTysB) with
  | false => rw [hC] at h; nomatch h
  | true =>
    rw [hC] at h; dsimp only at h
    cases hK : K.opKindA oA with
    | sync => rw [hK] at h; nomatch h
    | pureTotal =>
      rw [hK] at h; dsimp only at h
      cases hR : checkLockstepRule K oA argsA oB argsB r with
      | false => rw [hR] at h; nomatch h
      | true => rw [hR] at h; injection h with hEq; subst hEq; exact fun _ hx => hx
    | pureMayTrap =>
      rw [hK] at h; dsimp only at h
      cases hNT : checkLockstepNoTrap fa bSrc bTgt atIdx remFacts with
      | none => rw [hNT] at h; nomatch h
      | some rf0 =>
        rw [hNT] at h; dsimp only at h
        cases hR : checkLockstepRule K oA argsA oB argsB r with
        | false => rw [hR] at h; nomatch h
        | true => rw [hR] at h; injection h with hEq; subst hEq; exact checkLockstepNoTrap_sublist hNT

private theorem walkLockstepInsts_sublist {A B : Dialect}
    {classify : A.Op → B.Op → PairKind} {litEq : A.Val → B.Val → Bool}
    {ctx : LockCtx A B}
    {bSrc bTgt : Nat} {termA : Term A} {termB : Term B}
    {atIdx : Nat} {remA : List (Inst A × List A.Ty)}
    {regMask : Nat} {remKills : List Nat}
    {remWalk : List WalkEntry} {remFacts : List FactUse}
    {remB : List (Inst B × List B.Ty)}
    {wOut : List WalkEntry} {fOut : List FactUse}
    (h : walkLockstepInsts classify litEq ctx bSrc bTgt termA termB
          atIdx remA regMask remKills remWalk remFacts remB = some (wOut, fOut)) :
    (∀ e, e ∈ wOut → e ∈ remWalk) ∧ (∀ fu, fu ∈ fOut → fu ∈ remFacts) := by
  induction remB generalizing atIdx remA regMask remKills remWalk remFacts with
  | nil =>
    rw [walkLockstepInsts_nil] at h
    cases remA <;> cases remKills <;> simp at h
    rcases h with ⟨_, rfl, rfl⟩
    exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  | cons headB restB ih =>
    rcases headB with ⟨instB, resTysB⟩
    rw [walkLockstepInsts_cons] at h
    unfold walkLockstepStepStateful at h
    cases remA with
    | nil => nomatch h
    | cons headA restA =>
      rcases headA with ⟨instA, resTysA⟩
      dsimp only at h
      cases instB with
      | Op oB argOpndsB =>
        dsimp only at h
        cases instA with
        | Call _ _ | CallInd _ _ => nomatch h
        | Op oA argOpndsA =>
          dsimp only at h
          cases remWalk with
          | nil => nomatch h
          | cons entry restWalk =>
            dsimp only at h
            cases hRule : entry.rule with
            | none =>
              rw [hRule] at h; dsimp only at h
              cases hCls : classify oA oB with
              | bad => rw [hCls] at h; nomatch h
              | pureTotal =>
                rw [hCls] at h; dsimp only at h
                have h := (ite_opt_eq_some h).2
                cases resTysA with
                | nil => nomatch h
                | cons _ tlA =>
                  cases tlA with
                  | cons _ _ => nomatch h
                  | nil =>
                    cases resTysB with
                    | nil => nomatch h
                    | cons _ tlB =>
                      cases tlB with
                      | cons _ _ => nomatch h
                      | nil =>
                        have ⟨hw, hf⟩ := ih h
                        exact ⟨fun e he => List.mem_cons_of_mem entry (hw e he), hf⟩
              | pureMayTrap =>
                rw [hCls] at h; dsimp only at h
                cases hNT : checkLockstepNoTrap ctx.fa bSrc bTgt atIdx remFacts with
                | none => rw [hNT] at h; nomatch h
                | some rf' =>
                  rw [hNT] at h; dsimp only at h
                  have h := (ite_opt_eq_some h).2
                  cases resTysA with
                  | nil => nomatch h
                  | cons _ tlA =>
                    cases tlA with
                    | cons _ _ => nomatch h
                    | nil =>
                      cases resTysB with
                      | nil => nomatch h
                      | cons _ tlB =>
                        cases tlB with
                        | cons _ _ => nomatch h
                        | nil =>
                          have ⟨hw, hf⟩ := ih h
                          exact ⟨fun e he => List.mem_cons_of_mem entry (hw e he),
                                 fun fu hfu => checkLockstepNoTrap_sublist hNT fu (hf fu hfu)⟩
              | sync =>
                rw [hCls] at h; dsimp only at h
                cases hSy : checkLockstepSyncCold ctx.K litEq ctx.fa ctx.fb ctx.w bSrc bTgt atIdx oB argOpndsA argOpndsB resTysA resTysB entry regMask remKills with
                | none => rw [hSy] at h; nomatch h
                | some pr =>
                  rcases pr with ⟨regMask', remKills'⟩
                  rw [hSy] at h; dsimp only at h
                  have ⟨hw, hf⟩ := ih h
                  exact ⟨fun e he => List.mem_cons_of_mem entry (hw e he), hf⟩
            | some r =>
              rw [hRule] at h; dsimp only at h
              cases hROp : checkLockstepRuleOpCold ctx.K ctx.fa bSrc bTgt atIdx oA argOpndsA oB argOpndsB resTysA resTysB r remFacts with
              | none => rw [hROp] at h; nomatch h
              | some rf' =>
                rw [hROp] at h; dsimp only at h
                have ⟨hw, hf⟩ := ih h
                exact ⟨fun e he => List.mem_cons_of_mem entry (hw e he),
                       fun fu hfu => checkLockstepRuleOpCold_sublist hROp fu (hf fu hfu)⟩
      | Call calleeB argOpndsB =>
        dsimp only at h
        cases instA with
        | Op _ _ | CallInd _ _ => nomatch h
        | Call calleeA argOpndsA =>
          dsimp only at h
          have h := (ite_opt_eq_some h).2
          exact ih h
      | CallInd fnOpndB argOpndsB =>
        dsimp only at h
        cases instA with
        | Op _ _ | Call _ _ => nomatch h
        | CallInd fnOpndA argOpndsA =>
          dsimp only at h
          have h := (ite_opt_eq_some h).2
          exact ih h

private theorem checkLockstepBlock_sublist {A B : Dialect}
    {K : SymCorrData A B} {fa : Fun A} {fb : Fun B} {fi : MachIface}
    {w : SimWitness} {callees : Tree FunId MachIface}
    {hm : HeadMap} {bTgt : Nat} {blkA : Block A} {blkB : Block B}
    {wIn fIn wOut fOut}
    (h : checkLockstepBlock K fa fb fi w callees hm bTgt blkA blkB wIn fIn = some (wOut, fOut)) :
    (∀ e, e ∈ wOut → e ∈ wIn) ∧ (∀ fu, fu ∈ fOut → fu ∈ fIn) := by
  unfold checkLockstepBlock checkLockstepBlockWith at h
  have h := (ite_opt_eq_some h).2
  cases hReg : w.regions.get bTgt with
  | none =>
    rw [hReg] at h; dsimp only at h
    exact walkLockstepInsts_sublist (walkLockstepInstsFast_to_stateful h)
  | some rf =>
    rw [hReg] at h; dsimp only at h
    cases hK : rf.storeKills with
    | nil =>
      rw [hK] at h; dsimp only at h
      exact walkLockstepInsts_sublist (walkLockstepInstsFast_to_stateful h)
    | cons k ks =>
      rw [hK] at h; dsimp only at h
      exact walkLockstepInsts_sublist h

private theorem checkSimBlock_sublist {A B : Dialect}
    {K : SymCorrData A B} {fa : Fun A} {fb : Fun B} {fi : MachIface}
    {w : SimWitness} {callees : Tree FunId MachIface}
    {bTgt : Nat} {blkB : Block B}
    {wIn fIn wOut fOut}
    (h : checkSimBlock K fa fb fi w callees bTgt blkB wIn fIn = some (wOut, fOut)) :
    (∀ e, e ∈ wOut → e ∈ wIn) ∧ (∀ fu, fu ∈ fOut → fu ∈ fIn) := by
  unfold checkSimBlock at h
  cases hHm : w.heads.getNat bTgt with
  | none => rw [hHm] at h; contradiction
  | some hm =>
    rw [hHm] at h; dsimp only at h
    cases hBA : fa.blocks.getNat hm.srcBlk with
    | none => rw [hBA] at h; contradiction
    | some blkA =>
      rw [hBA] at h; dsimp only at h
      cases hLs : hm.lockstep with
      | true =>
        rw [hLs] at h; simp only [↓reduceIte] at h
        exact checkLockstepBlock_sublist h
      | false =>
        rw [hLs] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hc : (!Nat.beq hm.paramNodes.length blkB.params.length || !allNodesBelow blkA.params.length hm.paramNodes) with
        | true => rw [hc] at h; contradiction
        | false =>
          rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hAdv : advancePureSrc K fa.sites w.srcPtSite hm.srcBlk bTgt _ _ _ _ 0 0 _ _ fIn blkA.body with
          | none => rw [hAdv] at h; contradiction
          | some advTuple =>
            rcases advTuple with ⟨_, _, _, _, _, _⟩
            rw [hAdv] at h; dsimp only at h
            have ⟨hwSub, hfSub⟩ := walkTgtInsts_sublist h
            have hfAdv := advancePureSrc_sublist hAdv
            exact ⟨hwSub, fun fu hfu => hfAdv fu (hfSub fu hfu)⟩

private theorem walkBlocksTree_sublist {A B : Dialect}
    {K : SymCorrData A B} {fa : Fun A} {fb : Fun B} {fi : MachIface}
    {w : SimWitness} {callees : Tree FunId MachIface}
    {t : Tree Nat (Block B)} {wIn fIn wOut fOut}
    (h : walkBlocksTree K fa fb fi w callees t wIn fIn = some (wOut, fOut)) :
    (∀ e, e ∈ wOut → e ∈ wIn) ∧ (∀ fu, fu ∈ fOut → fu ∈ fIn) := by
  induction t generalizing wIn fIn wOut fOut with
  | leaf =>
    rw [walkBlocksTree_leaf] at h; injection h with hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  | node l bTgt blkB r ihl ihr =>
    rw [walkBlocksTree_node] at h
    cases hL : walkBlocksTree K fa fb fi w callees l wIn fIn with
    | none => rw [hL] at h; nomatch h
    | some p1 =>
      rcases p1 with ⟨w1, f1⟩
      rw [hL] at h; dsimp only at h
      cases hB : checkSimBlock K fa fb fi w callees bTgt blkB w1 f1 with
      | none => rw [hB] at h; nomatch h
      | some p2 =>
        rcases p2 with ⟨w2, f2⟩
        rw [hB] at h; dsimp only at h
        have ⟨hw1, hf1⟩ := ihl hL
        have ⟨hw2, hf2⟩ := checkSimBlock_sublist hB
        have ⟨hw3, hf3⟩ := ihr h
        exact ⟨fun e he => hw1 e (hw2 e (hw3 e he)), fun fu hfu => hf1 fu (hf2 fu (hf3 fu hfu))⟩

private theorem walkBlocksTree_of_getNat {A B : Dialect}
    {K : SymCorrData A B} {fa : Fun A} {fb : Fun B} {fi : MachIface}
    {w : SimWitness} {callees : Tree FunId MachIface}
    {t : Tree Nat (Block B)} {wIn fIn wOut fOut} {bTgt : Nat} {blkB : Block B}
    (hWalk : walkBlocksTree K fa fb fi w callees t wIn fIn = some (wOut, fOut))
    (hGet : t.getNat bTgt = some blkB) :
    ∃ w1 f1 w2 f2,
      checkSimBlock K fa fb fi w callees bTgt blkB w1 f1 = some (w2, f2) ∧
      (∀ e, e ∈ w1 → e ∈ wIn) ∧
      (∀ fu, fu ∈ f1 → fu ∈ fIn) := by
  induction t generalizing wIn fIn wOut fOut with
  | leaf => simp [Tree.getNat, Tree.getBy] at hGet
  | node l k v r ihl ihr =>
    rw [walkBlocksTree_node] at hWalk
    cases hL : walkBlocksTree K fa fb fi w callees l wIn fIn with
    | none => rw [hL] at hWalk; nomatch hWalk
    | some p1 =>
      rcases p1 with ⟨w1, f1⟩
      rw [hL] at hWalk; dsimp only at hWalk
      cases hB : checkSimBlock K fa fb fi w callees k v w1 f1 with
      | none => rw [hB] at hWalk; nomatch hWalk
      | some p2 =>
        rcases p2 with ⟨w2, f2⟩
        rw [hB] at hWalk; dsimp only at hWalk
        simp only [Tree.getNat, Tree.getBy] at hGet
        cases hEq : Nat.beq bTgt k with
        | true =>
          rw [hEq] at hGet; simp at hGet
          have hk : bTgt = k := Nat.eq_of_beq_eq_true hEq
          subst hk; subst hGet
          have ⟨hw1, hf1⟩ := walkBlocksTree_sublist hL
          exact ⟨w1, f1, w2, f2, hB, hw1, hf1⟩
        | false =>
          rw [hEq] at hGet
          cases hLt : natBlt bTgt k with
          | true =>
            rw [hLt] at hGet
            exact ihl hL hGet
          | false =>
            rw [hLt] at hGet
            rcases ihr hWalk hGet with ⟨wa, fa', wb, fb', hBlk, hwa, hfa⟩
            have ⟨hw1, hf1⟩ := walkBlocksTree_sublist hL
            have ⟨hw2, hf2⟩ := checkSimBlock_sublist hB
            exact ⟨wa, fa', wb, fb', hBlk,
                   fun e he => hw1 e (hw2 e (hwa e he)),
                   fun fu hfu => hf1 fu (hf2 fu (hfa fu hfu))⟩

private theorem mem_collectWalkRules {ws : List WalkEntry} {e : WalkEntry} {r : Rule}
    (hMem : e ∈ ws) (hRule : e.rule = some r) :
    r ∈ collectWalkRules ws := by
  induction ws with
  | nil => nomatch hMem
  | cons x xs ih =>
    rcases List.mem_cons.mp hMem with rfl | hTail
    · simp [collectWalkRules, hRule]
    · unfold collectWalkRules
      cases x.rule with
      | none => exact ih hTail
      | some rx => exact List.mem_cons_of_mem rx (ih hTail)

private theorem instsHaveCallInd_of_suffix {D : Dialect}
    {full rem : List (Inst D × List D.Ty)}
    (hSuf : ∃ pre, full = pre ++ rem)
    {fnOp : Opnd D} {args : List (Opnd D)} {resTys : List D.Ty}
    {rest : List (Inst D × List D.Ty)}
    (hRem : rem = (.CallInd fnOp args, resTys) :: rest) :
    instsHaveCallInd full = true := by
  rcases hSuf with ⟨pre, rfl⟩
  subst hRem
  induction pre with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨inst, _⟩
    cases inst <;> simp [instsHaveCallInd, ih]

private theorem tree_any_of_getNat {V : Type}
    {t : Tree Nat V} {p : Nat → V → Bool} {key : Nat} {val : V}
    (hGet : t.getNat key = some val) (hp : p key val = true) :
    t.any p = true := by
  induction t with
  | leaf => simp [Tree.getNat, Tree.getBy] at hGet
  | node l k v r ihl ihr =>
    rw [Tree.getNat, Tree.getBy_node] at hGet
    change (match p k v with | true => true | false => match l.any p with | true => true | false => r.any p) = true
    cases hEq : Nat.beq key k with
    | true =>
      rw [hEq] at hGet; simp at hGet
      have hk := Nat.eq_of_beq_eq_true hEq
      subst hk; subst hGet
      rw [hp]
    | false =>
      rw [hEq] at hGet
      cases hP : p k v with
      | true => rfl
      | false =>
        dsimp only
        cases hLt : natBlt key k with
        | true =>
          rw [hLt] at hGet
          rw [ihl hGet]
        | false =>
          rw [hLt] at hGet
          cases l.any p with
          | true => rfl
          | false => exact ihr hGet

/-! ### 6.2. Block DAG & Environment Invariant (`BlockDagInv`) -/

def DagExtends {A B : Dialect} (d1 d2 : Radix (SymNode A B)) : Prop :=
  ∀ nid node, d1.get nid = some node → d2.get nid = some node

theorem DagExtends.refl {A B : Dialect} (d : Radix (SymNode A B)) : DagExtends d d :=
  fun _ _ h => h

theorem DagExtends.trans {A B : Dialect} {d1 d2 d3 : Radix (SymNode A B)}
    (h12 : DagExtends d1 d2) (h23 : DagExtends d2 d3) : DagExtends d1 d3 :=
  fun nid node h => h23 nid node (h12 nid node h)

structure BlockDagInv {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (K : SymCorr A B) (w : SimWitness)
    (dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat)
    (nrA nrB nextLit : Nat)
    (envA : Radix A.Val) (envB : Radix B.Val)
    (tgtSlots : Radix Nat) (dag : Radix (SymNode A B))
    (t : B.St) : Prop where
  bdDag      : Radix.BoundedDepth dSym dag
  bdTgtSlots : Radix.BoundedDepth dTgt tgtSlots
  bdEnvA     : Radix.BoundedDepth dEnvA envA
  bdEnvB     : Radix.BoundedDepth dEnvB envB
  srcCap_le  : srcCap ≤ litCap
  litCap_le  : litCap ≤ 16 ^ dSym
  srcEnv_le  : srcCap ≤ 16 ^ dEnvA
  tgtCap_le  : tgtCap ≤ 16 ^ dTgt
  tgtCap_env : tgtCap ≤ 16 ^ dEnvB
  nrA_le     : npA + nrA ≤ srcCap
  nrB_le     : npB + nrB ≤ tgtCap
  srcCap_lit : srcCap ≤ nextLit
  dag_empty_mid : ∀ j, npA + nrA ≤ j → j < srcCap → dag.get j = none
  dag_empty_hi  : ∀ j, nextLit ≤ j → dag.get j = none
  envA_populated : ∀ j, j < npA + nrA → ∃ vA, envA.get j = some vA
  dag_litA :
    ∀ nid vA optN, dag.get nid = some (.litA vA optN) →
      srcCap ≤ nid ∧ nid < nextLit ∧ optN = K.litSymA vA
  dag_litB :
    ∀ nid vB optN, dag.get nid = some (.litB vB optN) →
      srcCap ≤ nid ∧ nid < nextLit ∧ optN = K.litSymB vB
  dag_src_range :
    ∀ nid node, dag.get nid = some node →
      match node with
      | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
      | .litA _ _ | .litB _ _ => srcCap ≤ nid ∧ nid < nextLit
  dag_op1_sound :
    ∀ nid sop argIds oA,
      dag.get nid = some (.op1 sop argIds oA) →
      ∃ (vA : A.Val) (argValsA : List A.Val) (sPrev : A.St),
        nid < npA + nrA ∧
        sop = K.sym_a oA ∧
        envA.get nid = some vA ∧
        ListRel2 (fun argId argVal =>
          (argId < npA + nrA ∧ envA.get argId = some argVal) ∨
          (∃ optN, dag.get argId = some (.litA argVal optN))) argIds argValsA ∧
        A.op oA argValsA sPrev = .Next [vA] sPrev
  tgt_slot_sound :
    ∀ j, j < npB + nrB →
      ∃ (srcId : Nat) (vA : A.Val) (vB : B.Val),
        srcId < npA + nrA ∧
        tgtSlots.get j = some srcId ∧
        envA.get srcId = some vA ∧
        envB.get j = some vB ∧
        (K.inv w).valRel vA vB t

def srcNodeVal {A B : Dialect} (npA nrA : Nat) (envA : Radix A.Val) (dag : Radix (SymNode A B))
    (nid : Nat) (vA : A.Val) : Prop :=
  (nid < npA + nrA ∧ envA.get nid = some vA) ∨
  (∃ optN, dag.get nid = some (.litA vA optN))

def tgtNodeVal {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (K : SymCorr A B) (w : SimWitness) (npA nrA : Nat) (envA : Radix A.Val)
    (dag : Radix (SymNode A B)) (t : B.St) (nid : Nat) (vB : B.Val) : Prop :=
  (∃ vA, nid < npA + nrA ∧ envA.get nid = some vA ∧ (K.inv w).valRel vA vB t) ∨
  (∃ optN, dag.get nid = some (.litB vB optN))

private theorem srcNodeVal_det {A B : Dialect} {npA nrA srcCap : Nat}
    {envA : Radix A.Val} {dag : Radix (SymNode A B)}
    (hNrLe : npA + nrA ≤ srcCap)
    (hLitRange : ∀ nid vA optN, dag.get nid = some (.litA vA optN) → srcCap ≤ nid)
    {nid : Nat} {v1 v2 : A.Val}
    (h1 : srcNodeVal npA nrA envA dag nid v1)
    (h2 : srcNodeVal npA nrA envA dag nid v2) :
    v1 = v2 := by
  rcases h1 with ⟨hlt1, hE1⟩ | ⟨o1, hD1⟩ <;> rcases h2 with ⟨hlt2, hE2⟩ | ⟨o2, hD2⟩
  · rw [hE1] at hE2; injection hE2
  · exfalso; have hge := hLitRange nid v2 o2 hD2; omega
  · exfalso; have hge := hLitRange nid v1 o1 hD1; omega
  · rw [hD1] at hD2; simp at hD2; exact hD2.1

private theorem nodesEquiv_valRel {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {npA nrA srcCap : Nat} {envA : Radix A.Val} {dag : Radix (SymNode A B)} {t : B.St}
    (hNrLe : npA + nrA ≤ srcCap)
    (hSrcRange : ∀ nid node, dag.get nid = some node →
      match node with
      | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
      | .litA _ _ | .litB _ _ => srcCap ≤ nid)
    {idA idB : Nat} {vA : A.Val} {vB : B.Val}
    (hEqv : nodesEquiv K.litEq dag idA idB = true)
    (hVA : srcNodeVal npA nrA envA dag idA vA)
    (hVB : tgtNodeVal K w npA nrA envA dag t idB vB) :
    (K.inv w).valRel vA vB t := by
  unfold nodesEquiv at hEqv
  cases hIdEq : Nat.beq idA idB with
  | true =>
    have hEq : idA = idB := Nat.eq_of_beq_eq_true hIdEq
    subst hEq
    rcases hVA with ⟨hltA, hEA⟩ | ⟨oA, hDA⟩ <;> rcases hVB with ⟨vA', hltB, hEB, hRel⟩ | ⟨oB, hDB⟩
    · rw [hEA] at hEB; injection hEB with hEqV; subst hEqV; exact hRel
    · exfalso; have hge := hSrcRange idA (.litB vB oB) hDB; dsimp at hge; omega
    · exfalso; have hge := hSrcRange idA (.litA vA oA) hDA; dsimp at hge; omega
    · rw [hDA] at hDB; nomatch hDB
  | false =>
    simp [hIdEq] at hEqv
    cases hGA : dag.get idA <;> cases hGB : dag.get idB <;> simp [hGA, hGB] at hEqv
    next nA nB =>
    cases nA <;> cases nB <;> simp at hEqv
    next litVA optA litVB optB =>
    have hgeA := hSrcRange idA (.litA litVA optA) hGA; dsimp at hgeA
    have hgeB := hSrcRange idB (.litB litVB optB) hGB; dsimp at hgeB
    rcases hVA with ⟨hltA, _⟩ | ⟨_, hDA⟩
    · exfalso; omega
    · rw [hGA] at hDA; simp at hDA; rcases hDA with ⟨rfl, _⟩
      rcases hVB with ⟨_, hltB, _, _⟩ | ⟨_, hDB⟩
      · exfalso; omega
      · rw [hGB] at hDB; simp at hDB; rcases hDB with ⟨rfl, _⟩
        exact hRepr.lit_eq_sound litVA litVB t hEqv

private theorem nodesEquivList_valRel {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {npA nrA srcCap : Nat} {envA : Radix A.Val} {dag : Radix (SymNode A B)} {t : B.St}
    (hNrLe : npA + nrA ≤ srcCap)
    (hSrcRange : ∀ nid node, dag.get nid = some node →
      match node with
      | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
      | .litA _ _ | .litB _ _ => srcCap ≤ nid)
    {idsA idsB : List Nat} {valsA : List A.Val} {valsB : List B.Val}
    (hEqv : nodesEquivList K.litEq dag idsA idsB = true)
    (hVA : ListRel2 (srcNodeVal npA nrA envA dag) idsA valsA)
    (hVB : ListRel2 (tgtNodeVal K w npA nrA envA dag t) idsB valsB) :
    ListRel2 (fun xA xB => (K.inv w).valRel xA xB t) valsA valsB := by
  induction idsA generalizing idsB valsA valsB with
  | nil =>
    cases idsB <;> simp [nodesEquivList] at hEqv
    cases valsA <;> try exact False.elim hVA
    cases valsB <;> try exact False.elim hVB
    trivial
  | cons a as_ ih =>
    cases idsB with
    | nil => simp [nodesEquivList] at hEqv
    | cons b bs =>
      unfold nodesEquivList at hEqv
      cases hHead : nodesEquiv K.litEq dag a b with
      | false => simp [hHead] at hEqv
      | true =>
        simp [hHead] at hEqv
        cases valsA with
        | nil => exact False.elim hVA
        | cons va vas =>
          cases valsB with
          | nil => exact False.elim hVB
          | cons vb vbs =>
            exact ⟨nodesEquiv_valRel hRepr hNrLe hSrcRange hHead hVA.1 hVB.1,
                   ih hEqv hVA.2 hVB.2⟩

theorem ListRel2.length_eq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel2 R xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons _ xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons _ ys => simp [ih h.2]

private theorem liftSrcArgs_ext {A B : Dialect}
    {npA nrA : Nat} {envA : Radix A.Val} {d1 d2 : Radix (SymNode A B)}
    (hExt : DagExtends d1 d2) :
    ∀ {ids : List Nat} {vals : List A.Val},
      ListRel2 (fun argId argVal =>
        (argId < npA + nrA ∧ envA.get argId = some argVal) ∨
        (∃ optN, d1.get argId = some (.litA argVal optN))) ids vals →
      ListRel2 (fun argId argVal =>
        (argId < npA + nrA ∧ envA.get argId = some argVal) ∨
        (∃ optN, d2.get argId = some (.litA argVal optN))) ids vals
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | aid :: _, _ :: _, ⟨hHead, hTail⟩ =>
    ⟨match hHead with
     | Or.inl hS => Or.inl hS
     | Or.inr ⟨optN, hL⟩ => Or.inr ⟨optN, hExt aid _ hL⟩,
     liftSrcArgs_ext hExt hTail⟩

private theorem BlockDagInv.allocLitA {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat}
    {nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (vA : A.Val) (hLt : nextLit < litCap) :
    let dag' := dag.putDepth dSym nextLit (.litA vA (K.litSymA vA))
    BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
      nrA nrB (nextLit + 1) envA envB tgtSlots dag' t ∧
    DagExtends dag dag' ∧
    dag'.get nextLit = some (.litA vA (K.litSymA vA)) := by
  dsimp only
  have hPow : nextLit < 16 ^ dSym := Nat.lt_of_lt_of_le hLt hInv.litCap_le
  have hSelf : (dag.putDepth dSym nextLit (.litA vA (K.litSymA vA))).get nextLit =
      some (.litA vA (K.litSymA vA)) :=
    Radix.get_putDepth_self dSym dag nextLit _ hPow
  have hExt : DagExtends dag (dag.putDepth dSym nextLit (.litA vA (K.litSymA vA))) := by
    intro nid node hGet
    have hne : nid ≠ nextLit := by
      intro hEq; subst hEq
      rw [hInv.dag_empty_hi nid (Nat.le_refl nid)] at hGet; nomatch hGet
    rw [Radix.get_putDepth_ne dSym dag nextLit nid _ hInv.bdDag hPow hne]
    exact hGet
  refine ⟨?_, hExt, hSelf⟩
  refine
    { bdDag := Radix.boundedDepth_putDepth dSym dag nextLit _ hInv.bdDag
      bdTgtSlots := hInv.bdTgtSlots
      bdEnvA := hInv.bdEnvA
      bdEnvB := hInv.bdEnvB
      srcCap_le := hInv.srcCap_le
      litCap_le := hInv.litCap_le
      srcEnv_le := hInv.srcEnv_le
      tgtCap_le := hInv.tgtCap_le
      tgtCap_env := hInv.tgtCap_env
      nrA_le := hInv.nrA_le
      nrB_le := hInv.nrB_le
      srcCap_lit := Nat.le_succ_of_le hInv.srcCap_lit
      dag_empty_mid := by
        intro j hge hltS
        have hne : j ≠ nextLit := by have := hInv.srcCap_lit; omega
        rw [Radix.get_putDepth_ne dSym dag nextLit j _ hInv.bdDag hPow hne]
        exact hInv.dag_empty_mid j hge hltS
      dag_empty_hi := by
        intro j hge
        have hne : j ≠ nextLit := by omega
        rw [Radix.get_putDepth_ne dSym dag nextLit j _ hInv.bdDag hPow hne]
        exact hInv.dag_empty_hi j (by omega)
      envA_populated := hInv.envA_populated
      dag_litA := by
        intro nid v0 opt0 hG
        by_cases hEq : nid = nextLit
        · subst hEq; rw [hSelf] at hG; simp at hG; rcases hG with ⟨rfl, rfl⟩
          exact ⟨hInv.srcCap_lit, Nat.lt_succ_self _, rfl⟩
        · rw [Radix.get_putDepth_ne dSym dag nextLit nid _ hInv.bdDag hPow hEq] at hG
          have ⟨h1, h2, h3⟩ := hInv.dag_litA nid v0 opt0 hG
          exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
      dag_litB := by
        intro nid v0 opt0 hG
        by_cases hEq : nid = nextLit
        · subst hEq; rw [hSelf] at hG; nomatch hG
        · rw [Radix.get_putDepth_ne dSym dag nextLit nid _ hInv.bdDag hPow hEq] at hG
          have ⟨h1, h2, h3⟩ := hInv.dag_litB nid v0 opt0 hG
          exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
      dag_src_range := by
        intro nid node hG
        by_cases hEq : nid = nextLit
        · subst hEq; rw [hSelf] at hG; injection hG with hn; subst hn
          exact ⟨hInv.srcCap_lit, Nat.lt_succ_self _⟩
        · rw [Radix.get_putDepth_ne dSym dag nextLit nid _ hInv.bdDag hPow hEq] at hG
          have hR := hInv.dag_src_range nid node hG
          cases node <;> first | exact hR | exact ⟨hR.1, Nat.lt_succ_of_lt hR.2⟩
      dag_op1_sound := by
        intro nid sop argIds oA hG
        have hne : nid ≠ nextLit := by
          intro hEq; subst hEq; rw [hSelf] at hG; nomatch hG
        rw [Radix.get_putDepth_ne dSym dag nextLit nid _ hInv.bdDag hPow hne] at hG
        rcases hInv.dag_op1_sound nid sop argIds oA hG with
          ⟨vOut, argVals, sPrev, hIdLt, hSop, hEnvOut, hArgsRel, hOpStep⟩
        exact ⟨vOut, argVals, sPrev, hIdLt, hSop, hEnvOut, liftSrcArgs_ext hExt hArgsRel, hOpStep⟩
      tgt_slot_sound := hInv.tgt_slot_sound }

private theorem BlockDagInv.allocLitB {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat}
    {nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (vB : B.Val) (hLt : nextLit < litCap) :
    let dag' := dag.putDepth dSym nextLit (.litB vB (K.litSymB vB))
    BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
      nrA nrB (nextLit + 1) envA envB tgtSlots dag' t ∧
    DagExtends dag dag' ∧
    dag'.get nextLit = some (.litB vB (K.litSymB vB)) := by
  dsimp only
  have hPow : nextLit < 16 ^ dSym := Nat.lt_of_lt_of_le hLt hInv.litCap_le
  have hSelf : (dag.putDepth dSym nextLit (.litB vB (K.litSymB vB))).get nextLit =
      some (.litB vB (K.litSymB vB)) :=
    Radix.get_putDepth_self dSym dag nextLit _ hPow
  have hExt : DagExtends dag (dag.putDepth dSym nextLit (.litB vB (K.litSymB vB))) := by
    intro nid node hGet
    have hne : nid ≠ nextLit := by
      intro hEq; subst hEq
      rw [hInv.dag_empty_hi nid (Nat.le_refl nid)] at hGet; nomatch hGet
    rw [Radix.get_putDepth_ne dSym dag nextLit nid _ hInv.bdDag hPow hne]
    exact hGet
  refine ⟨?_, hExt, hSelf⟩
  refine
    { bdDag := Radix.boundedDepth_putDepth dSym dag nextLit _ hInv.bdDag
      bdTgtSlots := hInv.bdTgtSlots
      bdEnvA := hInv.bdEnvA
      bdEnvB := hInv.bdEnvB
      srcCap_le := hInv.srcCap_le
      litCap_le := hInv.litCap_le
      srcEnv_le := hInv.srcEnv_le
      tgtCap_le := hInv.tgtCap_le
      tgtCap_env := hInv.tgtCap_env
      nrA_le := hInv.nrA_le
      nrB_le := hInv.nrB_le
      srcCap_lit := Nat.le_succ_of_le hInv.srcCap_lit
      dag_empty_mid := by
        intro j hge hltS
        have hne : j ≠ nextLit := by have := hInv.srcCap_lit; omega
        rw [Radix.get_putDepth_ne dSym dag nextLit j _ hInv.bdDag hPow hne]
        exact hInv.dag_empty_mid j hge hltS
      dag_empty_hi := by
        intro j hge
        have hne : j ≠ nextLit := by omega
        rw [Radix.get_putDepth_ne dSym dag nextLit j _ hInv.bdDag hPow hne]
        exact hInv.dag_empty_hi j (by omega)
      envA_populated := hInv.envA_populated
      dag_litA := by
        intro nid v0 opt0 hG
        by_cases hEq : nid = nextLit
        · subst hEq; rw [hSelf] at hG; nomatch hG
        · rw [Radix.get_putDepth_ne dSym dag nextLit nid _ hInv.bdDag hPow hEq] at hG
          have ⟨h1, h2, h3⟩ := hInv.dag_litA nid v0 opt0 hG
          exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
      dag_litB := by
        intro nid v0 opt0 hG
        by_cases hEq : nid = nextLit
        · subst hEq; rw [hSelf] at hG; simp at hG; rcases hG with ⟨rfl, rfl⟩
          exact ⟨hInv.srcCap_lit, Nat.lt_succ_self _, rfl⟩
        · rw [Radix.get_putDepth_ne dSym dag nextLit nid _ hInv.bdDag hPow hEq] at hG
          have ⟨h1, h2, h3⟩ := hInv.dag_litB nid v0 opt0 hG
          exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
      dag_src_range := by
        intro nid node hG
        by_cases hEq : nid = nextLit
        · subst hEq; rw [hSelf] at hG; injection hG with hn; subst hn
          exact ⟨hInv.srcCap_lit, Nat.lt_succ_self _⟩
        · rw [Radix.get_putDepth_ne dSym dag nextLit nid _ hInv.bdDag hPow hEq] at hG
          have hR := hInv.dag_src_range nid node hG
          cases node <;> first | exact hR | exact ⟨hR.1, Nat.lt_succ_of_lt hR.2⟩
      dag_op1_sound := by
        intro nid sop argIds oA hG
        have hne : nid ≠ nextLit := by
          intro hEq; subst hEq; rw [hSelf] at hG; nomatch hG
        rw [Radix.get_putDepth_ne dSym dag nextLit nid _ hInv.bdDag hPow hne] at hG
        rcases hInv.dag_op1_sound nid sop argIds oA hG with
          ⟨vOut, argVals, sPrev, hIdLt, hSop, hEnvOut, hArgsRel, hOpStep⟩
        exact ⟨vOut, argVals, sPrev, hIdLt, hSop, hEnvOut, liftSrcArgs_ext hExt hArgsRel, hOpStep⟩
      tgt_slot_sound := hInv.tgt_slot_sound }

private theorem srcNodeVal_mono_lit {A B : Dialect}
    {npA nrA : Nat} {envA : Radix A.Val} {d1 d2 : Radix (SymNode A B)}
    (hExt : DagExtends d1 d2) {nid : Nat} {vA : A.Val}
    (h : srcNodeVal npA nrA envA d1 nid vA) :
    srcNodeVal npA nrA envA d2 nid vA := by
  rcases h with hSlot | ⟨optN, hLit⟩
  · exact Or.inl hSlot
  · exact Or.inr ⟨optN, hExt nid _ hLit⟩

private theorem tgtNodeVal_mono_lit {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {npA nrA : Nat} {envA : Radix A.Val} {d1 d2 : Radix (SymNode A B)} {t : B.St}
    (hExt : DagExtends d1 d2) {nid : Nat} {vB : B.Val}
    (h : tgtNodeVal K w npA nrA envA d1 t nid vB) :
    tgtNodeVal K w npA nrA envA d2 t nid vB := by
  rcases h with hSlot | ⟨optN, hLit⟩
  · exact Or.inl hSlot
  · exact Or.inr ⟨optN, hExt nid _ hLit⟩

private theorem srcNodeValList_mono_lit {A B : Dialect}
    {npA nrA : Nat} {envA : Radix A.Val} {d1 d2 : Radix (SymNode A B)}
    (hExt : DagExtends d1 d2) :
    ∀ {ids : List Nat} {vs : List A.Val},
      ListRel2 (srcNodeVal npA nrA envA d1) ids vs →
      ListRel2 (srcNodeVal npA nrA envA d2) ids vs
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨srcNodeVal_mono_lit hExt h1, srcNodeValList_mono_lit hExt h2⟩

private theorem tgtNodeValList_mono_lit {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {npA nrA : Nat} {envA : Radix A.Val} {d1 d2 : Radix (SymNode A B)} {t : B.St}
    (hExt : DagExtends d1 d2) :
    ∀ {ids : List Nat} {vs : List B.Val},
      ListRel2 (tgtNodeVal K w npA nrA envA d1 t) ids vs →
      ListRel2 (tgtNodeVal K w npA nrA envA d2 t) ids vs
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨tgtNodeVal_mono_lit hExt h1, tgtNodeValList_mono_lit hExt h2⟩

private theorem resolveSrcOpnd_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat}
    {nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    {opndA : Opnd A} {idA : Nat} {dag' : Radix (SymNode A B)} {nextLit' : Nat}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (hRes : resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit opndA =
            some (idA, dag', nextLit')) :
    ∃ vA : A.Val,
      evalOpnd npA nrA envA opndA = some vA ∧
      srcNodeVal npA nrA envA dag' idA vA ∧
      DagExtends dag dag' ∧
      BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
        nrA nrB nextLit' envA envB tgtSlots dag' t := by
  cases opndA with
  | Param k =>
    unfold resolveSrcOpnd at hRes
    cases hk : natBlt k npA <;> simp [hk] at hRes
    rcases hRes with ⟨rfl, rfl, rfl⟩
    have hkLt : k < npA := natBlt_eq_true.mp hk
    rcases hInv.envA_populated k (by omega) with ⟨vA, hGetA⟩
    refine ⟨vA, ?_, Or.inl ⟨by omega, hGetA⟩, DagExtends.refl dag, hInv⟩
    simp [evalOpnd, hk, hGetA]
  | Res k =>
    unfold resolveSrcOpnd at hRes
    cases hk : natBlt k nrA <;> simp [hk] at hRes
    rcases hRes with ⟨rfl, rfl, rfl⟩
    have hkLt : k < nrA := natBlt_eq_true.mp hk
    rcases hInv.envA_populated (npA + k) (by omega) with ⟨vA, hGetA⟩
    refine ⟨vA, ?_, Or.inl ⟨by omega, hGetA⟩, DagExtends.refl dag, hInv⟩
    simp [evalOpnd, hk, hGetA]
  | Lit vA =>
    unfold resolveSrcOpnd at hRes
    cases hLt : natBlt nextLit litCap <;> simp [hLt] at hRes
    rcases hRes with ⟨rfl, rfl, rfl⟩
    have ⟨hInv', hExt, hSelf⟩ := hInv.allocLitA vA (natBlt_eq_true.mp hLt)
    exact ⟨vA, rfl, Or.inr ⟨K.litSymA vA, hSelf⟩, hExt, hInv'⟩

private theorem resolveSrcOpnds_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat}
    {nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    {opndsA : List (Opnd A)} {idsA : List Nat} {dag' : Radix (SymNode A B)} {nextLit' : Nat}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (hRes : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit opndsA =
            some (idsA, dag', nextLit')) :
    ∃ valsA : List A.Val,
      evalOpnds npA nrA envA opndsA = some valsA ∧
      ListRel2 (srcNodeVal npA nrA envA dag') idsA valsA ∧
      DagExtends dag dag' ∧
      BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
        nrA nrB nextLit' envA envB tgtSlots dag' t := by
  induction opndsA generalizing idsA dag nextLit with
  | nil =>
    simp [resolveSrcOpnds] at hRes
    rcases hRes with ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl, trivial, DagExtends.refl dag, hInv⟩
  | cons o os ih =>
    change (match resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit o with
      | none => none
      | some (nid, dag1, next1) =>
        match resolveSrcOpnds K.litSymA dSym npA nrA litCap dag1 next1 os with
        | none => none
        | some (ids, dag2, next2) => some (nid :: ids, dag2, next2)) = some (idsA, dag', nextLit') at hRes
    cases h1 : resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit o with
    | none => rw [h1] at hRes; nomatch hRes
    | some p1 =>
      rcases p1 with ⟨id1, dag1, next1⟩
      rw [h1] at hRes; dsimp only at hRes
      cases h2 : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag1 next1 os with
      | none => rw [h2] at hRes; nomatch hRes
      | some p2 =>
        rcases p2 with ⟨ids2, dag2, next2⟩
        rw [h2] at hRes; simp at hRes
        rcases hRes with ⟨rfl, rfl, rfl⟩
        rcases resolveSrcOpnd_sound hInv h1 with ⟨v1, hEv1, hVal1, hExt1, hInv1⟩
        rcases ih hInv1 h2 with ⟨vs2, hEv2, hVals2, hExt2, hInv2⟩
        refine ⟨v1 :: vs2, ?_, ⟨srcNodeVal_mono_lit hExt2 hVal1, hVals2⟩, DagExtends.trans hExt1 hExt2, hInv2⟩
        simp [evalOpnds, hEv1, hEv2]

private theorem resolveTgtOpnd_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat}
    {nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    {opndB : Opnd B} {idB : Nat} {dag' : Radix (SymNode A B)} {nextLit' : Nat}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (hRes : resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag nextLit opndB =
            some (idB, dag', nextLit')) :
    ∃ vB : B.Val,
      evalOpnd npB nrB envB opndB = some vB ∧
      tgtNodeVal K w npA nrA envA dag' t idB vB ∧
      DagExtends dag dag' ∧
      BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
        nrA nrB nextLit' envA envB tgtSlots dag' t := by
  cases opndB with
  | Param k =>
    unfold resolveTgtOpnd at hRes
    cases hk : natBlt k npB <;> simp [hk] at hRes
    have hkLt : k < npB := natBlt_eq_true.mp hk
    rcases hInv.tgt_slot_sound k (by omega) with ⟨srcId, vA, vB, hSrcLt, hSlot, hEnvA, hEnvB, hRel⟩
    rw [hSlot] at hRes; simp at hRes
    rcases hRes with ⟨rfl, rfl, rfl⟩
    refine ⟨vB, ?_, Or.inl ⟨vA, hSrcLt, hEnvA, hRel⟩, DagExtends.refl dag, hInv⟩
    simp [evalOpnd, hk, hEnvB]
  | Res k =>
    unfold resolveTgtOpnd at hRes
    cases hk : natBlt k nrB <;> simp [hk] at hRes
    have hkLt : k < nrB := natBlt_eq_true.mp hk
    rcases hInv.tgt_slot_sound (npB + k) (by omega) with ⟨srcId, vA, vB, hSrcLt, hSlot, hEnvA, hEnvB, hRel⟩
    rw [hSlot] at hRes; simp at hRes
    rcases hRes with ⟨rfl, rfl, rfl⟩
    refine ⟨vB, ?_, Or.inl ⟨vA, hSrcLt, hEnvA, hRel⟩, DagExtends.refl dag, hInv⟩
    simp [evalOpnd, hk, hEnvB]
  | Lit vB =>
    unfold resolveTgtOpnd at hRes
    cases hLt : natBlt nextLit litCap <;> simp [hLt] at hRes
    rcases hRes with ⟨rfl, rfl, rfl⟩
    have ⟨hInv', hExt, hSelf⟩ := hInv.allocLitB vB (natBlt_eq_true.mp hLt)
    exact ⟨vB, rfl, Or.inr ⟨K.litSymB vB, hSelf⟩, hExt, hInv'⟩

private theorem resolveTgtOpnds_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat}
    {nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    {opndsB : List (Opnd B)} {idsB : List Nat} {dag' : Radix (SymNode A B)} {nextLit' : Nat}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (hRes : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag nextLit opndsB =
            some (idsB, dag', nextLit')) :
    ∃ valsB : List B.Val,
      evalOpnds npB nrB envB opndsB = some valsB ∧
      ListRel2 (tgtNodeVal K w npA nrA envA dag' t) idsB valsB ∧
      DagExtends dag dag' ∧
      BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
        nrA nrB nextLit' envA envB tgtSlots dag' t := by
  induction opndsB generalizing idsB dag nextLit with
  | nil =>
    simp [resolveTgtOpnds] at hRes
    rcases hRes with ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl, trivial, DagExtends.refl dag, hInv⟩
  | cons o os ih =>
    change (match resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag nextLit o with
      | none => none
      | some (nid, dag1, next1) =>
        match resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 os with
        | none => none
        | some (ids, dag2, next2) => some (nid :: ids, dag2, next2)) = some (idsB, dag', nextLit') at hRes
    cases h1 : resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag nextLit o with
    | none => rw [h1] at hRes; nomatch hRes
    | some p1 =>
      rcases p1 with ⟨id1, dag1, next1⟩
      rw [h1] at hRes; dsimp only at hRes
      cases h2 : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 os with
      | none => rw [h2] at hRes; nomatch hRes
      | some p2 =>
        rcases p2 with ⟨ids2, dag2, next2⟩
        rw [h2] at hRes; simp at hRes
        rcases hRes with ⟨rfl, rfl, rfl⟩
        rcases resolveTgtOpnd_sound hInv h1 with ⟨v1, hEv1, hVal1, hExt1, hInv1⟩
        rcases ih hInv1 h2 with ⟨vs2, hEv2, hVals2, hExt2, hInv2⟩
        refine ⟨v1 :: vs2, ?_, ⟨tgtNodeVal_mono_lit hExt2 hVal1, hVals2⟩, DagExtends.trans hExt1 hExt2, hInv2⟩
        simp [evalOpnds, hEv1, hEv2]

/-! ### 6.3. Soundness of `advancePureSrc` -/

private theorem BlockDagInv.bindPureOp1 {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat}
    {nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    {oA : A.Op} {argIds : List Nat} {argValsA : List A.Val} {vA : A.Val} {s : A.St}
    (hSlotLt : npA + nrA < srcCap)
    (hArgsRel : ListRel2 (srcNodeVal npA nrA envA dag) argIds argValsA)
    (hStep : A.op oA argValsA s = .Next [vA] s) :
    let slot := npA + nrA
    let dag' := dag.putDepth dSym slot (.op1 (K.sym_a oA) argIds oA)
    let envA' := bindResults dEnvA slot [vA] envA
    BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
      (nrA + 1) nrB nextLit envA' envB tgtSlots dag' t := by
  dsimp only
  have hPowSym : npA + nrA < 16 ^ dSym :=
    Nat.lt_of_lt_of_le hSlotLt (Nat.le_trans hInv.srcCap_le hInv.litCap_le)
  have hPowEnv : npA + nrA < 16 ^ dEnvA :=
    Nat.lt_of_lt_of_le hSlotLt hInv.srcEnv_le
  have hDagSelf : (dag.putDepth dSym (npA + nrA) (.op1 (K.sym_a oA) argIds oA)).get (npA + nrA) =
      some (.op1 (K.sym_a oA) argIds oA) :=
    Radix.get_putDepth_self dSym dag (npA + nrA) _ hPowSym
  have hEnvSelf : (bindResults dEnvA (npA + nrA) [vA] envA).get (npA + nrA) = some vA := by
    simp only [bindResults]
    exact Radix.get_putDepth_self dEnvA envA (npA + nrA) vA hPowEnv
  have hEnvNe : ∀ j, j ≠ npA + nrA →
      (bindResults dEnvA (npA + nrA) [vA] envA).get j = envA.get j := by
    intro j hne
    simp only [bindResults]
    exact Radix.get_putDepth_ne dEnvA envA (npA + nrA) j vA hInv.bdEnvA hPowEnv hne
  have hDagExt : DagExtends dag (dag.putDepth dSym (npA + nrA) (.op1 (K.sym_a oA) argIds oA)) := by
    intro (nid : Nat) node hG
    have hne : nid ≠ npA + nrA := by
      intro hEq; subst hEq
      rw [hInv.dag_empty_mid (npA + nrA) (Nat.le_refl (npA + nrA)) hSlotLt] at hG; contradiction
    rw [Radix.get_putDepth_ne dSym dag (npA + nrA) nid _ hInv.bdDag hPowSym hne]
    exact hG
  have liftArgs : ∀ {ids vals},
      ListRel2 (srcNodeVal npA nrA envA dag) ids vals →
      ListRel2 (fun argId argVal =>
        (argId < npA + (nrA + 1) ∧ (bindResults dEnvA (npA + nrA) [vA] envA).get argId = some argVal) ∨
        (∃ optN, (dag.putDepth dSym (npA + nrA) (.op1 (K.sym_a oA) argIds oA)).get argId = some (.litA argVal optN)))
        ids vals := by
    intro ids vals hRel
    induction ids generalizing vals with
    | nil => cases vals <;> exact hRel
    | cons i is_ ih =>
      cases vals with
      | nil => exact hRel
      | cons v vs =>
        refine ⟨?_, ih hRel.2⟩
        rcases hRel.1 with ⟨hlt, hE⟩ | ⟨optN, hL⟩
        · left
          refine ⟨by omega, ?_⟩
          rw [hEnvNe i (by omega)]
          exact hE
        · exact Or.inr ⟨optN, hDagExt i _ hL⟩
  refine
    { bdDag := Radix.boundedDepth_putDepth dSym dag (npA + nrA) _ hInv.bdDag
      bdTgtSlots := hInv.bdTgtSlots
      bdEnvA := by
        rw [bindResults_eq_ofListDepthAux]
        exact Radix.boundedDepth_ofListDepthAux dEnvA [vA] (npA + nrA) envA hInv.bdEnvA
      bdEnvB := hInv.bdEnvB
      srcCap_le := hInv.srcCap_le
      litCap_le := hInv.litCap_le
      srcEnv_le := hInv.srcEnv_le
      tgtCap_le := hInv.tgtCap_le
      tgtCap_env := hInv.tgtCap_env
      nrA_le := by omega
      nrB_le := hInv.nrB_le
      srcCap_lit := hInv.srcCap_lit
      dag_empty_mid := by
        intro j hge hltS
        have hne : j ≠ npA + nrA := by omega
        rw [Radix.get_putDepth_ne dSym dag (npA + nrA) j _ hInv.bdDag hPowSym hne]
        exact hInv.dag_empty_mid j (by omega) hltS
      dag_empty_hi := by
        intro j hge
        have hne : j ≠ npA + nrA := by have := hInv.srcCap_lit; omega
        rw [Radix.get_putDepth_ne dSym dag (npA + nrA) j _ hInv.bdDag hPowSym hne]
        exact hInv.dag_empty_hi j hge
      envA_populated := by
        intro j hj
        by_cases hEq : j = npA + nrA
        · subst hEq; exact ⟨vA, hEnvSelf⟩
        · rcases hInv.envA_populated j (by omega) with ⟨vj, hvj⟩
          exact ⟨vj, by rw [hEnvNe j hEq]; exact hvj⟩
      dag_litA := by
        intro nid v0 opt0 hG
        by_cases hEq : nid = npA + nrA
        · subst hEq; rw [hDagSelf] at hG; nomatch hG
        · rw [Radix.get_putDepth_ne dSym dag (npA + nrA) nid _ hInv.bdDag hPowSym hEq] at hG
          exact hInv.dag_litA nid v0 opt0 hG
      dag_litB := by
        intro nid v0 opt0 hG
        by_cases hEq : nid = npA + nrA
        · subst hEq; rw [hDagSelf] at hG; nomatch hG
        · rw [Radix.get_putDepth_ne dSym dag (npA + nrA) nid _ hInv.bdDag hPowSym hEq] at hG
          exact hInv.dag_litB nid v0 opt0 hG
      dag_src_range := by
        intro nid node hG
        by_cases hEq : nid = npA + nrA
        · subst hEq; rw [hDagSelf] at hG; injection hG with hn; subst hn; dsimp; omega
        · rw [Radix.get_putDepth_ne dSym dag (npA + nrA) nid _ hInv.bdDag hPowSym hEq] at hG
          have hR := hInv.dag_src_range nid node hG
          cases node <;> dsimp at hR ⊢ <;> first | omega | exact hR
      dag_op1_sound := by
        intro nid sop aIds opA hG
        by_cases hEq : nid = npA + nrA
        · subst hEq; rw [hDagSelf] at hG; simp at hG; rcases hG with ⟨rfl, rfl, rfl⟩
          exact ⟨vA, argValsA, s, by omega, rfl, hEnvSelf, liftArgs hArgsRel, hStep⟩
        · rw [Radix.get_putDepth_ne dSym dag (npA + nrA) nid _ hInv.bdDag hPowSym hEq] at hG
          rcases hInv.dag_op1_sound nid sop aIds opA hG with ⟨vOut, aVals, sPrev, hIdLt, hSop, hEOut, hAR, hOpS⟩
          refine ⟨vOut, aVals, sPrev, by omega, hSop, ?_, liftArgs hAR, hOpS⟩
          rw [hEnvNe nid (by omega)]
          exact hEOut
      tgt_slot_sound := by
        intro j hj
        rcases hInv.tgt_slot_sound j hj with ⟨srcId, vjA, vjB, hSrcLt, hSlot, hEA, hEB, hRel⟩
        refine ⟨srcId, vjA, vjB, by omega, hSlot, ?_, hEB, hRel⟩
        rw [hEnvNe srcId (by omega)]
        exact hEA }

private theorem advancePureSrc_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {p : Prog A} {fid : FunId} {a0 : List A.Val} {s0 : A.St}
    (hSafe0 : safe_req p fid a0 s0)
    {fa : Fun A} {bSrc bTgt : Nat} {blkA : Block A}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat}
    {srcAt nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)}
    {s : A.St} {t : B.St}
    {remFacts : List FactUse} {remA : List (Inst A × List A.Ty)}
    {srcAt' nrA' nextLit' : Nat} {dag' : Radix (SymNode A B)}
    {remFacts' : List FactUse} {remA' : List (Inst A × List A.Ty)}
    (hFactsHold : ∀ fu, fu ∈ remFacts → no_trap p { «fun» := fid, site := fu.site })
    (hSafeA : SafeAllFuel p (.insts fid fa bSrc blkA srcAt npA nrA dEnvA envA remA s))
    (hReachA : ReachesFrom p fid a0 s0 (.insts fid fa bSrc blkA srcAt npA nrA dEnvA envA remA s))
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (hAdv : advancePureSrc K.data fa.sites w.srcPtSite bSrc bTgt dSym npA srcCap litCap
              srcAt nrA dag nextLit remFacts remA =
            some (srcAt', nrA', dag', nextLit', remFacts', remA'))
    (hSrcIdx : sitesIndexOk fa.sites w.srcPtSite = true) :
    ∃ envA' : Radix A.Val,
      SafeAllFuel p (.insts fid fa bSrc blkA srcAt' npA nrA' dEnvA envA' remA' s) ∧
      ReachesFrom p fid a0 s0 (.insts fid fa bSrc blkA srcAt' npA nrA' dEnvA envA' remA' s) ∧
      BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
        nrA' nrB nextLit' envA' envB tgtSlots dag' t := by
  induction remA generalizing srcAt nrA nextLit envA dag remFacts with
  | nil =>
    rw [advancePureSrc_nil] at hAdv; injection hAdv with hEq
    rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨envA, hSafeA, hReachA, hInv⟩
  | cons headA restA ih =>
    rcases headA with ⟨instA, resTysA⟩
    cases instA with
    | Call _ _ | CallInd _ _ =>
      rw [advancePureSrc_cons] at hAdv; dsimp only at hAdv; injection hAdv with hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨envA, hSafeA, hReachA, hInv⟩
    | Op oA argOpndsA =>
      rw [advancePureSrc_cons] at hAdv; dsimp only at hAdv
      cases hk : K.data.opKindA oA <;> rw [hk] at hAdv <;> dsimp only at hAdv
      · -- pureTotal
        cases hc1 : (Nat.beq resTysA.length 1 && natBlt (npA + nrA) srcCap) with
        | false => rw [hc1] at hAdv; simp at hAdv
        | true =>
          rw [hc1] at hAdv; simp only [↓reduceIte] at hAdv
          simp only [Bool.and_eq_true, Nat.beq_eq, natBlt_eq_true] at hc1
          rcases hc1 with ⟨hLenTys, hSlotLt⟩
          cases hRes : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
          | none => rw [hRes] at hAdv; nomatch hAdv
          | some triple =>
            rcases triple with ⟨argIds, dag1, next1⟩
            rw [hRes] at hAdv; dsimp only at hAdv
            rcases resolveSrcOpnds_sound hInv hRes with ⟨argValsA, hEvA, hArgsRel, _, hInv1⟩
            rcases SafeAllFuel.step_op hSafeA with ⟨argValsA', hEvA', hNotStuck, _, hNextSafe⟩
            rw [hEvA] at hEvA'; injection hEvA' with hEqArgs; subst hEqArgs
            have ⟨hNoTrap, hStEq, hNoEx⟩ := hRepr.pure_src_step oA argValsA s (Or.inl hk) hNotStuck
            cases hOpStep : A.op oA argValsA s with
            | Stuck => exact absurd hOpStep hNotStuck
            | Exhausted => exact absurd hOpStep hNoEx
            | Trap kind => exact absurd hOpStep (hNoTrap hk kind)
            | Next resValsA s' =>
              have hs' : s' = s := hStEq resValsA s' hOpStep
              subst s'
              have ⟨hLenRes, hSafeNext⟩ := hNextSafe resValsA s hOpStep
              have hLen1 : resValsA.length = 1 := by
                have := Nat.eq_of_beq_eq_true hLenRes; omega
              cases resValsA with
              | nil => nomatch hLen1
              | cons vA tailRes =>
                cases tailRes with
                | cons _ _ => nomatch hLen1
                | nil =>
                  have hReachNext := ReachesFrom.step_op hEvA hOpStep hLenRes hReachA
                  have hInv2 := hInv1.bindPureOp1 hSlotLt hArgsRel hOpStep
                  exact ih hFactsHold hSafeNext hReachNext hInv2 hAdv
      · -- pureMayTrap
        cases remFacts with
        | nil =>
          simp at hAdv
          rcases hAdv with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨envA, hSafeA, hReachA, hInv⟩
        | cons fu restFacts =>
          dsimp only at hAdv
          cases hPt : Pt.beq fu.srcPt { blk := bSrc, «at» := srcAt } with
          | false =>
            rw [hPt] at hAdv; simp at hAdv
            rcases hAdv with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact ⟨envA, hSafeA, hReachA, hInv⟩
          | true =>
            rw [hPt] at hAdv; simp only [↓reduceIte] at hAdv
            cases hc2 : (Nat.beq fu.tgtPt.blk bTgt &&
                         (match lookupSiteFast fa.sites w.srcPtSite { blk := bSrc, «at» := srcAt } with
                          | some sid => Nat.beq sid fu.site | none => false) &&
                         Nat.beq resTysA.length 1 && natBlt (npA + nrA) srcCap) with
            | false => rw [hc2] at hAdv; simp at hAdv
            | true =>
              rw [hc2] at hAdv; simp only [↓reduceIte] at hAdv
              simp only [Bool.and_eq_true, Nat.beq_eq, natBlt_eq_true] at hc2
              rcases hc2 with ⟨⟨⟨_, hSiteMatch⟩, hLenTys⟩, hSlotLt⟩
              rw [lookupSiteFast_eq_findSite hSrcIdx] at hSiteMatch
              cases hFind : findSite fa.sites { blk := bSrc, «at» := srcAt } with
              | none => rw [hFind] at hSiteMatch; nomatch hSiteMatch
              | some sid =>
                rw [hFind] at hSiteMatch; simp at hSiteMatch; subst hSiteMatch
                cases hRes : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
                | none => rw [hRes] at hAdv; nomatch hAdv
                | some triple =>
                  rcases triple with ⟨argIds, dag1, next1⟩
                  rw [hRes] at hAdv; dsimp only at hAdv
                  rcases resolveSrcOpnds_sound hInv hRes with ⟨argValsA, hEvA, hArgsRel, _, hInv1⟩
                  rcases SafeAllFuel.step_op hSafeA with ⟨argValsA', hEvA', hNotStuck, _, hNextSafe⟩
                  rw [hEvA] at hEvA'; injection hEvA' with hEqArgs; subst hEqArgs
                  have ⟨_, hStEq, hNoEx⟩ := hRepr.pure_src_step oA argValsA s (Or.inr hk) hNotStuck
                  have hFuHold : no_trap p { «fun» := fid, site := fu.site } :=
                    hFactsHold fu (.head _)
                  cases hOpStep : A.op oA argValsA s with
                  | Stuck => exact absurd hOpStep hNotStuck
                  | Exhausted => exact absurd hOpStep hNoEx
                  | Trap kind =>
                    exact absurd hOpStep (ReachesFrom.no_trap_at_op hSafe0 hReachA hEvA hFind hFuHold)
                  | Next resValsA s' =>
                    have hs' : s' = s := hStEq resValsA s' hOpStep
                    subst s'
                    have ⟨hLenRes, hSafeNext⟩ := hNextSafe resValsA s hOpStep
                    have hLen1 : resValsA.length = 1 := by
                      have := Nat.eq_of_beq_eq_true hLenRes; omega
                    cases resValsA with
                    | nil => nomatch hLen1
                    | cons vA tailRes =>
                      cases tailRes with
                      | cons _ _ => nomatch hLen1
                      | nil =>
                        have hReachNext := ReachesFrom.step_op hEvA hOpStep hLenRes hReachA
                        have hInv2 := hInv1.bindPureOp1 hSlotLt hArgsRel hOpStep
                        have hRestFacts : ∀ fu', fu' ∈ restFacts → no_trap p { «fun» := fid, site := fu'.site } :=
                          fun fu' hIn => hFactsHold fu' (List.mem_cons_of_mem fu hIn)
                        exact ih hRestFacts hSafeNext hReachNext hInv2 hAdv
      · -- sync
        simp at hAdv
        rcases hAdv with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨envA, hSafeA, hReachA, hInv⟩

/-! ### 6.4. Soundness of Inline `Rule` Rewrites (`checkInlineRule_sound`) -/

private theorem ruleSubstToLitRadix_bd : ∀ (s : RuleSubst), Radix.BoundedDepth 2 (ruleSubstToLitRadix s)
  | [] => Radix.boundedDepth_empty 2
  | (_, _, _, none) :: rest => ruleSubstToLitRadix_bd rest
  | (k, _, _, some c) :: rest => Radix.boundedDepth_putDepth 2 _ k c (ruleSubstToLitRadix_bd rest)

private structure FullSubstInv {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (K : SymCorr A B) (npA nrA : Nat) (envA : Radix A.Val) (dag : Radix (SymNode A B))
    (subst : RuleSubst) (valEnv : Radix Nat) : Prop where
  bdVal   : Radix.BoundedDepth 2 valEnv
  domV    : ∀ v, (ruleSubstGet v subst).isSome = (valEnv.get v).isSome
  litSub  : ∀ v c, (ruleSubstToLitRadix subst).get v = some c → valEnv.get v = some c
  litGet  : ∀ v nid sc c, ruleSubstGet v subst = some (nid, sc, some c) → valEnv.get v = some c
  entryOk :
    ∀ v nid sc optC,
      ruleSubstGet v subst = some (nid, sc, optC) →
      ∃ (vA : A.Val) (n : Nat),
        valEnv.get v = some n ∧
        srcNodeVal npA nrA envA dag nid vA ∧
        K.valSymA sc vA n

private theorem fullSubstInv_empty {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (K : SymCorr A B) (npA nrA : Nat) (envA : Radix A.Val) (dag : Radix (SymNode A B)) :
    FullSubstInv K npA nrA envA dag [] .empty where
  bdVal   := Radix.boundedDepth_empty 2
  domV    := fun _ => rfl
  litSub  := fun _ _ h => nomatch h
  litGet  := fun _ _ _ _ h => nomatch h
  entryOk := fun _ _ _ _ h => nomatch h

private theorem ruleSubstLookupLits_sound {subst : RuleSubst} {valEnv : Radix Nat}
    (hLit : ∀ v nid sc c, ruleSubstGet v subst = some (nid, sc, some c) → valEnv.get v = some c) :
    ∀ {vs : List Nat} {res : List Nat},
      ruleSubstLookupLits subst vs = some res → lookupSymVars valEnv vs = some res
  | [], _, hr => hr
  | k :: ks, _, hr => by
    unfold ruleSubstLookupLits at hr
    unfold lookupSymVars
    cases hk : ruleSubstGet k subst with
    | none => rw [hk] at hr; nomatch hr
    | some triple =>
      rcases triple with ⟨nid, sc, optC⟩
      rw [hk] at hr
      cases optC with
      | none => nomatch hr
      | some c =>
        dsimp only at hr
        cases hks : ruleSubstLookupLits subst ks with
        | none => rw [hks] at hr; nomatch hr
        | some cs =>
          rw [hks] at hr
          rw [hLit k nid sc c hk, ruleSubstLookupLits_sound hLit hks]
          exact hr

private theorem lookupSymVars_mono {env1 env2 : Radix Nat}
    (hExt : ∀ v x, env1.get v = some x → env2.get v = some x) :
    ∀ {vs : List Nat} {res : List Nat},
      lookupSymVars env1 vs = some res → lookupSymVars env2 vs = some res
  | [], _, hr => hr
  | k :: ks, _, hr => by
    unfold lookupSymVars at hr ⊢
    cases hk : env1.get k with
    | none => rw [hk] at hr; nomatch hr
    | some kv =>
      rw [hk] at hr; dsimp only at hr
      cases hks : lookupSymVars env1 ks with
      | none => rw [hks] at hr; nomatch hr
      | some kvs =>
        rw [hks] at hr; dsimp only at hr
        rw [hExt k _ hk, lookupSymVars_mono hExt hks]
        exact hr

mutual

private theorem sym_eval_mono_env {E : SymEnv} {env1 env2 : Radix Nat}
    (hExt : ∀ v x, env1.get v = some x → env2.get v = some x) :
    ∀ {pat : SymPat} {res : Nat},
      sym_eval E pat env1 = some res → sym_eval E pat env2 = some res
  | .Var v, res, h => hExt v res h
  | .Lit _, _, h => h
  | .Op sop ps, res, h => by
    simp only [sym_eval] at h ⊢
    cases hL : sym_eval_list E ps env1 with
    | none => rw [hL] at h; nomatch h
    | some vs =>
      rw [hL] at h
      rw [sym_eval_list_mono_env hExt hL]
      exact h
  | .Calc ref vars, res, h => by
    simp only [sym_eval] at h ⊢
    cases hLU : lookupSymVars env1 vars with
    | none => rw [hLU] at h; nomatch h
    | some vs =>
      rw [hLU] at h
      rw [lookupSymVars_mono hExt hLU]
      exact h

private theorem sym_eval_list_mono_env {E : SymEnv} {env1 env2 : Radix Nat}
    (hExt : ∀ v x, env1.get v = some x → env2.get v = some x) :
    ∀ {ps : SymPats} {res : List Nat},
      sym_eval_list E ps env1 = some res → sym_eval_list E ps env2 = some res
  | .nil, _, h => h
  | .cons p ps, _, h => by
    simp only [sym_eval_list] at h ⊢
    cases h1 : sym_eval E p env1 with
    | none => rw [h1] at h; nomatch h
    | some v1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : sym_eval_list E ps env1 with
      | none => rw [h2] at h; nomatch h
      | some vs2 =>
        rw [h2] at h; dsimp only at h
        rw [sym_eval_mono_env hExt h1, sym_eval_list_mono_env hExt h2]
        exact h

end

mutual

private theorem matchLhsChild_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    (hDag : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (pat : SymPat) (sc : ScalarSort) (dagId : Nat)
    (vA : A.Val) (nExpected : Nat)
    (hNodeVal : srcNodeVal npA nrA envA dag dagId vA)
    (hSymVal : K.valSymA sc vA nExpected)
    {subst subst' : RuleSubst} {valEnv : Radix Nat}
    (hSub : FullSubstInv K npA nrA envA dag subst valEnv)
    (hMatch : matchLhsChild K.data dag subst pat sc dagId = some subst') :
    ∃ valEnv' : Radix Nat,
      FullSubstInv K npA nrA envA dag subst' valEnv' ∧
      (∀ v x, valEnv.get v = some x → valEnv'.get v = some x) ∧
      sym_eval K.symEnv pat valEnv' = some nExpected := by
  have hLitRange : ∀ i v0 o0, dag.get i = some (.litA v0 o0) → srcCap ≤ i :=
    fun i v0 o0 h => (hDag.dag_litA i v0 o0 h).1
  cases pat with
  | Calc ref vars =>
    dsimp only [matchLhsChild] at hMatch
    cases hLU : ruleSubstLookupLits subst vars with
    | none => simp [hLU] at hMatch
    | some argNats =>
      rw [hLU] at hMatch
      cases hG : dag.get dagId with
      | none => simp [hG] at hMatch
      | some node =>
        rw [hG] at hMatch
        cases node with
        | param _ | op1 _ _ _ | «opaque» | litB _ _ => contradiction
        | litA vLit optC =>
          cases optC with
          | none => contradiction
          | some cNode =>
            dsimp only at hMatch
            rw [K.proof.symEnv_eq] at hMatch; dsimp only [SymEnv.toData] at hMatch
            cases hCalc : K.symEnv.calcFn ref argNats with
            | none => rw [hCalc] at hMatch; contradiction
            | some c =>
              rw [hCalc] at hMatch; dsimp only at hMatch
              cases hcB : Nat.beq c cNode with
              | false => rw [hcB] at hMatch; contradiction
              | true =>
                rw [hcB] at hMatch; simp at hMatch; subst hMatch
                have hcEq : c = cNode := Nat.eq_of_beq_eq_true hcB
                have ⟨_, _, hLitSym⟩ := hDag.dag_litA dagId vLit (some cNode) hG
                rcases hNodeVal with ⟨hlt, _⟩ | ⟨_, hD⟩
                · exfalso; have := hDag.nrA_le; omega
                · rw [hG] at hD; simp at hD; rcases hD with ⟨rfl, _⟩
                  have hnEq : nExpected = cNode := K.litSymA_sound sc vLit cNode nExpected hLitSym.symm hSymVal
                  subst hcEq; subst hnEq
                  have hLUVal : lookupSymVars valEnv vars = some argNats :=
                    ruleSubstLookupLits_sound hSub.litGet hLU
                  refine ⟨valEnv, hSub, fun _ _ h => h, ?_⟩
                  simp [sym_eval, hLUVal, hCalc]
  | Lit c =>
    dsimp only [matchLhsChild] at hMatch
    cases hG : dag.get dagId with
    | none => rw [hG] at hMatch; contradiction
    | some node =>
      rw [hG] at hMatch
      cases node with
      | param _ | op1 _ _ _ | «opaque» | litB _ _ => contradiction
      | litA vLit optC =>
        cases optC with
        | none => contradiction
        | some cNode =>
          dsimp only at hMatch
          cases hcB : Nat.beq c cNode with
          | false => rw [hcB] at hMatch; contradiction
          | true =>
            rw [hcB] at hMatch; simp at hMatch; subst hMatch
            have hcEq : c = cNode := Nat.eq_of_beq_eq_true hcB
            have ⟨_, _, hLitSym⟩ := hDag.dag_litA dagId vLit (some cNode) hG
            rcases hNodeVal with ⟨hlt, _⟩ | ⟨_, hD⟩
            · exfalso; have := hDag.nrA_le; omega
            · rw [hG] at hD; simp at hD; rcases hD with ⟨rfl, _⟩
              have hnEq : nExpected = cNode := K.litSymA_sound sc vLit cNode nExpected hLitSym.symm hSymVal
              subst hcEq; subst hnEq
              exact ⟨valEnv, hSub, fun _ _ h => h, rfl⟩
  | Var v =>
    dsimp only [matchLhsChild] at hMatch
    cases hv : natBlt v 256 with
    | false => rw [hv] at hMatch; contradiction
    | true =>
      rw [hv] at hMatch; simp only [↓reduceIte] at hMatch
      have hvPow : v < 16 ^ 2 := by have := natBlt_eq_true.mp hv; omega
      cases hGS : ruleSubstGet v subst with
      | none =>
        rw [hGS] at hMatch; simp at hMatch; subst hMatch
        have hGV : valEnv.get v = none := by
          have hd := hSub.domV v
          rw [hGS] at hd; simp at hd
          cases h : valEnv.get v <;> simp [h] at hd ⊢
        let valEnv' := valEnv.putDepth 2 v nExpected
        have hVSelf : valEnv'.get v = some nExpected :=
          Radix.get_putDepth_self 2 valEnv v nExpected hvPow
        let optC : Option Nat :=
          match dag.get dagId with
          | some (.litA _ (some cNode)) => some cNode
          | _ => none
        have hOptCEq : ∀ c, optC = some c → nExpected = c := by
          intro c hc
          dsimp only [optC] at hc
          cases hGDag : dag.get dagId with
          | none => rw [hGDag] at hc; nomatch hc
          | some dnode =>
            rw [hGDag] at hc
            cases dnode with
            | param _ | op1 _ _ _ | «opaque» | litB _ _ => nomatch hc
            | litA vLit optCLit =>
              cases optCLit with
              | none => nomatch hc
              | some cNode =>
                injection hc with hEq; subst hEq
                have ⟨_, _, hLitSym⟩ := hDag.dag_litA dagId vLit (some cNode) hGDag
                rcases hNodeVal with ⟨hlt, _⟩ | ⟨_, hD⟩
                · exfalso; have := hDag.nrA_le; omega
                · rw [hGDag] at hD; simp at hD; rcases hD with ⟨rfl, _⟩
                  exact K.litSymA_sound sc vLit cNode nExpected hLitSym.symm hSymVal
        have hExtV : ∀ k x, valEnv.get k = some x → valEnv'.get k = some x := by
          intro k x hkV
          have hkNe : k ≠ v := by intro hEq; subst hEq; rw [hGV] at hkV; nomatch hkV
          rw [Radix.get_putDepth_ne 2 valEnv v k _ hSub.bdVal hvPow hkNe]
          exact hkV
        refine ⟨valEnv', ?_, hExtV, hVSelf⟩
        refine
          { bdVal := Radix.boundedDepth_putDepth 2 valEnv v nExpected hSub.bdVal
            domV := by
              intro k
              unfold ruleSubstGet
              cases hkv : Nat.beq v k with
              | true =>
                have hk : v = k := Nat.eq_of_beq_eq_true hkv
                subst hk; simp [hVSelf]
              | false =>
                have hkNe : k ≠ v := by intro hEq; subst hEq; simp at hkv
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Radix.get_putDepth_ne 2 valEnv v k _ hSub.bdVal hvPow hkNe]
                exact hSub.domV k
            litSub := by
              intro k c hkL
              change (ruleSubstToLitRadix ((v, dagId, sc, optC) :: subst)).get k = some c at hkL
              cases hOC : optC with
              | none =>
                rw [hOC] at hkL; unfold ruleSubstToLitRadix at hkL
                exact hExtV k c (hSub.litSub k c hkL)
              | some c0 =>
                rw [hOC] at hkL; unfold ruleSubstToLitRadix at hkL
                by_cases hk : k = v
                · subst hk
                  rw [Radix.get_putDepth_self 2 _ k c0 hvPow] at hkL
                  injection hkL with hEq; subst hEq
                  rw [← hOptCEq c0 hOC]; exact hVSelf
                · rw [Radix.get_putDepth_ne 2 _ v k c0 (ruleSubstToLitRadix_bd subst) hvPow hk] at hkL
                  exact hExtV k c (hSub.litSub k c hkL)
            litGet := by
              intro k nid0 sc0 c hkG
              unfold ruleSubstGet at hkG
              cases hkv : Nat.beq v k with
              | true =>
                have hk : v = k := Nat.eq_of_beq_eq_true hkv
                subst hk; simp at hkG
                rcases hkG with ⟨_, _, hOC⟩
                rw [← hOptCEq c hOC]; exact hVSelf
              | false =>
                rw [hkv] at hkG; simp only [Bool.false_eq_true, ↓reduceIte] at hkG
                exact hExtV k c (hSub.litGet k nid0 sc0 c hkG)
            entryOk := by
              intro k idk sck optCk hkS
              unfold ruleSubstGet at hkS
              cases hkv : Nat.beq v k with
              | true =>
                have hk : v = k := Nat.eq_of_beq_eq_true hkv
                subst hk; simp at hkS
                rcases hkS with ⟨rfl, rfl, _⟩
                exact ⟨vA, nExpected, hVSelf, hNodeVal, hSymVal⟩
              | false =>
                rw [hkv] at hkS; simp only [Bool.false_eq_true, ↓reduceIte] at hkS
                rcases hSub.entryOk k idk sck optCk hkS with ⟨vk, nk, hkV, hkNode, hkSym⟩
                exact ⟨vk, nk, hExtV k nk hkV, hkNode, hkSym⟩ }
      | some prevTriple =>
        rcases prevTriple with ⟨prevId, prevSort, prevOptC⟩
        rw [hGS] at hMatch; dsimp only at hMatch
        cases hChk : (Nat.beq prevId dagId && prevSort.beq sc) with
        | false => rw [hChk] at hMatch; simp at hMatch
        | true =>
          rw [hChk] at hMatch; simp at hMatch; subst hMatch
          simp [Bool.and_eq_true] at hChk
          have hIdEq : prevId = dagId := hChk.1
          have hScEq : prevSort = sc := ScalarSort.eq_of_beq hChk.2
          subst hIdEq; subst hScEq
          rcases hSub.entryOk v prevId prevSort prevOptC hGS with ⟨vA', nPrev, hValV, hNode', hSym'⟩
          have hvEq : vA' = vA := srcNodeVal_det hDag.nrA_le hLitRange hNode' hNodeVal
          subst hvEq
          have hnEq : nPrev = nExpected := K.valSymA_det prevSort vA' nPrev nExpected hSym' hSymVal
          subst hnEq
          exact ⟨valEnv, hSub, fun _ _ h => h, hValV⟩
  | Op sop subPats =>
    dsimp only [matchLhsChild] at hMatch
    cases hG : dag.get dagId with
    | none => rw [hG] at hMatch; contradiction
    | some node =>
      rw [hG] at hMatch
      cases node with
      | param _ | «opaque» | litA _ _ | litB _ _ => contradiction
      | op1 nodeOp nodeArgs oA =>
      rw [K.proof.symEnv_eq] at hMatch
      cases hSorts : symOpSorts K.symEnv sop with
      | none => rw [symOpSorts] at hSorts; rw [hSorts] at hMatch; contradiction
      | some sortsPair =>
        rcases sortsPair with ⟨childSorts, outSort⟩
        rw [symOpSorts] at hSorts
        rw [hSorts] at hMatch; dsimp only at hMatch
        cases hCond : (sop.beq nodeOp && outSort.subsumes sc && K.data.supportsRuleA oA) with
        | false => rw [hCond] at hMatch; contradiction
        | true =>
          rw [hCond] at hMatch; simp only [↓reduceIte] at hMatch
          simp only [Bool.and_eq_true] at hCond
          have hSopEq : sop = nodeOp := SymOp.eq_of_beq hCond.1.1
          have hOutSub : outSort.subsumes sc = true := hCond.1.2
          have hSupA : K.supportsRuleA oA = true := hCond.2
          subst hSopEq
          rcases hDag.dag_op1_sound dagId sop nodeArgs oA hG with
            ⟨vOut, argValsA, sPrev, hIdLt, hSopDef, hEnvOut, hArgsNode, hOpStep⟩
          have hvEq : vOut = vA :=
            srcNodeVal_det hDag.nrA_le hLitRange (Or.inl ⟨hIdLt, hEnvOut⟩) hNodeVal
          subst hvEq
          have hSortsA : symOpSorts K.symEnv (K.sym_a oA) = some (childSorts, outSort) := by
            rw [← hSopDef]; exact hSorts
          rcases K.sym_a_sound oA argValsA sPrev sPrev vOut childSorts outSort hSupA hSortsA hOpStep with
            ⟨rawArgs, resNat, hRel3, hEvalOp, hSymOut⟩
          have hSymSub : K.valSymA sc vOut resNat := K.valSymA_sub outSort sc vOut resNat hOutSub hSymOut
          have hResEq : resNat = nExpected := K.valSymA_det sc vOut resNat nExpected hSymSub hSymVal
          subst hResEq
          rcases matchLhsChildren_sound hDag subPats childSorts nodeArgs argValsA rawArgs
              hArgsNode hRel3 hSub hMatch with ⟨valEnv', hSub', hExtV, hEvalList⟩
          refine ⟨valEnv', hSub', hExtV, ?_⟩
          simp only [sym_eval, hEvalList, hSopDef]
          exact hEvalOp

private theorem matchLhsChildren_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    (hDag : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (pats : SymPats) (sorts : List ScalarSort) (ids : List Nat)
    (valsA : List A.Val) (rawNats : List Nat)
    (hNodes : ListRel2 (srcNodeVal npA nrA envA dag) ids valsA)
    (hSyms : ListRel3 K.valSymA sorts valsA rawNats)
    {subst subst' : RuleSubst} {valEnv : Radix Nat}
    (hSub : FullSubstInv K npA nrA envA dag subst valEnv)
    (hMatch : matchLhsChildren K.data dag subst pats sorts ids = some subst') :
    ∃ valEnv' : Radix Nat,
      FullSubstInv K npA nrA envA dag subst' valEnv' ∧
      (∀ v x, valEnv.get v = some x → valEnv'.get v = some x) ∧
      sym_eval_list K.symEnv pats valEnv' = some rawNats := by
  cases pats with
  | nil =>
    cases sorts <;> cases ids <;> simp [matchLhsChildren] at hMatch
    subst hMatch
    cases valsA <;> try exact False.elim hNodes
    cases rawNats <;> try exact False.elim hSyms
    exact ⟨valEnv, hSub, fun _ _ h => h, rfl⟩
  | cons p ps =>
    cases sorts with
    | nil => simp [matchLhsChildren] at hMatch
    | cons sc scs =>
      cases ids with
      | nil => simp [matchLhsChildren] at hMatch
      | cons nid idsRest =>
        unfold matchLhsChildren at hMatch
        cases h1 : matchLhsChild K.data dag subst p sc nid with
        | none => rw [h1] at hMatch; nomatch hMatch
        | some subst1 =>
          rw [h1] at hMatch; dsimp only at hMatch
          cases valsA with
          | nil => exact False.elim hNodes
          | cons v1 vsRest =>
            cases rawNats with
            | nil => exact False.elim hSyms
            | cons n1 nsRest =>
              rcases matchLhsChild_sound hDag p sc nid v1 n1 hNodes.1 hSyms.1 hSub h1 with
                ⟨valEnv1, hSub1, hExt1, hEv1⟩
              rcases matchLhsChildren_sound hDag ps scs idsRest vsRest nsRest hNodes.2 hSyms.2 hSub1 hMatch with
                ⟨valEnv2, hSub2, hExt2, hEv2⟩
              have hEv1Mono : sym_eval K.symEnv p valEnv2 = some n1 :=
                sym_eval_mono_env hExt2 hEv1
              refine ⟨valEnv2, hSub2, fun v x hv => hExt2 v x (hExt1 v x hv), ?_⟩
              simp [sym_eval_list, hEv1Mono, hEv2]

end

private theorem matchRhsLeaves_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    (hDag : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    {subst : RuleSubst} {valEnv : Radix Nat}
    (hSub : FullSubstInv K npA nrA envA dag subst valEnv) :
    ∀ (leaves : SymPats) (sorts : List ScalarSort) (tgtIds : List Nat) (valsB : List B.Val),
      ListRel2 (tgtNodeVal K w npA nrA envA dag t) tgtIds valsB →
      matchRhsLeaves K.data dag subst leaves sorts tgtIds = true →
      ∃ rawNats : List Nat,
        sym_eval_list K.symEnv leaves valEnv = some rawNats ∧
        ListRel3 K.valSymB sorts valsB rawNats
  | .nil, sorts, tgtIds, valsB, hTgtVals, hMatch => by
    cases sorts <;> cases tgtIds <;> simp [matchRhsLeaves] at hMatch
    cases valsB <;> try exact False.elim hTgtVals
    exact ⟨[], rfl, trivial⟩
  | .cons leaf rest, sorts, tgtIds, valsB, hTgtVals, hMatch => by
    cases sorts with
    | nil => simp [matchRhsLeaves] at hMatch
    | cons sc scs =>
      cases tgtIds with
      | nil => simp [matchRhsLeaves] at hMatch
      | cons tgtId idsRest =>
        cases valsB with
        | nil => exact False.elim hTgtVals
        | cons vB vsRest =>
          cases leaf with
          | Op _ _ => simp [matchRhsLeaves] at hMatch
          | Calc ref vars =>
            unfold matchRhsLeaves at hMatch
            simp only [Bool.and_eq_true] at hMatch
            rcases hMatch with ⟨hHead, hTail⟩
            cases hLU : ruleSubstLookupLits subst vars with
            | none => rw [hLU] at hHead; contradiction
            | some argNats =>
              rw [hLU, K.proof.symEnv_eq] at hHead; dsimp only [SymEnv.toData] at hHead
              cases hCalc : K.symEnv.calcFn ref argNats with
              | none => rw [hCalc] at hHead; contradiction
              | some c =>
                rw [hCalc] at hHead; dsimp only at hHead
                simp only [Bool.and_eq_true] at hHead
                rcases hHead with ⟨_, hLitChk⟩
                cases hG : dag.get tgtId with
                | none => rw [hG] at hLitChk; contradiction
                | some node =>
                  rw [hG] at hLitChk
                  cases node with
                  | param _ | op1 _ _ _ | «opaque» | litA _ _ => contradiction
                  | litB vLitB optCB =>
                    cases optCB with
                    | none => contradiction
                    | some cB =>
                      simp [Bool.and_eq_true] at hLitChk
                      rcases hLitChk with ⟨rfl, hSortB⟩
                      have hge := (hDag.dag_litB tgtId vLitB (some c) hG).1
                      rcases hTgtVals.1 with ⟨_, hltB, _, _⟩ | ⟨_, hDB⟩
                      · exfalso; have := hDag.nrA_le; omega
                      · rw [hG] at hDB; simp at hDB; rcases hDB with ⟨rfl, _⟩
                        have hSymB : K.valSymB sc vLitB c := K.litSymB_sound sc vLitB c hSortB
                        have hLUVal : lookupSymVars valEnv vars = some argNats :=
                          ruleSubstLookupLits_sound hSub.litGet hLU
                        rcases matchRhsLeaves_sound hDag hSub rest scs idsRest vsRest hTgtVals.2 hTail with
                          ⟨nsRest, hEvRest, hRel3Rest⟩
                        refine ⟨c :: nsRest, ?_, ⟨hSymB, hRel3Rest⟩⟩
                        simp [sym_eval_list, sym_eval, hLUVal, hCalc, hEvRest]
          | Var v =>
            unfold matchRhsLeaves at hMatch
            simp only [Bool.and_eq_true] at hMatch
            rcases hMatch with ⟨hHead, hTail⟩
            cases hGS : ruleSubstGet v subst with
            | none => rw [hGS] at hHead; contradiction
            | some triple =>
              rcases triple with ⟨srcId, vSort, optC⟩
              rw [hGS] at hHead; simp at hHead
              rcases hHead with ⟨rfl, hSubSort⟩
              rcases hSub.entryOk v srcId vSort optC hGS with ⟨vA, n, hValV, hSrcNode, hSymA0⟩
              have hSymA : K.valSymA sc vA n := K.valSymA_sub vSort sc vA n hSubSort hSymA0
              have hSymB : K.valSymB sc vB n := by
                rcases hSrcNode with ⟨hltA, hEA⟩ | ⟨oA, hDA⟩ <;>
                rcases hTgtVals.1 with ⟨vA', hltB, hEA', hRel⟩ | ⟨oB, hDB⟩
                · rw [hEA] at hEA'; injection hEA' with hvEq; subst hvEq
                  exact K.valRel_sym w sc vA vB t n hRel hSymA
                · exfalso; have hge := (hDag.dag_litB srcId vB oB hDB).1; have := hDag.nrA_le; omega
                · exfalso; have hge := (hDag.dag_litA srcId vA oA hDA).1; have := hDag.nrA_le; omega
                · rw [hDA] at hDB; nomatch hDB
              rcases matchRhsLeaves_sound hDag hSub rest scs idsRest vsRest hTgtVals.2 hTail with
                ⟨nsRest, hEvRest, hRel3Rest⟩
              refine ⟨n :: nsRest, ?_, ⟨hSymB, hRel3Rest⟩⟩
              simp [sym_eval_list, sym_eval, hValV, hEvRest]
          | Lit c =>
            unfold matchRhsLeaves at hMatch
            simp only [Bool.and_eq_true] at hMatch
            rcases hMatch with ⟨⟨_, hLitChk⟩, hTail⟩
            cases hG : dag.get tgtId with
            | none => rw [hG] at hLitChk; contradiction
            | some node =>
              rw [hG] at hLitChk
              cases node with
              | param _ | op1 _ _ _ | «opaque» | litA _ _ => contradiction
              | litB vLitB optCB =>
                cases optCB with
                | none => contradiction
                | some cB =>
                simp [Bool.and_eq_true] at hLitChk
                rcases hLitChk with ⟨rfl, hSortB⟩
                have hge := (hDag.dag_litB tgtId vLitB (some c) hG).1
                rcases hTgtVals.1 with ⟨_, hltB, _, _⟩ | ⟨_, hDB⟩
                · exfalso; have := hDag.nrA_le; omega
                · rw [hG] at hDB; simp at hDB; rcases hDB with ⟨rfl, _⟩
                  have hSymB : K.valSymB sc vLitB c := K.litSymB_sound sc vLitB c hSortB
                  rcases matchRhsLeaves_sound hDag hSub rest scs idsRest vsRest hTgtVals.2 hTail with
                    ⟨nsRest, hEvRest, hRel3Rest⟩
                  refine ⟨c :: nsRest, ?_, ⟨hSymB, hRel3Rest⟩⟩
                  simp [sym_eval_list, sym_eval, hEvRest]

private theorem checkInlineRule_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag : Radix (SymNode A B)} {t : B.St}
    (hDag : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    {oB : B.Op} {entry : WalkEntry} {r : Rule} {argValsB : List B.Val}
    (hEntryOp : entry.op = K.sym_b oB)
    (hTgtVals : ListRel2 (tgtNodeVal K w npA nrA envA dag t) entry.args argValsB)
    (hRuleValid : rule_valid K.symEnv r)
    (hChk : checkInlineRule K.data dag oB entry r = true) :
    ∃ (vA : A.Val) (vB : B.Val),
      envA.get entry.loc.srcNode = some vA ∧
      B.op oB argValsB t = .Next [vB] t ∧
      (K.inv w).valRel vA vB t := by
  unfold checkInlineRule at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨hSupB, hBody⟩
  cases hRoot : matchRuleLhsRoot K.data dag r.lhs entry.loc.srcNode with
  | none => rw [hRoot] at hBody; cases r.rhs <;> cases symOpSortsData K.data.symEnvData entry.op <;> nomatch hBody
  | some rootPair =>
    rcases rootPair with ⟨lhsOutSort, subst⟩
    cases hRhs : r.rhs with
    | Var _ | Lit _ | Calc _ _ => rw [hRoot, hRhs] at hBody; cases symOpSortsData K.data.symEnvData entry.op <;> nomatch hBody
    | Op rhsOp rhsLeaves =>
      rw [K.proof.symEnv_eq] at hBody
      cases hRhsSorts : symOpSorts K.symEnv entry.op with
      | none =>
        rw [symOpSorts] at hRhsSorts
        rw [hRoot, hRhs, hRhsSorts] at hBody; nomatch hBody
      | some rhsSortsPair =>
        rcases rhsSortsPair with ⟨rhsArgSorts, rhsOutSort⟩
        have hRhsSortsD : symOpSortsData K.symEnv.toData entry.op = some (rhsArgSorts, rhsOutSort) := hRhsSorts
        rw [hRoot, hRhs, hRhsSortsD] at hBody
        dsimp only [SymEnv.toData] at hBody
        simp only [Bool.and_eq_true] at hBody
        rcases hBody with ⟨⟨⟨hSideOk, hRhsOpEq⟩, hOutSortEq⟩, hRhsMatch⟩
        have hOpEq : rhsOp = entry.op := SymOp.eq_of_beq hRhsOpEq
        have hSortEq : lhsOutSort = rhsOutSort := ScalarSort.eq_of_beq hOutSortEq
        subst hOpEq; subst hSortEq
        have hOutConcrete : lhsOutSort.isConcrete = true := symOpSorts_out_concrete hRhsSorts
        cases hLhs : r.lhs with
        | Var _ | Lit _ | Calc _ _ => rw [hLhs] at hRoot; nomatch hRoot
        | Op lhsOp lhsSubPats =>
          rw [hLhs] at hRoot; dsimp only [matchRuleLhsRoot] at hRoot
          cases hG : dag.get entry.loc.srcNode with
          | none => rw [hG] at hRoot; contradiction
          | some rootNode =>
            rw [hG] at hRoot
            cases rootNode with
            | param _ | «opaque» | litA _ _ | litB _ _ => contradiction
            | op1 nodeOp nodeArgs oA =>
            rw [K.proof.symEnv_eq] at hRoot
            cases hLhsSorts : symOpSorts K.symEnv lhsOp with
            | none => rw [symOpSorts] at hLhsSorts; rw [hLhsSorts] at hRoot; contradiction
            | some lhsSortsPair =>
              rcases lhsSortsPair with ⟨lhsChildSorts, lhsOutSort'⟩
              have hLhsSortsD : symOpSortsData K.symEnv.toData lhsOp = some (lhsChildSorts, lhsOutSort') := hLhsSorts
              rw [hLhsSortsD] at hRoot; dsimp only at hRoot
              cases hRootCond : (lhsOp.beq nodeOp && K.data.supportsRuleA oA) with
              | false => rw [hRootCond] at hRoot; contradiction
              | true =>
                rw [hRootCond] at hRoot; simp only [↓reduceIte] at hRoot
                cases hChildren : matchLhsChildren K.data dag [] lhsSubPats lhsChildSorts nodeArgs with
                | none => rw [hChildren] at hRoot; nomatch hRoot
                | some substF =>
                  rw [hChildren] at hRoot; simp at hRoot
                  rcases hRoot with ⟨hLhsSortEq, hSubstEq⟩
                  subst lhsOutSort'; subst substF
                  simp [Bool.and_eq_true] at hRootCond
                  have hLhsOpEq : lhsOp = nodeOp := SymOp.eq_of_beq hRootCond.1
                  subst hLhsOpEq
                  rcases hDag.dag_op1_sound entry.loc.srcNode lhsOp nodeArgs oA hG with
                    ⟨vA, argValsA, sPrev, _, hSopDef, hEnvOut, hArgsNode, hOpStep⟩
                  have hLhsSortsA : symOpSorts K.symEnv (K.sym_a oA) = some (lhsChildSorts, lhsOutSort) := by
                    rw [← hSopDef]; exact hLhsSorts
                  rcases K.sym_a_sound oA argValsA sPrev sPrev vA lhsChildSorts lhsOutSort hRootCond.2 hLhsSortsA hOpStep with
                    ⟨rawLhsArgs, rootResNat, hRel3Lhs, hEvalLhsOp, hSymAOut⟩
                  rcases matchLhsChildren_sound hDag lhsSubPats lhsChildSorts nodeArgs argValsA rawLhsArgs
                      hArgsNode hRel3Lhs (fullSubstInv_empty K npA nrA envA dag) hChildren with
                    ⟨valEnv, hFullSub, _, hEvalLhsChildren⟩
                  have hLhsEval : sym_eval K.symEnv r.lhs valEnv = some rootResNat := by
                    rw [hLhs]; simp only [sym_eval, hEvalLhsChildren, hSopDef]
                    exact hEvalLhsOp
                  have hSide : ruleSideHolds K.symEnv r.side valEnv := by
                    cases hs : r.side with
                    | none => simp [ruleSideHolds]
                    | some ref =>
                      rw [hs] at hSideOk
                      exact K.symEnv.checkSide_sound ref (ruleSubstToLitRadix subst) valEnv hFullSub.litSub hSideOk
                  have hRhsEvalEq : sym_eval K.symEnv r.rhs valEnv = some rootResNat := by
                    rw [← hRuleValid valEnv hSide]; exact hLhsEval
                  rcases matchRhsLeaves_sound hDag hFullSub rhsLeaves rhsArgSorts entry.args argValsB hTgtVals hRhsMatch with
                    ⟨rawRhsArgs, hEvalRhsLeaves, hRel3Rhs⟩
                  rw [hRhs] at hRhsEvalEq
                  simp only [sym_eval, hEvalRhsLeaves] at hRhsEvalEq
                  rw [hEntryOp] at hRhsSorts hRhsEvalEq
                  rcases K.sym_b_sound oB argValsB t rhsArgSorts lhsOutSort rawRhsArgs rootResNat
                      hSupB hRhsSorts hRel3Rhs hRhsEvalEq with ⟨vB, hStepB, hSymBOut⟩
                  exact ⟨vA, vB, hEnvOut, hStepB,
                         K.valRel_of_sym w lhsOutSort vA vB t rootResNat hOutConcrete hSymAOut hSymBOut⟩

/-! ### 6.5. Multi-Result Synchronization & Block-Entry Initialization Lemmas -/

private theorem bindOpaqueSrcSlots_spec {A B : Dialect}
    {dSym srcCap start count : Nat} {dag dag' : Radix (SymNode A B)}
    (hStartLe : start ≤ srcCap)
    (hBd : Radix.BoundedDepth dSym dag)
    (hCap : srcCap ≤ 16 ^ dSym)
    (hEmptyMid : ∀ j, start ≤ j → j < srcCap → dag.get j = none)
    (h : bindOpaqueSrcSlots dSym srcCap start count dag = some dag') :
    start + count ≤ srcCap ∧
    Radix.BoundedDepth dSym dag' ∧
    DagExtends dag dag' ∧
    (∀ j, j < start → dag'.get j = dag.get j) ∧
    (∀ j, start + count ≤ j → j < srcCap → dag'.get j = none) ∧
    (∀ j, srcCap ≤ j → dag'.get j = dag.get j) ∧
    (∀ j, start ≤ j → j < start + count → dag'.get j = some .opaque) := by
  induction count generalizing start dag with
  | zero =>
    simp [bindOpaqueSrcSlots] at h; subst h
    refine ⟨by omega, hBd, DagExtends.refl dag, fun _ _ => rfl, hEmptyMid,
            fun _ _ => rfl, fun _ h1 h2 => False.elim (by omega)⟩
  | succ k ih =>
    unfold bindOpaqueSrcSlots at h
    cases hLt : natBlt start srcCap with
    | false => rw [hLt] at h; simp at h
    | true =>
      rw [hLt] at h; simp only [ ↓reduceIte ] at h
      have hStartLt : start < srcCap := natBlt_eq_true.mp hLt
      have hPow : start < 16 ^ dSym := Nat.lt_of_lt_of_le hStartLt hCap
      let dag1 := dag.putDepth dSym start .opaque
      have hBd1 : Radix.BoundedDepth dSym dag1 :=
        Radix.boundedDepth_putDepth dSym dag start .opaque hBd
      have hSelf1 : dag1.get start = some .opaque :=
        Radix.get_putDepth_self dSym dag start .opaque hPow
      have hExt1 : DagExtends dag dag1 := by
        intro (nid : Nat) node hG
        have hne : nid ≠ start := by
          intro hEq; subst hEq; rw [hEmptyMid nid (Nat.le_refl nid) hStartLt] at hG; nomatch hG
        rw [Radix.get_putDepth_ne dSym dag start nid .opaque hBd hPow hne]
        exact hG
      have hEmpty1 : ∀ j, start + 1 ≤ j → j < srcCap → dag1.get j = none := by
        intro j hge hltS
        rw [Radix.get_putDepth_ne dSym dag start j .opaque hBd hPow (by omega)]
        exact hEmptyMid j (by omega) hltS
      rcases ih (by omega) hBd1 hEmpty1 h with ⟨hEndLe, hBd', hExt2, hLo', hEmp', hHi', hMid'⟩
      refine ⟨by omega, hBd', DagExtends.trans hExt1 hExt2, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [hLo' j (by omega)]
        exact Radix.get_putDepth_ne dSym dag start j .opaque hBd hPow (by omega)
      · intro j hge hltS; exact hEmp' j (by omega) hltS
      · intro j hge
        rw [hHi' j hge]
        exact Radix.get_putDepth_ne dSym dag start j .opaque hBd hPow (by omega)
      · intro j h1 h2
        by_cases hEq : j = start
        · subst j; exact hExt2 start .opaque hSelf1
        · exact hMid' j (by omega) (by omega)

private theorem bindSyncTgtSlots_spec
    {dTgt tgtCap tgtStart srcStart count : Nat} {ts ts' : Radix Nat}
    (hStartLe : tgtStart ≤ tgtCap)
    (hBd : Radix.BoundedDepth dTgt ts)
    (hCap : tgtCap ≤ 16 ^ dTgt)
    (h : bindSyncTgtSlots dTgt tgtCap tgtStart srcStart count ts = some ts') :
    tgtStart + count ≤ tgtCap ∧
    Radix.BoundedDepth dTgt ts' ∧
    (∀ j, j < tgtStart → ts'.get j = ts.get j) ∧
    (∀ i, i < count → ts'.get (tgtStart + i) = some (srcStart + i)) := by
  induction count generalizing tgtStart srcStart ts with
  | zero =>
    simp [bindSyncTgtSlots] at h; subst h
    exact ⟨by omega, hBd, fun _ _ => rfl, (fun _ hi => nomatch hi)⟩
  | succ k ih =>
    unfold bindSyncTgtSlots at h
    cases hLt : natBlt tgtStart tgtCap with
    | false => rw [hLt] at h; simp at h
    | true =>
      rw [hLt] at h; simp only [ ↓reduceIte ] at h
      have hStartLt : tgtStart < tgtCap := natBlt_eq_true.mp hLt
      have hPow : tgtStart < 16 ^ dTgt := Nat.lt_of_lt_of_le hStartLt hCap
      let ts1 := ts.putDepth dTgt tgtStart srcStart
      have hBd1 := Radix.boundedDepth_putDepth dTgt ts tgtStart srcStart hBd
      rcases ih (by omega) hBd1 h with ⟨hEndLe, hBd', hOld', hNew'⟩
      refine ⟨by omega, hBd', ?_, ?_⟩
      · intro j hj
        rw [hOld' j (by omega)]
        exact Radix.get_putDepth_ne dTgt ts tgtStart j srcStart hBd hPow (by omega)
      · intro i hi
        cases i with
        | zero =>
          simp only [Nat.add_zero]
          rw [hOld' tgtStart (by omega)]
          exact Radix.get_putDepth_self dTgt ts tgtStart srcStart hPow
        | succ i' =>
          have h1 : tgtStart + (i' + 1) = (tgtStart + 1) + i' := by omega
          have h2 : srcStart + (i' + 1) = (srcStart + 1) + i' := by omega
          rw [h1, h2]
          exact hNew' i' (by omega)

private theorem listRel2_nth {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (hRel : ListRel2 R xs ys) :
    ∀ (i : Nat), i < xs.length →
      ∃ x y, listNth xs i = some x ∧ listNth ys i = some y ∧ R x y := by
  induction xs generalizing ys with
  | nil => intro _ hi; nomatch hi
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim hRel
    | cons y ys =>
      intro i hi
      cases i with
      | zero => exact ⟨x, y, rfl, rfl, hRel.1⟩
      | succ i' => exact ih hRel.2 i' (Nat.lt_of_succ_lt_succ hi)

private theorem BlockDagInv.bindSyncResults {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat}
    {nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots tgtSlots' : Radix Nat} {dag dag' : Radix (SymNode A B)}
    {t t' : B.St} {resA : List A.Val} {resB : List B.Val}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (hLenEq : resA.length = resB.length)
    (hBO : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resA.length dag = some dag')
    (hBT : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resB.length tgtSlots = some tgtSlots')
    (hResRel : ListRel2 (fun xA xB => (K.inv w).valRel xA xB t') resA resB)
    (hValMono : ∀ v1 v2, (K.inv w).valRel v1 v2 t → (K.inv w).valRel v1 v2 t') :
    let envA' := bindResults dEnvA (npA + nrA) resA envA
    let envB' := bindResults dEnvB (npB + nrB) resB envB
    BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
      (nrA + resA.length) (nrB + resB.length) nextLit envA' envB' tgtSlots' dag' t' := by
  dsimp only
  have hCapSym : srcCap ≤ 16 ^ dSym := Nat.le_trans hInv.srcCap_le hInv.litCap_le
  rcases bindOpaqueSrcSlots_spec hInv.nrA_le hInv.bdDag hCapSym hInv.dag_empty_mid hBO with
    ⟨hEndSrc, hBdDag', hExtDag, hLoEq, hEmpMid', hHiEq, hMidOpaque⟩
  rcases bindSyncTgtSlots_spec hInv.nrB_le hInv.bdTgtSlots hInv.tgtCap_le hBT with
    ⟨hEndTgt, hBdTgt', hTgtOld, hTgtNew⟩
  have hFitA : (npA + nrA) + resA.length ≤ 16 ^ dEnvA :=
    Nat.le_trans hEndSrc hInv.srcEnv_le
  have hFitB : (npB + nrB) + resB.length ≤ 16 ^ dEnvB :=
    Nat.le_trans hEndTgt hInv.tgtCap_env
  have hEnvAOld : ∀ j, j < npA + nrA →
      (bindResults dEnvA (npA + nrA) resA envA).get j = envA.get j := by
    intro j hj
    rw [bindResults_eq_ofListDepthAux, Radix.get_ofListDepthAux dEnvA resA (npA + nrA) envA hInv.bdEnvA hFitA j]
    split
    · next hc => exfalso; omega
    · rfl
  have hEnvANew : ∀ i, i < resA.length →
      (bindResults dEnvA (npA + nrA) resA envA).get (npA + nrA + i) = listNth resA i := by
    intro i hi
    rw [bindResults_eq_ofListDepthAux, Radix.get_ofListDepthAux dEnvA resA (npA + nrA) envA hInv.bdEnvA hFitA (npA + nrA + i)]
    split
    · have hSub : npA + nrA + i - (npA + nrA) = i := by omega
      rw [hSub]
    · next hnc => exfalso; apply hnc; exact ⟨by omega, by omega⟩
  have hEnvBOld : ∀ j, j < npB + nrB →
      (bindResults dEnvB (npB + nrB) resB envB).get j = envB.get j := by
    intro j hj
    rw [bindResults_eq_ofListDepthAux, Radix.get_ofListDepthAux dEnvB resB (npB + nrB) envB hInv.bdEnvB hFitB j]
    split
    · next hc => exfalso; omega
    · rfl
  have hEnvBNew : ∀ i, i < resB.length →
      (bindResults dEnvB (npB + nrB) resB envB).get (npB + nrB + i) = listNth resB i := by
    intro i hi
    rw [bindResults_eq_ofListDepthAux, Radix.get_ofListDepthAux dEnvB resB (npB + nrB) envB hInv.bdEnvB hFitB (npB + nrB + i)]
    split
    · have hSub : npB + nrB + i - (npB + nrB) = i := by omega
      rw [hSub]
    · next hnc => exfalso; apply hnc; exact ⟨by omega, by omega⟩
  have liftOldOp1Args :
      ∀ {ids : List Nat} {vals : List A.Val},
        ListRel2 (fun argId argVal =>
          (argId < npA + nrA ∧ envA.get argId = some argVal) ∨
          (∃ optN, dag.get argId = some (.litA argVal optN))) ids vals →
        ListRel2 (fun argId argVal =>
          (argId < npA + (nrA + resA.length) ∧ (bindResults dEnvA (npA + nrA) resA envA).get argId = some argVal) ∨
          (∃ optN, dag'.get argId = some (.litA argVal optN))) ids vals := by
    intro ids vals hR
    induction ids generalizing vals with
    | nil => cases vals <;> exact hR
    | cons aid aids ih =>
      cases vals with
      | nil => exact hR
      | cons av avs =>
        refine ⟨?_, ih hR.2⟩
        rcases hR.1 with ⟨hlt, hE⟩ | ⟨optN, hL⟩
        · exact Or.inl ⟨by omega, by rw [hEnvAOld aid hlt]; exact hE⟩
        · exact Or.inr ⟨optN, hExtDag aid _ hL⟩
  refine
    { bdDag := hBdDag'
      bdTgtSlots := hBdTgt'
      bdEnvA := by
        rw [bindResults_eq_ofListDepthAux]
        exact Radix.boundedDepth_ofListDepthAux dEnvA resA (npA + nrA) envA hInv.bdEnvA
      bdEnvB := by
        rw [bindResults_eq_ofListDepthAux]
        exact Radix.boundedDepth_ofListDepthAux dEnvB resB (npB + nrB) envB hInv.bdEnvB
      srcCap_le := hInv.srcCap_le
      litCap_le := hInv.litCap_le
      srcEnv_le := hInv.srcEnv_le
      tgtCap_le := hInv.tgtCap_le
      tgtCap_env := hInv.tgtCap_env
      nrA_le := by omega
      nrB_le := by omega
      srcCap_lit := hInv.srcCap_lit
      dag_empty_mid := fun j hge hltS => hEmpMid' j (by omega) hltS
      dag_empty_hi := by
        intro j hge
        rw [hHiEq j (Nat.le_trans hInv.srcCap_lit hge)]
        exact hInv.dag_empty_hi j hge
      envA_populated := by
        intro j hj
        by_cases hOld : j < npA + nrA
        · rcases hInv.envA_populated j hOld with ⟨v, hv⟩
          exact ⟨v, by rw [hEnvAOld j hOld]; exact hv⟩
        · have hi : j - (npA + nrA) < resA.length := by omega
          rcases listNth_of_lt resA hi with ⟨v, hv⟩
          have hjEq : npA + nrA + (j - (npA + nrA)) = j := by omega
          refine ⟨v, ?_⟩
          rw [← hjEq, hEnvANew _ hi]
          exact hv
      dag_litA := by
        intro nid v0 opt0 hG
        by_cases hGe : srcCap ≤ nid
        · rw [hHiEq nid hGe] at hG; exact hInv.dag_litA nid v0 opt0 hG
        · by_cases hMid : npA + nrA ≤ nid
          · by_cases hIn : nid < npA + nrA + resA.length
            · rw [hMidOpaque nid hMid hIn] at hG; nomatch hG
            · rw [hEmpMid' nid (by omega) (by omega)] at hG; nomatch hG
          · rw [hLoEq nid (by omega)] at hG
            exact hInv.dag_litA nid v0 opt0 hG
      dag_litB := by
        intro nid v0 opt0 hG
        by_cases hGe : srcCap ≤ nid
        · rw [hHiEq nid hGe] at hG; exact hInv.dag_litB nid v0 opt0 hG
        · by_cases hMid : npA + nrA ≤ nid
          · by_cases hIn : nid < npA + nrA + resA.length
            · rw [hMidOpaque nid hMid hIn] at hG; nomatch hG
            · rw [hEmpMid' nid (by omega) (by omega)] at hG; nomatch hG
          · rw [hLoEq nid (by omega)] at hG
            exact hInv.dag_litB nid v0 opt0 hG
      dag_src_range := by
        intro nid node hG
        by_cases hGe : srcCap ≤ nid
        · rw [hHiEq nid hGe] at hG
          have hR := hInv.dag_src_range nid node hG
          cases node <;> dsimp at hR ⊢ <;> first | omega | exact hR
        · by_cases hMid : npA + nrA ≤ nid
          · by_cases hIn : nid < npA + nrA + resA.length
            · rw [hMidOpaque nid hMid hIn] at hG
              injection hG with hn; subst hn; dsimp; omega
            · rw [hEmpMid' nid (by omega) (by omega)] at hG; nomatch hG
          · rw [hLoEq nid (by omega)] at hG
            have hR := hInv.dag_src_range nid node hG
            cases node <;> dsimp at hR ⊢ <;> first | omega | exact hR
      dag_op1_sound := by
        intro nid sop argIds oA hG
        have hOldId : nid < npA + nrA := by
          by_cases hGe : srcCap ≤ nid
          · rw [hHiEq nid hGe] at hG
            have hR := hInv.dag_src_range nid (.op1 sop argIds oA) hG; dsimp at hR; omega
          · by_cases hMid : npA + nrA ≤ nid
            · by_cases hIn : nid < npA + nrA + resA.length
              · rw [hMidOpaque nid hMid hIn] at hG; nomatch hG
              · rw [hEmpMid' nid (by omega) (by omega)] at hG; nomatch hG
            · omega
        rw [hLoEq nid hOldId] at hG
        rcases hInv.dag_op1_sound nid sop argIds oA hG with ⟨vOut, aVals, sPrev, hIdLt, hSop, hEOut, hAR, hOpS⟩
        refine ⟨vOut, aVals, sPrev, by omega, hSop, ?_, liftOldOp1Args hAR, hOpS⟩
        rw [hEnvAOld nid hIdLt]; exact hEOut
      tgt_slot_sound := by
        intro j hj
        by_cases hOld : j < npB + nrB
        · rcases hInv.tgt_slot_sound j hOld with ⟨srcId, vA, vB, hSrcLt, hSlot, hEA, hEB, hRel⟩
          refine ⟨srcId, vA, vB, by omega, ?_, ?_, ?_, hValMono vA vB hRel⟩
          · rw [hTgtOld j hOld]; exact hSlot
          · rw [hEnvAOld srcId hSrcLt]; exact hEA
          · rw [hEnvBOld j hOld]; exact hEB
        · let off := j - (npB + nrB)
          have hiB : off < resB.length := by omega
          have hiA : off < resA.length := by omega
          have hjEq : npB + nrB + off = j := by omega
          rcases listRel2_nth hResRel off hiA with ⟨vA, vB, hNthA, hNthB, hRel'⟩
          refine ⟨npA + nrA + off, vA, vB, by omega, ?_, ?_, ?_, hRel'⟩
          · rw [← hjEq]; exact hTgtNew off hiB
          · rw [hEnvANew off hiA]; exact hNthA
          · rw [← hjEq, hEnvBNew off hiB]; exact hNthB }

private theorem initSrcParamsDag_spec {A B : Dialect}
    (dSym count start : Nat) (acc : Radix (SymNode A B))
    (hBd : Radix.BoundedDepth dSym acc)
    (hFit : start + count ≤ 16 ^ dSym) :
    Radix.BoundedDepth dSym (initSrcParamsDag dSym count start acc) ∧
    ∀ j, (initSrcParamsDag dSym count start acc).get j =
      if Nat.ble start j && natBlt j (start + count) then some (.param j) else acc.get j := by
  induction count generalizing start acc with
  | zero =>
    refine ⟨hBd, fun j => ?_⟩
    simp only [initSrcParamsDag]
    cases hC : (Nat.ble start j && natBlt j (start + 0)) with
    | false => rfl
    | true =>
      exfalso; simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true] at hC; omega
  | succ k ih =>
    have hPow : start < 16 ^ dSym := by omega
    let acc1 := acc.putDepth dSym start (.param start)
    have hBd1 := Radix.boundedDepth_putDepth dSym acc start (.param start) hBd
    rcases ih (start + 1) acc1 hBd1 (by omega) with ⟨hBdF, hGetF⟩
    refine ⟨hBdF, fun j => ?_⟩
    simp only [initSrcParamsDag]
    rw [hGetF j]
    cases hC1 : (Nat.ble (start + 1) j && natBlt j (start + 1 + k)) with
    | true =>
      cases hC2 : (Nat.ble start j && natBlt j (start + (k + 1))) with
      | true => rfl
      | false =>
        exfalso
        simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true] at hC1
        have h2 : (Nat.ble start j && natBlt j (start + (k + 1))) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true]; exact ⟨by omega, by omega⟩
        rw [hC2] at h2; nomatch h2
    | false =>
      cases hC2 : (Nat.ble start j && natBlt j (start + (k + 1))) with
      | true =>
        have hEq : j = start := by
          simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true] at hC2
          by_cases hgt : start + 1 ≤ j
          · have h1 : (Nat.ble (start + 1) j && natBlt j (start + 1 + k)) = true := by
              simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true]; exact ⟨by omega, by omega⟩
            rw [hC1] at h1; nomatch h1
          · omega
        subst j
        exact Radix.get_putDepth_self dSym acc start (.param start) hPow
      | false =>
        have hNe : j ≠ start := by
          intro hEq; subst j
          have h2 : (Nat.ble start start && natBlt start (start + (k + 1))) = true := by
            simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true]; exact ⟨by omega, by omega⟩
          rw [hC2] at h2; nomatch h2
        exact Radix.get_putDepth_ne dSym acc start j (.param start) hBd hPow hNe

private theorem blockEntry_dagInv {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (K : SymCorr A B) (w : SimWitness)
    (blkA : Block A) (blkB : Block B) (hm : HeadMap)
    (psA : List A.Val) (psB : List B.Val) (t : B.St)
    (hLenA : psA.length = blkA.params.length)
    (hLenB : psB.length = blkB.params.length)
    (hLenHm : hm.paramNodes.length = blkB.params.length)
    (hBelow : allNodesBelow blkA.params.length hm.paramNodes = true)
    (hParamRel : ∀ j, j < blkB.params.length →
      ∃ k vA vB,
        listNth hm.paramNodes j = some k ∧
        listNth psA k = some vA ∧
        listNth psB j = some vB ∧
        (K.inv w).valRel vA vB t) :
    let npA := blkA.params.length
    let npB := blkB.params.length
    let srcCap := npA + countBlockRes blkA.body
    let tgtCap := npB + countBlockRes blkB.body
    let litCap := srcCap + countBlockLits blkA + countBlockLits blkB + 1
    let dSym := Radix.depthFor litCap
    let dTgt := Radix.depthFor tgtCap
    let dEnvA := Radix.depthFor (psA.length + countBlockRes blkA.body)
    let dEnvB := Radix.depthFor (psB.length + countBlockRes blkB.body)
    let envA0 := Radix.ofListDepth dEnvA psA
    let envB0 := Radix.ofListDepth dEnvB psB
    let dag0 := initSrcParamsDag (A := A) (B := B) dSym npA 0 .empty
    let tgtSlots0 := Radix.ofListDepth dTgt hm.paramNodes
    BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
      0 0 srcCap envA0 envB0 tgtSlots0 dag0 t := by
  intro npA npB srcCap tgtCap litCap dSym dTgt dEnvA dEnvB envA0 envB0 dag0 tgtSlots0
  have hLitPow : litCap ≤ 16 ^ dSym := Radix.le_pow_depthFor litCap
  have hSrcLeLit : srcCap ≤ litCap := by omega
  have hTgtPow : tgtCap ≤ 16 ^ dTgt := Radix.le_pow_depthFor tgtCap
  have hSrcEnvEq : psA.length + countBlockRes blkA.body = srcCap := by rw [hLenA]
  have hTgtEnvEq : psB.length + countBlockRes blkB.body = tgtCap := by rw [hLenB]
  have hSrcEnvPow : srcCap ≤ 16 ^ dEnvA := by
    dsimp only [dEnvA]; rw [hSrcEnvEq]; exact Radix.le_pow_depthFor srcCap
  have hTgtEnvPow : tgtCap ≤ 16 ^ dEnvB := by
    dsimp only [dEnvB]; rw [hTgtEnvEq]; exact Radix.le_pow_depthFor tgtCap
  have hNpAFit : 0 + npA ≤ 16 ^ dSym := by omega
  rcases initSrcParamsDag_spec (A := A) (B := B) dSym npA 0 .empty
      (Radix.boundedDepth_empty dSym) hNpAFit with ⟨hBdDag0, hGetDag0⟩
  have hBelowNth : ∀ j k, listNth hm.paramNodes j = some k → k < npA := by
    clear hParamRel
    have hGen : ∀ (ns : List Nat), allNodesBelow npA ns = true →
        ∀ j k, listNth ns j = some k → k < npA := by
      intro ns
      induction ns with
      | nil => intro _ _ _ hg; nomatch hg
      | cons x xs ih =>
        intro hAll j k hg
        simp [allNodesBelow, Bool.and_eq_true, natBlt_eq_true] at hAll
        cases j with
        | zero => injection hg with hEq; subst hEq; exact hAll.1
        | succ j' => exact ih hAll.2 j' k hg
    exact hGen hm.paramNodes hBelow
  refine
    { bdDag := hBdDag0
      bdTgtSlots := Radix.boundedDepth_ofListDepthAux dTgt hm.paramNodes 0 .empty (Radix.boundedDepth_empty _)
      bdEnvA := Radix.boundedDepth_ofListDepthAux dEnvA psA 0 .empty (Radix.boundedDepth_empty _)
      bdEnvB := Radix.boundedDepth_ofListDepthAux dEnvB psB 0 .empty (Radix.boundedDepth_empty _)
      srcCap_le := hSrcLeLit
      litCap_le := hLitPow
      srcEnv_le := hSrcEnvPow
      tgtCap_le := hTgtPow
      tgtCap_env := hTgtEnvPow
      nrA_le := by omega
      nrB_le := by omega
      srcCap_lit := Nat.le_refl srcCap
      dag_empty_mid := by
        intro j hge _
        dsimp only [dag0]; rw [hGetDag0 j]
        cases hC : (Nat.ble 0 j && natBlt j (0 + npA)) with
        | false => rfl
        | true =>
          exfalso; simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true] at hC; omega
      dag_empty_hi := by
        intro j hge
        dsimp only [dag0]; rw [hGetDag0 j]
        cases hC : (Nat.ble 0 j && natBlt j (0 + npA)) with
        | false => rfl
        | true =>
          exfalso; simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true] at hC; omega
      envA_populated := by
        intro j hj
        have hjPs : j < psA.length := by omega
        rcases listNth_of_lt psA hjPs with ⟨vA, hNth⟩
        refine ⟨vA, ?_⟩
        show (Radix.ofListDepthAux dEnvA psA 0 .empty).get j = some vA
        rw [Radix.get_ofListDepthAux dEnvA psA 0 .empty (Radix.boundedDepth_empty _) (by omega) j]
        have ht : 0 ≤ j ∧ j < 0 + psA.length := ⟨Nat.zero_le j, by omega⟩
        simp only [ht, and_self, ↓reduceIte, Nat.sub_zero]
        exact hNth
      dag_litA := by
        intro nid v0 opt0 hG
        dsimp only [dag0] at hG; rw [hGetDag0 nid] at hG
        cases hC : (Nat.ble 0 nid && natBlt nid (0 + npA)) <;> rw [hC] at hG <;> nomatch hG
      dag_litB := by
        intro nid v0 opt0 hG
        dsimp only [dag0] at hG; rw [hGetDag0 nid] at hG
        cases hC : (Nat.ble 0 nid && natBlt nid (0 + npA)) <;> rw [hC] at hG <;> nomatch hG
      dag_src_range := by
        intro nid node hG
        dsimp only [dag0] at hG; rw [hGetDag0 nid] at hG
        cases hC : (Nat.ble 0 nid && natBlt nid (0 + npA)) with
        | false => rw [hC] at hG; nomatch hG
        | true =>
          rw [hC] at hG; injection hG with hn; subst hn
          simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true] at hC; dsimp; omega
      dag_op1_sound := by
        intro nid sop argIds oA hG
        dsimp only [dag0] at hG; rw [hGetDag0 nid] at hG
        cases hC : (Nat.ble 0 nid && natBlt nid (0 + npA)) <;> rw [hC] at hG <;> nomatch hG
      tgt_slot_sound := by
        intro j hj
        have hjB : j < blkB.params.length := by omega
        rcases hParamRel j hjB with ⟨k, vA, vB, hNthHm, hNthA, hNthB, hRel⟩
        have hkLt : k < npA := hBelowNth j k hNthHm
        refine ⟨k, vA, vB, by omega, ?_, ?_, ?_, hRel⟩
        · show (Radix.ofListDepthAux dTgt hm.paramNodes 0 .empty).get j = some k
          rw [Radix.get_ofListDepthAux dTgt hm.paramNodes 0 .empty (Radix.boundedDepth_empty _) (by omega) j]
          have ht : 0 ≤ j ∧ j < 0 + hm.paramNodes.length := ⟨Nat.zero_le j, by omega⟩
          simp only [ht, and_self, ↓reduceIte, Nat.sub_zero]; exact hNthHm
        · show (Radix.ofListDepthAux dEnvA psA 0 .empty).get k = some vA
          rw [Radix.get_ofListDepthAux dEnvA psA 0 .empty (Radix.boundedDepth_empty _) (by omega) k]
          have ht : 0 ≤ k ∧ k < 0 + psA.length := ⟨Nat.zero_le k, by omega⟩
          simp only [ht, and_self, ↓reduceIte, Nat.sub_zero]; exact hNthA
        · show (Radix.ofListDepthAux dEnvB psB 0 .empty).get j = some vB
          rw [Radix.get_ofListDepthAux dEnvB psB 0 .empty (Radix.boundedDepth_empty _) (by omega) j]
          have ht : 0 ≤ j ∧ j < 0 + psB.length := ⟨Nat.zero_le j, by omega⟩
          simp only [ht, and_self, ↓reduceIte, Nat.sub_zero]; exact hNthB }

/-! ### 6.6. Edge, Terminator, Instruction & Fuel-Induction Simulation Theorem (`Sim.sound_fun`) -/

private theorem isIdentityNodes_nth :
    ∀ (count start : Nat) (ns : List Nat),
      isIdentityNodes start count ns = true →
      ns.length = count ∧
      (∀ k, k ∈ ns → k < start + count) ∧
      (∀ j, j < count → listNth ns j = some (start + j))
  | 0, start, ns, h => by
    cases ns <;> simp [isIdentityNodes] at h
    exact ⟨rfl, (fun _ hk => nomatch hk), (fun _ hj => nomatch hj)⟩
  | count + 1, start, ns, h => by
    cases ns with
    | nil => simp [isIdentityNodes] at h
    | cons x xs =>
      simp only [isIdentityNodes, Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨h1, h2⟩
      subst x
      rcases isIdentityNodes_nth count (start + 1) xs h2 with ⟨hLen, hMem, hNth⟩
      refine ⟨by simp [hLen], ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hTail
        · omega
        · have := hMem k hTail; omega
      · intro j hj
        cases j with
        | zero => simp [listNth]
        | succ j' =>
          have hSub := hNth j' (Nat.lt_of_succ_lt_succ hj)
          have hAdd : (start + 1) + j' = start + (j' + 1) := by omega
          rw [← hAdd]; exact hSub

private theorem checkParamMapArgs_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {npA nrA srcCap : Nat} {envA : Radix A.Val} {dag : Radix (SymNode A B)} {t : B.St}
    (hNrLe : npA + nrA ≤ srcCap)
    (hSrcRange : ∀ nid node, dag.get nid = some node →
      match node with
      | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
      | .litA _ _ | .litB _ _ => srcCap ≤ nid)
    {srcIds tgtIds paramNodes : List Nat} {valsA : List A.Val} {valsB : List B.Val}
    (hVA : ListRel2 (srcNodeVal npA nrA envA dag) srcIds valsA)
    (hVB : ListRel2 (tgtNodeVal K w npA nrA envA dag t) tgtIds valsB)
    (hChk : checkParamMapArgs K.litEq dag srcIds srcIds.length paramNodes tgtIds = true) :
    paramNodes.length = valsB.length ∧
    (∀ k, k ∈ paramNodes → k < srcIds.length) ∧
    (∀ j, j < valsB.length →
      ∃ k vA vB,
        listNth paramNodes j = some k ∧
        listNth valsA k = some vA ∧
        listNth valsB j = some vB ∧
        (K.inv w).valRel vA vB t) := by
  induction paramNodes generalizing tgtIds valsB with
  | nil =>
    cases tgtIds <;> simp [checkParamMapArgs] at hChk
    cases valsB <;> try exact False.elim hVB
    exact ⟨rfl, (fun _ h => nomatch h), (fun _ hj => nomatch hj)⟩
  | cons k pRest ih =>
    cases tgtIds with
    | nil => simp [checkParamMapArgs] at hChk
    | cons tgtId tRest =>
      cases valsB with
      | nil => exact False.elim hVB
      | cons vB vBRest =>
        unfold checkParamMapArgs at hChk
        cases hkLt : natBlt k srcIds.length with
        | false => rw [hkLt] at hChk; simp at hChk
        | true =>
          rw [hkLt] at hChk; simp only [ ↓reduceIte ] at hChk
          have hk : k < srcIds.length := natBlt_eq_true.mp hkLt
          rcases listRel2_nth hVA k hk with ⟨srcId, vA, hNthId, hNthVA, hSrcVal⟩
          rw [hNthId] at hChk
          simp only [Bool.and_eq_true] at hChk
          rcases ih hVB.2 hChk.2 with ⟨hLenRest, hBelowRest, hRelRest⟩
          refine ⟨by simp [hLenRest], ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hTail
            · exact hk
            · exact hBelowRest x hTail
          · intro j hj
            cases j with
            | zero =>
              exact ⟨k, vA, vB, rfl, hNthVA, rfl,
                     nodesEquiv_valRel hRepr hNrLe hSrcRange hChk.1 hSrcVal hVB.1⟩
            | succ j' =>
              exact hRelRest j' (Nat.lt_of_succ_lt_succ hj)

private theorem allNodesBelow_of_mem {bound : Nat} :
    ∀ (ns : List Nat), (∀ k, k ∈ ns → k < bound) → allNodesBelow bound ns = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [allNodesBelow, Bool.and_eq_true, natBlt_eq_true]
    exact ⟨h x (.head _),
           allNodesBelow_of_mem xs (fun k hk => h k (.tail _ hk))⟩

private theorem checkSimEdge_preserves_inv {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {fa : Fun A} {fb : Fun B} {heads : Tree Nat HeadMap}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag dag' : Radix (SymNode A B)} {nextLit' : Nat} {t : B.St}
    {eA : Edge A} {eB : Edge B}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (hE : checkSimEdge K.data fa fb heads dSym npA nrA npB nrB litCap tgtSlots dag nextLit eA eB =
          some (dag', nextLit')) :
    BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
      nrA nrB nextLit' envA envB tgtSlots dag' t := by
  unfold checkSimEdge at hE
  cases h1 : heads.getNat eB.to with
  | none => rw [h1] at hE; contradiction
  | some succHm =>
    cases h2 : fa.blocks.getNat eA.to with
    | none => rw [h1, h2] at hE; contradiction
    | some succBlkA =>
      cases h3 : fb.blocks.getNat eB.to with
      | none => rw [h1, h2, h3] at hE; contradiction
      | some succBlkB =>
        rw [h1, h2, h3] at hE; dsimp only at hE
        have hE := (ite_opt_eq_some hE).2
        cases hRA : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit eA.args with
        | none => rw [hRA] at hE; contradiction
        | some raPair =>
          rcases raPair with ⟨_, dag1, next1⟩
          rw [hRA] at hE; dsimp only at hE
          rcases resolveSrcOpnds_sound hInv hRA with ⟨_, _, _, _, hInv1⟩
          cases hRB : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 eB.args with
          | none => rw [hRB] at hE; contradiction
          | some rbPair =>
            rcases rbPair with ⟨_, dag2, next2⟩
            rw [hRB] at hE; dsimp only at hE
            rcases resolveTgtOpnds_sound hInv1 hRB with ⟨_, _, _, _, hInv2⟩
            have hE := (ite_opt_eq_some hE).2
            simp at hE; rcases hE with ⟨rfl, rfl⟩
            exact hInv2

private theorem checkSwitchCases_inv_and_getNat {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {fa : Fun A} {fb : Fun B} {heads : Tree Nat HeadMap}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag dag' : Radix (SymNode A B)} {nextLit' : Nat} {t : B.St}
    {casesA : Tree Nat (Edge A)} {casesB : Tree Nat (Edge B)}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (hChk : checkSwitchCases K.data fa fb heads dSym npA nrA npB nrB litCap tgtSlots
              casesA casesB dag nextLit = some (dag', nextLit')) :
    BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
      nrA nrB nextLit' envA envB tgtSlots dag' t ∧
    (∀ k,
      (casesA.getNat k = none ∧ casesB.getNat k = none) ∨
      (∃ eA eB d1 n1 d2 n2,
        casesA.getNat k = some eA ∧
        casesB.getNat k = some eB ∧
        BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
          nrA nrB n1 envA envB tgtSlots d1 t ∧
        checkSimEdge K.data fa fb heads dSym npA nrA npB nrB litCap tgtSlots d1 n1 eA eB = some (d2, n2))) := by
  induction casesA generalizing casesB dag nextLit dag' nextLit' with
  | leaf =>
    cases casesB <;> simp [checkSwitchCases] at hChk
    rcases hChk with ⟨rfl, rfl⟩
    exact ⟨hInv, fun _ => Or.inl ⟨rfl, rfl⟩⟩
  | node lA kA eA rA ihl ihr =>
    cases casesB with
    | leaf => simp [checkSwitchCases] at hChk
    | node lB kB eB rB =>
      unfold checkSwitchCases at hChk
      cases hkEq : Nat.beq kA kB with
      | false => rw [hkEq] at hChk; simp at hChk
      | true =>
        rw [hkEq] at hChk; simp only [ ↓reduceIte ] at hChk
        have hkAB : kA = kB := Nat.eq_of_beq_eq_true hkEq
        subst hkAB
        cases hL : checkSwitchCases K.data fa fb heads dSym npA nrA npB nrB litCap tgtSlots lA lB dag nextLit with
        | none => rw [hL] at hChk; nomatch hChk
        | some pL =>
          rcases pL with ⟨d1, n1⟩
          rw [hL] at hChk; dsimp only at hChk
          rcases ihl hInv hL with ⟨hInv1, hGetL⟩
          cases hE : checkSimEdge K.data fa fb heads dSym npA nrA npB nrB litCap tgtSlots d1 n1 eA eB with
          | none => rw [hE] at hChk; nomatch hChk
          | some pE =>
            rcases pE with ⟨d2, n2⟩
            rw [hE] at hChk; dsimp only at hChk
            have hInv2 := checkSimEdge_preserves_inv hInv1 hE
            rcases ihr hInv2 hChk with ⟨hInv3, hGetR⟩
            refine ⟨hInv3, fun k => ?_⟩
            simp only [Tree.getNat, Tree.getBy]
            cases hEqK : Nat.beq k kA with
            | true => exact Or.inr ⟨eA, eB, d1, n1, d2, n2, rfl, rfl, hInv1, hE⟩
            | false =>
              cases hLtK : natBlt k kA with
              | true => exact hGetL k
              | false => exact hGetR k

private theorem evalOpnds_length {D : Dialect} {np nr : Nat} {env : Radix D.Val} :
    ∀ (ops : List (Opnd D)) (vs : List D.Val),
      evalOpnds np nr env ops = some vs → vs.length = ops.length
  | [], vs, h => by simp [evalOpnds] at h; subst h; rfl
  | o :: os, vs, h => by
    unfold evalOpnds at h
    cases h1 : evalOpnd np nr env o with
    | none => rw [h1] at h; nomatch h
    | some v =>
      rw [h1] at h; dsimp only at h
      cases h2 : evalOpnds np nr env os with
      | none => rw [h2] at h; nomatch h
      | some vsRest =>
        rw [h2] at h; simp at h; subst h
        simp [evalOpnds_length os vsRest h2]

private theorem checkSimEdge_step {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {fa : Fun A} {fb : Fun B} {heads : Tree Nat HeadMap}
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap nrA nrB nextLit : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val}
    {tgtSlots : Radix Nat} {dag dag' : Radix (SymNode A B)} {nextLit' : Nat} {t : B.St}
    {eA : Edge A} {eB : Edge B}
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
              nrA nrB nextLit envA envB tgtSlots dag t)
    (hE : checkSimEdge K.data fa fb heads dSym npA nrA npB nrB litCap tgtSlots dag nextLit eA eB =
          some (dag', nextLit')) :
    ∃ (succHm : HeadMap) (succBlkA : Block A) (succBlkB : Block B)
      (valsA : List A.Val) (valsB : List B.Val),
      heads.getNat eB.to = some succHm ∧
      succHm.srcBlk = eA.to ∧
      fa.blocks.getNat eA.to = some succBlkA ∧
      fb.blocks.getNat eB.to = some succBlkB ∧
      evalOpnds npA nrA envA eA.args = some valsA ∧
      evalOpnds npB nrB envB eB.args = some valsB ∧
      valsA.length = succBlkA.params.length ∧
      valsB.length = succBlkB.params.length ∧
      succHm.paramNodes.length = succBlkB.params.length ∧
      allNodesBelow succBlkA.params.length succHm.paramNodes = true ∧
      (∀ j, j < succBlkB.params.length →
        ∃ k vA vB,
          listNth succHm.paramNodes j = some k ∧
          listNth valsA k = some vA ∧
          listNth valsB j = some vB ∧
          (K.inv w).valRel vA vB t) := by
  unfold checkSimEdge at hE
  cases hHm : heads.getNat eB.to with
  | none => rw [hHm] at hE; contradiction
  | some succHm =>
  cases hBA : fa.blocks.getNat eA.to with
  | none => rw [hHm, hBA] at hE; contradiction
  | some succBlkA =>
  cases hBB : fb.blocks.getNat eB.to with
  | none => rw [hHm, hBA, hBB] at hE; contradiction
  | some succBlkB =>
  rw [hHm, hBA, hBB] at hE; dsimp only at hE
  cases hHdr : (Nat.beq succHm.srcBlk eA.to &&
                Nat.beq eA.args.length succBlkA.params.length &&
                Nat.beq eB.args.length succBlkB.params.length &&
                Nat.beq succHm.paramNodes.length succBlkB.params.length) with
  | false => rw [hHdr] at hE; simp at hE
  | true =>
    rw [hHdr] at hE; simp only [ ↓reduceIte ] at hE
    simp only [Bool.and_eq_true, Nat.beq_eq] at hHdr
    rcases hHdr with ⟨⟨⟨hSrcEq, hLenArgsA⟩, hLenArgsB⟩, hLenHm⟩
    cases hRA : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit eA.args with
    | none => rw [hRA] at hE; nomatch hE
    | some raPair =>
      rcases raPair with ⟨srcIds, dag1, next1⟩
      rw [hRA] at hE; dsimp only at hE
      rcases resolveSrcOpnds_sound hInv hRA with ⟨valsA, hEvA, hVA, hExt1, hInv1⟩
      cases hRB : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 eB.args with
      | none => rw [hRB] at hE; nomatch hE
      | some rbPair =>
        rcases rbPair with ⟨tgtIds, dag2, next2⟩
        rw [hRB] at hE; dsimp only at hE
        rcases resolveTgtOpnds_sound hInv1 hRB with ⟨valsB, hEvB, hVB, hExt2, hInv2⟩
        have hVA2 : ListRel2 (srcNodeVal npA nrA envA dag2) srcIds valsA :=
          srcNodeValList_mono_lit hExt2 hVA
        have hRange2 : ∀ nid node, dag2.get nid = some node →
            match node with
            | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
            | .litA _ _ | .litB _ _ => srcCap ≤ nid := by
          intro nid node hG
          have hR := hInv2.dag_src_range nid node hG
          cases node <;> first | exact hR | exact hR.1
        have hLenValsA : valsA.length = succBlkA.params.length := by
          rw [evalOpnds_length eA.args valsA hEvA]; exact hLenArgsA
        have hSrcIdsLen : srcIds.length = succBlkA.params.length := by
          rw [hVA2.length_eq]; exact hLenValsA
        have hLenValsB : valsB.length = succBlkB.params.length := by
          rw [evalOpnds_length eB.args valsB hEvB]; exact hLenArgsB
        cases hId : isIdentityNodes 0 srcIds.length succHm.paramNodes with
        | true =>
          rw [hId] at hE; simp only [↓reduceIte] at hE
          have hEqv := (ite_opt_eq_some hE).1
          have hRelVals : ListRel2 (fun xA xB => (K.inv w).valRel xA xB t) valsA valsB :=
            nodesEquivList_valRel hRepr hInv2.nrA_le hRange2 hEqv hVA2 hVB
          rcases isIdentityNodes_nth srcIds.length 0 succHm.paramNodes hId with ⟨hIdLen, hIdMem, hIdNth⟩
          refine ⟨succHm, succBlkA, succBlkB, valsA, valsB, rfl, hSrcEq, rfl, rfl,
                  hEvA, hEvB, hLenValsA, hLenValsB, hLenHm, ?_, ?_⟩
          · apply allNodesBelow_of_mem
            intro k hk; rw [← hSrcIdsLen]; simpa using hIdMem k hk
          · intro j hj
            have hjId : j < srcIds.length := by omega
            have hjVA : j < valsA.length := by rw [← hVA2.length_eq]; exact hjId
            rcases listRel2_nth hRelVals j hjVA with ⟨vA, vB, hNthA, hNthB, hRelV⟩
            refine ⟨j, vA, vB, ?_, hNthA, hNthB, hRelV⟩
            simpa using hIdNth j hjId
        | false =>
          rw [hId] at hE; simp only [Bool.false_eq_true, ↓reduceIte] at hE
          have hPM := (ite_opt_eq_some hE).1
          rcases checkParamMapArgs_sound hRepr hInv2.nrA_le hRange2 hVA2 hVB hPM with
            ⟨hLenPV, hMemLt, hMapRel⟩
          refine ⟨succHm, succBlkA, succBlkB, valsA, valsB, rfl, hSrcEq, rfl, rfl,
                  hEvA, hEvB, hLenValsA, hLenValsB, hLenHm, ?_, ?_⟩
          · apply allNodesBelow_of_mem
            intro k hk; rw [← hSrcIdsLen]; exact hMemLt k hk
          · intro j hj
            rw [← hLenValsB] at hj
            exact hMapRel j hj

private def BlockParamsRelated {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (K : SymCorr A B) (fa : Fun A) (fb : Fun B) (w : SimWitness)
    (bSrc bTgt : Nat) (psA : List A.Val) (psB : List B.Val) (t : B.St) : Prop :=
  ∃ (hm : HeadMap) (blkA : Block A) (blkB : Block B),
    w.heads.getNat bTgt = some hm ∧
    hm.srcBlk = bSrc ∧
    fa.blocks.getNat bSrc = some blkA ∧
    fb.blocks.getNat bTgt = some blkB ∧
    psA.length = blkA.params.length ∧
    psB.length = blkB.params.length ∧
    hm.paramNodes.length = blkB.params.length ∧
    allNodesBelow blkA.params.length hm.paramNodes = true ∧
    (∀ j, j < blkB.params.length →
      ∃ k vA vB,
        listNth hm.paramNodes j = some k ∧
        listNth psA k = some vA ∧
        listNth psB j = some vB ∧
        (K.inv w).valRel vA vB t)

private theorem sim_step_term {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (K : SymCorr A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (p : Prog A) (q : Prog B) (fid : FunId)
    (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
    (n : Nat)
    (hCalls : calls_refine p q callees (n + 1))
    (ihBlock :
      ∀ (bSrc' bTgt' : Nat) (psA' : List A.Val) (s' : A.St) (psB' : List B.Val) (t' : B.St),
        SafeAllFuel p (.block fid bSrc' psA' s') →
        ReachesFrom p fid a0 s0 (.block fid bSrc' psA' s') →
        (K.inv w).stRel fi fid a0 s0 b0 t0 s' t' →
        BlockParamsRelated K fa fb w bSrc' bTgt' psA' psB' t' →
        subcallsReqCore q (progReq q) n (.block fid bTgt' psB' t') ∧
        ∀ oB : Out B,
          run_block q n fid bTgt' psB' t' = some oB →
          ∃ (M : Nat) (oA : Out A),
            run_fun p M fid a0 s0 = some oA ∧
            (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB)
    (hm : HeadMap) (bTgt : Nat) (blkA : Block A) (blkB : Block B) (psB : List B.Val)
    {dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap : Nat}
    (hLenPsB : psB.length = npB)
    (srcAt nrA : Nat) (remA : List (Inst A × List A.Ty)) (envA : Radix A.Val) (sCur : A.St)
    (tgtAt nrB : Nat) (envB : Radix B.Val) (tCur : B.St)
    (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
    (regMask : Nat) (remKills : List Nat)
    (remWalk : List WalkEntry) (remFacts : List FactUse)
    (wOut : List WalkEntry) (fOut : List FactUse)
    (hSafeA : SafeAllFuel p (.insts fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA remA sCur))
    (hReachA : ReachesFrom p fid a0 s0 (.insts fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA remA sCur))
    (hStCur : (K.inv w).stRel fi fid a0 s0 b0 t0 sCur tCur)
    (hInv : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
      nrA nrB nextLit envA envB tgtSlots dag tCur)
    (hWalk : walkTgtInsts K.data fa fb fi w callees hm.srcBlk bTgt dSym dTgt npA srcCap npB tgtCap litCap
      blkA.term blkB.term srcAt nrA remA tgtAt nrB tgtSlots dag nextLit
      regMask remKills remWalk remFacts [] = some (wOut, fOut)) :
    subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
      fid fb bTgt blkB tgtAt psB.length nrB dEnvB envB [] tCur ∧
    ∀ oB : Out B,
      run_insts q (n + 1) fid fb bTgt blkB tgtAt psB.length nrB dEnvB envB [] tCur = some oB →
      ∃ (M : Nat) (oA : Out A),
        run_fun p M fid a0 s0 = some oA ∧
        (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB := by
      have hRepr := K.repr_sound w
      rw [walkTgtInsts_nil] at hWalk
      cases remA <;> cases remKills <;> dsimp only at hWalk
      all_goals try contradiction
      cases hTermOk : (checkTermRegionFacts w.regions regMask blkB.term &&
                       checkSimTerm K.data fa fb fi w.heads callees hm.srcBlk srcAt bTgt tgtAt
                         dSym npA nrA npB nrB litCap tgtSlots dag nextLit blkA.term blkB.term) with
      | false => rw [hTermOk] at hWalk; simp at hWalk
      | true =>
        simp only [Bool.and_eq_true] at hTermOk
        have hTerm := hTermOk.2
        have hNpBEq : psB.length = npB := hLenPsB
        cases hTA : blkA.term <;> cases hTB : blkB.term <;>
          rw [hTA, hTB] at hTerm <;> simp only [checkSimTerm] at hTerm
        all_goals try contradiction
        · -- Jump / Jump
          next eA eB =>
          cases hE : checkSimEdge K.data fa fb w.heads dSym npA nrA npB nrB litCap tgtSlots dag nextLit eA eB with
          | none => rw [hE] at hTerm; nomatch hTerm
          | some pE =>
            rcases checkSimEdge_step hRepr hInv hE with
              ⟨succHm, succBlkA, succBlkB, valsA, valsB, hSHm, hSSrc, hSBA, hSBB,
               hEvA, hEvB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
            have hEvB' : evalOpnds psB.length nrB envB eB.args = some valsB := by rw [hNpBEq]; exact hEvB
            have hSafeA' : SafeAllFuel p (.insts fid fa hm.srcBlk
                { params := blkA.params, body := blkA.body, term := .Jump eA }
                srcAt npA nrA dEnvA envA [] sCur) := by
              have hEqBlk : ({ params := blkA.params, body := blkA.body, term := .Jump eA } : Block A) = blkA := by
                cases blkA; simp at hTA; subst hTA; rfl
              rw [hEqBlk]; exact hSafeA
            rcases SafeAllFuel.step_jump hSafeA' with ⟨valsA', hEvA', hSafeSuccA⟩
            rw [hEvA] at hEvA'; injection hEvA' with hEqV; subst hEqV
            have hReachSuccA : ReachesFrom p fid a0 s0 (.block fid eA.to valsA sCur) := by
              intro m out hNext
              have hCur : run_insts p (m + 1) fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA [] sCur = some out := by
                cases blkA with | mk pa ba ta =>
                dsimp at hTA; subst hTA
                simp only [run_insts_nil_jump, hEvA]; exact hNext
              exact hReachA (m + 1) out hCur
            have hSuccParams : BlockParamsRelated K fa fb w eA.to eB.to valsA valsB tCur :=
              ⟨succHm, succBlkA, succBlkB, hSHm, hSSrc, hSBA, hSBB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
            have ⟨hSubSucc, hRunSucc⟩ := ihBlock eA.to eB.to valsA sCur valsB tCur hSafeSuccA hReachSuccA hStCur hSuccParams
            refine ⟨?_, ?_⟩
            · simp [subcallsInstsStep, hTB, subcallsTermStep, hEvB', hSubSucc]
            · intro oB hRunB
              cases blkB with | mk pb bb tb =>
              dsimp at hTB; subst hTB
              simp only [run_insts_nil_jump, hEvB'] at hRunB
              exact hRunSucc oB hRunB
        · -- Branch / Branch
          next condA tA fA condB tB fB =>
          cases hCA : resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit condA with
          | none => rw [hCA] at hTerm; nomatch hTerm
          | some caPair =>
            rcases caPair with ⟨idCA, dag1, next1⟩
            rw [hCA] at hTerm; dsimp only at hTerm
            rcases resolveSrcOpnd_sound hInv hCA with ⟨cvA, hEvCA, hValCA, hExt1, hInv1⟩
            cases hCB : resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 condB with
            | none => rw [hCB] at hTerm; nomatch hTerm
            | some cbPair =>
              rcases cbPair with ⟨idCB, dag2, next2⟩
              rw [hCB] at hTerm; dsimp only at hTerm
              rcases resolveTgtOpnd_sound hInv1 hCB with ⟨cvB, hEvCB, hValCB, hExt2, hInv2⟩
              simp only [Bool.and_eq_true] at hTerm
              rcases hTerm with ⟨hCondEqv, hEdges⟩
              cases hET : checkSimEdge K.data fa fb w.heads dSym npA nrA npB nrB litCap tgtSlots dag2 next2 tA tB with
              | none => rw [hET] at hEdges; nomatch hEdges
              | some etPair =>
                rcases etPair with ⟨dag3, next3⟩
                rw [hET] at hEdges; dsimp only at hEdges
                cases hEF : checkSimEdge K.data fa fb w.heads dSym npA nrA npB nrB litCap tgtSlots dag3 next3 fA fB with
                | none => rw [hEF] at hEdges; nomatch hEdges
                | some efPair =>
                  have hInv3 := checkSimEdge_preserves_inv hInv2 hET
                  have hRange2 : ∀ nid node, dag2.get nid = some node →
                      match node with
                      | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
                      | .litA _ _ | .litB _ _ => srcCap ≤ nid := by
                    intro nid node hG; have hR := hInv2.dag_src_range nid node hG
                    cases node <;> first | exact hR | exact hR.1
                  have hCvRel : (K.inv w).valRel cvA cvB tCur :=
                    nodesEquiv_valRel hRepr hInv2.nrA_le hRange2 hCondEqv
                      (srcNodeVal_mono_lit hExt2 hValCA) hValCB
                  have hEvCB' : evalOpnd psB.length nrB envB condB = some cvB := by rw [hNpBEq]; exact hEvCB
                  have hSafe0Step := hSafeA 0
                  simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep, hEvCA] at hSafe0Step
                  cases hTestA : A.test cvA with
                  | none => rw [hTestA] at hSafe0Step; exact False.elim hSafe0Step
                  | some bval =>
                    have hTestB : B.test cvB = some bval := (K.inv w).test_sound cvA cvB tCur bval hCvRel hTestA
                    cases bval with
                    | true =>
                      rcases checkSimEdge_step hRepr hInv2 hET with
                        ⟨succHm, succBlkA, succBlkB, valsA, valsB, hSHm, hSSrc, hSBA, hSBB,
                         hEvA, hEvB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
                      have hEvB' : evalOpnds psB.length nrB envB tB.args = some valsB := by rw [hNpBEq]; exact hEvB
                      have hSafeSuccA : SafeAllFuel p (.block fid tA.to valsA sCur) := by
                        intro m; have hmS := hSafeA (m + 1)
                        simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep, hEvCA, hTestA, hEvA] at hmS
                        exact hmS
                      have hReachSuccA : ReachesFrom p fid a0 s0 (.block fid tA.to valsA sCur) := by
                        intro m out hNext
                        have hCur : run_insts p (m + 1) fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA [] sCur = some out := by
                          cases blkA with | mk pa ba ta =>
                          dsimp at hTA; subst hTA
                          simp only [run_insts_nil_branch, hEvCA, hTestA, hEvA]; exact hNext
                        exact hReachA (m + 1) out hCur
                      have ⟨hSubSucc, hRunSucc⟩ := ihBlock tA.to tB.to valsA sCur valsB tCur
                        hSafeSuccA hReachSuccA hStCur
                        ⟨succHm, succBlkA, succBlkB, hSHm, hSSrc, hSBA, hSBB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
                      refine ⟨?_, ?_⟩
                      · simp [subcallsInstsStep, hTB, subcallsTermStep, hEvCB', hTestB, hEvB', hSubSucc]
                      · intro oB hRunB
                        cases blkB with | mk pb bb tb =>
                        dsimp at hTB; subst hTB
                        simp only [run_insts_nil_branch, hEvCB', hTestB, hEvB'] at hRunB
                        exact hRunSucc oB hRunB
                    | false =>
                      rcases checkSimEdge_step hRepr hInv3 hEF with
                        ⟨succHm, succBlkA, succBlkB, valsA, valsB, hSHm, hSSrc, hSBA, hSBB,
                         hEvA, hEvB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
                      have hEvB' : evalOpnds psB.length nrB envB fB.args = some valsB := by rw [hNpBEq]; exact hEvB
                      have hSafeSuccA : SafeAllFuel p (.block fid fA.to valsA sCur) := by
                        intro m; have hmS := hSafeA (m + 1)
                        simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep, hEvCA, hTestA, hEvA] at hmS
                        exact hmS
                      have hReachSuccA : ReachesFrom p fid a0 s0 (.block fid fA.to valsA sCur) := by
                        intro m out hNext
                        have hCur : run_insts p (m + 1) fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA [] sCur = some out := by
                          cases blkA with | mk pa ba ta =>
                          dsimp at hTA; subst hTA
                          simp only [run_insts_nil_branch, hEvCA, hTestA, hEvA]; exact hNext
                        exact hReachA (m + 1) out hCur
                      have ⟨hSubSucc, hRunSucc⟩ := ihBlock fA.to fB.to valsA sCur valsB tCur
                        hSafeSuccA hReachSuccA hStCur
                        ⟨succHm, succBlkA, succBlkB, hSHm, hSSrc, hSBA, hSBB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
                      refine ⟨?_, ?_⟩
                      · simp [subcallsInstsStep, hTB, subcallsTermStep, hEvCB', hTestB, hEvB', hSubSucc]
                      · intro oB hRunB
                        cases blkB with | mk pb bb tb =>
                        dsimp at hTB; subst hTB
                        simp only [run_insts_nil_branch, hEvCB', hTestB, hEvB'] at hRunB
                        exact hRunSucc oB hRunB
        · -- Switch / Switch
          next scrutA casesA dfltA scrutB casesB dfltB =>
          cases hSA : resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit scrutA with
          | none => rw [hSA] at hTerm; nomatch hTerm
          | some saPair =>
            rcases saPair with ⟨idSA, dag1, next1⟩
            rw [hSA] at hTerm; dsimp only at hTerm
            rcases resolveSrcOpnd_sound hInv hSA with ⟨svA, hEvSA, hValSA, hExt1, hInv1⟩
            cases hSB : resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 scrutB with
            | none => rw [hSB] at hTerm; nomatch hTerm
            | some sbPair =>
              rcases sbPair with ⟨idSB, dag2, next2⟩
              rw [hSB] at hTerm; dsimp only at hTerm
              rcases resolveTgtOpnd_sound hInv1 hSB with ⟨svB, hEvSB, hValSB, hExt2, hInv2⟩
              simp only [Bool.and_eq_true] at hTerm
              rcases hTerm with ⟨hScrutEqv, hSwRest⟩
              cases hED : checkSimEdge K.data fa fb w.heads dSym npA nrA npB nrB litCap tgtSlots dag2 next2 dfltA dfltB with
              | none => rw [hED] at hSwRest; nomatch hSwRest
              | some edPair =>
                rcases edPair with ⟨dag3, next3⟩
                rw [hED] at hSwRest; dsimp only at hSwRest
                cases hEC : checkSwitchCases K.data fa fb w.heads dSym npA nrA npB nrB litCap tgtSlots casesA casesB dag3 next3 with
                | none => rw [hEC] at hSwRest; nomatch hSwRest
                | some ecPair =>
                  have hInv3 := checkSimEdge_preserves_inv hInv2 hED
                  have ⟨_, hGetCases⟩ := checkSwitchCases_inv_and_getNat hInv3 hEC
                  have hRange2 : ∀ nid node, dag2.get nid = some node →
                      match node with
                      | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
                      | .litA _ _ | .litB _ _ => srcCap ≤ nid := by
                    intro nid node hG; have hR := hInv2.dag_src_range nid node hG
                    cases node <;> first | exact hR | exact hR.1
                  have hSvRel : (K.inv w).valRel svA svB tCur :=
                    nodesEquiv_valRel hRepr hInv2.nrA_le hRange2 hScrutEqv
                      (srcNodeVal_mono_lit hExt2 hValSA) hValSB
                  have hEvSB' : evalOpnd psB.length nrB envB scrutB = some svB := by rw [hNpBEq]; exact hEvSB
                  have hSafe0Step := hSafeA 0
                  simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep, hEvSA] at hSafe0Step
                  cases hKeyA : A.key svA with
                  | none => rw [hKeyA] at hSafe0Step; exact False.elim hSafe0Step
                  | some kVal =>
                    have hKeyB : B.key svB = some kVal := (K.inv w).key_sound svA svB tCur kVal hSvRel hKeyA
                    have handleChosen :
                        ∀ (eA : Edge A) (eB : Edge B) (dX : Radix (SymNode A B)) (nX : Nat) (dY : Radix (SymNode A B)) (nY : Nat),
                          ((casesA.getNat kVal = none ∧ eA = dfltA) ∨ casesA.getNat kVal = some eA) →
                          ((casesB.getNat kVal = none ∧ eB = dfltB) ∨ casesB.getNat kVal = some eB) →
                          BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
                            nrA nrB nX envA envB tgtSlots dX tCur →
                          checkSimEdge K.data fa fb w.heads dSym npA nrA npB nrB litCap tgtSlots dX nX eA eB = some (dY, nY) →
                          subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
                            fid fb bTgt blkB tgtAt psB.length nrB dEnvB envB [] tCur ∧
                          ∀ oB : Out B,
                            run_insts q (n + 1) fid fb bTgt blkB tgtAt psB.length nrB dEnvB envB [] tCur = some oB →
                            ∃ (M : Nat) (oA : Out A),
                              run_fun p M fid a0 s0 = some oA ∧
                              (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB := by
                      intro eA eB dX nX dY nY hCA hCB hInvX hEX
                      rcases checkSimEdge_step hRepr hInvX hEX with
                        ⟨succHm, succBlkA, succBlkB, valsA, valsB, hSHm, hSSrc, hSBA, hSBB,
                         hEvA, hEvB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
                      have hEvB' : evalOpnds psB.length nrB envB eB.args = some valsB := by rw [hNpBEq]; exact hEvB
                      have hSafeSuccA : SafeAllFuel p (.block fid eA.to valsA sCur) := by
                        intro m; have hmS := hSafeA (m + 1)
                        rcases hCA with ⟨hCA0, rfl⟩ | hCA0 <;>
                          simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep, hEvSA, hKeyA, hCA0, hEvA] at hmS <;>
                          exact hmS
                      have hReachSuccA : ReachesFrom p fid a0 s0 (.block fid eA.to valsA sCur) := by
                        intro m out hNext
                        have hCur : run_insts p (m + 1) fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA [] sCur = some out := by
                          cases blkA with | mk pa ba ta =>
                          dsimp at hTA; subst hTA
                          rcases hCA with ⟨hCA0, rfl⟩ | hCA0 <;>
                            simp only [run_insts_nil_switch, hEvSA, hKeyA, hCA0, hEvA] <;>
                            exact hNext
                        exact hReachA (m + 1) out hCur
                      have ⟨hSubSucc, hRunSucc⟩ := ihBlock eA.to eB.to valsA sCur valsB tCur
                        hSafeSuccA hReachSuccA hStCur
                        ⟨succHm, succBlkA, succBlkB, hSHm, hSSrc, hSBA, hSBB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
                      refine ⟨?_, ?_⟩
                      · rcases hCB with ⟨hCB0, rfl⟩ | hCB0 <;>
                          simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvSB', hKeyB, hCB0, hEvB'] <;>
                          exact hSubSucc
                      · intro oB hRunB
                        cases blkB with | mk pb bb tb =>
                        dsimp at hTB; subst hTB
                        rcases hCB with ⟨hCB0, rfl⟩ | hCB0 <;>
                          simp only [run_insts_nil_switch, hEvSB', hKeyB, hCB0, hEvB'] at hRunB <;>
                          exact hRunSucc oB hRunB
                    rcases hGetCases kVal with ⟨hNoneA, hNoneB⟩ | ⟨eA, eB, d1, n1, d2, n2, hSomeA, hSomeB, hInvC, hEC'⟩
                    · exact handleChosen dfltA dfltB dag2 next2 dag3 next3
                        (Or.inl ⟨hNoneA, rfl⟩) (Or.inl ⟨hNoneB, rfl⟩) hInv2 hED
                    · exact handleChosen eA eB d1 n1 d2 n2
                        (Or.inr hSomeA) (Or.inr hSomeB) hInvC hEC'
        · -- TailCall / TailCall
          next calleeA argsOpA calleeB argsOpB =>
          cases calleeA <;> cases calleeB <;> dsimp only at hTerm
          all_goals try contradiction
          next gA gB =>
          simp only [Bool.and_eq_true] at hTerm
          rcases hTerm with ⟨hGEq, hGiChk⟩
          have hgEq : gA = gB := FunId.eq_of_beq hGEq
          subst hgEq
          cases hGi : callees.get gA with
          | none => rw [hGi] at hGiChk; nomatch hGiChk
          | some gi =>
            rw [hGi] at hGiChk
            simp only [Bool.and_eq_true, Nat.beq_eq] at hGiChk
            rcases hGiChk with ⟨⟨hArB, hRetAr⟩, hArgsChk⟩
            cases hRA : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argsOpA with
            | none => rw [hRA] at hArgsChk; nomatch hArgsChk
            | some raPair =>
              rcases raPair with ⟨idsA, dag1, next1⟩
              rw [hRA] at hArgsChk; dsimp only at hArgsChk
              rcases resolveSrcOpnds_sound hInv hRA with ⟨valsA, hEvA, hVA, hExt1, hInv1⟩
              cases hRB : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 argsOpB with
              | none => rw [hRB] at hArgsChk; nomatch hArgsChk
              | some rbPair =>
                rcases rbPair with ⟨idsB, dag2, next2⟩
                rw [hRB] at hArgsChk; dsimp only at hArgsChk
                rcases resolveTgtOpnds_sound hInv1 hRB with ⟨valsB, hEvB, hVB, hExt2, hInv2⟩
                have hEvB' : evalOpnds psB.length nrB envB argsOpB = some valsB := by rw [hNpBEq]; exact hEvB
                have hVA2 : ListRel2 (srcNodeVal npA nrA envA dag2) idsA valsA :=
                  srcNodeValList_mono_lit hExt2 hVA
                have hRange2 : ∀ nid node, dag2.get nid = some node →
                    match node with
                    | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
                    | .litA _ _ | .litB _ _ => srcCap ≤ nid := by
                  intro nid node hG; have hR := hInv2.dag_src_range nid node hG
                  cases node <;> first | exact hR | exact hR.1
                have hArgsRel : ListRel2 (fun xA xB => (K.inv w).valRel xA xB tCur) valsA valsB :=
                  nodesEquivList_valRel hRepr hInv2.nrA_le hRange2 hArgsChk hVA2 hVB
                have hSafeA' : SafeAllFuel p (.insts fid fa hm.srcBlk
                    { params := blkA.params, body := blkA.body, term := .TailCall (.Direct gA) argsOpA }
                    srcAt npA nrA dEnvA envA [] sCur) := by
                  have hEqBlk : ({ params := blkA.params, body := blkA.body, term := .TailCall (.Direct gA) argsOpA } : Block A) = blkA := by
                    cases blkA; simp at hTA; subst hTA; rfl
                  rw [hEqBlk]; exact hSafeA
                rcases SafeAllFuel.step_tailcall_direct hSafeA' with ⟨valsA', hEvA', hSafeG⟩
                rw [hEvA] at hEvA'; injection hEvA' with hEqV; subst hEqV
                rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p gA valsA sCur).mp hSafeG) with
                  ⟨ga, hGetGa, hBeqArGa, hFunReqGa, _⟩
                rcases hCalls gA gi hGi with ⟨hMatchGaAll, hMatchGbAll, hRefG⟩
                have hMatchGa : bA.specMatchesIface ga gi := hMatchGaAll ga hGetGa
                have hLenVA_ga : valsA.length = ga.arity := Nat.eq_of_beq_eq_true hBeqArGa
                have hLenVB_ga : valsB.length = ga.arity := by rw [← hArgsRel.length_eq]; exact hLenVA_ga
                have hInitG : (iface_rel (A := A) (B := B) gi).init gA valsA sCur valsB tCur :=
                  (K.inv w).call_init_sound fi gi fid gA ga a0 s0 b0 t0 valsA sCur valsB tCur
                    hMatchGa hFunReqGa hLenVA_ga hLenVB_ga hStCur hArgsRel
                have hProgReqQ : progReq q gA valsB tCur := by
                  unfold progReq
                  cases hGb : q.funs.get gA with
                  | none => trivial
                  | some gb =>
                    rcases hInitG with ⟨absArgs, tr, _, _, _, hEntryB⟩
                    exact bB.entry_implies_req gb gi gA valsB tCur absArgs tr (hMatchGbAll gb hGb) hEntryB
                have ⟨hSubG, hOutG⟩ := hRefG n (Nat.lt_succ_self n) valsA sCur valsB tCur hInitG hSafeG
                have hSubCoreG : subcallsReqCore q (progReq q) n (.fun_ gA valsB tCur) := hSubG hProgReqQ
                refine ⟨?_, ?_⟩
                · simp [subcallsInstsStep, hTB, subcallsTermStep, hEvB', hProgReqQ, hSubCoreG]
                · intro oB hRunB
                  cases blkB with | mk pb bb tb =>
                  dsimp at hTB; subst hTB
                  simp only [run_insts_nil_tailcall_direct, hEvB'] at hRunB
                  rcases hOutG n (Nat.le_refl n) oB hRunB with ⟨mG, oA, hRunG, hRelOutG⟩
                  have hCurA : run_insts p (mG + 1) fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA [] sCur = some oA := by
                    cases blkA with | mk pa ba ta =>
                    dsimp at hTA; subst hTA
                    simp only [run_insts_nil_tailcall_direct, hEvA]; exact hRunG
                  rcases hReachA (mG + 1) oA hCurA with ⟨M, hRunM⟩
                  exact ⟨M, oA, hRunM, (K.inv w).tailcall_ret_sound fi gi fid gA a0 s0 b0 t0 valsA sCur valsB tCur oA oB hRetAr hStCur hRelOutG⟩
        · -- Return / Return
          next retsA retsB =>
          simp only [Bool.and_eq_true, Nat.beq_eq] at hTerm
          rcases hTerm with ⟨⟨hLenRA, hLenRB⟩, hRetsChk⟩
          cases hRA : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit retsA with
          | none => rw [hRA] at hRetsChk; nomatch hRetsChk
          | some raPair =>
            rcases raPair with ⟨idsA, dag1, next1⟩
            rw [hRA] at hRetsChk; dsimp only at hRetsChk
            rcases resolveSrcOpnds_sound hInv hRA with ⟨valsA, hEvA, hVA, hExt1, hInv1⟩
            cases hRB : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 retsB with
            | none => rw [hRB] at hRetsChk; nomatch hRetsChk
            | some rbPair =>
              rcases rbPair with ⟨idsB, dag2, next2⟩
              rw [hRB] at hRetsChk; dsimp only at hRetsChk
              rcases resolveTgtOpnds_sound hInv1 hRB with ⟨valsB, hEvB, hVB, hExt2, hInv2⟩
              have hEvB' : evalOpnds psB.length nrB envB retsB = some valsB := by rw [hNpBEq]; exact hEvB
              have hVA2 : ListRel2 (srcNodeVal npA nrA envA dag2) idsA valsA :=
                srcNodeValList_mono_lit hExt2 hVA
              have hRange2 : ∀ nid node, dag2.get nid = some node →
                  match node with
                  | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
                  | .litA _ _ | .litB _ _ => srcCap ≤ nid := by
                intro nid node hG; have hR := hInv2.dag_src_range nid node hG
                cases node <;> first | exact hR | exact hR.1
              have hRetsRel : ListRel2 (fun xA xB => (K.inv w).valRel xA xB tCur) valsA valsB :=
                nodesEquivList_valRel hRepr hInv2.nrA_le hRange2 hRetsChk hVA2 hVB
              have hValsALen : valsA.length = fi.retArity := by
                rw [evalOpnds_length retsA valsA hEvA]; exact hLenRA
              have hValsBLen : valsB.length = fi.retArity := by
                rw [← hRetsRel.length_eq]; exact hValsALen
              refine ⟨by simp [subcallsInstsStep, hTB, subcallsTermStep], ?_⟩
              intro oB hRunB
              cases blkB with | mk pb bb tb =>
              dsimp at hTB; subst hTB
              simp only [run_insts_nil_return, hEvB'] at hRunB
              injection hRunB with hOutEq; subst hOutEq
              have hCurA : run_insts p 1 fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA [] sCur =
                  some (.Ret valsA sCur) := by
                cases blkA with | mk pa ba ta =>
                dsimp at hTA; subst hTA
                simp only [run_insts_nil_return, hEvA]
              rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
              exact ⟨M, .Ret valsA sCur, hRunM,
                     (K.inv w).return_sound fi fid a0 s0 b0 t0 valsA sCur valsB tCur hValsALen hValsBLen hStCur hRetsRel⟩
        · -- Trap / Trap
          next codeA codeB =>
          have hCodeEq : codeA = codeB := TrapCode.eq_of_beq hTerm
          subst hCodeEq
          refine ⟨by simp [subcallsInstsStep, hTB, subcallsTermStep], ?_⟩
          intro oB hRunB
          cases blkB with | mk pb bb tb =>
          dsimp at hTB; subst hTB
          rw [run_insts_nil_trap] at hRunB
          injection hRunB with hOutEq; subst hOutEq
          have hCurA : run_insts p 1 fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA [] sCur =
              some (.Trapped codeA) := by
            cases blkA with | mk pa ba ta =>
            dsimp at hTA; subst hTA
            rw [run_insts_nil_trap]
          rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
          exact ⟨M, .Trapped codeA, hRunM, rfl⟩

/-! ### 6.6b. Zero-`Radix.putDepth` Lockstep Block Soundness (`sim_step_block_lockstep`) -/

private structure LockstepInv {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (K : SymCorr A B) (w : SimWitness)
    (dEnvA dEnvB np capA capB nr : Nat)
    (envA : Radix A.Val) (envB : Radix B.Val) (t : B.St) : Prop where
  bdEnvA  : Radix.BoundedDepth dEnvA envA
  bdEnvB  : Radix.BoundedDepth dEnvB envB
  capA_le : capA ≤ 16 ^ dEnvA
  capB_le : capB ≤ 16 ^ dEnvB
  nr_leA  : np + nr ≤ capA
  nr_leB  : np + nr ≤ capB
  slotRel :
    ∀ j, j < np + nr →
      ∃ (vA : A.Val) (vB : B.Val),
        envA.get j = some vA ∧
        envB.get j = some vB ∧
        (K.inv w).valRel vA vB t

private theorem LockstepInv.bindSync {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dEnvA dEnvB np capA capB nr : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val} {t t' : B.St}
    (hInv : LockstepInv K w dEnvA dEnvB np capA capB nr envA envB t)
    {resA : List A.Val} {resB : List B.Val}
    (hLenEq : resA.length = resB.length)
    (hFitA : np + nr + resA.length ≤ capA)
    (hFitB : np + nr + resB.length ≤ capB)
    (hResRel : ListRel2 (fun xA xB => (K.inv w).valRel xA xB t') resA resB)
    (hMono : ∀ v1 v2, (K.inv w).valRel v1 v2 t → (K.inv w).valRel v1 v2 t') :
    LockstepInv K w dEnvA dEnvB np capA capB (nr + resB.length)
      (bindResults dEnvA (np + nr) resA envA)
      (bindResults dEnvB (np + nr) resB envB) t' := by
  have hPowA : np + nr + resA.length ≤ 16 ^ dEnvA := Nat.le_trans hFitA hInv.capA_le
  have hPowB : np + nr + resB.length ≤ 16 ^ dEnvB := Nat.le_trans hFitB hInv.capB_le
  refine
    { bdEnvA := by rw [bindResults_eq_ofListDepthAux]; exact Radix.boundedDepth_ofListDepthAux dEnvA resA (np + nr) envA hInv.bdEnvA
      bdEnvB := by rw [bindResults_eq_ofListDepthAux]; exact Radix.boundedDepth_ofListDepthAux dEnvB resB (np + nr) envB hInv.bdEnvB
      capA_le := hInv.capA_le
      capB_le := hInv.capB_le
      nr_leA := by omega
      nr_leB := by omega
      slotRel := by
        intro j hj
        by_cases hOld : j < np + nr
        · rcases hInv.slotRel j hOld with ⟨vA, vB, hEA, hEB, hRel⟩
          refine ⟨vA, vB, ?_, ?_, hMono vA vB hRel⟩
          · rw [bindResults_eq_ofListDepthAux, Radix.get_ofListDepthAux dEnvA resA (np + nr) envA hInv.bdEnvA hPowA j]
            rw [ite_eq_right_iff.mpr (fun h => absurd h.1 (Nat.not_le_of_gt hOld))]; exact hEA
          · rw [bindResults_eq_ofListDepthAux, Radix.get_ofListDepthAux dEnvB resB (np + nr) envB hInv.bdEnvB hPowB j]
            rw [ite_eq_right_iff.mpr (fun h => absurd h.1 (Nat.not_le_of_gt hOld))]; exact hEB
        · have hiLtA : j - (np + nr) < resA.length := by omega
          rcases listRel2_nth hResRel (j - (np + nr)) hiLtA with ⟨vA, vB, hNthA, hNthB, hRelV⟩
          refine ⟨vA, vB, ?_, ?_, hRelV⟩
          · rw [bindResults_eq_ofListDepthAux, Radix.get_ofListDepthAux dEnvA resA (np + nr) envA hInv.bdEnvA hPowA j]
            have hIn : np + nr ≤ j ∧ j < np + nr + resA.length := ⟨Nat.le_of_not_lt hOld, by omega⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hIn h)]; exact hNthA
          · rw [bindResults_eq_ofListDepthAux, Radix.get_ofListDepthAux dEnvB resB (np + nr) envB hInv.bdEnvB hPowB j]
            have hIn : np + nr ≤ j ∧ j < np + nr + resB.length := ⟨Nat.le_of_not_lt hOld, by omega⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hIn h)]; exact hNthB }

private theorem tree_all_getNat {V : Type} {t : Tree Nat V} {p : Nat → V → Bool} {k : Nat} {v : V}
    (hAll : t.all p = true) (hGet : t.getNat k = some v) : p k v = true := by
  induction t with
  | leaf => nomatch hGet
  | node l tk tv r ihL ihR =>
    rw [Tree.all_node_iff] at hAll
    rcases hAll with ⟨hpkv, hAllL, hAllR⟩
    rw [Tree.getNat, Tree.getBy_node] at hGet
    cases hEq : Nat.beq k tk with
    | true =>
      rw [hEq] at hGet; injection hGet with hv; subst hv
      have hkEq := Nat.eq_of_beq_eq_true hEq; subst hkEq; exact hpkv
    | false =>
      rw [hEq] at hGet
      cases hLt : natBlt k tk with
      | true => rw [hLt] at hGet; exact ihL hAllL hGet
      | false => rw [hLt] at hGet; exact ihR hAllR hGet

private theorem findSite_of_sitesIndexOk_getNat {sites : Tree Nat Pt} {ptIdx : Tree Nat Nat}
    {sId : Nat} {pt : Pt}
    (hOk : sitesIndexOk sites ptIdx = true)
    (hGet : sites.getNat sId = some pt) :
    findSite sites pt = some sId := by
  have hEntry := tree_all_getNat hOk hGet
  rw [hGet] at hEntry
  cases hIdx : ptIdx.getNat (packPt pt) with
  | none => rw [hIdx] at hEntry; nomatch hEntry
  | some sId' =>
    rw [hIdx] at hEntry; simp only [Bool.and_eq_true] at hEntry
    have hEqS : sId' = sId := Nat.eq_of_beq_eq_true hEntry.1
    subst hEqS
    rw [← lookupSiteFast_eq_findSite hOk pt]
    unfold lookupSiteFast
    rw [hIdx]; dsimp only
    rw [hGet]; dsimp only
    rw [hEntry.2]; rfl

private theorem opndMatchLockstep_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {dEnvA dEnvB np capA capB nr : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val} {t : B.St}
    (hInv : LockstepInv K w dEnvA dEnvB np capA capB nr envA envB t)
    {oA : Opnd A} {oB : Opnd B} {vA : A.Val}
    (hEvA : evalOpnd np nr envA oA = some vA)
    (hM : opndMatchLockstep K.litEq oA oB = true) :
    ∃ vB : B.Val,
      evalOpnd np nr envB oB = some vB ∧
      (K.inv w).valRel vA vB t := by
  cases oA <;> cases oB <;> simp only [opndMatchLockstep, Nat.beq_eq] at hM
  all_goals try contradiction
  · next k1 k2 =>
    subst hM
    simp only [evalOpnd] at hEvA
    cases hk : natBlt k1 np with
    | false => rw [hk] at hEvA; nomatch hEvA
    | true =>
      rw [hk] at hEvA; simp only [↓reduceIte] at hEvA
      have hkLt : k1 < np := natBlt_eq_true.mp hk
      rcases hInv.slotRel k1 (by omega) with ⟨vA', vB, hEA', hEB, hRel⟩
      rw [hEvA] at hEA'; injection hEA' with hvEq; subst hvEq
      exact ⟨vB, by simp [evalOpnd, hk, hEB], hRel⟩
  · next k1 k2 =>
    subst hM
    simp only [evalOpnd] at hEvA
    cases hk : natBlt k1 nr with
    | false => rw [hk] at hEvA; nomatch hEvA
    | true =>
      rw [hk] at hEvA; simp only [↓reduceIte] at hEvA
      have hkLt : k1 < nr := natBlt_eq_true.mp hk
      rcases hInv.slotRel (np + k1) (by omega) with ⟨vA', vB, hEA', hEB, hRel⟩
      rw [hEvA] at hEA'; injection hEA' with hvEq; subst hvEq
      exact ⟨vB, by simp [evalOpnd, hk, hEB], hRel⟩
  · next vLitA vLitB =>
    simp only [evalOpnd] at hEvA; injection hEvA with hvEq; subst hvEq
    exact ⟨vLitB, rfl, hRepr.lit_eq_sound vLitA vLitB t hM⟩

private theorem opndsMatchLockstep_eq_loop {A B : Dialect} (litEq : A.Val → B.Val → Bool)
    (as_ : List (Opnd A)) (bs : List (Opnd B)) :
    opndsMatchLockstep litEq as_ bs = opndsMatchLockstepLoop litEq as_ bs := by
  cases as_ with
  | nil => cases bs <;> rfl
  | cons a0 as1 =>
    cases bs with
    | nil => rfl
    | cons b0 bs1 =>
      unfold opndsMatchLockstep
      change (match opndMatchLockstep litEq a0 b0 with | false => false | true => _) =
        (match opndMatchLockstep litEq a0 b0 with | true => opndsMatchLockstepLoop litEq as1 bs1 | false => false)
      cases opndMatchLockstep litEq a0 b0 with
      | false => rfl
      | true =>
        cases as1 with
        | nil => cases bs1 <;> rfl
        | cons a1 as2 =>
          cases bs1 with
          | nil => rfl
          | cons b1 bs2 =>
            change (match opndMatchLockstep litEq a1 b1 with | false => false | true => _) =
              (match opndMatchLockstep litEq a1 b1 with | true => opndsMatchLockstepLoop litEq as2 bs2 | false => false)
            cases opndMatchLockstep litEq a1 b1 with
            | false => rfl
            | true =>
              cases as2 with
              | nil => cases bs2 <;> rfl
              | cons _ _ => rfl

private theorem opndsMatchLockstepLoop_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {dEnvA dEnvB np capA capB nr : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val} {t : B.St}
    (hInv : LockstepInv K w dEnvA dEnvB np capA capB nr envA envB t) :
    ∀ {as_ : List (Opnd A)} {bs : List (Opnd B)} {valsA : List A.Val},
      evalOpnds np nr envA as_ = some valsA →
      opndsMatchLockstepLoop K.litEq as_ bs = true →
      ∃ valsB : List B.Val,
        evalOpnds np nr envB bs = some valsB ∧
        ListRel2 (fun xA xB => (K.inv w).valRel xA xB t) valsA valsB
  | [], [], _, hEvA, _ => by simp [evalOpnds] at hEvA; subst hEvA; exact ⟨[], rfl, trivial⟩
  | [], _ :: _, _, _, h => by simp [opndsMatchLockstepLoop] at h
  | _ :: _, [], _, _, h => by simp [opndsMatchLockstepLoop] at h
  | a :: as_, b :: bs, valsA, hEvA, h => by
    change (match opndMatchLockstep K.litEq a b with | true => opndsMatchLockstepLoop K.litEq as_ bs | false => false) = true at h
    cases h1 : opndMatchLockstep K.litEq a b with
    | false => rw [h1] at h; nomatch h
    | true =>
      rw [h1] at h; dsimp only at h
      unfold evalOpnds at hEvA
      cases hEv1 : evalOpnd np nr envA a with
      | none => rw [hEv1] at hEvA; nomatch hEvA
      | some vA =>
        rw [hEv1] at hEvA; dsimp only at hEvA
        cases hEvR : evalOpnds np nr envA as_ with
        | none => rw [hEvR] at hEvA; nomatch hEvA
        | some vsA =>
          rw [hEvR] at hEvA; injection hEvA with hEq; subst hEq
          rcases opndMatchLockstep_sound hRepr hInv hEv1 h1 with ⟨vB, hEvB, hRel⟩
          rcases opndsMatchLockstepLoop_sound hRepr hInv hEvR h with ⟨vsB, hEvsB, hRels⟩
          exact ⟨vB :: vsB, by simp [evalOpnds, hEvB, hEvsB], ⟨hRel, hRels⟩⟩

private theorem opndsMatchLockstep_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {dEnvA dEnvB np capA capB nr : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val} {t : B.St}
    (hInv : LockstepInv K w dEnvA dEnvB np capA capB nr envA envB t)
    {as_ : List (Opnd A)} {bs : List (Opnd B)} {valsA : List A.Val}
    (hEvA : evalOpnds np nr envA as_ = some valsA)
    (hM : opndsMatchLockstep K.litEq as_ bs = true) :
    ∃ valsB : List B.Val,
      evalOpnds np nr envB bs = some valsB ∧
      ListRel2 (fun xA xB => (K.inv w).valRel xA xB t) valsA valsB := by
  rw [opndsMatchLockstep_eq_loop] at hM
  exact opndsMatchLockstepLoop_sound hRepr hInv hEvA hM

private theorem lockSubstToLitRadix_bd : ∀ (s : LockSubst), Radix.BoundedDepth 2 (lockSubstToLitRadix s)
  | [] => Radix.boundedDepth_empty 2
  | (_, _, _, none) :: rest => lockSubstToLitRadix_bd rest
  | (k, _, _, some c) :: rest => Radix.boundedDepth_putDepth 2 _ k c (lockSubstToLitRadix_bd rest)

private structure LockSubstInv {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (K : SymCorr A B) (np nr : Nat) (envA : Radix A.Val)
    (subst : LockSubst) (valEnv : Radix Nat) : Prop where
  bdVal   : Radix.BoundedDepth 2 valEnv
  domV    : ∀ v, (lockSubstGet v subst).isSome = (valEnv.get v).isSome
  litSub  : ∀ v c, (lockSubstToLitRadix subst).get v = some c → valEnv.get v = some c
  litGet  : ∀ v optSlot sc c, lockSubstGet v subst = some (optSlot, sc, some c) → valEnv.get v = some c
  entryOk :
    ∀ v optSlot sc optC,
      lockSubstGet v subst = some (optSlot, sc, optC) →
      ∃ n : Nat,
        valEnv.get v = some n ∧
        match optSlot with
        | some (true, k) => k < np ∧ ∃ vA, envA.get k = some vA ∧ K.valSymA sc vA n
        | some (false, k) => k < nr ∧ ∃ vA, envA.get (np + k) = some vA ∧ K.valSymA sc vA n
        | none => optC = some n

private theorem lockSubstInv_empty {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (K : SymCorr A B) (np nr : Nat) (envA : Radix A.Val) :
    LockSubstInv K np nr envA [] .empty where
  bdVal   := Radix.boundedDepth_empty 2
  domV    := fun _ => rfl
  litSub  := fun _ _ h => nomatch h
  litGet  := fun _ _ _ _ h => nomatch h
  entryOk := fun _ _ _ _ h => nomatch h

private theorem lockSubstLookupLits_sound {subst : LockSubst} {valEnv : Radix Nat}
    (hLit : ∀ v optSlot sc c, lockSubstGet v subst = some (optSlot, sc, some c) → valEnv.get v = some c) :
    ∀ {vs : List Nat} {res : List Nat},
      lockSubstLookupLits subst vs = some res → lookupSymVars valEnv vs = some res
  | [], _, hr => hr
  | k :: ks, _, hr => by
    unfold lockSubstLookupLits at hr
    unfold lookupSymVars
    cases hk : lockSubstGet k subst with
    | none => rw [hk] at hr; nomatch hr
    | some triple =>
      rcases triple with ⟨optSlot, sc, optC⟩
      rw [hk] at hr
      cases optC with
      | none => nomatch hr
      | some c =>
        dsimp only at hr
        cases hks : lockSubstLookupLits subst ks with
        | none => rw [hks] at hr; nomatch hr
        | some cs =>
          rw [hks] at hr
          rw [hLit k optSlot sc c hk, lockSubstLookupLits_sound hLit hks]
          exact hr

private theorem optNatEq_sound {a b : Option Nat} (h : optNatEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [optNatEq] at h ⊢
  exact h

private theorem optSlotEq_sound {a b : Option (Bool × Nat)} (h : optSlotEq a b = true) : a = b := by
  cases a with
  | none => cases b with | none => rfl | some _ => nomatch h
  | some p1 =>
    rcases p1 with ⟨b1, k1⟩
    cases b with
    | none => nomatch h
    | some p2 =>
      rcases p2 with ⟨b2, k2⟩
      simp only [optSlotEq, Bool.and_eq_true, Nat.beq_eq] at h
      have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all [Bool.beq]
      rw [hb, h.2]

private theorem matchLockstepLhs_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {np nr : Nat} {envA : Radix A.Val} :
    ∀ (argsA : List (Opnd A)) (pats : SymPats) (sorts : List ScalarSort)
      (valsA : List A.Val) (rawNats : List Nat)
      {subst subst' : LockSubst} {valEnv : Radix Nat},
      evalOpnds np nr envA argsA = some valsA →
      ListRel3 K.valSymA sorts valsA rawNats →
      LockSubstInv K np nr envA subst valEnv →
      matchLockstepLhs K.data subst pats sorts argsA = some subst' →
      ∃ valEnv' : Radix Nat,
        LockSubstInv K np nr envA subst' valEnv' ∧
        (∀ v x, valEnv.get v = some x → valEnv'.get v = some x) ∧
        sym_eval_list K.symEnv pats valEnv' = some rawNats
  | [], pats, sorts, valsA, rawNats, subst, subst', valEnv, hEv, hSym, hSub, hM => by
    cases pats <;> cases sorts <;> simp [matchLockstepLhs] at hM
    subst hM
    simp [evalOpnds] at hEv; subst hEv
    cases rawNats <;> try exact False.elim hSym
    exact ⟨valEnv, hSub, fun _ _ h => h, rfl⟩
  | opA :: restA, pats, sorts, valsA, rawNats, subst, subst', valEnv, hEv, hSym, hSub, hM => by
    cases pats with
    | nil => simp [matchLockstepLhs] at hM
    | cons p ps =>
      cases sorts with
      | nil => simp [matchLockstepLhs] at hM
      | cons sc scs =>
        unfold evalOpnds at hEv
        cases hEv1 : evalOpnd np nr envA opA with
        | none => rw [hEv1] at hEv; nomatch hEv
        | some v1 =>
          rw [hEv1] at hEv; dsimp only at hEv
          cases hEvR : evalOpnds np nr envA restA with
          | none => rw [hEvR] at hEv; nomatch hEv
          | some vsRest =>
            rw [hEvR] at hEv; injection hEv with hVsEq; subst hVsEq
            cases rawNats with
            | nil => exact False.elim hSym
            | cons n1 nsRest =>
              rcases hSym with ⟨hSym1, hSymRest⟩
              cases p with
              | Op _ _ => simp [matchLockstepLhs] at hM
              | Var v =>
                unfold matchLockstepLhs at hM; dsimp only at hM
                cases hv : natBlt v 256 with
                | false => rw [hv] at hM; contradiction
                | true =>
                  rw [hv] at hM; simp only [↓reduceIte] at hM
                  have hvPow : v < 16 ^ 2 := by have := natBlt_eq_true.mp hv; omega
                  have hBind :
                      ∃ optSlot optC,
                        (match opA with
                         | .Param k => some (some (true, k), none)
                         | .Res k => some (some (false, k), none)
                         | .Lit vA => match K.data.litSymA vA with | some c => some (none, some c) | none => none) =
                          some (optSlot, optC) ∧
                        (match optSlot with
                         | some (true, k) => k < np ∧ envA.get k = some v1
                         | some (false, k) => k < nr ∧ envA.get (np + k) = some v1
                         | none => optC = some n1) ∧
                        (∀ c, optC = some c → n1 = c) := by
                    cases opA with
                    | Param k =>
                      simp only [evalOpnd] at hEv1
                      cases hk : natBlt k np with
                      | false => rw [hk] at hEv1; nomatch hEv1
                      | true =>
                        rw [hk] at hEv1; simp only [↓reduceIte] at hEv1
                        exact ⟨some (true, k), none, rfl, ⟨natBlt_eq_true.mp hk, hEv1⟩, fun _ h => nomatch h⟩
                    | Res k =>
                      simp only [evalOpnd] at hEv1
                      cases hk : natBlt k nr with
                      | false => rw [hk] at hEv1; nomatch hEv1
                      | true =>
                        rw [hk] at hEv1; simp only [↓reduceIte] at hEv1
                        exact ⟨some (false, k), none, rfl, ⟨natBlt_eq_true.mp hk, hEv1⟩, fun _ h => nomatch h⟩
                    | Lit vLit =>
                      dsimp only at hM
                      simp [evalOpnd] at hEv1; subst hEv1
                      cases hLS : K.data.litSymA vLit with
                      | none => rw [hLS] at hM; simp at hM
                      | some c =>
                        have hnEq : n1 = c := K.litSymA_sound sc vLit c n1 hLS hSym1
                        exact ⟨none, some c, by simp [hLS], by rw [hnEq], fun c' hc' => by injection hc' with h; subst h; exact hnEq⟩
                  rcases hBind with ⟨optSlot, optC, hBindEq, hSlotSpec, hOptCSpec⟩
                  rw [hBindEq] at hM; dsimp only at hM
                  cases hGS : lockSubstGet v subst with
                  | none =>
                    rw [hGS] at hM; dsimp only at hM
                    have hGV : valEnv.get v = none := by
                      have hd := hSub.domV v; rw [hGS] at hd; simp at hd
                      cases h : valEnv.get v <;> simp [h] at hd ⊢
                    let valEnv1 := valEnv.putDepth 2 v n1
                    have hVSelf : valEnv1.get v = some n1 :=
                      Radix.get_putDepth_self 2 valEnv v n1 hvPow
                    have hExt1 : ∀ k x, valEnv.get k = some x → valEnv1.get k = some x := by
                      intro k x hkV
                      have hkNe : k ≠ v := by intro hEq; subst hEq; rw [hGV] at hkV; nomatch hkV
                      rw [Radix.get_putDepth_ne 2 valEnv v k _ hSub.bdVal hvPow hkNe]; exact hkV
                    have hSub1 : LockSubstInv K np nr envA ((v, optSlot, sc, optC) :: subst) valEnv1 :=
                      { bdVal := Radix.boundedDepth_putDepth 2 valEnv v n1 hSub.bdVal
                        domV := by
                          intro k; unfold lockSubstGet
                          cases hkv : Nat.beq v k with
                          | true => have hk := Nat.eq_of_beq_eq_true hkv; subst hk; simp [hVSelf]
                          | false =>
                            have hkNe : k ≠ v := by intro hEq; subst hEq; simp at hkv
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            rw [Radix.get_putDepth_ne 2 valEnv v k _ hSub.bdVal hvPow hkNe]
                            exact hSub.domV k
                        litSub := by
                          intro k c hkL
                          cases hOC : optC with
                          | none =>
                            rw [hOC] at hkL; unfold lockSubstToLitRadix at hkL
                            exact hExt1 k c (hSub.litSub k c hkL)
                          | some c0 =>
                            rw [hOC] at hkL; unfold lockSubstToLitRadix at hkL
                            by_cases hk : k = v
                            · subst hk; rw [Radix.get_putDepth_self 2 _ k c0 hvPow] at hkL
                              injection hkL with hEq; subst hEq; rw [← hOptCSpec c0 hOC]; exact hVSelf
                            · rw [Radix.get_putDepth_ne 2 _ v k c0 (lockSubstToLitRadix_bd subst) hvPow hk] at hkL
                              exact hExt1 k c (hSub.litSub k c hkL)
                        litGet := by
                          intro k oS0 sc0 c hkG
                          unfold lockSubstGet at hkG
                          cases hkv : Nat.beq v k with
                          | true =>
                            have hk := Nat.eq_of_beq_eq_true hkv; subst hk; simp at hkG
                            rcases hkG with ⟨_, _, hOC⟩; rw [← hOptCSpec c hOC]; exact hVSelf
                          | false =>
                            rw [hkv] at hkG; simp only [Bool.false_eq_true, ↓reduceIte] at hkG
                            exact hExt1 k c (hSub.litGet k oS0 sc0 c hkG)
                        entryOk := by
                          intro k oS0 sc0 oC0 hkS
                          unfold lockSubstGet at hkS
                          cases hkv : Nat.beq v k with
                          | true =>
                            have hk := Nat.eq_of_beq_eq_true hkv; subst hk; simp at hkS
                            rcases hkS with ⟨rfl, rfl, rfl⟩
                            refine ⟨n1, hVSelf, ?_⟩
                            cases optSlot with
                            | none => exact hSlotSpec
                            | some p =>
                              rcases p with ⟨isP, idx⟩
                              cases isP with
                              | true => exact ⟨hSlotSpec.1, v1, hSlotSpec.2, hSym1⟩
                              | false => exact ⟨hSlotSpec.1, v1, hSlotSpec.2, hSym1⟩
                          | false =>
                            rw [hkv] at hkS; simp only [Bool.false_eq_true, ↓reduceIte] at hkS
                            rcases hSub.entryOk k oS0 sc0 oC0 hkS with ⟨nk, hkV, hkSpec⟩
                            exact ⟨nk, hExt1 k nk hkV, hkSpec⟩ }
                    rcases matchLockstepLhs_sound restA ps scs vsRest nsRest hEvR hSymRest hSub1 hM with
                      ⟨valEnv2, hSub2, hExt2, hEvRest⟩
                    refine ⟨valEnv2, hSub2, fun k x hx => hExt2 k x (hExt1 k x hx), ?_⟩
                    simp [sym_eval_list, sym_eval, hExt2 v n1 hVSelf, hEvRest]
                  | some prevTriple =>
                    rcases prevTriple with ⟨prevSlot, prevSort, prevC⟩
                    rw [hGS] at hM; dsimp only at hM
                    cases hChk : (optSlotEq prevSlot optSlot && prevSort.beq sc && optNatEq prevC optC) with
                    | false => rw [hChk] at hM; simp at hM
                    | true =>
                      rw [hChk] at hM; simp only [↓reduceIte] at hM
                      simp only [Bool.and_eq_true] at hChk
                      have hSlEq : prevSlot = optSlot := optSlotEq_sound hChk.1.1
                      have hScEq : prevSort = sc := ScalarSort.eq_of_beq hChk.1.2
                      have hCEq : prevC = optC := optNatEq_sound hChk.2
                      subst hSlEq; subst hScEq; subst hCEq
                      rcases hSub.entryOk v prevSlot prevSort prevC hGS with ⟨nPrev, hValV, hPrevSpec⟩
                      have hnEq : nPrev = n1 := by
                        cases prevSlot with
                        | none =>
                          rw [hPrevSpec] at hSlotSpec; injection hSlotSpec
                        | some p =>
                          rcases p with ⟨isP, idx⟩
                          cases isP with
                          | true =>
                            rcases hPrevSpec with ⟨_, vPrev, hEPrev, hSymPrev⟩
                            rw [hSlotSpec.2] at hEPrev; injection hEPrev with hvEq; subst hvEq
                            exact K.valSymA_det prevSort v1 nPrev n1 hSymPrev hSym1
                          | false =>
                            rcases hPrevSpec with ⟨_, vPrev, hEPrev, hSymPrev⟩
                            rw [hSlotSpec.2] at hEPrev; injection hEPrev with hvEq; subst hvEq
                            exact K.valSymA_det prevSort v1 nPrev n1 hSymPrev hSym1
                      subst hnEq
                      rcases matchLockstepLhs_sound restA ps scs vsRest nsRest hEvR hSymRest hSub hM with
                        ⟨valEnv2, hSub2, hExt2, hEvRest⟩
                      refine ⟨valEnv2, hSub2, hExt2, ?_⟩
                      simp [sym_eval_list, sym_eval, hExt2 v nPrev hValV, hEvRest]
              | Lit c =>
                cases opA with
                | Param _ | Res _ => simp [matchLockstepLhs] at hM
                | Lit vLit =>
                  change (match K.data.litSymA vLit with
                    | some cNode => if Nat.beq c cNode then matchLockstepLhs K.data subst ps scs restA else none
                    | none => none) = some subst' at hM
                  simp [evalOpnd] at hEv1; subst hEv1
                  cases hLS : K.data.litSymA vLit with
                  | none => rw [hLS] at hM; nomatch hM
                  | some cNode =>
                    rw [hLS] at hM; dsimp only at hM
                    cases hcB : Nat.beq c cNode with
                    | false => rw [hcB] at hM; simp at hM
                    | true =>
                      rw [hcB] at hM; simp only [↓reduceIte] at hM
                      have hcEq := Nat.eq_of_beq_eq_true hcB
                      have hnEq : n1 = cNode := K.litSymA_sound sc vLit cNode n1 hLS hSym1
                      subst hcEq; subst hnEq
                      rcases matchLockstepLhs_sound restA ps scs vsRest nsRest hEvR hSymRest hSub hM with
                        ⟨valEnv2, hSub2, hExt2, hEvRest⟩
                      exact ⟨valEnv2, hSub2, hExt2, by simp [sym_eval_list, sym_eval, hEvRest]⟩
              | Calc ref vars =>
                cases opA with
                | Param _ | Res _ => simp [matchLockstepLhs] at hM
                | Lit vLit =>
                  change (match lockSubstLookupLits subst vars with
                    | none => none
                    | some argNats =>
                      match K.data.litSymA vLit with
                      | none => none
                      | some cNode =>
                        match K.data.symEnvData.calcFn ref argNats with
                        | some c => if Nat.beq c cNode then matchLockstepLhs K.data subst ps scs restA else none
                        | none => none) = some subst' at hM
                  simp [evalOpnd] at hEv1; subst hEv1
                  cases hLU : lockSubstLookupLits subst vars with
                  | none => rw [hLU] at hM; simp at hM
                  | some argNats =>
                    cases hLS : K.data.litSymA vLit with
                    | none => rw [hLU, hLS] at hM; simp at hM
                    | some cNode =>
                      rw [hLU, hLS, K.proof.symEnv_eq] at hM; dsimp only [SymEnv.toData] at hM
                      cases hCalc : K.symEnv.calcFn ref argNats with
                      | none => rw [hCalc] at hM; nomatch hM
                      | some c =>
                        rw [hCalc] at hM; dsimp only at hM
                        cases hcB : Nat.beq c cNode with
                        | false => rw [hcB] at hM; simp at hM
                        | true =>
                          rw [hcB] at hM; simp only [↓reduceIte] at hM
                          have hcEq := Nat.eq_of_beq_eq_true hcB
                          have hnEq : n1 = cNode := K.litSymA_sound sc vLit cNode n1 hLS hSym1
                          subst hcEq; subst hnEq
                          have hLUVal : lookupSymVars valEnv vars = some argNats :=
                            lockSubstLookupLits_sound hSub.litGet hLU
                          rcases matchLockstepLhs_sound restA ps scs vsRest nsRest hEvR hSymRest hSub hM with
                            ⟨valEnv2, hSub2, hExt2, hEvRest⟩
                          have hLUVal2 := lookupSymVars_mono hExt2 hLUVal
                          refine ⟨valEnv2, hSub2, hExt2, ?_⟩
                          simp [sym_eval_list, sym_eval, hLUVal2, hCalc, hEvRest]

private theorem matchLockstepRhs_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dEnvA dEnvB np capA capB nr : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val} {t : B.St}
    (hInv : LockstepInv K w dEnvA dEnvB np capA capB nr envA envB t)
    {subst : LockSubst} {valEnv : Radix Nat}
    (hSub : LockSubstInv K np nr envA subst valEnv) :
    ∀ (argsB : List (Opnd B)) (leaves : SymPats) (sorts : List ScalarSort),
      matchLockstepRhs K.data subst leaves sorts argsB = true →
      ∃ (valsB : List B.Val) (rawNats : List Nat),
        evalOpnds np nr envB argsB = some valsB ∧
        sym_eval_list K.symEnv leaves valEnv = some rawNats ∧
        ListRel3 K.valSymB sorts valsB rawNats
  | [], leaves, sorts, hM => by
    cases leaves <;> cases sorts <;> simp [matchLockstepRhs] at hM
    exact ⟨[], [], rfl, rfl, trivial⟩
  | opB :: restB, leaves, sorts, hM => by
    cases leaves with
    | nil => simp [matchLockstepRhs] at hM
    | cons leaf rest =>
      cases sorts with
      | nil => simp [matchLockstepRhs] at hM
      | cons sc scs =>
        cases leaf with
        | Op _ _ => simp [matchLockstepRhs] at hM
        | Var v =>
          have hIfAnd : ∀ {c t : Bool}, (if c = true then t else false) = true → c = true ∧ t = true := by
            intro c t; cases c <;> simp
          unfold matchLockstepRhs at hM; dsimp only at hM
          rcases hIfAnd hM with ⟨hHead, hM⟩
          cases hGS : lockSubstGet v subst with
          | none => rw [hGS] at hHead; nomatch hHead
          | some triple =>
            rcases triple with ⟨optSlot, vSort, optC⟩
            rw [hGS] at hHead; simp only [Bool.and_eq_true] at hHead
            rcases hHead with ⟨hSubSort, hMatchB⟩
            rcases hSub.entryOk v optSlot vSort optC hGS with ⟨n, hValV, hSpec⟩
            have hOne : ∃ vB : B.Val, evalOpnd np nr envB opB = some vB ∧ K.valSymB sc vB n := by
              cases optSlot with
              | some p =>
                rcases p with ⟨isP, srcK⟩
                cases isP with
                | true =>
                  rcases hSpec with ⟨hKLt, vA, hEA, hSymA0⟩
                  have hSymA : K.valSymA sc vA n := K.valSymA_sub vSort sc vA n hSubSort hSymA0
                  rcases hInv.slotRel srcK (by omega) with ⟨vA', vB, hEA', hEB', hRel⟩
                  rw [hEA] at hEA'; injection hEA' with hvEq; subst hvEq
                  have hSymB : K.valSymB sc vB n := K.valRel_sym w sc vA vB t n hRel hSymA
                  cases opB with
                  | Param k =>
                    have hkEq : k = srcK := Nat.eq_of_beq_eq_true hMatchB
                    subst hkEq
                    exact ⟨vB, by simp [evalOpnd, natBlt_eq_true.mpr hKLt, hEB'], hSymB⟩
                  | Res _ | Lit _ => nomatch hMatchB
                | false =>
                  rcases hSpec with ⟨hKLt, vA, hEA, hSymA0⟩
                  have hSymA : K.valSymA sc vA n := K.valSymA_sub vSort sc vA n hSubSort hSymA0
                  rcases hInv.slotRel (np + srcK) (by omega) with ⟨vA', vB, hEA', hEB', hRel⟩
                  rw [hEA] at hEA'; injection hEA' with hvEq; subst hvEq
                  have hSymB : K.valSymB sc vB n := K.valRel_sym w sc vA vB t n hRel hSymA
                  cases opB with
                  | Res k =>
                    have hkEq : k = srcK := Nat.eq_of_beq_eq_true hMatchB
                    subst hkEq
                    exact ⟨vB, by simp [evalOpnd, natBlt_eq_true.mpr hKLt, hEB'], hSymB⟩
                  | Param _ | Lit _ => nomatch hMatchB
              | none =>
                cases opB with
                | Param _ | Res _ => nomatch hMatchB
                | Lit vB =>
                  rw [hSpec] at hMatchB; dsimp only at hMatchB
                  cases hLB : K.data.litSymB vB with
                  | none => rw [hLB] at hMatchB; nomatch hMatchB
                  | some cB =>
                    rw [hLB] at hMatchB; simp only [Bool.and_eq_true, Nat.beq_eq] at hMatchB
                    exact ⟨vB, rfl, K.litSymB_sound sc vB n hMatchB.2⟩
            rcases hOne with ⟨vB, hEvB, hSymB⟩
            rcases matchLockstepRhs_sound hInv hSub restB rest scs hM with ⟨vsB, nsRest, hEvR, hSyR, hRel3R⟩
            exact ⟨vB :: vsB, n :: nsRest, by simp [evalOpnds, hEvB, hEvR],
                   by simp [sym_eval_list, sym_eval, hValV, hSyR], ⟨hSymB, hRel3R⟩⟩
        | Lit c =>
          cases opB with
          | Param _ | Res _ => simp [matchLockstepRhs] at hM
          | Lit vB =>
            change (if (litFitsSort sc c &&
              match K.data.litSymB vB with
              | some cB => Nat.beq c cB && K.data.checkLitSortB sc vB c
              | none => false) then matchLockstepRhs K.data subst rest scs restB else false) = true at hM
            cases hHead : (litFitsSort sc c &&
              match K.data.litSymB vB with
              | some cB => Nat.beq c cB && K.data.checkLitSortB sc vB c
              | none => false) with
            | false => rw [hHead] at hM; nomatch hM
            | true =>
              rw [hHead] at hM; simp only [↓reduceIte] at hM
              simp only [Bool.and_eq_true] at hHead
              have hLitB := hHead.2
              cases hLB : K.data.litSymB vB with
              | none => rw [hLB] at hLitB; nomatch hLitB
              | some cB =>
                rw [hLB] at hLitB; simp only [Bool.and_eq_true, Nat.beq_eq] at hLitB
                rcases matchLockstepRhs_sound hInv hSub restB rest scs hM with ⟨vsB, nsRest, hEvR, hSyR, hRel3R⟩
                exact ⟨vB :: vsB, c :: nsRest, by simp [evalOpnds, evalOpnd, hEvR],
                       by simp [sym_eval_list, sym_eval, hSyR], ⟨K.litSymB_sound sc vB c hLitB.2, hRel3R⟩⟩
        | Calc ref vars =>
          cases opB with
          | Param _ | Res _ => simp [matchLockstepRhs] at hM
          | Lit vB =>
            change (if (match lockSubstLookupLits subst vars with
              | none => false
              | some argNats =>
                match K.data.symEnvData.calcFn ref argNats with
                | none => false
                | some c =>
                  litFitsSort sc c &&
                  match K.data.litSymB vB with
                  | some cB => Nat.beq c cB && K.data.checkLitSortB sc vB c
                  | none => false) then matchLockstepRhs K.data subst rest scs restB else false) = true at hM
            cases hHead : (match lockSubstLookupLits subst vars with
              | none => false
              | some argNats =>
                match K.data.symEnvData.calcFn ref argNats with
                | none => false
                | some c =>
                  litFitsSort sc c &&
                  match K.data.litSymB vB with
                  | some cB => Nat.beq c cB && K.data.checkLitSortB sc vB c
                  | none => false) with
            | false => rw [hHead] at hM; nomatch hM
            | true =>
              rw [hHead] at hM; simp only [↓reduceIte] at hM
              cases hLU : lockSubstLookupLits subst vars with
              | none => rw [hLU] at hHead; nomatch hHead
              | some argNats =>
                rw [hLU, K.proof.symEnv_eq] at hHead; dsimp only [SymEnv.toData] at hHead
                cases hCalc : K.symEnv.calcFn ref argNats with
                | none => rw [hCalc] at hHead; nomatch hHead
                | some c =>
                  rw [hCalc] at hHead; simp only [Bool.and_eq_true] at hHead
                  rcases hHead with ⟨_, hLitB⟩
                  cases hLB : K.data.litSymB vB with
                  | none => rw [hLB] at hLitB; nomatch hLitB
                  | some cB =>
                    rw [hLB] at hLitB; simp only [Bool.and_eq_true, Nat.beq_eq] at hLitB
                    have hLUVal : lookupSymVars valEnv vars = some argNats :=
                      lockSubstLookupLits_sound hSub.litGet hLU
                    rcases matchLockstepRhs_sound hInv hSub restB rest scs hM with ⟨vsB, nsRest, hEvR, hSyR, hRel3R⟩
                    exact ⟨vB :: vsB, c :: nsRest, by simp [evalOpnds, evalOpnd, hEvR],
                           by simp [sym_eval_list, sym_eval, hLUVal, hCalc, hSyR],
                           ⟨K.litSymB_sound sc vB c hLitB.2, hRel3R⟩⟩

private theorem checkLockstepRuleGeneral_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    {dEnvA dEnvB np capA capB nr : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val} {s : A.St} {t : B.St}
    (hInv : LockstepInv K w dEnvA dEnvB np capA capB nr envA envB t)
    {oA : A.Op} {argsA : List (Opnd A)} {argValsA : List A.Val} {vA : A.Val}
    {oB : B.Op} {argsB : List (Opnd B)} {r : Rule}
    {lhsPats rhsPats : SymPats}
    (hSupA : K.supportsRuleA oA = true)
    (hSupB : K.supportsRuleB oB = true)
    (hLhs : r.lhs = .Op (K.sym_a oA) lhsPats)
    (hRhs : r.rhs = .Op (K.sym_b oB) rhsPats)
    (hEvA : evalOpnds np nr envA argsA = some argValsA)
    (hStepA : A.op oA argValsA s = .Next [vA] s)
    (hRuleValid : rule_valid K.symEnv r)
    (hGen : checkLockstepRuleGeneral K.data (K.sym_a oA) (K.sym_b oB) lhsPats rhsPats r.side argsA argsB = true) :
    ∃ (argValsB : List B.Val) (vB : B.Val),
      evalOpnds np nr envB argsB = some argValsB ∧
      B.op oB argValsB t = .Next [vB] t ∧
      (K.inv w).valRel vA vB t := by
  unfold checkLockstepRuleGeneral at hGen
  rw [K.proof.symEnv_eq] at hGen
  cases hLS : symOpSorts K.symEnv (K.sym_a oA) with
  | none => rw [symOpSorts] at hLS; rw [hLS] at hGen; nomatch hGen
  | some lsPair =>
    rcases lsPair with ⟨lhsArgSorts, lhsOutSort⟩
    cases hRS : symOpSorts K.symEnv (K.sym_b oB) with
    | none => rw [symOpSorts] at hLS hRS; rw [hLS, hRS] at hGen; nomatch hGen
    | some rsPair =>
      rcases rsPair with ⟨rhsArgSorts, rhsOutSort⟩
      have hLSD : symOpSortsData K.symEnv.toData (K.sym_a oA) = some (lhsArgSorts, lhsOutSort) := hLS
      have hRSD : symOpSortsData K.symEnv.toData (K.sym_b oB) = some (rhsArgSorts, rhsOutSort) := hRS
      rw [hLSD, hRSD] at hGen; dsimp only [SymEnv.toData] at hGen
      cases hOutEqB : lhsOutSort.beq rhsOutSort with
      | false => rw [hOutEqB] at hGen; nomatch hGen
      | true =>
        rw [hOutEqB] at hGen; simp only [↓reduceIte] at hGen
        have hOutEq : lhsOutSort = rhsOutSort := ScalarSort.eq_of_beq hOutEqB
        subst hOutEq
        have hOutConc : lhsOutSort.isConcrete = true := symOpSorts_out_concrete hRS
        cases hML : matchLockstepLhs K.data [] lhsPats lhsArgSorts argsA with
        | none => rw [hML] at hGen; nomatch hGen
        | some subst =>
          rw [hML] at hGen; simp only [Bool.and_eq_true] at hGen
          rcases hGen with ⟨hSideOk, hMR⟩
          rcases K.sym_a_sound oA argValsA s s vA lhsArgSorts lhsOutSort hSupA hLS hStepA with
            ⟨rawLhsArgs, rootResNat, hRel3Lhs, hEvalLhsOp, hSymAOut⟩
          rcases matchLockstepLhs_sound argsA lhsPats lhsArgSorts argValsA rawLhsArgs
              hEvA hRel3Lhs (lockSubstInv_empty K np nr envA) hML with
            ⟨valEnv, hSub, _, hEvalLhsPats⟩
          have hLhsEval : sym_eval K.symEnv r.lhs valEnv = some rootResNat := by
            rw [hLhs]; simp only [sym_eval, hEvalLhsPats]; exact hEvalLhsOp
          have hSide : ruleSideHolds K.symEnv r.side valEnv := by
            cases hs : r.side with
            | none => simp [ruleSideHolds]
            | some ref =>
              rw [hs] at hSideOk
              exact K.symEnv.checkSide_sound ref (lockSubstToLitRadix subst) valEnv hSub.litSub hSideOk
          have hRhsEval : sym_eval K.symEnv r.rhs valEnv = some rootResNat := by
            rw [← hRuleValid valEnv hSide]; exact hLhsEval
          rcases matchLockstepRhs_sound hInv hSub argsB rhsPats rhsArgSorts hMR with
            ⟨argValsB, rawRhsArgs, hEvB, hEvalRhsPats, hRel3Rhs⟩
          rw [hRhs] at hRhsEval
          simp only [sym_eval, hEvalRhsPats] at hRhsEval
          rcases K.sym_b_sound oB argValsB t rhsArgSorts lhsOutSort rawRhsArgs rootResNat
              hSupB hRS hRel3Rhs hRhsEval with ⟨vB, hStepB, hSymBOut⟩
          exact ⟨argValsB, vB, hEvB, hStepB,
                 K.valRel_of_sym w lhsOutSort vA vB t rootResNat hOutConc hSymAOut hSymBOut⟩

private theorem checkLockstepRule_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {dEnvA dEnvB np capA capB nr : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val} {s : A.St} {t : B.St}
    (hInv : LockstepInv K w dEnvA dEnvB np capA capB nr envA envB t)
    {oA : A.Op} {argsA : List (Opnd A)} {argValsA : List A.Val} {vA : A.Val}
    {oB : B.Op} {argsB : List (Opnd B)} {r : Rule}
    (hEvA : evalOpnds np nr envA argsA = some argValsA)
    (hStepA : A.op oA argValsA s = .Next [vA] s)
    (hRuleValid : rule_valid K.symEnv r)
    (hChk : checkLockstepRule K.data oA argsA oB argsB r = true) :
    ∃ (argValsB : List B.Val) (vB : B.Val),
      evalOpnds np nr envB argsB = some argValsB ∧
      B.op oB argValsB t = .Next [vB] t ∧
      (K.inv w).valRel vA vB t := by
  unfold checkLockstepRule at hChk
  cases hSup : (K.data.supportsRuleA oA && K.data.supportsRuleB oB) with
  | false => rw [hSup] at hChk; nomatch hChk
  | true =>
    rw [hSup] at hChk; dsimp only at hChk
    simp only [Bool.and_eq_true] at hSup
    rcases hSup with ⟨hSupA, hSupB⟩
    cases hLhs : r.lhs with
    | Var _ | Lit _ | Calc _ _ => rw [hLhs] at hChk; nomatch hChk
    | Op lhsOp lhsPats =>
      cases hRhs : r.rhs with
      | Var _ | Lit _ | Calc _ _ => rw [hLhs, hRhs] at hChk; nomatch hChk
      | Op rhsOp rhsPats =>
        rw [hLhs, hRhs] at hChk; dsimp only at hChk
        cases hOps : (lhsOp.beq (K.data.sym_a oA) && rhsOp.beq (K.data.sym_b oB)) with
        | false => rw [hOps] at hChk; nomatch hChk
        | true =>
          rw [hOps] at hChk; dsimp only at hChk
          simp only [Bool.and_eq_true] at hOps
          have hLhsOpEq : lhsOp = K.sym_a oA := SymOp.eq_of_beq hOps.1
          have hRhsOpEq : rhsOp = K.sym_b oB := SymOp.eq_of_beq hOps.2
          subst lhsOp; subst rhsOp
          have hFallback :
              checkLockstepRuleGeneral K.data (K.sym_a oA) (K.sym_b oB) lhsPats rhsPats r.side argsA argsB = true →
              ∃ (argValsB : List B.Val) (vB : B.Val),
                evalOpnds np nr envB argsB = some argValsB ∧
                B.op oB argValsB t = .Next [vB] t ∧
                (K.inv w).valRel vA vB t :=
            checkLockstepRuleGeneral_sound hInv hSupA hSupB hLhs hRhs hEvA hStepA hRuleValid
          cases hSide : r.side with
          | some ref =>
            rw [hSide] at hChk; dsimp only at hChk
            exact hFallback (by rw [hSide]; exact hChk)
          | none =>
            rw [hSide] at hChk; dsimp only at hChk
            -- Try the 2-variable equal-sort fast path; every non-matching shape falls back to `hFallback`.
            cases lhsPats with
            | nil => exact hFallback (by rw [hSide]; exact hChk)
            | cons lp0 lpRest =>
              cases lp0 with
              | Lit _ | Calc _ _ | Op _ _ => exact hFallback (by rw [hSide]; exact hChk)
              | Var v0 =>
                cases lpRest with
                | nil => exact hFallback (by rw [hSide]; exact hChk)
                | cons lp1 lpRest2 =>
                  cases lp1 with
                  | Lit _ | Calc _ _ | Op _ _ => exact hFallback (by rw [hSide]; exact hChk)
                  | Var v1 =>
                    cases lpRest2 with
                    | cons _ _ => exact hFallback (by rw [hSide]; exact hChk)
                    | nil =>
                      cases rhsPats with
                      | nil => exact hFallback (by rw [hSide]; exact hChk)
                      | cons rp0 rpRest =>
                        cases rp0 with
                        | Lit _ | Calc _ _ | Op _ _ => exact hFallback (by rw [hSide]; exact hChk)
                        | Var w0 =>
                          cases rpRest with
                          | nil => exact hFallback (by rw [hSide]; exact hChk)
                          | cons rp1 rpRest2 =>
                            cases rp1 with
                            | Lit _ | Calc _ _ | Op _ _ => exact hFallback (by rw [hSide]; exact hChk)
                            | Var w1 =>
                              cases rpRest2 with
                              | cons _ _ => exact hFallback (by rw [hSide]; exact hChk)
                              | nil =>
                                dsimp only at hChk
                                cases hFast : (!(Nat.beq v0 v1) && Nat.blt v0 256 && Nat.blt v1 256 && (K.data.sym_a oA).beq (K.data.sym_b oB)) with
                                | false =>
                                  rw [hFast] at hChk; dsimp only at hChk
                                  exact hFallback (by rw [hSide]; exact hChk)
                                | true =>
                                  rw [hFast] at hChk; dsimp only at hChk
                                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hFast
                                  have hv01Ne : v0 ≠ v1 := by intro hEq; subst hEq; simp at hFast
                                  have hv0Pow : v0 < 16 ^ 2 := by
                                    have := Nat.le_of_ble_eq_true hFast.1.1.2; omega
                                  have hv1Pow : v1 < 16 ^ 2 := by
                                    have := Nat.le_of_ble_eq_true hFast.1.2; omega
                                  have hSymEq : K.sym_a oA = K.sym_b oB := SymOp.eq_of_beq hFast.2
                                  cases argsA with
                                  | nil => nomatch hChk
                                  | cons a0 ta =>
                                    cases ta with
                                    | nil => nomatch hChk
                                    | cons a1 ta2 =>
                                      cases ta2 with
                                      | cons _ _ => nomatch hChk
                                      | nil =>
                                        cases argsB with
                                        | nil => nomatch hChk
                                        | cons b0 tb =>
                                          cases tb with
                                          | nil => nomatch hChk
                                          | cons b1 tb2 =>
                                            cases tb2 with
                                            | cons _ _ => nomatch hChk
                                            | nil =>
                                              dsimp only at hChk
                                              cases hEq2 : symOpHasEqual2Sorts K.data.symEnvData (K.data.sym_a oA) with
                                              | false => rw [hEq2] at hChk; dsimp only at hChk; exact hFallback (by rw [hSide]; exact hChk)
                                              | true =>
                                                rw [hEq2] at hChk; dsimp only at hChk
                                                have hSorts2 : ∃ s0 outSort, symOpSortsData K.data.symEnvData (K.data.sym_a oA) = some ([s0, s0], outSort) := by
                                                  cases hOpK : K.data.sym_a oA with
                                                  | Word b w =>
                                                    cases b with
                                                    | Shl | Shr => rw [hOpK] at hEq2; nomatch hEq2
                                                    | Add | Sub | Mul | Div | Rem | And | Or | Xor => exact ⟨.word w, .word w, rfl⟩
                                                  | _ =>
                                                    rw [hOpK] at hEq2; unfold symOpHasEqual2Sorts at hEq2
                                                    cases hS : symOpSortsData K.data.symEnvData _ with
                                                    | none => rw [hS] at hEq2; nomatch hEq2
                                                    | some sp =>
                                                      rcases sp with ⟨argSorts, outSort⟩
                                                      cases argSorts with
                                                      | nil => rw [hS] at hEq2; nomatch hEq2
                                                      | cons s0 st1 =>
                                                        cases st1 with
                                                        | nil => rw [hS] at hEq2; nomatch hEq2
                                                        | cons s1 st2 =>
                                                          cases st2 with
                                                          | cons _ _ => rw [hS] at hEq2; nomatch hEq2
                                                          | nil =>
                                                            rw [hS] at hEq2
                                                            have hSEq : s0 = s1 := ScalarSort.eq_of_beq hEq2
                                                            subst hSEq; exact ⟨s0, outSort, rfl⟩
                                                rcases hSorts2 with ⟨s0, outSort, hSorts⟩
                                                have hW0 : (match Nat.beq w0 v0 with
                                                  | true => opndMatchLockstep K.litEq a0 b0
                                                  | false => match Nat.beq w0 v1 with | true => opndMatchLockstep K.litEq a1 b0 | false => false) = true := by
                                                  cases h : (match Nat.beq w0 v0 with
                                                    | true => opndMatchLockstep K.litEq a0 b0
                                                    | false => match Nat.beq w0 v1 with | true => opndMatchLockstep K.litEq a1 b0 | false => false) with
                                                  | true => rfl
                                                  | false => rw [h] at hChk; nomatch hChk
                                                have hW1 : (match Nat.beq w1 v0 with
                                                  | true => opndMatchLockstep K.litEq a0 b1
                                                  | false => match Nat.beq w1 v1 with | true => opndMatchLockstep K.litEq a1 b1 | false => false) = true := by
                                                  rw [hW0] at hChk; exact hChk
                                                have hLS : symOpSorts K.symEnv (K.sym_a oA) = some ([s0, s0], outSort) := by
                                                  rw [K.proof.symEnv_eq] at hSorts; exact hSorts
                                                have hRS : symOpSorts K.symEnv (K.sym_b oB) = some ([s0, s0], outSort) := by
                                                  rw [← hSymEq]; exact hLS
                                                have hOutConc : outSort.isConcrete = true := symOpSorts_out_concrete hRS
                                                -- Unpack `evalOpnds np nr envA [a0, a1] = some argValsA`
                                                unfold evalOpnds at hEvA
                                                cases hEvA0 : evalOpnd np nr envA a0 with
                                                | none => rw [hEvA0] at hEvA; nomatch hEvA
                                                | some vA0 =>
                                                  rw [hEvA0] at hEvA; dsimp only at hEvA
                                                  unfold evalOpnds at hEvA
                                                  cases hEvA1 : evalOpnd np nr envA a1 with
                                                  | none => rw [hEvA1] at hEvA; nomatch hEvA
                                                  | some vA1 =>
                                                    rw [hEvA1] at hEvA; simp only [evalOpnds] at hEvA
                                                    injection hEvA with hValsAEq; subst hValsAEq
                                                    rcases K.sym_a_sound oA [vA0, vA1] s s vA [s0, s0] outSort hSupA hLS hStepA with
                                                      ⟨rawLhs, rootResNat, hRel3Lhs, hEvalLhsOp, hSymAOut⟩
                                                    cases rawLhs with
                                                    | nil => exact False.elim hRel3Lhs
                                                    | cons n0 nr1 =>
                                                      cases nr1 with
                                                      | nil => exact False.elim hRel3Lhs.2
                                                      | cons n1 nr2 =>
                                                        cases nr2 with
                                                        | cons _ _ => exact False.elim hRel3Lhs.2.2
                                                        | nil =>
                                                          rcases hRel3Lhs with ⟨hSym0, hSym1, _⟩
                                                          let ve0 := (Radix.empty : Radix Nat).putDepth 2 v0 n0
                                                          let valEnv := ve0.putDepth 2 v1 n1
                                                          have hBd0 : Radix.BoundedDepth 2 ve0 :=
                                                            Radix.boundedDepth_putDepth 2 .empty v0 n0 (Radix.boundedDepth_empty 2)
                                                          have hGet0 : valEnv.get v0 = some n0 := by
                                                            rw [Radix.get_putDepth_ne 2 ve0 v1 v0 n1 hBd0 hv1Pow hv01Ne]
                                                            exact Radix.get_putDepth_self 2 .empty v0 n0 hv0Pow
                                                          have hGet1 : valEnv.get v1 = some n1 :=
                                                            Radix.get_putDepth_self 2 ve0 v1 n1 hv1Pow
                                                          have hLhsEval : sym_eval K.symEnv r.lhs valEnv = some rootResNat := by
                                                            rw [hLhs]; simp only [sym_eval, sym_eval_list, hGet0, hGet1]; exact hEvalLhsOp
                                                          have hSideHold : ruleSideHolds K.symEnv r.side valEnv := by
                                                            rw [hSide]; simp [ruleSideHolds]
                                                          have hRhsEval : sym_eval K.symEnv r.rhs valEnv = some rootResNat := by
                                                            rw [← hRuleValid valEnv hSideHold]; exact hLhsEval
                                                          have matchVar : ∀ (wi : Nat) (bi : Opnd B),
                                                              (match Nat.beq wi v0 with
                                                               | true => opndMatchLockstep K.litEq a0 bi
                                                               | false => match Nat.beq wi v1 with | true => opndMatchLockstep K.litEq a1 bi | false => false) = true →
                                                              ∃ (vBi : B.Val) (mi : Nat),
                                                                evalOpnd np nr envB bi = some vBi ∧
                                                                valEnv.get wi = some mi ∧
                                                                K.valSymB s0 vBi mi := by
                                                            intro wi bi hW
                                                            cases hw0 : Nat.beq wi v0 with
                                                            | true =>
                                                              rw [hw0] at hW; dsimp only at hW
                                                              have hEq := Nat.eq_of_beq_eq_true hw0; subst hEq
                                                              rcases opndMatchLockstep_sound hRepr hInv hEvA0 hW with ⟨vBi, hEvBi, hReli⟩
                                                              exact ⟨vBi, n0, hEvBi, hGet0, K.valRel_sym w s0 vA0 vBi t n0 hReli hSym0⟩
                                                            | false =>
                                                              rw [hw0] at hW; dsimp only at hW
                                                              cases hw1 : Nat.beq wi v1 with
                                                              | false => rw [hw1] at hW; nomatch hW
                                                              | true =>
                                                                rw [hw1] at hW; dsimp only at hW
                                                                have hEq := Nat.eq_of_beq_eq_true hw1; subst hEq
                                                                rcases opndMatchLockstep_sound hRepr hInv hEvA1 hW with ⟨vBi, hEvBi, hReli⟩
                                                                exact ⟨vBi, n1, hEvBi, hGet1, K.valRel_sym w s0 vA1 vBi t n1 hReli hSym1⟩
                                                          rcases matchVar w0 b0 hW0 with ⟨vB0, m0, hEvB0, hGetW0, hSymB0⟩
                                                          rcases matchVar w1 b1 hW1 with ⟨vB1, m1, hEvB1, hGetW1, hSymB1⟩
                                                          rw [hRhs] at hRhsEval
                                                          simp only [sym_eval, sym_eval_list, hGetW0, hGetW1] at hRhsEval
                                                          rcases K.sym_b_sound oB [vB0, vB1] t [s0, s0] outSort [m0, m1] rootResNat
                                                              hSupB hRS ⟨hSymB0, hSymB1, trivial⟩ hRhsEval with ⟨vB, hStepB, hSymBOut⟩
                                                          exact ⟨[vB0, vB1], vB, by simp [evalOpnds, hEvB0, hEvB1], hStepB,
                                                                 K.valRel_of_sym w outSort vA vB t rootResNat hOutConc hSymAOut hSymBOut⟩

private theorem checkLockstepParamArgs_sound {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {dEnvA dEnvB np capA capB nr : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val} {t : B.St}
    (hInv : LockstepInv K w dEnvA dEnvB np capA capB nr envA envB t)
    {argsA : List (Opnd A)} {valsA : List A.Val}
    (hEvA : evalOpnds np nr envA argsA = some valsA) :
    ∀ {paramNodes : List Nat} {argsB : List (Opnd B)},
      checkLockstepParamArgs K.litEq argsA paramNodes argsB = true →
      ∃ valsB : List B.Val,
        evalOpnds np nr envB argsB = some valsB ∧
        paramNodes.length = valsB.length ∧
        (∀ k, k ∈ paramNodes → k < argsA.length) ∧
        (∀ j, j < valsB.length →
          ∃ k vA vB,
            listNth paramNodes j = some k ∧
            listNth valsA k = some vA ∧
            listNth valsB j = some vB ∧
            (K.inv w).valRel vA vB t)
  | [], [], _ => ⟨[], rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | [], _ :: _, h => by simp [checkLockstepParamArgs] at h
  | _ :: _, [], h => by simp [checkLockstepParamArgs] at h
  | pIdx :: pRest, oB :: bRest, h => by
    change (match listNth argsA pIdx with
            | none => false
            | some oA => match opndMatchLockstep K.litEq oA oB with | true => checkLockstepParamArgs K.litEq argsA pRest bRest | false => false) = true at h
    cases hNth : listNth argsA pIdx with
    | none => rw [hNth] at h; nomatch h
    | some oA =>
      rw [hNth] at h; dsimp only at h
      cases hM : opndMatchLockstep K.litEq oA oB with
      | false => rw [hM] at h; nomatch h
      | true =>
        rw [hM] at h; dsimp only at h
        have hpLt : pIdx < argsA.length := listNth_lt_length hNth
        have hEvalAt : ∃ vA, evalOpnd np nr envA oA = some vA ∧ listNth valsA pIdx = some vA := by
          have hGen : ∀ (os : List (Opnd A)) (vs : List A.Val) (idx : Nat),
              evalOpnds np nr envA os = some vs → listNth os idx = some oA →
              ∃ vA, evalOpnd np nr envA oA = some vA ∧ listNth vs idx = some vA := by
            intro os
            induction os with
            | nil => intro _ _ _ hN; simp [listNth] at hN
            | cons x xs ih =>
              intro vs idx hE hN
              unfold evalOpnds at hE
              cases hx : evalOpnd np nr envA x with
              | none => rw [hx] at hE; nomatch hE
              | some vx =>
                rw [hx] at hE; dsimp only at hE
                cases hxs : evalOpnds np nr envA xs with
                | none => rw [hxs] at hE; nomatch hE
                | some vxs =>
                  rw [hxs] at hE; injection hE with hEq; subst hEq
                  cases idx with
                  | zero =>
                    simp [listNth] at hN; subst hN
                    exact ⟨vx, hx, rfl⟩
                  | succ idx' => exact ih vxs idx' hxs hN
          exact hGen argsA valsA pIdx hEvA hNth
        rcases hEvalAt with ⟨vA, hEvOA, hNthVA⟩
        rcases opndMatchLockstep_sound hRepr hInv hEvOA hM with ⟨vB, hEvOB, hRel⟩
        rcases checkLockstepParamArgs_sound hRepr hInv hEvA h with ⟨vsB, hEvRB, hLenR, hMemR, hRelR⟩
        refine ⟨vB :: vsB, by simp [evalOpnds, hEvOB, hEvRB], by simp [hLenR], ?_, ?_⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hTl
          · exact hpLt
          · exact hMemR k hTl
        · intro j hj
          cases j with
          | zero => exact ⟨pIdx, vA, vB, rfl, hNthVA, rfl, hRel⟩
          | succ j' => exact hRelR j' (Nat.lt_of_succ_lt_succ hj)

private theorem checkLockstepEdge_step {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {K : SymCorr A B} {w : SimWitness}
    (hRepr : ReprLaw K.inv K.opKindA K.checkPureOpPair K.checkSyncOpPair K.litEq w)
    {fa : Fun A} {fb : Fun B} {heads : Tree Nat HeadMap}
    {dEnvA dEnvB np capA capB nr : Nat}
    {envA : Radix A.Val} {envB : Radix B.Val} {t : B.St}
    {eA : Edge A} {eB : Edge B} {valsA : List A.Val}
    (hInv : LockstepInv K w dEnvA dEnvB np capA capB nr envA envB t)
    (hEvA : evalOpnds np nr envA eA.args = some valsA)
    (hE : checkLockstepEdge K.litEq fa fb heads eA eB = true) :
    ∃ (succHm : HeadMap) (succBlkA : Block A) (succBlkB : Block B) (valsB : List B.Val),
      heads.getNat eB.to = some succHm ∧
      succHm.srcBlk = eA.to ∧
      fa.blocks.getNat eA.to = some succBlkA ∧
      fb.blocks.getNat eB.to = some succBlkB ∧
      evalOpnds np nr envB eB.args = some valsB ∧
      valsA.length = succBlkA.params.length ∧
      valsB.length = succBlkB.params.length ∧
      succHm.paramNodes.length = succBlkB.params.length ∧
      allNodesBelow succBlkA.params.length succHm.paramNodes = true ∧
      (∀ j, j < succBlkB.params.length →
        ∃ k vA vB,
          listNth succHm.paramNodes j = some k ∧
          listNth valsA k = some vA ∧
          listNth valsB j = some vB ∧
          (K.inv w).valRel vA vB t) := by
  unfold checkLockstepEdge at hE
  simp only [simGetNatFast_eq] at hE
  cases hHm : heads.getNat eB.to with
  | none => rw [hHm] at hE; contradiction
  | some succHm =>
  cases hBA : fa.blocks.getNat eA.to with
  | none => rw [hHm, hBA] at hE; contradiction
  | some succBlkA =>
  cases hBB : fb.blocks.getNat eB.to with
  | none => rw [hHm, hBA, hBB] at hE; contradiction
  | some succBlkB =>
  rw [hHm, hBA, hBB] at hE
  simp only [Bool.and_eq_true, Nat.beq_eq] at hE
  rcases hE with ⟨⟨⟨⟨hSrcEq, hLenArgsA⟩, hLenArgsB⟩, hLenHm⟩, hArgsChk⟩
  have hLenVA : valsA.length = succBlkA.params.length := by
    rw [evalOpnds_length eA.args valsA hEvA]; exact hLenArgsA
  cases hId : isIdentityNodes 0 eA.args.length succHm.paramNodes with
  | true =>
    rw [hId] at hArgsChk; dsimp only at hArgsChk
    rcases opndsMatchLockstep_sound hRepr hInv hEvA hArgsChk with ⟨valsB, hEvB, hRelVals⟩
    have hLenVB : valsB.length = succBlkB.params.length := by
      rw [evalOpnds_length eB.args valsB hEvB]; exact hLenArgsB
    rcases isIdentityNodes_nth eA.args.length 0 succHm.paramNodes hId with ⟨hIdLen, hIdMem, hIdNth⟩
    refine ⟨succHm, succBlkA, succBlkB, valsB, rfl, hSrcEq, rfl, rfl, hEvB, hLenVA, hLenVB, hLenHm, ?_, ?_⟩
    · apply allNodesBelow_of_mem
      intro k hk; rw [← hLenArgsA]; simpa using hIdMem k hk
    · intro j hj
      have hjArgs : j < eA.args.length := by omega
      have hjVA : j < valsA.length := by rw [evalOpnds_length eA.args valsA hEvA]; exact hjArgs
      rcases listRel2_nth hRelVals j hjVA with ⟨vA, vB, hNthA, hNthB, hRelV⟩
      refine ⟨j, vA, vB, ?_, hNthA, hNthB, hRelV⟩
      simpa using hIdNth j hjArgs
  | false =>
    rw [hId] at hArgsChk; dsimp only at hArgsChk
    rcases checkLockstepParamArgs_sound hRepr hInv hEvA hArgsChk with ⟨valsB, hEvB, hLenPV, hMemLt, hRelMap⟩
    have hLenVB : valsB.length = succBlkB.params.length := by
      rw [evalOpnds_length eB.args valsB hEvB]; exact hLenArgsB
    refine ⟨succHm, succBlkA, succBlkB, valsB, rfl, hSrcEq, rfl, rfl, hEvB, hLenVA, hLenVB, hLenHm, ?_, ?_⟩
    · apply allNodesBelow_of_mem
      intro k hk; rw [← hLenArgsA]; exact hMemLt k hk
    · intro j hj; rw [← hLenVB] at hj; exact hRelMap j hj

private theorem checkLockstepSwitchCases_getNat {A B : Dialect}
    {litEq : A.Val → B.Val → Bool} {fa : Fun A} {fb : Fun B} {heads : Tree Nat HeadMap} :
    ∀ {casesA : Tree Nat (Edge A)} {casesB : Tree Nat (Edge B)},
      checkLockstepSwitchCases litEq fa fb heads casesA casesB = true →
      ∀ k,
        (casesA.getNat k = none ∧ casesB.getNat k = none) ∨
        (∃ eA eB, casesA.getNat k = some eA ∧ casesB.getNat k = some eB ∧
          checkLockstepEdge litEq fa fb heads eA eB = true)
  | .leaf, .leaf, _, _ => Or.inl ⟨rfl, rfl⟩
  | .leaf, .node _ _ _ _, h, _ => by simp [checkLockstepSwitchCases] at h
  | .node _ _ _ _, .leaf, h, _ => by simp [checkLockstepSwitchCases] at h
  | .node lA kA eA rA, .node lB kB eB rB, h, k => by
    unfold checkLockstepSwitchCases at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨⟨⟨rfl, hL⟩, hE⟩, hR⟩
    simp only [Tree.getNat, Tree.getBy]
    cases hEq : Nat.beq k kA with
    | true => exact Or.inr ⟨eA, eB, rfl, rfl, hE⟩
    | false =>
      cases hLt : natBlt k kA with
      | true => exact checkLockstepSwitchCases_getNat hL k
      | false => exact checkLockstepSwitchCases_getNat hR k

private theorem sim_step_term_lockstep {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (K : SymCorr A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (p : Prog A) (q : Prog B) (fid : FunId)
    (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
    (n : Nat)
    (hCalls : calls_refine p q callees (n + 1))
    (ihBlock :
      ∀ (bSrc' bTgt' : Nat) (psA' : List A.Val) (s' : A.St) (psB' : List B.Val) (t' : B.St),
        SafeAllFuel p (.block fid bSrc' psA' s') →
        ReachesFrom p fid a0 s0 (.block fid bSrc' psA' s') →
        (K.inv w).stRel fi fid a0 s0 b0 t0 s' t' →
        BlockParamsRelated K fa fb w bSrc' bTgt' psA' psB' t' →
        subcallsReqCore q (progReq q) n (.block fid bTgt' psB' t') ∧
        ∀ oB : Out B,
          run_block q n fid bTgt' psB' t' = some oB →
          ∃ (M : Nat) (oA : Out A),
            run_fun p M fid a0 s0 = some oA ∧
            (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB)
    (hm : HeadMap) (bTgt : Nat) (blkA : Block A) (blkB : Block B) (psB : List B.Val)
    {dEnvA dEnvB np capA capB : Nat}
    (hLenPsB : psB.length = np)
    (atIdx nr : Nat) (envA : Radix A.Val) (sCur : A.St) (envB : Radix B.Val) (tCur : B.St)
    (hSafeA : SafeAllFuel p (.insts fid fa hm.srcBlk blkA atIdx np nr dEnvA envA [] sCur))
    (hReachA : ReachesFrom p fid a0 s0 (.insts fid fa hm.srcBlk blkA atIdx np nr dEnvA envA [] sCur))
    (hStCur : (K.inv w).stRel fi fid a0 s0 b0 t0 sCur tCur)
    (hInv : LockstepInv K w dEnvA dEnvB np capA capB nr envA envB tCur)
    (hTerm : checkLockstepTerm K.litEq fa fb fi w.heads callees blkA.term blkB.term = true) :
    subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
      fid fb bTgt blkB atIdx psB.length nr dEnvB envB [] tCur ∧
    ∀ oB : Out B,
      run_insts q (n + 1) fid fb bTgt blkB atIdx psB.length nr dEnvB envB [] tCur = some oB →
      ∃ (M : Nat) (oA : Out A),
        run_fun p M fid a0 s0 = some oA ∧
        (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB := by
  have hRepr := K.repr_sound w
  cases hTA : blkA.term <;> cases hTB : blkB.term <;>
    rw [hTA, hTB] at hTerm <;> simp only [checkLockstepTerm] at hTerm
  all_goals try contradiction
  · -- Jump / Jump
    next eA eB =>
    have hSafeA' : SafeAllFuel p (.insts fid fa hm.srcBlk
        { params := blkA.params, body := blkA.body, term := .Jump eA } atIdx np nr dEnvA envA [] sCur) := by
      have hEq : ({ params := blkA.params, body := blkA.body, term := .Jump eA } : Block A) = blkA := by
        cases blkA; simp at hTA; subst hTA; rfl
      rw [hEq]; exact hSafeA
    rcases SafeAllFuel.step_jump hSafeA' with ⟨valsA, hEvA, hSafeSuccA⟩
    rcases checkLockstepEdge_step hRepr hInv hEvA hTerm with
      ⟨succHm, succBlkA, succBlkB, valsB, hSHm, hSSrc, hSBA, hSBB, hEvB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
    have hEvB' : evalOpnds psB.length nr envB eB.args = some valsB := by rw [hLenPsB]; exact hEvB
    have hReachSuccA : ReachesFrom p fid a0 s0 (.block fid eA.to valsA sCur) := by
      intro m out hNext
      have hCur : run_insts p (m + 1) fid fa hm.srcBlk blkA atIdx np nr dEnvA envA [] sCur = some out := by
        cases blkA with | mk pa ba ta => dsimp at hTA; subst hTA; simp only [run_insts_nil_jump, hEvA]; exact hNext
      exact hReachA (m + 1) out hCur
    have ⟨hSubSucc, hRunSucc⟩ := ihBlock eA.to eB.to valsA sCur valsB tCur hSafeSuccA hReachSuccA hStCur
      ⟨succHm, succBlkA, succBlkB, hSHm, hSSrc, hSBA, hSBB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
    refine ⟨by simp [subcallsInstsStep, hTB, subcallsTermStep, hEvB', hSubSucc], ?_⟩
    intro oB hRunB
    cases blkB with | mk pb bb tb =>
    dsimp at hTB; subst hTB
    simp only [run_insts_nil_jump, hEvB'] at hRunB
    exact hRunSucc oB hRunB
  · -- Branch / Branch
    next condA tA fA condB tB fB =>
    simp only [Bool.and_eq_true] at hTerm
    rcases hTerm with ⟨⟨hCond, hET⟩, hEF⟩
    have hSafe0Step := hSafeA 0
    simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep] at hSafe0Step
    cases hEvCA : evalOpnd np nr envA condA with
    | none => rw [hEvCA] at hSafe0Step; exact False.elim hSafe0Step
    | some cvA =>
      rw [hEvCA] at hSafe0Step; dsimp only at hSafe0Step
      rcases opndMatchLockstep_sound hRepr hInv hEvCA hCond with ⟨cvB, hEvCB, hCvRel⟩
      have hEvCB' : evalOpnd psB.length nr envB condB = some cvB := by rw [hLenPsB]; exact hEvCB
      cases hTestA : A.test cvA with
      | none => rw [hTestA] at hSafe0Step; exact False.elim hSafe0Step
      | some bval =>
        have hTestB : B.test cvB = some bval := (K.inv w).test_sound cvA cvB tCur bval hCvRel hTestA
        cases bval with
        | true =>
          rw [hTestA] at hSafe0Step
          cases hEvA : evalOpnds np nr envA tA.args with
          | none => rw [hEvA] at hSafe0Step; exact False.elim hSafe0Step
          | some valsA =>
            rcases checkLockstepEdge_step hRepr hInv hEvA hET with
              ⟨succHm, succBlkA, succBlkB, valsB, hSHm, hSSrc, hSBA, hSBB, hEvB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
            have hEvB' : evalOpnds psB.length nr envB tB.args = some valsB := by rw [hLenPsB]; exact hEvB
            have hSafeSuccA : SafeAllFuel p (.block fid tA.to valsA sCur) := by
              intro m; have hmS := hSafeA (m + 1)
              simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep, hEvCA, hTestA, hEvA] at hmS
              exact hmS
            have hReachSuccA : ReachesFrom p fid a0 s0 (.block fid tA.to valsA sCur) := by
              intro m out hNext
              have hCur : run_insts p (m + 1) fid fa hm.srcBlk blkA atIdx np nr dEnvA envA [] sCur = some out := by
                cases blkA with | mk pa ba ta => dsimp at hTA; subst hTA; simp only [run_insts_nil_branch, hEvCA, hTestA, hEvA]; exact hNext
              exact hReachA (m + 1) out hCur
            have ⟨hSubSucc, hRunSucc⟩ := ihBlock tA.to tB.to valsA sCur valsB tCur hSafeSuccA hReachSuccA hStCur
              ⟨succHm, succBlkA, succBlkB, hSHm, hSSrc, hSBA, hSBB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
            refine ⟨by simp [subcallsInstsStep, hTB, subcallsTermStep, hEvCB', hTestB, hEvB', hSubSucc], ?_⟩
            intro oB hRunB
            cases blkB with | mk pb bb tb =>
            dsimp at hTB; subst hTB; simp only [run_insts_nil_branch, hEvCB', hTestB, hEvB'] at hRunB
            exact hRunSucc oB hRunB
        | false =>
          rw [hTestA] at hSafe0Step
          cases hEvA : evalOpnds np nr envA fA.args with
          | none => rw [hEvA] at hSafe0Step; exact False.elim hSafe0Step
          | some valsA =>
            rcases checkLockstepEdge_step hRepr hInv hEvA hEF with
              ⟨succHm, succBlkA, succBlkB, valsB, hSHm, hSSrc, hSBA, hSBB, hEvB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
            have hEvB' : evalOpnds psB.length nr envB fB.args = some valsB := by rw [hLenPsB]; exact hEvB
            have hSafeSuccA : SafeAllFuel p (.block fid fA.to valsA sCur) := by
              intro m; have hmS := hSafeA (m + 1)
              simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep, hEvCA, hTestA, hEvA] at hmS
              exact hmS
            have hReachSuccA : ReachesFrom p fid a0 s0 (.block fid fA.to valsA sCur) := by
              intro m out hNext
              have hCur : run_insts p (m + 1) fid fa hm.srcBlk blkA atIdx np nr dEnvA envA [] sCur = some out := by
                cases blkA with | mk pa ba ta => dsimp at hTA; subst hTA; simp only [run_insts_nil_branch, hEvCA, hTestA, hEvA]; exact hNext
              exact hReachA (m + 1) out hCur
            have ⟨hSubSucc, hRunSucc⟩ := ihBlock fA.to fB.to valsA sCur valsB tCur hSafeSuccA hReachSuccA hStCur
              ⟨succHm, succBlkA, succBlkB, hSHm, hSSrc, hSBA, hSBB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
            refine ⟨by simp [subcallsInstsStep, hTB, subcallsTermStep, hEvCB', hTestB, hEvB', hSubSucc], ?_⟩
            intro oB hRunB
            cases blkB with | mk pb bb tb =>
            dsimp at hTB; subst hTB; simp only [run_insts_nil_branch, hEvCB', hTestB, hEvB'] at hRunB
            exact hRunSucc oB hRunB
  · -- Switch / Switch
    next scrutA casesA dfltA scrutB casesB dfltB =>
    simp only [Bool.and_eq_true] at hTerm
    rcases hTerm with ⟨⟨hScrut, hED⟩, hEC⟩
    have hSafe0Step := hSafeA 0
    simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep] at hSafe0Step
    cases hEvSA : evalOpnd np nr envA scrutA with
    | none => rw [hEvSA] at hSafe0Step; exact False.elim hSafe0Step
    | some svA =>
      rw [hEvSA] at hSafe0Step; dsimp only at hSafe0Step
      rcases opndMatchLockstep_sound hRepr hInv hEvSA hScrut with ⟨svB, hEvSB, hSvRel⟩
      have hEvSB' : evalOpnd psB.length nr envB scrutB = some svB := by rw [hLenPsB]; exact hEvSB
      cases hKeyA : A.key svA with
      | none => rw [hKeyA] at hSafe0Step; exact False.elim hSafe0Step
      | some kVal =>
        have hKeyB : B.key svB = some kVal := (K.inv w).key_sound svA svB tCur kVal hSvRel hKeyA
        have handleChosen :
            ∀ (eA : Edge A) (eB : Edge B),
              ((casesA.getNat kVal = none ∧ eA = dfltA) ∨ casesA.getNat kVal = some eA) →
              ((casesB.getNat kVal = none ∧ eB = dfltB) ∨ casesB.getNat kVal = some eB) →
              checkLockstepEdge K.litEq fa fb w.heads eA eB = true →
              subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
                fid fb bTgt blkB atIdx psB.length nr dEnvB envB [] tCur ∧
              ∀ oB : Out B,
                run_insts q (n + 1) fid fb bTgt blkB atIdx psB.length nr dEnvB envB [] tCur = some oB →
                ∃ (M : Nat) (oA : Out A),
                  run_fun p M fid a0 s0 = some oA ∧
                  (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB := by
          intro eA eB hCA hCB hEX
          have hEvA : ∃ valsA, evalOpnds np nr envA eA.args = some valsA := by
            have hmS := hSafeA 0
            rcases hCA with ⟨hCA0, rfl⟩ | hCA0
            · simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep, hEvSA, hKeyA, hCA0] at hmS
              cases hEv : evalOpnds np nr envA eA.args with
              | none => rw [hEv] at hmS; exact False.elim hmS
              | some vs => exact ⟨vs, rfl⟩
            · simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep, hEvSA, hKeyA, hCA0] at hmS
              cases hEv : evalOpnds np nr envA eA.args with
              | none => rw [hEv] at hmS; exact False.elim hmS
              | some vs => exact ⟨vs, rfl⟩
          rcases hEvA with ⟨valsA, hEvA⟩
          rcases checkLockstepEdge_step hRepr hInv hEvA hEX with
            ⟨succHm, succBlkA, succBlkB, valsB, hSHm, hSSrc, hSBA, hSBB, hEvB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
          have hEvB' : evalOpnds psB.length nr envB eB.args = some valsB := by rw [hLenPsB]; exact hEvB
          have hSafeSuccA : SafeAllFuel p (.block fid eA.to valsA sCur) := by
            intro m; have hmS := hSafeA (m + 1)
            rcases hCA with ⟨hCA0, rfl⟩ | hCA0 <;>
              simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep, hEvSA, hKeyA, hCA0, hEvA] at hmS <;> exact hmS
          have hReachSuccA : ReachesFrom p fid a0 s0 (.block fid eA.to valsA sCur) := by
            intro m out hNext
            have hCur : run_insts p (m + 1) fid fa hm.srcBlk blkA atIdx np nr dEnvA envA [] sCur = some out := by
              cases blkA with | mk pa ba ta =>
              dsimp at hTA; subst hTA
              rcases hCA with ⟨hCA0, rfl⟩ | hCA0 <;>
                simp only [run_insts_nil_switch, hEvSA, hKeyA, hCA0, hEvA] <;> exact hNext
            exact hReachA (m + 1) out hCur
          have ⟨hSubSucc, hRunSucc⟩ := ihBlock eA.to eB.to valsA sCur valsB tCur hSafeSuccA hReachSuccA hStCur
            ⟨succHm, succBlkA, succBlkB, hSHm, hSSrc, hSBA, hSBB, hLVA, hLVB, hLHm, hSBelow, hSRel⟩
          refine ⟨?_, ?_⟩
          · rcases hCB with ⟨hCB0, rfl⟩ | hCB0 <;>
              simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvSB', hKeyB, hCB0, hEvB'] <;> exact hSubSucc
          · intro oB hRunB
            cases blkB with | mk pb bb tb =>
            dsimp at hTB; subst hTB
            rcases hCB with ⟨hCB0, rfl⟩ | hCB0 <;>
              simp only [run_insts_nil_switch, hEvSB', hKeyB, hCB0, hEvB'] at hRunB <;> exact hRunSucc oB hRunB
        rcases checkLockstepSwitchCases_getNat hEC kVal with ⟨hNoneA, hNoneB⟩ | ⟨eA, eB, hSomeA, hSomeB, hEC'⟩
        · exact handleChosen dfltA dfltB (Or.inl ⟨hNoneA, rfl⟩) (Or.inl ⟨hNoneB, rfl⟩) hED
        · exact handleChosen eA eB (Or.inr hSomeA) (Or.inr hSomeB) hEC'
  · -- TailCall / TailCall
    next calleeA argsOpA calleeB argsOpB =>
    cases calleeA <;> cases calleeB <;> dsimp only at hTerm
    all_goals try contradiction
    next gA gB =>
    simp only [Bool.and_eq_true] at hTerm
    rcases hTerm with ⟨hGEq, hGiChk⟩
    have hgEq := FunId.eq_of_beq hGEq; subst hgEq
    cases hGi : callees.get gA with
    | none => rw [hGi] at hGiChk; nomatch hGiChk
    | some gi =>
      rw [hGi] at hGiChk; simp only [Bool.and_eq_true, Nat.beq_eq] at hGiChk
      rcases hGiChk with ⟨⟨hArB, hRetAr⟩, hArgsChk⟩
      have hSafeA' : SafeAllFuel p (.insts fid fa hm.srcBlk
          { params := blkA.params, body := blkA.body, term := .TailCall (.Direct gA) argsOpA } atIdx np nr dEnvA envA [] sCur) := by
        have hEq : ({ params := blkA.params, body := blkA.body, term := .TailCall (.Direct gA) argsOpA } : Block A) = blkA := by
          cases blkA; simp at hTA; subst hTA; rfl
        rw [hEq]; exact hSafeA
      rcases SafeAllFuel.step_tailcall_direct hSafeA' with ⟨valsA, hEvA, hSafeG⟩
      rcases opndsMatchLockstep_sound hRepr hInv hEvA hArgsChk with ⟨valsB, hEvB, hArgsRel⟩
      have hEvB' : evalOpnds psB.length nr envB argsOpB = some valsB := by rw [hLenPsB]; exact hEvB
      rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p gA valsA sCur).mp hSafeG) with
        ⟨ga, hGetGa, hBeqArGa, hFunReqGa, _⟩
      rcases hCalls gA gi hGi with ⟨hMatchGaAll, hMatchGbAll, hRefG⟩
      have hMatchGa := hMatchGaAll ga hGetGa
      have hLenVA_ga : valsA.length = ga.arity := Nat.eq_of_beq_eq_true hBeqArGa
      have hLenVB_ga : valsB.length = ga.arity := by rw [← hArgsRel.length_eq]; exact hLenVA_ga
      have hInitG := (K.inv w).call_init_sound fi gi fid gA ga a0 s0 b0 t0 valsA sCur valsB tCur
        hMatchGa hFunReqGa hLenVA_ga hLenVB_ga hStCur hArgsRel
      have hProgReqQ : progReq q gA valsB tCur := by
        unfold progReq
        cases hGb : q.funs.get gA with
        | none => trivial
        | some gb =>
          rcases hInitG with ⟨absArgs, tr, _, _, _, hEntryB⟩
          exact bB.entry_implies_req gb gi gA valsB tCur absArgs tr (hMatchGbAll gb hGb) hEntryB
      have ⟨hSubG, hOutG⟩ := hRefG n (Nat.lt_succ_self n) valsA sCur valsB tCur hInitG hSafeG
      have hSubCoreG : subcallsReqCore q (progReq q) n (.fun_ gA valsB tCur) := hSubG hProgReqQ
      refine ⟨by simp [subcallsInstsStep, hTB, subcallsTermStep, hEvB', hProgReqQ, hSubCoreG], ?_⟩
      intro oB hRunB
      cases blkB with | mk pb bb tb =>
      dsimp at hTB; subst hTB
      simp only [run_insts_nil_tailcall_direct, hEvB'] at hRunB
      rcases hOutG n (Nat.le_refl n) oB hRunB with ⟨mG, oA, hRunG, hRelOutG⟩
      have hCurA : run_insts p (mG + 1) fid fa hm.srcBlk blkA atIdx np nr dEnvA envA [] sCur = some oA := by
        cases blkA with | mk pa ba ta => dsimp at hTA; subst hTA; simp only [run_insts_nil_tailcall_direct, hEvA]; exact hRunG
      rcases hReachA (mG + 1) oA hCurA with ⟨M, hRunM⟩
      exact ⟨M, oA, hRunM, (K.inv w).tailcall_ret_sound fi gi fid gA a0 s0 b0 t0 valsA sCur valsB tCur oA oB hRetAr hStCur hRelOutG⟩
  · -- Return / Return
    next retsA retsB =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at hTerm
    rcases hTerm with ⟨⟨hLenRA, hLenRB⟩, hRetsChk⟩
    have hSafe0Step := hSafeA 0
    simp only [safeReqCore_succ, safeStep, safeInstsStep, hTA, safeTermStep] at hSafe0Step
    cases hEvA : evalOpnds np nr envA retsA with
    | none => rw [hEvA] at hSafe0Step; exact False.elim hSafe0Step
    | some valsA =>
      rcases opndsMatchLockstep_sound hRepr hInv hEvA hRetsChk with ⟨valsB, hEvB, hRetsRel⟩
      have hEvB' : evalOpnds psB.length nr envB retsB = some valsB := by rw [hLenPsB]; exact hEvB
      have hValsALen : valsA.length = fi.retArity := by rw [evalOpnds_length retsA valsA hEvA]; exact hLenRA
      have hValsBLen : valsB.length = fi.retArity := by rw [← hRetsRel.length_eq]; exact hValsALen
      refine ⟨by simp [subcallsInstsStep, hTB, subcallsTermStep], ?_⟩
      intro oB hRunB
      cases blkB with | mk pb bb tb =>
      dsimp at hTB; subst hTB
      simp only [run_insts_nil_return, hEvB'] at hRunB
      injection hRunB with hOutEq; subst hOutEq
      have hCurA : run_insts p 1 fid fa hm.srcBlk blkA atIdx np nr dEnvA envA [] sCur = some (.Ret valsA sCur) := by
        cases blkA with | mk pa ba ta => dsimp at hTA; subst hTA; simp only [run_insts_nil_return, hEvA]
      rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
      exact ⟨M, .Ret valsA sCur, hRunM,
             (K.inv w).return_sound fi fid a0 s0 b0 t0 valsA sCur valsB tCur hValsALen hValsBLen hStCur hRetsRel⟩
  · -- Trap / Trap
    next codeA codeB =>
    have hCodeEq : codeA = codeB := TrapCode.eq_of_beq hTerm
    subst hCodeEq
    refine ⟨by simp [subcallsInstsStep, hTB, subcallsTermStep], ?_⟩
    intro oB hRunB
    cases blkB with | mk pb bb tb =>
    dsimp at hTB; subst hTB
    rw [run_insts_nil_trap] at hRunB
    injection hRunB with hOutEq; subst hOutEq
    have hCurA : run_insts p 1 fid fa hm.srcBlk blkA atIdx np nr dEnvA envA [] sCur = some (.Trapped codeA) := by
      cases blkA with | mk pa ba ta => dsimp at hTA; subst hTA; rw [run_insts_nil_trap]
    rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
    exact ⟨M, .Trapped codeA, hRunM, rfl⟩

private theorem sim_step_block_lockstep {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (K : SymCorr A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (p : Prog A) (q : Prog B) (fid : FunId)
    (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
    (n : Nat)
    (hNoExB : bB.mayExhaust = false)
    (hSrcIdx : sitesIndexOk fa.sites w.srcPtSite = true)
    (hTgtIdx : sitesIndexOk fb.sites w.tgtPtSite = true)
    (hGetFa : p.funs.get fid = some fa)
    (hGetFb : q.funs.get fid = some fb)
    (hExtEq : p.externs = q.externs)
    (hCalls : calls_refine p q callees (n + 1))
    (hIndCov : funHasCallInd fb = true →
      ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi)
    (hCites : cites_hold_prog (A := A) K.symEnv p fid (simCites w))
    (hSafe0 : safe_req p fid a0 s0)
    (ihBlock :
      ∀ (bSrc' bTgt' : Nat) (psA' : List A.Val) (s' : A.St) (psB' : List B.Val) (t' : B.St),
        SafeAllFuel p (.block fid bSrc' psA' s') →
        ReachesFrom p fid a0 s0 (.block fid bSrc' psA' s') →
        (K.inv w).stRel fi fid a0 s0 b0 t0 s' t' →
        BlockParamsRelated K fa fb w bSrc' bTgt' psA' psB' t' →
        subcallsReqCore q (progReq q) n (.block fid bTgt' psB' t') ∧
        ∀ oB : Out B,
          run_block q n fid bTgt' psB' t' = some oB →
          ∃ (M : Nat) (oA : Out A),
            run_fun p M fid a0 s0 = some oA ∧
            (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB)
    {hm : HeadMap} {bTgt : Nat} {blkA : Block A} {blkB : Block B}
    {psA : List A.Val} {s : A.St} {psB : List B.Val} {t : B.St}
    {w1 w2 : List WalkEntry} {f1 f2 : List FactUse}
    (hGetBlkA : fa.blocks.getNat hm.srcBlk = some blkA)
    (hGetBlkB : fb.blocks.getNat bTgt = some blkB)
    (hLenPsA : psA.length = blkA.params.length)
    (hLenPsB : psB.length = blkB.params.length)
    (hParamRel :
      ∀ j, j < blkB.params.length →
        ∃ k vA vB,
          listNth hm.paramNodes j = some k ∧
          listNth psA k = some vA ∧
          listNth psB j = some vB ∧
          (K.inv w).valRel vA vB t)
    (hw1Sub : ∀ e, e ∈ w1 → e ∈ w.walk)
    (hf1Sub : ∀ fu, fu ∈ f1 → fu ∈ w.facts)
    (hSafeBlkA : SafeAllFuel p (.block fid hm.srcBlk psA s))
    (hReachBlkA : ReachesFrom p fid a0 s0 (.block fid hm.srcBlk psA s))
    (hStRel : (K.inv w).stRel fi fid a0 s0 b0 t0 s t)
    (hChkBlk : checkLockstepBlock K.data fa fb fi w callees hm bTgt blkA blkB w1 f1 = some (w2, f2)) :
    subcallsReqCore q (progReq q) (n + 1) (.block fid bTgt psB t) ∧
    ∀ oB : Out B,
      run_block q (n + 1) fid bTgt psB t = some oB →
      ∃ (M : Nat) (oA : Out A),
        run_fun p M fid a0 s0 = some oA ∧
        (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB := by
  have hRepr := K.repr_sound w
  let ctx : LockCtx A B := ⟨K.data, fa, fb, fi, w, callees⟩
  unfold checkLockstepBlock checkLockstepBlockWith at hChkBlk
  have ⟨hHdr, hWalkBody⟩ := ite_opt_eq_some hChkBlk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hHdr
  rcases hHdr with ⟨hNpEq, hIdNodes⟩
  have hWalk0 :
      ∃ regMask0 remKills0,
        walkLockstepInsts K.data.classifyPair K.data.litEq ctx hm.srcBlk bTgt blkA.term blkB.term
          0 blkA.body regMask0 remKills0 w1 f1 blkB.body = some (w2, f2) := by
    cases hReg : w.regions.get bTgt with
    | none =>
      rw [hReg] at hWalkBody; dsimp only at hWalkBody
      exact ⟨0, [], walkLockstepInstsFast_to_stateful hWalkBody⟩
    | some rf =>
      rw [hReg] at hWalkBody; dsimp only at hWalkBody
      cases hK : rf.storeKills with
      | nil =>
        rw [hK] at hWalkBody; dsimp only at hWalkBody
        exact ⟨rf.entryMask, [], walkLockstepInstsFast_to_stateful hWalkBody⟩
      | cons k ks =>
        rw [hK] at hWalkBody; dsimp only at hWalkBody
        exact ⟨rf.entryMask, k :: ks, hWalkBody⟩
  rcases hWalk0 with ⟨regMask0, remKills0, hWalk0⟩
  let np := blkA.params.length
  let capA := np + countBlockRes blkA.body
  let capB := np + countBlockRes blkB.body
  let dEnvA := Radix.depthFor (psA.length + countBlockRes blkA.body)
  let dEnvB := Radix.depthFor (psB.length + countBlockRes blkB.body)
  let envA0 := Radix.ofListDepth dEnvA psA
  let envB0 := Radix.ofListDepth dEnvB psB
  have hLenPsB_np : psB.length = np := by rw [hLenPsB, hNpEq]
  have hCapA_le : capA ≤ 16 ^ dEnvA := by
    have := Radix.le_pow_depthFor (psA.length + countBlockRes blkA.body)
    dsimp only [capA, np, dEnvA]; rw [← hLenPsA]; exact this
  have hCapB_le : capB ≤ 16 ^ dEnvB := by
    have := Radix.le_pow_depthFor (psB.length + countBlockRes blkB.body)
    dsimp only [capB, dEnvB]; rw [← hLenPsB_np]; exact this
  rcases isIdentityNodes_nth np 0 hm.paramNodes hIdNodes with ⟨_, _, hIdNth⟩
  have hInv0 : LockstepInv K w dEnvA dEnvB np capA capB 0 envA0 envB0 t :=
    { bdEnvA := Radix.boundedDepth_ofListDepthAux dEnvA psA 0 .empty (Radix.boundedDepth_empty _)
      bdEnvB := Radix.boundedDepth_ofListDepthAux dEnvB psB 0 .empty (Radix.boundedDepth_empty _)
      capA_le := hCapA_le
      capB_le := hCapB_le
      nr_leA := by dsimp only [capA]; omega
      nr_leB := by dsimp only [capB]; omega
      slotRel := by
        intro j hj
        have hjNp : j < np := by omega
        have hjB : j < blkB.params.length := by rw [hNpEq]; exact hjNp
        rcases hParamRel j hjB with ⟨k, vA, vB, hNthP, hNthA, hNthB, hRelV⟩
        have hkEq : k = j := by
          have hI := hIdNth j hjNp
          rw [hNthP] at hI; injection hI with hEq; simpa using hEq
        subst k
        refine ⟨vA, vB, ?_, ?_, hRelV⟩
        · show (Radix.ofListDepthAux dEnvA psA 0 .empty).get j = some vA
          rw [Radix.get_ofListDepthAux dEnvA psA 0 .empty (Radix.boundedDepth_empty _) (by have := hCapA_le; dsimp only [capA] at this; omega) j]
          have hIn : 0 ≤ j ∧ j < 0 + psA.length := ⟨Nat.zero_le j, by omega⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hIn h), Nat.sub_zero]; exact hNthA
        · show (Radix.ofListDepthAux dEnvB psB 0 .empty).get j = some vB
          rw [Radix.get_ofListDepthAux dEnvB psB 0 .empty (Radix.boundedDepth_empty _) (by have := hCapB_le; dsimp only [capB] at this; omega) j]
          have hIn : 0 ≤ j ∧ j < 0 + psB.length := ⟨Nat.zero_le j, by omega⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hIn h), Nat.sub_zero]; exact hNthB }
  rcases SafeAllFuel.step_block hGetFa hSafeBlkA with ⟨blkA', hGetBlkA', hBeqPsA, hSafeInstsA0⟩
  rw [hGetBlkA] at hGetBlkA'; injection hGetBlkA' with hEqBlkA; subst hEqBlkA
  have hReachInstsA0 := ReachesFrom.step_block hGetFa hGetBlkA hBeqPsA hReachBlkA
  have hdEnvAEq : Radix.depthFor (blkA.params.length + countBlockRes blkA.body) = dEnvA := by
    dsimp only [dEnvA]; rw [hLenPsA]
  rw [hLenPsA, hdEnvAEq] at hSafeInstsA0 hReachInstsA0
  have hBeqPsB : Nat.beq psB.length blkB.params.length = true := Nat.beq_eq.mpr hLenPsB
  simp only [subcallsReqCore_succ, subcallsStep, hGetFb, enterBlockSubcallsStep, hGetBlkB, hBeqPsB]
  suffices hInsts :
      ∀ (remB : List (Inst B × List B.Ty))
        (atIdx nr : Nat) (remA : List (Inst A × List A.Ty))
        (envA : Radix A.Val) (sCur : A.St) (envB : Radix B.Val) (tCur : B.St)
        (regMask : Nat) (remKills : List Nat)
        (remWalk : List WalkEntry) (remFacts : List FactUse)
        (wOut : List WalkEntry) (fOut : List FactUse),
        (∃ preB, blkB.body = preB ++ remB) →
        np + nr + countBlockRes remA ≤ capA →
        np + nr + countBlockRes remB ≤ capB →
        (∀ e, e ∈ remWalk → e ∈ w.walk) →
        (∀ fu, fu ∈ remFacts → fu ∈ w.facts) →
        SafeAllFuel p (.insts fid fa hm.srcBlk blkA atIdx np nr dEnvA envA remA sCur) →
        ReachesFrom p fid a0 s0 (.insts fid fa hm.srcBlk blkA atIdx np nr dEnvA envA remA sCur) →
        (K.inv w).stRel fi fid a0 s0 b0 t0 sCur tCur →
        LockstepInv K w dEnvA dEnvB np capA capB nr envA envB tCur →
        walkLockstepInsts K.data.classifyPair K.data.litEq ctx hm.srcBlk bTgt blkA.term blkB.term
          atIdx remA regMask remKills remWalk remFacts remB = some (wOut, fOut) →
        subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
          fid fb bTgt blkB atIdx psB.length nr dEnvB envB remB tCur ∧
        ∀ oB : Out B,
          run_insts q (n + 1) fid fb bTgt blkB atIdx psB.length nr dEnvB envB remB tCur = some oB →
          ∃ (M : Nat) (oA : Out A),
            run_fun p M fid a0 s0 = some oA ∧
            (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB by
    have hRes := hInsts blkB.body 0 0 blkA.body envA0 s envB0 t
      regMask0 remKills0 w1 f1 w2 f2 ⟨[], rfl⟩ (by dsimp only [capA]; omega) (by dsimp only [capB]; omega)
      hw1Sub hf1Sub hSafeInstsA0 hReachInstsA0 hStRel hInv0 hWalk0
    refine ⟨hRes.1, ?_⟩
    intro oB hRunBlkB
    simp only [run_block_succ, hGetFb, hGetBlkB, hBeqPsB] at hRunBlkB
    exact hRes.2 oB hRunBlkB
  intro remB
  induction remB with
  | nil =>
    intro atIdx nr remA envA sCur envB tCur regMask remKills remWalk remFacts wOut fOut
          _ _ _ _ _ hSafeA hReachA hStCur hInv hWalk
    rw [walkLockstepInsts_nil] at hWalk
    cases remA <;> cases remKills <;> dsimp only at hWalk
    all_goals try contradiction
    have hTermOk := (ite_opt_eq_some hWalk).1
    simp only [Bool.and_eq_true] at hTermOk
    exact sim_step_term_lockstep K fa fb fi w callees p q fid a0 s0 b0 t0 n hCalls ihBlock
      hm bTgt blkA blkB psB hLenPsB_np atIdx nr envA sCur envB tCur hSafeA hReachA hStCur hInv hTermOk.2
  | cons headB restB ih =>
    rcases headB with ⟨instB, resTysB⟩
    intro atIdx nr remA envA sCur envB tCur regMask remKills remWalk remFacts wOut fOut
          hSufB hCapRemA hCapRemB hwSub hfSub hSafeA hReachA hStCur hInv hWalk
    have hSufRestB : ∃ preB', blkB.body = preB' ++ restB := by
      rcases hSufB with ⟨preB, hEqB⟩
      exact ⟨preB ++ [(instB, resTysB)], by simp [hEqB]⟩
    rw [walkLockstepInsts_cons] at hWalk
    unfold walkLockstepStepStateful at hWalk
    cases remA with
    | nil => nomatch hWalk
    | cons headA restA =>
      rcases headA with ⟨instA, resTysA⟩
      dsimp only at hWalk
      cases instB with
      | Op oB argOpndsB =>
        dsimp only at hWalk
        cases instA with
        | Call _ _ | CallInd _ _ => nomatch hWalk
        | Op oA argOpndsA =>
          dsimp only at hWalk
          cases remWalk with
          | nil => nomatch hWalk
          | cons entry restWalk =>
            dsimp only at hWalk
            have hRestWalkSub : ∀ e, e ∈ restWalk → e ∈ w.walk :=
              fun e he => hwSub e (List.mem_cons_of_mem entry he)
            -- Helper closing any 1-result pure step once `hOpA`, `hOpB`, `hRelV`, `hWalkNext` are established.
            have closePureStep :
                ∀ (argValsA : List A.Val) (argValsB : List B.Val) (vA : A.Val) (vB : B.Val)
                  (remFacts' : List FactUse),
                  resTysA.length = 1 →
                  resTysB.length = 1 →
                  evalOpnds np nr envA argOpndsA = some argValsA →
                  evalOpnds np nr envB argOpndsB = some argValsB →
                  A.op oA argValsA sCur = .Next [vA] sCur →
                  B.op oB argValsB tCur = .Next [vB] tCur →
                  (K.inv w).valRel vA vB tCur →
                  (∀ fu, fu ∈ remFacts' → fu ∈ w.facts) →
                  (∀ (resA : List A.Val) (s' : A.St),
                    A.op oA argValsA sCur = .Next resA s' →
                    Nat.beq resA.length resTysA.length = true ∧
                    SafeAllFuel p (.insts fid fa hm.srcBlk blkA (atIdx + 1) np (nr + resA.length) dEnvA
                      (bindResults dEnvA (np + nr) resA envA) restA s')) →
                  walkLockstepInsts K.data.classifyPair K.data.litEq ctx hm.srcBlk bTgt blkA.term blkB.term
                    (atIdx + 1) restA regMask remKills restWalk remFacts' restB = some (wOut, fOut) →
                  subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
                    fid fb bTgt blkB atIdx psB.length nr dEnvB envB ((.Op oB argOpndsB, resTysB) :: restB) tCur ∧
                  ∀ oB_out : Out B,
                    run_insts q (n + 1) fid fb bTgt blkB atIdx psB.length nr dEnvB envB
                      ((.Op oB argOpndsB, resTysB) :: restB) tCur = some oB_out →
                    ∃ (M : Nat) (oA : Out A),
                      run_fun p M fid a0 s0 = some oA ∧
                      (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB_out := by
              intro argValsA argValsB vA vB remFacts' _ hLenTysB hEvA hEvB hOpA hOpB hRelV hfSub' hNextSafeA hWalkNext
              have hEvB' : evalOpnds psB.length nr envB argOpndsB = some argValsB := by rw [hLenPsB_np]; exact hEvB
              have ⟨hBeqResA, hSafeAfterA⟩ := hNextSafeA [vA] sCur hOpA
              have hReachAfterA := ReachesFrom.step_op hEvA hOpA hBeqResA hReachA
              have hBeqResB : Nat.beq [vB].length resTysB.length = true := by simp [hLenTysB]
              have hFitA : np + nr + [vA].length ≤ capA := by
                simp only [countBlockRes] at hCapRemA; simp only [List.length_cons, List.length_nil]; omega
              have hFitB : np + nr + [vB].length ≤ capB := by
                simp only [countBlockRes] at hCapRemB; simp only [List.length_cons, List.length_nil]; omega
              have hInv' := hInv.bindSync (resA := [vA]) (resB := [vB]) rfl hFitA hFitB ⟨hRelV, trivial⟩ (fun _ _ h => h)
              have hEnvBEq : bindResults dEnvB (psB.length + nr) [vB] envB = bindResults dEnvB (np + nr) [vB] envB := by
                rw [hLenPsB_np]
              have hCapRemA' : np + (nr + 1) + countBlockRes restA ≤ capA := by simp only [countBlockRes] at hCapRemA; omega
              have hCapRemB' : np + (nr + 1) + countBlockRes restB ≤ capB := by simp only [countBlockRes] at hCapRemB; omega
              have ⟨hSubRest, hRunRest⟩ := ih (atIdx + 1) (nr + 1) restA
                (bindResults dEnvA (np + nr) [vA] envA) sCur
                (bindResults dEnvB (psB.length + nr) [vB] envB) tCur
                regMask remKills restWalk remFacts' wOut fOut
                hSufRestB hCapRemA' hCapRemB' hRestWalkSub hfSub'
                hSafeAfterA hReachAfterA hStCur (by rw [hEnvBEq]; exact hInv') hWalkNext
              refine ⟨by simp [subcallsInstsStep, hEvB', hOpB, hLenTysB]; exact hSubRest, ?_⟩
              intro oB_out hRunB
              simp only [run_insts_cons_op, hEvB', hOpB, hBeqResB] at hRunB
              exact hRunRest oB_out hRunB
            -- Helper discharging `checkLockstepNoTrap` via `sitesIndexOk`.
            have stepMayTrap :
                ∀ {rf' : List FactUse} {argValsA : List A.Val},
                  K.opKindA oA = .pureMayTrap →
                  resTysA.length = 1 →
                  evalOpnds np nr envA argOpndsA = some argValsA →
                  A.op oA argValsA sCur ≠ .Stuck →
                  (∀ (resA : List A.Val) (s' : A.St),
                    A.op oA argValsA sCur = .Next resA s' →
                    Nat.beq resA.length resTysA.length = true ∧
                    SafeAllFuel p (.insts fid fa hm.srcBlk blkA (atIdx + 1) np (nr + resA.length) dEnvA
                      (bindResults dEnvA (np + nr) resA envA) restA s')) →
                  checkLockstepNoTrap fa hm.srcBlk bTgt atIdx remFacts = some rf' →
                  ∃ vA : A.Val, A.op oA argValsA sCur = .Next [vA] sCur ∧ (∀ fu, fu ∈ rf' → fu ∈ w.facts) := by
              intro rf' argValsA hKind hLenTysA hEvA hNotStuckA hNextSafeA hNT
              unfold checkLockstepNoTrap at hNT
              cases remFacts with
              | nil => nomatch hNT
              | cons fu restF =>
                dsimp only at hNT
                cases h1 : Nat.beq fu.srcPt.blk hm.srcBlk with | false => rw [h1] at hNT; nomatch hNT | true =>
                rw [h1] at hNT; dsimp only at hNT
                cases h2 : Nat.beq fu.srcPt.«at» atIdx with | false => rw [h2] at hNT; nomatch hNT | true =>
                rw [h2] at hNT; dsimp only at hNT
                cases h3 : Nat.beq fu.tgtPt.blk bTgt with | false => rw [h3] at hNT; nomatch hNT | true =>
                rw [h3] at hNT; dsimp only at hNT
                rw [simGetNatFast_eq] at hNT
                cases hGetS : fa.sites.getNat fu.site with
                | none => rw [hGetS] at hNT; nomatch hNT
                | some pt =>
                  rw [hGetS] at hNT; dsimp only at hNT
                  cases h4 : Nat.beq pt.blk hm.srcBlk with | false => rw [h4] at hNT; nomatch hNT | true =>
                  rw [h4] at hNT; dsimp only at hNT
                  cases h5 : Nat.beq pt.«at» atIdx with | false => rw [h5] at hNT; nomatch hNT | true =>
                  rw [h5] at hNT
                  injection hNT with hRfEq; subst hRfEq
                  have hPtEq : pt = { blk := hm.srcBlk, «at» := atIdx } := by
                    cases pt with | mk pb pa =>
                    simp only [Nat.beq_eq] at h4 h5
                    rw [h4, h5]
                  subst hPtEq
                  have hFind : findSite fa.sites { blk := hm.srcBlk, «at» := atIdx } = some fu.site :=
                    findSite_of_sitesIndexOk_getNat hSrcIdx hGetS
                  have hFuHold : no_trap p { «fun» := fid, site := fu.site } := hCites.1 fu (hfSub fu (.head _))
                  have ⟨_, hStEq, hNoEx⟩ := hRepr.pure_src_step oA argValsA sCur (Or.inr hKind) hNotStuckA
                  cases hOpA : A.op oA argValsA sCur with
                  | Stuck => exact absurd hOpA hNotStuckA
                  | Exhausted => exact absurd hOpA hNoEx
                  | Trap k => exact absurd hOpA (ReachesFrom.no_trap_at_op hSafe0 hReachA hEvA hFind hFuHold)
                  | Next resA s' =>
                    have hs' := hStEq resA s' hOpA; subst s'
                    have hLenRes := (hNextSafeA resA sCur hOpA).1
                    have hLen1 : resA.length = 1 := by have := Nat.eq_of_beq_eq_true hLenRes; omega
                    cases resA with | nil => nomatch hLen1 | cons vA tl => cases tl with
                    | cons _ _ => nomatch hLen1
                    | nil => exact ⟨vA, rfl, fun fx hfx => hfSub fx (List.mem_cons_of_mem fu hfx)⟩
            cases hROpt : entry.rule with
            | none =>
              rw [hROpt] at hWalk; dsimp only at hWalk
              have hClsSnd := K.proof.classifyPair_sound oA oB
              cases hCls : K.data.classifyPair oA oB with
              | bad => rw [hCls] at hWalk; nomatch hWalk
              | pureTotal =>
                rw [hCls] at hWalk hClsSnd; dsimp only at hWalk hClsSnd
                rcases hClsSnd.1 rfl with ⟨_, hKind, hPurePair⟩
                have ⟨hArgsM, hWalk1⟩ := ite_opt_eq_some hWalk
                cases resTysA with
                | nil => nomatch hWalk1
                | cons _ tlA =>
                  cases tlA with
                  | cons _ _ => nomatch hWalk1
                  | nil =>
                    cases resTysB with
                    | nil => nomatch hWalk1
                    | cons _ tlB =>
                      cases tlB with
                      | cons _ _ => nomatch hWalk1
                      | nil =>
                        rcases SafeAllFuel.step_op hSafeA with ⟨argValsA, hEvA, hNotStuckA, _, hNextSafeA⟩
                        have ⟨hNoTrap, hStEq, hNoEx⟩ := hRepr.pure_src_step oA argValsA sCur (Or.inl hKind) hNotStuckA
                        cases hOpA : A.op oA argValsA sCur with
                        | Stuck => exact absurd hOpA hNotStuckA
                        | Exhausted => exact absurd hOpA hNoEx
                        | Trap k => exact absurd hOpA (hNoTrap hKind k)
                        | Next resA s' =>
                          have hs' := hStEq resA s' hOpA; subst s'
                          have hLenRes := (hNextSafeA resA sCur hOpA).1
                          have hLen1 : resA.length = 1 := by have := Nat.eq_of_beq_eq_true hLenRes; omega
                          cases resA with | nil => nomatch hLen1 | cons vA tl => cases tl with
                          | cons _ _ => nomatch hLen1
                          | nil =>
                            rcases opndsMatchLockstep_sound hRepr hInv hEvA hArgsM with ⟨argValsB, hEvB, hArgsRel⟩
                            rcases hRepr.pure_pair_sound oA oB argValsA argValsB vA sCur tCur hPurePair hArgsRel hOpA with
                              ⟨vB, hOpB, hRelV⟩
                            exact closePureStep argValsA argValsB vA vB remFacts rfl rfl
                              hEvA hEvB hOpA hOpB hRelV hfSub hNextSafeA hWalk1
              | pureMayTrap =>
                rw [hCls] at hWalk hClsSnd; dsimp only at hWalk hClsSnd
                rcases hClsSnd.2.1 rfl with ⟨_, hKind, hPurePair⟩
                cases hNT : checkLockstepNoTrap fa hm.srcBlk bTgt atIdx remFacts with
                | none => rw [hNT] at hWalk; nomatch hWalk
                | some rf' =>
                  rw [hNT] at hWalk; dsimp only at hWalk
                  have ⟨hArgsM, hWalk1⟩ := ite_opt_eq_some hWalk
                  cases resTysA with
                  | nil => nomatch hWalk1
                  | cons _ tlA =>
                    cases tlA with
                    | cons _ _ => nomatch hWalk1
                    | nil =>
                      cases resTysB with
                      | nil => nomatch hWalk1
                      | cons _ tlB =>
                        cases tlB with
                        | cons _ _ => nomatch hWalk1
                        | nil =>
                          rcases SafeAllFuel.step_op hSafeA with ⟨argValsA, hEvA, hNotStuckA, _, hNextSafeA⟩
                          rcases stepMayTrap hKind rfl hEvA hNotStuckA hNextSafeA hNT with ⟨vA, hOpA, hfSub'⟩
                          rcases opndsMatchLockstep_sound hRepr hInv hEvA hArgsM with ⟨argValsB, hEvB, hArgsRel⟩
                          rcases hRepr.pure_pair_sound oA oB argValsA argValsB vA sCur tCur hPurePair hArgsRel hOpA with
                            ⟨vB, hOpB, hRelV⟩
                          exact closePureStep argValsA argValsB vA vB rf' rfl rfl
                            hEvA hEvB hOpA hOpB hRelV hfSub' hNextSafeA hWalk1
              | sync =>
                rw [hCls] at hWalk hClsSnd; dsimp only at hWalk hClsSnd
                have hChkSync : K.checkSyncOpPair oA oB = true := (hClsSnd.2.2 rfl).2
                cases hSy : checkLockstepSyncCold K.data K.litEq fa fb w hm.srcBlk bTgt atIdx oB argOpndsA argOpndsB resTysA resTysB entry regMask remKills with
                | none => rw [hSy] at hWalk; nomatch hWalk
                | some rp =>
                  rcases rp with ⟨regMask', remKills'⟩
                  rw [hSy] at hWalk; dsimp only at hWalk
                  unfold checkLockstepSyncCold at hSy
                  have ⟨hSyncHdr, _⟩ := ite_opt_eq_some hSy
                  simp only [Bool.and_eq_true, Nat.beq_eq] at hSyncHdr
                  rcases hSyncHdr with ⟨⟨⟨_, hLenTysEq⟩, hSitesBeq⟩, hArgsM⟩
                  rw [lookupSiteFast_eq_findSite hSrcIdx, lookupSiteFast_eq_findSite hTgtIdx] at hSitesBeq
                  have hSitesEq := optNat_eq_of_beq hSitesBeq
                  rcases SafeAllFuel.step_op hSafeA with ⟨argValsA, hEvA, hNotStuckA, hTrapSiteA, hNextSafeA⟩
                  rcases opndsMatchLockstep_sound hRepr hInv hEvA hArgsM with ⟨argValsB, hEvB, hArgsRel⟩
                  have hEvB' : evalOpnds psB.length nr envB argOpndsB = some argValsB := by rw [hLenPsB_np]; exact hEvB
                  rcases hRepr.sync_pair_sound fi fid a0 s0 b0 t0 oA oB argValsA argValsB sCur tCur
                      hChkSync hStCur hArgsRel hNotStuckA with
                    ⟨resA, s', resB, t', hStepA, hStepB, hResLenEq, hSt', hResRel, hValMono⟩ |
                    ⟨kind, hTrapA, hTrapB⟩ | ⟨hExA, hExB⟩
                  · have ⟨hBeqResA, hSafeAfterA⟩ := hNextSafeA resA s' hStepA
                    have hLenResA : resA.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                    have hLenResB : resB.length = resTysB.length := by omega
                    have hBeqResB : Nat.beq resB.length resTysB.length = true := Nat.beq_eq.mpr hLenResB
                    have hReachAfterA := ReachesFrom.step_op hEvA hStepA hBeqResA hReachA
                    have hFitA : np + nr + resA.length ≤ capA := by simp only [countBlockRes] at hCapRemA; omega
                    have hFitB : np + nr + resB.length ≤ capB := by simp only [countBlockRes] at hCapRemB; omega
                    have hInv' := hInv.bindSync hResLenEq hFitA hFitB hResRel hValMono
                    have hEnvBEq : bindResults dEnvB (psB.length + nr) resB envB = bindResults dEnvB (np + nr) resB envB := by
                      rw [hLenPsB_np]
                    have hSafeAfterA' : SafeAllFuel p (.insts fid fa hm.srcBlk blkA (atIdx + 1) np (nr + resB.length) dEnvA
                        (bindResults dEnvA (np + nr) resA envA) restA s') := by rw [← hResLenEq]; exact hSafeAfterA
                    have hReachAfterA' : ReachesFrom p fid a0 s0 (.insts fid fa hm.srcBlk blkA (atIdx + 1) np (nr + resB.length) dEnvA
                        (bindResults dEnvA (np + nr) resA envA) restA s') := by rw [← hResLenEq]; exact hReachAfterA
                    have hCapRemA' : np + (nr + resB.length) + countBlockRes restA ≤ capA := by simp only [countBlockRes] at hCapRemA; omega
                    have hCapRemB' : np + (nr + resB.length) + countBlockRes restB ≤ capB := by simp only [countBlockRes] at hCapRemB; omega
                    have ⟨hSubRest, hRunRest⟩ := ih (atIdx + 1) (nr + resB.length) restA
                      (bindResults dEnvA (np + nr) resA envA) s'
                      (bindResults dEnvB (psB.length + nr) resB envB) t'
                      regMask' remKills' restWalk remFacts wOut fOut
                      hSufRestB hCapRemA' hCapRemB' hRestWalkSub hfSub
                      hSafeAfterA' hReachAfterA' hSt' (by rw [hEnvBEq]; exact hInv') hWalk
                    refine ⟨by simp [subcallsInstsStep, hEvB', hStepB, hBeqResB, hSubRest], ?_⟩
                    intro oB_out hRunB
                    simp only [run_insts_cons_op, hEvB', hStepB, hBeqResB] at hRunB
                    exact hRunRest oB_out hRunB
                  · rcases hTrapSiteA kind hTrapA with ⟨sid, hSiteA⟩
                    have hSiteB : findSite fb.sites { blk := bTgt, «at» := atIdx } = some sid := by rw [← hSitesEq]; exact hSiteA
                    refine ⟨by simp [subcallsInstsStep, hEvB', hTrapB], ?_⟩
                    intro oB_out hRunB
                    simp only [run_insts_cons_op, hEvB', hTrapB, hSiteB] at hRunB
                    injection hRunB with hOutEq; subst hOutEq
                    have hCurA : run_insts p 1 fid fa hm.srcBlk blkA atIdx np nr dEnvA envA
                        ((.Op oA argOpndsA, resTysA) :: restA) sCur =
                        some (.Trapped { kind := kind, «fun» := fid, site := sid }) := by
                      simp only [run_insts_cons_op, hEvA, hTrapA, hSiteA]
                    rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                    exact ⟨M, _, hRunM, rfl⟩
                  · refine ⟨by simp [subcallsInstsStep, hEvB', hExB], ?_⟩
                    intro oB_out hRunB
                    simp only [run_insts_cons_op, hEvB', hExB] at hRunB
                    injection hRunB with hOutEq; subst hOutEq
                    have hCurA : run_insts p 1 fid fa hm.srcBlk blkA atIdx np nr dEnvA envA
                        ((.Op oA argOpndsA, resTysA) :: restA) sCur = some .Exhausted := by
                      simp only [run_insts_cons_op, hEvA, hExA]
                    rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                    exact ⟨M, .Exhausted, hRunM, trivial⟩
            | some r =>
              rw [hROpt] at hWalk; dsimp only at hWalk
              cases hROp : checkLockstepRuleOpCold K.data fa hm.srcBlk bTgt atIdx oA argOpndsA oB argOpndsB resTysA resTysB r remFacts with
              | none => rw [hROp] at hWalk; nomatch hWalk
              | some rf' =>
                rw [hROp] at hWalk; dsimp only at hWalk
                unfold checkLockstepRuleOpCold at hROp
                have hSings : (K.data.isPureB oB && isSingletonList resTysA && isSingletonList resTysB) = true := by
                  cases h : (K.data.isPureB oB && isSingletonList resTysA && isSingletonList resTysB) with
                  | true => rfl
                  | false => rw [h] at hROp; nomatch hROp
                rw [hSings] at hROp; dsimp only at hROp
                simp only [Bool.and_eq_true] at hSings
                rcases hSings with ⟨⟨_, hSingA⟩, hSingB⟩
                have hLenTysA : resTysA.length = 1 := by
                  cases resTysA with | nil => nomatch hSingA | cons _ tl => cases tl with | nil => rfl | cons _ _ => nomatch hSingA
                have hLenTysB : resTysB.length = 1 := by
                  cases resTysB with | nil => nomatch hSingB | cons _ tl => cases tl with | nil => rfl | cons _ _ => nomatch hSingB
                rcases SafeAllFuel.step_op hSafeA with ⟨argValsA, hEvA, hNotStuckA, _, hNextSafeA⟩
                have hEntryMem : entry ∈ w.walk := hwSub entry (.head _)
                have hRuleMem : r ∈ (simCites w).rules := mem_collectWalkRules hEntryMem hROpt
                have hSrcRule :
                    ∃ vA : A.Val,
                      A.op oA argValsA sCur = .Next [vA] sCur ∧
                      (∀ fu, fu ∈ rf' → fu ∈ w.facts) ∧
                      checkLockstepRule K.data oA argOpndsA oB argOpndsB r = true := by
                  cases hKind : K.data.opKindA oA with
                  | sync => rw [hKind] at hROp; nomatch hROp
                  | pureTotal =>
                    rw [hKind] at hROp; dsimp only at hROp
                    cases hRuleChk : checkLockstepRule K.data oA argOpndsA oB argOpndsB r with
                    | false => rw [hRuleChk] at hROp; nomatch hROp
                    | true =>
                    rw [hRuleChk] at hROp
                    injection hROp with hRfEq; subst hRfEq
                    have ⟨hNoTrap, hStEq, hNoEx⟩ := hRepr.pure_src_step oA argValsA sCur (Or.inl hKind) hNotStuckA
                    cases hOpA : A.op oA argValsA sCur with
                    | Stuck => exact absurd hOpA hNotStuckA
                    | Exhausted => exact absurd hOpA hNoEx
                    | Trap k => exact absurd hOpA (hNoTrap hKind k)
                    | Next resA s' =>
                      have hs' := hStEq resA s' hOpA; subst s'
                      have hLenRes := (hNextSafeA resA sCur hOpA).1
                      have hLen1 : resA.length = 1 := by have := Nat.eq_of_beq_eq_true hLenRes; omega
                      cases resA with | nil => nomatch hLen1 | cons vA tl => cases tl with
                      | cons _ _ => nomatch hLen1
                      | nil => exact ⟨vA, rfl, hfSub, rfl⟩
                  | pureMayTrap =>
                    rw [hKind] at hROp; dsimp only at hROp
                    cases hNT : checkLockstepNoTrap fa hm.srcBlk bTgt atIdx remFacts with
                    | none => rw [hNT] at hROp; nomatch hROp
                    | some rf0 =>
                      rw [hNT] at hROp; dsimp only at hROp
                      cases hRuleChk : checkLockstepRule K.data oA argOpndsA oB argOpndsB r with
                      | false => rw [hRuleChk] at hROp; nomatch hROp
                      | true =>
                      rw [hRuleChk] at hROp
                      injection hROp with hRfEq; subst hRfEq
                      rcases stepMayTrap hKind hLenTysA hEvA hNotStuckA hNextSafeA hNT with ⟨vA, hOpA, hfSub'⟩
                      exact ⟨vA, hOpA, hfSub', rfl⟩
                rcases hSrcRule with ⟨vA, hOpA, hfSub', hRuleChk⟩
                rcases checkLockstepRule_sound hRepr hInv hEvA hOpA (hCites.2 r hRuleMem) hRuleChk with
                  ⟨argValsB, vB, hEvB, hOpB, hRelV⟩
                exact closePureStep argValsA argValsB vA vB rf' hLenTysA hLenTysB
                  hEvA hEvB hOpA hOpB hRelV hfSub' hNextSafeA hWalk
      | Call calleeB argOpndsB =>
        dsimp only at hWalk
        cases instA with
        | Op _ _ | CallInd _ _ => nomatch hWalk
        | Call calleeA argOpndsA =>
          dsimp only at hWalk
          have ⟨hCallChk, hWalkNext⟩ := ite_opt_eq_some hWalk
          unfold checkLockstepCallCold at hCallChk
          simp only [Bool.and_eq_true, Nat.beq_eq] at hCallChk
          rcases hCallChk with ⟨⟨⟨hCalleeBeq, hLenTysEq⟩, hArgsM⟩, hCalleeOk⟩
          have hCEq := Callee.eq_of_beq hCalleeBeq; subst hCEq
          cases calleeA with
            | Direct g =>
              dsimp only at hCalleeOk
              cases hGi : callees.get g with
              | none => rw [hGi] at hCalleeOk; nomatch hCalleeOk
              | some gi =>
                rw [hGi] at hCalleeOk; simp only [Bool.and_eq_true, Nat.beq_eq] at hCalleeOk
                rcases SafeAllFuel.step_call_direct hSafeA with ⟨argValsA, hEvA, hSafeG, hContSafe⟩
                rcases opndsMatchLockstep_sound hRepr hInv hEvA hArgsM with ⟨argValsB, hEvB, hArgsRel⟩
                have hEvB' : evalOpnds psB.length nr envB argOpndsB = some argValsB := by rw [hLenPsB_np]; exact hEvB
                rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p g argValsA sCur).mp hSafeG) with
                  ⟨ga, hGetGa, hBeqArGa, hFunReqGa, _⟩
                rcases hCalls g gi hGi with ⟨hMatchGaAll, hMatchGbAll, hRefG⟩
                have hMatchGa := hMatchGaAll ga hGetGa
                have hLenVA_ga : argValsA.length = ga.arity := Nat.eq_of_beq_eq_true hBeqArGa
                have hLenVB_ga : argValsB.length = ga.arity := by rw [← hArgsRel.length_eq]; exact hLenVA_ga
                have hInitG := (K.inv w).call_init_sound fi gi fid g ga a0 s0 b0 t0 argValsA sCur argValsB tCur
                  hMatchGa hFunReqGa hLenVA_ga hLenVB_ga hStCur hArgsRel
                have hProgReqQ : progReq q g argValsB tCur := by
                  unfold progReq
                  cases hGb : q.funs.get g with
                  | none => trivial
                  | some gb =>
                    rcases hInitG with ⟨absArgs, tr, _, _, _, hEntryB⟩
                    exact bB.entry_implies_req gb gi g argValsB tCur absArgs tr (hMatchGbAll gb hGb) hEntryB
                have ⟨hSubG, hOutG⟩ := hRefG n (Nat.lt_succ_self n) argValsA sCur argValsB tCur hInitG hSafeG
                have stepAfterRet :
                    ∀ resB t',
                      run_fun q n g argValsB tCur = some (.Ret resB t') →
                      Nat.beq resB.length resTysB.length = true ∧
                      subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
                        fid fb bTgt blkB (atIdx + 1) psB.length (nr + resB.length) dEnvB
                        (bindResults dEnvB (psB.length + nr) resB envB) restB t' ∧
                      ∀ oB_out : Out B,
                        run_insts q (n + 1) fid fb bTgt blkB (atIdx + 1) psB.length (nr + resB.length) dEnvB
                          (bindResults dEnvB (psB.length + nr) resB envB) restB t' = some oB_out →
                        ∃ (M : Nat) (oA_out : Out A),
                          run_fun p M fid a0 s0 = some oA_out ∧
                          (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA_out oB_out := by
                  intro resB t' hRunGB
                  rcases hOutG n (Nat.le_refl n) (.Ret resB t') hRunGB with ⟨mG, oA_g, hRunGA, hRelOutG⟩
                  cases oA_g with
                  | Stuck | Trapped _ | Exhausted => exact False.elim hRelOutG
                  | Ret resA s' =>
                    rcases (K.inv w).call_ret_sound fi gi fid g a0 s0 b0 t0 argValsA sCur argValsB tCur
                        resA s' resB t' hStCur hRelOutG with ⟨hSt', hResRel, hValMono⟩
                    have ⟨hBeqResA, hSafeAfterA⟩ := hContSafe mG resA s' hRunGA
                    have hLenResA : resA.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                    have hResLenEq : resA.length = resB.length := hResRel.length_eq
                    have hLenResB : resB.length = resTysB.length := by omega
                    have hBeqResB : Nat.beq resB.length resTysB.length = true := Nat.beq_eq.mpr hLenResB
                    have hReachAfterA := ReachesFrom.step_call_direct hEvA hRunGA hBeqResA hReachA
                    have hFitA : np + nr + resA.length ≤ capA := by simp only [countBlockRes] at hCapRemA; omega
                    have hFitB : np + nr + resB.length ≤ capB := by simp only [countBlockRes] at hCapRemB; omega
                    have hInv' := hInv.bindSync hResLenEq hFitA hFitB hResRel hValMono
                    have hEnvBEq : bindResults dEnvB (psB.length + nr) resB envB = bindResults dEnvB (np + nr) resB envB := by
                      rw [hLenPsB_np]
                    have hSafeAfterA' : SafeAllFuel p (.insts fid fa hm.srcBlk blkA (atIdx + 1) np (nr + resB.length) dEnvA
                        (bindResults dEnvA (np + nr) resA envA) restA s') := by rw [← hResLenEq]; exact hSafeAfterA
                    have hReachAfterA' : ReachesFrom p fid a0 s0 (.insts fid fa hm.srcBlk blkA (atIdx + 1) np (nr + resB.length) dEnvA
                        (bindResults dEnvA (np + nr) resA envA) restA s') := by rw [← hResLenEq]; exact hReachAfterA
                    have hCapRemA' : np + (nr + resB.length) + countBlockRes restA ≤ capA := by simp only [countBlockRes] at hCapRemA; omega
                    have hCapRemB' : np + (nr + resB.length) + countBlockRes restB ≤ capB := by simp only [countBlockRes] at hCapRemB; omega
                    have ⟨hSubRest, hRunRest⟩ := ih (atIdx + 1) (nr + resB.length) restA
                      (bindResults dEnvA (np + nr) resA envA) s'
                      (bindResults dEnvB (psB.length + nr) resB envB) t'
                      regMask remKills remWalk remFacts wOut fOut
                      hSufRestB hCapRemA' hCapRemB' hwSub hfSub
                      hSafeAfterA' hReachAfterA' hSt' (by rw [hEnvBEq]; exact hInv') hWalkNext
                    exact ⟨hBeqResB, hSubRest, hRunRest⟩
                refine ⟨?_, ?_⟩
                · simp only [subcallsInstsStep, hEvB']
                  refine ⟨hProgReqQ, hSubG hProgReqQ, ?_⟩
                  cases hCallOut : runCore q n (.fun_ g argValsB tCur) with
                  | none => trivial
                  | some cOut =>
                    cases cOut with
                    | Ret resB t' =>
                      have ⟨hBeqResB, hSubRest, _⟩ := stepAfterRet resB t' hCallOut
                      dsimp only; rw [hBeqResB]; exact hSubRest
                    | _ => trivial
                · intro oB_out hRunB
                  simp only [run_insts_cons_call_direct, hEvB'] at hRunB
                  cases hCallOut : run_fun q n g argValsB tCur with
                  | none => rw [hCallOut] at hRunB; nomatch hRunB
                  | some cOut =>
                    rw [hCallOut] at hRunB
                    cases cOut with
                    | Ret resB t' =>
                      have ⟨hBeqResB, _, hRunRest⟩ := stepAfterRet resB t' hCallOut
                      dsimp only at hRunB; rw [hBeqResB] at hRunB; exact hRunRest oB_out hRunB
                    | Trapped code =>
                      injection hRunB with hOutEq; subst hOutEq
                      rcases hOutG n (Nat.le_refl n) (.Trapped code) hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                      cases oA_g <;> try exact False.elim hRelG
                      next codeA =>
                      have hcEq : codeA = code := hRelG; subst hcEq
                      have hCurA : run_insts p (mG + 1) fid fa hm.srcBlk blkA atIdx np nr dEnvA envA
                          ((.Call (.Direct g) argOpndsA, resTysA) :: restA) sCur = some (.Trapped codeA) := by
                        simp only [run_insts_cons_call_direct, hEvA, hRunGA]
                      rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                      exact ⟨M, .Trapped codeA, hRunM, rfl⟩
                    | Exhausted =>
                      injection hRunB with hOutEq; subst hOutEq
                      rcases hOutG n (Nat.le_refl n) .Exhausted hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                      have hoAEx : oA_g = .Exhausted := by
                        cases oA_g with
                        | Exhausted => rfl
                        | Stuck | Ret _ _ | Trapped _ =>
                          dsimp [iface_rel] at hRelG; rw [hNoExB] at hRelG; exact False.elim (by cases hRelG.2)
                      subst hoAEx
                      have hCurA : run_insts p (mG + 1) fid fa hm.srcBlk blkA atIdx np nr dEnvA envA
                          ((.Call (.Direct g) argOpndsA, resTysA) :: restA) sCur = some .Exhausted := by
                        simp only [run_insts_cons_call_direct, hEvA, hRunGA]
                      rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                      exact ⟨M, .Exhausted, hRunM, trivial⟩
                    | Stuck =>
                      injection hRunB with hOutEq; subst hOutEq
                      rcases hOutG n (Nat.le_refl n) .Stuck hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                      have hoASt := iface_rel_out_stuck_reflect gi g argValsA sCur argValsB tCur oA_g hRelG
                      subst hoASt
                      exact False.elim (safe_req_not_stuck hSafeG mG hRunGA)
            | Extern eid =>
              dsimp only at hCalleeOk
              rw [lookupSiteFast_eq_findSite hSrcIdx, lookupSiteFast_eq_findSite hTgtIdx] at hCalleeOk
              have hSitesEq := optNat_eq_of_beq hCalleeOk
              have hSafe0Step := hSafeA 0
              simp only [safeReqCore_succ, safeStep, safeInstsStep] at hSafe0Step
              cases hEvA : evalOpnds np nr envA argOpndsA with
              | none => rw [hEvA] at hSafe0Step; exact False.elim hSafe0Step
              | some argValsA =>
                rw [hEvA] at hSafe0Step
                rcases opndsMatchLockstep_sound hRepr hInv hEvA hArgsM with ⟨argValsB, hEvB, hArgsRel⟩
                have hEvB' : evalOpnds psB.length nr envB argOpndsB = some argValsB := by rw [hLenPsB_np]; exact hEvB
                cases hExtA : p.externs.get eid with
                | none => rw [hExtA] at hSafe0Step; exact False.elim hSafe0Step
                | some sig =>
                  rw [hExtA] at hSafe0Step
                  rcases hSafe0Step with ⟨hArA, hExtStep0⟩
                  have hExtB : q.externs.get eid = some sig := by rw [← hExtEq]; exact hExtA
                  have hArB : Nat.beq argValsB.length sig.arity = true := by rw [← hArgsRel.length_eq]; exact hArA
                  have hNotStuckExt : A.extCall eid argValsA sCur ≠ .Stuck := by
                    intro hSt; rw [hSt] at hExtStep0; exact hExtStep0
                  rcases (K.inv w).extCall_sound fi fid eid a0 s0 b0 t0 argValsA sCur argValsB tCur
                      hNotStuckExt hStCur hArgsRel with
                    ⟨resA, s', resB, t', hStepA, hStepB, hResLenEq, hSt', hResRel, hValMono⟩ |
                    ⟨kind, hTrapA, hTrapB⟩ | ⟨hExA, hExB⟩
                  · rw [hStepA] at hExtStep0
                    have hBeqResA : Nat.beq resA.length resTysA.length = true := hExtStep0.1
                    have hLenResA : resA.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                    have hLenResB : resB.length = resTysB.length := by omega
                    have hBeqResB : Nat.beq resB.length resTysB.length = true := Nat.beq_eq.mpr hLenResB
                    have hSafeAfterA : SafeAllFuel p (.insts fid fa hm.srcBlk blkA (atIdx + 1) np
                        (nr + resA.length) dEnvA (bindResults dEnvA (np + nr) resA envA) restA s') := by
                      intro m; have hmS := hSafeA m
                      simp only [safeReqCore_succ, safeStep, safeInstsStep, hEvA, hExtA, hArA, hStepA] at hmS
                      exact hmS.2.2
                    have hReachAfterA := ReachesFrom.step_call_extern hEvA hExtA hArA hStepA hBeqResA hReachA
                    have hFitA : np + nr + resA.length ≤ capA := by simp only [countBlockRes] at hCapRemA; omega
                    have hFitB : np + nr + resB.length ≤ capB := by simp only [countBlockRes] at hCapRemB; omega
                    have hInv' := hInv.bindSync hResLenEq hFitA hFitB hResRel hValMono
                    have hEnvBEq : bindResults dEnvB (psB.length + nr) resB envB = bindResults dEnvB (np + nr) resB envB := by
                      rw [hLenPsB_np]
                    have hSafeAfterA' : SafeAllFuel p (.insts fid fa hm.srcBlk blkA (atIdx + 1) np (nr + resB.length) dEnvA
                        (bindResults dEnvA (np + nr) resA envA) restA s') := by rw [← hResLenEq]; exact hSafeAfterA
                    have hReachAfterA' : ReachesFrom p fid a0 s0 (.insts fid fa hm.srcBlk blkA (atIdx + 1) np (nr + resB.length) dEnvA
                        (bindResults dEnvA (np + nr) resA envA) restA s') := by rw [← hResLenEq]; exact hReachAfterA
                    have hCapRemA' : np + (nr + resB.length) + countBlockRes restA ≤ capA := by simp only [countBlockRes] at hCapRemA; omega
                    have hCapRemB' : np + (nr + resB.length) + countBlockRes restB ≤ capB := by simp only [countBlockRes] at hCapRemB; omega
                    have ⟨hSubRest, hRunRest⟩ := ih (atIdx + 1) (nr + resB.length) restA
                      (bindResults dEnvA (np + nr) resA envA) s'
                      (bindResults dEnvB (psB.length + nr) resB envB) t'
                      regMask remKills remWalk remFacts wOut fOut
                      hSufRestB hCapRemA' hCapRemB' hwSub hfSub
                      hSafeAfterA' hReachAfterA' hSt' (by rw [hEnvBEq]; exact hInv') hWalkNext
                    refine ⟨by simp [subcallsInstsStep, hEvB', hExtB, hArB, hStepB, hBeqResB, hSubRest], ?_⟩
                    intro oB_out hRunB
                    simp only [run_insts_cons_call_extern, hEvB', hExtB, hArB, hStepB, hBeqResB] at hRunB
                    exact hRunRest oB_out hRunB
                  · rw [hTrapA] at hExtStep0
                    cases hSiteA : findSite fa.sites { blk := hm.srcBlk, «at» := atIdx } with
                    | none => rw [hSiteA] at hExtStep0; exact False.elim hExtStep0
                    | some sid =>
                      have hSiteB : findSite fb.sites { blk := bTgt, «at» := atIdx } = some sid := by rw [← hSitesEq]; exact hSiteA
                      refine ⟨by simp [subcallsInstsStep, hEvB', hExtB, hArB, hTrapB], ?_⟩
                      intro oB_out hRunB
                      simp only [run_insts_cons_call_extern, hEvB', hExtB, hArB, hTrapB, hSiteB] at hRunB
                      injection hRunB with hOutEq; subst hOutEq
                      have hCurA : run_insts p 1 fid fa hm.srcBlk blkA atIdx np nr dEnvA envA
                          ((.Call (.Extern eid) argOpndsA, resTysA) :: restA) sCur =
                          some (.Trapped { kind := kind, «fun» := fid, site := sid }) := by
                        simp only [run_insts_cons_call_extern, hEvA, hExtA, hArA, hTrapA, hSiteA]
                      rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                      exact ⟨M, _, hRunM, rfl⟩
                  · refine ⟨by simp [subcallsInstsStep, hEvB', hExtB, hArB, hExB], ?_⟩
                    intro oB_out hRunB
                    simp only [run_insts_cons_call_extern, hEvB', hExtB, hArB, hExB] at hRunB
                    injection hRunB with hOutEq; subst hOutEq
                    have hCurA : run_insts p 1 fid fa hm.srcBlk blkA atIdx np nr dEnvA envA
                        ((.Call (.Extern eid) argOpndsA, resTysA) :: restA) sCur = some .Exhausted := by
                      simp only [run_insts_cons_call_extern, hEvA, hExtA, hArA, hExA]
                    rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                    exact ⟨M, .Exhausted, hRunM, trivial⟩
      | CallInd fnOpndB argOpndsB =>
        have hHasInd : funHasCallInd fb = true :=
          tree_any_of_getNat hGetBlkB (instsHaveCallInd_of_suffix hSufB rfl)
        dsimp only at hWalk
        cases instA with
        | Op _ _ | Call _ _ => nomatch hWalk
        | CallInd fnOpndA argOpndsA =>
            dsimp only at hWalk
            have ⟨hIndChk, hWalkNext⟩ := ite_opt_eq_some hWalk
            unfold checkLockstepCallIndCold at hIndChk
            simp only [Bool.and_eq_true, Nat.beq_eq] at hIndChk
            rcases hIndChk with ⟨⟨hLenTysEq, hFnM⟩, hArgsM⟩
            rcases SafeAllFuel.step_call_ind hSafeA with ⟨fnValA, argValsA, g, hEvFA, hEvA, hFnTgtA, hSafeG, hContSafe⟩
            rcases opndMatchLockstep_sound hRepr hInv hEvFA hFnM with ⟨fnValB, hEvFB, hFnRel⟩
            rcases opndsMatchLockstep_sound hRepr hInv hEvA hArgsM with ⟨argValsB, hEvB, hArgsRel⟩
            have hEvFB' : evalOpnd psB.length nr envB fnOpndB = some fnValB := by rw [hLenPsB_np]; exact hEvFB
            have hEvB' : evalOpnds psB.length nr envB argOpndsB = some argValsB := by rw [hLenPsB_np]; exact hEvB
            have hFnTgtB := (K.inv w).fnTarget_sound fnValA fnValB tCur g hFnRel hFnTgtA
            rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p g argValsA sCur).mp hSafeG) with
              ⟨ga, hGetGa, hBeqArGa, hFunReqGa, _⟩
            rcases hIndCov hHasInd g ga hGetGa with ⟨gi, hGi⟩
            rcases hCalls g gi hGi with ⟨hMatchGaAll, hMatchGbAll, hRefG⟩
            have hMatchGa := hMatchGaAll ga hGetGa
            have hLenVA_ga : argValsA.length = ga.arity := Nat.eq_of_beq_eq_true hBeqArGa
            have hInitG := (K.inv w).call_init_sound fi gi fid g ga a0 s0 b0 t0 argValsA sCur argValsB tCur
              hMatchGa hFunReqGa hLenVA_ga (by rw [← hArgsRel.length_eq]; exact hLenVA_ga) hStCur hArgsRel
            have hProgReqQ : progReq q g argValsB tCur := by
              unfold progReq
              cases hGb : q.funs.get g with
              | none => trivial
              | some gb =>
                rcases hInitG with ⟨absArgs, tr, _, _, _, hEntryB⟩
                exact bB.entry_implies_req gb gi g argValsB tCur absArgs tr (hMatchGbAll gb hGb) hEntryB
            have ⟨hSubG, hOutG⟩ := hRefG n (Nat.lt_succ_self n) argValsA sCur argValsB tCur hInitG hSafeG
            have stepAfterRet :
                ∀ resB t',
                  run_fun q n g argValsB tCur = some (.Ret resB t') →
                  Nat.beq resB.length resTysB.length = true ∧
                  subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
                    fid fb bTgt blkB (atIdx + 1) psB.length (nr + resB.length) dEnvB
                    (bindResults dEnvB (psB.length + nr) resB envB) restB t' ∧
                  ∀ oB_out : Out B,
                    run_insts q (n + 1) fid fb bTgt blkB (atIdx + 1) psB.length (nr + resB.length) dEnvB
                      (bindResults dEnvB (psB.length + nr) resB envB) restB t' = some oB_out →
                    ∃ (M : Nat) (oA_out : Out A),
                      run_fun p M fid a0 s0 = some oA_out ∧
                      (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA_out oB_out := by
              intro resB t' hRunGB
              rcases hOutG n (Nat.le_refl n) (.Ret resB t') hRunGB with ⟨mG, oA_g, hRunGA, hRelOutG⟩
              cases oA_g with
              | Stuck | Trapped _ | Exhausted => exact False.elim hRelOutG
              | Ret resA s' =>
                rcases (K.inv w).call_ret_sound fi gi fid g a0 s0 b0 t0 argValsA sCur argValsB tCur
                    resA s' resB t' hStCur hRelOutG with ⟨hSt', hResRel, hValMono⟩
                have ⟨hBeqResA, hSafeAfterA⟩ := hContSafe mG resA s' hRunGA
                have hLenResA : resA.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                have hResLenEq : resA.length = resB.length := hResRel.length_eq
                have hLenResB : resB.length = resTysB.length := by omega
                have hBeqResB : Nat.beq resB.length resTysB.length = true := Nat.beq_eq.mpr hLenResB
                have hReachAfterA := ReachesFrom.step_call_ind hEvFA hEvA hFnTgtA hRunGA hBeqResA hReachA
                have hFitA : np + nr + resA.length ≤ capA := by simp only [countBlockRes] at hCapRemA; omega
                have hFitB : np + nr + resB.length ≤ capB := by simp only [countBlockRes] at hCapRemB; omega
                have hInv' := hInv.bindSync hResLenEq hFitA hFitB hResRel hValMono
                have hEnvBEq : bindResults dEnvB (psB.length + nr) resB envB = bindResults dEnvB (np + nr) resB envB := by
                  rw [hLenPsB_np]
                have hSafeAfterA' : SafeAllFuel p (.insts fid fa hm.srcBlk blkA (atIdx + 1) np (nr + resB.length) dEnvA
                    (bindResults dEnvA (np + nr) resA envA) restA s') := by rw [← hResLenEq]; exact hSafeAfterA
                have hReachAfterA' : ReachesFrom p fid a0 s0 (.insts fid fa hm.srcBlk blkA (atIdx + 1) np (nr + resB.length) dEnvA
                    (bindResults dEnvA (np + nr) resA envA) restA s') := by rw [← hResLenEq]; exact hReachAfterA
                have hCapRemA' : np + (nr + resB.length) + countBlockRes restA ≤ capA := by simp only [countBlockRes] at hCapRemA; omega
                have hCapRemB' : np + (nr + resB.length) + countBlockRes restB ≤ capB := by simp only [countBlockRes] at hCapRemB; omega
                have ⟨hSubRest, hRunRest⟩ := ih (atIdx + 1) (nr + resB.length) restA
                  (bindResults dEnvA (np + nr) resA envA) s'
                  (bindResults dEnvB (psB.length + nr) resB envB) t'
                  regMask remKills remWalk remFacts wOut fOut
                  hSufRestB hCapRemA' hCapRemB' hwSub hfSub
                  hSafeAfterA' hReachAfterA' hSt' (by rw [hEnvBEq]; exact hInv') hWalkNext
                exact ⟨hBeqResB, hSubRest, hRunRest⟩
            refine ⟨?_, ?_⟩
            · simp only [subcallsInstsStep, hEvFB', hEvB', hFnTgtB]
              refine ⟨hProgReqQ, hSubG hProgReqQ, ?_⟩
              cases hCallOut : runCore q n (.fun_ g argValsB tCur) with
              | none => trivial
              | some cOut =>
                cases cOut with
                | Ret resB t' =>
                  have ⟨hBeqResB, hSubRest, _⟩ := stepAfterRet resB t' hCallOut
                  dsimp only; rw [hBeqResB]; exact hSubRest
                | _ => trivial
            · intro oB_out hRunB
              simp only [run_insts_cons_call_ind, hEvFB', hEvB', hFnTgtB] at hRunB
              cases hCallOut : run_fun q n g argValsB tCur with
              | none => rw [hCallOut] at hRunB; nomatch hRunB
              | some cOut =>
                rw [hCallOut] at hRunB
                cases cOut with
                | Ret resB t' =>
                  have ⟨hBeqResB, _, hRunRest⟩ := stepAfterRet resB t' hCallOut
                  dsimp only at hRunB; rw [hBeqResB] at hRunB; exact hRunRest oB_out hRunB
                | Trapped code =>
                  injection hRunB with hOutEq; subst hOutEq
                  rcases hOutG n (Nat.le_refl n) (.Trapped code) hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                  cases oA_g <;> try exact False.elim hRelG
                  next codeA =>
                  have hcEq : codeA = code := hRelG; subst hcEq
                  have hCurA : run_insts p (mG + 1) fid fa hm.srcBlk blkA atIdx np nr dEnvA envA
                      ((.CallInd fnOpndA argOpndsA, resTysA) :: restA) sCur = some (.Trapped codeA) := by
                    simp only [run_insts_cons_call_ind, hEvFA, hEvA, hFnTgtA, hRunGA]
                  rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                  exact ⟨M, .Trapped codeA, hRunM, rfl⟩
                | Exhausted =>
                  injection hRunB with hOutEq; subst hOutEq
                  rcases hOutG n (Nat.le_refl n) .Exhausted hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                  have hoAEx : oA_g = .Exhausted := by
                    cases oA_g with
                    | Exhausted => rfl
                    | Stuck | Ret _ _ | Trapped _ =>
                      dsimp [iface_rel] at hRelG; rw [hNoExB] at hRelG; exact False.elim (by cases hRelG.2)
                  subst hoAEx
                  have hCurA : run_insts p (mG + 1) fid fa hm.srcBlk blkA atIdx np nr dEnvA envA
                      ((.CallInd fnOpndA argOpndsA, resTysA) :: restA) sCur = some .Exhausted := by
                    simp only [run_insts_cons_call_ind, hEvFA, hEvA, hFnTgtA, hRunGA]
                  rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                  exact ⟨M, .Exhausted, hRunM, trivial⟩
                | Stuck =>
                  injection hRunB with hOutEq; subst hOutEq
                  rcases hOutG n (Nat.le_refl n) .Stuck hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                  have hoASt := iface_rel_out_stuck_reflect gi g argValsA sCur argValsB tCur oA_g hRelG
                  subst hoASt
                  exact False.elim (safe_req_not_stuck hSafeG mG hRunGA)

private theorem sim_step_block {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (K : SymCorr A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (p : Prog A) (q : Prog B) (fid : FunId)
    (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
    (n : Nat)
    (hNoExB : bB.mayExhaust = false)
    (hSrcIdx : sitesIndexOk fa.sites w.srcPtSite = true)
    (hTgtIdx : sitesIndexOk fb.sites w.tgtPtSite = true)
    (hGetFa : p.funs.get fid = some fa)
    (hGetFb : q.funs.get fid = some fb)
    (hExtEq : p.externs = q.externs)
    (hCalls : calls_refine p q callees (n + 1))
    (hIndCov : funHasCallInd fb = true →
      ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi)
    (hWalkTree : ∃ wEnd fEnd, walkBlocksTree K.data fa fb fi w callees fb.blocks w.walk w.facts = some (wEnd, fEnd))
    (hCites : cites_hold_prog (A := A) K.symEnv p fid (simCites w))
    (hSafe0 : safe_req p fid a0 s0)
    (ihBlock :
      ∀ (bSrc' bTgt' : Nat) (psA' : List A.Val) (s' : A.St) (psB' : List B.Val) (t' : B.St),
        SafeAllFuel p (.block fid bSrc' psA' s') →
        ReachesFrom p fid a0 s0 (.block fid bSrc' psA' s') →
        (K.inv w).stRel fi fid a0 s0 b0 t0 s' t' →
        BlockParamsRelated K fa fb w bSrc' bTgt' psA' psB' t' →
        subcallsReqCore q (progReq q) n (.block fid bTgt' psB' t') ∧
        ∀ oB : Out B,
          run_block q n fid bTgt' psB' t' = some oB →
          ∃ (M : Nat) (oA : Out A),
            run_fun p M fid a0 s0 = some oA ∧
            (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB) :
    ∀ (bSrc bTgt : Nat) (psA : List A.Val) (s : A.St) (psB : List B.Val) (t : B.St),
      SafeAllFuel p (.block fid bSrc psA s) →
      ReachesFrom p fid a0 s0 (.block fid bSrc psA s) →
      (K.inv w).stRel fi fid a0 s0 b0 t0 s t →
      BlockParamsRelated K fa fb w bSrc bTgt psA psB t →
      subcallsReqCore q (progReq q) (n + 1) (.block fid bTgt psB t) ∧
      ∀ oB : Out B,
        run_block q (n + 1) fid bTgt psB t = some oB →
        ∃ (M : Nat) (oA : Out A),
          run_fun p M fid a0 s0 = some oA ∧
          (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB := by
  have hRepr := K.repr_sound w
  intro bSrc bTgt psA s psB t hSafeBlkA hReachBlkA hStRel hParams
  rcases hParams with ⟨hm, blkA, blkB, hHm, hSrcBlkEq, hGetBlkA, hGetBlkB,
                       hLenPsA, hLenPsB, hLenHm, hBelowHm, hParamRel⟩
  subst hSrcBlkEq
  rcases hWalkTree with ⟨wEnd, fEnd, hWT⟩
  rcases walkBlocksTree_of_getNat hWT hGetBlkB with ⟨w1, f1, w2, f2, hChkBlk, hw1Sub, hf1Sub⟩
  unfold checkSimBlock at hChkBlk
  rw [hHm] at hChkBlk; dsimp only at hChkBlk
  rw [hGetBlkA] at hChkBlk; dsimp only at hChkBlk
  cases hLs : hm.lockstep with
  | true =>
    rw [hLs] at hChkBlk; simp only [↓reduceIte] at hChkBlk
    exact sim_step_block_lockstep K fa fb fi w callees p q fid a0 s0 b0 t0 n
      hNoExB hSrcIdx hTgtIdx hGetFa hGetFb hExtEq hCalls hIndCov hCites hSafe0 ihBlock
      hGetBlkA hGetBlkB hLenPsA hLenPsB hParamRel hw1Sub hf1Sub hSafeBlkA hReachBlkA hStRel hChkBlk
  | false =>
  rw [hLs] at hChkBlk; simp only [Bool.false_eq_true, ↓reduceIte] at hChkBlk
  split at hChkBlk <;> try contradiction
  let npA := blkA.params.length
  let npB := blkB.params.length
  let srcCap := npA + countBlockRes blkA.body
  let tgtCap := npB + countBlockRes blkB.body
  let litCap := srcCap + countBlockLits blkA + countBlockLits blkB + 1
  let dSym := Radix.depthFor litCap
  let dTgt := Radix.depthFor tgtCap
  let dEnvA := Radix.depthFor (psA.length + countBlockRes blkA.body)
  let dEnvB := Radix.depthFor (psB.length + countBlockRes blkB.body)
  let envA0 := Radix.ofListDepth dEnvA psA
  let envB0 := Radix.ofListDepth dEnvB psB
  let dag0 := initSrcParamsDag (A := A) (B := B) dSym npA 0 .empty
  let tgtSlots0 := Radix.ofListDepth dTgt hm.paramNodes
  cases hAdv0 : advancePureSrc K.data fa.sites w.srcPtSite hm.srcBlk bTgt dSym npA srcCap litCap
      0 0 dag0 srcCap f1 blkA.body with
  | none => rw [hAdv0] at hChkBlk; nomatch hChkBlk
  | some adv0Tuple =>
    rcases adv0Tuple with ⟨srcAt1, nrA1, dag1, next1, remFacts1, remA1⟩
    rw [hAdv0] at hChkBlk; dsimp only at hChkBlk
    rcases SafeAllFuel.step_block hGetFa hSafeBlkA with ⟨blkA', hGetBlkA', hBeqPsA, hSafeInstsA0⟩
    rw [hGetBlkA] at hGetBlkA'; injection hGetBlkA' with hEqBlkA; subst hEqBlkA
    have hReachInstsA0 := ReachesFrom.step_block hGetFa hGetBlkA hBeqPsA hReachBlkA
    have hdEnvAEq : Radix.depthFor (blkA.params.length + countBlockRes blkA.body) = dEnvA := by
      dsimp only [dEnvA]; rw [hLenPsA]
    rw [hLenPsA, hdEnvAEq] at hSafeInstsA0 hReachInstsA0
    have hInv0 : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
        0 0 srcCap envA0 envB0 tgtSlots0 dag0 t :=
      blockEntry_dagInv K w blkA blkB hm psA psB t hLenPsA hLenPsB hLenHm hBelowHm hParamRel
    have hf1Hold : ∀ fu, fu ∈ f1 → no_trap p { «fun» := fid, site := fu.site } :=
      fun fu hIn => hCites.1 fu (hf1Sub fu hIn)
    rcases advancePureSrc_sound hRepr hSafe0 hf1Hold hSafeInstsA0 hReachInstsA0 hInv0 hAdv0 hSrcIdx with
      ⟨envA1, hSafeInstsA1, hReachInstsA1, hInv1⟩
    have hfRem1Sub : ∀ fu, fu ∈ remFacts1 → fu ∈ w.facts :=
      fun fu hIn => hf1Sub fu (advancePureSrc_sublist hAdv0 fu hIn)
    have hBeqPsB : Nat.beq psB.length blkB.params.length = true := Nat.beq_eq.mpr hLenPsB
    simp only [subcallsReqCore_succ, subcallsStep, hGetFb, enterBlockSubcallsStep, hGetBlkB, hBeqPsB]
    suffices hInsts :
        ∀ (remB : List (Inst B × List B.Ty))
          (srcAt nrA : Nat) (remA : List (Inst A × List A.Ty)) (envA : Radix A.Val) (sCur : A.St)
          (tgtAt nrB : Nat) (envB : Radix B.Val) (tCur : B.St)
          (tgtSlots : Radix Nat) (dag : Radix (SymNode A B)) (nextLit : Nat)
          (regMask : Nat) (remKills : List Nat)
          (remWalk : List WalkEntry) (remFacts : List FactUse)
          (wOut : List WalkEntry) (fOut : List FactUse),
          (∃ preB, blkB.body = preB ++ remB) →
          (∀ e, e ∈ remWalk → e ∈ w.walk) →
          (∀ fu, fu ∈ remFacts → fu ∈ w.facts) →
          SafeAllFuel p (.insts fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA remA sCur) →
          ReachesFrom p fid a0 s0 (.insts fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA remA sCur) →
          (K.inv w).stRel fi fid a0 s0 b0 t0 sCur tCur →
          BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
            nrA nrB nextLit envA envB tgtSlots dag tCur →
          walkTgtInsts K.data fa fb fi w callees hm.srcBlk bTgt dSym dTgt npA srcCap npB tgtCap litCap
            blkA.term blkB.term srcAt nrA remA tgtAt nrB tgtSlots dag nextLit
            regMask remKills remWalk remFacts remB = some (wOut, fOut) →
          subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
            fid fb bTgt blkB tgtAt psB.length nrB dEnvB envB remB tCur ∧
          ∀ oB : Out B,
            run_insts q (n + 1) fid fb bTgt blkB tgtAt psB.length nrB dEnvB envB remB tCur = some oB →
            ∃ (M : Nat) (oA : Out A),
              run_fun p M fid a0 s0 = some oA ∧
              (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB by
      have hRes := hInsts blkB.body srcAt1 nrA1 remA1 envA1 s 0 0 envB0 t tgtSlots0 dag1 next1
        (match w.regions.get bTgt with | some rf => (rf.entryMask, rf.storeKills) | none => (0, [])).1
        (match w.regions.get bTgt with | some rf => (rf.entryMask, rf.storeKills) | none => (0, [])).2
        w1 remFacts1 w2 f2 ⟨[], rfl⟩ hw1Sub hfRem1Sub hSafeInstsA1 hReachInstsA1 hStRel hInv1 hChkBlk
      refine ⟨hRes.1, ?_⟩
      intro oB hRunBlkB
      simp only [run_block_succ, hGetFb, hGetBlkB, hBeqPsB] at hRunBlkB
      exact hRes.2 oB hRunBlkB
    intro remB
    induction remB with
    | nil =>
      intro srcAt nrA remA envA sCur tgtAt nrB envB tCur tgtSlots dag nextLit
            regMask remKills remWalk remFacts wOut fOut
            _ _ _ hSafeA hReachA hStCur hInv hWalk
      exact sim_step_term K fa fb fi w callees p q fid a0 s0 b0 t0 n hCalls ihBlock
        hm bTgt blkA blkB psB hLenPsB srcAt nrA remA envA sCur tgtAt nrB envB tCur
        tgtSlots dag nextLit regMask remKills remWalk remFacts wOut fOut
        hSafeA hReachA hStCur hInv hWalk
    | cons headB restB ih =>
      rcases headB with ⟨instB, resTysB⟩
      intro srcAt nrA remA envA sCur tgtAt nrB envB tCur tgtSlots dag nextLit
            regMask remKills remWalk remFacts wOut fOut
            hSufB hwSub hfSub hSafeA hReachA hStCur hInv hWalk
      have hNpBEq : psB.length = npB := hLenPsB
      have hSufRestB : ∃ preB', blkB.body = preB' ++ restB := by
        rcases hSufB with ⟨preB, hEqB⟩
        exact ⟨preB ++ [(instB, resTysB)], by simp [hEqB]⟩
      cases instB with
      | Op oB argOpndsB =>
        rw [walkTgtInsts_cons] at hWalk; dsimp only at hWalk
        cases remWalk with
        | nil => nomatch hWalk
        | cons entry restWalk =>
          dsimp only at hWalk
          cases hOpNot : !(entry.op.beq (K.sym_b oB)) with
          | true => rw [hOpNot] at hWalk; simp at hWalk
          | false =>
            rw [hOpNot] at hWalk; simp only [Bool.false_eq_true, ↓reduceIte] at hWalk
            simp at hOpNot
            have hEntryOp : entry.op = K.sym_b oB := SymOp.eq_of_beq hOpNot
            cases hReg : stepEntryRegionFacts K.data entry regMask remKills with
            | none => rw [hReg] at hWalk; nomatch hWalk
            | some regPair =>
              rcases regPair with ⟨regMask', remKills'⟩
              cases hResB : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag nextLit argOpndsB with
              | none => rw [hReg, hResB] at hWalk; nomatch hWalk
              | some resBPair =>
                rcases resBPair with ⟨argIdsB, dag1, next1⟩
                rw [hReg, hResB] at hWalk; dsimp only at hWalk
                cases hArgsNot : !(natListBeq argIdsB entry.args) with
                | true => rw [hArgsNot] at hWalk; simp at hWalk
                | false =>
                  rw [hArgsNot] at hWalk; simp only [Bool.false_eq_true, ↓reduceIte] at hWalk
                  simp at hArgsNot
                  have hArgIdsEq : argIdsB = entry.args := natList_eq_of_beq hArgsNot
                  subst hArgIdsEq
                  rcases resolveTgtOpnds_sound hInv hResB with ⟨argValsB, hEvB, hVB1, hExt1, hInv1⟩
                  have hEvB' : evalOpnds psB.length nrB envB argOpndsB = some argValsB := by
                    rw [hNpBEq]; exact hEvB
                  have hRestWalkSub : ∀ e, e ∈ restWalk → e ∈ w.walk :=
                    fun e he => hwSub e (List.mem_cons_of_mem entry he)
                  cases hPure : (K.isPureB oB && natBlt entry.loc.srcNode (npA + nrA)) with
                  | false =>
                    -- Subcase A2: Synchronized barrier `.Op`
                    rw [hPure] at hWalk; simp only [Bool.false_eq_true, ↓reduceIte] at hWalk
                    cases remA with
                    | nil => nomatch hWalk
                    | cons headA afterA =>
                      rcases headA with ⟨instA, resTysA⟩
                      cases instA with
                      | Call _ _ | CallInd _ _ => contradiction
                      | Op oA argOpndsA =>
                      cases hRuleOpt : entry.rule with
                      | some _ => rw [hRuleOpt] at hWalk; contradiction
                      | none =>
                      rw [hRuleOpt] at hWalk; dsimp only at hWalk
                      cases hSyncHdr : (Nat.beq entry.loc.srcNode (npA + nrA) &&
                                        (K.sym_a oA).beq entry.op &&
                                        Nat.beq resTysA.length resTysB.length &&
                                        K.checkSyncOpPair oA oB &&
                                        optNatBeq (lookupSiteFast fa.sites w.srcPtSite { blk := hm.srcBlk, «at» := srcAt })
                                                  (lookupSiteFast fb.sites w.tgtPtSite { blk := bTgt, «at» := tgtAt })) with
                      | false => rw [hSyncHdr] at hWalk; simp at hWalk
                      | true =>
                        rw [hSyncHdr] at hWalk; simp only [ ↓reduceIte ] at hWalk
                        simp only [Bool.and_eq_true, Nat.beq_eq] at hSyncHdr
                        rcases hSyncHdr with ⟨⟨⟨⟨_, _⟩, hLenTysEq⟩, hChkSync⟩, hSitesBeq⟩
                        rw [lookupSiteFast_eq_findSite hSrcIdx, lookupSiteFast_eq_findSite hTgtIdx] at hSitesBeq
                        have hSitesEq := optNat_eq_of_beq hSitesBeq
                        cases hResA : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag1 next1 argOpndsA with
                        | none => rw [hResA] at hWalk; nomatch hWalk
                        | some resAPair =>
                          rcases resAPair with ⟨argIdsA, dag2, next2⟩
                          rw [hResA] at hWalk; dsimp only at hWalk
                          rcases resolveSrcOpnds_sound hInv1 hResA with ⟨argValsA, hEvA, hVA2, hExt2, hInv2⟩
                          cases hEqv : nodesEquivList K.litEq dag2 argIdsA entry.args with
                          | false => rw [hEqv] at hWalk; simp at hWalk
                          | true =>
                            rw [hEqv] at hWalk; simp only [ ↓reduceIte ] at hWalk
                            cases hBO : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag2 with
                            | none => rw [hBO] at hWalk; nomatch hWalk
                            | some dag3 =>
                              cases hBT : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
                              | none => rw [hBO, hBT] at hWalk; nomatch hWalk
                              | some tgtSlots' =>
                                rw [hBO, hBT] at hWalk; dsimp only at hWalk
                                cases hAdv : advancePureSrc K.data fa.sites w.srcPtSite hm.srcBlk bTgt dSym npA srcCap litCap
                                    (srcAt + 1) (nrA + resTysA.length) dag3 next2 remFacts afterA with
                                | none => rw [hAdv] at hWalk; nomatch hWalk
                                | some advTuple =>
                                  rcases advTuple with ⟨srcAt', nrA', dag4, next3, remFacts', remA'⟩
                                  rw [hAdv] at hWalk; dsimp only at hWalk
                                  have hVB2 : ListRel2 (tgtNodeVal K w npA nrA envA dag2 tCur) entry.args argValsB :=
                                    tgtNodeValList_mono_lit hExt2 hVB1
                                  have hRange2 : ∀ nid node, dag2.get nid = some node →
                                      match node with
                                      | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
                                      | .litA _ _ | .litB _ _ => srcCap ≤ nid := by
                                    intro nid node hG; have hR := hInv2.dag_src_range nid node hG
                                    cases node <;> first | exact hR | exact hR.1
                                  have hArgsRel : ListRel2 (fun xA xB => (K.inv w).valRel xA xB tCur) argValsA argValsB :=
                                    nodesEquivList_valRel hRepr hInv2.nrA_le hRange2 hEqv hVA2 hVB2
                                  rcases SafeAllFuel.step_op hSafeA with ⟨argValsA', hEvA', hNotStuckA, hTrapSiteA, hNextSafeA⟩
                                  rw [hEvA] at hEvA'; injection hEvA' with hEqA; subst hEqA
                                  rcases hRepr.sync_pair_sound fi fid a0 s0 b0 t0 oA oB argValsA argValsB sCur tCur
                                      hChkSync hStCur hArgsRel hNotStuckA with
                                    ⟨resA, s', resB, t', hStepA, hStepB, hResLenEq, hSt', hResRel, hValMono⟩ |
                                    ⟨kind, hTrapA, hTrapB⟩ | ⟨hExA, hExB⟩
                                  · have ⟨hBeqResA, hSafeAfterA⟩ := hNextSafeA resA s' hStepA
                                    have hLenResA : resA.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                                    have hLenResB : resB.length = resTysB.length := by omega
                                    have hBeqResB : Nat.beq resB.length resTysB.length = true := Nat.beq_eq.mpr hLenResB
                                    have hReachAfterA := ReachesFrom.step_op hEvA hStepA hBeqResA hReachA
                                    have hBO' : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resA.length dag2 = some dag3 := by
                                      rw [hLenResA]; exact hBO
                                    have hBT' : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resB.length tgtSlots = some tgtSlots' := by
                                      rw [hLenResB]; exact hBT
                                    have hInv3 := hInv2.bindSyncResults hResLenEq hBO' hBT' hResRel hValMono
                                    have hAdv' : advancePureSrc K.data fa.sites w.srcPtSite hm.srcBlk bTgt dSym npA srcCap litCap
                                        (srcAt + 1) (nrA + resA.length) dag3 next2 remFacts afterA =
                                        some (srcAt', nrA', dag4, next3, remFacts', remA') := by
                                      rw [hLenResA]; exact hAdv
                                    have hfHold : ∀ fu, fu ∈ remFacts → no_trap p { «fun» := fid, site := fu.site } :=
                                      fun fu hIn => hCites.1 fu (hfSub fu hIn)
                                    rcases advancePureSrc_sound hRepr hSafe0 hfHold hSafeAfterA hReachAfterA hInv3 hAdv' hSrcIdx with
                                      ⟨envA', hSafeA', hReachA', hInv4⟩
                                    have hfSub' : ∀ fu, fu ∈ remFacts' → fu ∈ w.facts :=
                                      fun fu hIn => hfSub fu (advancePureSrc_sublist hAdv fu hIn)
                                    have hWalk' : walkTgtInsts K.data fa fb fi w callees hm.srcBlk bTgt dSym dTgt npA srcCap npB tgtCap litCap
                                        blkA.term blkB.term srcAt' nrA' remA' (tgtAt + 1) (nrB + resB.length)
                                        tgtSlots' dag4 next3 regMask' remKills' restWalk remFacts' restB = some (wOut, fOut) := by
                                      rw [hLenResB]; exact hWalk
                                    have hEnvBEq : bindResults dEnvB (psB.length + nrB) resB envB =
                                        bindResults dEnvB (npB + nrB) resB envB := by rw [hNpBEq]
                                    have ⟨hSubRest, hRunRest⟩ := ih srcAt' nrA' remA' envA' s' (tgtAt + 1) (nrB + resB.length)
                                      (bindResults dEnvB (psB.length + nrB) resB envB) t' tgtSlots' dag4 next3
                                      regMask' remKills' restWalk remFacts' wOut fOut
                                      hSufRestB hRestWalkSub hfSub' hSafeA' hReachA' hSt'
                                      (by rw [hEnvBEq]; exact hInv4) hWalk'
                                    refine ⟨?_, ?_⟩
                                    · simp [subcallsInstsStep, hEvB', hStepB, hBeqResB, hSubRest]
                                    · intro oB_out hRunB
                                      simp only [run_insts_cons_op, hEvB', hStepB, hBeqResB] at hRunB
                                      exact hRunRest oB_out hRunB
                                  · rcases hTrapSiteA kind hTrapA with ⟨sid, hSiteA⟩
                                    have hSiteB : findSite fb.sites { blk := bTgt, «at» := tgtAt } = some sid := by
                                      rw [← hSitesEq]; exact hSiteA
                                    refine ⟨by simp [subcallsInstsStep, hEvB', hTrapB], ?_⟩
                                    intro oB_out hRunB
                                    simp only [run_insts_cons_op, hEvB', hTrapB, hSiteB] at hRunB
                                    injection hRunB with hOutEq; subst hOutEq
                                    have hCurA : run_insts p 1 fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA
                                        ((.Op oA argOpndsA, resTysA) :: afterA) sCur =
                                        some (.Trapped { kind := kind, «fun» := fid, site := sid }) := by
                                      simp only [run_insts_cons_op, hEvA, hTrapA, hSiteA]
                                    rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                                    exact ⟨M, _, hRunM, rfl⟩
                                  · refine ⟨by simp [subcallsInstsStep, hEvB', hExB], ?_⟩
                                    intro oB_out hRunB
                                    simp only [run_insts_cons_op, hEvB', hExB] at hRunB
                                    injection hRunB with hOutEq; subst hOutEq
                                    have hCurA : run_insts p 1 fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA
                                        ((.Op oA argOpndsA, resTysA) :: afterA) sCur = some .Exhausted := by
                                      simp only [run_insts_cons_op, hEvA, hExA]
                                    rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                                    exact ⟨M, .Exhausted, hRunM, trivial⟩
                  | true =>
                    -- Subcase A1: Pure DAG / CSE / NoTrap-dropped-check / Rule-rewrite
                    rw [hPure] at hWalk; simp only [ ↓reduceIte ] at hWalk
                    simp only [Bool.and_eq_true, natBlt_eq_true] at hPure
                    rcases hPure with ⟨_, hSrcNodeLt⟩
                    cases hc1 : (Nat.beq resTysB.length 1 && natBlt (npB + nrB) tgtCap) with
                    | false => rw [hc1] at hWalk; simp at hWalk
                    | true =>
                      rw [hc1] at hWalk; simp only [ ↓reduceIte ] at hWalk
                      simp only [Bool.and_eq_true, Nat.beq_eq, natBlt_eq_true] at hc1
                      rcases hc1 with ⟨hLenResTysB, hTgtSlotLt⟩
                      have hPureStep :
                          (match entry.rule with
                           | none =>
                             match dag1.get entry.loc.srcNode with
                             | some (.op1 srcSymOp srcArgs srcOpA) =>
                               srcSymOp.beq entry.op && K.checkPureOpPair srcOpA oB &&
                               nodesEquivList K.litEq dag1 srcArgs entry.args
                             | _ => false
                           | some r => checkInlineRule K.data dag1 oB entry r) = true →
                          ∃ (vA : A.Val) (vB : B.Val),
                            envA.get entry.loc.srcNode = some vA ∧
                            B.op oB argValsB tCur = .Next [vB] tCur ∧
                            (K.inv w).valRel vA vB tCur := by
                        intro hROk
                        cases hROpt : entry.rule with
                        | none =>
                          rw [hROpt] at hROk
                          cases hG1 : dag1.get entry.loc.srcNode with
                          | none => rw [hG1] at hROk; nomatch hROk
                          | some node =>
                            rw [hG1] at hROk
                            cases node <;> try contradiction
                            next srcSymOp srcArgs srcOpA =>
                            dsimp only at hROk
                            simp only [Bool.and_eq_true] at hROk
                            rcases hROk with ⟨⟨_, hPairOk⟩, hArgsEqv⟩
                            rcases hInv1.dag_op1_sound entry.loc.srcNode srcSymOp srcArgs srcOpA hG1 with
                              ⟨vA, srcArgValsA, sPrev, _, _, hEnvOut, hSrcArgsVal, hSrcStep⟩
                            have hRange1 : ∀ nid node, dag1.get nid = some node →
                                match node with
                                | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
                                | .litA _ _ | .litB _ _ => srcCap ≤ nid := by
                              intro nid node hG; have hR := hInv1.dag_src_range nid node hG
                              cases node <;> first | exact hR | exact hR.1
                            have hArgsRel : ListRel2 (fun xA xB => (K.inv w).valRel xA xB tCur) srcArgValsA argValsB :=
                              nodesEquivList_valRel hRepr hInv1.nrA_le hRange1 hArgsEqv hSrcArgsVal hVB1
                            rcases hRepr.pure_pair_sound srcOpA oB srcArgValsA argValsB vA sPrev tCur
                                hPairOk hArgsRel hSrcStep with ⟨vB, hStepB, hValRel⟩
                            exact ⟨vA, vB, hEnvOut, hStepB, hValRel⟩
                        | some r =>
                          rw [hROpt] at hROk
                          have hEntryMem : entry ∈ w.walk := hwSub entry (.head _)
                          have hRuleMem : r ∈ (simCites w).rules := mem_collectWalkRules hEntryMem hROpt
                          have hRValid : rule_valid K.symEnv r := hCites.2 r hRuleMem
                          exact checkInlineRule_sound hInv1 hEntryOp hVB1 hRValid hROk
                      have ⟨hROk, hWalk⟩ := ite_opt_eq_some hWalk
                      rcases hPureStep hROk with ⟨vA, vB, hEnvAV, hStepB, hRelV⟩
                      have hBeqResB : Nat.beq [vB].length resTysB.length = true := by
                        simp [hLenResTysB]
                      let tgtSlots' := tgtSlots.putDepth dTgt (npB + nrB) entry.loc.srcNode
                      let envB' := bindResults dEnvB (psB.length + nrB) [vB] envB
                      have hPowTgt : npB + nrB < 16 ^ dTgt := Nat.lt_of_lt_of_le hTgtSlotLt hInv1.tgtCap_le
                      have hPowEnvB : npB + nrB < 16 ^ dEnvB := Nat.lt_of_lt_of_le hTgtSlotLt hInv1.tgtCap_env
                      have hInv2 : BlockDagInv K w dSym dTgt dEnvA dEnvB npA srcCap npB tgtCap litCap
                          nrA (nrB + 1) next1 envA envB' tgtSlots' dag1 tCur :=
                        { bdDag := hInv1.bdDag
                          bdTgtSlots := Radix.boundedDepth_putDepth dTgt tgtSlots (npB + nrB) _ hInv1.bdTgtSlots
                          bdEnvA := hInv1.bdEnvA
                          bdEnvB := by
                            dsimp only [envB']; rw [hNpBEq, bindResults_eq_ofListDepthAux]
                            exact Radix.boundedDepth_ofListDepthAux dEnvB [vB] (npB + nrB) envB hInv1.bdEnvB
                          srcCap_le := hInv1.srcCap_le
                          litCap_le := hInv1.litCap_le
                          srcEnv_le := hInv1.srcEnv_le
                          tgtCap_le := hInv1.tgtCap_le
                          tgtCap_env := hInv1.tgtCap_env
                          nrA_le := hInv1.nrA_le
                          nrB_le := by omega
                          srcCap_lit := hInv1.srcCap_lit
                          dag_empty_mid := hInv1.dag_empty_mid
                          dag_empty_hi := hInv1.dag_empty_hi
                          envA_populated := hInv1.envA_populated
                          dag_litA := hInv1.dag_litA
                          dag_litB := hInv1.dag_litB
                          dag_src_range := hInv1.dag_src_range
                          dag_op1_sound := hInv1.dag_op1_sound
                          tgt_slot_sound := by
                            intro j hj
                            by_cases hEq : j = npB + nrB
                            · subst hEq
                              refine ⟨entry.loc.srcNode, vA, vB, hSrcNodeLt,
                                      Radix.get_putDepth_self dTgt tgtSlots (npB + nrB) _ hPowTgt,
                                      hEnvAV, ?_, hRelV⟩
                              dsimp only [envB', bindResults]; rw [hNpBEq]
                              exact Radix.get_putDepth_self dEnvB envB (npB + nrB) vB hPowEnvB
                            · rcases hInv1.tgt_slot_sound j (by omega) with ⟨sId, vjA, vjB, hSLt, hSl, hEA, hEB, hRl⟩
                              refine ⟨sId, vjA, vjB, hSLt,
                                      by rw [Radix.get_putDepth_ne dTgt tgtSlots (npB + nrB) j _ hInv1.bdTgtSlots hPowTgt hEq]; exact hSl,
                                      hEA, ?_, hRl⟩
                              dsimp only [envB', bindResults]; rw [hNpBEq]
                              rw [Radix.get_putDepth_ne dEnvB envB (npB + nrB) j vB hInv1.bdEnvB hPowEnvB hEq]
                              exact hEB }
                      have ⟨hSubRest, hRunRest⟩ := ih srcAt nrA remA envA sCur (tgtAt + 1) (nrB + 1)
                        envB' tCur tgtSlots' dag1 next1 regMask' remKills' restWalk remFacts wOut fOut
                        hSufRestB hRestWalkSub hfSub hSafeA hReachA hStCur hInv2 hWalk
                      refine ⟨?_, ?_⟩
                      · simp [subcallsInstsStep, hEvB', hStepB, hLenResTysB]
                        exact hSubRest
                      · intro oB_out hRunB
                        simp only [run_insts_cons_op, hEvB', hStepB, hBeqResB] at hRunB
                        exact hRunRest oB_out hRunB
      | Call calleeB argOpndsB =>
        rw [walkTgtInsts_cons] at hWalk; dsimp only at hWalk
        cases remA with
        | nil => nomatch hWalk
        | cons headA afterA =>
          rcases headA with ⟨instA, resTysA⟩
          cases instA <;> try contradiction
          next calleeA argOpndsA =>
          cases hCm : w.calls.getNat (packPt { blk := bTgt, «at» := tgtAt }) with
          | none => rw [hCm] at hWalk; nomatch hWalk
          | some cm =>
            rw [hCm] at hWalk; dsimp only at hWalk
            cases hHdr : (Pt.beq cm.tgtPt { blk := bTgt, «at» := tgtAt } &&
                          Nat.beq cm.srcBlk hm.srcBlk && Nat.beq cm.srcAt srcAt &&
                          calleeA.beq calleeB && Nat.beq resTysA.length resTysB.length) with
            | false => rw [hHdr] at hWalk; simp at hWalk
            | true =>
              rw [hHdr] at hWalk; simp only [ ↓reduceIte ] at hWalk
              simp only [Bool.and_eq_true, Nat.beq_eq] at hHdr
              rcases hHdr with ⟨⟨_, hCalleeBeq⟩, hLenTysEq⟩
              have hCEq : calleeA = calleeB := Callee.eq_of_beq hCalleeBeq
              subst hCEq
              cases hRA : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag nextLit argOpndsA with
              | none => rw [hRA] at hWalk; nomatch hWalk
              | some raPair =>
                rcases raPair with ⟨argIdsA, dag1, next1⟩
                rw [hRA] at hWalk; dsimp only at hWalk
                rcases resolveSrcOpnds_sound hInv hRA with ⟨argValsA, hEvA, hVA1, hExt1, hInv1⟩
                cases hRB : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 argOpndsB with
                | none => rw [hRB] at hWalk; nomatch hWalk
                | some rbPair =>
                  rcases rbPair with ⟨argIdsB, dag2, next2⟩
                  rw [hRB] at hWalk; dsimp only at hWalk
                  rcases resolveTgtOpnds_sound hInv1 hRB with ⟨argValsB, hEvB, hVB2, hExt2, hInv2⟩
                  have hEvB' : evalOpnds psB.length nrB envB argOpndsB = some argValsB := by
                    rw [hNpBEq]; exact hEvB
                  have hVA2 : ListRel2 (srcNodeVal npA nrA envA dag2) argIdsA argValsA :=
                    srcNodeValList_mono_lit hExt2 hVA1
                  have hRange2 : ∀ nid node, dag2.get nid = some node →
                      match node with
                      | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
                      | .litA _ _ | .litB _ _ => srcCap ≤ nid := by
                    intro nid node hG; have hR := hInv2.dag_src_range nid node hG
                    cases node <;> first | exact hR | exact hR.1
                  cases True.intro with
                  | intro =>
                    have ⟨hCalleeChk, hWalk1⟩ := ite_opt_eq_some hWalk
                    clear hWalk
                    simp only [Bool.and_eq_true] at hCalleeChk
                    rcases hCalleeChk with ⟨hArgsEqv, hCalleeOk⟩
                    have hArgsRel : ListRel2 (fun xA xB => (K.inv w).valRel xA xB tCur) argValsA argValsB :=
                      nodesEquivList_valRel hRepr hInv2.nrA_le hRange2 hArgsEqv hVA2 hVB2
                    cases hBO : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag2 with
                    | none => rw [hBO] at hWalk1; nomatch hWalk1
                    | some dag3 =>
                      cases hBT : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
                      | none => rw [hBO, hBT] at hWalk1; nomatch hWalk1
                      | some tgtSlots' =>
                        rw [hBO, hBT] at hWalk1; dsimp only at hWalk1
                        cases hAdv : advancePureSrc K.data fa.sites w.srcPtSite hm.srcBlk bTgt dSym npA srcCap litCap
                            (srcAt + 1) (nrA + resTysA.length) dag3 next2 remFacts afterA with
                        | none => rw [hAdv] at hWalk1; nomatch hWalk1
                        | some advTuple =>
                          rcases advTuple with ⟨srcAt', nrA', dag4, next3, remFacts', remA'⟩
                          rw [hAdv] at hWalk1; dsimp only at hWalk1
                          cases calleeA with
                          | Direct g =>
                            dsimp only at hCalleeOk
                            cases hGi : callees.get g with
                            | none => rw [hGi] at hCalleeOk; nomatch hCalleeOk
                            | some gi =>
                              rw [hGi] at hCalleeOk
                              simp only [Bool.and_eq_true, Nat.beq_eq] at hCalleeOk
                              rcases hCalleeOk with ⟨hArB, _⟩
                              rcases SafeAllFuel.step_call_direct hSafeA with ⟨argValsA', hEvA', hSafeG, hContSafe⟩
                              rw [hEvA] at hEvA'; injection hEvA' with hEqA; subst hEqA
                              rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p g argValsA sCur).mp hSafeG) with
                                ⟨ga, hGetGa, hBeqArGa, hFunReqGa, _⟩
                              rcases hCalls g gi hGi with ⟨hMatchGaAll, hMatchGbAll, hRefG⟩
                              have hMatchGa := hMatchGaAll ga hGetGa
                              have hLenVA_ga : argValsA.length = ga.arity := Nat.eq_of_beq_eq_true hBeqArGa
                              have hLenVB_ga : argValsB.length = ga.arity := by
                                rw [← hArgsRel.length_eq]; exact hLenVA_ga
                              have hInitG : (iface_rel (A := A) (B := B) gi).init g argValsA sCur argValsB tCur :=
                                (K.inv w).call_init_sound fi gi fid g ga a0 s0 b0 t0 argValsA sCur argValsB tCur
                                  hMatchGa hFunReqGa hLenVA_ga hLenVB_ga hStCur hArgsRel
                              have hProgReqQ : progReq q g argValsB tCur := by
                                unfold progReq
                                cases hGb : q.funs.get g with
                                | none => trivial
                                | some gb =>
                                  rcases hInitG with ⟨absArgs, tr, _, _, _, hEntryB⟩
                                  exact bB.entry_implies_req gb gi g argValsB tCur absArgs tr (hMatchGbAll gb hGb) hEntryB
                              have ⟨hSubG, hOutG⟩ := hRefG n (Nat.lt_succ_self n) argValsA sCur argValsB tCur hInitG hSafeG
                              have stepAfterRet :
                                  ∀ resB t',
                                    run_fun q n g argValsB tCur = some (.Ret resB t') →
                                    Nat.beq resB.length resTysB.length = true ∧
                                    subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
                                      fid fb bTgt blkB (tgtAt + 1) psB.length (nrB + resB.length) dEnvB
                                      (bindResults dEnvB (psB.length + nrB) resB envB) restB t' ∧
                                    ∀ oB_out : Out B,
                                      run_insts q (n + 1) fid fb bTgt blkB (tgtAt + 1) psB.length (nrB + resB.length) dEnvB
                                        (bindResults dEnvB (psB.length + nrB) resB envB) restB t' = some oB_out →
                                      ∃ (M : Nat) (oA_out : Out A),
                                        run_fun p M fid a0 s0 = some oA_out ∧
                                        (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA_out oB_out := by
                                intro resB t' hRunGB
                                rcases hOutG n (Nat.le_refl n) (.Ret resB t') hRunGB with ⟨mG, oA_g, hRunGA, hRelOutG⟩
                                cases oA_g with
                                | Stuck | Trapped _ | Exhausted => exact False.elim hRelOutG
                                | Ret resA s' =>
                                  rcases (K.inv w).call_ret_sound fi gi fid g a0 s0 b0 t0 argValsA sCur argValsB tCur
                                      resA s' resB t' hStCur hRelOutG with ⟨hSt', hResRel, hValMono⟩
                                  have ⟨hBeqResA, hSafeAfterA⟩ := hContSafe mG resA s' hRunGA
                                  have hLenResA : resA.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                                  have hResLenEq : resA.length = resB.length := hResRel.length_eq
                                  have hLenResB : resB.length = resTysB.length := by omega
                                  have hBeqResB : Nat.beq resB.length resTysB.length = true := Nat.beq_eq.mpr hLenResB
                                  have hReachAfterA := ReachesFrom.step_call_direct hEvA hRunGA hBeqResA hReachA
                                  have hBO' : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resA.length dag2 = some dag3 := by
                                    rw [hLenResA]; exact hBO
                                  have hBT' : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resB.length tgtSlots = some tgtSlots' := by
                                    rw [hLenResB]; exact hBT
                                  have hInv3 := hInv2.bindSyncResults hResLenEq hBO' hBT' hResRel hValMono
                                  have hAdv' : advancePureSrc K.data fa.sites w.srcPtSite hm.srcBlk bTgt dSym npA srcCap litCap
                                      (srcAt + 1) (nrA + resA.length) dag3 next2 remFacts afterA =
                                      some (srcAt', nrA', dag4, next3, remFacts', remA') := by
                                    rw [hLenResA]; exact hAdv
                                  have hfHold : ∀ fu, fu ∈ remFacts → no_trap p { «fun» := fid, site := fu.site } :=
                                    fun fu hIn => hCites.1 fu (hfSub fu hIn)
                                  rcases advancePureSrc_sound hRepr hSafe0 hfHold hSafeAfterA hReachAfterA hInv3 hAdv' hSrcIdx with
                                    ⟨envA', hSafeA', hReachA', hInv4⟩
                                  have hfSub' : ∀ fu, fu ∈ remFacts' → fu ∈ w.facts :=
                                    fun fu hIn => hfSub fu (advancePureSrc_sublist hAdv fu hIn)
                                  have hWalk' : walkTgtInsts K.data fa fb fi w callees hm.srcBlk bTgt dSym dTgt npA srcCap npB tgtCap litCap
                                      blkA.term blkB.term srcAt' nrA' remA' (tgtAt + 1) (nrB + resB.length)
                                      tgtSlots' dag4 next3 regMask remKills remWalk remFacts' restB = some (wOut, fOut) := by
                                    rw [hLenResB]; exact hWalk1
                                  have hEnvBEq : bindResults dEnvB (psB.length + nrB) resB envB =
                                      bindResults dEnvB (npB + nrB) resB envB := by rw [hNpBEq]
                                  have ⟨hSubRest, hRunRest⟩ := ih srcAt' nrA' remA' envA' s' (tgtAt + 1) (nrB + resB.length)
                                    (bindResults dEnvB (psB.length + nrB) resB envB) t' tgtSlots' dag4 next3
                                    regMask remKills remWalk remFacts' wOut fOut
                                    hSufRestB hwSub hfSub' hSafeA' hReachA' hSt'
                                    (by rw [hEnvBEq]; exact hInv4) hWalk'
                                  exact ⟨hBeqResB, hSubRest, hRunRest⟩
                              refine ⟨?_, ?_⟩
                              · simp only [subcallsInstsStep, hEvB']
                                refine ⟨hProgReqQ, hSubG hProgReqQ, ?_⟩
                                cases hCallOut : runCore q n (.fun_ g argValsB tCur) with
                                | none => trivial
                                | some cOut =>
                                  cases cOut with
                                  | Ret resB t' =>
                                    have ⟨hBeqResB, hSubRest, _⟩ := stepAfterRet resB t' hCallOut
                                    dsimp only; rw [hBeqResB]; exact hSubRest
                                  | _ => trivial
                              · intro oB_out hRunB
                                simp only [run_insts_cons_call_direct, hEvB'] at hRunB
                                cases hCallOut : run_fun q n g argValsB tCur with
                                | none => rw [hCallOut] at hRunB; nomatch hRunB
                                | some cOut =>
                                  rw [hCallOut] at hRunB
                                  cases cOut with
                                  | Ret resB t' =>
                                    have ⟨hBeqResB, _, hRunRest⟩ := stepAfterRet resB t' hCallOut
                                    dsimp only at hRunB; rw [hBeqResB] at hRunB
                                    exact hRunRest oB_out hRunB
                                  | Trapped code =>
                                    injection hRunB with hOutEq; subst hOutEq
                                    rcases hOutG n (Nat.le_refl n) (.Trapped code) hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                                    cases oA_g <;> try exact False.elim hRelG
                                    next codeA =>
                                    have hcEq : codeA = code := hRelG; subst hcEq
                                    have hCurA : run_insts p (mG + 1) fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA
                                        ((.Call (.Direct g) argOpndsA, resTysA) :: afterA) sCur = some (.Trapped codeA) := by
                                      simp only [run_insts_cons_call_direct, hEvA, hRunGA]
                                    rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                                    exact ⟨M, .Trapped codeA, hRunM, rfl⟩
                                  | Exhausted =>
                                    injection hRunB with hOutEq; subst hOutEq
                                    rcases hOutG n (Nat.le_refl n) .Exhausted hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                                    have hoAEx : oA_g = .Exhausted := by
                                      cases oA_g with
                                      | Exhausted => rfl
                                      | Stuck | Ret _ _ | Trapped _ =>
                                        dsimp [iface_rel] at hRelG
                                        rw [hNoExB] at hRelG; exact False.elim (by cases hRelG.2)
                                    subst hoAEx
                                    have hCurA : run_insts p (mG + 1) fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA
                                        ((.Call (.Direct g) argOpndsA, resTysA) :: afterA) sCur = some .Exhausted := by
                                      simp only [run_insts_cons_call_direct, hEvA, hRunGA]
                                    rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                                    exact ⟨M, .Exhausted, hRunM, trivial⟩
                                  | Stuck =>
                                    injection hRunB with hOutEq; subst hOutEq
                                    rcases hOutG n (Nat.le_refl n) .Stuck hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                                    have hoASt := iface_rel_out_stuck_reflect gi g argValsA sCur argValsB tCur oA_g hRelG
                                    subst hoASt
                                    exact False.elim (safe_req_not_stuck hSafeG mG hRunGA)
                          | Extern eid =>
                            dsimp only at hCalleeOk
                            rw [lookupSiteFast_eq_findSite hSrcIdx, lookupSiteFast_eq_findSite hTgtIdx] at hCalleeOk
                            have hSitesEq := optNat_eq_of_beq hCalleeOk
                            have hSafe0Step := hSafeA 0
                            simp only [safeReqCore_succ, safeStep, safeInstsStep, hEvA] at hSafe0Step
                            cases hExtA : p.externs.get eid with
                            | none => rw [hExtA] at hSafe0Step; exact False.elim hSafe0Step
                            | some sig =>
                              rw [hExtA] at hSafe0Step
                              rcases hSafe0Step with ⟨hArA, hExtStep0⟩
                              have hExtB : q.externs.get eid = some sig := by rw [← hExtEq]; exact hExtA
                              have hArB : Nat.beq argValsB.length sig.arity = true := by
                                rw [← hArgsRel.length_eq]; exact hArA
                              have hNotStuckExt : A.extCall eid argValsA sCur ≠ .Stuck := by
                                intro hSt; rw [hSt] at hExtStep0; exact hExtStep0
                              rcases (K.inv w).extCall_sound fi fid eid a0 s0 b0 t0 argValsA sCur argValsB tCur
                                  hNotStuckExt hStCur hArgsRel with
                                ⟨resA, s', resB, t', hStepA, hStepB, hResLenEq, hSt', hResRel, hValMono⟩ |
                                ⟨kind, hTrapA, hTrapB⟩ | ⟨hExA, hExB⟩
                              · rw [hStepA] at hExtStep0
                                have hBeqResA : Nat.beq resA.length resTysA.length = true := hExtStep0.1
                                have hLenResA : resA.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                                have hLenResB : resB.length = resTysB.length := by omega
                                have hBeqResB : Nat.beq resB.length resTysB.length = true := Nat.beq_eq.mpr hLenResB
                                have hSafeAfterA : SafeAllFuel p (.insts fid fa hm.srcBlk blkA (srcAt + 1) npA
                                    (nrA + resA.length) dEnvA (bindResults dEnvA (npA + nrA) resA envA) afterA s') := by
                                  intro m; have hmS := hSafeA m
                                  simp only [safeReqCore_succ, safeStep, safeInstsStep, hEvA, hExtA, hArA, hStepA] at hmS
                                  exact hmS.2.2
                                have hReachAfterA := ReachesFrom.step_call_extern hEvA hExtA hArA hStepA hBeqResA hReachA
                                have hBO' : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resA.length dag2 = some dag3 := by
                                  rw [hLenResA]; exact hBO
                                have hBT' : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resB.length tgtSlots = some tgtSlots' := by
                                  rw [hLenResB]; exact hBT
                                have hInv3 := hInv2.bindSyncResults hResLenEq hBO' hBT' hResRel hValMono
                                have hAdv' : advancePureSrc K.data fa.sites w.srcPtSite hm.srcBlk bTgt dSym npA srcCap litCap
                                    (srcAt + 1) (nrA + resA.length) dag3 next2 remFacts afterA =
                                    some (srcAt', nrA', dag4, next3, remFacts', remA') := by
                                  rw [hLenResA]; exact hAdv
                                have hfHold : ∀ fu, fu ∈ remFacts → no_trap p { «fun» := fid, site := fu.site } :=
                                  fun fu hIn => hCites.1 fu (hfSub fu hIn)
                                rcases advancePureSrc_sound hRepr hSafe0 hfHold hSafeAfterA hReachAfterA hInv3 hAdv' hSrcIdx with
                                  ⟨envA', hSafeA', hReachA', hInv4⟩
                                have hfSub' : ∀ fu, fu ∈ remFacts' → fu ∈ w.facts :=
                                  fun fu hIn => hfSub fu (advancePureSrc_sublist hAdv fu hIn)
                                have hWalk' : walkTgtInsts K.data fa fb fi w callees hm.srcBlk bTgt dSym dTgt npA srcCap npB tgtCap litCap
                                    blkA.term blkB.term srcAt' nrA' remA' (tgtAt + 1) (nrB + resB.length)
                                    tgtSlots' dag4 next3 regMask remKills remWalk remFacts' restB = some (wOut, fOut) := by
                                  rw [hLenResB]; exact hWalk1
                                have hEnvBEq : bindResults dEnvB (psB.length + nrB) resB envB =
                                    bindResults dEnvB (npB + nrB) resB envB := by rw [hNpBEq]
                                have ⟨hSubRest, hRunRest⟩ := ih srcAt' nrA' remA' envA' s' (tgtAt + 1) (nrB + resB.length)
                                  (bindResults dEnvB (psB.length + nrB) resB envB) t' tgtSlots' dag4 next3
                                  regMask remKills remWalk remFacts' wOut fOut
                                  hSufRestB hwSub hfSub' hSafeA' hReachA' hSt'
                                  (by rw [hEnvBEq]; exact hInv4) hWalk'
                                refine ⟨?_, ?_⟩
                                · simp [subcallsInstsStep, hEvB', hExtB, hArB, hStepB, hBeqResB, hSubRest]
                                · intro oB_out hRunB
                                  simp only [run_insts_cons_call_extern, hEvB', hExtB, hArB, hStepB, hBeqResB] at hRunB
                                  exact hRunRest oB_out hRunB
                              · rw [hTrapA] at hExtStep0
                                cases hSiteA : findSite fa.sites { blk := hm.srcBlk, «at» := srcAt } with
                                | none => rw [hSiteA] at hExtStep0; exact False.elim hExtStep0
                                | some sid =>
                                  have hSiteB : findSite fb.sites { blk := bTgt, «at» := tgtAt } = some sid := by
                                    rw [← hSitesEq]; exact hSiteA
                                  refine ⟨by simp [subcallsInstsStep, hEvB', hExtB, hArB, hTrapB], ?_⟩
                                  intro oB_out hRunB
                                  simp only [run_insts_cons_call_extern, hEvB', hExtB, hArB, hTrapB, hSiteB] at hRunB
                                  injection hRunB with hOutEq; subst hOutEq
                                  have hCurA : run_insts p 1 fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA
                                      ((.Call (.Extern eid) argOpndsA, resTysA) :: afterA) sCur =
                                      some (.Trapped { kind := kind, «fun» := fid, site := sid }) := by
                                    simp only [run_insts_cons_call_extern, hEvA, hExtA, hArA, hTrapA, hSiteA]
                                  rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                                  exact ⟨M, _, hRunM, rfl⟩
                              · refine ⟨by simp [subcallsInstsStep, hEvB', hExtB, hArB, hExB], ?_⟩
                                intro oB_out hRunB
                                simp only [run_insts_cons_call_extern, hEvB', hExtB, hArB, hExB] at hRunB
                                injection hRunB with hOutEq; subst hOutEq
                                have hCurA : run_insts p 1 fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA
                                    ((.Call (.Extern eid) argOpndsA, resTysA) :: afterA) sCur = some .Exhausted := by
                                  simp only [run_insts_cons_call_extern, hEvA, hExtA, hArA, hExA]
                                rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                                exact ⟨M, .Exhausted, hRunM, trivial⟩
      | CallInd fnOpndB argOpndsB =>
        have hHasInd : funHasCallInd fb = true :=
          tree_any_of_getNat hGetBlkB (instsHaveCallInd_of_suffix hSufB rfl)
        rw [walkTgtInsts_cons] at hWalk; dsimp only at hWalk
        cases remA with
        | nil => nomatch hWalk
        | cons headA afterA =>
          rcases headA with ⟨instA, resTysA⟩
          cases instA <;> try contradiction
          next fnOpndA argOpndsA =>
          cases hCm : w.calls.getNat (packPt { blk := bTgt, «at» := tgtAt }) with
          | none => rw [hCm] at hWalk; nomatch hWalk
          | some cm =>
            rw [hCm] at hWalk; dsimp only at hWalk
            cases hHdr : (Pt.beq cm.tgtPt { blk := bTgt, «at» := tgtAt } &&
                          Nat.beq cm.srcBlk hm.srcBlk && Nat.beq cm.srcAt srcAt &&
                          Nat.beq resTysA.length resTysB.length) with
            | false => rw [hHdr] at hWalk; simp at hWalk
            | true =>
              rw [hHdr] at hWalk; simp only [ ↓reduceIte ] at hWalk
              simp only [Bool.and_eq_true, Nat.beq_eq] at hHdr
              rcases hHdr with ⟨_, hLenTysEq⟩
              cases hFA : resolveSrcOpnd K.litSymA dSym npA nrA litCap dag nextLit fnOpndA with
              | none => rw [hFA] at hWalk; nomatch hWalk
              | some faPair =>
                rcases faPair with ⟨fnIdA, dag1, next1⟩
                rw [hFA] at hWalk; dsimp only at hWalk
                rcases resolveSrcOpnd_sound hInv hFA with ⟨fnValA, hEvFA, hVFA1, hExt1, hInv1⟩
                cases hFB : resolveTgtOpnd K.litSymB dSym npB nrB litCap tgtSlots dag1 next1 fnOpndB with
                | none => rw [hFB] at hWalk; nomatch hWalk
                | some fbPair =>
                  rcases fbPair with ⟨fnIdB, dag2, next2⟩
                  rw [hFB] at hWalk; dsimp only at hWalk
                  rcases resolveTgtOpnd_sound hInv1 hFB with ⟨fnValB, hEvFB, hVFB2, hExt2, hInv2⟩
                  cases hRA : resolveSrcOpnds K.litSymA dSym npA nrA litCap dag2 next2 argOpndsA with
                  | none => rw [hRA] at hWalk; nomatch hWalk
                  | some raPair =>
                    rcases raPair with ⟨argIdsA, dag3, next3⟩
                    rw [hRA] at hWalk; dsimp only at hWalk
                    rcases resolveSrcOpnds_sound hInv2 hRA with ⟨argValsA, hEvA, hVA3, hExt3, hInv3⟩
                    cases hRB : resolveTgtOpnds K.litSymB dSym npB nrB litCap tgtSlots dag3 next3 argOpndsB with
                    | none => rw [hRB] at hWalk; nomatch hWalk
                    | some rbPair =>
                      rcases rbPair with ⟨argIdsB, dag4, next4⟩
                      rw [hRB] at hWalk; dsimp only at hWalk
                      rcases resolveTgtOpnds_sound hInv3 hRB with ⟨argValsB, hEvB, hVB4, hExt4, hInv4⟩
                      cases hEqvs : (nodesEquiv K.litEq dag4 fnIdA fnIdB &&
                                     nodesEquivList K.litEq dag4 argIdsA argIdsB) with
                      | false => rw [hEqvs] at hWalk; simp at hWalk
                      | true =>
                        rw [hEqvs] at hWalk; simp only [ ↓reduceIte ] at hWalk
                        simp only [Bool.and_eq_true] at hEqvs
                        rcases hEqvs with ⟨hFnEqv, hArgsEqv⟩
                        cases hBO : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resTysA.length dag4 with
                        | none => rw [hBO] at hWalk; nomatch hWalk
                        | some dag5 =>
                          cases hBT : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resTysB.length tgtSlots with
                          | none => rw [hBO, hBT] at hWalk; nomatch hWalk
                          | some tgtSlots' =>
                            rw [hBO, hBT] at hWalk; dsimp only at hWalk
                            cases hAdv : advancePureSrc K.data fa.sites w.srcPtSite hm.srcBlk bTgt dSym npA srcCap litCap
                                (srcAt + 1) (nrA + resTysA.length) dag5 next4 remFacts afterA with
                            | none => rw [hAdv] at hWalk; nomatch hWalk
                            | some advTuple =>
                              rcases advTuple with ⟨srcAt', nrA', dag6, next5, remFacts', remA'⟩
                              rw [hAdv] at hWalk; dsimp only at hWalk
                              have hEvFB' : evalOpnd psB.length nrB envB fnOpndB = some fnValB := by
                                rw [hNpBEq]; exact hEvFB
                              have hEvB' : evalOpnds psB.length nrB envB argOpndsB = some argValsB := by
                                rw [hNpBEq]; exact hEvB
                              have hRange4 : ∀ nid node, dag4.get nid = some node →
                                  match node with
                                  | .param _ | .op1 _ _ _ | .opaque => nid < npA + nrA
                                  | .litA _ _ | .litB _ _ => srcCap ≤ nid := by
                                intro nid node hG; have hR := hInv4.dag_src_range nid node hG
                                cases node <;> first | exact hR | exact hR.1
                              have hFnRel : (K.inv w).valRel fnValA fnValB tCur :=
                                nodesEquiv_valRel hRepr hInv4.nrA_le hRange4 hFnEqv
                                  (srcNodeVal_mono_lit (DagExtends.trans hExt2 (DagExtends.trans hExt3 hExt4)) hVFA1)
                                  (tgtNodeVal_mono_lit (DagExtends.trans hExt3 hExt4) hVFB2)
                              have hVA4 : ListRel2 (srcNodeVal npA nrA envA dag4) argIdsA argValsA :=
                                srcNodeValList_mono_lit hExt4 hVA3
                              have hArgsRel : ListRel2 (fun xA xB => (K.inv w).valRel xA xB tCur) argValsA argValsB :=
                                nodesEquivList_valRel hRepr hInv4.nrA_le hRange4 hArgsEqv hVA4 hVB4
                              rcases SafeAllFuel.step_call_ind hSafeA with
                                ⟨fnValA', argValsA', g, hEvFA', hEvA', hFnTgtA, hSafeG, hContSafe⟩
                              rw [hEvFA] at hEvFA'; injection hEvFA' with hEqFn; subst hEqFn
                              rw [hEvA] at hEvA'; injection hEvA' with hEqArgs; subst hEqArgs
                              have hFnTgtB : B.fnTarget fnValB = some g :=
                                (K.inv w).fnTarget_sound fnValA fnValB tCur g hFnRel hFnTgtA
                              rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p g argValsA sCur).mp hSafeG) with
                                ⟨ga, hGetGa, hBeqArGa, hFunReqGa, _⟩
                              rcases hIndCov hHasInd g ga hGetGa with ⟨gi, hGi⟩
                              rcases hCalls g gi hGi with ⟨hMatchGaAll, hMatchGbAll, hRefG⟩
                              have hMatchGa := hMatchGaAll ga hGetGa
                              have hLenVA_ga : argValsA.length = ga.arity := Nat.eq_of_beq_eq_true hBeqArGa
                              have hInitG : (iface_rel (A := A) (B := B) gi).init g argValsA sCur argValsB tCur :=
                                (K.inv w).call_init_sound fi gi fid g ga a0 s0 b0 t0 argValsA sCur argValsB tCur
                                  hMatchGa hFunReqGa hLenVA_ga (by rw [← hArgsRel.length_eq]; exact hLenVA_ga) hStCur hArgsRel
                              have hProgReqQ : progReq q g argValsB tCur := by
                                unfold progReq
                                cases hGb : q.funs.get g with
                                | none => trivial
                                | some gb =>
                                  rcases hInitG with ⟨absArgs, tr, _, _, _, hEntryB⟩
                                  exact bB.entry_implies_req gb gi g argValsB tCur absArgs tr (hMatchGbAll gb hGb) hEntryB
                              have ⟨hSubG, hOutG⟩ := hRefG n (Nat.lt_succ_self n) argValsA sCur argValsB tCur hInitG hSafeG
                              have stepAfterRet :
                                  ∀ resB t',
                                    run_fun q n g argValsB tCur = some (.Ret resB t') →
                                    Nat.beq resB.length resTysB.length = true ∧
                                    subcallsInstsStep q (progReq q) (runCore q n) (subcallsReqCore q (progReq q) n)
                                      fid fb bTgt blkB (tgtAt + 1) psB.length (nrB + resB.length) dEnvB
                                      (bindResults dEnvB (psB.length + nrB) resB envB) restB t' ∧
                                    ∀ oB_out : Out B,
                                      run_insts q (n + 1) fid fb bTgt blkB (tgtAt + 1) psB.length (nrB + resB.length) dEnvB
                                        (bindResults dEnvB (psB.length + nrB) resB envB) restB t' = some oB_out →
                                      ∃ (M : Nat) (oA_out : Out A),
                                        run_fun p M fid a0 s0 = some oA_out ∧
                                        (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA_out oB_out := by
                                intro resB t' hRunGB
                                rcases hOutG n (Nat.le_refl n) (.Ret resB t') hRunGB with ⟨mG, oA_g, hRunGA, hRelOutG⟩
                                cases oA_g with
                                | Stuck | Trapped _ | Exhausted => exact False.elim hRelOutG
                                | Ret resA s' =>
                                  rcases (K.inv w).call_ret_sound fi gi fid g a0 s0 b0 t0 argValsA sCur argValsB tCur
                                      resA s' resB t' hStCur hRelOutG with ⟨hSt', hResRel, hValMono⟩
                                  have ⟨hBeqResA, hSafeAfterA⟩ := hContSafe mG resA s' hRunGA
                                  have hLenResA : resA.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                                  have hResLenEq : resA.length = resB.length := hResRel.length_eq
                                  have hLenResB : resB.length = resTysB.length := by omega
                                  have hBeqResB : Nat.beq resB.length resTysB.length = true := Nat.beq_eq.mpr hLenResB
                                  have hReachAfterA := ReachesFrom.step_call_ind hEvFA hEvA hFnTgtA hRunGA hBeqResA hReachA
                                  have hBO' : bindOpaqueSrcSlots dSym srcCap (npA + nrA) resA.length dag4 = some dag5 := by
                                    rw [hLenResA]; exact hBO
                                  have hBT' : bindSyncTgtSlots dTgt tgtCap (npB + nrB) (npA + nrA) resB.length tgtSlots = some tgtSlots' := by
                                    rw [hLenResB]; exact hBT
                                  have hInv5 := hInv4.bindSyncResults hResLenEq hBO' hBT' hResRel hValMono
                                  have hAdv' : advancePureSrc K.data fa.sites w.srcPtSite hm.srcBlk bTgt dSym npA srcCap litCap
                                      (srcAt + 1) (nrA + resA.length) dag5 next4 remFacts afterA =
                                      some (srcAt', nrA', dag6, next5, remFacts', remA') := by
                                    rw [hLenResA]; exact hAdv
                                  have hfHold : ∀ fu, fu ∈ remFacts → no_trap p { «fun» := fid, site := fu.site } :=
                                    fun fu hIn => hCites.1 fu (hfSub fu hIn)
                                  rcases advancePureSrc_sound hRepr hSafe0 hfHold hSafeAfterA hReachAfterA hInv5 hAdv' hSrcIdx with
                                    ⟨envA', hSafeA', hReachA', hInv6⟩
                                  have hfSub' : ∀ fu, fu ∈ remFacts' → fu ∈ w.facts :=
                                    fun fu hIn => hfSub fu (advancePureSrc_sublist hAdv fu hIn)
                                  have hWalk' : walkTgtInsts K.data fa fb fi w callees hm.srcBlk bTgt dSym dTgt npA srcCap npB tgtCap litCap
                                      blkA.term blkB.term srcAt' nrA' remA' (tgtAt + 1) (nrB + resB.length)
                                      tgtSlots' dag6 next5 regMask remKills remWalk remFacts' restB = some (wOut, fOut) := by
                                    rw [hLenResB]; exact hWalk
                                  have hEnvBEq : bindResults dEnvB (psB.length + nrB) resB envB =
                                      bindResults dEnvB (npB + nrB) resB envB := by rw [hNpBEq]
                                  have ⟨hSubRest, hRunRest⟩ := ih srcAt' nrA' remA' envA' s' (tgtAt + 1) (nrB + resB.length)
                                    (bindResults dEnvB (psB.length + nrB) resB envB) t' tgtSlots' dag6 next5
                                    regMask remKills remWalk remFacts' wOut fOut
                                    hSufRestB hwSub hfSub' hSafeA' hReachA' hSt'
                                    (by rw [hEnvBEq]; exact hInv6) hWalk'
                                  exact ⟨hBeqResB, hSubRest, hRunRest⟩
                              refine ⟨?_, ?_⟩
                              · simp only [subcallsInstsStep, hEvFB', hEvB', hFnTgtB]
                                refine ⟨hProgReqQ, hSubG hProgReqQ, ?_⟩
                                cases hCallOut : runCore q n (.fun_ g argValsB tCur) with
                                | none => trivial
                                | some cOut =>
                                  cases cOut with
                                  | Ret resB t' =>
                                    have ⟨hBeqResB, hSubRest, _⟩ := stepAfterRet resB t' hCallOut
                                    dsimp only; rw [hBeqResB]; exact hSubRest
                                  | _ => trivial
                              · intro oB_out hRunB
                                simp only [run_insts_cons_call_ind, hEvFB', hEvB', hFnTgtB] at hRunB
                                cases hCallOut : run_fun q n g argValsB tCur with
                                | none => rw [hCallOut] at hRunB; nomatch hRunB
                                | some cOut =>
                                  rw [hCallOut] at hRunB
                                  cases cOut with
                                  | Ret resB t' =>
                                    have ⟨hBeqResB, _, hRunRest⟩ := stepAfterRet resB t' hCallOut
                                    dsimp only at hRunB; rw [hBeqResB] at hRunB
                                    exact hRunRest oB_out hRunB
                                  | Trapped code =>
                                    injection hRunB with hOutEq; subst hOutEq
                                    rcases hOutG n (Nat.le_refl n) (.Trapped code) hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                                    cases oA_g <;> try exact False.elim hRelG
                                    next codeA =>
                                    have hcEq : codeA = code := hRelG; subst hcEq
                                    have hCurA : run_insts p (mG + 1) fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA
                                        ((.CallInd fnOpndA argOpndsA, resTysA) :: afterA) sCur = some (.Trapped codeA) := by
                                      simp only [run_insts_cons_call_ind, hEvFA, hEvA, hFnTgtA, hRunGA]
                                    rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                                    exact ⟨M, .Trapped codeA, hRunM, rfl⟩
                                  | Exhausted =>
                                    injection hRunB with hOutEq; subst hOutEq
                                    rcases hOutG n (Nat.le_refl n) .Exhausted hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                                    have hoAEx : oA_g = .Exhausted := by
                                      cases oA_g with
                                      | Exhausted => rfl
                                      | Stuck | Ret _ _ | Trapped _ =>
                                        dsimp [iface_rel] at hRelG
                                        rw [hNoExB] at hRelG; exact False.elim (by cases hRelG.2)
                                    subst hoAEx
                                    have hCurA : run_insts p (mG + 1) fid fa hm.srcBlk blkA srcAt npA nrA dEnvA envA
                                        ((.CallInd fnOpndA argOpndsA, resTysA) :: afterA) sCur = some .Exhausted := by
                                      simp only [run_insts_cons_call_ind, hEvFA, hEvA, hFnTgtA, hRunGA]
                                    rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                                    exact ⟨M, .Exhausted, hRunM, trivial⟩
                                  | Stuck =>
                                    injection hRunB with hOutEq; subst hOutEq
                                    rcases hOutG n (Nat.le_refl n) .Stuck hCallOut with ⟨mG, oA_g, hRunGA, hRelG⟩
                                    have hoASt := iface_rel_out_stuck_reflect gi g argValsA sCur argValsB tCur oA_g hRelG
                                    subst hoASt
                                    exact False.elim (safe_req_not_stuck hSafeG mG hRunGA)

/-- `Nat.rec` fuel induction iterating `sim_step_block` across all block transfers up to fuel `n`. -/
private theorem sim_blocks_upto {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (K : SymCorr A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (p : Prog A) (q : Prog B) (fid : FunId)
    (a0 : List A.Val) (s0 : A.St) (b0 : List B.Val) (t0 : B.St)
    (hNoExB : bB.mayExhaust = false)
    (hSrcIdx : sitesIndexOk fa.sites w.srcPtSite = true)
    (hTgtIdx : sitesIndexOk fb.sites w.tgtPtSite = true)
    (hGetFa : p.funs.get fid = some fa)
    (hGetFb : q.funs.get fid = some fb)
    (hExtEq : p.externs = q.externs)
    (hIndCov : funHasCallInd fb = true →
      ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi)
    (hWalkTree : ∃ wEnd fEnd, walkBlocksTree K.data fa fb fi w callees fb.blocks w.walk w.facts = some (wEnd, fEnd))
    (hCites : cites_hold_prog (A := A) K.symEnv p fid (simCites w))
    (hSafe0 : safe_req p fid a0 s0) :
    ∀ (n : Nat),
      calls_refine p q callees n →
      ∀ (bSrc bTgt : Nat) (psA : List A.Val) (s : A.St) (psB : List B.Val) (t : B.St),
        SafeAllFuel p (.block fid bSrc psA s) →
        ReachesFrom p fid a0 s0 (.block fid bSrc psA s) →
        (K.inv w).stRel fi fid a0 s0 b0 t0 s t →
        BlockParamsRelated K fa fb w bSrc bTgt psA psB t →
        subcallsReqCore q (progReq q) n (.block fid bTgt psB t) ∧
        ∀ oB : Out B,
          run_block q n fid bTgt psB t = some oB →
          ∃ (M : Nat) (oA : Out A),
            run_fun p M fid a0 s0 = some oA ∧
            (iface_rel (A := A) (B := B) fi).out fid a0 s0 b0 t0 oA oB
  | 0, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨trivial, fun _ h => nomatch h⟩
  | n + 1, hCallsSucc, bSrc, bTgt, psA, s, psB, t, hSafeB, hReachB, hSt, hParams =>
    have ih := sim_blocks_upto K fa fb fi w callees p q fid a0 s0 b0 t0
      hNoExB hSrcIdx hTgtIdx hGetFa hGetFb hExtEq hIndCov hWalkTree hCites hSafe0
      n (calls_refine_anti (Nat.le_succ n) hCallsSucc)
    sim_step_block K fa fb fi w callees p q fid a0 s0 b0 t0 n
      hNoExB hSrcIdx hTgtIdx hGetFa hGetFb hExtEq hCallsSucc hIndCov hWalkTree hCites hSafe0 ih
      bSrc bTgt psA s psB t hSafeB hReachB hSt hParams

/-- **Program-Scoped Simulation Soundness (`Sim.sound_prog`)**:
    When `sim_check_fun K.data fa fb fi w callees = true` and `cites_hold_prog K.symEnv p fid (simCites w)`
    hold (e.g. `NoTrap` facts discharged via `no_trap_of_core_eq p fid s`), `fa` refines `fb`
    under `iface_rel fi` up to fuel `n`. -/
theorem Sim.sound_prog {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (K : SymCorr A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface)
    (p : Prog A) (q : Prog B) (fid : FunId) (n : Nat)
    (_hMatchA : bA.specMatchesIface fa fi)
    (_hMatchB : bB.specMatchesIface fb fi)
    (hCheck : sim_check_fun K.data fa fb fi w callees = true)
    (hGetFa : p.funs.get fid = some fa)
    (hGetFb : q.funs.get fid = some fb)
    (hExtEq : p.externs = q.externs)
    (hCites : cites_hold_prog (A := A) K.symEnv p fid (simCites w))
    (hCalls : calls_refine p q callees n)
    (hIndCov : funHasCallInd fb = true →
      ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi) :
    refines_at_upto p q (iface_rel (A := A) (B := B) fi) fid n := by
  -- Unpack `sim_check_fun`
  unfold sim_check_fun at hCheck
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨⟨⟨⟨hNoExData, hArFa⟩, hArFb⟩, hSrcIdx⟩, hTgtIdx⟩, hEntryChk⟩, _⟩, _⟩, hWalkDone⟩
  have hNoExB : bB.mayExhaust = false := by rw [← K.proof.mayExhaust_eq]; exact hNoExData
  cases hEntryHm : w.heads.getNat fb.entry <;>
  cases hEntryBA : fa.blocks.getNat fa.entry <;>
  cases hEntryBB : fb.blocks.getNat fb.entry <;>
    rw [hEntryHm, hEntryBA, hEntryBB] at hEntryChk <;> simp only at hEntryChk
  all_goals try contradiction
  next entryHm entryBlkA entryBlkB =>
  simp only [Bool.and_eq_true, Nat.beq_eq] at hEntryChk
  rcases hEntryChk with ⟨⟨⟨hEntrySrcEq, hLenEntryA⟩, hLenEntryB⟩, hIdNodes⟩
  have hWalkTree : ∃ wEnd fEnd, walkBlocksTree K.data fa fb fi w callees fb.blocks w.walk w.facts = some (wEnd, fEnd) := by
    cases hWT : walkBlocksTree K.data fa fb fi w callees fb.blocks w.walk w.facts with
    | none => rw [hWT] at hWalkDone; contradiction
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
  intro a0 s0 b0 t0 hInit hSafe0
  have ⟨hSt0, hArgsRel0⟩ := (K.inv w).entry_sound fi fid a0 s0 b0 t0 hInit
  rcases hInit with ⟨absArgs, tr, hAbsLen, _, _, _⟩
  rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p fid a0 s0).mp hSafe0) with
    ⟨fa', hGetFa', hBeqA0, _, hSafeEntryBlkA⟩
  rw [hGetFa] at hGetFa'; injection hGetFa' with hFaEq; subst hFaEq
  have hLenA0 : a0.length = fi.arity := by
    rw [← hArFa]; exact Nat.eq_of_beq_eq_true hBeqA0
  have hLenB0 : b0.length = fi.arity := by
    rw [← hArgsRel0.length_eq]; exact hLenA0
  have hBeqB0 : Nat.beq b0.length fb.arity = true := by
    rw [Nat.beq_eq, hLenB0, hArFb]
  have hReachEntryBlkA : ReachesFrom p fid a0 s0 (.block fid fa.entry a0 s0) :=
    ReachesFrom.step_fun hGetFa hBeqA0 (ReachesFrom.refl p fid a0 s0)
  rcases isIdentityNodes_nth fi.arity 0 entryHm.paramNodes hIdNodes with
    ⟨hIdLen, hIdMem, hIdNth⟩
  have hEntryParams : BlockParamsRelated K fa fb w fa.entry fb.entry a0 b0 t0 := by
    refine ⟨entryHm, entryBlkA, entryBlkB, hEntryHm, hEntrySrcEq, hEntryBA, hEntryBB,
            by rw [hLenA0, hLenEntryA], by rw [hLenB0, hLenEntryB],
            by rw [hIdLen, hLenEntryB], ?_, ?_⟩
    · apply allNodesBelow_of_mem
      intro k hk; rw [hLenEntryA]; simpa using hIdMem k hk
    · intro j hj
      have hjAr : j < fi.arity := by rw [← hLenEntryB]; exact hj
      have hjA0 : j < a0.length := by rw [hLenA0]; exact hjAr
      rcases listRel2_nth hArgsRel0 j hjA0 with ⟨vA, vB, hNthA, hNthB, hRelV⟩
      refine ⟨j, vA, vB, ?_, hNthA, hNthB, hRelV⟩
      simpa using hIdNth j hjAr
  -- Prove both conjuncts of `refines_at_upto`
  refine ⟨?_, ?_⟩
  · intro _
    cases n with
    | zero => trivial
    | succ n' =>
      have hBlkSim := sim_blocks_upto K fa fb fi w callees p q fid a0 s0 b0 t0
        hNoExB hSrcIdx hTgtIdx hGetFa hGetFb hExtEq hIndCov hWalkTree hCites hSafe0
        (n' + 1) hCalls fa.entry fb.entry a0 s0 b0 t0
        hSafeEntryBlkA hReachEntryBlkA hSt0 hEntryParams
      unfold subcalls_req_upto
      simp only [subcallsReqCore_succ, subcallsStep]
      change (match q.funs.get fid with
              | none => True
              | some fd =>
                match Nat.beq b0.length fd.arity with
                | false => True
                | true => enterBlockSubcallsStep q (progReq q) (runCore q n') (subcallsReqCore q (progReq q) n') fid fd fd.entry b0 t0)
      rw [hGetFb]; dsimp only
      rw [hBeqB0]; dsimp only
      have hSubBlk := hBlkSim.1
      simp only [subcallsReqCore_succ, subcallsStep, hGetFb] at hSubBlk
      exact hSubBlk
  · intro k hkn oB hRunFunB
    cases k with
    | zero => nomatch hRunFunB
    | succ k' =>
      have hCallsK := calls_refine_anti hkn hCalls
      have hBlkSim := sim_blocks_upto K fa fb fi w callees p q fid a0 s0 b0 t0
        hNoExB hSrcIdx hTgtIdx hGetFa hGetFb hExtEq hIndCov hWalkTree hCites hSafe0
        (k' + 1) hCallsK fa.entry fb.entry a0 s0 b0 t0
        hSafeEntryBlkA hReachEntryBlkA hSt0 hEntryParams
      change run_fun q (k' + 1) fid b0 t0 = some oB at hRunFunB
      simp only [run_fun_succ, hGetFb, hBeqB0] at hRunFunB
      exact hBlkSim.2 oB hRunFunB

/-- **`Sim.sound_fun`**:
    Per-function simulation soundness theorem derived solely from `K: SymCorr A B`'s 3 laws. -/
theorem Sim.sound_fun {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (K : SymCorr A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface) (n : Nat)
    (hMatchA : bA.specMatchesIface fa fi)
    (hMatchB : bB.specMatchesIface fb fi)
    (hCheck : sim_check_fun K.data fa fb fi w callees = true)
    (hCites : cites_hold (A := A) K.symEnv fa (simCites w)) :
    fun_refines_upto fa fb callees (iface_rel (A := A) (B := B) fi) n := by
  intro p q fid hGetFa hGetFb hExtEq hCalls hIndCov
  exact Sim.sound_prog K fa fb fi w callees p q fid n
    hMatchA hMatchB hCheck hGetFa hGetFb hExtEq (hCites.to_prog hGetFa) hCalls hIndCov

/-- Top-level alias `sim_check_sound` for `Sim.sound_fun`. -/
theorem sim_check_sound {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (K : SymCorr A B) (fa : Fun A) (fb : Fun B) (fi : MachIface)
    (w : SimWitness) (callees : Tree FunId MachIface) (n : Nat)
    (hMatchA : bA.specMatchesIface fa fi)
    (hMatchB : bB.specMatchesIface fb fi)
    (hCheck : sim_check_fun K.data fa fb fi w callees = true)
    (hCites : cites_hold (A := A) K.symEnv fa (simCites w)) :
    fun_refines_upto fa fb callees (iface_rel (A := A) (B := B) fi) n :=
  Sim.sound_fun K fa fb fi w callees n hMatchA hMatchB hCheck hCites

/-- **`Sim`**:
    The generic simulation checker `Sim K: Checker A B` instantiated for any `K: SymCorr A B`. -/
def Sim {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (K : SymCorr A B) : Checker A B where
  W         := SimWitness
  symEnv    := K.symEnv
  check_fun := sim_check_fun K.data
  cites     := simCites
  sound_fun := Sim.sound_fun K

/-! ## 7. Core-to-Core `corr_core` (`SymCorr (CoreD Wo X) (CoreD Wo X)`) -/

/-! ### 7.1. `evalChkBin_next_eq_evalWrapBin` (Exact Masked-`Nat` Checked-to-Wrapping Agreement) -/

theorem evalChkBin_next_eq_evalWrapBin
    (b : Bin) (sg : Sg) (w : W) (pk : PrimKey) (x y : Nat)
    (s s' : CoreTrace) (v : Val)
    (hSign : pk.isSigned = Sg.beq sg .S)
    (hStep : evalChkBin b sg w x y .Stuck s = .Next [v] s') :
    ∃ res : Nat,
      evalWrapBin b w pk x y = some res ∧
      v = .Word w res ∧
      s' = s := by
  have hModPos : 0 < w.modulus := W.modulus_pos w
  have hTwoHalf : w.half + w.half = w.modulus := by cases w <;> decide
  have hHalfLt : w.half < w.modulus := by cases w <;> decide
  have haLt : x % w.modulus < w.modulus := Nat.mod_lt x hModPos
  have hbLt : y % w.modulus < w.modulus := Nat.mod_lt y hModPos
  cases b with
  | Add =>
    cases sg <;> simp only [evalChkBin, evalWrapBin] at hStep ⊢
    · split at hStep <;> simp at hStep
      next hlt =>
        rcases hStep with ⟨rfl, rfl⟩
        exact ⟨_, rfl, by rw [Nat.mod_eq_of_lt (natBlt_eq_true.mp hlt)], rfl⟩
    · split at hStep <;> simp at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact ⟨_, rfl, by simp, rfl⟩
  | Sub =>
    cases sg <;> simp only [evalChkBin, evalWrapBin] at hStep ⊢
    · split at hStep <;> simp at hStep
      next hle =>
        rcases hStep with ⟨rfl, rfl⟩
        have hba : y % w.modulus ≤ x % w.modulus := Nat.ble_eq.mp hle
        have hSub : (x % w.modulus + w.modulus - y % w.modulus) % w.modulus =
            x % w.modulus - y % w.modulus := by
          have hEq : x % w.modulus + w.modulus - y % w.modulus =
              (x % w.modulus - y % w.modulus) + w.modulus := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact ⟨_, rfl, by rw [hSub], rfl⟩
    · split at hStep <;> simp at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact ⟨_, rfl, rfl, rfl⟩
  | Mul =>
    cases sg with
    | U =>
      simp only [evalChkBin, evalWrapBin] at hStep ⊢
      split at hStep <;> simp at hStep
      next hlt =>
        rcases hStep with ⟨rfl, rfl⟩
        exact ⟨_, rfl, by rw [Nat.mod_eq_of_lt (natBlt_eq_true.mp hlt)], rfl⟩
    | S =>
      simp only [evalChkBin, evalWrapBin] at hStep ⊢
      let m := w.modulus
      let h := w.half
      let a := x % m
      let b' := y % m
      cases hNegA : Nat.ble h a <;> cases hNegB : Nat.ble h b' <;>
        rw [hNegA, hNegB] at hStep
      · -- a < h, b' < h
        dsimp only at hStep
        cases hZ : Nat.beq (a * b') 0 with
        | true =>
          rw [hZ] at hStep; simp at hStep
          rcases hStep with ⟨rfl, rfl⟩
          have hab0 : a * b' = 0 := Nat.eq_of_beq_eq_true hZ
          exact ⟨_, rfl, by simp [m, a, b', hab0], rfl⟩
        | false =>
          rw [hZ] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
          cases hLt : natBlt (a * b') h with
          | false => rw [hLt] at hStep; nomatch hStep
          | true =>
            rw [hLt] at hStep; simp at hStep
            rcases hStep with ⟨rfl, rfl⟩
            have hProdLt : a * b' < m := Nat.lt_trans (natBlt_eq_true.mp hLt) hHalfLt
            exact ⟨_, rfl, by rw [Nat.mod_eq_of_lt hProdLt], rfl⟩
      · -- a < h, h ≤ b' < m
        dsimp only at hStep
        cases hZ : Nat.beq (a * (m - b')) 0 with
        | true =>
          rw [hZ] at hStep; simp at hStep
          rcases hStep with ⟨rfl, rfl⟩
          have hProd0 : a * (m - b') = 0 := Nat.eq_of_beq_eq_true hZ
          have ha0 : a = 0 := by
            rcases Nat.mul_eq_zero.mp hProd0 with h1 | h2
            · exact h1
            · exfalso; change w.modulus - y % w.modulus = 0 at h2; omega
          exact ⟨_, rfl, by simp [m, a, ha0], rfl⟩
        | false =>
          rw [hZ] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
          cases hLe : Nat.ble (a * (m - b')) h with
          | false => rw [hLe] at hStep; nomatch hStep
          | true =>
            rw [hLe] at hStep; simp at hStep
            rcases hStep with ⟨rfl, rfl⟩
            have hProdPos : 0 < a * (m - b') := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hZ)
            have hProdLeH : a * (m - b') ≤ h := Nat.ble_eq.mp hLe
            have haPos : 1 ≤ a := by
              cases ha : a with
              | zero => rw [ha, Nat.zero_mul] at hProdPos; omega
              | succ _ => omega
            have hSum : a * b' + a * (m - b') = a * m := by
              rw [← Nat.mul_add]
              have hmb : b' + (m - b') = m := by change y % w.modulus + (w.modulus - y % w.modulus) = w.modulus; omega
              rw [hmb]
            have ham : a * m = (m - a * (m - b')) + m * (a - 1) + a * (m - b') := by
              have h1 : a * m = m * (a - 1) + m := by
                have ha1 : a = (a - 1) + 1 := by omega
                calc a * m = ((a - 1) + 1) * m := by rw [← ha1]
                  _ = (a - 1) * m + m := by rw [Nat.add_mul, Nat.one_mul]
                  _ = m * (a - 1) + m := by rw [Nat.mul_comm (a - 1) m]
              have h2 : (m - a * (m - b')) + a * (m - b') = m := by
                have : h < m := hHalfLt
                omega
              omega
            have habEq : a * b' = (m - a * (m - b')) + m * (a - 1) :=
              Nat.add_right_cancel (by rw [hSum, ham])
            have hModEq : (a * b') % m = m - a * (m - b') := by
              rw [habEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have : h < m := hHalfLt; omega)]
            exact ⟨_, rfl, by rw [hModEq], rfl⟩
      · -- h ≤ a < m, b' < h
        dsimp only at hStep
        cases hZ : Nat.beq ((m - a) * b') 0 with
        | true =>
          rw [hZ] at hStep; simp at hStep
          rcases hStep with ⟨rfl, rfl⟩
          have hProd0 : (m - a) * b' = 0 := Nat.eq_of_beq_eq_true hZ
          have hb0 : b' = 0 := by
            rcases Nat.mul_eq_zero.mp hProd0 with h1 | h2
            · exfalso; change w.modulus - x % w.modulus = 0 at h1; omega
            · exact h2
          exact ⟨_, rfl, by simp [m, b', hb0], rfl⟩
        | false =>
          rw [hZ] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
          cases hLe : Nat.ble ((m - a) * b') h with
          | false => rw [hLe] at hStep; nomatch hStep
          | true =>
            rw [hLe] at hStep; simp at hStep
            rcases hStep with ⟨rfl, rfl⟩
            have hProdPos : 0 < (m - a) * b' := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hZ)
            have hProdLeH : (m - a) * b' ≤ h := Nat.ble_eq.mp hLe
            have hbPos : 1 ≤ b' := by
              cases hb : b' with
              | zero => rw [hb, Nat.mul_zero] at hProdPos; omega
              | succ _ => omega
            have hSum : a * b' + (m - a) * b' = m * b' := by
              rw [← Nat.add_mul]
              have hma : a + (m - a) = m := by change x % w.modulus + (w.modulus - x % w.modulus) = w.modulus; omega
              rw [hma]
            have hmb : m * b' = (m - (m - a) * b') + m * (b' - 1) + (m - a) * b' := by
              have h1 : m * b' = m * (b' - 1) + m := by
                have hb1 : b' = (b' - 1) + 1 := by omega
                calc m * b' = m * ((b' - 1) + 1) := by rw [← hb1]
                  _ = m * (b' - 1) + m := by rw [Nat.mul_add, Nat.mul_one]
              have : h < m := hHalfLt
              omega
            have habEq : a * b' = (m - (m - a) * b') + m * (b' - 1) :=
              Nat.add_right_cancel (by rw [hSum, hmb])
            have hModEq : (a * b') % m = m - (m - a) * b' := by
              rw [habEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have : h < m := hHalfLt; omega)]
            exact ⟨_, rfl, by rw [hModEq], rfl⟩
      · -- h ≤ a < m, h ≤ b' < m
        dsimp only at hStep
        cases hZ : Nat.beq ((m - a) * (m - b')) 0 with
        | true =>
          rw [hZ] at hStep; simp at hStep
          have hProd0 : (m - a) * (m - b') = 0 := Nat.eq_of_beq_eq_true hZ
          exfalso
          rcases Nat.mul_eq_zero.mp hProd0 with h1 | h2
          · change w.modulus - x % w.modulus = 0 at h1; omega
          · change w.modulus - y % w.modulus = 0 at h2; omega
        | false =>
          rw [hZ] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
          cases hLt : natBlt ((m - a) * (m - b')) h with
          | false => rw [hLt] at hStep; nomatch hStep
          | true =>
            rw [hLt] at hStep; simp at hStep
            rcases hStep with ⟨rfl, rfl⟩
            have hProdLtH : (m - a) * (m - b') < h := natBlt_eq_true.mp hLt
            have haGeH : h ≤ a := Nat.ble_eq.mp hNegA
            have hbGeH : h ≤ b' := Nat.ble_eq.mp hNegB
            have hmaLeB : m - a ≤ b' := by
              have : h + h = m := hTwoHalf; omega
            have hId1 : a * b' + (m - a) * b' = m * b' := by
              rw [← Nat.add_mul]
              have hma : a + (m - a) = m := by change x % w.modulus + (w.modulus - x % w.modulus) = w.modulus; omega
              rw [hma]
            have hId2 : (m - a) * b' + (m - a) * (m - b') = m * (m - a) := by
              rw [← Nat.mul_add]
              have hmb : b' + (m - b') = m := by change y % w.modulus + (w.modulus - y % w.modulus) = w.modulus; omega
              rw [hmb, Nat.mul_comm]
            have hId3 : m * b' + (m - a) * (m - b') = m * (m - a) + a * b' := by
              calc m * b' + (m - a) * (m - b')
                  = (a * b' + (m - a) * b') + (m - a) * (m - b') := by rw [hId1]
                _ = a * b' + ((m - a) * b' + (m - a) * (m - b')) := by rw [Nat.add_assoc]
                _ = a * b' + m * (m - a) := by rw [hId2]
                _ = m * (m - a) + a * b' := by rw [Nat.add_comm]
            have hmbSplit : m * b' = m * (m - a) + m * (b' - (m - a)) := by
              rw [← Nat.mul_add]
              have hSplit : (m - a) + (b' - (m - a)) = b' := by omega
              rw [hSplit]
            have habEq : a * b' = (m - a) * (m - b') + m * (b' - (m - a)) := by
              apply Nat.add_left_cancel (n := m * (m - a))
              calc m * (m - a) + a * b'
                  = m * b' + (m - a) * (m - b') := hId3.symm
                _ = (m * (m - a) + m * (b' - (m - a))) + (m - a) * (m - b') := by rw [hmbSplit]
                _ = m * (m - a) + ((m - a) * (m - b') + m * (b' - (m - a))) := by omega
            have hModEq : (a * b') % m = (m - a) * (m - b') := by
              rw [habEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_trans hProdLtH hHalfLt)]
            exact ⟨_, rfl, by rw [hModEq], rfl⟩
  | Div =>
    simp only [evalChkBin, evalWrapBin, hSign] at hStep ⊢
    cases hZ : Nat.beq (y % w.modulus) 0 with
    | true => rw [hZ] at hStep; contradiction
    | false =>
      rw [hZ] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
      cases sg <;> simp only [Sg.beq] at hStep ⊢
      · simp at hStep; rcases hStep with ⟨rfl, rfl⟩
        exact ⟨_, rfl, rfl, rfl⟩
      · cases hDiv : evalSignedDivRem false w (x % w.modulus) (y % w.modulus) with
        | none => rw [hDiv] at hStep; contradiction
        | some q =>
          rw [hDiv] at hStep; simp at hStep
          rcases hStep with ⟨rfl, rfl⟩
          exact ⟨q, rfl, rfl, rfl⟩
  | Rem =>
    simp only [evalChkBin, evalWrapBin, hSign] at hStep ⊢
    cases hZ : Nat.beq (y % w.modulus) 0 with
    | true => rw [hZ] at hStep; contradiction
    | false =>
      rw [hZ] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
      cases sg <;> simp only [Sg.beq] at hStep ⊢
      · simp at hStep; rcases hStep with ⟨rfl, rfl⟩
        exact ⟨_, rfl, rfl, rfl⟩
      · cases hRem : evalSignedDivRem true w (x % w.modulus) (y % w.modulus) with
        | none => rw [hRem] at hStep; contradiction
        | some r =>
          rw [hRem] at hStep; simp at hStep
          rcases hStep with ⟨rfl, rfl⟩
          exact ⟨r, rfl, rfl, rfl⟩
  | And =>
    simp only [evalChkBin, evalWrapBin] at hStep ⊢
    simp at hStep; rcases hStep with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, rfl⟩
  | Or =>
    simp only [evalChkBin, evalWrapBin] at hStep ⊢
    simp at hStep; rcases hStep with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, rfl⟩
  | Xor =>
    simp only [evalChkBin, evalWrapBin] at hStep ⊢
    simp at hStep; rcases hStep with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, rfl⟩
  | Shl =>
    simp only [evalChkBin, evalWrapBin] at hStep ⊢
    cases hLt : natBlt y w.bits with
    | false => rw [hLt] at hStep; contradiction
    | true =>
      rw [hLt] at hStep; simp at hStep
      rcases hStep with ⟨rfl, rfl⟩
      have hyMod : y % w.bits = y := Nat.mod_eq_of_lt (natBlt_eq_true.mp hLt)
      exact ⟨_, rfl, by rw [hyMod]; rfl, rfl⟩
  | Shr =>
    simp only [evalChkBin, evalWrapBin, hSign] at hStep ⊢
    cases hLt : natBlt y w.bits with
    | false => rw [hLt] at hStep; nomatch hStep
    | true =>
      rw [hLt] at hStep; simp at hStep
      rcases hStep with ⟨rfl, rfl⟩
      have hyMod : y % w.bits = y := Nat.mod_eq_of_lt (natBlt_eq_true.mp hLt)
      cases sg <;> exact ⟨_, rfl, by simp [Sg.beq, hyMod], rfl⟩

/-! ### 7.2. Structural Equality Helpers for `CoreOp` and `Val` -/

theorem PrimKey.eq_of_beq {a b : PrimKey} (h : PrimKey.beq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [PrimKey.beq, Bool.and_eq_true] at h
  all_goals try contradiction
  all_goals try rfl
  · rw [Bin.eq_of_beq h.1.1, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [Bin.eq_of_beq h.1.1, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [Bin.eq_of_beq h.1.1, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [Bin.eq_of_beq h.1, W.eq_of_beq h.2]
  · rw [CmpRel.eq_of_beq h.1.1, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [Sg.eq_of_beq h.1.1, W.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [W.eq_of_beq h.1, W.eq_of_beq h.2]
  · rw [Sg.eq_of_beq h.1.1.1, W.eq_of_beq h.1.1.2, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [W.eq_of_beq h]
  · rw [TokPrim.eq_of_beq h]
  · rw [OpKey.eq_of_beq h]

def coreOpBeq : CoreOp → CoreOp → Bool
  | .Wrap b1 w1 pk1, .Wrap b2 w2 pk2 => Bin.beq b1 b2 && W.beq w1 w2 && PrimKey.beq pk1 pk2
  | .Chk b1 s1 w1, .Chk b2 s2 w2 => Bin.beq b1 b2 && Sg.beq s1 s2 && W.beq w1 w2
  | .Cmp r1 s1 w1, .Cmp r2 s2 w2 => CmpRel.beq r1 r2 && Sg.beq s1 s2 && W.beq w1 w2
  | .Widen s1 f1 t1, .Widen s2 f2 t2 => Sg.beq s1 s2 && W.beq f1 f2 && W.beq t1 t2
  | .Trunc f1 t1 pk1, .Trunc f2 t2 pk2 => W.beq f1 f2 && W.beq t1 t2 && PrimKey.beq pk1 pk2
  | .Narrow sf1 wf1 st1 wt1, .Narrow sf2 wf2 st2 wt2 =>
    Sg.beq sf1 sf2 && W.beq wf1 wf2 && Sg.beq st1 st2 && W.beq wt1 wt2
  | .Not w1, .Not w2 => W.beq w1 w2
  | .BNot, .BNot | .Select, .Select | .Tag, .Tag
  | .Index, .Index | .Update, .Update | .Len, .Len | .SubSlice, .SubSlice => true
  | .Make ty1 tg1, .Make ty2 tg2 => Nat.beq ty1 ty2 && Nat.beq tg1 tg2
  | .Get i1, .Get i2 | .Take i1, .Take i2 | .SetField i1, .SetField i2
  | .ArrSplat i1, .ArrSplat i2 | .Load i1, .Load i2 | .Store i1, .Store i2
  | .PtrAdd i1, .PtrAdd i2 | .SliceOf i1, .SliceOf i2 => Nat.beq i1 i2
  | .IndexU pk1, .IndexU pk2 | .UpdateU pk1, .UpdateU pk2 => PrimKey.beq pk1 pk2
  | .TokOp tp1, .TokOp tp2 => TokPrim.beq tp1 tp2
  | .FnRef f1, .FnRef f2 => FunId.beq f1 f2
  | .Ext k1, .Ext k2 => OpKey.beq k1 k2
  | _, _ => false

theorem coreOp_eq_of_beq {a b : CoreOp} (h : coreOpBeq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [coreOpBeq, Bool.and_eq_true] at h
  all_goals try contradiction
  all_goals try rfl
  · rw [Bin.eq_of_beq h.1.1, W.eq_of_beq h.1.2, PrimKey.eq_of_beq h.2]
  · rw [Bin.eq_of_beq h.1.1, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [CmpRel.eq_of_beq h.1.1, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [Sg.eq_of_beq h.1.1, W.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [W.eq_of_beq h.1.1, W.eq_of_beq h.1.2, PrimKey.eq_of_beq h.2]
  · rw [Sg.eq_of_beq h.1.1.1, W.eq_of_beq h.1.1.2, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [W.eq_of_beq h]
  · rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [PrimKey.eq_of_beq h]
  · rw [PrimKey.eq_of_beq h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [TokPrim.eq_of_beq h]
  · rw [Nat.eq_of_beq_eq_true h]
  · rw [FunId.eq_of_beq h]
  · rw [OpKey.eq_of_beq h]

/- Structural literal equality on token-free Core `Val` / `ValRadix` literals. -/
mutual

def coreLitBeq : Val → Val → Bool
  | .Unit, .Unit => true
  | .Bool a, .Bool b => Bool.beq a b
  | .Word w1 n1, .Word w2 n2 => W.beq w1 w2 && Nat.beq n1 n2
  | .Ptr p1, .Ptr p2 => Nat.beq p1 p2
  | .Fn f1, .Fn f2 => FunId.beq f1 f2
  | .Agg t1 r1, .Agg t2 r2 => Nat.beq t1 t2 && coreLitRadixBeq r1 r2
  | .Arr r1, .Arr r2 => coreLitRadixBeq r1 r2
  | _, _ => false

def coreLitRadixBeq : ValRadix → ValRadix → Bool
  | .empty, .empty => true
  | .leaf v1, .leaf v2 => coreLitBeq v1 v2
  | .node sz1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
    .node sz2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =>
    Nat.beq sz1 sz2 &&
    coreLitRadixBeq a0 b0 && coreLitRadixBeq a1 b1 &&
    coreLitRadixBeq a2 b2 && coreLitRadixBeq a3 b3 &&
    coreLitRadixBeq a4 b4 && coreLitRadixBeq a5 b5 &&
    coreLitRadixBeq a6 b6 && coreLitRadixBeq a7 b7 &&
    coreLitRadixBeq a8 b8 && coreLitRadixBeq a9 b9 &&
    coreLitRadixBeq a10 b10 && coreLitRadixBeq a11 b11 &&
    coreLitRadixBeq a12 b12 && coreLitRadixBeq a13 b13 &&
    coreLitRadixBeq a14 b14 && coreLitRadixBeq a15 b15
  | _, _ => false

end

mutual

theorem coreLit_eq_of_beq : ∀ {v1 v2 : Val}, coreLitBeq v1 v2 = true → v1 = v2
  | .Unit, .Unit, _ => rfl
  | .Bool a, .Bool b, h => by
    cases a <;> cases b <;> first | rfl | nomatch h
  | .Word w1 n1, .Word w2 n2, h => by
    simp [coreLitBeq] at h
    rw [W.eq_of_beq h.1, h.2]
  | .Ptr p1, .Ptr p2, h => by
    simp [coreLitBeq] at h; rw [h]
  | .Fn f1, .Fn f2, h => by
    simp [coreLitBeq] at h; rw [FunId.eq_of_beq h]
  | .Agg t1 r1, .Agg t2 r2, h => by
    simp [coreLitBeq] at h
    rw [h.1, coreLitRadix_eq_of_beq h.2]
  | .Arr r1, .Arr r2, h => by
    simp [coreLitBeq] at h
    rw [coreLitRadix_eq_of_beq h]
  | .Unit, .Bool _, h | .Unit, .Word _ _, h | .Unit, .Agg _ _, h | .Unit, .Arr _, h
  | .Unit, .Ptr _, h | .Unit, .Fn _, h | .Unit, .Tok _, h
  | .Bool _, .Unit, h | .Bool _, .Word _ _, h | .Bool _, .Agg _ _, h | .Bool _, .Arr _, h
  | .Bool _, .Ptr _, h | .Bool _, .Fn _, h | .Bool _, .Tok _, h
  | .Word _ _, .Unit, h | .Word _ _, .Bool _, h | .Word _ _, .Agg _ _, h | .Word _ _, .Arr _, h
  | .Word _ _, .Ptr _, h | .Word _ _, .Fn _, h | .Word _ _, .Tok _, h
  | .Agg _ _, .Unit, h | .Agg _ _, .Bool _, h | .Agg _ _, .Word _ _, h | .Agg _ _, .Arr _, h
  | .Agg _ _, .Ptr _, h | .Agg _ _, .Fn _, h | .Agg _ _, .Tok _, h
  | .Arr _, .Unit, h | .Arr _, .Bool _, h | .Arr _, .Word _ _, h | .Arr _, .Agg _ _, h
  | .Arr _, .Ptr _, h | .Arr _, .Fn _, h | .Arr _, .Tok _, h
  | .Ptr _, .Unit, h | .Ptr _, .Bool _, h | .Ptr _, .Word _ _, h | .Ptr _, .Agg _ _, h
  | .Ptr _, .Arr _, h | .Ptr _, .Fn _, h | .Ptr _, .Tok _, h
  | .Fn _, .Unit, h | .Fn _, .Bool _, h | .Fn _, .Word _ _, h | .Fn _, .Agg _ _, h
  | .Fn _, .Arr _, h | .Fn _, .Ptr _, h | .Fn _, .Tok _, h
  | .Tok _, _, h => by simp [coreLitBeq] at h

theorem coreLitRadix_eq_of_beq : ∀ {r1 r2 : ValRadix}, coreLitRadixBeq r1 r2 = true → r1 = r2
  | .empty, .empty, _ => rfl
  | .leaf v1, .leaf v2, h => by
    simp [coreLitRadixBeq] at h
    rw [coreLit_eq_of_beq h]
  | .node sz1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
    .node sz2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, h => by
    simp only [coreLitRadixBeq, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsz, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    rw [hsz,
        coreLitRadix_eq_of_beq h0, coreLitRadix_eq_of_beq h1,
        coreLitRadix_eq_of_beq h2, coreLitRadix_eq_of_beq h3,
        coreLitRadix_eq_of_beq h4, coreLitRadix_eq_of_beq h5,
        coreLitRadix_eq_of_beq h6, coreLitRadix_eq_of_beq h7,
        coreLitRadix_eq_of_beq h8, coreLitRadix_eq_of_beq h9,
        coreLitRadix_eq_of_beq h10, coreLitRadix_eq_of_beq h11,
        coreLitRadix_eq_of_beq h12, coreLitRadix_eq_of_beq h13,
        coreLitRadix_eq_of_beq h14, coreLitRadix_eq_of_beq h15]
  | .empty, .leaf _, h | .empty, .node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, h
  | .leaf _, .empty, h | .leaf _, .node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, h
  | .node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, .empty, h
  | .node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, .leaf _, h => by
    simp [coreLitRadixBeq] at h

end

/-! ### 7.3. `corr_core` Definition & Laws (`sym_a_sound`, `sym_b_sound`, `repr_sound`) -/

/-- Map every `CoreOp` to its `SymOp` reading.
    Maps `Chk` and `Wrap` to the exact same `SymOp`, `Index` and `IndexU` to `Elem`,
    and `Update` and `UpdateU` to `ElemUpd`. -/
def coreOpToSymOp : CoreOp → SymOp
  | .Wrap b w pk =>
    match b with
    | .Div | .Rem | .Shr => if pk.isSigned then .WordSg b .S w else .Word b w
    | _ => .Word b w
  | .Chk b sg w =>
    match b, sg with
    | .Div, .S | .Rem, .S | .Shr, .S => .WordSg b .S w
    | _, _ => .Word b w
  | .Cmp rel sg w => .Cmp rel sg w
  | .Widen sg w1 w2 => .Conv sg w1 w2
  | .Trunc w1 w2 _ => .Trunc w1 w2
  | .Narrow sg1 w1 sg2 w2 => .Narrow sg1 w1 sg2 w2
  | .Not w => .BitNot w
  | .BNot => .BoolNot
  | .Select => .Select
  | .Make ty tg => .Make ty tg
  | .Get idx => .Field idx
  | .Take idx => .Take idx
  | .Tag => .Tag
  | .SetField idx => .SetField idx
  | .ArrSplat n => .ArrSplat n
  | .Index | .IndexU _ => .Elem
  | .Update | .UpdateU _ => .ElemUpd
  | .Len => .Len
  | .SubSlice => .SubSlice
  | .Load ty => .Load ty
  | .Store ty => .Store ty
  | .PtrAdd ty => .PtrAdd ty
  | .TokOp tp => .TokOp tp
  | .SliceOf ty => .SliceOf ty
  | .FnRef fid => .FnRef fid
  | .Ext k => .Ext k

def coreSrcOpKind (t : Tagged) : SrcOpKind :=
  match t.op with
  | .Wrap _ _ _ | .Cmp _ _ _ | .Widen _ _ _ | .Trunc _ _ _ | .Not _ | .BNot | .Select
  | .Make _ _ | .Get _ | .Tag | .SetField _ | .ArrSplat _
  | .IndexU _ | .UpdateU _ | .Len | .PtrAdd _ | .FnRef _ => .pureTotal
  | .Chk _ _ _ | .Narrow _ _ _ _ | .Index | .Update | .SubSlice => .pureMayTrap
  | .Take _ | .Load _ | .Store _ | .TokOp _ | .SliceOf _ | .Ext _ => .sync

def coreIsPureB (t : Tagged) : Bool :=
  match coreSrcOpKind t with
  | .pureTotal => true
  | .pureMayTrap | .sync => false

def coreSupportsRuleA (t : Tagged) : Bool :=
  match t.op with
  | .Wrap _ _ _ | .Chk _ _ _ | .Cmp _ _ _ | .Widen _ _ _
  | .Trunc _ _ _ | .Narrow _ _ _ _ | .Not _ | .BNot => true
  | _ => false

def coreSupportsRuleB (t : Tagged) : Bool :=
  match t.op with
  | .Wrap b _ _ =>
    match b with
    | .Div | .Rem => false
    | _ => true
  | .Cmp _ _ _ => true
  | .Widen _ wFrom wTo => Nat.ble wFrom.bits wTo.bits
  | .Trunc wFrom wTo _ => Nat.ble wTo.bits wFrom.bits
  | .Not _ | .BNot => true
  | _ => false

def coreCheckPureOpPair (oA oB : Tagged) : Bool :=
  coreOpBeq oA.op oB.op ||
  match oA.op, oB.op with
  | .Chk b sg w, .Wrap b' w' pk =>
    Bin.beq b b' && W.beq w w' && Bool.beq pk.isSigned (Sg.beq sg .S)
  | .Index, .IndexU _ => true
  | .Update, .UpdateU _ => true
  | _, _ => false

def coreCheckSyncOpPair (oA oB : Tagged) : Bool :=
  coreOpBeq oA.op oB.op

def coreLitSym : Val → Option Nat
  | .Word _ n => some n
  | .Bool b => some (if b then 1 else 0)
  | _ => none

def coreCheckLitSortB : ScalarSort → Val → Nat → Bool
  | .word w, .Word w' n, c => W.beq w w' && Nat.beq n c
  | .anyWord, .Word _ n, c => Nat.beq n c
  | .bool, .Bool true, c => Nat.beq c 1
  | .bool, .Bool false, c => Nat.beq c 0
  | _, _, _ => false

def coreValSym : ScalarSort → Val → Nat → Prop
  | .word w, v, n => v = .Word w n
  | .anyWord, v, n => ∃ w2 : W, v = .Word w2 n
  | .bool, v, n => (v = .Bool true ∧ n = 1) ∨ (v = .Bool false ∧ n = 0)

/-- Interior identity invariant for Core-to-Core optimization and instantiation passes. -/
def coreInterior (Wo : Oracle) (X : Exts) (_w : SimWitness) :
    Interior (CoreD Wo X) (CoreD Wo X) where
  valRel := fun vA vB _ => vA = vB
  stRel  := fun _ _ _ _ _ _ s t => s = t
  entry_sound := by
    intro fi fid a0 s0 b0 t0 ⟨absArgs, tr, _, _, hEA, hEB⟩
    simp only [DialectBoundary.entryRepr] at hEA hEB
    rcases hEA with ⟨rfl, rfl, _, _⟩
    rcases hEB with ⟨hB0, hT0, _, _⟩
    subst hB0; subst hT0
    exact ⟨rfl, (ListRel2.eq_iff _ _).mpr rfl⟩
  return_sound := by
    intro fi fid a0 s0 b0 t0 rA s rB t hLenA _ hStEq hRetsEq
    have hREq : rA = rB := (ListRel2.eq_iff rA rB).mp hRetsEq
    subst hREq; subst hStEq
    exact ⟨rA, s, hLenA, ⟨rfl, rfl, hLenA⟩, ⟨rfl, rfl, hLenA⟩⟩
  call_init_sound := by
    intro fi gi fid g ga a0 s0 b0 t0 argsA s argsB t hMatchGa hReqGa hLenGa _ hStEq hArgsRel
    have hArgsEq : argsA = argsB := (ListRel2.eq_iff argsA argsB).mp hArgsRel
    subst hArgsEq; subst hStEq
    rcases hMatchGa with ⟨hGaAr, hGaPre⟩
    rw [hGaAr] at hLenGa
    change evalPreClauses ga.spec.contract.pre argsA s at hReqGa
    rw [hGaPre] at hReqGa
    exact ⟨argsA, s, hLenGa, hReqGa, ⟨rfl, rfl, hLenGa, hReqGa⟩, ⟨rfl, rfl, hLenGa, hReqGa⟩⟩
  call_ret_sound := by
    intro fi gi fid g a0 s0 b0 t0 argsA s argsB t resA s' resB t' _ hOutG
    rcases hOutG with ⟨absRet, tr', _, hRA, hRB⟩
    simp only [DialectBoundary.retRepr] at hRA hRB
    rcases hRA with ⟨rfl, rfl, _⟩
    rcases hRB with ⟨hRB1, hRB2, _⟩
    subst hRB1; subst hRB2
    exact ⟨rfl, (ListRel2.eq_iff _ _).mpr rfl, fun _ _ h => h⟩
  tailcall_ret_sound := by
    intro fi gi fid g a0 s0 b0 t0 argsA s argsB t oA oB hRetAr _ hOutG
    cases oA <;> cases oB <;> try exact hOutG
    next rA s' rB t' =>
    rcases hOutG with ⟨absRet, tr', hLenRet, hRA, hRB⟩
    simp only [DialectBoundary.retRepr] at hRA hRB
    rw [hRetAr] at hLenRet hRA hRB
    exact ⟨absRet, tr', hLenRet, hRA, hRB⟩
  extCall_sound := by
    intro fi fid eid a0 s0 b0 t0 argsA s argsB t _ hStEq hArgsRel
    have hArgsEq : argsA = argsB := (ListRel2.eq_iff argsA argsB).mp hArgsRel
    subst hArgsEq; subst hStEq
    left
    refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, (ListRel2.eq_iff _ _).mpr rfl, fun _ _ h => h⟩
  test_sound := by
    intro vA vB _ b hEq hT; subst hEq; exact hT
  key_sound := by
    intro vA vB _ k hEq hK; subst hEq; exact hK
  fnTarget_sound := by
    intro vA vB _ g hEq hF; subst hEq; exact hF

private theorem evalWrapBin_sign_irrel (b : Bin) (w : W) (pk1 pk2 : PrimKey) (x y : Nat)
    (h : match b with
         | .Div | .Rem | .Shr => pk1.isSigned = pk2.isSigned
         | _ => True) :
    evalWrapBin b w pk1 x y = evalWrapBin b w pk2 x y := by
  cases b <;> simp only [evalWrapBin]
  all_goals try rfl
  · rw [h]
  · rw [h]
  · rw [h]

private theorem evalChkBin_state_indep (b : Bin) (sg : Sg) (w : W) (x y : Nat) (s t : CoreTrace) :
    (∃ vs, evalChkBin b sg w x y .Stuck s = .Next vs s ∧ evalChkBin b sg w x y .Stuck t = .Next vs t) ∨
    (∃ k, evalChkBin b sg w x y .Stuck s = .Trap k ∧ evalChkBin b sg w x y .Stuck t = .Trap k) := by
  cases b <;> cases sg <;> simp only [evalChkBin]
  all_goals
    repeat (first
      | split
      | exact Or.inl ⟨_, rfl, rfl⟩
      | exact Or.inr ⟨_, rfl, rfl⟩)

private theorem coreStepOp_state_indep (X : Exts) (o : Tagged) (args : List Val) (s t : CoreTrace) :
    (coreStepOp X o args s = .Stuck ∧ coreStepOp X o args t = .Stuck) ∨
    (∃ vs, coreStepOp X o args s = .Next vs s ∧ coreStepOp X o args t = .Next vs t) ∨
    (∃ k, coreStepOp X o args s = .Trap k ∧ coreStepOp X o args t = .Trap k) := by
  cases o with | mk op tag =>
  cases op <;> simp only [coreStepOp]
  all_goals
    repeat (first
      | split
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨_, rfl, rfl⟩)
      | (rcases evalChkBin_state_indep _ _ _ _ _ s t with ⟨vs, hs, ht⟩ | ⟨k, hs, ht⟩
         · rw [hs, ht]; exact Or.inr (Or.inl ⟨vs, rfl, rfl⟩)
         · rw [hs, ht]; exact Or.inr (Or.inr ⟨k, rfl, rfl⟩)))

private theorem core_valSymA_det :
    ∀ sc v n1 n2, coreValSym sc v n1 → coreValSym sc v n2 → n1 = n2 := by
  intro sc v n1 n2 h1 h2
  cases sc with
  | word w => subst h1; injection h2
  | anyWord =>
    rcases h1 with ⟨w1, rfl⟩
    rcases h2 with ⟨w2, hEq⟩
    injection hEq
  | bool =>
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨hEq, rfl⟩ | ⟨hEq, rfl⟩ <;>
      first | rfl | nomatch hEq

private theorem core_valSymA_sub :
    ∀ sc1 sc2 v n, sc1.subsumes sc2 = true → coreValSym sc1 v n → coreValSym sc2 v n := by
  intro sc1 sc2 v n hSub hSym
  cases sc1 <;> cases sc2 <;> simp [ScalarSort.subsumes, ScalarSort.beq] at hSub
  · rw [← W.eq_of_beq hSub]; exact hSym
  · exact ⟨_, hSym⟩
  · exact hSym
  · exact hSym

private theorem core_litSymA_sound :
    ∀ sc v c n, coreLitSym v = some c → coreValSym sc v n → n = c := by
  intro sc v c n hLit hSym
  cases sc with
  | word w => subst hSym; simp [coreLitSym] at hLit; exact hLit
  | anyWord => rcases hSym with ⟨w2, rfl⟩; simp [coreLitSym] at hLit; exact hLit
  | bool =>
    rcases hSym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [coreLitSym] at hLit <;> exact hLit

private theorem core_litSymB_sound :
    ∀ sc v c, coreCheckLitSortB sc v c = true → coreValSym sc v c := by
  intro sc v c hChk
  cases sc <;> cases v <;> simp [coreCheckLitSortB] at hChk
  · rw [W.eq_of_beq hChk.1, hChk.2]; rfl
  · subst hChk; exact ⟨_, rfl⟩
  · next b =>
    cases b <;> simp at hChk
    · exact Or.inr ⟨rfl, hChk⟩
    · exact Or.inl ⟨rfl, hChk⟩

private theorem core_valRel_sym (Wo : Oracle) (X : Exts) :
    ∀ w sc vA vB t n,
      (coreInterior Wo X w).valRel vA vB t → coreValSym sc vA n → coreValSym sc vB n := by
  intro _ sc vA vB _ n hEq hSym
  subst hEq; exact hSym

private theorem core_valRel_of_sym (Wo : Oracle) (X : Exts) :
    ∀ w sc vA vB t n,
      sc.isConcrete = true → coreValSym sc vA n → coreValSym sc vB n →
      (coreInterior Wo X w).valRel vA vB t := by
  intro _ sc vA vB _ n hConc hA hB
  cases sc with
  | anyWord => nomatch hConc
  | word w => rw [hA, hB]; rfl
  | bool =>
    rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hB with ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩ <;>
      first | rfl | nomatch hEq

private theorem core_sym_a_sound (Wo : Oracle) (X : Exts) :
    ∀ (oA : (CoreD Wo X).Op) (argsA : List (CoreD Wo X).Val) (s s' : (CoreD Wo X).St)
      (vA : (CoreD Wo X).Val) (argSorts : List ScalarSort) (outSort : ScalarSort),
      coreSupportsRuleA oA = true →
      symOpSorts (SymEnv.ofExts X) (coreOpToSymOp oA.op) = some (argSorts, outSort) →
      (CoreD Wo X).op oA argsA s = .Next [vA] s' →
      ∃ (rawArgs : List Nat) (resNat : Nat),
        ListRel3 coreValSym argSorts argsA rawArgs ∧
        symEvalOp (SymEnv.ofExts X) (coreOpToSymOp oA.op) rawArgs = some resNat ∧
        coreValSym outSort vA resNat := by
    intro oA argsA s s' vA argSorts outSort hSupA hSorts hStep
    cases oA with | mk opA tagA =>
    cases opA <;> simp only [coreSupportsRuleA] at hSupA
    all_goals try contradiction
    · -- Wrap b w pk
      next b w pk =>
      have hStep' : coreStepOp X { op := .Wrap b w pk, tag := tagA } argsA s = .Next [vA] s' := hStep
      simp only [coreStepOp] at hStep'
      cases argsA with
      | nil => contradiction
      | cons v1 rest1 =>
        cases rest1 with
        | nil => cases v1 <;> contradiction
        | cons v2 rest2 =>
          cases rest2 with
          | cons _ _ => cases v1 <;> cases v2 <;> contradiction
          | nil =>
            cases v1 <;> cases v2 <;> try contradiction
            next w1 x w2 y =>
            dsimp only at hStep'
            cases b <;> simp only [coreOpToSymOp] at hSorts hStep' ⊢
            · -- Add
              simp [symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
              cases hw : (W.beq w1 w && W.beq w2 w) <;> simp [hw] at hStep'
              rcases hStep' with ⟨rfl, rfl⟩
              simp [Bool.and_eq_true] at hw
              rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
              exact ⟨[x, y], _, ⟨rfl, rfl, trivial⟩, rfl, rfl⟩
            · -- Sub
              simp [symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
              cases hw : (W.beq w1 w && W.beq w2 w) <;> simp [hw] at hStep'
              rcases hStep' with ⟨rfl, rfl⟩
              simp [Bool.and_eq_true] at hw
              rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
              exact ⟨[x, y], _, ⟨rfl, rfl, trivial⟩, rfl, rfl⟩
            · -- Mul
              simp [symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
              cases hw : (W.beq w1 w && W.beq w2 w) <;> simp [hw] at hStep'
              rcases hStep' with ⟨rfl, rfl⟩
              simp [Bool.and_eq_true] at hw
              rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
              exact ⟨[x, y], _, ⟨rfl, rfl, trivial⟩, rfl, rfl⟩
            · -- Div
              cases hw : (W.beq w1 w && W.beq w2 w)
              · rw [hw] at hStep'; contradiction
              · rw [hw] at hStep'; simp only [ ↓reduceIte ] at hStep'
                simp [Bool.and_eq_true] at hw
                rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
                cases hEv : evalWrapBin .Div w pk x y with
                | none => rw [hEv] at hStep'; contradiction
                | some res =>
                  rw [hEv] at hStep'; simp at hStep'; rcases hStep' with ⟨rfl, rfl⟩
                  cases hSg : pk.isSigned <;> simp [hSg, symOpSorts] at hSorts <;> rcases hSorts with ⟨rfl, rfl⟩
                  · refine ⟨[x, y], res, ⟨rfl, rfl, trivial⟩, ?_, rfl⟩
                    simp only [Bool.false_eq_true, ↓reduceIte, symEvalOp]
                    rw [← hEv]; exact evalWrapBin_sign_irrel .Div w _ pk x y hSg.symm
                  · refine ⟨[x, y], res, ⟨rfl, rfl, trivial⟩, ?_, rfl⟩
                    simp only [↓reduceIte, symEvalOp]
                    rw [← hEv]; exact evalWrapBin_sign_irrel .Div w _ pk x y hSg.symm
            · -- Rem
              cases hw : (W.beq w1 w && W.beq w2 w)
              · rw [hw] at hStep'; contradiction
              · rw [hw] at hStep'; simp only [ ↓reduceIte ] at hStep'
                simp [Bool.and_eq_true] at hw
                rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
                cases hEv : evalWrapBin .Rem w pk x y with
                | none => rw [hEv] at hStep'; contradiction
                | some res =>
                  rw [hEv] at hStep'; simp at hStep'; rcases hStep' with ⟨rfl, rfl⟩
                  cases hSg : pk.isSigned <;> simp [hSg, symOpSorts] at hSorts <;> rcases hSorts with ⟨rfl, rfl⟩
                  · refine ⟨[x, y], res, ⟨rfl, rfl, trivial⟩, ?_, rfl⟩
                    simp only [Bool.false_eq_true, ↓reduceIte, symEvalOp]
                    rw [← hEv]; exact evalWrapBin_sign_irrel .Rem w _ pk x y hSg.symm
                  · refine ⟨[x, y], res, ⟨rfl, rfl, trivial⟩, ?_, rfl⟩
                    simp only [↓reduceIte, symEvalOp]
                    rw [← hEv]; exact evalWrapBin_sign_irrel .Rem w _ pk x y hSg.symm
            · -- And
              simp [symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
              cases hw : (W.beq w1 w && W.beq w2 w) <;> simp [hw] at hStep'
              rcases hStep' with ⟨rfl, rfl⟩
              simp [Bool.and_eq_true] at hw
              rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
              exact ⟨[x, y], _, ⟨rfl, rfl, trivial⟩, rfl, rfl⟩
            · -- Or
              simp [symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
              cases hw : (W.beq w1 w && W.beq w2 w) <;> simp [hw] at hStep'
              rcases hStep' with ⟨rfl, rfl⟩
              simp [Bool.and_eq_true] at hw
              rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
              exact ⟨[x, y], _, ⟨rfl, rfl, trivial⟩, rfl, rfl⟩
            · -- Xor
              simp [symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
              cases hw : (W.beq w1 w && W.beq w2 w) <;> simp [hw] at hStep'
              rcases hStep' with ⟨rfl, rfl⟩
              simp [Bool.and_eq_true] at hw
              rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
              exact ⟨[x, y], _, ⟨rfl, rfl, trivial⟩, rfl, rfl⟩
            · -- Shl
              simp [symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
              cases hw : W.beq w1 w <;> simp [hw] at hStep'
              rcases hStep' with ⟨rfl, rfl⟩
              rw [W.eq_of_beq hw]
              exact ⟨[x, y], _, ⟨rfl, ⟨w2, rfl⟩, trivial⟩, rfl, rfl⟩
            · -- Shr
              cases hw : W.beq w1 w
              · rw [hw] at hStep'; contradiction
              · rw [hw] at hStep'; simp only [ ↓reduceIte ] at hStep'
                rw [W.eq_of_beq hw]
                cases hEv : evalWrapBin .Shr w pk x y with
                | none => rw [hEv] at hStep'; contradiction
                | some res =>
                  rw [hEv] at hStep'; simp at hStep'; rcases hStep' with ⟨rfl, rfl⟩
                  cases hSg : pk.isSigned <;> simp [hSg, symOpSorts] at hSorts <;> rcases hSorts with ⟨rfl, rfl⟩
                  · refine ⟨[x, y], res, ⟨rfl, ⟨w2, rfl⟩, trivial⟩, ?_, rfl⟩
                    simp only [Bool.false_eq_true, ↓reduceIte, symEvalOp]
                    rw [← hEv]; exact evalWrapBin_sign_irrel .Shr w _ pk x y hSg.symm
                  · refine ⟨[x, y], res, ⟨rfl, ⟨w2, rfl⟩, trivial⟩, ?_, rfl⟩
                    simp only [↓reduceIte, symEvalOp]
                    rw [← hEv]; exact evalWrapBin_sign_irrel .Shr w _ pk x y hSg.symm
    · -- Chk b sg w
      next b sg w =>
      have hStep' : coreStepOp X { op := .Chk b sg w, tag := tagA } argsA s = .Next [vA] s' := hStep
      simp only [coreStepOp] at hStep'
      cases argsA with
      | nil => contradiction
      | cons v1 rest1 =>
        cases rest1 with
        | nil => cases v1 <;> contradiction
        | cons v2 rest2 =>
          cases rest2 with
          | cons _ _ => cases v1 <;> cases v2 <;> contradiction
          | nil =>
            cases v1 <;> cases v2 <;> try contradiction
            next w1 x w2 y =>
            dsimp only at hStep'
            let pk : PrimKey := .ArithWrap b sg w
            have hPkSign : pk.isSigned = Sg.beq sg .S := by cases sg <;> rfl
            cases b with
            | Shl =>
              simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
              cases hw : W.beq w1 w
              · rw [hw] at hStep'; contradiction
              · rw [hw] at hStep'; simp only [ ↓reduceIte ] at hStep'
                rw [W.eq_of_beq hw]
                rcases evalChkBin_next_eq_evalWrapBin .Shl sg w pk x y s s' vA hPkSign hStep' with
                  ⟨res, hWrap, rfl, rfl⟩
                refine ⟨[x, y], res, ⟨rfl, ⟨w2, rfl⟩, trivial⟩, ?_, rfl⟩
                simp only [coreOpToSymOp, symEvalOp]
                rw [← hWrap]; exact evalWrapBin_sign_irrel .Shl w _ pk x y trivial
            | Shr =>
              cases hw : W.beq w1 w
              · rw [hw] at hStep'; contradiction
              · rw [hw] at hStep'; simp only [ ↓reduceIte ] at hStep'
                rw [W.eq_of_beq hw]
                rcases evalChkBin_next_eq_evalWrapBin .Shr sg w pk x y s s' vA hPkSign hStep' with
                  ⟨res, hWrap, rfl, rfl⟩
                cases sg <;> simp [coreOpToSymOp, symOpSorts] at hSorts <;> rcases hSorts with ⟨rfl, rfl⟩
                · refine ⟨[x, y], res, ⟨rfl, ⟨w2, rfl⟩, trivial⟩, ?_, rfl⟩
                  simp only [coreOpToSymOp, symEvalOp]; exact hWrap
                · refine ⟨[x, y], res, ⟨rfl, ⟨w2, rfl⟩, trivial⟩, ?_, rfl⟩
                  simp only [coreOpToSymOp, symEvalOp]; exact hWrap
            | Add | Sub | Mul | And | Or | Xor =>
              simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
              cases hw : (W.beq w1 w && W.beq w2 w)
              · rw [hw] at hStep'; contradiction
              · rw [hw] at hStep'; simp only [ ↓reduceIte ] at hStep'
                simp [Bool.and_eq_true] at hw
                rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
                rcases evalChkBin_next_eq_evalWrapBin _ sg w pk x y s s' vA hPkSign hStep' with
                  ⟨res, hWrap, rfl, rfl⟩
                refine ⟨[x, y], res, ⟨rfl, rfl, trivial⟩, ?_, rfl⟩
                simp only [coreOpToSymOp, symEvalOp]
                rw [← hWrap]; exact evalWrapBin_sign_irrel _ w _ pk x y trivial
            | Div =>
              cases hw : (W.beq w1 w && W.beq w2 w)
              · rw [hw] at hStep'; contradiction
              · rw [hw] at hStep'; simp only [ ↓reduceIte ] at hStep'
                simp [Bool.and_eq_true] at hw
                rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
                rcases evalChkBin_next_eq_evalWrapBin .Div sg w pk x y s s' vA hPkSign hStep' with
                  ⟨res, hWrap, rfl, rfl⟩
                cases sg <;> simp [coreOpToSymOp, symOpSorts] at hSorts <;> rcases hSorts with ⟨rfl, rfl⟩
                · refine ⟨[x, y], res, ⟨rfl, rfl, trivial⟩, ?_, rfl⟩
                  simp only [coreOpToSymOp, symEvalOp]; exact hWrap
                · refine ⟨[x, y], res, ⟨rfl, rfl, trivial⟩, ?_, rfl⟩
                  simp only [coreOpToSymOp, symEvalOp]; exact hWrap
            | Rem =>
              cases hw : (W.beq w1 w && W.beq w2 w)
              · rw [hw] at hStep'; contradiction
              · rw [hw] at hStep'; simp only [ ↓reduceIte ] at hStep'
                simp [Bool.and_eq_true] at hw
                rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
                rcases evalChkBin_next_eq_evalWrapBin .Rem sg w pk x y s s' vA hPkSign hStep' with
                  ⟨res, hWrap, rfl, rfl⟩
                cases sg <;> simp [coreOpToSymOp, symOpSorts] at hSorts <;> rcases hSorts with ⟨rfl, rfl⟩
                · refine ⟨[x, y], res, ⟨rfl, rfl, trivial⟩, ?_, rfl⟩
                  simp only [coreOpToSymOp, symEvalOp]; exact hWrap
                · refine ⟨[x, y], res, ⟨rfl, rfl, trivial⟩, ?_, rfl⟩
                  simp only [coreOpToSymOp, symEvalOp]; exact hWrap
    · -- Cmp rel sg w
      next rel sg w =>
      simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
      have hStep' : coreStepOp X { op := .Cmp rel sg w, tag := tagA } argsA s = .Next [vA] s' := hStep
      simp only [coreStepOp] at hStep'
      cases argsA with
      | nil => contradiction
      | cons v1 rest1 =>
        cases rest1 with
        | nil => cases v1 <;> contradiction
        | cons v2 rest2 =>
          cases rest2 with
          | cons _ _ => cases v1 <;> cases v2 <;> contradiction
          | nil =>
            cases v1 <;> cases v2 <;> try contradiction
            next w1 x w2 y =>
            dsimp only at hStep'
            cases hw : (W.beq w1 w && W.beq w2 w) <;> simp [hw] at hStep'
            rcases hStep' with ⟨rfl, rfl⟩
            simp [Bool.and_eq_true] at hw
            rw [W.eq_of_beq hw.1, W.eq_of_beq hw.2]
            refine ⟨[x, y], if evalCmp rel sg w x y then 1 else 0, ⟨rfl, rfl, trivial⟩, rfl, ?_⟩
            cases evalCmp rel sg w x y
            · exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
    · -- Widen sg wFrom wTo
      next sg wFrom wTo =>
      simp only [coreOpToSymOp, symOpSorts, symOpSortsData] at hSorts
      split at hSorts <;> simp at hSorts; rcases hSorts with ⟨rfl, rfl⟩
      have hStep' : coreStepOp X { op := .Widen sg wFrom wTo, tag := tagA } argsA s = .Next [vA] s' := hStep
      simp only [coreStepOp] at hStep'
      cases argsA with
      | nil => contradiction
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ => cases v1 <;> contradiction
        | nil =>
          cases v1 <;> try contradiction
          next w1 x =>
          dsimp only at hStep'
          cases hw : W.beq w1 wFrom
          · rw [hw] at hStep'; contradiction
          · rw [hw] at hStep'; simp only [ ↓reduceIte ] at hStep'
            rw [W.eq_of_beq hw]
            cases hEv : evalWiden sg wFrom wTo x with
            | none => rw [hEv] at hStep'; contradiction
            | some res =>
              rw [hEv] at hStep'; simp at hStep'; rcases hStep' with ⟨rfl, rfl⟩
              exact ⟨[x], res, ⟨rfl, trivial⟩, hEv, rfl⟩
    · -- Trunc wFrom wTo pk
      next wFrom wTo pk =>
      simp only [coreOpToSymOp, symOpSorts, symOpSortsData] at hSorts
      cases hBle : Nat.ble wTo.bits wFrom.bits <;> simp [hBle] at hSorts
      rcases hSorts with ⟨rfl, rfl⟩
      have hStep' : coreStepOp X { op := .Trunc wFrom wTo pk, tag := tagA } argsA s = .Next [vA] s' := hStep
      simp only [coreStepOp] at hStep'
      cases argsA with
      | nil => contradiction
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ => cases v1 <;> contradiction
        | nil =>
          cases v1 <;> try contradiction
          next w1 x =>
          dsimp only at hStep'
          cases hw : W.beq w1 wFrom <;> simp [hw, hBle] at hStep'
          rcases hStep' with ⟨rfl, rfl⟩
          rw [W.eq_of_beq hw]
          refine ⟨[x], _, ⟨rfl, trivial⟩, ?_, rfl⟩
          simp [coreOpToSymOp, symEvalOp, hBle]
    · -- Narrow sg1 w1 sg2 w2
      next sg1 w1 sg2 w2 =>
      simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
      have hStep' : coreStepOp X { op := .Narrow sg1 w1 sg2 w2, tag := tagA } argsA s = .Next [vA] s' := hStep
      simp only [coreStepOp] at hStep'
      cases argsA with
      | nil => contradiction
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ => cases v1 <;> contradiction
        | nil =>
          cases v1 <;> try contradiction
          next wIn x =>
          dsimp only at hStep'
          cases hw : W.beq wIn w1
          · rw [hw] at hStep'; contradiction
          · rw [hw] at hStep'; simp only [ ↓reduceIte ] at hStep'
            rw [W.eq_of_beq hw]
            cases hEv : evalNarrow sg1 w1 sg2 w2 x with
            | none => rw [hEv] at hStep'; contradiction
            | some res =>
              rw [hEv] at hStep'; simp at hStep'; rcases hStep' with ⟨rfl, rfl⟩
              exact ⟨[x], res, ⟨rfl, trivial⟩, hEv, rfl⟩
    · -- Not w
      next w =>
      simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
      have hStep' : coreStepOp X { op := .Not w, tag := tagA } argsA s = .Next [vA] s' := hStep
      simp only [coreStepOp] at hStep'
      cases argsA with
      | nil => contradiction
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ => cases v1 <;> contradiction
        | nil =>
          cases v1 <;> try contradiction
          next w1 x =>
          dsimp only at hStep'
          cases hw : W.beq w1 w <;> simp [hw] at hStep'
          rcases hStep' with ⟨rfl, rfl⟩
          rw [W.eq_of_beq hw]
          exact ⟨[x], _, ⟨rfl, trivial⟩, rfl, rfl⟩
    · -- BNot
      simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
      have hStep' : coreStepOp X { op := .BNot, tag := tagA } argsA s = .Next [vA] s' := hStep
      simp only [coreStepOp] at hStep'
      cases argsA with
      | nil => contradiction
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ => cases v1 <;> contradiction
        | nil =>
          cases v1 <;> try contradiction
          next bv =>
          simp at hStep'; rcases hStep' with ⟨rfl, rfl⟩
          cases bv
          · exact ⟨[0], 1, ⟨Or.inr ⟨rfl, rfl⟩, trivial⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨[1], 0, ⟨Or.inl ⟨rfl, rfl⟩, trivial⟩, rfl, Or.inr ⟨rfl, rfl⟩⟩

private theorem core_sym_b_sound (Wo : Oracle) (X : Exts) :
    ∀ (oB : (CoreD Wo X).Op) (argsB : List (CoreD Wo X).Val) (t : (CoreD Wo X).St)
      (argSorts : List ScalarSort) (outSort : ScalarSort)
      (rawArgs : List Nat) (resNat : Nat),
      coreSupportsRuleB oB = true →
      symOpSorts (SymEnv.ofExts X) (coreOpToSymOp oB.op) = some (argSorts, outSort) →
      ListRel3 coreValSym argSorts argsB rawArgs →
      symEvalOp (SymEnv.ofExts X) (coreOpToSymOp oB.op) rawArgs = some resNat →
      ∃ vB : (CoreD Wo X).Val,
        (CoreD Wo X).op oB argsB t = .Next [vB] t ∧
        coreValSym outSort vB resNat := by
    intro oB argsB t argSorts outSort rawArgs resNat hSupB hSorts hRel3 hEvalOp
    have hWBeqRefl : ∀ w : W, W.beq w w = true := by intro w; cases w <;> rfl
    cases oB with | mk opB tagB =>
    cases opB <;> simp only [coreSupportsRuleB] at hSupB
    all_goals try contradiction
    · -- Wrap b w pk
      next b w pk =>
      cases b <;> simp only at hSupB
      all_goals try contradiction
      · -- Add
        simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
        cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
        next v1 bs1 n1 ns1 =>
        cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
        next v2 bs2 n2 ns2 =>
        cases bs2 <;> cases ns2 <;> try exact False.elim hRel3.2.2
        rcases hRel3 with ⟨rfl, rfl, _⟩
        simp [coreOpToSymOp, symEvalOp] at hEvalOp
        have hWrap : evalWrapBin .Add w pk n1 n2 = some resNat := by
          rw [evalWrapBin_sign_irrel .Add w pk (.ArithWrap .Add .U w) n1 n2 trivial]; exact hEvalOp
        exact ⟨.Word w resNat, by simp [coreStepOp, hWBeqRefl w, hWrap], rfl⟩
      · -- Sub
        simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
        cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
        next v1 bs1 n1 ns1 =>
        cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
        next v2 bs2 n2 ns2 =>
        cases bs2 <;> cases ns2 <;> try exact False.elim hRel3.2.2
        rcases hRel3 with ⟨rfl, rfl, _⟩
        simp [coreOpToSymOp, symEvalOp] at hEvalOp
        have hWrap : evalWrapBin .Sub w pk n1 n2 = some resNat := by
          rw [evalWrapBin_sign_irrel .Sub w pk (.ArithWrap .Sub .U w) n1 n2 trivial]; exact hEvalOp
        exact ⟨.Word w resNat, by simp [coreStepOp, hWBeqRefl w, hWrap], rfl⟩
      · -- Mul
        simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
        cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
        next v1 bs1 n1 ns1 =>
        cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
        next v2 bs2 n2 ns2 =>
        cases bs2 <;> cases ns2 <;> try exact False.elim hRel3.2.2
        rcases hRel3 with ⟨rfl, rfl, _⟩
        simp [coreOpToSymOp, symEvalOp] at hEvalOp
        have hWrap : evalWrapBin .Mul w pk n1 n2 = some resNat := by
          rw [evalWrapBin_sign_irrel .Mul w pk (.ArithWrap .Mul .U w) n1 n2 trivial]; exact hEvalOp
        exact ⟨.Word w resNat, by simp [coreStepOp, hWBeqRefl w, hWrap], rfl⟩
      · -- And
        simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
        cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
        next v1 bs1 n1 ns1 =>
        cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
        next v2 bs2 n2 ns2 =>
        cases bs2 <;> cases ns2 <;> try exact False.elim hRel3.2.2
        rcases hRel3 with ⟨rfl, rfl, _⟩
        simp [coreOpToSymOp, symEvalOp] at hEvalOp
        have hWrap : evalWrapBin .And w pk n1 n2 = some resNat := by
          rw [evalWrapBin_sign_irrel .And w pk (.ArithWrap .And .U w) n1 n2 trivial]; exact hEvalOp
        exact ⟨.Word w resNat, by simp [coreStepOp, hWBeqRefl w, hWrap], rfl⟩
      · -- Or
        simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
        cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
        next v1 bs1 n1 ns1 =>
        cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
        next v2 bs2 n2 ns2 =>
        cases bs2 <;> cases ns2 <;> try exact False.elim hRel3.2.2
        rcases hRel3 with ⟨rfl, rfl, _⟩
        simp [coreOpToSymOp, symEvalOp] at hEvalOp
        have hWrap : evalWrapBin .Or w pk n1 n2 = some resNat := by
          rw [evalWrapBin_sign_irrel .Or w pk (.ArithWrap .Or .U w) n1 n2 trivial]; exact hEvalOp
        exact ⟨.Word w resNat, by simp [coreStepOp, hWBeqRefl w, hWrap], rfl⟩
      · -- Xor
        simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
        cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
        next v1 bs1 n1 ns1 =>
        cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
        next v2 bs2 n2 ns2 =>
        cases bs2 <;> cases ns2 <;> try exact False.elim hRel3.2.2
        rcases hRel3 with ⟨rfl, rfl, _⟩
        simp [coreOpToSymOp, symEvalOp] at hEvalOp
        have hWrap : evalWrapBin .Xor w pk n1 n2 = some resNat := by
          rw [evalWrapBin_sign_irrel .Xor w pk (.ArithWrap .Xor .U w) n1 n2 trivial]; exact hEvalOp
        exact ⟨.Word w resNat, by simp [coreStepOp, hWBeqRefl w, hWrap], rfl⟩
      · -- Shl
        simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
        cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
        next v1 bs1 n1 ns1 =>
        cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
        next v2 bs2 n2 ns2 =>
        cases bs2 <;> cases ns2 <;> try exact False.elim hRel3.2.2
        rcases hRel3 with ⟨rfl, ⟨w2, rfl⟩, _⟩
        simp [coreOpToSymOp, symEvalOp] at hEvalOp
        have hWrap : evalWrapBin .Shl w pk n1 n2 = some resNat := by
          rw [evalWrapBin_sign_irrel .Shl w pk (.ArithWrap .Shl .U w) n1 n2 trivial]; exact hEvalOp
        exact ⟨.Word w resNat, by simp [coreStepOp, hWBeqRefl w, hWrap], rfl⟩
      · -- Shr
        cases hSg : pk.isSigned <;> simp [coreOpToSymOp, hSg, symOpSorts] at hSorts hEvalOp <;>
          rcases hSorts with ⟨rfl, rfl⟩
        · cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
          next v1 bs1 n1 ns1 =>
          cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
          next v2 bs2 n2 ns2 =>
          cases bs2 <;> cases ns2 <;> try exact False.elim hRel3.2.2
          rcases hRel3 with ⟨rfl, ⟨w2, rfl⟩, _⟩
          simp [symEvalOp] at hEvalOp
          have hWrap : evalWrapBin .Shr w pk n1 n2 = some resNat := by
            rw [evalWrapBin_sign_irrel .Shr w pk (.ArithWrap .Shr .U w) n1 n2 hSg]
            exact hEvalOp
          exact ⟨.Word w resNat, by simp [coreStepOp, hWBeqRefl w, hWrap], rfl⟩
        · cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
          next v1 bs1 n1 ns1 =>
          cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
          next v2 bs2 n2 ns2 =>
          cases bs2 <;> cases ns2 <;> try exact False.elim hRel3.2.2
          rcases hRel3 with ⟨rfl, ⟨w2, rfl⟩, _⟩
          simp [symEvalOp] at hEvalOp
          have hWrap : evalWrapBin .Shr w pk n1 n2 = some resNat := by
            rw [evalWrapBin_sign_irrel .Shr w pk (.ArithWrap .Shr .S w) n1 n2 hSg]
            exact hEvalOp
          exact ⟨.Word w resNat, by simp [coreStepOp, hWBeqRefl w, hWrap], rfl⟩
    · -- Cmp
      next rel sg w =>
      simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
      cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
      next v1 bs1 n1 ns1 =>
      cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
      next v2 bs2 n2 ns2 =>
      cases bs2 <;> cases ns2 <;> try exact False.elim hRel3.2.2
      rcases hRel3 with ⟨rfl, rfl, _⟩
      simp [coreOpToSymOp, symEvalOp] at hEvalOp; subst hEvalOp
      refine ⟨.Bool (evalCmp rel sg w n1 n2), by simp [coreStepOp, hWBeqRefl w], ?_⟩
      cases evalCmp rel sg w n1 n2
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · -- Widen
      next sg wFrom wTo =>
      simp [coreOpToSymOp, symOpSorts, symOpSortsData, hSupB] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
      cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
      next v1 bs1 n1 ns1 =>
      cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
      rcases hRel3 with ⟨rfl, _⟩
      simp [coreOpToSymOp, symEvalOp] at hEvalOp
      exact ⟨.Word wTo resNat, by simp [coreStepOp, hWBeqRefl wFrom, hEvalOp], rfl⟩
    · -- Trunc
      next wFrom wTo pk =>
      simp [coreOpToSymOp, symOpSorts, symOpSortsData, hSupB] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
      cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
      next v1 bs1 n1 ns1 =>
      cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
      rcases hRel3 with ⟨rfl, _⟩
      simp [coreOpToSymOp, symEvalOp, hSupB] at hEvalOp; subst hEvalOp
      exact ⟨.Word wTo ((n1 % wFrom.modulus) % wTo.modulus),
             by simp [coreStepOp, hWBeqRefl wFrom, hSupB], rfl⟩
    · -- Not
      next w =>
      simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
      cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
      next v1 bs1 n1 ns1 =>
      cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
      rcases hRel3 with ⟨rfl, _⟩
      simp [coreOpToSymOp, symEvalOp] at hEvalOp; subst hEvalOp
      exact ⟨.Word w (w.maxVal - n1 % w.modulus), by simp [coreStepOp, hWBeqRefl w], rfl⟩
    · -- BNot
      simp [coreOpToSymOp, symOpSorts] at hSorts; rcases hSorts with ⟨rfl, rfl⟩
      cases argsB <;> cases rawArgs <;> try exact False.elim hRel3
      next v1 bs1 n1 ns1 =>
      cases bs1 <;> cases ns1 <;> try exact False.elim hRel3.2
      rcases hRel3.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [coreOpToSymOp, symEvalOp] at hEvalOp <;> subst hEvalOp
      · exact ⟨.Bool false, rfl, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨.Bool true, rfl, Or.inl ⟨rfl, rfl⟩⟩

private theorem core_repr_sound (Wo : Oracle) (X : Exts) :
    ∀ (w : SimWitness),
      ReprLaw (A := CoreD Wo X) (B := CoreD Wo X)
        (coreInterior Wo X) coreSrcOpKind coreCheckPureOpPair coreCheckSyncOpPair coreLitBeq w := by
    intro w
    refine
      { pure_src_step := ?_
        pure_pair_sound := ?_
        sync_pair_sound := ?_
        lit_eq_sound := fun vA vB _ hEq => coreLit_eq_of_beq hEq }
    · -- pure_src_step
      intro oA argsA s hKind hNotStuck
      have hIndep := coreStepOp_state_indep X oA argsA s s
      have hStPres : ∀ res s', coreStepOp X oA argsA s = .Next res s' → s' = s := by
        intro res s' hN
        rcases hIndep with ⟨hS, _⟩ | ⟨vs, hS, _⟩ | ⟨k, hS, _⟩
        · rw [hS] at hN; contradiction
        · rw [hS] at hN; simp at hN; exact hN.2.symm
        · rw [hS] at hN; contradiction
      have hNoEx : coreStepOp X oA argsA s ≠ .Exhausted := by
        intro hE
        rcases hIndep with ⟨hS, _⟩ | ⟨vs, hS, _⟩ | ⟨k, hS, _⟩ <;> (rw [hS] at hE; contradiction)
      refine ⟨?_, hStPres, hNoEx⟩
      intro hPureTot kind
      cases oA with | mk op tag =>
      cases op <;> simp [coreSrcOpKind] at hPureTot
      all_goals
        simp only [coreStepOp]
        repeat (first | split | (intro hT; contradiction))
    · -- pure_pair_sound (only 4 cases, zero 28x28 explosion!)
      intro oA oB argsA argsB vA s t hChk hArgsRel hStepA
      have hArgsEq : argsA = argsB := (ListRel2.eq_iff argsA argsB).mp hArgsRel
      subst hArgsEq
      unfold coreCheckPureOpPair at hChk
      cases hSame : coreOpBeq oA.op oB.op with
      | true =>
        have hOpEq : oA.op = oB.op := coreOp_eq_of_beq hSame
        have hSameOp : coreStepOp X oB argsA s = .Next [vA] s := by
          change coreStepOp X oA argsA s = .Next [vA] s at hStepA
          unfold coreStepOp at hStepA ⊢; rw [← hOpEq]; exact hStepA
        have hStepB : coreStepOp X oB argsA t = .Next [vA] t := by
          rcases coreStepOp_state_indep X oB argsA s t with ⟨hS, _⟩ | ⟨vs, hS, hT⟩ | ⟨k, hS, _⟩
          · rw [hS] at hSameOp; contradiction
          · rw [hS] at hSameOp; simp at hSameOp; rw [← hSameOp]; exact hT
          · rw [hS] at hSameOp; contradiction
        exact ⟨vA, hStepB, rfl⟩
      | false =>
        rw [hSame] at hChk; simp only [Bool.false_or] at hChk
        cases oA with | mk opA tagA =>
        cases oB with | mk opB tagB =>
        cases opA <;> cases opB <;> dsimp only at hChk
        all_goals try contradiction
        · -- Case 2: Chk b sg w -> Wrap b' w' pk
          next b sg wIn b' wOut pk =>
          simp only [Bool.and_eq_true] at hChk
          rcases hChk with ⟨⟨hBinEq, hWEq⟩, hSignBeq⟩
          have hb : b = b' := Bin.eq_of_beq hBinEq
          have hw : wIn = wOut := W.eq_of_beq hWEq
          subst hb; subst hw
          have hSign : pk.isSigned = Sg.beq sg .S := by
            cases h1 : pk.isSigned <;> cases h2 : Sg.beq sg .S <;>
              rw [h1, h2] at hSignBeq <;> first | rfl | contradiction
          have hStepA' : coreStepOp X { op := .Chk b sg wIn, tag := tagA } argsA s = .Next [vA] s := hStepA
          simp only [coreStepOp] at hStepA' ⊢
          cases argsA with
          | nil => contradiction
          | cons v1 r1 =>
            cases r1 with
            | nil => cases v1 <;> contradiction
            | cons v2 r2 =>
              cases r2 with
              | cons _ _ => cases v1 <;> cases v2 <;> contradiction
              | nil =>
                cases v1 <;> cases v2 <;> try contradiction
                next w1 x w2 y =>
                dsimp only at hStepA' ⊢
                have hCondTrue : ∀ {c : Bool} {st : Step Val CoreTrace},
                    (if c = true then st else .Stuck) = .Next [vA] s → c = true ∧ st = .Next [vA] s := by
                  intro c st hc; cases c <;> simp at hc ⊢; exact hc
                rcases hCondTrue hStepA' with ⟨hOkW, hChkStep⟩
                rcases evalChkBin_next_eq_evalWrapBin b sg wIn pk x y s s vA hSign hChkStep with
                  ⟨res, hWrap, rfl, _⟩
                refine ⟨.Word wIn res, ?_, rfl⟩
                rw [hWrap]
                cases b <;> dsimp only at hOkW ⊢ <;> rw [hOkW] <;> rfl
        · -- Case 3: Index -> IndexU pk
          next pk =>
          have hStepA' : coreStepOp X { op := .Index, tag := tagA } argsA s = .Next [vA] s := hStepA
          simp only [coreStepOp] at hStepA' ⊢
          cases argsA with
          | nil => contradiction
          | cons v1 r1 =>
            cases r1 with
            | nil => cases v1 <;> contradiction
            | cons v2 r2 =>
              cases r2 with
              | cons _ _ =>
                cases v1 <;> try contradiction
                cases v2 with
                | Word w2 _ => cases w2 <;> contradiction
                | _ => contradiction
              | nil =>
                cases v1 <;> cases v2 <;> try contradiction
                next elems wIdx idx =>
                cases wIdx <;> try contradiction
                dsimp only at hStepA' ⊢
                cases hLt : natBlt idx elems.size with
                | false => rw [hLt] at hStepA'; contradiction
                | true =>
                  rw [hLt] at hStepA'; simp only [↓reduceIte] at hStepA' ⊢
                  cases hG : elems.get idx with
                  | none => rw [hG] at hStepA'; contradiction
                  | some elemV =>
                    rw [hG] at hStepA'; dsimp only at hStepA' ⊢
                    cases hTok : valHasTokBool elemV with
                    | true => rw [hTok] at hStepA'; contradiction
                    | false =>
                      rw [hTok] at hStepA'; simp at hStepA' ⊢
                      subst hStepA'; rfl
        · -- Case 4: Update -> UpdateU pk
          next pk =>
          have hStepA' : coreStepOp X { op := .Update, tag := tagA } argsA s = .Next [vA] s := hStepA
          simp only [coreStepOp] at hStepA' ⊢
          cases argsA with
          | nil => contradiction
          | cons v1 r1 =>
            cases r1 with
            | nil => cases v1 <;> contradiction
            | cons v2 r2 =>
              cases r2 with
              | nil =>
                cases v1 <;> try contradiction
                cases v2 with
                | Word w2 _ => cases w2 <;> contradiction
                | _ => contradiction
              | cons v3 r3 =>
                cases r3 with
                | cons _ _ =>
                  cases v1 <;> try contradiction
                  cases v2 with
                  | Word w2 _ => cases w2 <;> contradiction
                  | _ => contradiction
                | nil =>
                  cases v1 <;> cases v2 <;> try contradiction
                  next elems wIdx idx =>
                  cases wIdx <;> try contradiction
                  dsimp only at hStepA' ⊢
                  cases hTok : valHasTokBool v3 with
                  | true => rw [hTok] at hStepA'; contradiction
                  | false =>
                    rw [hTok] at hStepA'; simp only [Bool.false_eq_true, ↓reduceIte] at hStepA' ⊢
                    cases hLt : natBlt idx elems.size with
                    | false => rw [hLt] at hStepA'; contradiction
                    | true =>
                      rw [hLt] at hStepA'; simp only [↓reduceIte] at hStepA' ⊢
                      cases hU : elems.upd idx v3 with
                      | none => rw [hU] at hStepA'; contradiction
                      | some elems' =>
                        rw [hU] at hStepA'; simp at hStepA' ⊢
                        subst hStepA'; rfl
    · -- sync_pair_sound (`oA.op = oB.op`, `argsA = argsB`, `s = t` -> 5 lines!)
      intro fi fid a0 s0 b0 t0 oA oB argsA argsB s t hSync hStEq hArgsRel hNotStuck
      have hArgsEq : argsA = argsB := (ListRel2.eq_iff argsA argsB).mp hArgsRel
      have hOpEq : oA.op = oB.op := coreOp_eq_of_beq hSync
      subst hArgsEq; subst hStEq
      have hSameStep : coreStepOp X oB argsA s = coreStepOp X oA argsA s := by
        unfold coreStepOp; rw [hOpEq]
      cases hStep : coreStepOp X oA argsA s with
      | Stuck => exact absurd hStep hNotStuck
      | Next resA s' =>
        left
        refine ⟨resA, s', resA, s', hStep, ?_, rfl, rfl,
                (ListRel2.eq_iff resA resA).mpr rfl, fun _ _ h => h⟩
        change coreStepOp X oB argsA s = .Next resA s'
        rw [hSameStep]; exact hStep
      | Trap kind =>
        right; left
        refine ⟨kind, hStep, ?_⟩
        change coreStepOp X oB argsA s = .Trap kind
        rw [hSameStep]; exact hStep
      | Exhausted =>
        right; right
        refine ⟨hStep, ?_⟩
        change coreStepOp X oB argsA s = .Exhausted
        rw [hSameStep]; exact hStep

/-- Pure computational `SymCorrData` for Core-to-Core transformations (zero proofs). -/
def corr_core_data (Wo : Oracle) (X : Exts) : SymCorrData (CoreD Wo X) (CoreD Wo X) where
  symEnvData      := {}
  mayExhaustB     := false
  sym_a           := fun t => coreOpToSymOp t.op
  sym_b           := fun t => coreOpToSymOp t.op
  opKindA         := coreSrcOpKind
  isPureB         := coreIsPureB
  supportsRuleA   := coreSupportsRuleA
  supportsRuleB   := coreSupportsRuleB
  checkPureOpPair := coreCheckPureOpPair
  checkSyncOpPair := coreCheckSyncOpPair
  litSymA         := coreLitSym
  litSymB         := coreLitSym
  litEq           := coreLitBeq
  checkLitSortB   := coreCheckLitSortB

/-- Pure-data Core-to-Core simulation checker (definitionally equal to `(SimCore Wo X).check_fun`). -/
def sim_check_core (Wo : Oracle) (X : Exts) :
    Fun (CoreD Wo X) → Fun (CoreD Wo X) → MachIface → SimWitness → Tree FunId MachIface → Bool :=
  sim_check_fun (corr_core_data Wo X)

/-- **`corr_core`**:
    Machine-checked `SymCorr` instance for Core-to-Core transformations (CFG restructuring,
    CSE, dead-code elimination, token-region tracking, checked-to-unchecked lowering under
    `NoTrap` citations, and `Rule` rewrites). -/
def corr_core (Wo : Oracle) (X : Exts) : SymCorr (CoreD Wo X) (CoreD Wo X) where
  data  := corr_core_data Wo X
  proof :=
    { symEnv             := SymEnv.ofExts X
      symEnv_eq          := rfl
      mayExhaust_eq      := rfl
      classifyPair_sound := defaultClassifyPair_sound _ _ _ _
      inv                := coreInterior Wo X
      valSymA       := coreValSym
      valSymB       := coreValSym
      valSymA_det   := core_valSymA_det
      valSymA_sub   := core_valSymA_sub
      litSymA_sound := core_litSymA_sound
      litSymB_sound := core_litSymB_sound
      valRel_sym    := core_valRel_sym Wo X
      valRel_of_sym := core_valRel_of_sym Wo X
      sym_a_sound   := core_sym_a_sound Wo X
      sym_b_sound   := core_sym_b_sound Wo X
      repr_sound    := core_repr_sound Wo X }

/-- Canonical Core-to-Core `Checker` instantiated from `Sim` and `corr_core`. -/
def SimCore (Wo : Oracle) (X : Exts) : Checker (CoreD Wo X) (CoreD Wo X) :=
  Sim (corr_core Wo X)

end
end Pcb
