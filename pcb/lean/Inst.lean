/-
  pcb/lean/Inst.lean
  Lean 4.35 metatheory for `inst_check` & `inst_sound`.

  Implements monomorphization, dictionary constant propagation, `CallInd` specialization,
  and affine-offset call inlining (including `Copy::copy` and multi-call basic blocks), fused
  with `wf` checking and linear structural zip comparison against the monomorphized literal `fb`
  (zero symbolic DAG, zero `Tree` building inside the kernel).

  Proves:
  - `substTagged_step_eq`: type substitution preserves `coreStepOp` identically.
  - `inst_sound_fun` & `InstChecker`: per-function backward refinement under `iface_rel`.
  - `inst_sound`: program-level `refines_bwd` under `iface_rel_prog` and `iface_rel_exported`
    across simultaneous type/dictionary instantiation, `CallInd` specialization, and affine
    call inlining.
  - `inst_preserves_wf`: preservation of `wfProg` and `wf`.
  - `inst_maps_notrap`: transport of `no_trap` facts across `InstWitness.siteOrigins` (both
    preserved caller sites and affine-shifted inlined callee sites).

  the kernel data rules:
  - Zero nested inductives (`numNested = 0`), zero `sorry`, zero `axiom`,
    zero `Classical`, zero `partial`/`unsafe`.
-/
import pcb.lean.NoTrap

namespace Pcb
noncomputable section

/-! ## 1. `InstWitness` & `InlineSite` Data Types (`numNested = 0`) -/

/-- Witness record for one inlined direct call site,
    including `Copy::copy` and small/`open` functions:
    - `calleeId` names the callee in the source function table;
    - `blkOff` and `valOff` perform pure affine renaming (`cb ↦ blkOff + cb`,
      `Param k ↦ Param (valOff + k)`);
    - `contBlk` is the continuation block receiving `passthrough ++ callRes`;
    - `siteOff` maps callee trap sites `cs ↦ siteOff + cs`;
    - `deadMask` is the packed bitset of already-consumed linear caller slots `< valOff`
      (replaced by `.Lit .Unit` in `passthrough` so linear `wf` holds). -/
structure InlineSite : Type where
  srcBlk       : Nat
  srcAt        : Nat
  calleeId     : FunId
  blkOff       : Nat
  valOff       : Nat
  contBlk      : Nat
  siteOff      : Nat
  calleeParams : Radix TyIx
  calleeTys    : Radix TyIx
  deadMask     : Nat
  deriving Repr

/-- Per-function witness for `inst_check`:
    - `tyMap` / `paramMap`: type substitution from `fa.spec.types` into `fb.spec.types`;
    - `dictSpecs`: packed source `{ blk, at }` ↦ specialized `FunId` for `CallInd` → `Call (.Direct f)`
      (`#[dict]` calls omitted from `dictSpecs` remain `CallInd`);
    - `inlines`: ordered list of `InlineSite`s consumed sequentially during the walk of `fa.blocks`;
    - `calleeFacts`: cited `NoTrap` facts `{ «fun» := calleeId, site := cs }` for any potentially
      trapping operation inside an inlined callee (`[]` for `Copy::copy`);
    - `siteOrigins`: producer-emitted map `fbSite ↦ origin NoTrap` verified for `inst_maps_notrap`. -/
structure InstWitness : Type where
  tyMap         : Radix TyIx
  paramMap      : Radix TyIx
  dictSpecs     : Tree Nat FunId
  inlines       : List InlineSite
  calleeFacts   : Tree FunId (Tree Nat Bool) := .leaf
  siteOrigins   : Tree Nat NoTrap
  srcPtSite     : Tree Nat Nat := .leaf
  tgtPtSite     : Tree Nat Nat := .leaf
  calleePtSites : Tree FunId (Tree Nat Nat) := .leaf

/-! ## 2. Type Substitution & `substTagged_step_eq` -/

/-- Direct `@List.rec` type-index list substitution (zero `List.brecOn`). -/
def substTyList (tyMap : Radix TyIx) (ts : List TyIx) : Option (List TyIx) :=
  @List.rec TyIx (fun _ => Option (List TyIx))
    (some [])
    (fun t _ ih =>
      match tyMap.get t with
      | none => none
      | some t' =>
        match ih with
        | none => none
        | some ts' => some (t' :: ts'))
    ts

theorem substTyList_length {tyMap : Radix TyIx} :
    ∀ {ts ts' : List TyIx}, substTyList tyMap ts = some ts' → ts'.length = ts.length
  | [], _, h => by simp [substTyList] at h; subst h; rfl
  | t :: rest, _, h => by
    change (match tyMap.get t with
      | none => none
      | some t' => match substTyList tyMap rest with | none => none | some ts' => some (t' :: ts')) = some _ at h
    cases h1 : tyMap.get t with
    | none => rw [h1] at h; nomatch h
    | some t' =>
      rw [h1] at h; dsimp only at h
      cases h2 : substTyList tyMap rest with
      | none => rw [h2] at h; nomatch h
      | some rest' =>
        rw [h2] at h; injection h with hEq; subst hEq
        simp [substTyList_length h2]

/-- Structural `Nat`-valued `Radix` equality (avoids `instDecidableEqRadix` in closed-stream exports). -/
def radixNatBeq (a b : Radix Nat) : Bool :=
  @Radix.rec Nat (fun _ => Radix Nat → Bool)
    (fun y => match y with | .empty => true | _ => false)
    (fun v y => match y with | .leaf v' => Nat.beq v v' | _ => false)
    (fun sz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 y =>
      match y with
      | .node sz' d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 =>
        Nat.beq sz sz' &&
        ih0 d0 && ih1 d1 && ih2 d2 && ih3 d3 &&
        ih4 d4 && ih5 d5 && ih6 d6 && ih7 d7 &&
        ih8 d8 && ih9 d9 && ih10 d10 && ih11 d11 &&
        ih12 d12 && ih13 d13 && ih14 d14 && ih15 d15
      | _ => false)
    a b

/-- Validate one entry `t < srcSpec.types.size` of `tyMap` against `dstSpec`. -/
def checkOneTyEntry (srcSpec dstSpec : FunSpec) (paramMap tyMap : Radix TyIx) (t : Nat) : Bool :=
  match srcSpec.types.get t, tyMap.get t with
  | some srcShape, some t' =>
    natBlt t' dstSpec.types.size &&
    match dstSpec.types.get t' with
    | none => false
    | some dstShape =>
      match srcShape with
      | .Param p =>
        match paramMap.get p with
        | some pTarget => Nat.beq t' pTarget
        | none => false
      | .Unit =>
        (match dstShape with | .Unit => true | _ => false) &&
        Bool.beq (bitsTest srcSpec.linear t) (bitsTest dstSpec.linear t')
      | .Bool =>
        (match dstShape with | .Bool => true | _ => false) &&
        Bool.beq (bitsTest srcSpec.linear t) (bitsTest dstSpec.linear t')
      | .Word w =>
        (match dstShape with | .Word w' => W.beq w w' | _ => false) &&
        Bool.beq (bitsTest srcSpec.linear t) (bitsTest dstSpec.linear t')
      | .Ptr =>
        (match dstShape with | .Ptr => true | _ => false) &&
        Bool.beq (bitsTest srcSpec.linear t) (bitsTest dstSpec.linear t')
      | .Tok =>
        (match dstShape with | .Tok => true | _ => false) &&
        Bool.beq (bitsTest srcSpec.linear t) (bitsTest dstSpec.linear t')
      | .Fn =>
        (match dstShape with | .Fn => true | _ => false) &&
        Bool.beq (bitsTest srcSpec.linear t) (bitsTest dstSpec.linear t')
      | .Arr elem n =>
        (match dstShape, tyMap.get elem with
         | .Arr elem' n', some me => Nat.beq me elem' && Nat.beq n n'
         | _, _ => false) &&
        Bool.beq (bitsTest srcSpec.linear t) (bitsTest dstSpec.linear t')
      | .Slice elem =>
        (match dstShape, tyMap.get elem with
         | .Slice elem', some me => Nat.beq me elem'
         | _, _ => false) &&
        Bool.beq (bitsTest srcSpec.linear t) (bitsTest dstSpec.linear t')
      | .Agg fs =>
        (match dstShape, Radix.mapOpt tyMap.get fs with
         | .Agg fs', some fsMapped => radixNatBeq fsMapped fs'
         | _, _ => false) &&
        Bool.beq (bitsTest srcSpec.linear t) (bitsTest dstSpec.linear t')
  | _, _ => false

def checkTyMapAux (srcSpec dstSpec : FunSpec) (paramMap tyMap : Radix TyIx) : Nat → Bool
  | 0 => true
  | k + 1 =>
    checkOneTyEntry srcSpec dstSpec paramMap tyMap k &&
    checkTyMapAux srcSpec dstSpec paramMap tyMap k

def checkTyMap (srcSpec dstSpec : FunSpec) (paramMap tyMap : Radix TyIx) : Bool :=
  checkTyMapAux srcSpec dstSpec paramMap tyMap srcSpec.types.size

/-- Substitute type indices in a `Tagged` Core operation, preserving canonical `Tok.Cells`
    element `TyIx` on `Load`/`Store`/`SliceOf` so `coreStepOp` is preserved identically. -/
def substTagged (tyMap : Radix TyIx) (t : Tagged) : Option Tagged :=
  match t.op with
  | .Make ty tag =>
    match tyMap.get ty with
    | some ty' => some { op := .Make ty' tag, tag := t.tag }
    | none => none
  | .PtrAdd ty =>
    match tyMap.get ty with
    | some ty' => some { op := .PtrAdd ty', tag := t.tag }
    | none => none
  | .Load ty =>
    match tyMap.get ty with
    | some ty' => if Nat.beq ty' ty then some t else none
    | none => none
  | .Store ty =>
    match tyMap.get ty with
    | some ty' => if Nat.beq ty' ty then some t else none
    | none => none
  | .SliceOf ty =>
    match tyMap.get ty with
    | some ty' => if Nat.beq ty' ty then some t else none
    | none => none
  | _ => some t

/-- Type substitution on `Tagged` preserves `coreStepOp` bit-for-bit on all runtime values. -/
theorem substTagged_step_eq (X : Exts) (tyMap : Radix TyIx) (t t' : Tagged)
    (args : List Val) (s : CoreTrace)
    (hSub : substTagged tyMap t = some t') :
    coreStepOp X t' args s = coreStepOp X t args s := by
  cases t with | mk op tag =>
  cases op <;> simp only [substTagged] at hSub
  all_goals
    try (injection hSub with hEq; subst hEq; rfl)
  · next ty _ =>
    cases hG : tyMap.get ty <;> rw [hG] at hSub <;> dsimp only at hSub
    · nomatch hSub
    · injection hSub with hEq; subst hEq; rfl
  · next ty =>
    cases hG : tyMap.get ty with
    | none => rw [hG] at hSub; nomatch hSub
    | some ty' =>
      rw [hG] at hSub; dsimp only at hSub
      cases hEq : Nat.beq ty' ty with
      | false => rw [hEq] at hSub; nomatch hSub
      | true => rw [hEq] at hSub; injection hSub with hT; subst hT; rfl
  · next ty =>
    cases hG : tyMap.get ty with
    | none => rw [hG] at hSub; nomatch hSub
    | some ty' =>
      rw [hG] at hSub; dsimp only at hSub
      cases hEq : Nat.beq ty' ty with
      | false => rw [hEq] at hSub; nomatch hSub
      | true => rw [hEq] at hSub; injection hSub with hT; subst hT; rfl
  · next ty =>
    cases hG : tyMap.get ty <;> rw [hG] at hSub <;> dsimp only at hSub
    · nomatch hSub
    · injection hSub with hEq; subst hEq; rfl
  · next ty =>
    cases hG : tyMap.get ty with
    | none => rw [hG] at hSub; nomatch hSub
    | some ty' =>
      rw [hG] at hSub; dsimp only at hSub
      cases hEq : Nat.beq ty' ty with
      | false => rw [hEq] at hSub; nomatch hSub
      | true => rw [hEq] at hSub; injection hSub with hT; subst hT; rfl

/-- Check whether `substTagged tyMap tA` produces an operation identical to `tB`. -/
def checkTaggedSubst (tyMap : Radix TyIx) (tA tB : Tagged) : Bool :=
  match substTagged tyMap tA with
  | some tA' => coreOpBeq tA'.op tB.op
  | none => false

theorem checkTaggedSubst_step_eq (X : Exts) (tyMap : Radix TyIx) (tA tB : Tagged)
    (args : List Val) (s : CoreTrace)
    (h : checkTaggedSubst tyMap tA tB = true) :
    coreStepOp X tB args s = coreStepOp X tA args s := by
  unfold checkTaggedSubst at h
  cases hSub : substTagged tyMap tA with
  | none => rw [hSub] at h; nomatch h
  | some tA' =>
    rw [hSub] at h
    have hOpEq : tA'.op = tB.op := coreOp_eq_of_beq h
    have hSame : coreStepOp X tB args s = coreStepOp X tA' args s := by
      unfold coreStepOp; rw [hOpEq]
    rw [hSame]
    exact substTagged_step_eq X tyMap tA tA' args s hSub

/-! ## 3. Intra-Block Dictionary Constant Propagation (`KnownEnv`) -/

def evalKnownOpnd {Wo : Oracle} {X : Exts}
    (np nr : Nat) (known : Radix Val) : Opnd (CoreD Wo X) → Option Val
  | .Param k => if natBlt k np then known.get k else none
  | .Res k   => if natBlt k nr then known.get (np + k) else none
  | .Lit v   => some v

def evalKnownOpnds {Wo : Oracle} {X : Exts} (np nr : Nat) (known : Radix Val) :
    List (Opnd (CoreD Wo X)) → Option (List Val)
  | [] => some []
  | o :: os =>
    match evalKnownOpnd np nr known o, evalKnownOpnds np nr known os with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Update intra-block known dictionary/function values (`Radix Val` + `knownMask : Nat`)
    across total dictionary operations (`.FnRef`, `.Make`, `.Get`). -/
def stepKnownOp {Wo : Oracle} {X : Exts}
    (dKnown np nr : Nat) (known : Radix Val) (knownMask : Nat)
    (tagged : Tagged) (argOpnds : List (Opnd (CoreD Wo X))) : Radix Val × Nat :=
  let slot := np + nr
  match tagged.op with
  | .FnRef fid =>
    match argOpnds with
    | [] => (known.putDepth dKnown slot (.Fn fid), bitsSet knownMask slot)
    | _ => (known, knownMask)
  | .Make _ tag =>
    match evalKnownOpnds np nr known argOpnds with
    | some vals =>
      (known.putDepth dKnown slot (.Agg tag (ValRadix.ofRadix (Radix.ofList vals))),
       bitsSet knownMask slot)
    | none => (known, knownMask)
  | .Get idx =>
    match argOpnds with
    | [aggOp] =>
      match evalKnownOpnd np nr known aggOp with
      | some (.Agg _ fields) =>
        match fields.get idx with
        | some v =>
          if valHasTokBool v then (known, knownMask)
          else (known.putDepth dKnown slot v, bitsSet knownMask slot)
        | none => (known, knownMask)
      | _ => (known, knownMask)
    | _ => (known, knownMask)
  | _ => (known, knownMask)

def KnownEnvSound (dKnown bound : Nat) (known env : Radix Val) (knownMask : Nat) : Prop :=
  Radix.BoundedDepth dKnown known ∧
  (∀ j v, known.get j = some v → j < bound ∧ bitsTest knownMask j = true ∧ env.get j = some v)

theorem knownEnvSound_empty (dKnown bound : Nat) (env : Radix Val) :
    KnownEnvSound dKnown bound .empty env 0 :=
  ⟨Radix.boundedDepth_empty dKnown, fun _ _ h => nomatch h⟩

theorem evalKnownOpnd_sound {Wo : Oracle} {X : Exts}
    {dKnown np nr : Nat} {known env : Radix Val} {knownMask : Nat}
    (hSound : KnownEnvSound dKnown (np + nr) known env knownMask)
    (o : Opnd (CoreD Wo X)) {v : Val}
    (hEv : evalKnownOpnd np nr known o = some v) :
    evalOpnd np nr env o = some v := by
  cases o with
  | Param k =>
    unfold evalKnownOpnd at hEv
    cases hk : natBlt k np <;> simp [hk] at hEv
    exact by simp [evalOpnd, hk, (hSound.2 k v hEv).2.2]
  | Res k =>
    unfold evalKnownOpnd at hEv
    cases hk : natBlt k nr <;> simp [hk] at hEv
    exact by simp [evalOpnd, hk, (hSound.2 (np + k) v hEv).2.2]
  | Lit v0 =>
    injection hEv with hEq
    subst hEq; rfl

theorem evalKnownOpnds_sound {Wo : Oracle} {X : Exts}
    {dKnown np nr : Nat} {known env : Radix Val} {knownMask : Nat}
    (hSound : KnownEnvSound dKnown (np + nr) known env knownMask) :
    ∀ (os : List (Opnd (CoreD Wo X))) {vs : List Val},
      evalKnownOpnds np nr known os = some vs →
      evalOpnds np nr env os = some vs
  | [], _, h => by simp [evalKnownOpnds] at h; subst h; rfl
  | o :: os, _, h => by
    unfold evalKnownOpnds at h
    cases h1 : evalKnownOpnd np nr known o <;>
    cases h2 : evalKnownOpnds np nr known os <;> simp [h1, h2] at h
    subst h
    simp [evalOpnds, evalKnownOpnd_sound hSound o h1, evalKnownOpnds_sound hSound os h2]

/-! ## 4. Affine Operand Renaming & Structural Zip Checkers -/

/-- Exact structural equality on token-free Core operands. -/
def coreOpndBeq {Wo : Oracle} {X : Exts} : Opnd (CoreD Wo X) → Opnd (CoreD Wo X) → Bool
  | .Param a, .Param b => Nat.beq a b
  | .Res a, .Res b => Nat.beq a b
  | .Lit a, .Lit b => coreLitBeq a b
  | _, _ => false

theorem coreOpnd_eq_of_beq {Wo : Oracle} {X : Exts} {a b : Opnd (CoreD Wo X)}
    (h : coreOpndBeq a b = true) : a = b := by
  cases a <;> cases b <;> simp [coreOpndBeq] at h ⊢
  · exact h
  · exact h
  · exact coreLit_eq_of_beq h

/-- Remap a caller operand in a segment starting after `rBase` bound results (`npB = npA + rBase`). -/
@[inline] def remapSegOpnd {D : Dialect} (npA rBase : Nat) : Opnd D → Opnd D
  | .Param k => .Param k
  | .Res r   => if natBlt r rBase then .Param (npA + r) else .Res (r - rBase)
  | .Lit v   => .Lit v

/-- Check that `opA` does not read any dead caller slot in `deadMask` AND `opB == remapSegOpnd npA rBase opA`. -/
def checkSegOpnd {Wo : Oracle} {X : Exts}
    (npA rBase deadMask : Nat) (opA opB : Opnd (CoreD Wo X)) : Bool :=
  let notDead :=
    match opA with
    | .Param k => !bitsTest deadMask k
    | .Res r   => !bitsTest deadMask (npA + r)
    | .Lit _   => true
  notDead && coreOpndBeq (remapSegOpnd npA rBase opA) opB

/-- Direct `@List.rec` segment operand list check (zero `List.brecOn`). -/
def checkSegOpnds {Wo : Oracle} {X : Exts}
    (npA rBase deadMask : Nat) (as_ bs : List (Opnd (CoreD Wo X))) : Bool :=
  @List.rec (Opnd (CoreD Wo X)) (fun _ => List (Opnd (CoreD Wo X)) → Bool)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun a _ ih ys =>
      match ys with
      | [] => false
      | b :: bs =>
        match checkSegOpnd npA rBase deadMask a b with
        | false => false
        | true => ih bs)
    as_ bs

/-- Affine operand shift inside an inlined callee: `Param k ↦ Param (valOff + k)`, `Res r ↦ Res r`. -/
@[inline] def shiftCalleeOpnd {D : Dialect} (valOff : Nat) : Opnd D → Opnd D
  | .Param k => .Param (valOff + k)
  | .Res r   => .Res r
  | .Lit v   => .Lit v

def checkCalleeOpnds {Wo : Oracle} {X : Exts}
    (valOff : Nat) : List (Opnd (CoreD Wo X)) → List (Opnd (CoreD Wo X)) → Bool
  | [], [] => true
  | c :: cs, b :: bs =>
    coreOpndBeq (shiftCalleeOpnd valOff c) b && checkCalleeOpnds valOff cs bs
  | _, _ => false

/-- Check `opnds` begins with `[Param 0, ..., Param (valOff - 1)]` (used on internal callee
    edges and `Return → Jump contBlk`), returning the remaining suffix after `valOff` elements. -/
def stripCalleePassthrough {Wo : Oracle} {X : Exts}
    (valOff : Nat) : Nat → List (Opnd (CoreD Wo X)) → Option (List (Opnd (CoreD Wo X)))
  | 0, rem => some rem
  | remCount + 1, o :: os =>
    let idx := valOff - (remCount + 1)
    if coreOpndBeq o (.Param idx) then
      stripCalleePassthrough valOff remCount os
    else none
  | _ + 1, [] => none

/-- Check `opnds` begins with the `valOff` caller passthrough operands at an `InlineSite`
    jump (`s < npB` ↦ `.Param s`, `npB ≤ s < valOff` ↦ `.Res (s - npB)`, dead `s` ↦ `.Lit .Unit`),
    returning the remaining call-argument suffix. -/
def stripCallerPassthrough {Wo : Oracle} {X : Exts}
    (npB valOff deadMask : Nat) : Nat → List (Opnd (CoreD Wo X)) → Option (List (Opnd (CoreD Wo X)))
  | 0, rem => some rem
  | remCount + 1, o :: os =>
    let s := valOff - (remCount + 1)
    let expected : Opnd (CoreD Wo X) :=
      if bitsTest deadMask s then .Lit .Unit
      else if natBlt s npB then .Param s
      else .Res (s - npB)
    if coreOpndBeq o expected then
      stripCallerPassthrough npB valOff deadMask remCount os
    else none
  | _ + 1, [] => none

/-- Whether a `CoreOp` can produce `.Trap _` in `coreStepOp`. -/
def coreOpCanTrap : CoreOp → Bool
  | .Chk _ _ _ | .Narrow _ _ _ _ | .Index | .Update | .SubSlice => true
  | _ => false

theorem coreStepOp_no_trap_of_canTrap_false (X : Exts) (t : Tagged) (args : List Val) (s : CoreTrace)
    (hFalse : coreOpCanTrap t.op = false) (kind : TrapKind) :
    coreStepOp X t args s ≠ .Trap kind := by
  cases t with | mk op tag =>
  cases op <;> simp [coreOpCanTrap] at hFalse
  all_goals
    dsimp only [coreStepOp]
    repeat' split
    all_goals (intro h; cases h)

/-- O(log |F| + log |sites|) balanced-`Tree` lookup for cited callee `NoTrap` facts. -/
@[inline] def hasNoTrapInTree (facts : Tree FunId (Tree Nat Bool)) (f : FunId) (site : Nat) : Bool :=
  match facts.get f with
  | none => false
  | some siteTree =>
    match siteTree.getNat site with
    | some true => true
    | _ => false

/-- Propositional membership of `nt : NoTrap` in `facts : Tree FunId (Tree Nat Bool)`. -/
def calleeFactIn (facts : Tree FunId (Tree Nat Bool)) (nt : NoTrap) : Prop :=
  hasNoTrapInTree facts nt.«fun» nt.site = true

def checkSiteOrigin (origins : Tree Nat NoTrap) (fbSite : Nat) (origFun : FunId) (origSite : Nat) : Bool :=
  match origins.getNat fbSite with
  | none => true
  | some nt => FunId.beq nt.«fun» origFun && Nat.beq nt.site origSite

/-! ## 5. Inlined Callee Block Zip Checker (`checkInlinedCallee`) -/

def checkCalleeEdge {Wo : Oracle} {X : Exts}
    (fc : Fun (CoreD Wo X)) (fb : Fun (CoreD Wo X)) (site : InlineSite)
    (eC eB : Edge (CoreD Wo X)) : Bool :=
  match fc.blocks.getNat eC.to, fb.blocks.getNat eB.to with
  | some dstC, some dstB =>
    Nat.beq eB.to (site.blkOff + eC.to) &&
    Nat.beq dstB.params.length (site.valOff + dstC.params.length) &&
    Nat.beq eC.args.length dstC.params.length &&
    match stripCalleePassthrough site.valOff site.valOff eB.args with
    | some remArgsB => checkCalleeOpnds site.valOff eC.args remArgsB
    | none => false
  | _, _ => false

def checkCalleeSwitchCases {Wo : Oracle} {X : Exts}
    (fc : Fun (CoreD Wo X)) (fb : Fun (CoreD Wo X)) (site : InlineSite) :
    Tree Nat (Edge (CoreD Wo X)) → Tree Nat (Edge (CoreD Wo X)) → Bool
  | .leaf, .leaf => true
  | .node lC kC eC rC, .node lB kB eB rB =>
    Nat.beq kC kB &&
    checkCalleeSwitchCases fc fb site lC lB &&
    checkCalleeEdge fc fb site eC eB &&
    checkCalleeSwitchCases fc fb site rC rB
  | _, _ => false

def zipCalleeTerm {Wo : Oracle} {X : Exts}
    (fc : Fun (CoreD Wo X)) (fb : Fun (CoreD Wo X)) (site : InlineSite) (callResArity : Nat)
    (termC termB : Term (CoreD Wo X)) : Bool :=
  match termC, termB with
  | .Jump eC, .Jump eB =>
    checkCalleeEdge fc fb site eC eB
  | .Branch condC tC fC, .Branch condB tB fB =>
    coreOpndBeq (shiftCalleeOpnd site.valOff condC) condB &&
    checkCalleeEdge fc fb site tC tB &&
    checkCalleeEdge fc fb site fC fB
  | .Switch scrutC casesC dfltC, .Switch scrutB casesB dfltB =>
    coreOpndBeq (shiftCalleeOpnd site.valOff scrutC) scrutB &&
    checkCalleeEdge fc fb site dfltC dfltB &&
    checkCalleeSwitchCases fc fb site casesC casesB
  | .Return retsC, .Jump eB =>
    Nat.beq eB.to site.contBlk &&
    Nat.beq retsC.length callResArity &&
    match fb.blocks.getNat site.contBlk, stripCalleePassthrough site.valOff site.valOff eB.args with
    | some contBlkB, some remArgsB =>
      Nat.beq contBlkB.params.length (site.valOff + callResArity) &&
      checkCalleeOpnds site.valOff retsC remArgsB
    | _, _ => false
  | _, _ => false

/-- Direct `@List.rec` lockstep zip of inlined callee instructions with O(log N) `lookupSiteFast`,
    O(log N) `hasNoTrapInTree`, and O(log N) `(fa.sites.getNat mappedSite).isNone`. -/
def zipCalleeInsts {Wo : Oracle} {X : Exts}
    (fa fc fb : Fun (CoreD Wo X)) (w : InstWitness) (callees : Tree FunId MachIface)
    (cPtSite : Tree Nat Nat)
    (site : InlineSite) (callResArity cbId : Nat)
    (termC termB : Term (CoreD Wo X))
    (cAt : Nat)
    (remC remB : List (Inst (CoreD Wo X) × List TyIx)) : Bool :=
  @List.rec (Inst (CoreD Wo X) × List TyIx)
    (fun _ => Nat → List (Inst (CoreD Wo X) × List TyIx) → Bool)
    (fun _ rb =>
      match rb with
      | [] => zipCalleeTerm fc fb site callResArity termC termB
      | _ :: _ => false)
    (fun headC _ ih cAt rb =>
      match headC, rb with
      | (instC, resTysC), (instB, resTysB) :: restB =>
        (match substTyList site.calleeTys resTysC with
         | some mappedTys => natListBeq mappedTys resTysB
         | none => false) &&
        let restOk := ih (cAt + 1) restB
        match instC, instB with
        | .Op taggedC argsC, .Op taggedB argsB =>
          checkTaggedSubst site.calleeTys taggedC taggedB &&
          checkCalleeOpnds site.valOff argsC argsB &&
          (if coreOpCanTrap taggedC.op then
             match lookupSiteFast fc.sites cPtSite { blk := cbId, «at» := cAt },
                   lookupSiteFast fb.sites w.tgtPtSite { blk := site.blkOff + cbId, «at» := cAt } with
             | some cSite, some bSite =>
               let mappedSite := site.siteOff + cSite
               Nat.beq bSite mappedSite &&
               hasNoTrapInTree w.calleeFacts site.calleeId cSite &&
               (fa.sites.getNat mappedSite).isNone &&
               checkSiteOrigin w.siteOrigins mappedSite site.calleeId cSite
             | _, _ => false
           else true) &&
          restOk
        | .Call (.Direct gC) argsC, .Call (.Direct gB) argsB =>
          FunId.beq gC gB &&
          (match callees.get gC with
           | some gi => Nat.beq argsC.length gi.arity && Nat.beq resTysC.length gi.retArity
           | none => false) &&
          checkCalleeOpnds site.valOff argsC argsB &&
          restOk
        | .Call (.Extern eC) argsC, .Call (.Extern eB) argsB =>
          ExternId.beq eC eB &&
          checkCalleeOpnds site.valOff argsC argsB &&
          restOk
        | .CallInd fnC argsC, .CallInd fnB argsB =>
          coreOpndBeq (shiftCalleeOpnd site.valOff fnC) fnB &&
          checkCalleeOpnds site.valOff argsC argsB &&
          restOk
        | _, _ => false
      | _, [] => false)
    remC cAt remB

private theorem zipCalleeInsts_nil {Wo : Oracle} {X : Exts}
    (fa fc fb : Fun (CoreD Wo X)) (w : InstWitness) (callees : Tree FunId MachIface)
    (cPtSite : Tree Nat Nat) (site : InlineSite) (callResArity cbId : Nat)
    (termC termB : Term (CoreD Wo X)) (cAt : Nat) :
    zipCalleeInsts fa fc fb w callees cPtSite site callResArity cbId termC termB cAt [] [] =
      zipCalleeTerm fc fb site callResArity termC termB := rfl

private theorem zipCalleeInsts_cons {Wo : Oracle} {X : Exts}
    (fa fc fb : Fun (CoreD Wo X)) (w : InstWitness) (callees : Tree FunId MachIface)
    (cPtSite : Tree Nat Nat) (site : InlineSite) (callResArity cbId : Nat)
    (termC termB : Term (CoreD Wo X)) (cAt : Nat)
    (instC : Inst (CoreD Wo X)) (resTysC : List TyIx) (restC : List (Inst (CoreD Wo X) × List TyIx))
    (instB : Inst (CoreD Wo X)) (resTysB : List TyIx) (restB : List (Inst (CoreD Wo X) × List TyIx)) :
    zipCalleeInsts fa fc fb w callees cPtSite site callResArity cbId termC termB cAt
      ((instC, resTysC) :: restC) ((instB, resTysB) :: restB) =
      ((match substTyList site.calleeTys resTysC with
        | some mappedTys => natListBeq mappedTys resTysB
        | none => false) &&
       let restOk := zipCalleeInsts fa fc fb w callees cPtSite site callResArity cbId termC termB (cAt + 1) restC restB
       match instC, instB with
       | .Op taggedC argsC, .Op taggedB argsB =>
         checkTaggedSubst site.calleeTys taggedC taggedB &&
         checkCalleeOpnds site.valOff argsC argsB &&
         (if coreOpCanTrap taggedC.op then
            match lookupSiteFast fc.sites cPtSite { blk := cbId, «at» := cAt },
                  lookupSiteFast fb.sites w.tgtPtSite { blk := site.blkOff + cbId, «at» := cAt } with
            | some cSite, some bSite =>
              let mappedSite := site.siteOff + cSite
              Nat.beq bSite mappedSite &&
              hasNoTrapInTree w.calleeFacts site.calleeId cSite &&
              (fa.sites.getNat mappedSite).isNone &&
              checkSiteOrigin w.siteOrigins mappedSite site.calleeId cSite
            | _, _ => false
          else true) &&
         restOk
       | .Call (.Direct gC) argsC, .Call (.Direct gB) argsB =>
         FunId.beq gC gB &&
         (match callees.get gC with
          | some gi => Nat.beq argsC.length gi.arity && Nat.beq resTysC.length gi.retArity
          | none => false) &&
         checkCalleeOpnds site.valOff argsC argsB &&
         restOk
       | .Call (.Extern eC) argsC, .Call (.Extern eB) argsB =>
         ExternId.beq eC eB &&
         checkCalleeOpnds site.valOff argsC argsB &&
         restOk
       | .CallInd fnC argsC, .CallInd fnB argsB =>
         coreOpndBeq (shiftCalleeOpnd site.valOff fnC) fnB &&
         checkCalleeOpnds site.valOff argsC argsB &&
         restOk
       | _, _ => false) := rfl

def checkInlinedCalleeBlock {Wo : Oracle} {X : Exts}
    (fa fc fb : Fun (CoreD Wo X)) (w : InstWitness) (callees : Tree FunId MachIface)
    (cPtSite : Tree Nat Nat)
    (site : InlineSite) (callResArity cbId : Nat) (cBlk : Block (CoreD Wo X)) : Bool :=
  let bTgt := site.blkOff + cbId
  (!Nat.beq bTgt site.contBlk) &&
  match fb.blocks.getNat bTgt with
  | none => false
  | some blkB =>
    Nat.beq blkB.params.length (site.valOff + cBlk.params.length) &&
    zipCalleeInsts fa fc fb w callees cPtSite site callResArity cbId cBlk.term blkB.term 0 cBlk.body blkB.body

/-- Validate all blocks of inlined callee `fc` at `site` via direct `@Tree.rec`, marking each
    `site.blkOff + cbId` fresh in packed `Nat` bitset `vis` (zero `Radix.putDepth`). -/
def markAndCheckCalleeTree {Wo : Oracle} {X : Exts}
    (fa fc fb : Fun (CoreD Wo X)) (w : InstWitness) (callees : Tree FunId MachIface)
    (cPtSite : Tree Nat Nat) (site : InlineSite) (callResArity : Nat)
    (t : Tree Nat (Block (CoreD Wo X))) (vis cnt : Nat) : Option (Nat × Nat) :=
  @Tree.rec Nat (Block (CoreD Wo X)) (fun _ => Nat → Nat → Option (Nat × Nat))
    (fun vis cnt => some (vis, cnt))
    (fun _ cbId cBlk _ ihL ihR vis cnt =>
      match ihL vis cnt with
      | none => none
      | some (vis1, cnt1) =>
        let bTgt := site.blkOff + cbId
        if bitsTest vis1 bTgt then none
        else if checkInlinedCalleeBlock fa fc fb w callees cPtSite site callResArity cbId cBlk then
          ihR (bitsSet vis1 bTgt) (cnt1 + 1)
        else none)
    t vis cnt

private theorem markAndCheckCalleeTree_node {Wo : Oracle} {X : Exts}
    (fa fc fb : Fun (CoreD Wo X)) (w : InstWitness) (callees : Tree FunId MachIface)
    (cPtSite : Tree Nat Nat) (site : InlineSite) (callResArity : Nat)
    (l : Tree Nat (Block (CoreD Wo X))) (cbId : Nat) (cBlk : Block (CoreD Wo X))
    (r : Tree Nat (Block (CoreD Wo X))) (vis cnt : Nat) :
    markAndCheckCalleeTree fa fc fb w callees cPtSite site callResArity (.node l cbId cBlk r) vis cnt =
      (match markAndCheckCalleeTree fa fc fb w callees cPtSite site callResArity l vis cnt with
       | none => none
       | some (vis1, cnt1) =>
         let bTgt := site.blkOff + cbId
         if bitsTest vis1 bTgt then none
         else if checkInlinedCalleeBlock fa fc fb w callees cPtSite site callResArity cbId cBlk then
           markAndCheckCalleeTree fa fc fb w callees cPtSite site callResArity r (bitsSet vis1 bTgt) (cnt1 + 1)
         else none) := rfl

def checkInlinedCallee {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (fa fb : Fun (CoreD Wo X)) (w : InstWitness) (callees : Tree FunId MachIface)
    (site : InlineSite) (numCallArgs callResArity : Nat)
    (vis cnt : Nat) : Option (Fun (CoreD Wo X) × Tree Nat Nat × Nat × Nat) :=
  match inlined.get site.calleeId, w.calleePtSites.get site.calleeId with
  | some fc, some cPtSite =>
    if checkTyMap fc.spec fb.spec site.calleeParams site.calleeTys &&
       Nat.beq numCallArgs fc.arity &&
       (match fc.blocks.getNat fc.entry with
        | some entryC => Nat.beq entryC.params.length fc.arity
        | none => false) then
      match markAndCheckCalleeTree fa fc fb w callees cPtSite site callResArity fc.blocks vis cnt with
      | some (vis', cnt') => some (fc, cPtSite, vis', cnt')
      | none => none
    else none
  | _, _ => none

/-! ## 6. Caller Block & Segment Zip Checker (`zipCallerSeg`, `walkCallerBlocks`, `inst_check`) -/

def checkCallerEdge {Wo : Oracle} {X : Exts}
    (fa fb : Fun (CoreD Wo X)) (npA rBase deadMask : Nat)
    (eA eB : Edge (CoreD Wo X)) : Bool :=
  Nat.beq eA.to eB.to &&
  match fa.blocks.getNat eA.to, fb.blocks.getNat eB.to with
  | some dstA, some dstB =>
    Nat.beq dstA.params.length dstB.params.length &&
    Nat.beq eA.args.length dstA.params.length &&
    checkSegOpnds npA rBase deadMask eA.args eB.args
  | _, _ => false

def checkCallerSwitchCases {Wo : Oracle} {X : Exts}
    (fa fb : Fun (CoreD Wo X)) (npA rBase deadMask : Nat) :
    Tree Nat (Edge (CoreD Wo X)) → Tree Nat (Edge (CoreD Wo X)) → Bool
  | .leaf, .leaf => true
  | .node lA kA eA rA, .node lB kB eB rB =>
    Nat.beq kA kB &&
    checkCallerSwitchCases fa fb npA rBase deadMask lA lB &&
    checkCallerEdge fa fb npA rBase deadMask eA eB &&
    checkCallerSwitchCases fa fb npA rBase deadMask rA rB
  | _, _ => false

def zipCallerTerm {Wo : Oracle} {X : Exts}
    (fa fb : Fun (CoreD Wo X)) (fi : MachIface) (w : InstWitness) (callees : Tree FunId MachIface)
    (_bSrc _srcAt _bTgt _tgtAt npA rBase deadMask : Nat)
    (termA termB : Term (CoreD Wo X)) : Bool :=
  match termA, termB with
  | .Jump eA, .Jump eB =>
    checkCallerEdge fa fb npA rBase deadMask eA eB
  | .Branch condA tA fA, .Branch condB tB fB =>
    checkSegOpnd npA rBase deadMask condA condB &&
    checkCallerEdge fa fb npA rBase deadMask tA tB &&
    checkCallerEdge fa fb npA rBase deadMask fA fB
  | .Switch scrutA casesA dfltA, .Switch scrutB casesB dfltB =>
    checkSegOpnd npA rBase deadMask scrutA scrutB &&
    checkCallerEdge fa fb npA rBase deadMask dfltA dfltB &&
    checkCallerSwitchCases fa fb npA rBase deadMask casesA casesB
  | .TailCall (.Direct gA) argsA, .TailCall (.Direct gB) argsB =>
    FunId.beq gA gB &&
    (match callees.get gA with
     | some gi => Nat.beq argsA.length gi.arity && Nat.beq gi.retArity fi.retArity
     | none => false) &&
    checkSegOpnds npA rBase deadMask argsA argsB
  | .Return retsA, .Return retsB =>
    Nat.beq retsA.length fi.retArity &&
    checkSegOpnds npA rBase deadMask retsA retsB
  | .Trap codeA, .Trap codeB =>
    TrapCode.beq codeA codeB &&
    (match fb.sites.getNat codeB.site with
     | some _ => checkSiteOrigin w.siteOrigins codeB.site codeA.«fun» codeA.site
     | none => true)
  | _, _ => false

/-- Non-recursive normal-instruction lockstep helper called by `zipCallerSeg.go` (zero `WellFounded.fix`). -/
def zipCallerSegStep {Wo : Oracle} {X : Exts}
    (fa fb : Fun (CoreD Wo X)) (w : InstWitness) (callees : Tree FunId MachIface)
    (bSrc dKnown npA : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Radix Val → Nat →
         Term (CoreD Wo X) → List (Inst (CoreD Wo X) × List TyIx) →
         List InlineSite → Nat → Nat → Option (List InlineSite × Nat × Nat))
    (instA : Inst (CoreD Wo X)) (resTysA : List TyIx)
    (srcAt nrA rBase deadMask bTgt tgtAt : Nat)
    (known : Radix Val) (knownMask : Nat)
    (termB : Term (CoreD Wo X)) (remB : List (Inst (CoreD Wo X) × List TyIx))
    (remInl : List InlineSite) (vis cnt : Nat) :
    Option (List InlineSite × Nat × Nat) :=
  match remB with
  | [] => none
  | (instB, resTysB) :: restB =>
    let tysOk :=
      match substTyList w.tyMap resTysA with
      | some mapped => natListBeq mapped resTysB
      | none => false
    if !tysOk then none
    else
      match instA, instB with
      | .Op taggedA argsA, .Op taggedB argsB =>
        let siteOk :=
          if coreOpCanTrap taggedA.op then
            match lookupSiteFast fa.sites w.srcPtSite { blk := bSrc, «at» := srcAt },
                  lookupSiteFast fb.sites w.tgtPtSite { blk := bTgt, «at» := tgtAt } with
            | some sA, some sB =>
              Nat.beq sA sB &&
              (match w.siteOrigins.getNat sB with
               | none => true
               | some nt => Nat.beq nt.site sA)
            | _, _ => false
          else true
        if checkTaggedSubst w.tyMap taggedA taggedB &&
           checkSegOpnds npA rBase deadMask argsA argsB &&
           siteOk then
          let (known', mask') :=
            if Nat.beq resTysA.length 1 then
              stepKnownOp dKnown npA nrA known knownMask taggedA argsA
            else (known, knownMask)
          k (Nat.add srcAt 1) (Nat.add nrA resTysA.length) rBase deadMask bTgt (Nat.add tgtAt 1)
            known' mask' termB restB remInl vis cnt
        else none
      | .Call (.Direct gA) argsA, .Call (.Direct gB) argsB =>
        let calleeOk :=
          FunId.beq gA gB &&
          match callees.get gA with
          | some gi => Nat.beq argsA.length gi.arity && Nat.beq resTysA.length gi.retArity
          | none => false
        if calleeOk && checkSegOpnds npA rBase deadMask argsA argsB then
          k (Nat.add srcAt 1) (Nat.add nrA resTysA.length) rBase deadMask bTgt (Nat.add tgtAt 1)
            known knownMask termB restB remInl vis cnt
        else none
      | .Call (.Extern eA) argsA, .Call (.Extern eB) argsB =>
        if ExternId.beq eA eB &&
           optNatBeq (lookupSiteFast fa.sites w.srcPtSite { blk := bSrc, «at» := srcAt })
                     (lookupSiteFast fb.sites w.tgtPtSite { blk := bTgt, «at» := tgtAt }) &&
           checkSegOpnds npA rBase deadMask argsA argsB then
          k (Nat.add srcAt 1) (Nat.add nrA resTysA.length) rBase deadMask bTgt (Nat.add tgtAt 1)
            known knownMask termB restB remInl vis cnt
        else none
      | .CallInd fnA argsA, .Call (.Direct gB) argsB =>
        -- Dictionary / capability `CallInd` specialization!
        let specOk :=
          match w.dictSpecs.getNat (packPt { blk := bSrc, «at» := srcAt }),
                evalKnownOpnd npA nrA known fnA,
                callees.get gB with
          | some specFid, some (.Fn knownFid), some gi =>
            FunId.beq specFid gB &&
            FunId.beq knownFid gB &&
            Nat.beq argsA.length gi.arity &&
            Nat.beq resTysA.length gi.retArity
          | _, _, _ => false
        if specOk && checkSegOpnds npA rBase deadMask argsA argsB then
          k (Nat.add srcAt 1) (Nat.add nrA resTysA.length) rBase deadMask bTgt (Nat.add tgtAt 1)
            known knownMask termB restB remInl vis cnt
        else none
      | .CallInd fnA argsA, .CallInd fnB argsB =>
        -- Unspecialized `#[dict]` / capability `CallInd`
        if (w.dictSpecs.getNat (packPt { blk := bSrc, «at» := srcAt })).isNone &&
           checkSegOpnd npA rBase deadMask fnA fnB &&
           checkSegOpnds npA rBase deadMask argsA argsB then
          k (Nat.add srcAt 1) (Nat.add nrA resTysA.length) rBase deadMask bTgt (Nat.add tgtAt 1)
            known knownMask termB restB remInl vis cnt
        else none
      | _, _ => none

/-- Factored inline-site step helper for `zipCallerSeg.go` (keeps `@List.rec` minor premise tiny). -/
def zipCallerSegInline {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (fa fb : Fun (CoreD Wo X)) (w : InstWitness) (callees : Tree FunId MachIface)
    (npA : Nat)
    (ih : Nat → Nat → Nat → Nat → Nat → Nat → Radix Val → Nat →
      Term (CoreD Wo X) → List (Inst (CoreD Wo X) × List TyIx) →
      List InlineSite → Nat → Nat → Option (List InlineSite × Nat × Nat))
    (instA : Inst (CoreD Wo X)) (resTysA : List TyIx)
    (site : InlineSite) (tailInl : List InlineSite)
    (srcAt nrA rBase deadMask : Nat)
    (known : Radix Val) (knownMask : Nat)
    (termB : Term (CoreD Wo X)) (remB : List (Inst (CoreD Wo X) × List TyIx))
    (vis cnt : Nat) :
    Option (List InlineSite × Nat × Nat) :=
  match instA, remB, termB with
  | .Call (.Direct cid) callArgsA, [], .Jump jmpEdge =>
    if FunId.beq cid site.calleeId &&
       Nat.beq site.valOff (npA + nrA) &&
       bitsSubset deadMask site.deadMask &&
       bitsDisjoint site.deadMask knownMask &&
       !bitsTest vis site.contBlk then
      match checkInlinedCallee inlined fa fb w callees site
              callArgsA.length resTysA.length vis cnt,
            fb.blocks.getNat site.contBlk,
            stripCallerPassthrough (npA + rBase) (npA + nrA) site.deadMask (npA + nrA) jmpEdge.args with
      | some (fc, _, vis1, cnt1), some contBlkB, some remJmpArgsB =>
        if !bitsTest vis1 site.contBlk &&
           Nat.beq jmpEdge.to (site.blkOff + fc.entry) &&
           Nat.beq contBlkB.params.length (npA + nrA + resTysA.length) &&
           checkSegOpnds npA rBase deadMask callArgsA remJmpArgsB then
          let rBase' := nrA + resTysA.length
          let vis2 := bitsSet vis1 site.contBlk
          ih (srcAt + 1) rBase' rBase' site.deadMask site.contBlk 0
            known knownMask contBlkB.term contBlkB.body tailInl vis2 (cnt1 + 1)
        else none
      | _, _, _ => none
    else none
  | _, _, _ => none

/-- Direct `@List.rec` caller segment walker carrying exact `tgtAt` alongside `srcAt` and
    packed `Nat` `vis` bitset (zero mutual `where` / zero `WellFounded.fix`). -/
def zipCallerSeg.go {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (fa fb : Fun (CoreD Wo X)) (fi : MachIface) (w : InstWitness) (callees : Tree FunId MachIface)
    (bSrc dKnown npA : Nat) (termA : Term (CoreD Wo X))
    (remA : List (Inst (CoreD Wo X) × List TyIx))
    (srcAt nrA rBase deadMask bTgt tgtAt : Nat)
    (known : Radix Val) (knownMask : Nat)
    (termB : Term (CoreD Wo X)) (remB : List (Inst (CoreD Wo X) × List TyIx))
    (remInl : List InlineSite) (vis cnt : Nat) :
    Option (List InlineSite × Nat × Nat) :=
  @List.rec (Inst (CoreD Wo X) × List TyIx)
    (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Radix Val → Nat →
      Term (CoreD Wo X) → List (Inst (CoreD Wo X) × List TyIx) →
      List InlineSite → Nat → Nat → Option (List InlineSite × Nat × Nat))
    (fun srcAt _nrA rBase deadMask bTgt tgtAt _known _knownMask termB remB remInl vis cnt =>
      match remB with
      | [] =>
        if zipCallerTerm fa fb fi w callees bSrc srcAt bTgt tgtAt npA rBase deadMask termA termB then
          some (remInl, vis, cnt)
        else none
      | _ :: _ => none)
    (fun headA _restA ih srcAt nrA rBase deadMask bTgt tgtAt known knownMask termB remB remInl vis cnt =>
      let (instA, resTysA) := headA
      match remInl with
      | site :: tailInl =>
        if Nat.beq site.srcBlk bSrc && Nat.beq site.srcAt srcAt then
          zipCallerSegInline inlined fa fb w callees npA ih instA resTysA site tailInl
            srcAt nrA rBase deadMask known knownMask termB remB vis cnt
        else
          zipCallerSegStep fa fb w callees bSrc dKnown npA ih
            instA resTysA srcAt nrA rBase deadMask bTgt tgtAt
            known knownMask termB remB remInl vis cnt
      | [] =>
        zipCallerSegStep fa fb w callees bSrc dKnown npA ih
          instA resTysA srcAt nrA rBase deadMask bTgt tgtAt
          known knownMask termB remB [] vis cnt)
    remA srcAt nrA rBase deadMask bTgt tgtAt known knownMask termB remB remInl vis cnt

/-- Proof-compatibility alias for `zipCallerSegStep` applied to `zipCallerSeg.go restA`. -/
def zipCallerSeg.stepNormal {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (fa fb : Fun (CoreD Wo X)) (fi : MachIface) (w : InstWitness) (callees : Tree FunId MachIface)
    (bSrc dKnown npA : Nat) (termA : Term (CoreD Wo X))
    (instA : Inst (CoreD Wo X)) (resTysA : List TyIx)
    (restA : List (Inst (CoreD Wo X) × List TyIx))
    (srcAt nrA rBase deadMask bTgt tgtAt : Nat)
    (known : Radix Val) (knownMask : Nat)
    (termB : Term (CoreD Wo X)) (remB : List (Inst (CoreD Wo X) × List TyIx))
    (remInl : List InlineSite) (vis cnt : Nat) :
    Option (List InlineSite × Nat × Nat) :=
  zipCallerSegStep fa fb w callees bSrc dKnown npA
    (zipCallerSeg.go inlined fa fb fi w callees bSrc dKnown npA termA restA)
    instA resTysA srcAt nrA rBase deadMask bTgt tgtAt
    known knownMask termB remB remInl vis cnt

def checkCallerBlock {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (fa fb : Fun (CoreD Wo X)) (fi : MachIface) (w : InstWitness) (callees : Tree FunId MachIface)
    (bSrc : Nat) (blkA : Block (CoreD Wo X))
    (remInl : List InlineSite) (vis cnt : Nat) :
    Option (List InlineSite × Nat × Nat) :=
  if bitsTest vis bSrc then none
  else
    match fb.blocks.getNat bSrc, substTyList w.tyMap blkA.params with
    | some blkB, some substParams =>
      if natListBeq substParams blkB.params then
        let totalA := Nat.add blkA.params.length (countBlockRes blkA.body)
        let dKnown := Radix.depthFor totalA
        let vis1 := bitsSet vis bSrc
        zipCallerSeg.go inlined fa fb fi w callees bSrc dKnown blkA.params.length blkA.term
          blkA.body 0 0 0 0 bSrc 0 .empty 0 blkB.term blkB.body remInl vis1 (Nat.add cnt 1)
      else none
    | _, _ => none

/-- Direct `@Tree.rec` in-order walk over `fa.blocks` with packed `Nat` `vis` bitset. -/
def walkCallerBlocks {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (fa fb : Fun (CoreD Wo X)) (fi : MachIface) (w : InstWitness) (callees : Tree FunId MachIface)
    (t : Tree Nat (Block (CoreD Wo X))) (remInl : List InlineSite) (vis cnt : Nat) :
    Option (List InlineSite × Nat × Nat) :=
  @Tree.rec Nat (Block (CoreD Wo X))
    (fun _ => List InlineSite → Nat → Nat → Option (List InlineSite × Nat × Nat))
    (fun ri v c => some (ri, v, c))
    (fun _ bSrc blkA _ ihL ihR ri v c =>
      match ihL ri v c with
      | none => none
      | some (rem1, vis1, cnt1) =>
        match checkCallerBlock inlined fa fb fi w callees bSrc blkA rem1 vis1 cnt1 with
        | none => none
        | some (rem2, vis2, cnt2) => ihR rem2 vis2 cnt2)
    t remInl vis cnt

private theorem walkCallerBlocks_node {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (fa fb : Fun (CoreD Wo X)) (fi : MachIface) (w : InstWitness) (callees : Tree FunId MachIface)
    (l : Tree Nat (Block (CoreD Wo X))) (bSrc : Nat) (blkA : Block (CoreD Wo X))
    (r : Tree Nat (Block (CoreD Wo X))) (remInl : List InlineSite) (vis cnt : Nat) :
    walkCallerBlocks inlined fa fb fi w callees (.node l bSrc blkA r) remInl vis cnt =
      (match walkCallerBlocks inlined fa fb fi w callees l remInl vis cnt with
       | none => none
       | some (rem1, vis1, cnt1) =>
         match checkCallerBlock inlined fa fb fi w callees bSrc blkA rem1 vis1 cnt1 with
         | none => none
         | some (rem2, vis2, cnt2) => walkCallerBlocks inlined fa fb fi w callees r rem2 vis2 cnt2) := rfl

/-- Direct 1-element-unrolled `substTyList` + equality check (zero `Option (List TyIx)` allocation). -/
def substTyListMatch (tyMap : Radix TyIx) : List TyIx → List TyIx → Bool
  | [tA], [tB] =>
    match tyMap.get tA with
    | some m => Nat.beq m tB
    | none => false
  | [], [] => true
  | tA :: rA, tB :: rB =>
    match tyMap.get tA with
    | some m => if Nat.beq m tB then substTyListMatch tyMap rA rB else false
    | none => false
  | _, _ => false

private theorem substTyListMatch_sound {tyMap : Radix TyIx} :
    ∀ {tsA tsB : List TyIx},
      substTyListMatch tyMap tsA tsB = true →
      ∃ mapped, substTyList tyMap tsA = some mapped ∧ natListBeq mapped tsB = true
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => by simp [substTyListMatch] at h
  | _ :: _, [], h => by simp [substTyListMatch] at h
  | [tA], [tB], h => by
    unfold substTyListMatch at h
    cases hG : tyMap.get tA with
    | none => rw [hG] at h; nomatch h
    | some m =>
      rw [hG] at h
      refine ⟨[m], ?_, ?_⟩
      · change (match tyMap.get tA with | none => none | some t' => some [t']) = some [m]
        rw [hG]
      · simp [natListBeq, h]
  | tA :: a2 :: rA, tB :: b2 :: rB, h => by
    unfold substTyListMatch at h
    cases hG : tyMap.get tA with
    | none => rw [hG] at h; nomatch h
    | some m =>
      rw [hG] at h; dsimp only at h
      cases hEq : Nat.beq m tB with
      | false => rw [hEq] at h; nomatch h
      | true =>
        rw [hEq] at h; simp only [↓reduceIte] at h
        rcases substTyListMatch_sound h with ⟨rest, hSub, hBeq⟩
        refine ⟨m :: rest, ?_, ?_⟩
        · change (match tyMap.get tA with
            | none => none
            | some t' => match substTyList tyMap (a2 :: rA) with | none => none | some ts' => some (t' :: ts')) = some (m :: rest)
          rw [hG, hSub]
        · change (match Nat.beq m tB with | false => false | true => natListBeq rest (b2 :: rB)) = true
          rw [hEq]; exact hBeq
  | [tA], _ :: _ :: _, h => by
    unfold substTyListMatch at h; cases hG : tyMap.get tA <;> rw [hG] at h <;> simp [substTyListMatch] at h
  | tA :: _ :: _, [_], h => by
    unfold substTyListMatch at h; cases hG : tyMap.get tA <;> rw [hG] at h <;> simp [substTyListMatch] at h

/-- Direct `@List.rec` tail loop for `coreOpndsBeqFast` (`≥ 3` operands). -/
def coreOpndsBeqLoop {Wo : Oracle} {X : Exts}
    (as_ bs : List (Opnd (CoreD Wo X))) : Bool :=
  @List.rec (Opnd (CoreD Wo X)) (fun _ => List (Opnd (CoreD Wo X)) → Bool)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun a _ ih ys =>
      match ys with
      | [] => false
      | b :: bs => if coreOpndBeq a b then ih bs else false)
    as_ bs

/-- Direct `Bool.casesOn` `Nat`-keyed `Tree` lookup (zero `Tree.getBy`, zero `natBlt`, zero `ite`). -/
def treeGetNatFast {V : Type} (t : Tree Nat V) (key : Nat) : Option V :=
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

theorem treeGetNatFast_eq {V : Type} (t : Tree Nat V) (key : Nat) :
    treeGetNatFast t key = t.getNat key := by
  induction t with
  | leaf => rfl
  | node l k v r ihl ihr =>
    change (match Nat.beq key k with | true => some v | false => match Nat.ble key k with | true => treeGetNatFast l key | false => treeGetNatFast r key) =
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

/-- Direct `Bool.casesOn` `FunId`-keyed `Tree` lookup (zero `KeyOrd` dictionary, zero `Tree.getBy`, zero `ite`, preserves `FunId.beq`/`FunId.lt` WHNF cache hits). -/
def treeGetFunIdFast {V : Type} (t : Tree FunId V) (key : FunId) : Option V :=
  @Tree.rec FunId V (fun _ => Option V)
    none
    (fun _ k v _ ihL ihR =>
      match FunId.beq key k with
      | true => some v
      | false =>
        match FunId.lt key k with
        | true => ihL
        | false => ihR)
    t

theorem treeGetFunIdFast_eq {V : Type} (t : Tree FunId V) (key : FunId) :
    treeGetFunIdFast t key = t.get key := rfl

/-- Single-node BST-bound + reverse-index check for `instSitesIndexOkBst`. -/
def instSitesIndexCheckNode (ptIdx : Tree Nat Nat) (lo : Nat) (hasHi : Bool) (hi sId : Nat) (pt : Pt) : Bool :=
  match Nat.ble lo sId with
  | false => false
  | true =>
    match (match hasHi with | false => true | true => Nat.blt sId hi) with
    | false => false
    | true =>
      match treeGetNatFast ptIdx (packPt pt) with
      | none => false
      | some sId' => Nat.beq sId' sId

/-- Single-pass O(M log M) BST + reverse-index check for `sites`:
    replaces `M` redundant `sites.getNat sId` lookups with O(1) BST bounds `(lo ≤ sId < hi)`. -/
def instSitesIndexOkBstGo (ptIdx : Tree Nat Nat) (t : Tree Nat Pt) : Nat → Bool → Nat → Bool :=
  @Tree.rec Nat Pt (fun _ => Nat → Bool → Nat → Bool)
    (fun _ _ _ => true)
    (fun _ sId pt _ ihL ihR lo hasHi hi =>
      match instSitesIndexCheckNode ptIdx lo hasHi hi sId pt with
      | false => false
      | true =>
        match ihL lo true sId with
        | false => false
        | true => ihR (Nat.add sId 1) hasHi hi)
    t

def instSitesIndexOkBst (sites : Tree Nat Pt) (ptIdx : Tree Nat Nat) : Bool :=
  instSitesIndexOkBstGo ptIdx sites 0 false 0

private inductive InstTreeEntryIn (k : Nat) (v : Pt) : Tree Nat Pt → Prop
  | root (l r : Tree Nat Pt) : InstTreeEntryIn k v (.node l k v r)
  | left {l r : Tree Nat Pt} {k0 : Nat} {v0 : Pt} : InstTreeEntryIn k v l → InstTreeEntryIn k v (.node l k0 v0 r)
  | right {l r : Tree Nat Pt} {k0 : Nat} {v0 : Pt} : InstTreeEntryIn k v r → InstTreeEntryIn k v (.node l k0 v0 r)

private theorem instSitesIndexOkBstGo_sound (ptIdx : Tree Nat Nat) :
    ∀ (t : Tree Nat Pt) (lo : Nat) (hasHi : Bool) (hi : Nat),
      instSitesIndexOkBstGo ptIdx t lo hasHi hi = true →
      (∀ k v, InstTreeEntryIn k v t → lo ≤ k ∧ (hasHi = true → k < hi) ∧ ptIdx.getNat (packPt v) = some k) ∧
      (∀ k v, InstTreeEntryIn k v t → t.getNat k = some v)
  | .leaf, _, _, _, _ => ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | .node l sId pt r, lo, hasHi, hi, h => by
    change (match instSitesIndexCheckNode ptIdx lo hasHi hi sId pt with
      | false => false
      | true =>
        match instSitesIndexOkBstGo ptIdx l lo true sId with
        | false => false
        | true => instSitesIndexOkBstGo ptIdx r (Nat.add sId 1) hasHi hi) = true at h
    cases hN : instSitesIndexCheckNode ptIdx lo hasHi hi sId pt with
    | false => rw [hN] at h; nomatch h
    | true =>
      rw [hN] at h; dsimp only at h
      cases hL : instSitesIndexOkBstGo ptIdx l lo true sId with
      | false => rw [hL] at h; nomatch h
      | true =>
        rw [hL] at h; dsimp only at h
        unfold instSitesIndexCheckNode at hN
        cases hLo : Nat.ble lo sId with | false => rw [hLo] at hN; nomatch hN | true =>
        rw [hLo] at hN; dsimp only at hN
        have hLo' : lo ≤ sId := Nat.le_of_ble_eq_true hLo
        cases hHi : (match hasHi with | false => true | true => Nat.blt sId hi) with | false => rw [hHi] at hN; nomatch hN | true =>
        rw [hHi] at hN; dsimp only at hN
        have hHi' : hasHi = true → sId < hi := by
          intro hh; subst hh; exact Nat.le_of_ble_eq_true hHi
        rw [treeGetNatFast_eq] at hN
        cases hP : ptIdx.getNat (packPt pt) with | none => rw [hP] at hN; nomatch hN | some sId' =>
        rw [hP] at hN; dsimp only at hN
        have hEqS : sId' = sId := Nat.eq_of_beq_eq_true hN
        subst sId'
        have ⟨hLKeys, hLGet⟩ := instSitesIndexOkBstGo_sound ptIdx l lo true sId hL
        have ⟨hRKeys, hRGet⟩ := instSitesIndexOkBstGo_sound ptIdx r (Nat.add sId 1) hasHi hi h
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

private theorem inst_tree_all_of_entries {p : Nat → Pt → Bool} :
    ∀ (t : Tree Nat Pt), (∀ k v, InstTreeEntryIn k v t → p k v = true) → t.all p = true
  | .leaf, _ => rfl
  | .node l k v r, h => by
    have hNode : (Tree.node l k v r).all p =
      (match p k v with | false => false | true => match l.all p with | false => false | true => r.all p) := rfl
    rw [hNode, h k v (.root l r), inst_tree_all_of_entries l (fun k' v' hi => h k' v' (.left hi)),
        inst_tree_all_of_entries r (fun k' v' hi => h k' v' (.right hi))]

theorem instSitesIndexOkBst_implies (sites : Tree Nat Pt) (ptIdx : Tree Nat Nat)
    (h : instSitesIndexOkBst sites ptIdx = true) :
    sitesIndexOk sites ptIdx = true := by
  have ⟨hKeys, hGet⟩ := instSitesIndexOkBstGo_sound ptIdx sites 0 false 0 h
  unfold sitesIndexOk
  refine inst_tree_all_of_entries sites (fun sId pt hIn => ?_)
  rw [(hKeys sId pt hIn).2.2, hGet sId pt hIn]
  dsimp only
  have hPtRefl : Pt.beq pt pt = true := by cases pt; simp [Pt.beq]
  simp only [Nat.beq_refl, hPtRefl, Bool.and_true]

/-- 0/1/2-operand unrolled exact Core operand-list equality (zero `bitsTest`, zero `remapSegOpnd`, zero `ite`). -/
def coreOpndsBeqFast {Wo : Oracle} {X : Exts}
    (as_ bs : List (Opnd (CoreD Wo X))) : Bool :=
  match as_ with
  | [] => match bs with | [] => true | _ => false
  | a0 :: as1 =>
    match bs with
    | [] => false
    | b0 :: bs1 =>
      match (match a0 with
             | .Res k1 => match b0 with | .Res k2 => Nat.beq k1 k2 | _ => false
             | .Param k1 => match b0 with | .Param k2 => Nat.beq k1 k2 | _ => false
             | .Lit vA => match b0 with | .Lit vB => coreLitBeq vA vB | _ => false) with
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
                   | .Lit vA => match b1 with | .Lit vB => coreLitBeq vA vB | _ => false) with
            | false => false
            | true =>
              match as2 with
              | [] => match bs2 with | [] => true | _ => false
              | _ => coreOpndsBeqLoop as2 bs2

private theorem checkSegOpnd_zero_eq {Wo : Oracle} {X : Exts} (npA : Nat)
    (a b : Opnd (CoreD Wo X)) :
    checkSegOpnd npA 0 0 a b = coreOpndBeq a b := by
  have hBit : ∀ k, bitsTest 0 k = false := by
    intro k; unfold bitsTest
    have h0 : Nat.shiftRight 0 k = 0 := Nat.zero_shiftRight k
    rw [h0]; rfl
  cases a with
  | Param k => simp [checkSegOpnd, remapSegOpnd, hBit]
  | Res r => simp [checkSegOpnd, remapSegOpnd, hBit, natBlt]
  | Lit v => simp [checkSegOpnd, remapSegOpnd]

private theorem coreOpndsBeqLoop_eq {Wo : Oracle} {X : Exts} (npA : Nat) :
    ∀ (as_ bs : List (Opnd (CoreD Wo X))),
      coreOpndsBeqLoop as_ bs = checkSegOpnds npA 0 0 as_ bs
  | [], bs => rfl
  | a :: restA, [] => rfl
  | a :: restA, b :: restB => by
    change (if coreOpndBeq a b then coreOpndsBeqLoop restA restB else false) =
      (match checkSegOpnd npA 0 0 a b with | false => false | true => checkSegOpnds npA 0 0 restA restB)
    rw [checkSegOpnd_zero_eq, coreOpndsBeqLoop_eq npA restA restB]
    cases coreOpndBeq a b <;> rfl

private theorem coreOpndsBeqFast_eq {Wo : Oracle} {X : Exts} (npA : Nat) :
    ∀ (as_ bs : List (Opnd (CoreD Wo X))),
      coreOpndsBeqFast as_ bs = checkSegOpnds npA 0 0 as_ bs
  | [], bs => by cases bs <;> rfl
  | [a0], bs => by
    cases bs with
    | nil => rfl
    | cons b0 bs1 =>
      have h0 :
          (match a0 with
           | .Res k1 => match b0 with | .Res k2 => Nat.beq k1 k2 | _ => false
           | .Param k1 => match b0 with | .Param k2 => Nat.beq k1 k2 | _ => false
           | .Lit vA => match b0 with | .Lit vB => coreLitBeq vA vB | _ => false) = coreOpndBeq a0 b0 := by
        cases a0 <;> cases b0 <;> rfl
      have h1 : checkSegOpnds npA 0 0 [a0] (b0 :: bs1) =
          (match coreOpndBeq a0 b0 with | false => false | true => match bs1 with | [] => true | _ :: _ => false) := by
        change (match checkSegOpnd npA 0 0 a0 b0 with | false => false | true => match bs1 with | [] => true | _ :: _ => false) = _
        rw [checkSegOpnd_zero_eq]
      rw [h1]; unfold coreOpndsBeqFast; dsimp only; rw [h0]
      cases coreOpndBeq a0 b0 <;> cases bs1 <;> rfl
  | a0 :: a1 :: as2, bs => by
    cases bs with
    | nil => rfl
    | cons b0 bs1 =>
      have h0 :
          (match a0 with
           | .Res k1 => match b0 with | .Res k2 => Nat.beq k1 k2 | _ => false
           | .Param k1 => match b0 with | .Param k2 => Nat.beq k1 k2 | _ => false
           | .Lit vA => match b0 with | .Lit vB => coreLitBeq vA vB | _ => false) = coreOpndBeq a0 b0 := by
        cases a0 <;> cases b0 <;> rfl
      cases bs1 with
      | nil =>
        have h1 : checkSegOpnds npA 0 0 (a0 :: a1 :: as2) [b0] =
            (match coreOpndBeq a0 b0 with | false => false | true => false) := by
          change (match checkSegOpnd npA 0 0 a0 b0 with | false => false | true => false) = _
          rw [checkSegOpnd_zero_eq]
        rw [h1]; unfold coreOpndsBeqFast; dsimp only; rw [h0]
      | cons b1 bs2 =>
        have h1 :
            (match a1 with
             | .Res k1 => match b1 with | .Res k2 => Nat.beq k1 k2 | _ => false
             | .Param k1 => match b1 with | .Param k2 => Nat.beq k1 k2 | _ => false
             | .Lit vA => match b1 with | .Lit vB => coreLitBeq vA vB | _ => false) = coreOpndBeq a1 b1 := by
          cases a1 <;> cases b1 <;> rfl
        have hTail :
            (match as2 with | [] => (match bs2 with | [] => true | _ :: _ => false) | _ => coreOpndsBeqLoop as2 bs2) =
              checkSegOpnds npA 0 0 as2 bs2 := by
          cases as2 with
          | nil => cases bs2 <;> rfl
          | cons a2 as3 => exact coreOpndsBeqLoop_eq npA (a2 :: as3) bs2
        have hCheckTail : checkSegOpnds npA 0 0 (a0 :: a1 :: as2) (b0 :: b1 :: bs2) =
            (match coreOpndBeq a0 b0 with
             | false => false
             | true => match coreOpndBeq a1 b1 with
               | false => false
               | true => checkSegOpnds npA 0 0 as2 bs2) := by
          change (match checkSegOpnd npA 0 0 a0 b0 with
             | false => false
             | true => match checkSegOpnd npA 0 0 a1 b1 with
               | false => false
               | true => checkSegOpnds npA 0 0 as2 bs2) = _
          rw [checkSegOpnd_zero_eq, checkSegOpnd_zero_eq]
        rw [hCheckTail, ← hTail]
        unfold coreOpndsBeqFast; dsimp only; rw [h0, h1]
        cases coreOpndBeq a0 b0 with
        | false => rfl
        | true => cases coreOpndBeq a1 b1 with | false => rfl | true => cases as2 <;> cases bs2 <;> rfl

/-- Fused 1-match result for `checkTaggedSubst` + `coreOpCanTrap` (eliminates 3x 25-way matches). -/
inductive InstOpMatch : Type where
  | bad    : InstOpMatch
  | okPure : InstOpMatch
  | okTrap : InstOpMatch

def checkTaggedPairFast (tyMap : Radix TyIx) (opA opB : CoreOp) : InstOpMatch :=
  match opA with
  | .Wrap b1 w1 pk1 =>
    match opB with
    | .Wrap b2 w2 pk2 =>
      match Bin.beq b1 b2 && W.beq w1 w2 && PrimKey.beq pk1 pk2 with | true => .okPure | false => .bad
    | _ => .bad
  | .Chk b1 s1 w1 =>
    match opB with
    | .Chk b2 s2 w2 =>
      match Bin.beq b1 b2 && Sg.beq s1 s2 && W.beq w1 w2 with | true => .okTrap | false => .bad
    | _ => .bad
  | .Cmp r1 s1 w1 =>
    match opB with
    | .Cmp r2 s2 w2 =>
      match CmpRel.beq r1 r2 && Sg.beq s1 s2 && W.beq w1 w2 with | true => .okPure | false => .bad
    | _ => .bad
  | .Widen s1 f1 t1 =>
    match opB with
    | .Widen s2 f2 t2 =>
      match Sg.beq s1 s2 && W.beq f1 f2 && W.beq t1 t2 with | true => .okPure | false => .bad
    | _ => .bad
  | .Trunc f1 t1 pk1 =>
    match opB with
    | .Trunc f2 t2 pk2 =>
      match W.beq f1 f2 && W.beq t1 t2 && PrimKey.beq pk1 pk2 with | true => .okPure | false => .bad
    | _ => .bad
  | .Not w1 =>
    match opB with | .Not w2 => (match W.beq w1 w2 with | true => .okPure | false => .bad) | _ => .bad
  | .BNot => match opB with | .BNot => .okPure | _ => .bad
  | .Select => match opB with | .Select => .okPure | _ => .bad
  | .Get i1 => match opB with | .Get i2 => (match Nat.beq i1 i2 with | true => .okPure | false => .bad) | _ => .bad
  | .SetField i1 => match opB with | .SetField i2 => (match Nat.beq i1 i2 with | true => .okPure | false => .bad) | _ => .bad
  | _ =>
    match substTagged tyMap { op := opA, tag := .AggMake } with
    | some t' =>
      match coreOpBeq t'.op opB with
      | true => match coreOpCanTrap opA with | true => .okTrap | false => .okPure
      | false => .bad
    | none => .bad

private theorem checkTaggedPairFast_sound (tyMap : Radix TyIx) (tA tB : Tagged) :
    (checkTaggedPairFast tyMap tA.op tB.op = .okPure →
      checkTaggedSubst tyMap tA tB = true ∧ coreOpCanTrap tA.op = false) ∧
    (checkTaggedPairFast tyMap tA.op tB.op = .okTrap →
      checkTaggedSubst tyMap tA tB = true ∧ coreOpCanTrap tA.op = true) := by
  rcases tA with ⟨opA, tagA⟩
  rcases tB with ⟨opB, tagB⟩
  dsimp only
  cases opA with
  | Wrap b1 w1 pk1 =>
    cases opB <;> simp [checkTaggedPairFast, checkTaggedSubst, substTagged, coreOpBeq, coreOpCanTrap]
    · split <;> simp_all
  | Chk b1 s1 w1 =>
    cases opB <;> simp [checkTaggedPairFast, checkTaggedSubst, substTagged, coreOpBeq, coreOpCanTrap]
    · split <;> simp_all
  | Cmp r1 s1 w1 =>
    cases opB <;> simp [checkTaggedPairFast, checkTaggedSubst, substTagged, coreOpBeq, coreOpCanTrap]
    · split <;> simp_all
  | Widen s1 f1 t1 =>
    cases opB <;> simp [checkTaggedPairFast, checkTaggedSubst, substTagged, coreOpBeq, coreOpCanTrap]
    · split <;> simp_all
  | Trunc f1 t1 pk1 =>
    cases opB <;> simp [checkTaggedPairFast, checkTaggedSubst, substTagged, coreOpBeq, coreOpCanTrap]
    · split <;> simp_all
  | Not w1 =>
    cases opB <;> simp [checkTaggedPairFast, checkTaggedSubst, substTagged, coreOpBeq, coreOpCanTrap]
    · split <;> simp_all
  | BNot =>
    cases opB <;> simp [checkTaggedPairFast, checkTaggedSubst, substTagged, coreOpBeq, coreOpCanTrap]
  | Select =>
    cases opB <;> simp [checkTaggedPairFast, checkTaggedSubst, substTagged, coreOpBeq, coreOpCanTrap]
  | Get i1 =>
    cases opB <;> simp [checkTaggedPairFast, checkTaggedSubst, substTagged, coreOpBeq, coreOpCanTrap]
    · split <;> simp_all
  | SetField i1 =>
    cases opB <;> simp [checkTaggedPairFast, checkTaggedSubst, substTagged, coreOpBeq, coreOpCanTrap]
    · split <;> simp_all
  | Make ty tg =>
    simp only [checkTaggedPairFast, checkTaggedSubst, substTagged]
    cases tyMap.get ty with
    | none => simp
    | some ty' =>
      cases hc : coreOpBeq (.Make ty' tg) opB <;> simp [hc, coreOpCanTrap]
  | PtrAdd ty =>
    simp only [checkTaggedPairFast, checkTaggedSubst, substTagged]
    cases tyMap.get ty with
    | none => simp
    | some ty' =>
      cases hc : coreOpBeq (.PtrAdd ty') opB <;> simp [hc, coreOpCanTrap]
  | Load ty =>
    simp only [checkTaggedPairFast, checkTaggedSubst, substTagged]
    cases tyMap.get ty with
    | none => simp
    | some ty' =>
      cases hEq : Nat.beq ty' ty with
      | false => simp [hEq]
      | true => cases hc : coreOpBeq (.Load ty) opB <;> simp [hEq, hc, coreOpCanTrap]
  | Store ty =>
    simp only [checkTaggedPairFast, checkTaggedSubst, substTagged]
    cases tyMap.get ty with
    | none => simp
    | some ty' =>
      cases hEq : Nat.beq ty' ty with
      | false => simp [hEq]
      | true => cases hc : coreOpBeq (.Store ty) opB <;> simp [hEq, hc, coreOpCanTrap]
  | SliceOf ty =>
    simp only [checkTaggedPairFast, checkTaggedSubst, substTagged]
    cases tyMap.get ty with
    | none => simp
    | some ty' =>
      cases hEq : Nat.beq ty' ty with
      | false => simp [hEq]
      | true => cases hc : coreOpBeq (.SliceOf ty) opB <;> simp [hEq, hc, coreOpCanTrap]
  | _ =>
    simp only [checkTaggedPairFast, checkTaggedSubst, substTagged]
    cases hc : coreOpBeq _ opB <;> cases ht : coreOpCanTrap _ <;> simp

/-- Pack one `tyMap` entry into a 5-bit slot (`16 + v` when `v < 16`, else `0`). -/
def packTySlot (tyMap : Radix TyIx) (k : Nat) : Nat :=
  match tyMap.get k with
  | some v => if Nat.blt v 16 then Nat.add 16 v else 0
  | none => 0

private theorem packTySlot_lt_32 (tyMap : Radix TyIx) (k : Nat) : packTySlot tyMap k < 32 := by
  unfold packTySlot
  cases tyMap.get k with
  | none => decide
  | some v =>
    cases h : Nat.blt v 16 with
    | false => simp [h]
    | true =>
      simp only [h, ↓reduceIte]
      simp [Nat.blt] at h
      exact Nat.add_lt_add_left (Nat.lt_succ_of_le h) 16

private theorem packTySlot_eq_add16 {tyMap : Radix TyIx} {k tB : Nat}
    (h : packTySlot tyMap k = Nat.add 16 tB) : tyMap.get k = some tB := by
  unfold packTySlot at h
  cases hG : tyMap.get k with
  | none =>
    rw [hG] at h
    change 0 = 16 + tB at h; omega
  | some v =>
    rw [hG] at h; dsimp only at h
    cases hLt : Nat.blt v 16 with
    | false =>
      rw [hLt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      change 0 = 16 + tB at h; omega
    | true =>
      rw [hLt] at h; simp only [↓reduceIte] at h
      have hv : v = tB := Nat.add_left_cancel h
      subst hv; rfl

/-- Pack `n` consecutive `tyMap` entries `[k, k+n)` into a `5*n`-bit `Nat` (`n ≤ 16` → `≤ 80` bits). -/
def packTyMapFrom (tyMap : Radix TyIx) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => Nat.add (packTySlot tyMap k) (Nat.shiftLeft (packTyMapFrom tyMap n (Nat.add k 1)) 5)

/-- Constructive (zero-`Classical`) bitwise-AND mask-to-modulo identity for powers of two. -/
theorem land_mod_two_pow : ∀ (k x : Nat), Nat.land x (2 ^ k - 1) = x % 2 ^ k
  | 0, x => by
    change Nat.bitwise and x 0 = x % 1
    rw [Nat.bitwise]; simp [Nat.mod_one]
  | k + 1, x => by
    have hPos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hNe : 2 ^ (k + 1) - 1 ≠ 0 := by rw [Nat.pow_succ]; omega
    change Nat.bitwise and x (2 ^ (k + 1) - 1) = x % 2 ^ (k + 1)
    cases hx : x with
    | zero => rw [Nat.bitwise]; simp
    | succ x0 =>
      rw [Nat.bitwise]
      simp only [Nat.succ_ne_zero, hNe, ↓reduceIte]
      have hD : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [Nat.pow_succ]; omega
      have hM : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
      rw [hD, hM]
      have hBit : Nat.bitwise and ((x0 + 1) / 2) (2 ^ k - 1) = ((x0 + 1) / 2) % 2 ^ k :=
        land_mod_two_pow k ((x0 + 1) / 2)
      rw [hBit]
      have hDivMod : (x0 + 1) % 2 ^ (k + 1) = 2 * (((x0 + 1) / 2) % 2 ^ k) + (x0 + 1) % 2 := by
        have hEq : x0 + 1 = 2 ^ (k + 1) * (((x0 + 1) / 2) / 2 ^ k) +
            (2 * (((x0 + 1) / 2) % 2 ^ k) + (x0 + 1) % 2) := by
          calc x0 + 1
            _ = 2 * ((x0 + 1) / 2) + (x0 + 1) % 2 := (Nat.div_add_mod (x0 + 1) 2).symm
            _ = 2 * (2 ^ k * (((x0 + 1) / 2) / 2 ^ k) + ((x0 + 1) / 2) % 2 ^ k) + (x0 + 1) % 2 :=
                congrArg (fun t => 2 * t + (x0 + 1) % 2) (Nat.div_add_mod ((x0 + 1) / 2) (2 ^ k)).symm
            _ = 2 * (2 ^ k * (((x0 + 1) / 2) / 2 ^ k)) + 2 * (((x0 + 1) / 2) % 2 ^ k) + (x0 + 1) % 2 := by
                rw [Nat.mul_add]
            _ = (2 * 2 ^ k) * (((x0 + 1) / 2) / 2 ^ k) + (2 * (((x0 + 1) / 2) % 2 ^ k) + (x0 + 1) % 2) := by
                rw [Nat.mul_assoc, Nat.add_assoc]
            _ = 2 ^ (k + 1) * (((x0 + 1) / 2) / 2 ^ k) + (2 * (((x0 + 1) / 2) % 2 ^ k) + (x0 + 1) % 2) := by
                rw [Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]
        have hLt1 : (x0 + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hLt2 : ((x0 + 1) / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by omega)
        have hLt : 2 * (((x0 + 1) / 2) % 2 ^ k) + (x0 + 1) % 2 < 2 ^ (k + 1) := by
          rw [Nat.pow_succ]; omega
        calc (x0 + 1) % 2 ^ (k + 1)
          _ = (2 ^ (k + 1) * (((x0 + 1) / 2) / 2 ^ k) +
                (2 * (((x0 + 1) / 2) % 2 ^ k) + (x0 + 1) % 2)) % 2 ^ (k + 1) :=
              congrArg (· % 2 ^ (k + 1)) hEq
          _ = (2 * (((x0 + 1) / 2) % 2 ^ k) + (x0 + 1) % 2) % 2 ^ (k + 1) :=
              Nat.mul_add_mod _ _ _
          _ = 2 * (((x0 + 1) / 2) % 2 ^ k) + (x0 + 1) % 2 :=
              Nat.mod_eq_of_lt hLt
      have hModLt : (x0 + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hM2 : (x0 + 1) % 2 with
      | zero => simp [hM2, hDivMod]; omega
      | succ r =>
        cases r with
        | zero => simp [hM2, hDivMod]; omega
        | succ _ => omega

private theorem packTyMapFrom_slot (tyMap : Radix TyIx) :
    ∀ (n k j : Nat), j < n →
      Nat.land (Nat.shiftRight (packTyMapFrom tyMap n k) (Nat.mul 5 j)) 31 = packTySlot tyMap (k + j)
  | 0, _, _, h => nomatch h
  | n + 1, k, 0, _ => by
    unfold packTyMapFrom
    have hLt := packTySlot_lt_32 tyMap k
    have hSr0 : Nat.shiftRight (Nat.add (packTySlot tyMap k) (Nat.shiftLeft (packTyMapFrom tyMap n (Nat.add k 1)) 5)) (Nat.mul 5 0) =
        packTySlot tyMap k + (packTyMapFrom tyMap n (k + 1) <<< 5) := by
      change (packTySlot tyMap k + (packTyMapFrom tyMap n (k + 1) <<< 5)) >>> 0 = _
      exact Nat.shiftRight_zero
    rw [hSr0]
    have hMod : Nat.land (packTySlot tyMap k + (packTyMapFrom tyMap n (k + 1) <<< 5)) 31 =
        (packTySlot tyMap k + (packTyMapFrom tyMap n (k + 1) <<< 5)) % 32 :=
      land_mod_two_pow 5 _
    change Nat.land (packTySlot tyMap k + (packTyMapFrom tyMap n (k + 1) <<< 5)) 31 = packTySlot tyMap k
    rw [hMod, Nat.shiftLeft_eq]
    omega
  | n + 1, k, j + 1, hLtJ => by
    unfold packTyMapFrom
    have hLt := packTySlot_lt_32 tyMap k
    change (((packTySlot tyMap k + (packTyMapFrom tyMap n (k + 1) <<< 5)) >>> (5 * (j + 1))) &&& 31) =
      packTySlot tyMap (k + (j + 1))
    rw [show 5 * (j + 1) = 5 + 5 * j by omega, Nat.shiftRight_add]
    have hSr : (packTySlot tyMap k + (packTyMapFrom tyMap n (k + 1) <<< 5)) >>> 5 =
        packTyMapFrom tyMap n (k + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      omega
    rw [hSr]
    have hIH := packTyMapFrom_slot tyMap n (k + 1) j (by omega)
    rw [show k + (j + 1) = (k + 1) + j by omega]
    exact hIH

/-- Zero-`ite` structural equality on scalar `TyShape`s (used by `checkAndPackTyMap16`). -/
@[inline] def tyShapeSimpleIdEq (s d : TyShape) : Bool :=
  match s with
  | .Unit => match d with | .Unit => true | _ => false
  | .Bool => match d with | .Bool => true | _ => false
  | .Word w => match d with | .Word w' => W.beq w w' | _ => false
  | .Ptr => match d with | .Ptr => true | _ => false
  | .Tok => match d with | .Tok => true | _ => false
  | .Fn => match d with | .Fn => true | _ => false
  | _ => false

/-- Validate one slot `idx < 16` of a 1-level `≤ 16`-entry `Radix` `srcTypes`/`dstTypes`/`tyMap`
    with zero `linear` bitmasks (zero `Radix.get`, zero `bitsTest`, zero `ite`). -/
def checkSlot16 (paramMap : Radix TyIx) (dsz : Nat) (dstTypes : Radix TyShape)
    (idx : Nat) (si di : Radix TyShape) (t' : Nat) : Bool :=
  match Nat.blt t' dsz with
  | false => false
  | true =>
    match si with
    | .leaf s =>
      match s with
      | .Param p =>
        match paramMap.get p with
        | none => false
        | some pT =>
          match Nat.beq t' pT with
          | false => false
          | true => match dstTypes.get t' with | some _ => true | none => false
      | _ =>
        match Nat.beq t' idx with
        | false => false
        | true =>
          match di with
          | .leaf d => tyShapeSimpleIdEq s d
          | _ => false
    | _ => false

/-- Fused single-pass 16-entry `checkTyMap` + 5-bit `tyPack` builder for 1-level `Radix` tables
    with zero `linear` bitmasks: zero `Radix.get` on `srcTypes`, `tyMap`, and identity `dstTypes` slots.
    Returns `none` on non-matching shapes so callers fall back to `checkTyMap` + `packTyMapFrom`. -/
def checkAndPackTyMap16 (srcSpec dstSpec : FunSpec) (paramMap tyMap : Radix TyIx) : Option Nat :=
  match Nat.beq srcSpec.linear 0 with
  | false => none
  | true =>
    match Nat.beq dstSpec.linear 0 with
    | false => none
    | true =>
      match srcSpec.types with
      | .node sz s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =>
        match Nat.beq sz 16 with
        | false => none
        | true =>
          match dstSpec.types with
          | .node dsz d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 =>
            match Nat.ble dsz 16 with
            | false => none
            | true =>
              match tyMap with
              | .node _ (.leaf t0) (.leaf t1) (.leaf t2) (.leaf t3)
                        (.leaf t4) (.leaf t5) (.leaf t6) (.leaf t7)
                        (.leaf t8) (.leaf t9) (.leaf t10) (.leaf t11)
                        (.leaf t12) (.leaf t13) (.leaf t14) (.leaf t15) =>
                let dt := dstSpec.types
                match checkSlot16 paramMap dsz dt 0 s0 d0 t0 &&
                      checkSlot16 paramMap dsz dt 1 s1 d1 t1 &&
                      checkSlot16 paramMap dsz dt 2 s2 d2 t2 &&
                      checkSlot16 paramMap dsz dt 3 s3 d3 t3 &&
                      checkSlot16 paramMap dsz dt 4 s4 d4 t4 &&
                      checkSlot16 paramMap dsz dt 5 s5 d5 t5 &&
                      checkSlot16 paramMap dsz dt 6 s6 d6 t6 &&
                      checkSlot16 paramMap dsz dt 7 s7 d7 t7 &&
                      checkSlot16 paramMap dsz dt 8 s8 d8 t8 &&
                      checkSlot16 paramMap dsz dt 9 s9 d9 t9 &&
                      checkSlot16 paramMap dsz dt 10 s10 d10 t10 &&
                      checkSlot16 paramMap dsz dt 11 s11 d11 t11 &&
                      checkSlot16 paramMap dsz dt 12 s12 d12 t12 &&
                      checkSlot16 paramMap dsz dt 13 s13 d13 t13 &&
                      checkSlot16 paramMap dsz dt 14 s14 d14 t14 &&
                      checkSlot16 paramMap dsz dt 15 s15 d15 t15 with
                | false => none
                | true =>
                  some (Nat.add (Nat.add 16 t0)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t1)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t2)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t3)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t4)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t5)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t6)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t7)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t8)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t9)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t10)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t11)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t12)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t13)
                    (Nat.shiftLeft (Nat.add (Nat.add 16 t14)
                    (Nat.shiftLeft (Nat.add 16 t15) 5)) 5)) 5)) 5)) 5)) 5)) 5)) 5)) 5)) 5)) 5)) 5)) 5)) 5)) 5))
              | _ => none
          | _ => none
      | _ => none

private theorem checkSlot16_lt {paramMap : Radix TyIx} {dsz : Nat} {dt : Radix TyShape}
    {idx : Nat} {si di : Radix TyShape} {t' : Nat}
    (hDsz : Nat.ble dsz 16 = true)
    (h : checkSlot16 paramMap dsz dt idx si di t' = true) :
    Nat.blt t' 16 = true := by
  unfold checkSlot16 at h
  cases hLt : Nat.blt t' dsz with
  | false => rw [hLt] at h; nomatch h
  | true =>
    have h1 : t' + 1 ≤ dsz := Nat.le_of_ble_eq_true hLt
    have h2 : dsz ≤ 16 := Nat.le_of_ble_eq_true hDsz
    exact Nat.ble_eq.mpr (by omega)

private theorem checkAndPackTyMap16_eq {srcSpec dstSpec : FunSpec} {paramMap tyMap : Radix TyIx} {tp : Nat}
    (h : checkAndPackTyMap16 srcSpec dstSpec paramMap tyMap = some tp) :
    tp = packTyMapFrom tyMap 16 0 := by
  unfold checkAndPackTyMap16 at h
  cases hL1 : Nat.beq srcSpec.linear 0 with | false => rw [hL1] at h; nomatch h | true =>
  rw [hL1] at h; dsimp only at h
  cases hL2 : Nat.beq dstSpec.linear 0 with | false => rw [hL2] at h; nomatch h | true =>
  rw [hL2] at h; dsimp only at h
  cases hST : srcSpec.types with
  | empty | leaf _ => rw [hST] at h; nomatch h
  | node sz s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =>
    rw [hST] at h; dsimp only at h
    cases hSz : Nat.beq sz 16 with | false => rw [hSz] at h; nomatch h | true =>
    rw [hSz] at h; dsimp only at h
    cases hDT : dstSpec.types with
    | empty | leaf _ => rw [hDT] at h; nomatch h
    | node dsz d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 =>
      rw [hDT] at h; dsimp only at h
      cases hDsz : Nat.ble dsz 16 with | false => rw [hDsz] at h; nomatch h | true =>
      rw [hDsz] at h; dsimp only at h
      cases hTM : tyMap with
      | empty | leaf _ => rw [hTM] at h; nomatch h
      | node msz m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 =>
        rw [hTM] at h
        cases m0 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t0 =>
        cases m1 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t1 =>
        cases m2 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t2 =>
        cases m3 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t3 =>
        cases m4 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t4 =>
        cases m5 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t5 =>
        cases m6 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t6 =>
        cases m7 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t7 =>
        cases m8 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t8 =>
        cases m9 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t9 =>
        cases m10 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t10 =>
        cases m11 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t11 =>
        cases m12 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t12 =>
        cases m13 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t13 =>
        cases m14 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t14 =>
        cases m15 with | empty | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch h | leaf t15 =>
        dsimp only at h
        rw [← hDT] at h
        cases hAll :
            (checkSlot16 paramMap dsz dstSpec.types 0 s0 d0 t0 &&
             checkSlot16 paramMap dsz dstSpec.types 1 s1 d1 t1 &&
             checkSlot16 paramMap dsz dstSpec.types 2 s2 d2 t2 &&
             checkSlot16 paramMap dsz dstSpec.types 3 s3 d3 t3 &&
             checkSlot16 paramMap dsz dstSpec.types 4 s4 d4 t4 &&
             checkSlot16 paramMap dsz dstSpec.types 5 s5 d5 t5 &&
             checkSlot16 paramMap dsz dstSpec.types 6 s6 d6 t6 &&
             checkSlot16 paramMap dsz dstSpec.types 7 s7 d7 t7 &&
             checkSlot16 paramMap dsz dstSpec.types 8 s8 d8 t8 &&
             checkSlot16 paramMap dsz dstSpec.types 9 s9 d9 t9 &&
             checkSlot16 paramMap dsz dstSpec.types 10 s10 d10 t10 &&
             checkSlot16 paramMap dsz dstSpec.types 11 s11 d11 t11 &&
             checkSlot16 paramMap dsz dstSpec.types 12 s12 d12 t12 &&
             checkSlot16 paramMap dsz dstSpec.types 13 s13 d13 t13 &&
             checkSlot16 paramMap dsz dstSpec.types 14 s14 d14 t14 &&
             checkSlot16 paramMap dsz dstSpec.types 15 s15 d15 t15) with
        | false => rw [hAll] at h; nomatch h
        | true =>
          rw [hAll] at h
          have hTp := Option.some.inj h; subst hTp
          simp only [Bool.and_eq_true] at hAll
          rcases hAll with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩
          have l0 := checkSlot16_lt hDsz c0; have l1 := checkSlot16_lt hDsz c1
          have l2 := checkSlot16_lt hDsz c2; have l3 := checkSlot16_lt hDsz c3
          have l4 := checkSlot16_lt hDsz c4; have l5 := checkSlot16_lt hDsz c5
          have l6 := checkSlot16_lt hDsz c6; have l7 := checkSlot16_lt hDsz c7
          have l8 := checkSlot16_lt hDsz c8; have l9 := checkSlot16_lt hDsz c9
          have l10 := checkSlot16_lt hDsz c10; have l11 := checkSlot16_lt hDsz c11
          have l12 := checkSlot16_lt hDsz c12; have l13 := checkSlot16_lt hDsz c13
          have l14 := checkSlot16_lt hDsz c14; have l15 := checkSlot16_lt hDsz c15
          have hSlot : ∀ (i v : Nat),
              (Radix.node msz (.leaf t0) (.leaf t1) (.leaf t2) (.leaf t3)
                (.leaf t4) (.leaf t5) (.leaf t6) (.leaf t7)
                (.leaf t8) (.leaf t9) (.leaf t10) (.leaf t11)
                (.leaf t12) (.leaf t13) (.leaf t14) (.leaf t15)).get i = some v →
              Nat.blt v 16 = true →
              packTySlot (Radix.node msz (.leaf t0) (.leaf t1) (.leaf t2) (.leaf t3)
                (.leaf t4) (.leaf t5) (.leaf t6) (.leaf t7)
                (.leaf t8) (.leaf t9) (.leaf t10) (.leaf t11)
                (.leaf t12) (.leaf t13) (.leaf t14) (.leaf t15)) i = Nat.add 16 v := by
            intro i v hg hl; unfold packTySlot; rw [hg]; dsimp only; rw [hl]; rfl
          have s0' := hSlot 0 t0 rfl l0; have s1' := hSlot 1 t1 rfl l1
          have s2' := hSlot 2 t2 rfl l2; have s3' := hSlot 3 t3 rfl l3
          have s4' := hSlot 4 t4 rfl l4; have s5' := hSlot 5 t5 rfl l5
          have s6' := hSlot 6 t6 rfl l6; have s7' := hSlot 7 t7 rfl l7
          have s8' := hSlot 8 t8 rfl l8; have s9' := hSlot 9 t9 rfl l9
          have s10' := hSlot 10 t10 rfl l10; have s11' := hSlot 11 t11 rfl l11
          have s12' := hSlot 12 t12 rfl l12; have s13' := hSlot 13 t13 rfl l13
          have s14' := hSlot 14 t14 rfl l14; have s15' := hSlot 15 t15 rfl l15
          simp only [packTyMapFrom, s0', s1', s2', s3', s4', s5', s6', s7',
            s8', s9', s10', s11', s12', s13', s14', s15']
          rfl

/-- Zero-`Radix.get` `tyMap` match for `tsA`/`tsB` using `ty0Id` zero-BigNat fast path + 5-bit packed `tyPack` (zero `ite`, fallback to `tyMap.get`). -/
def substTyListMatchFast (tyMap : Radix TyIx) (tyCap tyPack : Nat) (ty0Id : Bool) : List TyIx → List TyIx → Bool
  | [tA], [tB] =>
    match Nat.beq tA 0 with
    | true =>
      match Nat.beq tB 0 with
      | true =>
        match ty0Id with
        | true => true
        | false =>
          match tyMap.get 0 with
          | some m => Nat.beq m 0
          | none => false
      | false =>
        match Nat.blt 0 tyCap && Nat.beq (Nat.land tyPack 31) (Nat.add 16 tB) with
        | true => true
        | false =>
          match tyMap.get 0 with
          | some m => Nat.beq m tB
          | none => false
    | false =>
      match Nat.blt tA tyCap &&
            Nat.beq (Nat.land (Nat.shiftRight tyPack (Nat.mul 5 tA)) 31) (Nat.add 16 tB) with
      | true => true
      | false =>
        match tyMap.get tA with
        | some m => Nat.beq m tB
        | none => false
  | [], [] => true
  | tA :: rA, tB :: rB =>
    (match Nat.blt tA tyCap &&
           Nat.beq (Nat.land (Nat.shiftRight tyPack (Nat.mul 5 tA)) 31) (Nat.add 16 tB) with
     | true => true
     | false =>
       match tyMap.get tA with
       | some m => Nat.beq m tB
       | none => false) &&
    substTyListMatchFast tyMap tyCap tyPack ty0Id rA rB
  | _, _ => false

private theorem substTyOneFast_sound {tyMap : Radix TyIx} {tyCap tA tB : Nat}
    (h : (match Nat.blt tA tyCap &&
                Nat.beq (Nat.land (Nat.shiftRight (packTyMapFrom tyMap tyCap 0) (Nat.mul 5 tA)) 31) (Nat.add 16 tB) with
          | true => true
          | false => match tyMap.get tA with | some m => Nat.beq m tB | none => false) = true) :
    ∃ m, tyMap.get tA = some m ∧ Nat.beq m tB = true := by
  cases hFast : (Nat.blt tA tyCap &&
      Nat.beq (Nat.land (Nat.shiftRight (packTyMapFrom tyMap tyCap 0) (Nat.mul 5 tA)) 31) (Nat.add 16 tB)) with
  | true =>
    simp only [Bool.and_eq_true] at hFast
    have hLt : tA < tyCap := by simp [Nat.blt] at hFast; exact hFast.1
    have hSlot := packTyMapFrom_slot tyMap tyCap 0 tA hLt
    rw [Nat.zero_add] at hSlot
    have hEq := Nat.eq_of_beq_eq_true hFast.2
    rw [hSlot] at hEq
    exact ⟨tB, packTySlot_eq_add16 hEq, Nat.beq_refl tB⟩
  | false =>
    rw [hFast] at h; dsimp only at h
    cases hG : tyMap.get tA with
    | none => rw [hG] at h; nomatch h
    | some m => rw [hG] at h; exact ⟨m, rfl, h⟩

private theorem substTyListMatchFast_sound {tyMap : Radix TyIx} {tyCap : Nat}
    {ty0Id : Bool} (hTy0 : ty0Id = true → tyMap.get 0 = some 0) :
    ∀ {tsA tsB : List TyIx},
      substTyListMatchFast tyMap tyCap (packTyMapFrom tyMap tyCap 0) ty0Id tsA tsB = true →
      ∃ mapped, substTyList tyMap tsA = some mapped ∧ natListBeq mapped tsB = true
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => by simp [substTyListMatchFast] at h
  | _ :: _, [], h => by simp [substTyListMatchFast] at h
  | [tA], [tB], h => by
    unfold substTyListMatchFast at h
    cases hA0 : Nat.beq tA 0 with
    | false =>
      rw [hA0] at h; dsimp only at h
      rcases substTyOneFast_sound h with ⟨m, hG, hEq⟩
      refine ⟨[m], ?_, ?_⟩
      · change (match tyMap.get tA with | none => none | some t' => some [t']) = some [m]
        rw [hG]
      · simp [natListBeq, hEq]
    | true =>
      rw [hA0] at h; dsimp only at h
      have htA : tA = 0 := Nat.eq_of_beq_eq_true hA0; subst htA
      cases hB0 : Nat.beq tB 0 with
      | true =>
        rw [hB0] at h; dsimp only at h
        have htB : tB = 0 := Nat.eq_of_beq_eq_true hB0; subst htB
        cases hId : ty0Id with
        | true =>
          have hG := hTy0 hId
          refine ⟨[0], ?_, rfl⟩
          change (match tyMap.get 0 with | none => none | some t' => some [t']) = some [0]
          rw [hG]
        | false =>
          rw [hId] at h; dsimp only at h
          cases hG : tyMap.get 0 with
          | none => rw [hG] at h; nomatch h
          | some m =>
            rw [hG] at h
            refine ⟨[m], ?_, ?_⟩
            · change (match tyMap.get 0 with | none => none | some t' => some [t']) = some [m]
              rw [hG]
            · simp [natListBeq, h]
      | false =>
        rw [hB0] at h; dsimp only at h
        have h' : (match Nat.blt 0 tyCap &&
            Nat.beq (Nat.land (Nat.shiftRight (packTyMapFrom tyMap tyCap 0) (Nat.mul 5 0)) 31) (Nat.add 16 tB) with
            | true => true
            | false => match tyMap.get 0 with | some m => Nat.beq m tB | none => false) = true := by
          have hSr : Nat.shiftRight (packTyMapFrom tyMap tyCap 0) (Nat.mul 5 0) = packTyMapFrom tyMap tyCap 0 := by
            change (packTyMapFrom tyMap tyCap 0) >>> 0 = _; exact Nat.shiftRight_zero
          rw [hSr]; exact h
        rcases substTyOneFast_sound h' with ⟨m, hG, hEq⟩
        refine ⟨[m], ?_, ?_⟩
        · change (match tyMap.get 0 with | none => none | some t' => some [t']) = some [m]
          rw [hG]
        · simp [natListBeq, hEq]
  | tA :: a2 :: rA, tB :: b2 :: rB, h => by
    unfold substTyListMatchFast at h
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases substTyOneFast_sound h1 with ⟨m, hG, hEq⟩
    rcases substTyListMatchFast_sound hTy0 h2 with ⟨rest, hSub, hBeq⟩
    refine ⟨m :: rest, ?_, ?_⟩
    · change (match tyMap.get tA with
        | none => none
        | some t' => match substTyList tyMap (a2 :: rA) with | none => none | some ts' => some (t' :: ts')) = some (m :: rest)
      rw [hG, hSub]
    · change (match Nat.beq m tB with | false => false | true => natListBeq rest (b2 :: rB)) = true
      rw [hEq]; exact hBeq
  | [tA], _ :: _ :: _, h => by
    unfold substTyListMatchFast at h
    have hTail := (Bool.and_eq_true_iff.mp h).2
    simp [substTyListMatchFast] at hTail
  | tA :: _ :: _, [_], h => by
    unfold substTyListMatchFast at h
    have hTail := (Bool.and_eq_true_iff.mp h).2
    simp [substTyListMatchFast] at hTail

/-- Packed per-function context for the inline-free, dict-free `inst_check` fast path. -/
structure InstFastCtx (Wo : Oracle) (X : Exts) where
  fa      : Fun (CoreD Wo X)
  fb      : Fun (CoreD Wo X)
  fi      : MachIface
  w       : InstWitness
  callees : Tree FunId MachIface
  tyCap   : Nat
  tyPack  : Nat
  ty0Id   : Bool

def checkCallerEdgeFast {Wo : Oracle} {X : Exts}
    (fa fb : Fun (CoreD Wo X)) (eA eB : Edge (CoreD Wo X)) : Bool :=
  Nat.beq eA.to eB.to &&
  match treeGetNatFast fa.blocks eA.to, treeGetNatFast fb.blocks eB.to with
  | some dstA, some dstB =>
    Nat.beq dstA.params.length dstB.params.length &&
    Nat.beq eA.args.length dstA.params.length &&
    coreOpndsBeqFast eA.args eB.args
  | _, _ => false

def zipCallerTermFast {Wo : Oracle} {X : Exts}
    (ctx : InstFastCtx Wo X) (termA termB : Term (CoreD Wo X)) : Bool :=
  match termA with
  | .Jump eA =>
    match termB with | .Jump eB => checkCallerEdgeFast ctx.fa ctx.fb eA eB | _ => false
  | .Return retsA =>
    match termB with
    | .Return retsB => Nat.beq retsA.length ctx.fi.retArity && coreOpndsBeqFast retsA retsB
    | _ => false
  | _ => zipCallerTerm ctx.fa ctx.fb ctx.fi ctx.w ctx.callees 0 0 0 0 0 0 0 termA termB

private theorem zipCallerTermFast_eq {Wo : Oracle} {X : Exts}
    (ctx : InstFastCtx Wo X) (bSrc srcAt bTgt tgtAt npA : Nat)
    (termA termB : Term (CoreD Wo X)) :
    zipCallerTermFast ctx termA termB =
      zipCallerTerm ctx.fa ctx.fb ctx.fi ctx.w ctx.callees bSrc srcAt bTgt tgtAt npA 0 0 termA termB := by
  have hEdge : ∀ eA eB, checkCallerEdgeFast ctx.fa ctx.fb eA eB = checkCallerEdge ctx.fa ctx.fb npA 0 0 eA eB := by
    intro eA eB
    unfold checkCallerEdgeFast checkCallerEdge
    rw [treeGetNatFast_eq, treeGetNatFast_eq]
    cases ctx.fa.blocks.getNat eA.to <;> cases ctx.fb.blocks.getNat eB.to <;> try rfl
    rw [coreOpndsBeqFast_eq npA]
  have hEdge0 : ∀ eA eB, checkCallerEdge ctx.fa ctx.fb 0 0 0 eA eB = checkCallerEdge ctx.fa ctx.fb npA 0 0 eA eB := by
    intro eA eB
    unfold checkCallerEdge
    cases ctx.fa.blocks.getNat eA.to <;> cases ctx.fb.blocks.getNat eB.to <;> try rfl
    rw [← coreOpndsBeqFast_eq 0, coreOpndsBeqFast_eq npA]
  have hSw : ∀ cA cB, checkCallerSwitchCases ctx.fa ctx.fb 0 0 0 cA cB = checkCallerSwitchCases ctx.fa ctx.fb npA 0 0 cA cB := by
    intro cA
    induction cA with
    | leaf => intro cB; cases cB <;> rfl
    | node lA kA eA rA ihL ihR =>
      intro cB; cases cB with
      | leaf => rfl
      | node lB kB eB rB =>
        unfold checkCallerSwitchCases
        rw [ihL lB, ihR rB, hEdge0 eA eB]
  cases termA with
  | Jump eA => cases termB <;> simp [zipCallerTermFast, zipCallerTerm, hEdge]
  | Return retsA =>
    cases termB with
    | Return retsB =>
      unfold zipCallerTermFast zipCallerTerm; dsimp only
      rw [coreOpndsBeqFast_eq npA]
    | _ => rfl
  | Branch cA tA fA =>
    cases termB with
    | Branch cB tB fB =>
      change (checkSegOpnd 0 0 0 cA cB && checkCallerEdge ctx.fa ctx.fb 0 0 0 tA tB && checkCallerEdge ctx.fa ctx.fb 0 0 0 fA fB) =
        (checkSegOpnd npA 0 0 cA cB && checkCallerEdge ctx.fa ctx.fb npA 0 0 tA tB && checkCallerEdge ctx.fa ctx.fb npA 0 0 fA fB)
      rw [checkSegOpnd_zero_eq, checkSegOpnd_zero_eq, hEdge0, hEdge0]
    | _ => rfl
  | Switch sA cA dA =>
    cases termB with
    | Switch sB cB dB =>
      change (checkSegOpnd 0 0 0 sA sB && checkCallerEdge ctx.fa ctx.fb 0 0 0 dA dB && checkCallerSwitchCases ctx.fa ctx.fb 0 0 0 cA cB) =
        (checkSegOpnd npA 0 0 sA sB && checkCallerEdge ctx.fa ctx.fb npA 0 0 dA dB && checkCallerSwitchCases ctx.fa ctx.fb npA 0 0 cA cB)
      rw [checkSegOpnd_zero_eq, checkSegOpnd_zero_eq, hEdge0, hSw]
    | _ => rfl
  | TailCall calA argsA =>
    cases calA with
    | Direct gA =>
      cases termB with
      | TailCall calB argsB =>
        cases calB with
        | Direct gB =>
          change ((FunId.beq gA gB && (match ctx.callees.get gA with | some gi => Nat.beq argsA.length gi.arity && Nat.beq gi.retArity ctx.fi.retArity | none => false)) && checkSegOpnds 0 0 0 argsA argsB) =
            ((FunId.beq gA gB && (match ctx.callees.get gA with | some gi => Nat.beq argsA.length gi.arity && Nat.beq gi.retArity ctx.fi.retArity | none => false)) && checkSegOpnds npA 0 0 argsA argsB)
          rw [← coreOpndsBeqFast_eq 0, coreOpndsBeqFast_eq npA]
        | Extern _ => rfl
      | _ => rfl
    | Extern _ => rfl
  | Trap codeA => cases termB <;> rfl

/-- Cold helper for `.Call` / `.CallInd` in `zipCallerSimpleStep` (keeps hot `.Op` spine tiny). -/
def zipCallerSimpleCallCold {Wo : Oracle} {X : Exts}
    (ctx : InstFastCtx Wo X) (bSrc srcAt : Nat)
    (instA instB : Inst (CoreD Wo X)) (resTysA : List TyIx) : Bool :=
  match instA, instB with
  | .Call (.Direct gA) argsA, .Call (.Direct gB) argsB =>
    FunId.beq gA gB &&
    (match treeGetFunIdFast ctx.callees gA with
     | some gi => Nat.beq argsA.length gi.arity && Nat.beq resTysA.length gi.retArity
     | none => false) &&
    coreOpndsBeqFast argsA argsB
  | .Call (.Extern eA) argsA, .Call (.Extern eB) argsB =>
    ExternId.beq eA eB &&
    optNatBeq (lookupSiteFast ctx.fa.sites ctx.w.srcPtSite { blk := bSrc, «at» := srcAt })
              (lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite { blk := bSrc, «at» := srcAt }) &&
    coreOpndsBeqFast argsA argsB
  | .CallInd fnA argsA, .CallInd fnB argsB =>
    coreOpndBeq fnA fnB && coreOpndsBeqFast argsA argsB
  | _, _ => false

/-- Cold helper for trapping `.Op` site check in `zipCallerSimpleStep` (zero `ite`, single `srcPtSite` lookup,
    uses `sitesIndexOk fb.sites w.tgtPtSite` so `tgtPtSite` need not be searched again, skips `.leaf` `siteOrigins`). -/
def zipCallerSimpleSiteCold {Wo : Oracle} {X : Exts}
    (ctx : InstFastCtx Wo X) (bSrc srcAt : Nat) : Bool :=
  let pt : Pt := { blk := bSrc, «at» := srcAt }
  match treeGetNatFast ctx.w.srcPtSite (packPt pt) with
  | none => false
  | some sA =>
    match treeGetNatFast ctx.fa.sites sA with
    | none => false
    | some ptA =>
      match Pt.beq ptA pt with
      | false => false
      | true =>
        match treeGetNatFast ctx.fb.sites sA with
        | none => false
        | some ptB =>
          match Pt.beq ptB pt with
          | false => false
          | true =>
            match ctx.w.siteOrigins with
            | .leaf => true
            | _ =>
              match treeGetNatFast ctx.w.siteOrigins sA with
              | none => true
              | some nt => Nat.beq nt.site sA

/-- 2-accumulator fast instruction step for inline-free, dict-free `inst_check` (zero `ite`!):
    zero `known`/`knownMask`/`dKnown`/`nrA`/`rBase`/`deadMask`/`bTgt`/`tgtAt`/`remInl`/`vis`/`cnt`,
    fused 1-match op check, 5-bit packed `substTyListMatchFast`, 2-arg unrolled `coreOpndsBeqFast`. -/
def zipCallerSimpleStep {Wo : Oracle} {X : Exts}
    (ctx : InstFastCtx Wo X) (bSrc : Nat)
    (headA : Inst (CoreD Wo X) × List TyIx)
    (ih : Nat → List (Inst (CoreD Wo X) × List TyIx) → Bool)
    (srcAt : Nat) (remB : List (Inst (CoreD Wo X) × List TyIx)) : Bool :=
  match remB with
  | [] => false
  | headB :: restB =>
    match substTyListMatchFast ctx.w.tyMap ctx.tyCap ctx.tyPack ctx.ty0Id headA.2 headB.2 with
    | false => false
    | true =>
      match headA.1 with
      | .Op taggedA argsA =>
        match headB.1 with
        | .Op taggedB argsB =>
          match checkTaggedPairFast ctx.w.tyMap taggedA.op taggedB.op with
          | .okPure =>
            match coreOpndsBeqFast argsA argsB with
            | true => ih (Nat.add srcAt 1) restB
            | false => false
          | .okTrap =>
            match coreOpndsBeqFast argsA argsB with
            | false => false
            | true =>
              match zipCallerSimpleSiteCold ctx bSrc srcAt with
              | true => ih (Nat.add srcAt 1) restB
              | false => false
          | .bad => false
        | _ => false
      | _ =>
        match zipCallerSimpleCallCold ctx bSrc srcAt headA.1 headB.1 headA.2 with
        | true => ih (Nat.add srcAt 1) restB
        | false => false

/-- Direct `@List.rec` 2-accumulator caller block body zip (`srcAt`, `remB`) when `w.inlines = []` and `w.dictSpecs = .leaf`. -/
def zipCallerSimple {Wo : Oracle} {X : Exts}
    (ctx : InstFastCtx Wo X) (bSrc : Nat) (termA termB : Term (CoreD Wo X))
    (remA : List (Inst (CoreD Wo X) × List TyIx))
    (srcAt : Nat) (remB : List (Inst (CoreD Wo X) × List TyIx)) : Bool :=
  @List.rec (Inst (CoreD Wo X) × List TyIx)
    (fun _ => Nat → List (Inst (CoreD Wo X) × List TyIx) → Bool)
    (fun _ remB =>
      match remB with
      | [] => zipCallerTermFast ctx termA termB
      | _ :: _ => false)
    (fun headA _ ih srcAt remB => zipCallerSimpleStep ctx bSrc headA ih srcAt remB)
    remA srcAt remB

private theorem zipCallerSimpleSiteCold_implies {Wo : Oracle} {X : Exts}
    (ctx : InstFastCtx Wo X) (hTgtIdx : sitesIndexOk ctx.fb.sites ctx.w.tgtPtSite = true)
    (bSrc srcAt : Nat) (hSite : zipCallerSimpleSiteCold ctx bSrc srcAt = true) :
    (match lookupSiteFast ctx.fa.sites ctx.w.srcPtSite { blk := bSrc, «at» := srcAt },
           lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite { blk := bSrc, «at» := srcAt } with
     | some sA, some sB =>
       Nat.beq sA sB &&
       (match ctx.w.siteOrigins.getNat sB with
        | none => true
        | some nt => Nat.beq nt.site sA)
     | _, _ => false) = true := by
  unfold zipCallerSimpleSiteCold at hSite
  dsimp only at hSite
  rw [treeGetNatFast_eq] at hSite
  cases hSP : ctx.w.srcPtSite.getNat (packPt { blk := bSrc, «at» := srcAt }) with
  | none => rw [hSP] at hSite; nomatch hSite
  | some sA =>
    rw [hSP] at hSite; dsimp only at hSite
    rw [treeGetNatFast_eq] at hSite
    cases hFA : ctx.fa.sites.getNat sA with
    | none => rw [hFA] at hSite; nomatch hSite
    | some ptA =>
      rw [hFA] at hSite; dsimp only at hSite
      cases hEqA : Pt.beq ptA { blk := bSrc, «at» := srcAt } with
      | false => rw [hEqA] at hSite; nomatch hSite
      | true =>
        rw [hEqA] at hSite; dsimp only at hSite
        rw [treeGetNatFast_eq] at hSite
        cases hFB : ctx.fb.sites.getNat sA with
        | none => rw [hFB] at hSite; nomatch hSite
        | some ptB =>
          rw [hFB] at hSite; dsimp only at hSite
          cases hEqB : Pt.beq ptB { blk := bSrc, «at» := srcAt } with
          | false => rw [hEqB] at hSite; nomatch hSite
          | true =>
            rw [hEqB] at hSite; dsimp only at hSite
            have hPtBEq : ptB = { blk := bSrc, «at» := srcAt } := by
              cases ptB with | mk pb pa =>
              unfold Pt.beq at hEqB
              cases hb : Nat.beq pb bSrc with
              | false => rw [hb] at hEqB; nomatch hEqB
              | true =>
                rw [hb] at hEqB; dsimp only at hEqB
                rw [Nat.eq_of_beq_eq_true hb, Nat.eq_of_beq_eq_true hEqB]
            have hTgtAt : ctx.w.tgtPtSite.getNat (packPt ptB) = some sA := by
              unfold sitesIndexOk at hTgtIdx
              have hAll := Tree.all_of_getBy (fun _ _ h => Nat.eq_of_beq_eq_true h) hTgtIdx hFB
              rw [hFB] at hAll
              cases hTG : ctx.w.tgtPtSite.getNat (packPt ptB) with
              | none => rw [hTG] at hAll; nomatch hAll
              | some s' =>
                rw [hTG] at hAll; simp only [Bool.and_eq_true] at hAll
                rw [Nat.eq_of_beq_eq_true hAll.1]
            rw [hPtBEq] at hTgtAt
            have hLookA : lookupSiteFast ctx.fa.sites ctx.w.srcPtSite { blk := bSrc, «at» := srcAt } = some sA := by
              unfold lookupSiteFast; rw [hSP]; dsimp only; rw [hFA]; dsimp only; rw [hEqA]; rfl
            have hLookB : lookupSiteFast ctx.fb.sites ctx.w.tgtPtSite { blk := bSrc, «at» := srcAt } = some sA := by
              unfold lookupSiteFast; rw [hTgtAt]; dsimp only; rw [hFB]; dsimp only; rw [hEqB]; rfl
            rw [hLookA, hLookB]; dsimp only
            rw [Nat.beq_refl, Bool.true_and]
            cases hSO : ctx.w.siteOrigins with
            | leaf => rfl
            | node _ _ _ _ =>
              rw [hSO] at hSite; dsimp only at hSite
              rw [treeGetNatFast_eq] at hSite; exact hSite

private theorem zipCallerSimple_implies_go {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (ctx : InstFastCtx Wo X) (hDict : ctx.w.dictSpecs = .leaf)
    (hTgtIdx : sitesIndexOk ctx.fb.sites ctx.w.tgtPtSite = true)
    (hPack : ctx.tyPack = packTyMapFrom ctx.w.tyMap ctx.tyCap 0)
    (hTy0 : ctx.ty0Id = true → ctx.w.tyMap.get 0 = some 0)
    (bSrc dKnown npA : Nat) (termA termB : Term (CoreD Wo X)) :
    ∀ (remA : List (Inst (CoreD Wo X) × List TyIx)) (srcAt : Nat)
      (remB : List (Inst (CoreD Wo X) × List TyIx)),
      zipCallerSimple ctx bSrc termA termB remA srcAt remB = true →
      ∀ (nrA : Nat) (known : Radix Val) (knownMask vis cnt : Nat),
        zipCallerSeg.go inlined ctx.fa ctx.fb ctx.fi ctx.w ctx.callees bSrc dKnown npA termA
          remA srcAt nrA 0 0 bSrc srcAt known knownMask termB remB [] vis cnt = some ([], vis, cnt)
  | [], srcAt, remB, hFast, nrA, known, knownMask, vis, cnt => by
    cases remB with
    | cons _ _ => nomatch hFast
    | nil =>
      change zipCallerTermFast ctx termA termB = true at hFast
      rw [zipCallerTermFast_eq ctx bSrc srcAt bSrc srcAt npA] at hFast
      change (if zipCallerTerm ctx.fa ctx.fb ctx.fi ctx.w ctx.callees bSrc srcAt bSrc srcAt npA 0 0 termA termB = true
              then some ([], vis, cnt) else none) = some ([], vis, cnt)
      rw [hFast]; rfl
  | headA :: restA, srcAt, remB, hFast, nrA, known, knownMask, vis, cnt => by
    change zipCallerSimpleStep ctx bSrc headA
      (fun s rb => zipCallerSimple ctx bSrc termA termB restA s rb) srcAt remB = true at hFast
    change zipCallerSegStep ctx.fa ctx.fb ctx.w ctx.callees bSrc dKnown npA
      (zipCallerSeg.go inlined ctx.fa ctx.fb ctx.fi ctx.w ctx.callees bSrc dKnown npA termA restA)
      headA.1 headA.2 srcAt nrA 0 0 bSrc srcAt known knownMask termB remB [] vis cnt = some ([], vis, cnt)
    unfold zipCallerSimpleStep at hFast
    unfold zipCallerSegStep
    cases remB with
    | nil => nomatch hFast
    | cons headB restB =>
      rcases headA with ⟨instA, resTysA⟩
      rcases headB with ⟨instB, resTysB⟩
      dsimp only at hFast ⊢
      cases hTys : substTyListMatchFast ctx.w.tyMap ctx.tyCap ctx.tyPack ctx.ty0Id resTysA resTysB with
      | false => rw [hTys] at hFast; nomatch hFast
      | true =>
        rw [hTys] at hFast; dsimp only at hFast
        rw [hPack] at hTys
        rcases substTyListMatchFast_sound hTy0 hTys with ⟨mapped, hSub, hBeq⟩
        rw [hSub]; simp only [hBeq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases instA with
        | Op taggedA argsA =>
          cases instB with
          | Call _ _ | CallInd _ _ => nomatch hFast
          | Op taggedB argsB =>
            dsimp only at hFast ⊢
            cases hPair : checkTaggedPairFast ctx.w.tyMap taggedA.op taggedB.op with
            | bad => rw [hPair] at hFast; nomatch hFast
            | okPure =>
              rw [hPair] at hFast; dsimp only at hFast
              have ⟨hSubst, hNoTrap⟩ := (checkTaggedPairFast_sound ctx.w.tyMap taggedA taggedB).1 hPair
              cases hArgs : coreOpndsBeqFast argsA argsB with
              | false => rw [hArgs] at hFast; nomatch hFast
              | true =>
                rw [hArgs] at hFast; dsimp only at hFast
                rw [coreOpndsBeqFast_eq npA] at hArgs
                simp only [hNoTrap, hSubst, hArgs, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
                exact zipCallerSimple_implies_go inlined ctx hDict hTgtIdx hPack hTy0 bSrc dKnown npA termA termB
                  restA (Nat.add srcAt 1) restB hFast _ _ _ vis cnt
            | okTrap =>
              rw [hPair] at hFast; dsimp only at hFast
              have ⟨hSubst, hCanTrap⟩ := (checkTaggedPairFast_sound ctx.w.tyMap taggedA taggedB).2 hPair
              cases hArgs : coreOpndsBeqFast argsA argsB with
              | false => rw [hArgs] at hFast; nomatch hFast
              | true =>
                rw [hArgs] at hFast; dsimp only at hFast
                cases hSite : zipCallerSimpleSiteCold ctx bSrc srcAt with
                | false => rw [hSite] at hFast; nomatch hFast
                | true =>
                  rw [hSite] at hFast; dsimp only at hFast
                  rw [coreOpndsBeqFast_eq npA] at hArgs
                  have hSite' := zipCallerSimpleSiteCold_implies ctx hTgtIdx bSrc srcAt hSite
                  simp only [hCanTrap, hSubst, hArgs, hSite', Bool.and_true, ↓reduceIte]
                  exact zipCallerSimple_implies_go inlined ctx hDict hTgtIdx hPack hTy0 bSrc dKnown npA termA termB
                    restA (Nat.add srcAt 1) restB hFast _ _ _ vis cnt
        | Call calA argsA =>
          dsimp only at hFast ⊢
          cases hCall : zipCallerSimpleCallCold ctx bSrc srcAt (.Call calA argsA) instB resTysA with
          | false => rw [hCall] at hFast; nomatch hFast
          | true =>
            rw [hCall] at hFast; dsimp only at hFast
            cases instB with
            | Op _ _ | CallInd _ _ => unfold zipCallerSimpleCallCold at hCall; cases calA <;> nomatch hCall
            | Call calB argsB =>
              cases calA <;> cases calB
              · unfold zipCallerSimpleCallCold at hCall
                simp only [treeGetFunIdFast_eq, Bool.and_eq_true] at hCall
                rcases hCall with ⟨⟨hF, hG⟩, hArgs⟩
                rw [coreOpndsBeqFast_eq npA] at hArgs
                simp only [hF, hG, hArgs, Bool.and_true, ↓reduceIte]
                exact zipCallerSimple_implies_go inlined ctx hDict hTgtIdx hPack hTy0 bSrc dKnown npA termA termB
                  restA (Nat.add srcAt 1) restB hFast _ known knownMask vis cnt
              · unfold zipCallerSimpleCallCold at hCall; nomatch hCall
              · unfold zipCallerSimpleCallCold at hCall; nomatch hCall
              · unfold zipCallerSimpleCallCold at hCall
                simp only [Bool.and_eq_true] at hCall
                rcases hCall with ⟨⟨hE, hS⟩, hArgs⟩
                rw [coreOpndsBeqFast_eq npA] at hArgs
                simp only [hE, hS, hArgs, Bool.and_true, ↓reduceIte]
                exact zipCallerSimple_implies_go inlined ctx hDict hTgtIdx hPack hTy0 bSrc dKnown npA termA termB
                  restA (Nat.add srcAt 1) restB hFast _ known knownMask vis cnt
        | CallInd fnA argsA =>
          dsimp only at hFast ⊢
          cases hCall : zipCallerSimpleCallCold ctx bSrc srcAt (.CallInd fnA argsA) instB resTysA with
          | false => rw [hCall] at hFast; nomatch hFast
          | true =>
            rw [hCall] at hFast; dsimp only at hFast
            cases instB with
            | Op _ _ | Call _ _ => unfold zipCallerSimpleCallCold at hCall; nomatch hCall
            | CallInd fnB argsB =>
              unfold zipCallerSimpleCallCold at hCall
              simp only [Bool.and_eq_true] at hCall
              rcases hCall with ⟨hFn, hArgs⟩
              rw [← checkSegOpnd_zero_eq npA] at hFn
              rw [coreOpndsBeqFast_eq npA] at hArgs
              simp only [hDict, Tree.getNat, Tree.getBy, Option.isNone, hFn, hArgs, Bool.and_true, ↓reduceIte]
              exact zipCallerSimple_implies_go inlined ctx hDict hTgtIdx hPack hTy0 bSrc dKnown npA termA termB
                restA (Nat.add srcAt 1) restB hFast _ known knownMask vis cnt

def checkCallerBlockFast {Wo : Oracle} {X : Exts}
    (ctx : InstFastCtx Wo X) (bSrc : Nat) (blkA : Block (CoreD Wo X))
    (vis cnt : Nat) : Option (Nat × Nat) :=
  match bitsTest vis bSrc with
  | true => none
  | false =>
    match treeGetNatFast ctx.fb.blocks bSrc with
    | none => none
    | some blkB =>
      match substTyListMatchFast ctx.w.tyMap ctx.tyCap ctx.tyPack ctx.ty0Id blkA.params blkB.params with
      | false => none
      | true =>
        match zipCallerSimple ctx bSrc blkA.term blkB.term blkA.body 0 blkB.body with
        | true => some (bitsSet vis bSrc, Nat.add cnt 1)
        | false => none

def walkCallerBlocksFast {Wo : Oracle} {X : Exts}
    (ctx : InstFastCtx Wo X)
    (t : Tree Nat (Block (CoreD Wo X))) (vis cnt : Nat) : Option (Nat × Nat) :=
  @Tree.rec Nat (Block (CoreD Wo X))
    (fun _ => Nat → Nat → Option (Nat × Nat))
    (fun v c => some (v, c))
    (fun _ bSrc blkA _ ihL ihR v c =>
      match ihL v c with
      | none => none
      | some (vis1, cnt1) =>
        match checkCallerBlockFast ctx bSrc blkA vis1 cnt1 with
        | none => none
        | some (vis2, cnt2) => ihR vis2 cnt2)
    t vis cnt

private theorem walkCallerBlocksFast_implies {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (ctx : InstFastCtx Wo X) (hDict : ctx.w.dictSpecs = .leaf)
    (hTgtIdx : sitesIndexOk ctx.fb.sites ctx.w.tgtPtSite = true)
    (hPack : ctx.tyPack = packTyMapFrom ctx.w.tyMap ctx.tyCap 0)
    (hTy0 : ctx.ty0Id = true → ctx.w.tyMap.get 0 = some 0) :
    ∀ {t : Tree Nat (Block (CoreD Wo X))} {vis0 cnt0 visF cntF : Nat},
      walkCallerBlocksFast ctx t vis0 cnt0 = some (visF, cntF) →
      walkCallerBlocks inlined ctx.fa ctx.fb ctx.fi ctx.w ctx.callees t [] vis0 cnt0 =
        some ([], visF, cntF)
  | .leaf, _, _, _, _, h => by
    change some (_, _) = some (_, _) at h
    injection h with hEq; cases hEq; rfl
  | .node l bSrc blkA r, vis0, cnt0, visF, cntF, h => by
    rw [walkCallerBlocks_node]
    change (match walkCallerBlocksFast ctx l vis0 cnt0 with
      | none => none
      | some (vis1, cnt1) =>
        match checkCallerBlockFast ctx bSrc blkA vis1 cnt1 with
        | none => none
        | some (vis2, cnt2) => walkCallerBlocksFast ctx r vis2 cnt2) = some (visF, cntF) at h
    cases hL : walkCallerBlocksFast ctx l vis0 cnt0 with
    | none => rw [hL] at h; nomatch h
    | some p1 =>
      rcases p1 with ⟨vis1, cnt1⟩
      rw [hL] at h; dsimp only at h
      rw [walkCallerBlocksFast_implies inlined ctx hDict hTgtIdx hPack hTy0 hL]; dsimp only
      cases hB : checkCallerBlockFast ctx bSrc blkA vis1 cnt1 with
      | none => rw [hB] at h; nomatch h
      | some p2 =>
        rcases p2 with ⟨vis2, cnt2⟩
        rw [hB] at h; dsimp only at h
        have hBFull : checkCallerBlock inlined ctx.fa ctx.fb ctx.fi ctx.w ctx.callees bSrc blkA [] vis1 cnt1 =
            some ([], vis2, cnt2) := by
          unfold checkCallerBlockFast at hB
          unfold checkCallerBlock
          cases hVis : bitsTest vis1 bSrc with
          | true => rw [hVis] at hB; nomatch hB
          | false =>
            rw [hVis] at hB; simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
            rw [treeGetNatFast_eq] at hB
            cases hGet : ctx.fb.blocks.getNat bSrc with
            | none => rw [hGet] at hB; nomatch hB
            | some blkB =>
              rw [hGet] at hB; dsimp only at hB ⊢
              cases hPar : substTyListMatchFast ctx.w.tyMap ctx.tyCap ctx.tyPack ctx.ty0Id blkA.params blkB.params with
              | false => rw [hPar] at hB; nomatch hB
              | true =>
                rw [hPar] at hB; dsimp only at hB
                cases hZip : zipCallerSimple ctx bSrc blkA.term blkB.term blkA.body 0 blkB.body with
                | false => rw [hZip] at hB; nomatch hB
                | true =>
                  rw [hZip] at hB; simp only [Option.some.injEq, Prod.mk.injEq] at hB
                  rcases hB with ⟨rfl, rfl⟩
                  rw [hPack] at hPar
                  rcases substTyListMatchFast_sound hTy0 hPar with ⟨mapped, hSub, hBeq⟩
                  rw [hSub]; simp only [hBeq, ↓reduceIte]
                  exact zipCallerSimple_implies_go inlined ctx hDict hTgtIdx hPack hTy0 bSrc _ blkA.params.length
                    blkA.term blkB.term blkA.body 0 blkB.body hZip 0 .empty 0 (bitsSet vis1 bSrc) (Nat.add cnt1 1)
        rw [hBFull]; dsimp only
        exact walkCallerBlocksFast_implies inlined ctx hDict hTgtIdx hPack hTy0 h

/-- **`inst_check`**:
    Fuses target `wfTypes` / `wfCutSetAcyclic` / `checkSitesMap` checks with verified O(log N)
    reverse site indexes, type/dictionary substitution, `CallInd` specialization, affine-offset
    call inlining, and linear structural zip comparison against `fb`. -/
def inst_check {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (fa fb : Fun (CoreD Wo X)) (fi : MachIface)
    (w : InstWitness) (callees : Tree FunId MachIface) : Bool :=
  Nat.beq fa.arity fi.arity &&
  Nat.beq fb.arity fi.arity &&
  Nat.beq fa.entry fb.entry &&
  instSitesIndexOkBst fa.sites w.srcPtSite &&
  instSitesIndexOkBst fb.sites w.tgtPtSite &&
  inlined.all (fun cid fc =>
    match treeGetFunIdFast w.calleePtSites cid with
    | some cIdx => instSitesIndexOkBst fc.sites cIdx
    | none => false) &&
  (match treeGetNatFast fa.blocks fa.entry, treeGetNatFast fb.blocks fb.entry with
   | some eA, some eB => Nat.beq eA.params.length fi.arity && Nat.beq eB.params.length fi.arity
   | _, _ => false) &&
  match w.inlines, w.dictSpecs with
  | [], .leaf =>
    match checkAndPackTyMap16 fa.spec fb.spec w.paramMap w.tyMap with
    | some tyPack =>
      let ty0Id := Nat.beq (Nat.land tyPack 31) 16
      match walkCallerBlocksFast ⟨fa, fb, fi, w, callees, 16, tyPack, ty0Id⟩ fa.blocks 0 0 with
      | some (_, visitedCnt) => Nat.beq visitedCnt fb.blocks.count
      | none => false
    | none =>
      match checkTyMap fa.spec fb.spec w.paramMap w.tyMap with
      | false => false
      | true =>
        let tyCap := match Nat.blt fa.spec.types.size 16 with | true => fa.spec.types.size | false => 16
        let tyPack := packTyMapFrom w.tyMap tyCap 0
        let ty0Id := Nat.blt 0 tyCap && Nat.beq (Nat.land tyPack 31) 16
        match walkCallerBlocksFast ⟨fa, fb, fi, w, callees, tyCap, tyPack, ty0Id⟩ fa.blocks 0 0 with
        | some (_, visitedCnt) => Nat.beq visitedCnt fb.blocks.count
        | none => false
  | _, _ =>
    checkTyMap fa.spec fb.spec w.paramMap w.tyMap &&
    match walkCallerBlocks inlined fa fb fi w callees fa.blocks w.inlines 0 0 with
    | some ([], _, visitedCnt) => Nat.beq visitedCnt fb.blocks.count
    | _ => false

/-- Collect cited `NoTrap` facts as `Cites` (`FactUse`s for intra-function `Checker` interface). -/
def instCites (_w : InstWitness) : Cites :=
  { facts := [], rules := [] }

/-! ## 7. Environment & Operand Evaluation Lemmas for `inst_sound` -/

private theorem evalOpnds_len {D : Dialect} {np nr : Nat} {env : Radix D.Val} :
    ∀ (os : List (Opnd D)) {vs : List D.Val},
      evalOpnds np nr env os = some vs → vs.length = os.length
  | [], _, h => by simp [evalOpnds] at h; subst h; rfl
  | o :: os, _, h => by
    unfold evalOpnds at h
    cases h1 : evalOpnd np nr env o <;> cases h2 : evalOpnds np nr env os <;>
      simp [h1, h2] at h
    subst h
    simp [evalOpnds_len os h2]

private theorem evalOpnds_append {D : Dialect} {np nr : Nat} {env : Radix D.Val} :
    ∀ (xs ys : List (Opnd D)) {vxs vys : List D.Val},
      evalOpnds np nr env xs = some vxs →
      evalOpnds np nr env ys = some vys →
      evalOpnds np nr env (xs ++ ys) = some (vxs ++ vys)
  | [], _, _, _, hx, hy => by
    simp [evalOpnds] at hx; subst hx; simpa using hy
  | x :: xs, ys, _, _, hx, hy => by
    unfold evalOpnds at hx
    cases h1 : evalOpnd np nr env x <;> cases h2 : evalOpnds np nr env xs <;>
      simp [h1, h2] at hx
    subst hx
    simp [evalOpnds, h1, evalOpnds_append xs ys h2 hy]

private theorem evalOpnds_split {D : Dialect} {np nr : Nat} {env : Radix D.Val} :
    ∀ (xs ys : List (Opnd D)) {allVals : List D.Val},
      evalOpnds np nr env (xs ++ ys) = some allVals →
      ∃ vxs vys,
        evalOpnds np nr env xs = some vxs ∧
        evalOpnds np nr env ys = some vys ∧
        allVals = vxs ++ vys
  | [], ys, allVals, h => ⟨[], allVals, rfl, h, rfl⟩
  | x :: xs, ys, allVals, h => by
    simp only [List.cons_append, evalOpnds] at h
    cases h1 : evalOpnd np nr env x with
    | none => rw [h1] at h; nomatch h
    | some vx =>
      rw [h1] at h; dsimp only at h
      cases h2 : evalOpnds np nr env (xs ++ ys) with
      | none => rw [h2] at h; nomatch h
      | some restVals =>
        rw [h2] at h; injection h with hEq; subst hEq
        rcases evalOpnds_split xs ys h2 with ⟨vxs, vys, hExs, hEys, rfl⟩
        exact ⟨vx :: vxs, vys, by simp [evalOpnds, h1, hExs], hEys, rfl⟩

private theorem listNth_append_left {α : Type} :
    ∀ (xs ys : List α) {i : Nat}, i < xs.length → listNth (xs ++ ys) i = listNth xs i
  | [], _, _, hi => nomatch hi
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, _ + 1, hi => listNth_append_left xs ys (Nat.lt_of_succ_lt_succ hi)

private theorem listNth_append_right {α : Type} :
    ∀ (xs ys : List α) {i : Nat}, xs.length ≤ i → listNth (xs ++ ys) i = listNth ys (i - xs.length)
  | [], _, _, _ => by simp
  | _ :: _, _, 0, hle => nomatch hle
  | _ :: xs, ys, i + 1, hle => by
    simp only [List.cons_append, listNth, List.length_cons, Nat.succ_sub_succ_eq_sub]
    exact listNth_append_right xs ys (Nat.le_of_succ_le_succ hle)

/-- Caller-segment environment correspondence (`envB` at `(npA + rBase, nrB)` agrees with
    `envA` at `(npA, rBase + nrB)` on all slots `< npA + rBase + nrB` outside `deadMask`). -/
structure CallerSegEnvInv
    (dA dB npA nrA rBase nrB capA capB deadMask : Nat)
    (envA envB : Radix Val) : Prop where
  bdA    : Radix.BoundedDepth dA envA
  bdB    : Radix.BoundedDepth dB envB
  capA_p : capA ≤ 16 ^ dA
  capB_p : capB ≤ 16 ^ dB
  fitA   : npA + nrA ≤ capA
  fitB   : (npA + rBase) + nrB ≤ capB
  nr_eq  : nrA = rBase + nrB
  popA   : ∀ j, j < npA + nrA → ∃ v, envA.get j = some v
  agree  : ∀ j, j < npA + nrA → bitsTest deadMask j = false → envB.get j = envA.get j

private theorem callerSegEnvInv_entry
    (blkA blkB : Block (CoreD Wo X)) (ps : List Val)
    (hLenA : ps.length = blkA.params.length)
    (hLenB : ps.length = blkB.params.length) :
    let dA := Radix.depthFor (ps.length + countBlockRes blkA.body)
    let dB := Radix.depthFor (ps.length + countBlockRes blkB.body)
    CallerSegEnvInv dA dB blkA.params.length 0 0 0
      (ps.length + countBlockRes blkA.body) (ps.length + countBlockRes blkB.body) 0
      (Radix.ofListDepth dA ps) (Radix.ofListDepth dB ps) := by
  dsimp only
  let capA := ps.length + countBlockRes blkA.body
  let capB := ps.length + countBlockRes blkB.body
  let dA := Radix.depthFor capA
  let dB := Radix.depthFor capB
  have hPowA : capA ≤ 16 ^ dA := Radix.le_pow_depthFor capA
  have hPowB : capB ≤ 16 ^ dB := Radix.le_pow_depthFor capB
  refine
    { bdA := Radix.boundedDepth_ofListDepthAux dA ps 0 .empty (Radix.boundedDepth_empty dA)
      bdB := Radix.boundedDepth_ofListDepthAux dB ps 0 .empty (Radix.boundedDepth_empty dB)
      capA_p := hPowA
      capB_p := hPowB
      fitA := by omega
      fitB := by omega
      nr_eq := rfl
      popA := by
        intro j hj
        have hjPs : j < ps.length := by omega
        rcases listNth_of_lt ps hjPs with ⟨v, hv⟩
        refine ⟨v, ?_⟩
        show (Radix.ofListDepthAux dA ps 0 .empty).get j = some v
        rw [Radix.get_ofListDepthAux dA ps 0 .empty (Radix.boundedDepth_empty dA) (by omega) j]
        have ht : 0 ≤ j ∧ j < 0 + ps.length := ⟨Nat.zero_le j, by omega⟩
        simp only [ht, and_self, ↓reduceIte, Nat.sub_zero]; exact hv
      agree := by
        intro j hj _
        have hjPs : j < ps.length := by omega
        show (Radix.ofListDepthAux dB ps 0 .empty).get j = (Radix.ofListDepthAux dA ps 0 .empty).get j
        rw [Radix.get_ofListDepthAux dB ps 0 .empty (Radix.boundedDepth_empty dB) (by omega) j,
            Radix.get_ofListDepthAux dA ps 0 .empty (Radix.boundedDepth_empty dA) (by omega) j] }

private theorem ite_true_constructive {α : Type} {p : Prop} [hDec : Decidable p]
    (hp : p) (a b : α) : @ite α p hDec a b = a := by
  cases hDec with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_false_constructive {α : Type} {p : Prop} [hDec : Decidable p]
    (hnp : ¬ p) (a b : α) : @ite α p hDec a b = b := by
  cases hDec with
  | isTrue hp => exact False.elim (hnp hp)
  | isFalse _ => rfl

private theorem callerSegEnvInv_bind {Wo : Oracle} {X : Exts}
    {dA dB npA nrA rBase nrB capA capB deadMask : Nat}
    {envA envB : Radix Val} (resVals : List Val)
    (hInv : CallerSegEnvInv dA dB npA nrA rBase nrB capA capB deadMask envA envB)
    (hFitA' : npA + (nrA + resVals.length) ≤ capA)
    (hFitB' : (npA + rBase) + (nrB + resVals.length) ≤ capB) :
    CallerSegEnvInv dA dB npA (nrA + resVals.length) rBase (nrB + resVals.length)
      capA capB deadMask
      (bindResults (D := CoreD Wo X) dA (npA + nrA) resVals envA)
      (bindResults (D := CoreD Wo X) dB ((npA + rBase) + nrB) resVals envB) := by
  have hStartEq : (npA + rBase) + nrB = npA + nrA := by have := hInv.nr_eq; omega
  rw [hStartEq]
  have hPowA : (npA + nrA) + resVals.length ≤ 16 ^ dA := Nat.le_trans (by omega) hInv.capA_p
  have hPowB : (npA + nrA) + resVals.length ≤ 16 ^ dB := by
    have : npA + nrA + resVals.length ≤ capB := by have := hInv.nr_eq; omega
    exact Nat.le_trans this hInv.capB_p
  refine
    { bdA := by
        rw [bindResults_eq_ofListDepthAux]
        exact Radix.boundedDepth_ofListDepthAux dA resVals (npA + nrA) envA hInv.bdA
      bdB := by
        rw [bindResults_eq_ofListDepthAux]
        exact Radix.boundedDepth_ofListDepthAux dB resVals (npA + nrA) envB hInv.bdB
      capA_p := hInv.capA_p
      capB_p := hInv.capB_p
      fitA := hFitA'
      fitB := hFitB'
      nr_eq := by have := hInv.nr_eq; omega
      popA := by
        intro j hj
        rw [bindResults_eq_ofListDepthAux,
            Radix.get_ofListDepthAux dA resVals (npA + nrA) envA hInv.bdA hPowA j]
        by_cases hLo : npA + nrA ≤ j
        · by_cases hHi : j < (npA + nrA) + resVals.length
          · rw [ite_true_constructive ⟨hLo, hHi⟩]
            exact listNth_of_lt resVals (by omega)
          · have hnc : ¬ (npA + nrA ≤ j ∧ j < (npA + nrA) + resVals.length) := fun h => hHi h.2
            rw [ite_false_constructive hnc]
            exact hInv.popA j (by omega)
        · have hnc : ¬ (npA + nrA ≤ j ∧ j < (npA + nrA) + resVals.length) := fun h => hLo h.1
          rw [ite_false_constructive hnc]
          exact hInv.popA j (by omega)
      agree := by
        intro j hj hNotDead
        rw [bindResults_eq_ofListDepthAux, bindResults_eq_ofListDepthAux,
            Radix.get_ofListDepthAux dB resVals (npA + nrA) envB hInv.bdB hPowB j,
            Radix.get_ofListDepthAux dA resVals (npA + nrA) envA hInv.bdA hPowA j]
        by_cases hLo : npA + nrA ≤ j
        · by_cases hHi : j < (npA + nrA) + resVals.length
          · rw [ite_true_constructive ⟨hLo, hHi⟩, ite_true_constructive ⟨hLo, hHi⟩]
          · have hnc : ¬ (npA + nrA ≤ j ∧ j < (npA + nrA) + resVals.length) := fun h => hHi h.2
            rw [ite_false_constructive hnc, ite_false_constructive hnc]
            exact hInv.agree j (by omega) hNotDead
        · have hnc : ¬ (npA + nrA ≤ j ∧ j < (npA + nrA) + resVals.length) := fun h => hLo h.1
          rw [ite_false_constructive hnc, ite_false_constructive hnc]
          exact hInv.agree j (by omega) hNotDead }

private theorem checkSegOpnd_eval {Wo : Oracle} {X : Exts}
    {dA dB npA nrA rBase nrB capA capB deadMask : Nat}
    {envA envB : Radix Val}
    (hInv : CallerSegEnvInv dA dB npA nrA rBase nrB capA capB deadMask envA envB)
    {opA opB : Opnd (CoreD Wo X)} {v : Val}
    (hChk : checkSegOpnd npA rBase deadMask opA opB = true)
    (hEvA : evalOpnd npA nrA envA opA = some v) :
    evalOpnd (npA + rBase) nrB envB opB = some v := by
  unfold checkSegOpnd at hChk
  simp only [Bool.and_eq_true] at hChk
  have hOpEq := coreOpnd_eq_of_beq hChk.2
  subst hOpEq
  cases opA with
  | Lit v0 =>
    simp [evalOpnd] at hEvA; subst hEvA; rfl
  | Param k =>
    simp only [Bool.not_eq_true'] at hChk
    unfold evalOpnd at hEvA
    cases hk : natBlt k npA <;> simp [hk] at hEvA
    have hkLt : k < npA := natBlt_eq_true.mp hk
    have hkB : natBlt k (npA + rBase) = true := natBlt_eq_true.mpr (by omega)
    simp only [remapSegOpnd, evalOpnd, hkB, ↓reduceIte]
    rw [hInv.agree k (by omega) hChk.1]; exact hEvA
  | Res r =>
    simp only [Bool.not_eq_true'] at hChk
    unfold evalOpnd at hEvA
    cases hr : natBlt r nrA <;> simp [hr] at hEvA
    have hrLt : r < nrA := natBlt_eq_true.mp hr
    have hNrEq := hInv.nr_eq
    dsimp only [remapSegOpnd]
    cases hrBase : natBlt r rBase with
    | true =>
      have hrb : r < rBase := natBlt_eq_true.mp hrBase
      have hkB : natBlt (npA + r) (npA + rBase) = true := natBlt_eq_true.mpr (by omega)
      simp only [evalOpnd, hkB, ↓reduceIte]
      rw [hInv.agree (npA + r) (by omega) hChk.1]; exact hEvA
    | false =>
      have hrb : ¬ (r < rBase) := natBlt_eq_false.mp hrBase
      have hrB : natBlt (r - rBase) nrB = true := natBlt_eq_true.mpr (by omega)
      have hIdx : (npA + rBase) + (r - rBase) = npA + r := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, evalOpnd, hrB, hIdx]
      rw [hInv.agree (npA + r) (by omega) hChk.1]; exact hEvA

private theorem checkSegOpnds_eval {Wo : Oracle} {X : Exts}
    {dA dB npA nrA rBase nrB capA capB deadMask : Nat}
    {envA envB : Radix Val}
    (hInv : CallerSegEnvInv dA dB npA nrA rBase nrB capA capB deadMask envA envB) :
    ∀ {opsA opsB : List (Opnd (CoreD Wo X))} {vals : List Val},
      checkSegOpnds npA rBase deadMask opsA opsB = true →
      evalOpnds npA nrA envA opsA = some vals →
      evalOpnds (npA + rBase) nrB envB opsB = some vals
  | [], [], _, _, hEv => by simp [evalOpnds] at hEv ⊢; exact hEv
  | [], _ :: _, _, hChk, _ => nomatch hChk
  | _ :: _, [], _, hChk, _ => nomatch hChk
  | a :: as_, b :: bs, _, hChk, hEv => by
    change (match checkSegOpnd npA rBase deadMask a b with
      | false => false | true => checkSegOpnds npA rBase deadMask as_ bs) = true at hChk
    cases hHead : checkSegOpnd npA rBase deadMask a b with
    | false => rw [hHead] at hChk; nomatch hChk
    | true =>
      rw [hHead] at hChk; dsimp only at hChk
      unfold evalOpnds at hEv
      cases h1 : evalOpnd npA nrA envA a <;> cases h2 : evalOpnds npA nrA envA as_ <;>
        simp [h1, h2] at hEv
      subst hEv
      simp [evalOpnds, checkSegOpnd_eval hInv hHead h1, checkSegOpnds_eval hInv hChk h2]

private theorem knownEnvSound_bind {Wo : Oracle} {X : Exts}
    {dKnown dA np nr : Nat} {known env : Radix Val} {knownMask : Nat} {resVals : List Val}
    (hKnown : KnownEnvSound dKnown (np + nr) known env knownMask)
    (hBdA : Radix.BoundedDepth dA env)
    (hPowA : (np + nr) + resVals.length ≤ 16 ^ dA) :
    KnownEnvSound dKnown (np + (nr + resVals.length)) known
      (bindResults (D := CoreD Wo X) dA (np + nr) resVals env) knownMask := by
  refine ⟨hKnown.1, ?_⟩
  intro j v hG
  rcases hKnown.2 j v hG with ⟨hjLt, hMask, hEnvJ⟩
  refine ⟨by omega, hMask, ?_⟩
  rw [bindResults_eq_ofListDepthAux,
      Radix.get_ofListDepthAux dA resVals (np + nr) env hBdA hPowA j]
  split
  · exfalso; omega
  · exact hEnvJ

private theorem stepKnownOp_sound {Wo : Oracle} {X : Exts}
    {dKnown dA np nr : Nat} {known env : Radix Val} {knownMask : Nat}
    {tagged : Tagged} {argOpnds : List (Opnd (CoreD Wo X))} {argVals : List Val}
    {vOut : Val} {s s' : CoreTrace}
    (hKnown : KnownEnvSound dKnown (np + nr) known env knownMask)
    (hBdA : Radix.BoundedDepth dA env)
    (hPowK : np + nr < 16 ^ dKnown)
    (hPowA : np + nr < 16 ^ dA)
    (hEv : evalOpnds np nr env argOpnds = some argVals)
    (hStep : coreStepOp X tagged argVals s = .Next [vOut] s') :
    let (known', mask') := stepKnownOp dKnown np nr known knownMask tagged argOpnds
    KnownEnvSound dKnown (np + (nr + 1)) known' (bindResults (D := CoreD Wo X) dA (np + nr) [vOut] env) mask' := by
  have putHelper :
      ∀ (vKnown : Val), vKnown = vOut →
        KnownEnvSound dKnown (np + (nr + 1))
          (known.putDepth dKnown (np + nr) vKnown)
          (bindResults (D := CoreD Wo X) dA (np + nr) [vOut] env)
          (bitsSet knownMask (np + nr)) := by
    intro vKnown hEqV; subst hEqV
    refine ⟨Radix.boundedDepth_putDepth dKnown known (np + nr) vKnown hKnown.1, ?_⟩
    intro j vj hG
    by_cases hEq : j = np + nr
    · subst hEq
      rw [Radix.get_putDepth_self dKnown known (np + nr) vKnown hPowK] at hG
      injection hG with hV; subst hV
      refine ⟨by omega, bitsTest_set_self knownMask (np + nr), ?_⟩
      simp only [bindResults]
      exact Radix.get_putDepth_self dA env (np + nr) vKnown hPowA
    · rw [Radix.get_putDepth_ne dKnown known (np + nr) j vKnown hKnown.1 hPowK hEq] at hG
      rcases hKnown.2 j vj hG with ⟨hjLt, hBit, hEnvJ⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [bitsTest_set_ne knownMask (np + nr) j hEq]; exact hBit
      · simp only [bindResults]
        rw [Radix.get_putDepth_ne dA env (np + nr) j vKnown hBdA hPowA hEq]; exact hEnvJ
  have keepHelper :
      KnownEnvSound dKnown (np + (nr + 1)) known (bindResults (D := CoreD Wo X) dA (np + nr) [vOut] env) knownMask :=
    knownEnvSound_bind (resVals := [vOut]) hKnown hBdA (Nat.succ_le_of_lt hPowA)
  unfold stepKnownOp
  cases hOp : tagged.op <;> dsimp only
  all_goals try exact keepHelper
  · -- Make
    cases hK : evalKnownOpnds np nr known argOpnds with
    | none => exact keepHelper
    | some kVals =>
      dsimp only
      have hEvK := evalKnownOpnds_sound hKnown argOpnds hK
      rw [hEv] at hEvK; injection hEvK with hEqVals; subst hEqVals
      have hStep' : coreStepOp X tagged argVals s = .Next [vOut] s' := hStep
      unfold coreStepOp at hStep'; rw [hOp] at hStep'; simp at hStep'
      exact putHelper _ hStep'.1
  · -- Get
    cases argOpnds with
    | nil => exact keepHelper
    | cons aggOp restOps =>
      cases restOps with
      | cons _ _ => exact keepHelper
      | nil =>
        dsimp only
        cases hKA : evalKnownOpnd np nr known aggOp with
        | none => exact keepHelper
        | some kv =>
          cases kv with
          | Agg tg fields =>
            dsimp only
            cases hFG : fields.get _ with
            | none => exact keepHelper
            | some fv =>
              dsimp only
              cases hTok : valHasTokBool fv with
              | true => exact keepHelper
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hEvA := evalKnownOpnd_sound hKnown aggOp hKA
                simp [evalOpnds, hEvA] at hEv; subst hEv
                have hStep' : coreStepOp X tagged [.Agg tg fields] s = .Next [vOut] s' := hStep
                unfold coreStepOp at hStep'; rw [hOp] at hStep'
                simp [hFG, hTok] at hStep'
                exact putHelper _ hStep'.1
          | _ => exact keepHelper
  · -- FnRef
    cases argOpnds with
    | cons _ _ => exact keepHelper
    | nil =>
      dsimp only
      simp [evalOpnds] at hEv; subst hEv
      have hStep' : coreStepOp X tagged [] s = .Next [vOut] s' := hStep
      unfold coreStepOp at hStep'; rw [hOp] at hStep'; simp at hStep'
      exact putHelper _ hStep'.1

/-! ### Inlined-Callee Environment Invariant (`CalleeEnvInv`) -/

structure CalleeEnvInv
    (dC dB valOff npC nrC capC capB : Nat)
    (passVals : List Val) (envC envB : Radix Val) : Prop where
  bdC      : Radix.BoundedDepth dC envC
  bdB      : Radix.BoundedDepth dB envB
  capC_p   : capC ≤ 16 ^ dC
  capB_p   : capB ≤ 16 ^ dB
  fitC     : npC + nrC ≤ capC
  fitB     : (valOff + npC) + nrC ≤ capB
  pass_len : passVals.length = valOff
  pass_eq  : ∀ j, j < valOff → envB.get j = listNth passVals j
  callee_eq : ∀ s, s < npC + nrC → (∃ v, envC.get s = some v) ∧ envB.get (valOff + s) = envC.get s

private theorem calleeEnvInv_entry
    (cBlk blkB : Block (CoreD Wo X)) (passVals cParams : List Val)
    (hPassLen : passVals.length = valOff)
    (hCLen : cParams.length = cBlk.params.length)
    (hBLen : (passVals ++ cParams).length = blkB.params.length) :
    let dC := Radix.depthFor (cParams.length + countBlockRes cBlk.body)
    let dB := Radix.depthFor ((passVals ++ cParams).length + countBlockRes blkB.body)
    CalleeEnvInv dC dB valOff cBlk.params.length 0
      (cParams.length + countBlockRes cBlk.body)
      ((passVals ++ cParams).length + countBlockRes blkB.body)
      passVals
      (Radix.ofListDepth dC cParams)
      (Radix.ofListDepth dB (passVals ++ cParams)) := by
  dsimp only
  let capC := cParams.length + countBlockRes cBlk.body
  let capB := (passVals ++ cParams).length + countBlockRes blkB.body
  let dC := Radix.depthFor capC
  let dB := Radix.depthFor capB
  have hPowC : capC ≤ 16 ^ dC := Radix.le_pow_depthFor capC
  have hPowB : capB ≤ 16 ^ dB := Radix.le_pow_depthFor capB
  have hAppLen : (passVals ++ cParams).length = valOff + cBlk.params.length := by
    rw [List.length_append, hPassLen, hCLen]
  refine
    { bdC := Radix.boundedDepth_ofListDepthAux dC cParams 0 .empty (Radix.boundedDepth_empty dC)
      bdB := Radix.boundedDepth_ofListDepthAux dB (passVals ++ cParams) 0 .empty (Radix.boundedDepth_empty dB)
      capC_p := hPowC
      capB_p := hPowB
      fitC := by omega
      fitB := by omega
      pass_len := hPassLen
      pass_eq := by
        intro j hj
        show (Radix.ofListDepthAux dB (passVals ++ cParams) 0 .empty).get j = listNth passVals j
        rw [Radix.get_ofListDepthAux dB (passVals ++ cParams) 0 .empty (Radix.boundedDepth_empty dB) (by omega) j]
        have ht : 0 ≤ j ∧ j < 0 + (passVals ++ cParams).length := ⟨Nat.zero_le j, by omega⟩
        simp only [ht, and_self, ↓reduceIte, Nat.sub_zero]
        exact listNth_append_left passVals cParams (by omega)
      callee_eq := by
        intro s hs
        have hsLt : s < cParams.length := by omega
        rcases listNth_of_lt cParams hsLt with ⟨v, hv⟩
        have hGetC : (Radix.ofListDepthAux dC cParams 0 .empty).get s = some v := by
          rw [Radix.get_ofListDepthAux dC cParams 0 .empty (Radix.boundedDepth_empty dC) (by omega) s]
          have ht : 0 ≤ s ∧ s < 0 + cParams.length := ⟨Nat.zero_le s, by omega⟩
          simp only [ht, and_self, ↓reduceIte, Nat.sub_zero]; exact hv
        refine ⟨⟨v, hGetC⟩, ?_⟩
        show (Radix.ofListDepthAux dB (passVals ++ cParams) 0 .empty).get (valOff + s) =
             (Radix.ofListDepthAux dC cParams 0 .empty).get s
        rw [hGetC,
            Radix.get_ofListDepthAux dB (passVals ++ cParams) 0 .empty (Radix.boundedDepth_empty dB) (by omega) (valOff + s)]
        have ht : 0 ≤ valOff + s ∧ valOff + s < 0 + (passVals ++ cParams).length := ⟨Nat.zero_le _, by omega⟩
        simp only [ht, and_self, ↓reduceIte, Nat.sub_zero]
        rw [listNth_append_right passVals cParams (by omega)]
        have hSub : valOff + s - passVals.length = s := by omega
        rw [hSub]; exact hv }

private theorem calleeEnvInv_bind {Wo : Oracle} {X : Exts}
    {dC dB valOff npC nrC capC capB : Nat}
    {passVals : List Val} {envC envB : Radix Val} (resVals : List Val)
    (hInv : CalleeEnvInv dC dB valOff npC nrC capC capB passVals envC envB)
    (hFitC' : npC + (nrC + resVals.length) ≤ capC)
    (hFitB' : (valOff + npC) + (nrC + resVals.length) ≤ capB) :
    CalleeEnvInv dC dB valOff npC (nrC + resVals.length) capC capB passVals
      (bindResults (D := CoreD Wo X) dC (npC + nrC) resVals envC)
      (bindResults (D := CoreD Wo X) dB ((valOff + npC) + nrC) resVals envB) := by
  have hPowC : (npC + nrC) + resVals.length ≤ 16 ^ dC := Nat.le_trans (by omega) hInv.capC_p
  have hPowB : ((valOff + npC) + nrC) + resVals.length ≤ 16 ^ dB := Nat.le_trans (by omega) hInv.capB_p
  refine
    { bdC := by
        rw [bindResults_eq_ofListDepthAux]
        exact Radix.boundedDepth_ofListDepthAux dC resVals (npC + nrC) envC hInv.bdC
      bdB := by
        rw [bindResults_eq_ofListDepthAux]
        exact Radix.boundedDepth_ofListDepthAux dB resVals ((valOff + npC) + nrC) envB hInv.bdB
      capC_p := hInv.capC_p
      capB_p := hInv.capB_p
      fitC := hFitC'
      fitB := hFitB'
      pass_len := hInv.pass_len
      pass_eq := by
        intro j hj
        rw [bindResults_eq_ofListDepthAux,
            Radix.get_ofListDepthAux dB resVals ((valOff + npC) + nrC) envB hInv.bdB hPowB j]
        split
        · exfalso; omega
        · exact hInv.pass_eq j hj
      callee_eq := by
        intro s hs
        rw [bindResults_eq_ofListDepthAux, bindResults_eq_ofListDepthAux,
            Radix.get_ofListDepthAux dC resVals (npC + nrC) envC hInv.bdC hPowC s,
            Radix.get_ofListDepthAux dB resVals ((valOff + npC) + nrC) envB hInv.bdB hPowB (valOff + s)]
        by_cases hNew : npC + nrC ≤ s
        · have hcC : npC + nrC ≤ s ∧ s < (npC + nrC) + resVals.length := ⟨hNew, by omega⟩
          have hcB : (valOff + npC) + nrC ≤ valOff + s ∧
                     valOff + s < ((valOff + npC) + nrC) + resVals.length := ⟨by omega, by omega⟩
          simp only [hcC, hcB, and_self, ↓reduceIte]
          have hSubEq : valOff + s - (valOff + npC + nrC) = s - (npC + nrC) := by omega
          rw [hSubEq]
          exact ⟨listNth_of_lt resVals (by omega), rfl⟩
        · have hncC : ¬ (npC + nrC ≤ s ∧ s < (npC + nrC) + resVals.length) := fun h => hNew h.1
          have hncB : ¬ ((valOff + npC) + nrC ≤ valOff + s ∧
                         valOff + s < ((valOff + npC) + nrC) + resVals.length) := by
            intro h; apply hNew; omega
          simp only [hncC, hncB, ↓reduceIte]
          exact hInv.callee_eq s (by omega) }

private theorem shiftCalleeOpnd_eval {Wo : Oracle} {X : Exts}
    {dC dB valOff npC nrC capC capB : Nat}
    {passVals : List Val} {envC envB : Radix Val}
    (hInv : CalleeEnvInv dC dB valOff npC nrC capC capB passVals envC envB)
    {opC opB : Opnd (CoreD Wo X)} {v : Val}
    (hEq : coreOpndBeq (shiftCalleeOpnd valOff opC) opB = true)
    (hEvC : evalOpnd npC nrC envC opC = some v) :
    evalOpnd (valOff + npC) nrC envB opB = some v := by
  have hOpEq := coreOpnd_eq_of_beq hEq
  subst hOpEq
  cases opC with
  | Lit v0 => simp [evalOpnd] at hEvC; subst hEvC; rfl
  | Param k =>
    unfold evalOpnd at hEvC
    cases hk : natBlt k npC <;> simp [hk] at hEvC
    have hkLt : k < npC := natBlt_eq_true.mp hk
    have hkB : natBlt (valOff + k) (valOff + npC) = true := natBlt_eq_true.mpr (by omega)
    simp only [shiftCalleeOpnd, evalOpnd, hkB, ↓reduceIte]
    rw [(hInv.callee_eq k (by omega)).2]; exact hEvC
  | Res r =>
    unfold evalOpnd at hEvC
    cases hr : natBlt r nrC <;> simp [hr] at hEvC
    have hrLt : r < nrC := natBlt_eq_true.mp hr
    simp only [shiftCalleeOpnd, evalOpnd, hr, ↓reduceIte]
    have hAssoc : (valOff + npC) + r = valOff + (npC + r) := by omega
    rw [hAssoc, (hInv.callee_eq (npC + r) (by omega)).2]; exact hEvC

private theorem checkCalleeOpnds_eval {Wo : Oracle} {X : Exts}
    {dC dB valOff npC nrC capC capB : Nat}
    {passVals : List Val} {envC envB : Radix Val}
    (hInv : CalleeEnvInv dC dB valOff npC nrC capC capB passVals envC envB) :
    ∀ {opsC opsB : List (Opnd (CoreD Wo X))} {vals : List Val},
      checkCalleeOpnds valOff opsC opsB = true →
      evalOpnds npC nrC envC opsC = some vals →
      evalOpnds (valOff + npC) nrC envB opsB = some vals
  | [], [], _, _, hEv => by simp [evalOpnds] at hEv ⊢; exact hEv
  | [], _ :: _, _, hChk, _ => nomatch hChk
  | _ :: _, [], _, hChk, _ => nomatch hChk
  | c :: cs, b :: bs, _, hChk, hEv => by
    simp only [checkCalleeOpnds, Bool.and_eq_true] at hChk
    unfold evalOpnds at hEv
    cases h1 : evalOpnd npC nrC envC c <;> cases h2 : evalOpnds npC nrC envC cs <;>
      simp [h1, h2] at hEv
    subst hEv
    simp [evalOpnds, shiftCalleeOpnd_eval hInv hChk.1 h1, checkCalleeOpnds_eval hInv hChk.2 h2]

private theorem list_drop_eq_cons_of_listNth {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α),
      listNth xs i = some v → List.drop i xs = v :: List.drop (i + 1) xs
  | [], _, _, h => nomatch h
  | x :: _, 0, v, h => by injection h with hEq; subst hEq; rfl
  | _ :: xs, i + 1, v, h => list_drop_eq_cons_of_listNth xs i v h

private theorem stripCalleePassthrough_eval {Wo : Oracle} {X : Exts}
    {dC dB valOff npC nrC capC capB : Nat}
    {passVals : List Val} {envC envB : Radix Val}
    (hInv : CalleeEnvInv dC dB valOff npC nrC capC capB passVals envC envB) :
    ∀ (remCount : Nat), remCount ≤ valOff →
      ∀ {allArgs remArgs : List (Opnd (CoreD Wo X))} {remVals : List Val},
        stripCalleePassthrough valOff remCount allArgs = some remArgs →
        evalOpnds (valOff + npC) nrC envB remArgs = some remVals →
        evalOpnds (valOff + npC) nrC envB allArgs =
          some (List.drop (valOff - remCount) passVals ++ remVals)
  | 0, _, _, _, _, hStrip, hEvRem => by
    simp [stripCalleePassthrough] at hStrip; subst hStrip
    have hDrop : List.drop (valOff - 0) passVals = [] := by
      rw [Nat.sub_zero, ← hInv.pass_len]; exact List.drop_length
    rw [hDrop, List.nil_append]; exact hEvRem
  | _ + 1, _, [], _, _, hStrip, _ => nomatch hStrip
  | k + 1, hle, o :: os, remArgs, remVals, hStrip, hEvRem => by
    unfold stripCalleePassthrough at hStrip
    dsimp only at hStrip
    cases hEq : coreOpndBeq o (.Param (valOff - (k + 1))) with
    | false => rw [hEq] at hStrip; nomatch hStrip
    | true =>
      rw [hEq] at hStrip; simp only [↓reduceIte] at hStrip
      have ho : o = .Param (valOff - (k + 1)) := coreOpnd_eq_of_beq hEq
      subst ho
      have hIdxLt : valOff - (k + 1) < valOff := by omega
      have hkB : natBlt (valOff - (k + 1)) (valOff + npC) = true := natBlt_eq_true.mpr (by omega)
      rcases listNth_of_lt passVals (by rw [hInv.pass_len]; exact hIdxLt) with ⟨vp, hvp⟩
      have hEvO : evalOpnd (D := CoreD Wo X) (valOff + npC) nrC envB (.Param (valOff - (k + 1))) = some vp := by
        simp only [evalOpnd, hkB, ↓reduceIte]
        rw [hInv.pass_eq _ hIdxLt]; exact hvp
      have hSubRest := stripCalleePassthrough_eval hInv k (by omega) hStrip hEvRem
      have hDropEq : List.drop (valOff - (k + 1)) passVals = vp :: List.drop (valOff - k) passVals := by
        have hStepIdx : valOff - k = (valOff - (k + 1)) + 1 := by omega
        rw [hStepIdx]
        exact list_drop_eq_cons_of_listNth passVals (valOff - (k + 1)) vp hvp
      rw [hDropEq, List.cons_append]
      simp [evalOpnds, hEvO, hSubRest]

/-- At an `InlineSite` jump from a caller segment (`npB = npA + rBase`, `valOff = npA + nrA`),
    evaluating `allJmpArgs` where `stripCallerPassthrough` succeeded produces `passVals ++ argVals`
    where `passVals.length = valOff` and `listNth passVals s = envA.get s` for every non-dead `s < valOff`! -/
private theorem stripCallerPassthrough_eval {Wo : Oracle} {X : Exts}
    {dA dB npA nrA rBase nrB capA capB prevDead : Nat}
    {envA envB : Radix Val} (newDead : Nat)
    (hInv : CallerSegEnvInv dA dB npA nrA rBase nrB capA capB prevDead envA envB)
    (hDeadSub : bitsSubset prevDead newDead = true) :
    ∀ (remCount : Nat), remCount ≤ npA + nrA →
      ∀ {allArgs remArgs : List (Opnd (CoreD Wo X))} {remVals : List Val},
        stripCallerPassthrough (npA + rBase) (npA + nrA) newDead remCount allArgs = some remArgs →
        evalOpnds (npA + rBase) nrB envB remArgs = some remVals →
        ∃ passSuffix : List Val,
          passSuffix.length = remCount ∧
          evalOpnds (npA + rBase) nrB envB allArgs = some (passSuffix ++ remVals) ∧
          (∀ i, i < remCount →
            let s := (npA + nrA) - remCount + i
            bitsTest newDead s = false →
            listNth passSuffix i = envA.get s)
  | 0, _, _, _, _, hStrip, hEvRem => by
    simp [stripCallerPassthrough] at hStrip; subst hStrip
    exact ⟨[], rfl, hEvRem, fun _ hi => nomatch hi⟩
  | k + 1, hle, [], _, _, hStrip, _ => nomatch hStrip
  | k + 1, hle, o :: os, remArgs, remVals, hStrip, hEvRem => by
    unfold stripCallerPassthrough at hStrip
    dsimp only at hStrip
    let s0 := (npA + nrA) - (k + 1)
    let expected : Opnd (CoreD Wo X) :=
      if bitsTest newDead s0 then .Lit .Unit
      else if natBlt s0 (npA + rBase) then .Param s0
      else .Res (s0 - (npA + rBase))
    cases hEq : coreOpndBeq o expected with
    | false => change (if coreOpndBeq o expected then _ else none) = _ at hStrip; rw [hEq] at hStrip; nomatch hStrip
    | true =>
      change (if coreOpndBeq o expected then _ else none) = _ at hStrip
      rw [hEq] at hStrip; simp only [↓reduceIte] at hStrip
      have ho : o = expected := coreOpnd_eq_of_beq hEq
      subst ho
      rcases stripCallerPassthrough_eval newDead hInv hDeadSub k (by omega) hStrip hEvRem with
        ⟨restPass, hLenRest, hEvOs, hNthRest⟩
      have hs0Lt : s0 < npA + nrA := by omega
      have prevFalseOfNewFalse : bitsTest newDead s0 = false → bitsTest prevDead s0 = false := by
        intro hNF
        unfold bitsSubset at hDeadSub
        have hEqAnd : Nat.land prevDead newDead = prevDead := Nat.eq_of_beq_eq_true hDeadSub
        rw [bitsTest_eq_testBit] at hNF ⊢
        rw [← hEqAnd]
        change (prevDead &&& newDead).testBit s0 = false
        rw [Nat.testBit_and, hNF, Bool.and_false]
      cases hDead0 : bitsTest newDead s0 with
      | true =>
        have hEvHead : evalOpnd (npA + rBase) nrB envB expected = some .Unit := by
          simp [expected, hDead0, evalOpnd]
        refine ⟨.Unit :: restPass, by simp [hLenRest], by simp [evalOpnds, hEvHead, hEvOs], ?_⟩
        intro i hi
        cases i with
        | zero =>
          dsimp only
          have hsEq : (npA + nrA) - (k + 1) + 0 = s0 := by omega
          rw [hsEq, hDead0]; intro hF; nomatch hF
        | succ i' =>
          dsimp only [listNth]
          have hShift : (npA + nrA) - (k + 1) + (i' + 1) = (npA + nrA) - k + i' := by omega
          rw [hShift]
          exact hNthRest i' (Nat.lt_of_succ_lt_succ hi)
      | false =>
        have hPrevF := prevFalseOfNewFalse hDead0
        rcases hInv.popA s0 hs0Lt with ⟨vs0, hGetA0⟩
        have hGetB0 : envB.get s0 = some vs0 := by
          rw [hInv.agree s0 hs0Lt hPrevF]; exact hGetA0
        have hEvHead : evalOpnd (npA + rBase) nrB envB expected = some vs0 := by
          dsimp only [expected]
          rw [hDead0]; simp only [Bool.false_eq_true, ↓reduceIte]
          cases hLtB : natBlt s0 (npA + rBase) with
          | true =>
            simp [evalOpnd, hLtB, hGetB0]
          | false =>
            have hGeB : ¬ (s0 < npA + rBase) := natBlt_eq_false.mp hLtB
            have hResLt : natBlt (s0 - (npA + rBase)) nrB = true := by
              have := hInv.nr_eq; exact natBlt_eq_true.mpr (by omega)
            have hAdd : (npA + rBase) + (s0 - (npA + rBase)) = s0 := by omega
            simp [evalOpnd, hResLt, hAdd, hGetB0]
        refine ⟨vs0 :: restPass, by simp [hLenRest], by simp [evalOpnds, hEvHead, hEvOs], ?_⟩
        intro i hi
        cases i with
        | zero =>
          dsimp only [listNth]
          have hsEq : (npA + nrA) - (k + 1) + 0 = s0 := by omega
          rw [hsEq]; intro _; exact hGetA0.symm
        | succ i' =>
          dsimp only [listNth]
          have hShift : (npA + nrA) - (k + 1) + (i' + 1) = (npA + nrA) - k + i' := by omega
          rw [hShift]
          exact hNthRest i' (Nat.lt_of_succ_lt_succ hi)

/-- Entering `contBlk` with `passVals ++ retVals` (after binding `retVals` into `envA` at `npA + nrA`)
    re-establishes `CallerSegEnvInv` AND `KnownEnvSound` at `rBase' = nrA + retVals.length`! -/
private theorem contBlk_reestablishes_inv {Wo : Oracle} {X : Exts}
    {dA dKnown npA nrA capA : Nat}
    {envA known : Radix Val} {knownMask newDead : Nat}
    (contBlkB : Block (CoreD Wo X))
    (passVals retVals : List Val)
    (hBdA : Radix.BoundedDepth dA envA)
    (hCapAPow : capA ≤ 16 ^ dA)
    (hFitAAfter : npA + (nrA + retVals.length) ≤ capA)
    (hPopA : ∀ j, j < npA + nrA → ∃ v, envA.get j = some v)
    (hPassLen : passVals.length = npA + nrA)
    (hPassAgree : ∀ s, s < npA + nrA → bitsTest newDead s = false → listNth passVals s = envA.get s)
    (hContParams : contBlkB.params.length = npA + nrA + retVals.length)
    (hKnown : KnownEnvSound dKnown (npA + nrA) known envA knownMask)
    (_hDisj : bitsDisjoint newDead knownMask = true) :
    let envA' := bindResults (D := CoreD Wo X) dA (npA + nrA) retVals envA
    let psCont := passVals ++ retVals
    let capCont := psCont.length + countBlockRes contBlkB.body
    let dCont := Radix.depthFor capCont
    let envCont := Radix.ofListDepth dCont psCont
    CallerSegEnvInv dA dCont npA (nrA + retVals.length) (nrA + retVals.length) 0
      capA capCont newDead envA' envCont ∧
    KnownEnvSound dKnown (npA + (nrA + retVals.length)) known envA' knownMask := by
  let envA' := bindResults (D := CoreD Wo X) dA (npA + nrA) retVals envA
  let psCont := passVals ++ retVals
  let capCont := psCont.length + countBlockRes contBlkB.body
  let dCont := Radix.depthFor capCont
  have hPowA : (npA + nrA) + retVals.length ≤ 16 ^ dA := Nat.le_trans (by omega) hCapAPow
  have hPsLen : (passVals ++ retVals).length = npA + nrA + retVals.length := by
    rw [List.length_append, hPassLen]
  have hPsContLen : psCont.length = npA + nrA + retVals.length := hPsLen
  have hPowCont : capCont ≤ 16 ^ dCont := Radix.le_pow_depthFor capCont
  have hKnown' : KnownEnvSound dKnown (npA + (nrA + retVals.length)) known envA' knownMask :=
    knownEnvSound_bind hKnown hBdA hPowA
  refine ⟨?_, hKnown'⟩
  refine
    { bdA := by
        show Radix.BoundedDepth dA (bindResults (D := CoreD Wo X) dA (npA + nrA) retVals envA)
        rw [bindResults_eq_ofListDepthAux]
        exact Radix.boundedDepth_ofListDepthAux dA retVals (npA + nrA) envA hBdA
      bdB := Radix.boundedDepth_ofListDepthAux dCont psCont 0 .empty (Radix.boundedDepth_empty dCont)
      capA_p := hCapAPow
      capB_p := hPowCont
      fitA := hFitAAfter
      fitB := by dsimp [capCont, psCont]; omega
      nr_eq := by omega
      popA := by
        intro j hj
        show ∃ v, (bindResults (D := CoreD Wo X) dA (npA + nrA) retVals envA).get j = some v
        rw [bindResults_eq_ofListDepthAux,
            Radix.get_ofListDepthAux dA retVals (npA + nrA) envA hBdA hPowA j]
        by_cases hLo : npA + nrA ≤ j
        · by_cases hHi : j < (npA + nrA) + retVals.length
          · rw [ite_true_constructive ⟨hLo, hHi⟩]
            exact listNth_of_lt retVals (by omega)
          · have hnc : ¬ (npA + nrA ≤ j ∧ j < (npA + nrA) + retVals.length) := fun h => hHi h.2
            rw [ite_false_constructive hnc]
            exact hPopA j (by omega)
        · have hnc : ¬ (npA + nrA ≤ j ∧ j < (npA + nrA) + retVals.length) := fun h => hLo h.1
          rw [ite_false_constructive hnc]
          exact hPopA j (by omega)
      agree := by
        intro j hj hNotDead
        show (Radix.ofListDepthAux dCont psCont 0 .empty).get j =
             (bindResults (D := CoreD Wo X) dA (npA + nrA) retVals envA).get j
        rw [Radix.get_ofListDepthAux dCont psCont 0 .empty (Radix.boundedDepth_empty dCont) (by dsimp [capCont, psCont] at hPowCont; omega) j]
        have ht : 0 ≤ j ∧ j < 0 + psCont.length := ⟨Nat.zero_le j, by omega⟩
        rw [ite_true_constructive ht, Nat.sub_zero]
        rw [bindResults_eq_ofListDepthAux,
            Radix.get_ofListDepthAux dA retVals (npA + nrA) envA hBdA hPowA j]
        by_cases hOld : j < npA + nrA
        · have hnc : ¬ (npA + nrA ≤ j ∧ j < (npA + nrA) + retVals.length) := by omega
          rw [ite_false_constructive hnc]
          dsimp [psCont]
          rw [listNth_append_left passVals retVals (by omega)]
          exact hPassAgree j hOld hNotDead
        · have hc : npA + nrA ≤ j ∧ j < (npA + nrA) + retVals.length := ⟨by omega, by omega⟩
          rw [ite_true_constructive hc]
          dsimp [psCont]
          rw [listNth_append_right passVals retVals (by omega), hPassLen] }

/-! ## 8. Tree Lookup & Subcall Refinement Helpers -/

private theorem markAndCheckCalleeTree_of_getNat {Wo : Oracle} {X : Exts}
    {fa fc fb : Fun (CoreD Wo X)} {w : InstWitness} {callees : Tree FunId MachIface}
    {cPtSite : Tree Nat Nat} {site : InlineSite} {callResArity : Nat}
    {t : Tree Nat (Block (CoreD Wo X))} {vis vis' cnt cnt' : Nat}
    {cbId : Nat} {cBlk : Block (CoreD Wo X)}
    (hTree : markAndCheckCalleeTree fa fc fb w callees cPtSite site callResArity t vis cnt = some (vis', cnt'))
    (hGet : t.getNat cbId = some cBlk) :
    checkInlinedCalleeBlock fa fc fb w callees cPtSite site callResArity cbId cBlk = true := by
  induction t generalizing vis cnt vis' cnt' with
  | leaf => simp [Tree.getNat, Tree.getBy] at hGet
  | node l k v r ihl ihr =>
    rw [markAndCheckCalleeTree_node] at hTree
    cases hL : markAndCheckCalleeTree fa fc fb w callees cPtSite site callResArity l vis cnt with
    | none => rw [hL] at hTree; nomatch hTree
    | some p1 =>
      rcases p1 with ⟨vis1, cnt1⟩
      rw [hL] at hTree; dsimp only at hTree
      split at hTree
      · nomatch hTree
      · cases hChk : checkInlinedCalleeBlock fa fc fb w callees cPtSite site callResArity k v with
        | false => rw [hChk] at hTree; simp at hTree
        | true =>
          rw [hChk] at hTree; simp only [↓reduceIte] at hTree
          rw [Tree.getNat, Tree.getBy_node] at hGet
          cases hEq : Nat.beq cbId k with
          | true =>
            rw [hEq] at hGet; injection hGet with hv; subst hv
            rw [Nat.eq_of_beq_eq_true hEq]; exact hChk
          | false =>
            rw [hEq] at hGet
            cases hLt : natBlt cbId k with
            | true => rw [hLt] at hGet; exact ihl hL hGet
            | false => rw [hLt] at hGet; exact ihr hTree hGet

private theorem walkCallerBlocks_of_getNat {Wo : Oracle} {X : Exts}
    {inlined : Tree FunId (Fun (CoreD Wo X))}
    {fa fb : Fun (CoreD Wo X)} {fi : MachIface} {w : InstWitness} {callees : Tree FunId MachIface}
    {t : Tree Nat (Block (CoreD Wo X))}
    {inl0 inlF : List InlineSite} {vis0 visF cnt0 cntF : Nat}
    {bSrc : Nat} {blkA : Block (CoreD Wo X)}
    (hWalk : walkCallerBlocks inlined fa fb fi w callees t inl0 vis0 cnt0 = some (inlF, visF, cntF))
    (hGet : t.getNat bSrc = some blkA) :
    ∃ inl1 vis1 cnt1 inl2 vis2 cnt2,
      checkCallerBlock inlined fa fb fi w callees bSrc blkA inl1 vis1 cnt1 =
        some (inl2, vis2, cnt2) := by
  induction t generalizing inl0 vis0 cnt0 inlF visF cntF with
  | leaf => simp [Tree.getNat, Tree.getBy] at hGet
  | node l k v r ihl ihr =>
    rw [walkCallerBlocks_node] at hWalk
    cases hL : walkCallerBlocks inlined fa fb fi w callees l inl0 vis0 cnt0 with
    | none => rw [hL] at hWalk; nomatch hWalk
    | some t1 =>
      rcases t1 with ⟨inl1, vis1, cnt1⟩
      rw [hL] at hWalk; dsimp only at hWalk
      cases hB : checkCallerBlock inlined fa fb fi w callees k v inl1 vis1 cnt1 with
      | none => rw [hB] at hWalk; nomatch hWalk
      | some t2 =>
        rcases t2 with ⟨inl2, vis2, cnt2⟩
        rw [hB] at hWalk; dsimp only at hWalk
        rw [Tree.getNat, Tree.getBy_node] at hGet
        cases hEq : Nat.beq bSrc k with
        | true =>
          rw [hEq] at hGet; injection hGet with hv; subst hv
          rw [Nat.eq_of_beq_eq_true hEq]
          exact ⟨inl1, vis1, cnt1, inl2, vis2, cnt2, hB⟩
        | false =>
          rw [hEq] at hGet
          cases hLt : natBlt bSrc k with
          | true => rw [hLt] at hGet; exact ihl hL hGet
          | false => rw [hLt] at hGet; exact ihr hWalk hGet

private theorem checkCalleeSwitchCases_lookup {Wo : Oracle} {X : Exts}
    {fc fb : Fun (CoreD Wo X)} {site : InlineSite}
    {casesC casesB : Tree Nat (Edge (CoreD Wo X))}
    (hSw : checkCalleeSwitchCases fc fb site casesC casesB = true) (key : Nat) :
    (casesC.getNat key = none ∧ casesB.getNat key = none) ∨
    (∃ eC eB, casesC.getNat key = some eC ∧ casesB.getNat key = some eB ∧
              checkCalleeEdge fc fb site eC eB = true) := by
  induction casesC generalizing casesB with
  | leaf =>
    cases casesB <;> simp [checkCalleeSwitchCases] at hSw
    exact Or.inl ⟨rfl, rfl⟩
  | node lC kC eC rC ihl ihr =>
    cases casesB with
    | leaf => simp [checkCalleeSwitchCases] at hSw
    | node lB kB eB rB =>
      simp only [checkCalleeSwitchCases, Bool.and_eq_true, Nat.beq_eq] at hSw
      rcases hSw with ⟨⟨⟨hkEq, hL⟩, hE⟩, hR⟩
      subst hkEq
      simp only [Tree.getNat, Tree.getBy]
      cases Nat.beq key kC with
      | true => exact Or.inr ⟨eC, eB, rfl, rfl, hE⟩
      | false =>
        cases natBlt key kC with
        | true => exact ihl hL
        | false => exact ihr hR

private theorem checkCallerSwitchCases_lookup {Wo : Oracle} {X : Exts}
    {fa fb : Fun (CoreD Wo X)} {npA rBase deadMask : Nat}
    {casesA casesB : Tree Nat (Edge (CoreD Wo X))}
    (hSw : checkCallerSwitchCases fa fb npA rBase deadMask casesA casesB = true) (key : Nat) :
    (casesA.getNat key = none ∧ casesB.getNat key = none) ∨
    (∃ eA eB, casesA.getNat key = some eA ∧ casesB.getNat key = some eB ∧
              checkCallerEdge fa fb npA rBase deadMask eA eB = true) := by
  induction casesA generalizing casesB with
  | leaf =>
    cases casesB <;> simp [checkCallerSwitchCases] at hSw
    exact Or.inl ⟨rfl, rfl⟩
  | node lA kA eA rA ihl ihr =>
    cases casesB with
    | leaf => simp [checkCallerSwitchCases] at hSw
    | node lB kB eB rB =>
      simp only [checkCallerSwitchCases, Bool.and_eq_true, Nat.beq_eq] at hSw
      rcases hSw with ⟨⟨⟨hkEq, hL⟩, hE⟩, hR⟩
      subst hkEq
      simp only [Tree.getNat, Tree.getBy]
      cases Nat.beq key kA with
      | true => exact Or.inr ⟨eA, eB, rfl, rfl, hE⟩
      | false =>
        cases natBlt key kA with
        | true => exact ihl hL
        | false => exact ihr hR

/-- Bridge a subcall `g` in `CoreD Wo X` across `calls_refine p q callees (k + 1)`. -/
private theorem core_subcall_bridge {Wo : Oracle} {X : Exts}
    {p q : Prog (CoreD Wo X)} {callees : Tree FunId MachIface} {k : Nat}
    (hCalls : calls_refine p q callees (k + 1))
    {g : FunId} {gi : MachIface} {argVals : List Val} {sCur : CoreTrace}
    (hGi : callees.get g = some gi)
    (hSafeG : safe_req p g argVals sCur) :
    progReq q g argVals sCur ∧
    subcallsReqCore q (progReq q) k (.fun_ g argVals sCur) ∧
    ∀ oB : Out (CoreD Wo X),
      run_fun q k g argVals sCur = some oB →
      ∃ mG : Nat, run_fun p mG g argVals sCur = some oB := by
  rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p g argVals sCur).mp hSafeG) with
    ⟨ga, hGetGa, hBeqArGa, hFunReqGa, _⟩
  rcases hCalls g gi hGi with ⟨hMatchGaAll, hMatchGbAll, hRefG⟩
  rcases hMatchGaAll ga hGetGa with ⟨hGaAr, hGaPre⟩
  have hLenArgs : argVals.length = gi.arity := by
    rw [← hGaAr]; exact Nat.eq_of_beq_eq_true hBeqArGa
  have hPreGi : evalPreClauses gi.preClauses argVals sCur := by
    change evalPreClauses ga.spec.contract.pre argVals sCur at hFunReqGa
    rw [← hGaPre]; exact hFunReqGa
  have hInitG : (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) gi).init g argVals sCur argVals sCur :=
    ⟨argVals, sCur, hLenArgs, hPreGi, ⟨rfl, rfl, hLenArgs, hPreGi⟩, ⟨rfl, rfl, hLenArgs, hPreGi⟩⟩
  have hProgReqQ : progReq q g argVals sCur := by
    unfold progReq
    cases hGb : q.funs.get g with
    | none => trivial
    | some gb =>
      exact (coreDialectBoundary Wo X).entry_implies_req gb gi g argVals sCur argVals sCur
        (hMatchGbAll gb hGb) ⟨rfl, rfl, hLenArgs, hPreGi⟩
  have ⟨hSubG, hOutG⟩ := hRefG k (Nat.lt_succ_self k) argVals sCur argVals sCur hInitG hSafeG
  refine ⟨hProgReqQ, hSubG hProgReqQ, ?_⟩
  intro oB hRunQB
  rcases hOutG k (Nat.le_refl k) oB hRunQB with ⟨mG, oA, hRunPA, hRelOut⟩
  cases oB with
  | Ret rB s' =>
    cases oA with
    | Ret rA sA' =>
      rcases hRelOut with ⟨absRet, tr', _, ⟨rfl, rfl, _⟩, ⟨h1, h2, _⟩⟩
      subst h1; subst h2
      exact ⟨mG, hRunPA⟩
    | _ => exact False.elim hRelOut
  | Trapped cB =>
    cases oA with
    | Trapped cA =>
      have hc : cA = cB := hRelOut; subst hc
      exact ⟨mG, hRunPA⟩
    | _ => exact False.elim hRelOut
  | Exhausted =>
    cases oA with
    | Exhausted => exact ⟨mG, hRunPA⟩
    | _ => exact False.elim (by cases hRelOut.2)
  | Stuck =>
    have hoA : oA = .Stuck := iface_rel_out_stuck_reflect gi g argVals sCur argVals sCur oA hRelOut
    subst hoA
    exact False.elim (safe_req_not_stuck hSafeG mG hRunPA)

private theorem fb_block_has_callInd {D : Dialect}
    {fb : Fun D} {bTgt : Nat} {blkB : Block D}
    (hGetB : fb.blocks.getNat bTgt = some blkB)
    {remB : List (Inst D × List D.Ty)}
    (hSuf : ∃ preB, blkB.body = preB ++ remB)
    {fnB : Opnd D} {argsB : List (Opnd D)} {tysB : List D.Ty}
    {restB : List (Inst D × List D.Ty)}
    (hHead : remB = (.CallInd fnB argsB, tysB) :: restB) :
    funHasCallInd fb = true := by
  have hBody : instsHaveCallInd blkB.body = true := by
    rcases hSuf with ⟨pre, hEq⟩
    rw [hEq, hHead]
    clear hEq hHead
    induction pre with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨i, _⟩
      cases i <;> simp [instsHaveCallInd, ih]
  unfold funHasCallInd
  have hTreeAny : ∀ (tr : Tree Nat (Block D)), tr.getNat bTgt = some blkB →
      tr.any (fun _ blk => instsHaveCallInd blk.body) = true := by
    intro tr
    induction tr with
    | leaf => intro hG; simp [Tree.getNat, Tree.getBy] at hG
    | node l k v r ihl ihr =>
      intro hG
      rw [Tree.getNat, Tree.getBy_node] at hG
      change (match instsHaveCallInd v.body with
              | true => true
              | false => match l.any (fun _ blk => instsHaveCallInd blk.body) with
                         | true => true
                         | false => r.any (fun _ blk => instsHaveCallInd blk.body)) = true
      cases hEq : Nat.beq bTgt k with
      | true =>
        rw [hEq] at hG; injection hG with hv; subst hv
        rw [hBody]
      | false =>
        rw [hEq] at hG
        cases instsHaveCallInd v.body with
        | true => rfl
        | false =>
          dsimp only
          cases hLt : natBlt bTgt k with
          | true => rw [hLt] at hG; rw [ihl hG]
          | false =>
            rw [hLt] at hG
            cases l.any (fun _ blk => instsHaveCallInd blk.body) with
            | true => rfl
            | false => exact ihr hG
  exact hTreeAny fb.blocks hGetB

/-! ## 9. Non-Exhaustion of `CoreD` Runs & Standalone Inlined-Callee Simulation -/

private theorem runTermStep_core_ne_exhausted {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) {prev : RunTag (CoreD Wo X) → Option (Out (CoreD Wo X))}
    (hPrev : ∀ tag, prev tag ≠ some .Exhausted)
    (f : FunId) (fd : Fun (CoreD Wo X)) (b atIdx np nr : Nat)
    (env : Radix Val) (term : Term (CoreD Wo X)) (s : CoreTrace) :
    runTermStep p prev f fd b atIdx np nr env term s ≠ some .Exhausted := by
  dsimp only [runTermStep, CoreD]
  repeat' split
  all_goals first
    | exact hPrev _
    | (intro h; cases h)

private theorem runInstsStep_core_ne_exhausted {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) {prev : RunTag (CoreD Wo X) → Option (Out (CoreD Wo X))}
    (hPrev : ∀ tag, prev tag ≠ some .Exhausted)
    (f : FunId) (fd : Fun (CoreD Wo X)) (b : Nat) (blk : Block (CoreD Wo X)) :
    ∀ (rem : List (Inst (CoreD Wo X) × List TyIx))
      (atIdx np nr d : Nat) (env : Radix Val) (s : CoreTrace),
      runInstsStep p prev f fd b blk atIdx np nr d env rem s ≠ some .Exhausted
  | [], atIdx, np, nr, _, env, s =>
    runTermStep_core_ne_exhausted p hPrev f fd b atIdx np nr env blk.term s
  | (inst, resTys) :: rest, atIdx, np, nr, d, env, s => by
    dsimp only [runInstsStep, CoreD]
    repeat' split
    all_goals first
      | exact runInstsStep_core_ne_exhausted p hPrev f fd b blk rest _ _ _ _ _ _
      | (rename_i hEx; exact absurd hEx (coreStepOp_ne_exhausted X _ _ _))
      | (rename_i hEx; exact absurd hEx (hPrev _))
      | (intro h; cases h)

/-- No `CoreD` run ever terminates with `Out.Exhausted`. -/
theorem runCore_core_ne_exhausted {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) :
    ∀ (m : Nat) (tag : RunTag (CoreD Wo X)), runCore p m tag ≠ some .Exhausted
  | 0, _ => fun h => nomatch h
  | m + 1, tag => by
    have ih := runCore_core_ne_exhausted p m
    dsimp only [runCore, runStep, enterBlockStep]
    repeat' split
    all_goals first
      | exact runInstsStep_core_ne_exhausted p ih _ _ _ _ _ _ _ _ _ _ _
      | (intro h; cases h)

private theorem ite_some_eq {α : Type} {c : Bool} {t : Option α} {v : α}
    (h : (if c then t else none) = some v) : c = true ∧ t = some v := by
  cases c with
  | false => nomatch h
  | true => exact ⟨rfl, h⟩

/-- Simulation of an inlined callee `fc` inside `fb` at affine offsets `(site.blkOff, site.valOff)`:
    parameterized by the continuation callback `hCont` at `site.contBlk` so `sim_inlined_callee`
    is proved standalone without mutual recursion with `sim_caller_seg`! -/
private theorem sim_inlined_callee {Wo : Oracle} {X : Exts}
    (p q : Prog (CoreD Wo X))
    (fid : FunId) (fa fc fb : Fun (CoreD Wo X)) (fi : MachIface)
    (w : InstWitness) (callees : Tree FunId MachIface)
    (site : InlineSite) (callResArity : Nat)
    (a0 : List Val) (s0 : CoreTrace)
    (callArgVals : List Val) (sCall : CoreTrace)
    (passVals : List Val)
    (hGetFb : q.funs.get fid = some fb)
    (hGetFc : p.funs.get site.calleeId = some fc)
    (hExtEq : p.externs = q.externs)
    (hPassLen : passVals.length = site.valOff)
    (cPtSite : Tree Nat Nat)
    (hCalleeIdx : sitesIndexOk fc.sites cPtSite = true)
    (hTgtIdx : sitesIndexOk fb.sites w.tgtPtSite = true)
    (hCalleeBlocksOk : ∀ cbId cBlk, fc.blocks.getNat cbId = some cBlk →
      checkInlinedCalleeBlock fa fc fb w callees cPtSite site callResArity cbId cBlk = true)
    (hCalleeFactsHold : ∀ nt, calleeFactIn w.calleeFacts nt → no_trap p nt)
    (hSafeCall : safe_req p site.calleeId callArgVals sCall)
    (hIndCov : funHasCallInd fb = true →
      ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi) :
    ∀ (k : Nat),
      calls_refine p q callees k →
      (∀ (kCont : Nat) (retVals : List Val) (sRet : CoreTrace),
        kCont < k →
        Nat.beq retVals.length callResArity = true →
        (∃ mC, run_fun p mC site.calleeId callArgVals sCall = some (.Ret retVals sRet)) →
        subcallsReqCore q (progReq q) kCont (.block fid site.contBlk (passVals ++ retVals) sRet) ∧
        ∀ oB : Out (CoreD Wo X),
          run_block q kCont fid site.contBlk (passVals ++ retVals) sRet = some oB →
          ∃ (M : Nat) (oA : Out (CoreD Wo X)),
            run_fun p M fid a0 s0 = some oA ∧
            (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB) →
      (∀ (mC : Nat) (code : TrapCode),
        run_fun p mC site.calleeId callArgVals sCall = some (.Trapped code) →
        ∃ M : Nat, run_fun p M fid a0 s0 = some (.Trapped code)) →
      ∀ (cbId : Nat) (cParams : List Val) (sCur : CoreTrace),
        SafeAllFuel p (.block site.calleeId cbId cParams sCur) →
        ReachesFrom p site.calleeId callArgVals sCall (.block site.calleeId cbId cParams sCur) →
        subcallsReqCore q (progReq q) k (.block fid (site.blkOff + cbId) (passVals ++ cParams) sCur) ∧
        ∀ oB : Out (CoreD Wo X),
          run_block q k fid (site.blkOff + cbId) (passVals ++ cParams) sCur = some oB →
          ∃ (M : Nat) (oA : Out (CoreD Wo X)),
            run_fun p M fid a0 s0 = some oA ∧
            (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB
  | 0, _, _, _, _, _, _, _, _ =>
    ⟨trivial, fun _ h => nomatch h⟩
  | k + 1, hCallsSucc, hCont, hPropTrap, cbId, cParams, sCur, hSafeBlkC, hReachBlkC => by
    have ihCallee := sim_inlined_callee p q fid fa fc fb fi w callees site callResArity
      a0 s0 callArgVals sCall passVals hGetFb hGetFc hExtEq hPassLen cPtSite hCalleeIdx hTgtIdx hCalleeBlocksOk
      hCalleeFactsHold hSafeCall hIndCov
      k (calls_refine_anti (Nat.le_succ k) hCallsSucc)
      (fun kC retV sR hLt => hCont kC retV sR (Nat.lt_succ_of_lt hLt))
      hPropTrap
    rcases SafeAllFuel.step_block hGetFc hSafeBlkC with ⟨cBlk, hGetCBlk, hBeqCParams, hSafeInstsC0⟩
    have hReachInstsC0 := ReachesFrom.step_block hGetFc hGetCBlk hBeqCParams hReachBlkC
    have hChkBlk := hCalleeBlocksOk cbId cBlk hGetCBlk
    unfold checkInlinedCalleeBlock at hChkBlk
    simp only [Bool.and_eq_true] at hChkBlk
    rcases hChkBlk with ⟨_, hBlkBodyChk⟩
    cases hGetBlkB : fb.blocks.getNat (site.blkOff + cbId) with
    | none => rw [hGetBlkB] at hBlkBodyChk; nomatch hBlkBodyChk
    | some blkB =>
      rw [hGetBlkB] at hBlkBodyChk; dsimp only at hBlkBodyChk
      simp only [Bool.and_eq_true, Nat.beq_eq] at hBlkBodyChk
      rcases hBlkBodyChk with ⟨hParamsBLen, hZip0⟩
      have hCLen : cParams.length = cBlk.params.length := Nat.eq_of_beq_eq_true hBeqCParams
      have hBLen : (passVals ++ cParams).length = blkB.params.length := by
        rw [List.length_append, hPassLen, hCLen, hParamsBLen]
      have hBeqBParams : Nat.beq (passVals ++ cParams).length blkB.params.length = true :=
        Nat.beq_eq.mpr hBLen
      let capC := cParams.length + countBlockRes cBlk.body
      let capB := (passVals ++ cParams).length + countBlockRes blkB.body
      let dC := Radix.depthFor capC
      let dB := Radix.depthFor capB
      have hEnvInv0 := calleeEnvInv_entry cBlk blkB passVals cParams hPassLen hCLen hBLen
      simp only [subcallsReqCore_succ, subcallsStep, hGetFb, enterBlockSubcallsStep, hGetBlkB, hBeqBParams]
      suffices hWalk :
          ∀ (remC remB : List (Inst (CoreD Wo X) × List TyIx))
            (cAt nrC : Nat) (envC envB : Radix Val) (s1 : CoreTrace),
            (∃ preB, blkB.body = preB ++ remB) →
            cParams.length + nrC + countBlockRes remC ≤ capC →
            (passVals ++ cParams).length + nrC + countBlockRes remB ≤ capB →
            SafeAllFuel p (.insts site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC remC s1) →
            ReachesFrom p site.calleeId callArgVals sCall
              (.insts site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC remC s1) →
            CalleeEnvInv dC dB site.valOff cBlk.params.length nrC capC capB passVals envC envB →
            zipCalleeInsts fa fc fb w callees cPtSite site callResArity cbId cBlk.term blkB.term cAt remC remB = true →
            subcallsInstsStep q (progReq q) (runCore q k) (subcallsReqCore q (progReq q) k)
              fid fb (site.blkOff + cbId) blkB cAt (passVals ++ cParams).length nrC dB envB remB s1 ∧
            ∀ oB : Out (CoreD Wo X),
              run_insts q (k + 1) fid fb (site.blkOff + cbId) blkB cAt (passVals ++ cParams).length nrC dB envB remB s1 = some oB →
              ∃ (M : Nat) (oA : Out (CoreD Wo X)),
                run_fun p M fid a0 s0 = some oA ∧
                (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB by
        have hRes := hWalk cBlk.body blkB.body 0 0
          (Radix.ofListDepth dC cParams) (Radix.ofListDepth dB (passVals ++ cParams)) sCur
          ⟨[], rfl⟩ (by dsimp [capC]; omega) (by dsimp [capB]; omega)
          hSafeInstsC0 hReachInstsC0 hEnvInv0 hZip0
        refine ⟨hRes.1, ?_⟩
        intro oB hRunB
        simp only [run_block_succ, hGetFb, hGetBlkB, hBeqBParams] at hRunB
        exact hRes.2 oB hRunB
      intro remC
      induction remC with
      | nil =>
        intro remB cAt nrC envC envB s1 _ _ _ hSafeC hReachC hInv hZip
        cases remB with
        | cons _ _ => nomatch hZip
        | nil =>
          rw [zipCalleeInsts_nil] at hZip
          unfold zipCalleeTerm at hZip
          have hNpB : (passVals ++ cParams).length = site.valOff + cBlk.params.length := by
            rw [List.length_append, hPassLen, hCLen]
          cases hTC : cBlk.term <;> cases hTB : blkB.term <;>
            rw [hTC, hTB] at hZip <;> dsimp only at hZip
          all_goals try contradiction
          · -- Jump / Jump
            next eC eB =>
            unfold checkCalleeEdge at hZip
            cases hDstC : fc.blocks.getNat eC.to <;> cases hDstB : fb.blocks.getNat eB.to <;>
              rw [hDstC, hDstB] at hZip <;> dsimp only at hZip
            all_goals try contradiction
            simp only [Bool.and_eq_true, Nat.beq_eq] at hZip
            rcases hZip with ⟨⟨⟨hToEq, _⟩, _⟩, hStripChk⟩
            cases hStrip : stripCalleePassthrough site.valOff site.valOff eB.args with
            | none => rw [hStrip] at hStripChk; nomatch hStripChk
            | some remArgsB =>
              rw [hStrip] at hStripChk; dsimp only at hStripChk
              have hSafe0 := hSafeC 0
              simp only [safeReqCore_succ, safeStep, safeInstsStep, hTC, safeTermStep] at hSafe0
              cases hEvC : evalOpnds cParams.length nrC envC eC.args with
              | none => rw [hEvC] at hSafe0; exact False.elim hSafe0
              | some edgeValsC =>
                have hEvC' : evalOpnds cBlk.params.length nrC envC eC.args = some edgeValsC := by
                  rw [← hCLen]; exact hEvC
                have hEvRemB := checkCalleeOpnds_eval hInv hStripChk hEvC'
                have hEvAllB := stripCalleePassthrough_eval hInv site.valOff (Nat.le_refl _) hStrip hEvRemB
                rw [Nat.sub_self, List.drop_zero, ← hNpB] at hEvAllB
                have hSafeNextC : SafeAllFuel p (.block site.calleeId eC.to edgeValsC s1) := by
                  intro m; have hm := hSafeC (m + 1)
                  simp only [safeReqCore_succ, safeStep, safeInstsStep, hTC, safeTermStep, hEvC] at hm
                  exact hm
                have hReachNextC : ReachesFrom p site.calleeId callArgVals sCall (.block site.calleeId eC.to edgeValsC s1) := by
                  intro m out hNext
                  have hCur : run_insts p (m + 1) site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC [] s1 = some out := by
                    simp only [run_insts, runCore_succ, runStep, runInstsStep, hTC, runTermStep, hEvC]
                    exact hNext
                  exact hReachC (m + 1) out hCur
                have ⟨hSubNext, hRunNext⟩ := ihCallee eC.to edgeValsC s1 hSafeNextC hReachNextC
                refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvAllB, hToEq]; exact hSubNext, ?_⟩
                intro oB hRunB
                simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvAllB, hToEq] at hRunB
                exact hRunNext oB hRunB
          · -- Branch / Branch
            next condC tC fC condB tB fB =>
            simp only [Bool.and_eq_true] at hZip
            rcases hZip with ⟨⟨hCondEq, hET⟩, hEF⟩
            have hSafe0 := hSafeC 0
            rw [safeReqCore_succ] at hSafe0
            simp only [safeStep, safeInstsStep, hTC, safeTermStep] at hSafe0
            cases hEvCondC : evalOpnd (D := CoreD Wo X) cParams.length nrC envC condC with
            | none => rw [hEvCondC] at hSafe0; exact False.elim hSafe0
            | some cv =>
              rw [hEvCondC] at hSafe0
              have hEvCondC' : evalOpnd (D := CoreD Wo X) cBlk.params.length nrC envC condC = some cv := by
                rw [← hCLen]; exact hEvCondC
              have hEvCondB : evalOpnd (D := CoreD Wo X) (passVals ++ cParams).length nrC envB condB = some cv := by
                rw [hNpB]; exact shiftCalleeOpnd_eval hInv hCondEq hEvCondC'
              cases cv with
              | Bool bv =>
                have stepBranchEdge :
                    ∀ (eC eB : Edge (CoreD Wo X)),
                      checkCalleeEdge fc fb site eC eB = true →
                      (∀ m, match evalOpnds (D := CoreD Wo X) cParams.length nrC envC eC.args with
                        | none => False
                        | some edgeVals => safeReqCore p (progReq p) m (.block site.calleeId eC.to edgeVals s1)) →
                      (∀ m vs out,
                        evalOpnds (D := CoreD Wo X) cParams.length nrC envC eC.args = some vs →
                        run_block p m site.calleeId eC.to vs s1 = some out →
                        ∃ M, run_fun p M site.calleeId callArgVals sCall = some out) →
                      ∃ edgeValsB,
                        evalOpnds (D := CoreD Wo X) (passVals ++ cParams).length nrC envB eB.args = some edgeValsB ∧
                        subcallsReqCore q (progReq q) k (.block fid eB.to edgeValsB s1) ∧
                        ∀ oB, run_block q k fid eB.to edgeValsB s1 = some oB →
                          ∃ M oA, run_fun p M fid a0 s0 = some oA ∧
                            (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
                  intro eC eB hEdge hSafeE hReachE
                  unfold checkCalleeEdge at hEdge
                  cases hDC : fc.blocks.getNat eC.to <;> cases hDB : fb.blocks.getNat eB.to <;>
                    rw [hDC, hDB] at hEdge <;> dsimp only at hEdge
                  all_goals try contradiction
                  simp only [Bool.and_eq_true, Nat.beq_eq] at hEdge
                  rcases hEdge with ⟨⟨⟨hToEq, _⟩, _⟩, hStripChk⟩
                  cases hStrip : stripCalleePassthrough site.valOff site.valOff eB.args with
                  | none => rw [hStrip] at hStripChk; nomatch hStripChk
                  | some remBArgs =>
                    rw [hStrip] at hStripChk; dsimp only at hStripChk
                    have hSE0 := hSafeE 0
                    cases hEvEC : evalOpnds (D := CoreD Wo X) cParams.length nrC envC eC.args with
                    | none => rw [hEvEC] at hSE0; exact False.elim hSE0
                    | some eValsC =>
                      have hEvEC' : evalOpnds (D := CoreD Wo X) cBlk.params.length nrC envC eC.args = some eValsC := by
                        rw [← hCLen]; exact hEvEC
                      have hEvRem := checkCalleeOpnds_eval hInv hStripChk hEvEC'
                      have hEvAll := stripCalleePassthrough_eval hInv site.valOff (Nat.le_refl _) hStrip hEvRem
                      rw [Nat.sub_self, List.drop_zero, ← hNpB] at hEvAll
                      have hSafeBlkNext : SafeAllFuel p (.block site.calleeId eC.to eValsC s1) := by
                        intro m; have hm := hSafeE (m + 1)
                        rw [hEvEC] at hm; exact hm
                      have hReachBlkNext : ReachesFrom p site.calleeId callArgVals sCall (.block site.calleeId eC.to eValsC s1) :=
                        fun m out hN => hReachE m eValsC out hEvEC hN
                      have ⟨hSubN, hRunN⟩ := ihCallee eC.to eValsC s1 hSafeBlkNext hReachBlkNext
                      exact ⟨passVals ++ eValsC, hEvAll, by rw [hToEq]; exact hSubN, by rw [hToEq]; exact hRunN⟩
                cases bv with
                | true =>
                  rcases stepBranchEdge tC tB hET
                    (fun m => by
                      have hm := hSafeC m
                      rw [safeReqCore_succ] at hm
                      simp only [safeStep, safeInstsStep, hTC, safeTermStep, hEvCondC] at hm
                      cases hE : evalOpnds (D := CoreD Wo X) cParams.length nrC envC tC.args <;>
                        simp only [hE] at hm ⊢ <;> exact hm)
                    (fun m vs out hEvT hN => by
                      have hCur : run_insts p (m + 1) site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC [] s1 = some out := by
                        simp only [run_insts, runCore_succ, runStep, runInstsStep, hTC, runTermStep, hEvCondC, hEvT]
                        exact hN
                      exact hReachC (m + 1) out hCur)
                    with ⟨eValsB, hEvEB, hSubE, hRunE⟩
                  refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvCondB, hEvEB]; exact hSubE, ?_⟩
                  intro oB hRunB
                  simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvCondB, hEvEB] at hRunB
                  exact hRunE oB hRunB
                | false =>
                  rcases stepBranchEdge fC fB hEF
                    (fun m => by
                      have hm := hSafeC m
                      rw [safeReqCore_succ] at hm
                      simp only [safeStep, safeInstsStep, hTC, safeTermStep, hEvCondC] at hm
                      cases hE : evalOpnds (D := CoreD Wo X) cParams.length nrC envC fC.args <;>
                        simp only [hE] at hm ⊢ <;> exact hm)
                    (fun m vs out hEvF hN => by
                      have hCur : run_insts p (m + 1) site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC [] s1 = some out := by
                        simp only [run_insts, runCore_succ, runStep, runInstsStep, hTC, runTermStep, hEvCondC, hEvF]
                        exact hN
                      exact hReachC (m + 1) out hCur)
                    with ⟨eValsB, hEvEB, hSubE, hRunE⟩
                  refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvCondB, hEvEB]; exact hSubE, ?_⟩
                  intro oB hRunB
                  simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvCondB, hEvEB] at hRunB
                  exact hRunE oB hRunB
              | _ => exact False.elim hSafe0
          · -- Switch / Switch
            next scrutC casesC dfltC scrutB casesB dfltB =>
            simp only [Bool.and_eq_true] at hZip
            rcases hZip with ⟨⟨hScrutEq, hDfltOk⟩, hCasesOk⟩
            have hSafe0 := hSafeC 0
            rw [safeReqCore_succ] at hSafe0
            simp only [safeStep, safeInstsStep, hTC, safeTermStep] at hSafe0
            cases hEvSC : evalOpnd (D := CoreD Wo X) cParams.length nrC envC scrutC with
            | none => rw [hEvSC] at hSafe0; exact False.elim hSafe0
            | some sv =>
              rw [hEvSC] at hSafe0
              have hEvSC' : evalOpnd (D := CoreD Wo X) cBlk.params.length nrC envC scrutC = some sv := by
                rw [← hCLen]; exact hEvSC
              have hEvSB : evalOpnd (D := CoreD Wo X) (passVals ++ cParams).length nrC envB scrutB = some sv := by
                rw [hNpB]; exact shiftCalleeOpnd_eval hInv hScrutEq hEvSC'
              have handleSwEdge :
                  ∀ (eC eB : Edge (CoreD Wo X)),
                    checkCalleeEdge fc fb site eC eB = true →
                    (∀ m, match evalOpnds (D := CoreD Wo X) cParams.length nrC envC eC.args with
                      | none => False
                      | some edgeVals => safeReqCore p (progReq p) m (.block site.calleeId eC.to edgeVals s1)) →
                    (∀ m vs out,
                      evalOpnds (D := CoreD Wo X) cParams.length nrC envC eC.args = some vs →
                      run_block p m site.calleeId eC.to vs s1 = some out →
                      ∃ M, run_fun p M site.calleeId callArgVals sCall = some out) →
                    ∃ edgeValsB,
                      evalOpnds (D := CoreD Wo X) (passVals ++ cParams).length nrC envB eB.args = some edgeValsB ∧
                      subcallsReqCore q (progReq q) k (.block fid eB.to edgeValsB s1) ∧
                      ∀ oB, run_block q k fid eB.to edgeValsB s1 = some oB →
                        ∃ M oA, run_fun p M fid a0 s0 = some oA ∧
                          (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
                intro eC eB hEdge hSafeE hReachE
                unfold checkCalleeEdge at hEdge
                cases hDC : fc.blocks.getNat eC.to <;> cases hDB : fb.blocks.getNat eB.to <;>
                  rw [hDC, hDB] at hEdge <;> dsimp only at hEdge
                all_goals try contradiction
                simp only [Bool.and_eq_true, Nat.beq_eq] at hEdge
                rcases hEdge with ⟨⟨⟨hToEq, _⟩, _⟩, hStripChk⟩
                cases hStrip : stripCalleePassthrough site.valOff site.valOff eB.args with
                | none => rw [hStrip] at hStripChk; nomatch hStripChk
                | some remBArgs =>
                  rw [hStrip] at hStripChk; dsimp only at hStripChk
                  have hSE0 := hSafeE 0
                  cases hEvEC : evalOpnds (D := CoreD Wo X) cParams.length nrC envC eC.args with
                  | none => rw [hEvEC] at hSE0; exact False.elim hSE0
                  | some eValsC =>
                    have hEvEC' : evalOpnds (D := CoreD Wo X) cBlk.params.length nrC envC eC.args = some eValsC := by
                      rw [← hCLen]; exact hEvEC
                    have hEvRem := checkCalleeOpnds_eval hInv hStripChk hEvEC'
                    have hEvAll := stripCalleePassthrough_eval hInv site.valOff (Nat.le_refl _) hStrip hEvRem
                    rw [Nat.sub_self, List.drop_zero, ← hNpB] at hEvAll
                    have hSafeBlkNext : SafeAllFuel p (.block site.calleeId eC.to eValsC s1) := by
                      intro m; have hm := hSafeE (m + 1)
                      rw [hEvEC] at hm; exact hm
                    have hReachBlkNext : ReachesFrom p site.calleeId callArgVals sCall (.block site.calleeId eC.to eValsC s1) :=
                      fun m out hN => hReachE m eValsC out hEvEC hN
                    have ⟨hSubN, hRunN⟩ := ihCallee eC.to eValsC s1 hSafeBlkNext hReachBlkNext
                    exact ⟨passVals ++ eValsC, hEvAll, by rw [hToEq]; exact hSubN, by rw [hToEq]; exact hRunN⟩
              cases sv with
              | Word _ keyVal =>
                rcases checkCalleeSwitchCases_lookup hCasesOk keyVal with ⟨hNC, hNB⟩ | ⟨eC, eB, hSC, hSB, hE⟩
                · rcases handleSwEdge dfltC dfltB hDfltOk
                    (fun m => by
                      have hm := hSafeC m; rw [safeReqCore_succ] at hm
                      simp only [safeStep, safeInstsStep, hTC, safeTermStep, hEvSC, hNC] at hm
                      cases hE : evalOpnds (D := CoreD Wo X) cParams.length nrC envC dfltC.args <;>
                        simp only [hE] at hm ⊢ <;> exact hm)
                    (fun m vs out hEvE hN => by
                      have hCur : run_insts p (m + 1) site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC [] s1 = some out := by
                        simp only [run_insts, runCore_succ, runStep, runInstsStep, hTC, runTermStep, hEvSC, hNC, hEvE]
                        exact hN
                      exact hReachC (m + 1) out hCur)
                    with ⟨eValsB, hEvEB, hSubE, hRunE⟩
                  refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvSB, hNB, hEvEB]; exact hSubE, ?_⟩
                  intro oB hRunB
                  simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvSB, hNB, hEvEB] at hRunB
                  exact hRunE oB hRunB
                · rcases handleSwEdge eC eB hE
                    (fun m => by
                      have hm := hSafeC m; rw [safeReqCore_succ] at hm
                      simp only [safeStep, safeInstsStep, hTC, safeTermStep, hEvSC, hSC] at hm
                      cases hE2 : evalOpnds (D := CoreD Wo X) cParams.length nrC envC eC.args <;>
                        simp only [hE2] at hm ⊢ <;> exact hm)
                    (fun m vs out hEvE hN => by
                      have hCur : run_insts p (m + 1) site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC [] s1 = some out := by
                        simp only [run_insts, runCore_succ, runStep, runInstsStep, hTC, runTermStep, hEvSC, hSC, hEvE]
                        exact hN
                      exact hReachC (m + 1) out hCur)
                    with ⟨eValsB, hEvEB, hSubE, hRunE⟩
                  refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvSB, hSB, hEvEB]; exact hSubE, ?_⟩
                  intro oB hRunB
                  simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvSB, hSB, hEvEB] at hRunB
                  exact hRunE oB hRunB
              | Agg keyVal _ =>
                rcases checkCalleeSwitchCases_lookup hCasesOk keyVal with ⟨hNC, hNB⟩ | ⟨eC, eB, hSC, hSB, hE⟩
                · rcases handleSwEdge dfltC dfltB hDfltOk
                    (fun m => by
                      have hm := hSafeC m; rw [safeReqCore_succ] at hm
                      simp only [safeStep, safeInstsStep, hTC, safeTermStep, hEvSC, hNC] at hm
                      cases hE : evalOpnds (D := CoreD Wo X) cParams.length nrC envC dfltC.args <;>
                        simp only [hE] at hm ⊢ <;> exact hm)
                    (fun m vs out hEvE hN => by
                      have hCur : run_insts p (m + 1) site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC [] s1 = some out := by
                        simp only [run_insts, runCore_succ, runStep, runInstsStep, hTC, runTermStep, hEvSC, hNC, hEvE]
                        exact hN
                      exact hReachC (m + 1) out hCur)
                    with ⟨eValsB, hEvEB, hSubE, hRunE⟩
                  refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvSB, hNB, hEvEB]; exact hSubE, ?_⟩
                  intro oB hRunB
                  simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvSB, hNB, hEvEB] at hRunB
                  exact hRunE oB hRunB
                · rcases handleSwEdge eC eB hE
                    (fun m => by
                      have hm := hSafeC m; rw [safeReqCore_succ] at hm
                      simp only [safeStep, safeInstsStep, hTC, safeTermStep, hEvSC, hSC] at hm
                      cases hE2 : evalOpnds (D := CoreD Wo X) cParams.length nrC envC eC.args <;>
                        simp only [hE2] at hm ⊢ <;> exact hm)
                    (fun m vs out hEvE hN => by
                      have hCur : run_insts p (m + 1) site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC [] s1 = some out := by
                        simp only [run_insts, runCore_succ, runStep, runInstsStep, hTC, runTermStep, hEvSC, hSC, hEvE]
                        exact hN
                      exact hReachC (m + 1) out hCur)
                    with ⟨eValsB, hEvEB, hSubE, hRunE⟩
                  refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvSB, hSB, hEvEB]; exact hSubE, ?_⟩
                  intro oB hRunB
                  simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvSB, hSB, hEvEB] at hRunB
                  exact hRunE oB hRunB
              | _ => exact False.elim hSafe0
          · -- Return / Jump contBlk
            next retsC eB =>
            cases hContB : fb.blocks.getNat site.contBlk <;>
            cases hStrip : stripCalleePassthrough site.valOff site.valOff eB.args <;>
              simp [hContB, hStrip] at hZip
            rcases hZip with ⟨⟨hToCont, hRetsLen⟩, ⟨_, hRemChk⟩⟩
            have hSafe0 := hSafeC 0
            simp only [safeReqCore_succ, safeStep, safeInstsStep, hTC, safeTermStep] at hSafe0
            cases hEvC : evalOpnds cParams.length nrC envC retsC with
            | none => rw [hEvC] at hSafe0; exact False.elim hSafe0
            | some retVals =>
              have hEvC' : evalOpnds cBlk.params.length nrC envC retsC = some retVals := by
                rw [← hCLen]; exact hEvC
              have hEvRemB := checkCalleeOpnds_eval hInv hRemChk hEvC'
              have hEvAllB := stripCalleePassthrough_eval hInv site.valOff (Nat.le_refl _) hStrip hEvRemB
              rw [Nat.sub_self, List.drop_zero, ← hNpB] at hEvAllB
              have hRetLen : Nat.beq retVals.length callResArity = true := by
                rw [Nat.beq_eq, evalOpnds_len retsC hEvC, hRetsLen]
              have hCurC : run_insts p 1 site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC [] s1 =
                  some (.Ret retVals s1) := by
                simp only [run_insts, runCore_succ, runStep, runInstsStep, hTC, runTermStep, hEvC]
              have hCalleeRet : ∃ mC, run_fun p mC site.calleeId callArgVals sCall = some (.Ret retVals s1) :=
                hReachC 1 _ hCurC
              have ⟨hSubCont, hRunCont⟩ := hCont k retVals s1 (Nat.lt_succ_self k) hRetLen hCalleeRet
              refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvAllB, hToCont]; exact hSubCont, ?_⟩
              intro oB hRunB
              simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvAllB, hToCont] at hRunB
              exact hRunCont oB hRunB
      | cons headC restC ih =>
        rcases headC with ⟨instC, resTysC⟩
        intro remB cAt nrC envC envB s1 hSufB hFitC hFitB hSafeC hReachC hInv hZip
        cases remB with
        | nil => nomatch hZip
        | cons headB restB =>
          rcases headB with ⟨instB, resTysB⟩
          rw [zipCalleeInsts_cons] at hZip; dsimp only at hZip
          cases hSubTys : substTyList site.calleeTys resTysC with
          | none => rw [hSubTys] at hZip; nomatch hZip
          | some mappedTys =>
            rw [hSubTys] at hZip; dsimp only at hZip
            simp only [Bool.and_eq_true] at hZip
            rcases hZip with ⟨hTysDec, hInstChk⟩
            have hTysEq : mappedTys = resTysB := natList_eq_of_beq hTysDec
            subst hTysEq
            have hTysLenEq : mappedTys.length = resTysC.length := substTyList_length hSubTys
            have hNpB : (passVals ++ cParams).length = site.valOff + cBlk.params.length := by
              rw [List.length_append, hPassLen, hCLen]
            have hSufRestB : ∃ preB', blkB.body = preB' ++ restB := by
              rcases hSufB with ⟨preB, hEq⟩
              exact ⟨preB ++ [(instB, mappedTys)], by simp [hEq]⟩
            cases instC with
            | Op taggedC argsC =>
              have ⟨taggedB, argsB, hIB⟩ : ∃ tb ab, instB = .Op tb ab := by
                cases instB with
                | Op tb ab => exact ⟨tb, ab, rfl⟩
                | _ => nomatch hInstChk
              subst hIB
              dsimp only at hInstChk
              simp only [Bool.and_eq_true] at hInstChk
              rcases hInstChk with ⟨⟨⟨hTagSub, hArgsChk⟩, hTrapChk⟩, hRestZip⟩
              rcases SafeAllFuel.step_op hSafeC with ⟨argVals, hEvC, hNotStuckC, _, hNextSafeC⟩
              have hEvC' : evalOpnds cBlk.params.length nrC envC argsC = some argVals := by
                rw [← hCLen]; exact hEvC
              have hEvB : evalOpnds (passVals ++ cParams).length nrC envB argsB = some argVals := by
                rw [hNpB]; exact checkCalleeOpnds_eval hInv hArgsChk hEvC'
              have hStepEq := checkTaggedSubst_step_eq X site.calleeTys taggedC taggedB argVals s1 hTagSub
              cases hStepC : coreStepOp X taggedC argVals s1 with
              | Stuck => exact absurd hStepC hNotStuckC
              | Exhausted => exact absurd hStepC (coreStepOp_ne_exhausted X taggedC argVals s1)
              | Trap kind =>
                exfalso
                cases hCan : coreOpCanTrap taggedC.op with
                | false =>
                  exact coreStepOp_no_trap_of_canTrap_false X taggedC argVals s1 hCan kind hStepC
                | true =>
                  rw [hCan] at hTrapChk; simp only [↓reduceIte] at hTrapChk
                  rw [lookupSiteFast_eq_findSite hCalleeIdx, lookupSiteFast_eq_findSite hTgtIdx] at hTrapChk
                  cases hFC : findSite fc.sites { blk := cbId, «at» := cAt } <;>
                  cases hFB : findSite fb.sites { blk := site.blkOff + cbId, «at» := cAt } <;>
                    rw [hFC, hFB] at hTrapChk <;> dsimp only at hTrapChk
                  all_goals try contradiction
                  next cSite bSite =>
                  simp only [Bool.and_eq_true] at hTrapChk
                  have hNoTrapC := hCalleeFactsHold { «fun» := site.calleeId, site := cSite } hTrapChk.1.1.2
                  exact ReachesFrom.no_trap_at_op hSafeCall hReachC hEvC hFC hNoTrapC hStepC
              | Next resVals s2 =>
                have hStepB : coreStepOp X taggedB argVals s1 = .Next resVals s2 := by
                  rw [hStepEq]; exact hStepC
                have ⟨hBeqResC, hSafeAfterC⟩ := hNextSafeC resVals s2 hStepC
                have hResLenC : resVals.length = resTysC.length := Nat.eq_of_beq_eq_true hBeqResC
                have hBeqResB : Nat.beq resVals.length mappedTys.length = true := by
                  rw [Nat.beq_eq, hTysLenEq]; exact hResLenC
                have hReachAfterC := ReachesFrom.step_op hEvC hStepC hBeqResC hReachC
                dsimp [countBlockRes] at hFitC hFitB
                have hInv' := calleeEnvInv_bind (Wo := Wo) (X := X) resVals hInv
                  (by rw [hResLenC, ← hCLen]; omega)
                  (by rw [hResLenC, ← hNpB, ← hTysLenEq]; omega)
                have hEnvBEq : bindResults (D := CoreD Wo X) dB ((passVals ++ cParams).length + nrC) resVals envB =
                    bindResults (D := CoreD Wo X) dB ((site.valOff + cBlk.params.length) + nrC) resVals envB := by
                  rw [hNpB]
                have ⟨hSubRest, hRunRest⟩ := ih restB (cAt + 1) (nrC + resVals.length)
                  (bindResults (D := CoreD Wo X) dC (cParams.length + nrC) resVals envC)
                  (bindResults (D := CoreD Wo X) dB ((passVals ++ cParams).length + nrC) resVals envB)
                  s2 hSufRestB
                  (by rw [hResLenC]; omega)
                  (by rw [hResLenC, ← hTysLenEq]; omega)
                  hSafeAfterC hReachAfterC
                  (by rw [hCLen] at *; rw [hEnvBEq]; exact hInv')
                  hRestZip
                refine ⟨by unfold subcallsInstsStep; dsimp only [CoreD]; rw [hEvB]; dsimp only; rw [hStepB]; dsimp only; rw [hBeqResB]; exact hSubRest, ?_⟩
                intro oB hRunB
                rw [run_insts_cons_op, hEvB] at hRunB; dsimp only [CoreD] at hRunB
                rw [hStepB] at hRunB; dsimp only at hRunB; rw [hBeqResB] at hRunB; dsimp only at hRunB
                exact hRunRest oB hRunB
            | Call calleeC argsC =>
              cases calleeC with
              | Direct gC =>
                have ⟨gB, argsB, hIB⟩ : ∃ gb ab, instB = .Call (.Direct gb) ab := by
                  cases instB with
                  | Call cb ab =>
                    cases cb with
                    | Direct gb => exact ⟨gb, ab, rfl⟩
                    | _ => nomatch hInstChk
                  | _ => nomatch hInstChk
                subst hIB
                dsimp only at hInstChk
                simp only [Bool.and_eq_true] at hInstChk
                rcases hInstChk with ⟨⟨⟨hGEq, hGiChk⟩, hArgsChk⟩, hRestZip⟩
                have hgEq := FunId.eq_of_beq hGEq; subst hgEq
                cases hGi : callees.get gC with
                | none => rw [hGi] at hGiChk; nomatch hGiChk
                | some gi =>
                  rcases SafeAllFuel.step_call_direct hSafeC with ⟨argVals, hEvC, hSafeG, hAfterCallC⟩
                  have hEvC' : evalOpnds cBlk.params.length nrC envC argsC = some argVals := by
                    rw [← hCLen]; exact hEvC
                  have hEvB : evalOpnds (passVals ++ cParams).length nrC envB argsB = some argVals := by
                    rw [hNpB]; exact checkCalleeOpnds_eval hInv hArgsChk hEvC'
                  rcases core_subcall_bridge hCallsSucc hGi hSafeG with ⟨hReqQG, hSubQG, hOutQG⟩
                  dsimp [countBlockRes] at hFitC hFitB
                  have afterRetHelper :
                      ∀ (resVals : List (CoreD Wo X).Val) (s2 : CoreTrace),
                        run_fun q k gC argVals s1 = some (.Ret resVals s2) →
                        Nat.beq resVals.length mappedTys.length = true ∧
                        subcallsInstsStep q (progReq q) (runCore q k) (subcallsReqCore q (progReq q) k)
                          fid fb (site.blkOff + cbId) blkB (cAt + 1) (passVals ++ cParams).length
                          (nrC + resVals.length) dB
                          (bindResults dB ((passVals ++ cParams).length + nrC) resVals envB) restB s2 ∧
                        ∀ oB,
                          run_insts q (k + 1) fid fb (site.blkOff + cbId) blkB (cAt + 1) (passVals ++ cParams).length
                            (nrC + resVals.length) dB
                            (bindResults dB ((passVals ++ cParams).length + nrC) resVals envB) restB s2 = some oB →
                          ∃ M oA, run_fun p M fid a0 s0 = some oA ∧
                            (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
                    intro resVals s2 hRunQG
                    rcases hOutQG (.Ret resVals s2) hRunQG with ⟨mG, hRunPG⟩
                    have ⟨hBeqResC, hSafeAfterC⟩ := hAfterCallC mG resVals s2 hRunPG
                    have hResLenC : resVals.length = resTysC.length := Nat.eq_of_beq_eq_true hBeqResC
                    have hBeqResB : Nat.beq resVals.length mappedTys.length = true := by
                      rw [Nat.beq_eq, hTysLenEq]; exact hResLenC
                    have hReachAfterC := ReachesFrom.step_call_direct hEvC hRunPG hBeqResC hReachC
                    have hInv' := calleeEnvInv_bind (Wo := Wo) (X := X) resVals hInv
                      (by rw [hResLenC, ← hCLen]; omega)
                      (by rw [hResLenC, ← hNpB, ← hTysLenEq]; omega)
                    have hEnvBEq : bindResults (D := CoreD Wo X) dB ((passVals ++ cParams).length + nrC) resVals envB =
                        bindResults (D := CoreD Wo X) dB ((site.valOff + cBlk.params.length) + nrC) resVals envB := by
                      rw [hNpB]
                    have ⟨hSubR, hRunR⟩ := ih restB (cAt + 1) (nrC + resVals.length)
                      (bindResults dC (cParams.length + nrC) resVals envC)
                      (bindResults dB ((passVals ++ cParams).length + nrC) resVals envB)
                      s2 hSufRestB
                      (by rw [hResLenC]; omega)
                      (by rw [hResLenC, ← hTysLenEq]; omega)
                      hSafeAfterC hReachAfterC
                      (by rw [hCLen] at *; rw [hEnvBEq]; exact hInv')
                      hRestZip
                    exact ⟨hBeqResB, hSubR, hRunR⟩
                  refine ⟨?_, ?_⟩
                  · simp only [subcallsInstsStep, hEvB]
                    refine ⟨hReqQG, hSubQG, ?_⟩
                    cases hCallQ : runCore q k (.fun_ gC argVals s1) with
                    | none => trivial
                    | some cOut =>
                      cases cOut with
                      | Ret resVals s2 =>
                        have ⟨hBeqB, hSubR, _⟩ := afterRetHelper resVals s2 hCallQ
                        dsimp only; rw [hBeqB]; exact hSubR
                      | _ => trivial
                  · intro oB hRunB
                    rw [run_insts_cons_call_direct, hEvB] at hRunB; dsimp only at hRunB
                    cases hCallQ : run_fun q k gC argVals s1 with
                    | none => rw [hCallQ] at hRunB; nomatch hRunB
                    | some cOut =>
                      rw [hCallQ] at hRunB
                      cases cOut with
                      | Ret resVals s2 =>
                        have ⟨hBeqB, _, hRunR⟩ := afterRetHelper resVals s2 hCallQ
                        dsimp only at hRunB; rw [hBeqB] at hRunB
                        exact hRunR oB hRunB
                      | Trapped code =>
                        injection hRunB with hOutEq; subst hOutEq
                        rcases hOutQG (.Trapped code) hCallQ with ⟨mG, hRunPG⟩
                        have hCurC : run_insts p (mG + 1) site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC
                            ((.Call (.Direct gC) argsC, resTysC) :: restC) s1 = some (.Trapped code) := by
                          rw [run_insts_cons_call_direct, hEvC]; dsimp only; rw [hRunPG]
                        rcases hReachC (mG + 1) _ hCurC with ⟨mC, hRunCalleeTrap⟩
                        rcases hPropTrap mC code hRunCalleeTrap with ⟨M, hRunM⟩
                        exact ⟨M, .Trapped code, hRunM, rfl⟩
                      | Exhausted =>
                        rcases hOutQG .Exhausted hCallQ with ⟨mG, hRunPG⟩
                        exact absurd hRunPG (runCore_core_ne_exhausted p mG _)
                      | Stuck =>
                        rcases hOutQG .Stuck hCallQ with ⟨mG, hRunPG⟩
                        exact False.elim (safe_req_not_stuck hSafeG mG hRunPG)
              | Extern eC =>
                have ⟨eB, argsB, hIB⟩ : ∃ eb ab, instB = .Call (.Extern eb) ab := by
                  cases instB with
                  | Call cb ab =>
                    cases cb with
                    | Extern eb => exact ⟨eb, ab, rfl⟩
                    | _ => nomatch hInstChk
                  | _ => nomatch hInstChk
                subst hIB
                dsimp only at hInstChk
                simp only [Bool.and_eq_true] at hInstChk
                rcases hInstChk with ⟨⟨hEEq, hArgsChk⟩, hRestZip⟩
                have heEq := ExternId.eq_of_beq hEEq; subst heEq
                have hSafe0 := hSafeC 0
                simp only [safeReqCore_succ, safeStep, safeInstsStep] at hSafe0
                cases hEvC : evalOpnds (D := CoreD Wo X) cParams.length nrC envC argsC with
                | none => rw [hEvC] at hSafe0; exact False.elim hSafe0
                | some argVals =>
                  rw [hEvC] at hSafe0
                  cases hExtP : p.externs.get eC with
                  | none => rw [hExtP] at hSafe0; exact False.elim hSafe0
                  | some sig =>
                    rw [hExtP] at hSafe0
                    have hExtQ : q.externs.get eC = some sig := by rw [← hExtEq]; exact hExtP
                    have hArOk : Nat.beq argVals.length sig.arity = true := hSafe0.1
                    let ans := Wo.answer s1 eC argVals
                    let ev : TraceEvent := { ext := eC, args := Vals.ofList argVals, answer := Vals.ofList ans }
                    have hStepExt : (CoreD Wo X).extCall eC argVals s1 = .Next ans (s1 ++ [ev]) := rfl
                    have hBeqResC : Nat.beq ans.length resTysC.length = true := hSafe0.2.1
                    have hResLenC : ans.length = resTysC.length := Nat.eq_of_beq_eq_true hBeqResC
                    have hBeqResB : Nat.beq ans.length mappedTys.length = true := by
                      rw [Nat.beq_eq, hTysLenEq]; exact hResLenC
                    have hEvC' : evalOpnds cBlk.params.length nrC envC argsC = some argVals := by
                      rw [← hCLen]; exact hEvC
                    have hEvB : evalOpnds (passVals ++ cParams).length nrC envB argsB = some argVals := by
                      rw [hNpB]; exact checkCalleeOpnds_eval hInv hArgsChk hEvC'
                    have hSafeAfterC : SafeAllFuel p (.insts site.calleeId fc cbId cBlk (cAt + 1)
                        cParams.length (nrC + ans.length) dC
                        (bindResults dC (cParams.length + nrC) ans envC) restC (s1 ++ [ev])) := by
                      intro m; have hm := hSafeC m
                      simp only [safeReqCore_succ, safeStep, safeInstsStep, hEvC, hExtP, hArOk] at hm
                      exact hm.2.2
                    have hReachAfterC := ReachesFrom.step_call_extern hEvC hExtP hArOk hStepExt hBeqResC hReachC
                    dsimp [countBlockRes] at hFitC hFitB
                    have hInv' := calleeEnvInv_bind (Wo := Wo) (X := X) ans hInv
                      (by rw [hResLenC, ← hCLen]; omega)
                      (by rw [hResLenC, ← hNpB, ← hTysLenEq]; omega)
                    have hEnvBEq : bindResults (D := CoreD Wo X) dB ((passVals ++ cParams).length + nrC) ans envB =
                        bindResults (D := CoreD Wo X) dB ((site.valOff + cBlk.params.length) + nrC) ans envB := by
                      rw [hNpB]
                    have ⟨hSubR, hRunR⟩ := ih restB (cAt + 1) (nrC + ans.length)
                      (bindResults (D := CoreD Wo X) dC (cParams.length + nrC) ans envC)
                      (bindResults (D := CoreD Wo X) dB ((passVals ++ cParams).length + nrC) ans envB)
                      (s1 ++ [ev]) hSufRestB
                      (by rw [hResLenC]; omega)
                      (by rw [hResLenC, ← hTysLenEq]; omega)
                      hSafeAfterC hReachAfterC
                      (by rw [hCLen] at *; rw [hEnvBEq]; exact hInv')
                      hRestZip
                    refine ⟨?_, ?_⟩
                    · unfold subcallsInstsStep; dsimp only; rw [hEvB]; dsimp only
                      rw [hExtQ]; dsimp only; rw [hArOk]; dsimp only [CoreD]
                      dsimp only [ans, ev] at hBeqResB hSubR
                      rw [hBeqResB]; exact hSubR
                    · intro oB hRunB
                      rw [run_insts_cons_call_extern, hEvB] at hRunB; dsimp only at hRunB
                      rw [hExtQ] at hRunB; dsimp only at hRunB
                      rw [hArOk] at hRunB; dsimp only [CoreD] at hRunB
                      dsimp only [ans, ev] at hBeqResB hRunR
                      rw [hBeqResB] at hRunB; dsimp only at hRunB
                      exact hRunR oB hRunB
            | CallInd fnC argsC =>
              cases instB with
              | Op _ _ | Call _ _ => nomatch hInstChk
              | CallInd fnB argsB =>
                dsimp only at hInstChk
                simp only [Bool.and_eq_true] at hInstChk
                rcases hInstChk with ⟨⟨hFnEq, hArgsChk⟩, hRestZip⟩
                have hHasInd : funHasCallInd fb = true :=
                  fb_block_has_callInd hGetBlkB hSufB rfl
                rcases SafeAllFuel.step_call_ind hSafeC with
                  ⟨fnVal, argVals, gC, hEvFnC, hEvArgsC, hFnTgt, hSafeG, hAfterCallC⟩
                have ⟨gC0, hFnVal⟩ : ∃ g0, fnVal = .Fn g0 := by
                  cases fnVal with
                  | Fn g0 => exact ⟨g0, rfl⟩
                  | _ => nomatch hFnTgt
                subst hFnVal
                injection hFnTgt with hEqG; subst hEqG
                rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p gC0 argVals s1).mp hSafeG) with
                  ⟨ga, hGetGa, _, _, _⟩
                rcases hIndCov hHasInd gC0 ga hGetGa with ⟨gi, hGi⟩
                have hEvFnC' : evalOpnd (D := CoreD Wo X) cBlk.params.length nrC envC fnC = some (.Fn gC0) := by
                  rw [← hCLen]; exact hEvFnC
                have hEvArgsC' : evalOpnds (D := CoreD Wo X) cBlk.params.length nrC envC argsC = some argVals := by
                  rw [← hCLen]; exact hEvArgsC
                have hEvFnB : evalOpnd (D := CoreD Wo X) (passVals ++ cParams).length nrC envB fnB = some (.Fn gC0) := by
                  rw [hNpB]; exact shiftCalleeOpnd_eval hInv hFnEq hEvFnC'
                have hEvArgsB : evalOpnds (D := CoreD Wo X) (passVals ++ cParams).length nrC envB argsB = some argVals := by
                  rw [hNpB]; exact checkCalleeOpnds_eval hInv hArgsChk hEvArgsC'
                rcases core_subcall_bridge hCallsSucc hGi hSafeG with ⟨hReqQG, hSubQG, hOutQG⟩
                dsimp [countBlockRes] at hFitC hFitB
                have afterRetHelper :
                    ∀ (resVals : List (CoreD Wo X).Val) (s2 : CoreTrace),
                      run_fun q k gC0 argVals s1 = some (.Ret resVals s2) →
                      Nat.beq resVals.length mappedTys.length = true ∧
                      subcallsInstsStep q (progReq q) (runCore q k) (subcallsReqCore q (progReq q) k)
                        fid fb (site.blkOff + cbId) blkB (cAt + 1) (passVals ++ cParams).length
                        (nrC + resVals.length) dB
                        (bindResults dB ((passVals ++ cParams).length + nrC) resVals envB) restB s2 ∧
                      ∀ oB,
                        run_insts q (k + 1) fid fb (site.blkOff + cbId) blkB (cAt + 1) (passVals ++ cParams).length
                          (nrC + resVals.length) dB
                          (bindResults dB ((passVals ++ cParams).length + nrC) resVals envB) restB s2 = some oB →
                        ∃ M oA, run_fun p M fid a0 s0 = some oA ∧
                          (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
                  intro resVals s2 hRunQG
                  rcases hOutQG (.Ret resVals s2) hRunQG with ⟨mG, hRunPG⟩
                  have ⟨hBeqResC, hSafeAfterC⟩ := hAfterCallC mG resVals s2 hRunPG
                  have hResLenC : resVals.length = resTysC.length := Nat.eq_of_beq_eq_true hBeqResC
                  have hBeqResB : Nat.beq resVals.length mappedTys.length = true := by
                    rw [Nat.beq_eq, hTysLenEq]; exact hResLenC
                  have hReachAfterC := ReachesFrom.step_call_ind hEvFnC hEvArgsC rfl hRunPG hBeqResC hReachC
                  have hInv' := calleeEnvInv_bind (Wo := Wo) (X := X) resVals hInv
                    (by rw [hResLenC, ← hCLen]; omega)
                    (by rw [hResLenC, ← hNpB, ← hTysLenEq]; omega)
                  have hEnvBEq : bindResults (D := CoreD Wo X) dB ((passVals ++ cParams).length + nrC) resVals envB =
                      bindResults (D := CoreD Wo X) dB ((site.valOff + cBlk.params.length) + nrC) resVals envB := by
                    rw [hNpB]
                  have ⟨hSubR, hRunR⟩ := ih restB (cAt + 1) (nrC + resVals.length)
                    (bindResults dC (cParams.length + nrC) resVals envC)
                    (bindResults dB ((passVals ++ cParams).length + nrC) resVals envB)
                    s2 hSufRestB
                    (by rw [hResLenC]; omega)
                    (by rw [hResLenC, ← hTysLenEq]; omega)
                    hSafeAfterC hReachAfterC
                    (by rw [hCLen] at *; rw [hEnvBEq]; exact hInv')
                    hRestZip
                  exact ⟨hBeqResB, hSubR, hRunR⟩
                refine ⟨?_, ?_⟩
                · simp only [subcallsInstsStep, hEvFnB, hEvArgsB]
                  refine ⟨hReqQG, hSubQG, ?_⟩
                  cases hCallQ : runCore q k (.fun_ gC0 argVals s1) with
                  | none => trivial
                  | some cOut =>
                    cases cOut with
                    | Ret resVals s2 =>
                      have ⟨hBeqB, hSubR, _⟩ := afterRetHelper resVals s2 hCallQ
                      dsimp only; rw [hBeqB]; exact hSubR
                    | _ => trivial
                · intro oB hRunB
                  rw [run_insts_cons_call_ind, hEvFnB, hEvArgsB] at hRunB
                  dsimp only [CoreD] at hRunB
                  cases hCallQ : run_fun q k gC0 argVals s1 with
                  | none => rw [hCallQ] at hRunB; nomatch hRunB
                  | some cOut =>
                    rw [hCallQ] at hRunB
                    cases cOut with
                    | Ret resVals s2 =>
                      have ⟨hBeqB, _, hRunR⟩ := afterRetHelper resVals s2 hCallQ
                      dsimp only at hRunB; rw [hBeqB] at hRunB
                      exact hRunR oB hRunB
                    | Trapped code =>
                      injection hRunB with hOutEq; subst hOutEq
                      rcases hOutQG (.Trapped code) hCallQ with ⟨mG, hRunPG⟩
                      have hCurC : run_insts p (mG + 1) site.calleeId fc cbId cBlk cAt cParams.length nrC dC envC
                          ((.CallInd fnC argsC, resTysC) :: restC) s1 = some (.Trapped code) := by
                        rw [run_insts_cons_call_ind, hEvFnC, hEvArgsC]; dsimp only [CoreD]; rw [hRunPG]
                      rcases hReachC (mG + 1) _ hCurC with ⟨mC, hRunCalleeTrap⟩
                      rcases hPropTrap mC code hRunCalleeTrap with ⟨M, hRunM⟩
                      exact ⟨M, .Trapped code, hRunM, rfl⟩
                    | Exhausted =>
                      rcases hOutQG .Exhausted hCallQ with ⟨mG, hRunPG⟩
                      exact absurd hRunPG (runCore_core_ne_exhausted p mG _)
                    | Stuck =>
                      rcases hOutQG .Stuck hCallQ with ⟨mG, hRunPG⟩
                      exact False.elim (safe_req_not_stuck hSafeG mG hRunPG)

/-! ## 10. Caller-Segment Simulation, `inst_sound`, `inst_preserves_wf`, and `inst_maps_notrap` -/

/-- Strong-fuel simulation across all caller blocks and `contBlk` segments of `fa` in `fb`. -/
private theorem sim_caller_blocks {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (p q : Prog (CoreD Wo X))
    (fid : FunId) (fa fb : Fun (CoreD Wo X)) (fi : MachIface)
    (w : InstWitness) (callees : Tree FunId MachIface)
    (a0 : List Val) (s0 : CoreTrace)
    (hGetFa : p.funs.get fid = some fa)
    (hGetFb : q.funs.get fid = some fb)
    (hInlSub : ∀ cid fc, inlined.get cid = some fc → p.funs.get cid = some fc)
    (hExtEq : p.externs = q.externs)
    (hSrcIdx : sitesIndexOk fa.sites w.srcPtSite = true)
    (hTgtIdx : sitesIndexOk fb.sites w.tgtPtSite = true)
    (hInlIdx : ∀ cid fc cIdx, inlined.get cid = some fc → w.calleePtSites.get cid = some cIdx →
      sitesIndexOk fc.sites cIdx = true)
    (hWalkAll : ∃ inlF visF cntF,
      walkCallerBlocks inlined fa fb fi w callees fa.blocks w.inlines 0 0 =
        some (inlF, visF, cntF))
    (hCalleeFactsHold : ∀ nt, calleeFactIn w.calleeFacts nt → no_trap p nt)
    (hIndCov : funHasCallInd fb = true →
      ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi) :
    ∀ (k : Nat),
      calls_refine p q callees k →
      ∀ (bSrc : Nat) (ps : List Val) (sCur : CoreTrace),
        SafeAllFuel p (.block fid bSrc ps sCur) →
        ReachesFrom p fid a0 s0 (.block fid bSrc ps sCur) →
        subcallsReqCore q (progReq q) k (.block fid bSrc ps sCur) ∧
        ∀ oB : Out (CoreD Wo X),
          run_block q k fid bSrc ps sCur = some oB →
          ∃ (M : Nat) (oA : Out (CoreD Wo X)),
            run_fun p M fid a0 s0 = some oA ∧
            (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
  intro k
  -- Strong induction on target fuel `k` via `Nat.rec` on an upper bound `K`:
  suffices hBounded :
      ∀ (K : Nat) (k : Nat), k ≤ K →
        calls_refine p q callees k →
        ∀ (bSrc : Nat) (ps : List Val) (sCur : CoreTrace),
          SafeAllFuel p (.block fid bSrc ps sCur) →
          ReachesFrom p fid a0 s0 (.block fid bSrc ps sCur) →
          subcallsReqCore q (progReq q) k (.block fid bSrc ps sCur) ∧
          ∀ oB : Out (CoreD Wo X),
            run_block q k fid bSrc ps sCur = some oB →
            ∃ (M : Nat) (oA : Out (CoreD Wo X)),
              run_fun p M fid a0 s0 = some oA ∧
              (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB by
    exact hBounded k k (Nat.le_refl k)
  intro K
  induction K with
  | zero =>
    intro k hk0 _ _ _ _ _ _
    have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hk
    exact ⟨trivial, fun _ h => nomatch h⟩
  | succ K' ihK =>
    intro k hkLe hCallsK bSrc ps sCur hSafeBlkA hReachBlkA
    cases Nat.eq_or_lt_of_le hkLe with
    | inr hLt =>
      exact ihK k (Nat.le_of_lt_succ hLt) hCallsK bSrc ps sCur hSafeBlkA hReachBlkA
    | inl hEqK =>
      subst hEqK
      -- Now target fuel is `K' + 1`, and `ihK` applies to EVERY `k' ≤ K'`!
      have ihBlk :
          ∀ (k' : Nat), k' ≤ K' →
            ∀ (bSrc' : Nat) (ps' : List Val) (s' : CoreTrace),
              SafeAllFuel p (.block fid bSrc' ps' s') →
              ReachesFrom p fid a0 s0 (.block fid bSrc' ps' s') →
              subcallsReqCore q (progReq q) k' (.block fid bSrc' ps' s') ∧
              ∀ oB : Out (CoreD Wo X),
                run_block q k' fid bSrc' ps' s' = some oB →
                ∃ (M : Nat) (oA : Out (CoreD Wo X)),
                  run_fun p M fid a0 s0 = some oA ∧
                  (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB :=
        fun k' hk' => ihK k' hk' (calls_refine_anti (Nat.le_succ_of_le hk') hCallsK)
      rcases SafeAllFuel.step_block hGetFa hSafeBlkA with ⟨blkA, hGetBlkA, hBeqPsA, hSafeInstsA0⟩
      have hReachInstsA0 := ReachesFrom.step_block hGetFa hGetBlkA hBeqPsA hReachBlkA
      rcases hWalkAll with ⟨inlF, visF, cntF, hWT⟩
      rcases walkCallerBlocks_of_getNat hWT hGetBlkA with
        ⟨inl1, vis1, cnt1, inl2, vis2, cnt2, hChkBlk⟩
      unfold checkCallerBlock at hChkBlk
      split at hChkBlk
      · nomatch hChkBlk
      · cases hGetBlkB0 : fb.blocks.getNat bSrc <;>
        cases hSubParams : substTyList w.tyMap blkA.params <;>
          rw [hGetBlkB0, hSubParams] at hChkBlk <;> dsimp only at hChkBlk
        all_goals try contradiction
        next blkB0 substParams =>
        cases hParamsDec : natListBeq substParams blkB0.params with
        | false => rw [hParamsDec] at hChkBlk; simp at hChkBlk
        | true =>
        simp [hParamsDec] at hChkBlk
        have hSubstEq : substParams = blkB0.params := natList_eq_of_beq hParamsDec
        have hParamsLenEq : blkB0.params.length = blkA.params.length := by
          rw [← hSubstEq]; exact substTyList_length hSubParams
        have hLenPsA : ps.length = blkA.params.length := Nat.eq_of_beq_eq_true hBeqPsA
        have hLenPsB : ps.length = blkB0.params.length := by rw [hParamsLenEq, hLenPsA]
        have hBeqPsB : Nat.beq ps.length blkB0.params.length = true := Nat.beq_eq.mpr hLenPsB
        let npA := blkA.params.length
        let capA := ps.length + countBlockRes blkA.body
        let dA := Radix.depthFor capA
        let dKnown := Radix.depthFor (npA + countBlockRes blkA.body)
        have hdKnownEq : dKnown = dA := by dsimp [dKnown, dA, capA, npA]; rw [hLenPsA]
        -- General segment theorem across all `remA` (and `contBlk` jumps at smaller target fuel `kSeg ≤ K'`)!
        have segSim :
            ∀ (remA : List (Inst (CoreD Wo X) × List TyIx))
              (kSeg : Nat), kSeg ≤ K' →
              ∀ (bTgt : Nat) (blkB : Block (CoreD Wo X)) (psB : List Val)
                (remB : List (Inst (CoreD Wo X) × List TyIx))
                (srcAt nrA rBase nrB deadMask tgtAt : Nat)
                (envA envB known : Radix Val) (knownMask : Nat)
                (remInl : List InlineSite) (vis cnt : Nat)
                (inlOut : List InlineSite) (visOut cntOut : Nat)
                (s1 : CoreTrace),
                fb.blocks.getNat bTgt = some blkB →
                psB.length = blkB.params.length →
                blkB.params.length = npA + rBase →
                (∃ preB, blkB.body = preB ++ remB) →
                ps.length + nrA + countBlockRes remA ≤ capA →
                psB.length + nrB + countBlockRes remB ≤ psB.length + countBlockRes blkB.body →
                SafeAllFuel p (.insts fid fa bSrc blkA srcAt ps.length nrA dA envA remA s1) →
                ReachesFrom p fid a0 s0 (.insts fid fa bSrc blkA srcAt ps.length nrA dA envA remA s1) →
                CallerSegEnvInv dA (Radix.depthFor (psB.length + countBlockRes blkB.body))
                  npA nrA rBase nrB capA (psB.length + countBlockRes blkB.body) deadMask envA envB →
                KnownEnvSound dKnown (npA + nrA) known envA knownMask →
                zipCallerSeg.go inlined fa fb fi w callees bSrc dKnown npA blkA.term
                  remA srcAt nrA rBase deadMask bTgt tgtAt known knownMask
                  blkB.term remB remInl vis cnt = some (inlOut, visOut, cntOut) →
                subcallsInstsStep q (progReq q) (runCore q kSeg) (subcallsReqCore q (progReq q) kSeg)
                  fid fb bTgt blkB tgtAt psB.length nrB
                  (Radix.depthFor (psB.length + countBlockRes blkB.body)) envB remB s1 ∧
                ∀ oB : Out (CoreD Wo X),
                  run_insts q (kSeg + 1) fid fb bTgt blkB tgtAt psB.length nrB
                    (Radix.depthFor (psB.length + countBlockRes blkB.body)) envB remB s1 = some oB →
                  ∃ (M : Nat) (oA : Out (CoreD Wo X)),
                    run_fun p M fid a0 s0 = some oA ∧
                    (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
          intro remA
          induction remA with
          | nil =>
            intro kSeg hkSeg bTgt blkB psB remB srcAt nrA rBase nrB deadMask tgtAt
                  envA envB known knownMask remInl vis cnt inlOut visOut cntOut s1
                  hGetB hPsBLen hBlkBParams _ _ _ hSafeA hReachA hEnvInv _ hGo
            unfold zipCallerSeg.go at hGo; dsimp only at hGo
            cases remB with
            | cons _ _ => nomatch hGo
            | nil =>
              cases hTermOk : zipCallerTerm fa fb fi w callees bSrc srcAt bTgt tgtAt npA rBase deadMask blkA.term blkB.term with
              | false => rw [hTermOk] at hGo; simp at hGo
              | true =>
                clear hGo
                have hCallsSeg : calls_refine p q callees (kSeg + 1) :=
                  calls_refine_anti (Nat.succ_le_succ hkSeg) hCallsK
                have hNpBEq : psB.length = npA + rBase := by rw [hPsBLen, hBlkBParams]
                unfold zipCallerTerm at hTermOk
                cases hTA : blkA.term with
                | Jump eA =>
                  cases hTB : blkB.term with
                  | Branch _ _ _ | Switch _ _ _ | TailCall _ _ | Return _ | Trap _ =>
                    rw [hTA, hTB] at hTermOk; nomatch hTermOk
                  | Jump eB =>
                    rw [hTA, hTB] at hTermOk; dsimp only at hTermOk
                    unfold checkCallerEdge at hTermOk
                    simp only [Bool.and_eq_true, Nat.beq_eq] at hTermOk
                    rcases hTermOk with ⟨hToEq, hDstChk⟩
                    cases hDA : fa.blocks.getNat eA.to <;> cases hDB : fb.blocks.getNat eB.to <;>
                      rw [hDA, hDB] at hDstChk <;> dsimp only at hDstChk
                    all_goals try contradiction
                    simp only [Bool.and_eq_true] at hDstChk
                    have hSafe0 := hSafeA 0
                    rw [safeReqCore_succ] at hSafe0
                    simp only [safeStep, safeInstsStep, hTA, safeTermStep] at hSafe0
                    cases hEvA : evalOpnds (D := CoreD Wo X) ps.length nrA envA eA.args with
                    | none => rw [hEvA] at hSafe0; exact False.elim hSafe0
                    | some eVals =>
                      have hEvA' : evalOpnds (D := CoreD Wo X) npA nrA envA eA.args = some eVals := by
                        dsimp [npA]; rw [← hLenPsA]; exact hEvA
                      have hEvB : evalOpnds (D := CoreD Wo X) psB.length nrB envB eB.args = some eVals := by
                        rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hDstChk.2 hEvA'
                      have hSafeNextA : SafeAllFuel p (.block fid eA.to eVals s1) := by
                        intro m; have hm := hSafeA (m + 1)
                        rw [safeReqCore_succ] at hm
                        simp only [safeStep, safeInstsStep, hTA, safeTermStep, hEvA] at hm
                        exact hm
                      have hReachNextA : ReachesFrom p fid a0 s0 (.block fid eA.to eVals s1) := by
                        intro m out hN
                        have hCur : run_insts p (m + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA [] s1 = some out := by
                          simp only [run_insts, runCore_succ, runStep, runInstsStep, hTA, runTermStep, hEvA]
                          exact hN
                        exact hReachA (m + 1) out hCur
                      have ⟨hSubN, hRunN⟩ := ihBlk kSeg hkSeg eA.to eVals s1 hSafeNextA hReachNextA
                      refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvB, ← hToEq]; exact hSubN, ?_⟩
                      intro oB hRunB
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvB, ← hToEq] at hRunB
                      exact hRunN oB hRunB
                | Branch condA tA fA =>
                  cases hTB : blkB.term with
                  | Jump _ | Switch _ _ _ | TailCall _ _ | Return _ | Trap _ =>
                    rw [hTA, hTB] at hTermOk; nomatch hTermOk
                  | Branch condB tB fB =>
                    rw [hTA, hTB] at hTermOk; dsimp only at hTermOk
                    simp only [Bool.and_eq_true] at hTermOk
                    rcases hTermOk with ⟨⟨hCondChk, hET⟩, hEF⟩
                    have hSafe0 := hSafeA 0
                    rw [safeReqCore_succ] at hSafe0
                    simp only [safeStep, safeInstsStep, hTA, safeTermStep] at hSafe0
                    cases hEvCA : evalOpnd (D := CoreD Wo X) ps.length nrA envA condA with
                    | none => rw [hEvCA] at hSafe0; exact False.elim hSafe0
                    | some cv =>
                      rw [hEvCA] at hSafe0
                      have hEvCA' : evalOpnd (D := CoreD Wo X) npA nrA envA condA = some cv := by
                        dsimp [npA]; rw [← hLenPsA]; exact hEvCA
                      have hEvCB : evalOpnd (D := CoreD Wo X) psB.length nrB envB condB = some cv := by
                        rw [hNpBEq]; exact checkSegOpnd_eval hEnvInv hCondChk hEvCA'
                      have ⟨bv, hCvEq⟩ : ∃ b0, cv = .Bool b0 := by
                        cases cv with
                        | Bool b0 => exact ⟨b0, rfl⟩
                        | _ => exact False.elim hSafe0
                      subst hCvEq
                      cases bv with
                        | true =>
                          unfold checkCallerEdge at hET
                          simp only [Bool.and_eq_true, Nat.beq_eq] at hET
                          rcases hET with ⟨hToEq, hDstChk⟩
                          cases hDA : fa.blocks.getNat tA.to <;> cases hDB : fb.blocks.getNat tB.to <;>
                            rw [hDA, hDB] at hDstChk <;> dsimp only at hDstChk
                          all_goals try contradiction
                          simp only [Bool.and_eq_true] at hDstChk
                          dsimp only at hSafe0
                          cases hEvA : evalOpnds (D := CoreD Wo X) ps.length nrA envA tA.args with
                          | none => rw [hEvA] at hSafe0; exact False.elim hSafe0
                          | some eVals =>
                            have hEvA' : evalOpnds (D := CoreD Wo X) npA nrA envA tA.args = some eVals := by
                              dsimp [npA]; rw [← hLenPsA]; exact hEvA
                            have hEvB : evalOpnds (D := CoreD Wo X) psB.length nrB envB tB.args = some eVals := by
                              rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hDstChk.2 hEvA'
                            have hSafeNextA : SafeAllFuel p (.block fid tA.to eVals s1) := by
                              intro m; have hm := hSafeA (m + 1)
                              rw [safeReqCore_succ] at hm
                              simp only [safeStep, safeInstsStep, hTA, safeTermStep, hEvCA, hEvA] at hm
                              exact hm
                            have hReachNextA : ReachesFrom p fid a0 s0 (.block fid tA.to eVals s1) := by
                              intro m out hN
                              have hCur : run_insts p (m + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA [] s1 = some out := by
                                simp only [run_insts, runCore_succ, runStep, runInstsStep, hTA, runTermStep, hEvCA, hEvA]
                                exact hN
                              exact hReachA (m + 1) out hCur
                            have ⟨hSubN, hRunN⟩ := ihBlk kSeg hkSeg tA.to eVals s1 hSafeNextA hReachNextA
                            refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvCB, hEvB, ← hToEq]; exact hSubN, ?_⟩
                            intro oB hRunB
                            simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvCB, hEvB, ← hToEq] at hRunB
                            exact hRunN oB hRunB
                        | false =>
                          unfold checkCallerEdge at hEF
                          simp only [Bool.and_eq_true, Nat.beq_eq] at hEF
                          rcases hEF with ⟨hToEq, hDstChk⟩
                          cases hDA : fa.blocks.getNat fA.to <;> cases hDB : fb.blocks.getNat fB.to <;>
                            rw [hDA, hDB] at hDstChk <;> dsimp only at hDstChk
                          all_goals try contradiction
                          simp only [Bool.and_eq_true] at hDstChk
                          dsimp only at hSafe0
                          cases hEvA : evalOpnds (D := CoreD Wo X) ps.length nrA envA fA.args with
                          | none => rw [hEvA] at hSafe0; exact False.elim hSafe0
                          | some eVals =>
                            have hEvA' : evalOpnds (D := CoreD Wo X) npA nrA envA fA.args = some eVals := by
                              dsimp [npA]; rw [← hLenPsA]; exact hEvA
                            have hEvB : evalOpnds (D := CoreD Wo X) psB.length nrB envB fB.args = some eVals := by
                              rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hDstChk.2 hEvA'
                            have hSafeNextA : SafeAllFuel p (.block fid fA.to eVals s1) := by
                              intro m; have hm := hSafeA (m + 1)
                              rw [safeReqCore_succ] at hm
                              simp only [safeStep, safeInstsStep, hTA, safeTermStep, hEvCA, hEvA] at hm
                              exact hm
                            have hReachNextA : ReachesFrom p fid a0 s0 (.block fid fA.to eVals s1) := by
                              intro m out hN
                              have hCur : run_insts p (m + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA [] s1 = some out := by
                                simp only [run_insts, runCore_succ, runStep, runInstsStep, hTA, runTermStep, hEvCA, hEvA]
                                exact hN
                              exact hReachA (m + 1) out hCur
                            have ⟨hSubN, hRunN⟩ := ihBlk kSeg hkSeg fA.to eVals s1 hSafeNextA hReachNextA
                            refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvCB, hEvB, ← hToEq]; exact hSubN, ?_⟩
                            intro oB hRunB
                            simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvCB, hEvB, ← hToEq] at hRunB
                            exact hRunN oB hRunB
                | Switch scrutA casesA dfltA =>
                  cases hTB : blkB.term with
                  | Jump _ | Branch _ _ _ | TailCall _ _ | Return _ | Trap _ =>
                    rw [hTA, hTB] at hTermOk; nomatch hTermOk
                  | Switch scrutB casesB dfltB =>
                    rw [hTA, hTB] at hTermOk; dsimp only at hTermOk
                    simp only [Bool.and_eq_true] at hTermOk
                    rcases hTermOk with ⟨⟨hScrutChk, hDfltOk⟩, hCasesOk⟩
                    have hSafe0 := hSafeA 0
                    rw [safeReqCore_succ] at hSafe0
                    simp only [safeStep, safeInstsStep, hTA, safeTermStep] at hSafe0
                    cases hEvSA : evalOpnd (D := CoreD Wo X) ps.length nrA envA scrutA with
                    | none => rw [hEvSA] at hSafe0; exact False.elim hSafe0
                    | some sv =>
                      rw [hEvSA] at hSafe0
                      have hEvSA' : evalOpnd (D := CoreD Wo X) npA nrA envA scrutA = some sv := by
                        dsimp [npA]; rw [← hLenPsA]; exact hEvSA
                      have hEvSB : evalOpnd (D := CoreD Wo X) psB.length nrB envB scrutB = some sv := by
                        rw [hNpBEq]; exact checkSegOpnd_eval hEnvInv hScrutChk hEvSA'
                      have handleSw :
                          ∀ (eA eB : Edge (CoreD Wo X)),
                            checkCallerEdge fa fb npA rBase deadMask eA eB = true →
                            (∀ m, match evalOpnds (D := CoreD Wo X) ps.length nrA envA eA.args with
                              | none => False
                              | some edgeVals => safeReqCore p (progReq p) m (.block fid eA.to edgeVals s1)) →
                            (∀ m vs out,
                              evalOpnds (D := CoreD Wo X) ps.length nrA envA eA.args = some vs →
                              run_block p m fid eA.to vs s1 = some out →
                              ∃ M, run_fun p M fid a0 s0 = some out) →
                            ∃ eValsB,
                              evalOpnds (D := CoreD Wo X) psB.length nrB envB eB.args = some eValsB ∧
                              subcallsReqCore q (progReq q) kSeg (.block fid eB.to eValsB s1) ∧
                              ∀ oB : Out (CoreD Wo X),
                                run_block q kSeg fid eB.to eValsB s1 = some oB →
                                ∃ (M : Nat) (oA : Out (CoreD Wo X)),
                                  run_fun p M fid a0 s0 = some oA ∧
                                  (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
                        intro eA eB hEdge hSafeE hReachE
                        unfold checkCallerEdge at hEdge
                        simp only [Bool.and_eq_true, Nat.beq_eq] at hEdge
                        rcases hEdge with ⟨hToEq, hDstChk⟩
                        cases hDA : fa.blocks.getNat eA.to <;> cases hDB : fb.blocks.getNat eB.to <;>
                          rw [hDA, hDB] at hDstChk <;> dsimp only at hDstChk
                        all_goals try contradiction
                        simp only [Bool.and_eq_true] at hDstChk
                        have hSE0 := hSafeE 0
                        cases hEvA : evalOpnds (D := CoreD Wo X) ps.length nrA envA eA.args with
                        | none => rw [hEvA] at hSE0; exact False.elim hSE0
                        | some eVals =>
                          have hEvA' : evalOpnds (D := CoreD Wo X) npA nrA envA eA.args = some eVals := by
                            dsimp [npA]; rw [← hLenPsA]; exact hEvA
                          have hEvB : evalOpnds (D := CoreD Wo X) psB.length nrB envB eB.args = some eVals := by
                            rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hDstChk.2 hEvA'
                          have hSafeNextA : SafeAllFuel p (.block fid eA.to eVals s1) := by
                            intro m; have hm := hSafeE (m + 1)
                            rw [hEvA] at hm; exact hm
                          have hReachNextA : ReachesFrom p fid a0 s0 (.block fid eA.to eVals s1) :=
                            fun m out hN => hReachE m eVals out hEvA hN
                          have ⟨hSubN, hRunN⟩ := ihBlk kSeg hkSeg eA.to eVals s1 hSafeNextA hReachNextA
                          exact ⟨eVals, hEvB, by rw [← hToEq]; exact hSubN, by rw [← hToEq]; exact hRunN⟩
                      cases sv with
                      | Word _ keyVal =>
                        rcases checkCallerSwitchCases_lookup hCasesOk keyVal with ⟨hNA, hNB⟩ | ⟨eA, eB, hSA, hSB, hE⟩
                        · rcases handleSw dfltA dfltB hDfltOk
                            (fun m => by
                              have hm := hSafeA m; rw [safeReqCore_succ] at hm
                              simp only [safeStep, safeInstsStep, hTA, safeTermStep, hEvSA, hNA] at hm
                              cases hE : evalOpnds (D := CoreD Wo X) ps.length nrA envA dfltA.args <;>
                                simp only [hE] at hm ⊢ <;> exact hm)
                            (fun m vs out hEvE hN => by
                              have hCur : run_insts p (m + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA [] s1 = some out := by
                                simp only [run_insts, runCore_succ, runStep, runInstsStep, hTA, runTermStep, hEvSA, hNA, hEvE]
                                exact hN
                              exact hReachA (m + 1) out hCur)
                            with ⟨eValsB, hEvEB, hSubE, hRunE⟩
                          refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvSB, hNB, hEvEB]; exact hSubE, ?_⟩
                          intro oB hRunB
                          simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvSB, hNB, hEvEB] at hRunB
                          exact hRunE oB hRunB
                        · rcases handleSw eA eB hE
                            (fun m => by
                              have hm := hSafeA m; rw [safeReqCore_succ] at hm
                              simp only [safeStep, safeInstsStep, hTA, safeTermStep, hEvSA, hSA] at hm
                              cases hE2 : evalOpnds (D := CoreD Wo X) ps.length nrA envA eA.args <;>
                                simp only [hE2] at hm ⊢ <;> exact hm)
                            (fun m vs out hEvE hN => by
                              have hCur : run_insts p (m + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA [] s1 = some out := by
                                simp only [run_insts, runCore_succ, runStep, runInstsStep, hTA, runTermStep, hEvSA, hSA, hEvE]
                                exact hN
                              exact hReachA (m + 1) out hCur)
                            with ⟨eValsB, hEvEB, hSubE, hRunE⟩
                          refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvSB, hSB, hEvEB]; exact hSubE, ?_⟩
                          intro oB hRunB
                          simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvSB, hSB, hEvEB] at hRunB
                          exact hRunE oB hRunB
                      | Agg keyVal _ =>
                        rcases checkCallerSwitchCases_lookup hCasesOk keyVal with ⟨hNA, hNB⟩ | ⟨eA, eB, hSA, hSB, hE⟩
                        · rcases handleSw dfltA dfltB hDfltOk
                            (fun m => by
                              have hm := hSafeA m; rw [safeReqCore_succ] at hm
                              simp only [safeStep, safeInstsStep, hTA, safeTermStep, hEvSA, hNA] at hm
                              cases hE : evalOpnds (D := CoreD Wo X) ps.length nrA envA dfltA.args <;>
                                simp only [hE] at hm ⊢ <;> exact hm)
                            (fun m vs out hEvE hN => by
                              have hCur : run_insts p (m + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA [] s1 = some out := by
                                simp only [run_insts, runCore_succ, runStep, runInstsStep, hTA, runTermStep, hEvSA, hNA, hEvE]
                                exact hN
                              exact hReachA (m + 1) out hCur)
                            with ⟨eValsB, hEvEB, hSubE, hRunE⟩
                          refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvSB, hNB, hEvEB]; exact hSubE, ?_⟩
                          intro oB hRunB
                          simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvSB, hNB, hEvEB] at hRunB
                          exact hRunE oB hRunB
                        · rcases handleSw eA eB hE
                            (fun m => by
                              have hm := hSafeA m; rw [safeReqCore_succ] at hm
                              simp only [safeStep, safeInstsStep, hTA, safeTermStep, hEvSA, hSA] at hm
                              cases hE2 : evalOpnds (D := CoreD Wo X) ps.length nrA envA eA.args <;>
                                simp only [hE2] at hm ⊢ <;> exact hm)
                            (fun m vs out hEvE hN => by
                              have hCur : run_insts p (m + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA [] s1 = some out := by
                                simp only [run_insts, runCore_succ, runStep, runInstsStep, hTA, runTermStep, hEvSA, hSA, hEvE]
                                exact hN
                              exact hReachA (m + 1) out hCur)
                            with ⟨eValsB, hEvEB, hSubE, hRunE⟩
                          refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvSB, hSB, hEvEB]; exact hSubE, ?_⟩
                          intro oB hRunB
                          simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvSB, hSB, hEvEB] at hRunB
                          exact hRunE oB hRunB
                      | _ => exact False.elim hSafe0
                | TailCall calleeA argsA =>
                  cases calleeA with
                  | Extern _ => rw [hTA] at hTermOk; nomatch hTermOk
                  | Direct gA =>
                    cases hTB : blkB.term with
                    | Jump _ | Branch _ _ _ | Switch _ _ _ | Return _ | Trap _ =>
                      rw [hTA, hTB] at hTermOk; nomatch hTermOk
                    | TailCall calleeB argsB =>
                      cases calleeB with
                      | Extern _ => rw [hTA, hTB] at hTermOk; nomatch hTermOk
                      | Direct gB =>
                        rw [hTA, hTB] at hTermOk; dsimp only at hTermOk
                        simp only [Bool.and_eq_true] at hTermOk
                        rcases hTermOk with ⟨⟨hGEq, hGiChk⟩, hArgsChk⟩
                        have hgEq := FunId.eq_of_beq hGEq; subst hgEq
                        cases hGi : callees.get gA with
                        | none => rw [hGi] at hGiChk; nomatch hGiChk
                        | some gi =>
                          rw [hGi] at hGiChk
                          simp only [Bool.and_eq_true, Nat.beq_eq] at hGiChk
                          have hSafeA' : SafeAllFuel p (.insts fid fa bSrc
                              { params := blkA.params, body := blkA.body, term := .TailCall (.Direct gA) argsA }
                              srcAt ps.length nrA dA envA [] s1) := by
                            have hEqBlk : ({ params := blkA.params, body := blkA.body, term := .TailCall (.Direct gA) argsA } : Block _) = blkA := by
                              cases blkA; simp at hTA; subst hTA; rfl
                            rw [hEqBlk]; exact hSafeA
                          rcases SafeAllFuel.step_tailcall_direct hSafeA' with ⟨callArgs, hEvA, hSafeG⟩
                          have hEvA' : evalOpnds (D := CoreD Wo X) npA nrA envA argsA = some callArgs := by
                            dsimp [npA]; rw [← hLenPsA]; exact hEvA
                          have hEvB : evalOpnds (D := CoreD Wo X) psB.length nrB envB argsB = some callArgs := by
                            rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hArgsChk hEvA'
                          rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p gA callArgs s1).mp hSafeG) with
                            ⟨ga, hGetGa, hBeqArGa, hFunReqGa, _⟩
                          rcases hCallsSeg gA gi hGi with ⟨hMatchGaAll, hMatchGbAll, hRefG⟩
                          rcases hMatchGaAll ga hGetGa with ⟨hGaAr, hGaPre⟩
                          have hLenArgs : callArgs.length = gi.arity := by
                            rw [← hGaAr]; exact Nat.eq_of_beq_eq_true hBeqArGa
                          have hPreGi : evalPreClauses gi.preClauses callArgs s1 := by
                            change evalPreClauses ga.spec.contract.pre callArgs s1 at hFunReqGa
                            rw [← hGaPre]; exact hFunReqGa
                          have hInitG : (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) gi).init gA callArgs s1 callArgs s1 :=
                            ⟨callArgs, s1, hLenArgs, hPreGi, ⟨rfl, rfl, hLenArgs, hPreGi⟩, ⟨rfl, rfl, hLenArgs, hPreGi⟩⟩
                          have hProgReqQ : progReq q gA callArgs s1 := by
                            unfold progReq
                            cases hGb : q.funs.get gA with
                            | none => trivial
                            | some gb =>
                              exact (coreDialectBoundary Wo X).entry_implies_req gb gi gA callArgs s1 callArgs s1
                                (hMatchGbAll gb hGb) ⟨rfl, rfl, hLenArgs, hPreGi⟩
                          have ⟨hSubG, hOutG⟩ := hRefG kSeg (Nat.lt_succ_self kSeg) callArgs s1 callArgs s1 hInitG hSafeG
                          refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvB]; exact ⟨hProgReqQ, hSubG hProgReqQ⟩, ?_⟩
                          intro oB hRunB
                          simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvB] at hRunB
                          rcases hOutG kSeg (Nat.le_refl kSeg) oB hRunB with ⟨mG, oA, hRunPG, hRelG⟩
                          have hCurA : run_insts p (mG + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA [] s1 = some oA := by
                            simp only [run_insts, runCore_succ, runStep, runInstsStep, hTA, runTermStep, hEvA]
                            exact hRunPG
                          rcases hReachA (mG + 1) oA hCurA with ⟨M, hRunM⟩
                          refine ⟨M, oA, hRunM, ?_⟩
                          cases oA <;> cases oB <;> try exact hRelG
                          next rA sA' rB sB' =>
                          rcases hRelG with ⟨absRet, tr', hLenR, hRA, hRB⟩
                          simp only [DialectBoundary.retRepr] at hRA hRB
                          rw [hGiChk.2] at hLenR hRA hRB
                          exact ⟨absRet, tr', hLenR, hRA, hRB⟩
                | Return retsA =>
                  cases hTB : blkB.term with
                  | Jump _ | Branch _ _ _ | Switch _ _ _ | TailCall _ _ | Trap _ =>
                    rw [hTA, hTB] at hTermOk; nomatch hTermOk
                  | Return retsB =>
                    rw [hTA, hTB] at hTermOk; dsimp only at hTermOk
                    simp only [Bool.and_eq_true, Nat.beq_eq] at hTermOk
                    rcases hTermOk with ⟨hRetLen, hRetsChk⟩
                    have hSafe0 := hSafeA 0
                    rw [safeReqCore_succ] at hSafe0
                    simp only [safeStep, safeInstsStep, hTA, safeTermStep] at hSafe0
                    cases hEvA : evalOpnds (D := CoreD Wo X) ps.length nrA envA retsA with
                    | none => rw [hEvA] at hSafe0; exact False.elim hSafe0
                    | some retVals =>
                      have hEvA' : evalOpnds (D := CoreD Wo X) npA nrA envA retsA = some retVals := by
                        dsimp [npA]; rw [← hLenPsA]; exact hEvA
                      have hEvB : evalOpnds (D := CoreD Wo X) psB.length nrB envB retsB = some retVals := by
                        rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hRetsChk hEvA'
                      have hValsLen : retVals.length = fi.retArity := by
                        rw [evalOpnds_len retsA hEvA]; exact hRetLen
                      refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep], ?_⟩
                      intro oB hRunB
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvB] at hRunB
                      injection hRunB with hOutEq; subst hOutEq
                      have hCurA : run_insts p 1 fid fa bSrc blkA srcAt ps.length nrA dA envA [] s1 =
                          some (.Ret retVals s1) := by
                        simp only [run_insts, runCore_succ, runStep, runInstsStep, hTA, runTermStep, hEvA]
                      rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                      exact ⟨M, .Ret retVals s1, hRunM,
                             ⟨retVals, s1, hValsLen, ⟨rfl, rfl, hValsLen⟩, ⟨rfl, rfl, hValsLen⟩⟩⟩
                | Trap codeA =>
                  cases hTB : blkB.term with
                  | Jump _ | Branch _ _ _ | Switch _ _ _ | TailCall _ _ | Return _ =>
                    rw [hTA, hTB] at hTermOk; nomatch hTermOk
                  | Trap codeB =>
                    rw [hTA, hTB] at hTermOk; dsimp only at hTermOk
                    simp only [Bool.and_eq_true] at hTermOk
                    have hcEq := TrapCode.eq_of_beq hTermOk.1; subst hcEq
                    refine ⟨by simp only [subcallsInstsStep, hTB, subcallsTermStep], ?_⟩
                    intro oB hRunB
                    simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep] at hRunB
                    injection hRunB with hOutEq; subst hOutEq
                    have hCurA : run_insts p 1 fid fa bSrc blkA srcAt ps.length nrA dA envA [] s1 =
                        some (.Trapped codeA) := by
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTA, runTermStep]
                    rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                    exact ⟨M, .Trapped codeA, hRunM, rfl⟩
          | cons headA restA ihSeg =>
            rcases headA with ⟨instA, resTysA⟩
            intro kSeg hkSeg bTgt blkB psB remB srcAt nrA rBase nrB deadMask tgtAt
                  envA envB known knownMask remInl vis cnt inlOut visOut cntOut s1
                  hGetB hPsBLen hBlkBParams hSufB hFitA hFitB hSafeA hReachA hEnvInv hKnown hGo
            have hCallsSeg : calls_refine p q callees (kSeg + 1) :=
              calls_refine_anti (Nat.succ_le_succ hkSeg) hCallsK
            have hNpBEq : psB.length = npA + rBase := by rw [hPsBLen, hBlkBParams]
            -- Shared helper for `stepNormal`
            have handleStepNormal :
                ∀ (curInl : List InlineSite),
                  zipCallerSeg.stepNormal inlined fa fb fi w callees bSrc dKnown npA blkA.term
                    instA resTysA restA srcAt nrA rBase deadMask bTgt tgtAt
                    known knownMask blkB.term remB curInl vis cnt = some (inlOut, visOut, cntOut) →
                  subcallsInstsStep q (progReq q) (runCore q kSeg) (subcallsReqCore q (progReq q) kSeg)
                    fid fb bTgt blkB tgtAt psB.length nrB
                    (Radix.depthFor (psB.length + countBlockRes blkB.body)) envB remB s1 ∧
                  ∀ oB : Out (CoreD Wo X),
                    run_insts q (kSeg + 1) fid fb bTgt blkB tgtAt psB.length nrB
                      (Radix.depthFor (psB.length + countBlockRes blkB.body)) envB remB s1 = some oB →
                    ∃ (M : Nat) (oA : Out (CoreD Wo X)),
                      run_fun p M fid a0 s0 = some oA ∧
                      (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
              intro curInl hNorm
              unfold zipCallerSeg.stepNormal zipCallerSegStep at hNorm
              cases remB with
              | nil => nomatch hNorm
              | cons headB restB =>
                rcases headB with ⟨instB, resTysB⟩
                dsimp only at hNorm
                cases hSubTys : substTyList w.tyMap resTysA with
                | none => rw [hSubTys] at hNorm; simp at hNorm
                | some mappedTys =>
                  rw [hSubTys] at hNorm; dsimp only at hNorm
                  cases hTysDec : natListBeq mappedTys resTysB with
                  | false => simp [hTysDec] at hNorm
                  | true =>
                    simp only [hTysDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNorm
                    have hTysEq : mappedTys = resTysB := natList_eq_of_beq hTysDec
                    subst hTysEq
                    have hTysLenEq : mappedTys.length = resTysA.length := substTyList_length hSubTys
                    have hSufRestB : ∃ preB', blkB.body = preB' ++ restB := by
                      rcases hSufB with ⟨preB, hEq⟩
                      exact ⟨preB ++ [(instB, mappedTys)], by simp [hEq]⟩
                    dsimp [countBlockRes] at hFitA hFitB
                    cases instA with
                    | Op taggedA argsA =>
                      have ⟨taggedB, argsB, hIB⟩ : ∃ tb ab, instB = .Op tb ab := by
                        cases instB with
                        | Op tb ab => exact ⟨tb, ab, rfl⟩
                        | _ => nomatch hNorm
                      subst hIB
                      dsimp only at hNorm
                      rcases ite_some_eq hNorm with ⟨hOpHdr, hNorm⟩
                      simp only [Bool.and_eq_true] at hOpHdr
                      rcases hOpHdr with ⟨⟨hTagSub, hArgsChk⟩, hSiteOk⟩
                      rcases SafeAllFuel.step_op hSafeA with ⟨argVals, hEvA, hNotStuckA, hTrapSiteA, hNextSafeA⟩
                      have hEvA' : evalOpnds npA nrA envA argsA = some argVals := by
                        dsimp [npA]; rw [← hLenPsA]; exact hEvA
                      have hEvB : evalOpnds psB.length nrB envB argsB = some argVals := by
                        rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hArgsChk hEvA'
                      have hStepEq := checkTaggedSubst_step_eq X w.tyMap taggedA taggedB argVals s1 hTagSub
                      cases hStepA : coreStepOp X taggedA argVals s1 with
                      | Stuck => exact absurd hStepA hNotStuckA
                      | Exhausted => exact absurd hStepA (coreStepOp_ne_exhausted X taggedA argVals s1)
                      | Trap kind =>
                        have hStepB : coreStepOp X taggedB argVals s1 = .Trap kind := by
                          rw [hStepEq]; exact hStepA
                        rcases hTrapSiteA kind hStepA with ⟨sA, hFindA⟩
                        have hCanTrap : coreOpCanTrap taggedA.op = true := by
                          cases hC : coreOpCanTrap taggedA.op with
                          | true => rfl
                          | false => exact absurd hStepA (coreStepOp_no_trap_of_canTrap_false X taggedA argVals s1 hC kind)
                        simp only [hCanTrap, ↓reduceIte] at hSiteOk
                        rw [lookupSiteFast_eq_findSite hSrcIdx, lookupSiteFast_eq_findSite hTgtIdx] at hSiteOk
                        rw [hFindA] at hSiteOk
                        cases hFindB : findSite fb.sites { blk := bTgt, «at» := tgtAt } with
                        | none => rw [hFindB] at hSiteOk; nomatch hSiteOk
                        | some sB =>
                          rw [hFindB] at hSiteOk
                          simp only [Bool.and_eq_true, Nat.beq_eq] at hSiteOk
                          rcases hSiteOk with ⟨hsEq, _⟩; subst hsEq
                          refine ⟨by unfold subcallsInstsStep; dsimp only [CoreD]; rw [hEvB]; dsimp only; rw [hStepB]; trivial, ?_⟩
                          intro oB hRunB
                          rw [run_insts_cons_op, hEvB] at hRunB; dsimp only [CoreD] at hRunB
                          rw [hStepB] at hRunB; dsimp only at hRunB; rw [hFindB] at hRunB
                          injection hRunB with hOutEq; subst hOutEq
                          have hCurA : run_insts p 1 fid fa bSrc blkA srcAt ps.length nrA dA envA
                              ((.Op taggedA argsA, resTysA) :: restA) s1 =
                              some (.Trapped { kind := kind, «fun» := fid, site := sA }) := by
                            rw [run_insts_cons_op, hEvA]; dsimp only; rw [hStepA]; dsimp only; rw [hFindA]
                          rcases hReachA 1 _ hCurA with ⟨M, hRunM⟩
                          exact ⟨M, _, hRunM, rfl⟩
                      | Next resVals s2 =>
                        have hStepB : coreStepOp X taggedB argVals s1 = .Next resVals s2 := by
                          rw [hStepEq]; exact hStepA
                        have ⟨hBeqResA, hSafeAfterA⟩ := hNextSafeA resVals s2 hStepA
                        have hResLenA : resVals.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                        have hBeqResB : Nat.beq resVals.length mappedTys.length = true := by
                          rw [Nat.beq_eq, hTysLenEq]; exact hResLenA
                        have hReachAfterA := ReachesFrom.step_op hEvA hStepA hBeqResA hReachA
                        have hEnvInv' := callerSegEnvInv_bind (Wo := Wo) (X := X) resVals hEnvInv
                          (by dsimp [npA]; rw [← hLenPsA, hResLenA]; omega)
                          (by rw [← hNpBEq, hResLenA, ← hTysLenEq]; omega)
                        have hKnownNext :
                            let (k', m') :=
                              if Nat.beq resTysA.length 1 then
                                stepKnownOp dKnown npA nrA known knownMask taggedA argsA
                              else (known, knownMask)
                            KnownEnvSound dKnown (npA + (nrA + resVals.length)) k'
                              (bindResults (D := CoreD Wo X) dA (ps.length + nrA) resVals envA) m' := by
                          have hPsEqNp : ps.length = npA := hLenPsA
                          rw [hPsEqNp]
                          cases hOne : Nat.beq resTysA.length 1 with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            have hPowA : (npA + nrA) + resVals.length ≤ 16 ^ dA :=
                              Nat.le_trans (by dsimp [npA]; rw [← hLenPsA, hResLenA]; omega) hEnvInv.capA_p
                            exact knownEnvSound_bind (Wo := Wo) (X := X) hKnown hEnvInv.bdA hPowA
                          | true =>
                            simp only [↓reduceIte]
                            have hL1 : resVals.length = 1 := by
                              rw [hResLenA]; exact Nat.eq_of_beq_eq_true hOne
                            cases resVals with
                            | nil => nomatch hL1
                            | cons vOut tailR =>
                              cases tailR with
                              | cons _ _ => nomatch hL1
                              | nil =>
                                have hLtCap : npA + nrA < capA := by
                                  have h1 : resTysA.length = 1 := Nat.eq_of_beq_eq_true hOne
                                  dsimp [npA]; rw [← hLenPsA]; omega
                                have hPowA : npA + nrA < 16 ^ dA := Nat.lt_of_lt_of_le hLtCap hEnvInv.capA_p
                                have hPowK : npA + nrA < 16 ^ dKnown := by rw [hdKnownEq]; exact hPowA
                                exact stepKnownOp_sound (Wo := Wo) hKnown hEnvInv.bdA hPowK hPowA hEvA' hStepA
                        have hGo' :
                            zipCallerSeg.go inlined fa fb fi w callees bSrc dKnown npA blkA.term
                              restA (srcAt + 1) (nrA + resVals.length) rBase deadMask bTgt (tgtAt + 1)
                              (if Nat.beq resTysA.length 1 then stepKnownOp dKnown npA nrA known knownMask taggedA argsA else (known, knownMask)).1
                              (if Nat.beq resTysA.length 1 then stepKnownOp dKnown npA nrA known knownMask taggedA argsA else (known, knownMask)).2
                              blkB.term restB curInl vis cnt = some (inlOut, visOut, cntOut) := by
                          rw [hResLenA]; exact hNorm
                        have hEnvAIdx : bindResults (D := CoreD Wo X) dA (ps.length + nrA) resVals envA =
                            bindResults (D := CoreD Wo X) dA (npA + nrA) resVals envA := by
                          dsimp [npA]; rw [hLenPsA]
                        have hEnvBIdx : bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body))
                            (psB.length + nrB) resVals envB =
                            bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body))
                            ((npA + rBase) + nrB) resVals envB := by
                          rw [hNpBEq]
                        have ⟨hSubR, hRunR⟩ := ihSeg kSeg hkSeg bTgt blkB psB restB
                          (srcAt + 1) (nrA + resVals.length) rBase (nrB + resVals.length) deadMask (tgtAt + 1)
                          (bindResults (D := CoreD Wo X) dA (ps.length + nrA) resVals envA)
                          (bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) resVals envB)
                          _ _ curInl vis cnt inlOut visOut cntOut s2
                          hGetB hPsBLen hBlkBParams hSufRestB
                          (by rw [hResLenA]; omega)
                          (by rw [hResLenA, ← hTysLenEq]; omega)
                          hSafeAfterA hReachAfterA
                          (by rw [hEnvAIdx, hEnvBIdx]; exact hEnvInv')
                          hKnownNext hGo'
                        refine ⟨by unfold subcallsInstsStep; dsimp only [CoreD]; rw [hEvB]; dsimp only; rw [hStepB]; dsimp only; rw [hBeqResB]; exact hSubR, ?_⟩
                        intro oB hRunB
                        rw [run_insts_cons_op, hEvB] at hRunB; dsimp only [CoreD] at hRunB
                        rw [hStepB] at hRunB; dsimp only at hRunB; rw [hBeqResB] at hRunB; dsimp only at hRunB
                        exact hRunR oB hRunB
                    | Call calleeA argsA =>
                      cases calleeA with
                      | Direct gA =>
                        have ⟨gB, argsB, hIB⟩ : ∃ gb ab, instB = .Call (.Direct gb) ab := by
                          cases instB with
                          | Call cb ab =>
                            cases cb with
                            | Direct gb => exact ⟨gb, ab, rfl⟩
                            | _ => nomatch hNorm
                          | _ => nomatch hNorm
                        subst hIB
                        dsimp only at hNorm
                        rcases ite_some_eq hNorm with ⟨hCallHdr, hNorm1⟩
                        simp only [Bool.and_eq_true] at hCallHdr
                        rcases hCallHdr with ⟨⟨hGEq, hGiChk⟩, hArgsChk⟩
                        have hgEq := FunId.eq_of_beq hGEq; subst hgEq
                        cases hGi : callees.get gA with
                        | none => rw [hGi] at hGiChk; nomatch hGiChk
                        | some gi =>
                          rcases SafeAllFuel.step_call_direct hSafeA with ⟨argVals, hEvA, hSafeG, hAfterCallA⟩
                          have hEvA' : evalOpnds npA nrA envA argsA = some argVals := by
                            dsimp [npA]; rw [← hLenPsA]; exact hEvA
                          have hEvB : evalOpnds psB.length nrB envB argsB = some argVals := by
                            rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hArgsChk hEvA'
                          rcases core_subcall_bridge hCallsSeg hGi hSafeG with ⟨hReqQG, hSubQG, hOutQG⟩
                          have afterRet :
                              ∀ (resVals : List (CoreD Wo X).Val) (s2 : CoreTrace),
                                run_fun q kSeg gA argVals s1 = some (.Ret resVals s2) →
                                Nat.beq resVals.length mappedTys.length = true ∧
                                subcallsInstsStep q (progReq q) (runCore q kSeg) (subcallsReqCore q (progReq q) kSeg)
                                  fid fb bTgt blkB (tgtAt + 1) psB.length (nrB + resVals.length)
                                  (Radix.depthFor (psB.length + countBlockRes blkB.body))
                                  (bindResults (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) resVals envB) restB s2 ∧
                                ∀ oB,
                                  run_insts q (kSeg + 1) fid fb bTgt blkB (tgtAt + 1) psB.length (nrB + resVals.length)
                                    (Radix.depthFor (psB.length + countBlockRes blkB.body))
                                    (bindResults (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) resVals envB) restB s2 = some oB →
                                  ∃ M oA, run_fun p M fid a0 s0 = some oA ∧
                                    (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
                            intro resVals s2 hRunQG
                            rcases hOutQG (.Ret resVals s2) hRunQG with ⟨mG, hRunPG⟩
                            have ⟨hBeqResA, hSafeAfterA⟩ := hAfterCallA mG resVals s2 hRunPG
                            have hResLenA : resVals.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                            have hBeqResB : Nat.beq resVals.length mappedTys.length = true := by
                              rw [Nat.beq_eq, hTysLenEq]; exact hResLenA
                            have hReachAfterA := ReachesFrom.step_call_direct hEvA hRunPG hBeqResA hReachA
                            have hEnvInv' := callerSegEnvInv_bind (Wo := Wo) (X := X) resVals hEnvInv
                              (by dsimp [npA]; rw [← hLenPsA, hResLenA]; omega)
                              (by rw [← hNpBEq, hResLenA, ← hTysLenEq]; omega)
                            have hPowA : (npA + nrA) + resVals.length ≤ 16 ^ dA :=
                              Nat.le_trans (by dsimp [npA]; rw [← hLenPsA, hResLenA]; omega) hEnvInv.capA_p
                            have hKnown' := knownEnvSound_bind (Wo := Wo) (X := X) hKnown hEnvInv.bdA hPowA
                            have hGo' : zipCallerSeg.go inlined fa fb fi w callees bSrc dKnown npA blkA.term
                                restA (srcAt + 1) (nrA + resVals.length) rBase deadMask bTgt (tgtAt + 1)
                                known knownMask blkB.term restB curInl vis cnt = some (inlOut, visOut, cntOut) := by
                              rw [hResLenA]; exact hNorm1
                            have hEnvAIdx : bindResults (D := CoreD Wo X) dA (ps.length + nrA) resVals envA =
                                bindResults (D := CoreD Wo X) dA (npA + nrA) resVals envA := by dsimp [npA]; rw [hLenPsA]
                            have hEnvBIdx : bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body))
                                (psB.length + nrB) resVals envB =
                                bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body))
                                ((npA + rBase) + nrB) resVals envB := by rw [hNpBEq]
                            have ⟨hSubR, hRunR⟩ := ihSeg kSeg hkSeg bTgt blkB psB restB
                              (srcAt + 1) (nrA + resVals.length) rBase (nrB + resVals.length) deadMask (tgtAt + 1)
                              (bindResults (D := CoreD Wo X) dA (ps.length + nrA) resVals envA)
                              (bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) resVals envB)
                              known knownMask curInl vis cnt inlOut visOut cntOut s2
                              hGetB hPsBLen hBlkBParams hSufRestB
                              (by rw [hResLenA]; omega)
                              (by rw [hResLenA, ← hTysLenEq]; omega)
                              hSafeAfterA hReachAfterA
                              (by rw [hEnvAIdx, hEnvBIdx]; exact hEnvInv')
                              (by rw [hEnvAIdx]; exact hKnown') hGo'
                            exact ⟨hBeqResB, hSubR, hRunR⟩
                          refine ⟨?_, ?_⟩
                          · simp only [subcallsInstsStep, hEvB]
                            refine ⟨hReqQG, hSubQG, ?_⟩
                            cases hCallQ : runCore q kSeg (.fun_ gA argVals s1) with
                            | none => trivial
                            | some cOut =>
                              cases cOut with
                              | Ret resVals s2 =>
                                have ⟨hBeqB, hSubR, _⟩ := afterRet resVals s2 hCallQ
                                dsimp only; rw [hBeqB]; exact hSubR
                              | _ => trivial
                          · intro oB hRunB
                            rw [run_insts_cons_call_direct, hEvB] at hRunB; dsimp only at hRunB
                            cases hCallQ : run_fun q kSeg gA argVals s1 with
                            | none => rw [hCallQ] at hRunB; nomatch hRunB
                            | some cOut =>
                              rw [hCallQ] at hRunB
                              cases cOut with
                              | Ret resVals s2 =>
                                have ⟨hBeqB, _, hRunR⟩ := afterRet resVals s2 hCallQ
                                dsimp only at hRunB; rw [hBeqB] at hRunB
                                exact hRunR oB hRunB
                              | Trapped code =>
                                injection hRunB with hOutEq; subst hOutEq
                                rcases hOutQG (.Trapped code) hCallQ with ⟨mG, hRunPG⟩
                                have hCurA : run_insts p (mG + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA
                                    ((.Call (.Direct gA) argsA, resTysA) :: restA) s1 = some (.Trapped code) := by
                                  rw [run_insts_cons_call_direct, hEvA]; dsimp only; rw [hRunPG]
                                rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                                exact ⟨M, .Trapped code, hRunM, rfl⟩
                              | Exhausted =>
                                rcases hOutQG .Exhausted hCallQ with ⟨mG, hRunPG⟩
                                exact absurd hRunPG (runCore_core_ne_exhausted p mG _)
                              | Stuck =>
                                rcases hOutQG .Stuck hCallQ with ⟨mG, hRunPG⟩
                                exact False.elim (safe_req_not_stuck hSafeG mG hRunPG)
                      | Extern eA =>
                        have ⟨eB, argsB, hIB⟩ : ∃ eb ab, instB = .Call (.Extern eb) ab := by
                          cases instB with
                          | Call cb ab =>
                            cases cb with
                            | Extern eb => exact ⟨eb, ab, rfl⟩
                            | _ => nomatch hNorm
                          | _ => nomatch hNorm
                        subst hIB
                        dsimp only at hNorm
                        rcases ite_some_eq hNorm with ⟨hExtHdr, hNorm1⟩
                        simp only [Bool.and_eq_true] at hExtHdr
                        rcases hExtHdr with ⟨⟨hEEq, _⟩, hArgsChk⟩
                        have heEq := ExternId.eq_of_beq hEEq; subst heEq
                        have hSafe0 := hSafeA 0
                        simp only [safeReqCore_succ, safeStep, safeInstsStep] at hSafe0
                        cases hEvA : evalOpnds (D := CoreD Wo X) ps.length nrA envA argsA with
                        | none => rw [hEvA] at hSafe0; exact False.elim hSafe0
                        | some argVals =>
                          rw [hEvA] at hSafe0
                          cases hExtP : p.externs.get eA with
                          | none => rw [hExtP] at hSafe0; exact False.elim hSafe0
                          | some sig =>
                            rw [hExtP] at hSafe0
                            have hExtQ : q.externs.get eA = some sig := by rw [← hExtEq]; exact hExtP
                            have hArOk : Nat.beq argVals.length sig.arity = true := hSafe0.1
                            let ans := Wo.answer s1 eA argVals
                            let ev : TraceEvent := { ext := eA, args := Vals.ofList argVals, answer := Vals.ofList ans }
                            have hStepExt : (CoreD Wo X).extCall eA argVals s1 = .Next ans (s1 ++ [ev]) := rfl
                            have hBeqResA : Nat.beq ans.length resTysA.length = true := hSafe0.2.1
                            have hResLenA : ans.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                            have hBeqResB : Nat.beq ans.length mappedTys.length = true := by
                              rw [Nat.beq_eq, hTysLenEq]; exact hResLenA
                            have hEvA' : evalOpnds npA nrA envA argsA = some argVals := by
                              dsimp [npA]; rw [← hLenPsA]; exact hEvA
                            have hEvB : evalOpnds psB.length nrB envB argsB = some argVals := by
                              rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hArgsChk hEvA'
                            have hSafeAfterA : SafeAllFuel p (.insts fid fa bSrc blkA (srcAt + 1)
                                ps.length (nrA + ans.length) dA
                                (bindResults dA (ps.length + nrA) ans envA) restA (s1 ++ [ev])) := by
                              intro m; have hm := hSafeA m
                              simp only [safeReqCore_succ, safeStep, safeInstsStep, hEvA, hExtP, hArOk] at hm
                              exact hm.2.2
                            have hReachAfterA := ReachesFrom.step_call_extern hEvA hExtP hArOk hStepExt hBeqResA hReachA
                            have hEnvInv' := callerSegEnvInv_bind (Wo := Wo) (X := X) ans hEnvInv
                              (by dsimp [npA]; rw [← hLenPsA, hResLenA]; omega)
                              (by rw [← hNpBEq, hResLenA, ← hTysLenEq]; omega)
                            have hPowA : (npA + nrA) + ans.length ≤ 16 ^ dA :=
                              Nat.le_trans (by dsimp [npA]; rw [← hLenPsA, hResLenA]; omega) hEnvInv.capA_p
                            have hKnown' := knownEnvSound_bind (Wo := Wo) (X := X) hKnown hEnvInv.bdA hPowA
                            have hGo' : zipCallerSeg.go inlined fa fb fi w callees bSrc dKnown npA blkA.term
                                restA (srcAt + 1) (nrA + ans.length) rBase deadMask bTgt (tgtAt + 1)
                                known knownMask blkB.term restB curInl vis cnt = some (inlOut, visOut, cntOut) := by
                              rw [hResLenA]; exact hNorm1
                            have hEnvAIdx : bindResults (D := CoreD Wo X) dA (ps.length + nrA) ans envA =
                                bindResults (D := CoreD Wo X) dA (npA + nrA) ans envA := by dsimp [npA]; rw [hLenPsA]
                            have hEnvBIdx : bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body))
                                (psB.length + nrB) ans envB =
                                bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body))
                                ((npA + rBase) + nrB) ans envB := by rw [hNpBEq]
                            have ⟨hSubR, hRunR⟩ := ihSeg kSeg hkSeg bTgt blkB psB restB
                              (srcAt + 1) (nrA + ans.length) rBase (nrB + ans.length) deadMask (tgtAt + 1)
                              (bindResults (D := CoreD Wo X) dA (ps.length + nrA) ans envA)
                              (bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) ans envB)
                              known knownMask curInl vis cnt inlOut visOut cntOut (s1 ++ [ev])
                              hGetB hPsBLen hBlkBParams hSufRestB
                              (by rw [hResLenA]; omega)
                              (by rw [hResLenA, ← hTysLenEq]; omega)
                              hSafeAfterA hReachAfterA
                              (by rw [hEnvAIdx, hEnvBIdx]; exact hEnvInv')
                              (by rw [hEnvAIdx]; exact hKnown') hGo'
                            refine ⟨?_, ?_⟩
                            · unfold subcallsInstsStep; dsimp only; rw [hEvB]; dsimp only
                              rw [hExtQ]; dsimp only; rw [hArOk]; dsimp only [CoreD]
                              dsimp only [ans, ev] at hBeqResB hSubR
                              rw [hBeqResB]; exact hSubR
                            · intro oB hRunB
                              rw [run_insts_cons_call_extern, hEvB] at hRunB; dsimp only at hRunB
                              rw [hExtQ] at hRunB; dsimp only at hRunB
                              rw [hArOk] at hRunB; dsimp only [CoreD] at hRunB
                              dsimp only [ans, ev] at hBeqResB hRunR
                              rw [hBeqResB] at hRunB; dsimp only at hRunB
                              exact hRunR oB hRunB
                    | CallInd fnA argsA =>
                      cases instB with
                      | Op _ _ => nomatch hNorm
                      | Call calleeB argsB =>
                        have ⟨gB, hCB⟩ : ∃ gb, calleeB = .Direct gb := by
                          cases calleeB with
                          | Direct gb => exact ⟨gb, rfl⟩
                          | Extern _ => nomatch hNorm
                        subst hCB
                        dsimp only at hNorm
                        rcases ite_some_eq hNorm with ⟨hSpecHdr, hNorm1⟩
                        simp only [Bool.and_eq_true] at hSpecHdr
                        rcases hSpecHdr with ⟨hSpecOk, hArgsChk⟩
                        cases hDS : w.dictSpecs.getNat (packPt { blk := bSrc, «at» := srcAt }) with
                        | none => rw [hDS] at hSpecOk; nomatch hSpecOk
                        | some specFid =>
                        cases hKFn : evalKnownOpnd npA nrA known fnA with
                        | none => rw [hDS, hKFn] at hSpecOk; nomatch hSpecOk
                        | some kv =>
                        cases hGi : callees.get gB with
                        | none => rw [hDS, hKFn, hGi] at hSpecOk; cases kv <;> nomatch hSpecOk
                        | some gi =>
                        rw [hDS, hKFn, hGi] at hSpecOk
                        have ⟨knownFid, hKv⟩ : ∃ kf, kv = .Fn kf := by
                          cases kv with
                          | Fn kf => exact ⟨kf, rfl⟩
                          | _ => nomatch hSpecOk
                        subst hKv
                        dsimp only at hSpecOk
                        simp only [Bool.and_eq_true] at hSpecOk
                        have hkFidEq := FunId.eq_of_beq hSpecOk.1.1.2
                        subst hkFidEq
                        have hEvFnA_np : evalOpnd npA nrA envA fnA = some (.Fn knownFid) :=
                          evalKnownOpnd_sound hKnown fnA hKFn
                        have hEvFnA : evalOpnd ps.length nrA envA fnA = some (.Fn knownFid) := by
                          rw [hLenPsA]; exact hEvFnA_np
                        rcases SafeAllFuel.step_call_ind hSafeA with
                          ⟨fnVal', argVals, gA, hEvFnA', hEvArgsA, hFnTgtA, hSafeG, hAfterCallA⟩
                        rw [hEvFnA] at hEvFnA'; injection hEvFnA' with hEqFn; subst hEqFn
                        injection hFnTgtA with hEqGA; subst hEqGA
                        have hEvArgsA' : evalOpnds npA nrA envA argsA = some argVals := by
                          dsimp [npA]; rw [← hLenPsA]; exact hEvArgsA
                        have hEvArgsB : evalOpnds psB.length nrB envB argsB = some argVals := by
                          rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hArgsChk hEvArgsA'
                        rcases core_subcall_bridge hCallsSeg hGi hSafeG with ⟨hReqQG, hSubQG, hOutQG⟩
                        have afterRet :
                            ∀ (resVals : List (CoreD Wo X).Val) (s2 : CoreTrace),
                              run_fun q kSeg knownFid argVals s1 = some (.Ret resVals s2) →
                              Nat.beq resVals.length mappedTys.length = true ∧
                              subcallsInstsStep q (progReq q) (runCore q kSeg) (subcallsReqCore q (progReq q) kSeg)
                                fid fb bTgt blkB (tgtAt + 1) psB.length (nrB + resVals.length)
                                (Radix.depthFor (psB.length + countBlockRes blkB.body))
                                (bindResults (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) resVals envB) restB s2 ∧
                              ∀ oB,
                                run_insts q (kSeg + 1) fid fb bTgt blkB (tgtAt + 1) psB.length (nrB + resVals.length)
                                  (Radix.depthFor (psB.length + countBlockRes blkB.body))
                                  (bindResults (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) resVals envB) restB s2 = some oB →
                                ∃ M oA, run_fun p M fid a0 s0 = some oA ∧
                                  (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
                          intro resVals s2 hRunQG
                          rcases hOutQG (.Ret resVals s2) hRunQG with ⟨mG, hRunPG⟩
                          have ⟨hBeqResA, hSafeAfterA⟩ := hAfterCallA mG resVals s2 hRunPG
                          have hResLenA : resVals.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                          have hBeqResB : Nat.beq resVals.length mappedTys.length = true := by
                            rw [Nat.beq_eq, hTysLenEq]; exact hResLenA
                          have hReachAfterA := ReachesFrom.step_call_ind hEvFnA hEvArgsA rfl hRunPG hBeqResA hReachA
                          have hEnvInv' := callerSegEnvInv_bind (Wo := Wo) (X := X) resVals hEnvInv
                            (by dsimp [npA]; rw [← hLenPsA, hResLenA]; omega)
                            (by rw [← hNpBEq, hResLenA, ← hTysLenEq]; omega)
                          have hPowA : (npA + nrA) + resVals.length ≤ 16 ^ dA :=
                            Nat.le_trans (by dsimp [npA]; rw [← hLenPsA, hResLenA]; omega) hEnvInv.capA_p
                          have hKnown' := knownEnvSound_bind (Wo := Wo) (X := X) hKnown hEnvInv.bdA hPowA
                          have hGo' : zipCallerSeg.go inlined fa fb fi w callees bSrc dKnown npA blkA.term
                              restA (srcAt + 1) (nrA + resVals.length) rBase deadMask bTgt (tgtAt + 1)
                              known knownMask blkB.term restB curInl vis cnt = some (inlOut, visOut, cntOut) := by
                            rw [hResLenA]; exact hNorm1
                          have hEnvAIdx : bindResults (D := CoreD Wo X) dA (ps.length + nrA) resVals envA =
                              bindResults (D := CoreD Wo X) dA (npA + nrA) resVals envA := by dsimp [npA]; rw [hLenPsA]
                          have hEnvBIdx : bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body))
                              (psB.length + nrB) resVals envB =
                              bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body))
                              ((npA + rBase) + nrB) resVals envB := by rw [hNpBEq]
                          have ⟨hSubR, hRunR⟩ := ihSeg kSeg hkSeg bTgt blkB psB restB
                            (srcAt + 1) (nrA + resVals.length) rBase (nrB + resVals.length) deadMask (tgtAt + 1)
                            (bindResults (D := CoreD Wo X) dA (ps.length + nrA) resVals envA)
                            (bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) resVals envB)
                            known knownMask curInl vis cnt inlOut visOut cntOut s2
                            hGetB hPsBLen hBlkBParams hSufRestB
                            (by rw [hResLenA]; omega)
                            (by rw [hResLenA, ← hTysLenEq]; omega)
                            hSafeAfterA hReachAfterA
                            (by rw [hEnvAIdx, hEnvBIdx]; exact hEnvInv')
                            (by rw [hEnvAIdx]; exact hKnown') hGo'
                          exact ⟨hBeqResB, hSubR, hRunR⟩
                        refine ⟨?_, ?_⟩
                        · simp only [subcallsInstsStep, hEvArgsB]
                          refine ⟨hReqQG, hSubQG, ?_⟩
                          cases hCallQ : runCore q kSeg (.fun_ knownFid argVals s1) with
                          | none => trivial
                          | some cOut =>
                            cases cOut with
                            | Ret resVals s2 =>
                              have ⟨hBeqB, hSubR, _⟩ := afterRet resVals s2 hCallQ
                              dsimp only; rw [hBeqB]; exact hSubR
                            | _ => trivial
                        · intro oB hRunB
                          rw [run_insts_cons_call_direct, hEvArgsB] at hRunB; dsimp only at hRunB
                          cases hCallQ : run_fun q kSeg knownFid argVals s1 with
                          | none => rw [hCallQ] at hRunB; nomatch hRunB
                          | some cOut =>
                            rw [hCallQ] at hRunB
                            cases cOut with
                            | Ret resVals s2 =>
                              have ⟨hBeqB, _, hRunR⟩ := afterRet resVals s2 hCallQ
                              dsimp only at hRunB; rw [hBeqB] at hRunB
                              exact hRunR oB hRunB
                            | Trapped code =>
                              injection hRunB with hOutEq; subst hOutEq
                              rcases hOutQG (.Trapped code) hCallQ with ⟨mG, hRunPG⟩
                              have hCurA : run_insts p (mG + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA
                                  ((.CallInd fnA argsA, resTysA) :: restA) s1 = some (.Trapped code) := by
                                rw [run_insts_cons_call_ind, hEvFnA, hEvArgsA]; dsimp only [CoreD]; rw [hRunPG]
                              rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                              exact ⟨M, .Trapped code, hRunM, rfl⟩
                            | Exhausted =>
                              rcases hOutQG .Exhausted hCallQ with ⟨mG, hRunPG⟩
                              exact absurd hRunPG (runCore_core_ne_exhausted p mG _)
                            | Stuck =>
                              rcases hOutQG .Stuck hCallQ with ⟨mG, hRunPG⟩
                              exact False.elim (safe_req_not_stuck hSafeG mG hRunPG)
                      | CallInd fnB argsB =>
                        dsimp only at hNorm
                        rcases ite_some_eq hNorm with ⟨hIndHdr, hNorm1⟩
                        simp only [Bool.and_eq_true] at hIndHdr
                        rcases hIndHdr with ⟨⟨_, hFnChk⟩, hArgsChk⟩
                        have hHasInd : funHasCallInd fb = true :=
                          fb_block_has_callInd hGetB hSufB rfl
                        rcases SafeAllFuel.step_call_ind hSafeA with
                          ⟨fnVal, argVals, gA, hEvFnA, hEvArgsA, hFnTgt, hSafeG, hAfterCallA⟩
                        have ⟨gA0, hFnVal⟩ : ∃ g0, fnVal = .Fn g0 := by
                          cases fnVal with
                          | Fn g0 => exact ⟨g0, rfl⟩
                          | _ => nomatch hFnTgt
                        subst hFnVal
                        injection hFnTgt with hEqGA; subst hEqGA
                        rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p gA0 argVals s1).mp hSafeG) with
                          ⟨ga, hGetGa, _, _, _⟩
                        rcases hIndCov hHasInd gA0 ga hGetGa with ⟨gi, hGi⟩
                        have hEvFnA' : evalOpnd (D := CoreD Wo X) npA nrA envA fnA = some (.Fn gA0) := by
                          dsimp [npA]; rw [← hLenPsA]; exact hEvFnA
                        have hEvArgsA' : evalOpnds (D := CoreD Wo X) npA nrA envA argsA = some argVals := by
                          dsimp [npA]; rw [← hLenPsA]; exact hEvArgsA
                        have hEvFnB : evalOpnd (D := CoreD Wo X) psB.length nrB envB fnB = some (.Fn gA0) := by
                          rw [hNpBEq]; exact checkSegOpnd_eval hEnvInv hFnChk hEvFnA'
                        have hEvArgsB : evalOpnds (D := CoreD Wo X) psB.length nrB envB argsB = some argVals := by
                          rw [hNpBEq]; exact checkSegOpnds_eval hEnvInv hArgsChk hEvArgsA'
                        rcases core_subcall_bridge hCallsSeg hGi hSafeG with ⟨hReqQG, hSubQG, hOutQG⟩
                        have afterRet :
                            ∀ (resVals : List (CoreD Wo X).Val) (s2 : CoreTrace),
                              run_fun q kSeg gA0 argVals s1 = some (.Ret resVals s2) →
                              Nat.beq resVals.length mappedTys.length = true ∧
                              subcallsInstsStep q (progReq q) (runCore q kSeg) (subcallsReqCore q (progReq q) kSeg)
                                fid fb bTgt blkB (tgtAt + 1) psB.length (nrB + resVals.length)
                                (Radix.depthFor (psB.length + countBlockRes blkB.body))
                                (bindResults (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) resVals envB) restB s2 ∧
                              ∀ oB,
                                run_insts q (kSeg + 1) fid fb bTgt blkB (tgtAt + 1) psB.length (nrB + resVals.length)
                                  (Radix.depthFor (psB.length + countBlockRes blkB.body))
                                  (bindResults (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) resVals envB) restB s2 = some oB →
                                ∃ M oA, run_fun p M fid a0 s0 = some oA ∧
                                  (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
                          intro resVals s2 hRunQG
                          rcases hOutQG (.Ret resVals s2) hRunQG with ⟨mG, hRunPG⟩
                          have ⟨hBeqResA, hSafeAfterA⟩ := hAfterCallA mG resVals s2 hRunPG
                          have hResLenA : resVals.length = resTysA.length := Nat.eq_of_beq_eq_true hBeqResA
                          have hBeqResB : Nat.beq resVals.length mappedTys.length = true := by
                            rw [Nat.beq_eq, hTysLenEq]; exact hResLenA
                          have hReachAfterA := ReachesFrom.step_call_ind hEvFnA hEvArgsA rfl hRunPG hBeqResA hReachA
                          have hEnvInv' := callerSegEnvInv_bind (Wo := Wo) (X := X) resVals hEnvInv
                            (by dsimp [npA]; rw [← hLenPsA, hResLenA]; omega)
                            (by rw [← hNpBEq, hResLenA, ← hTysLenEq]; omega)
                          have hPowA : (npA + nrA) + resVals.length ≤ 16 ^ dA :=
                            Nat.le_trans (by dsimp [npA]; rw [← hLenPsA, hResLenA]; omega) hEnvInv.capA_p
                          have hKnown' := knownEnvSound_bind (Wo := Wo) (X := X) hKnown hEnvInv.bdA hPowA
                          have hGo' : zipCallerSeg.go inlined fa fb fi w callees bSrc dKnown npA blkA.term
                              restA (srcAt + 1) (nrA + resVals.length) rBase deadMask bTgt (tgtAt + 1)
                              known knownMask blkB.term restB curInl vis cnt = some (inlOut, visOut, cntOut) := by
                            rw [hResLenA]; exact hNorm1
                          have hEnvAIdx : bindResults (D := CoreD Wo X) dA (ps.length + nrA) resVals envA =
                              bindResults (D := CoreD Wo X) dA (npA + nrA) resVals envA := by dsimp [npA]; rw [hLenPsA]
                          have hEnvBIdx : bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body))
                              (psB.length + nrB) resVals envB =
                              bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body))
                              ((npA + rBase) + nrB) resVals envB := by rw [hNpBEq]
                          have ⟨hSubR, hRunR⟩ := ihSeg kSeg hkSeg bTgt blkB psB restB
                            (srcAt + 1) (nrA + resVals.length) rBase (nrB + resVals.length) deadMask (tgtAt + 1)
                            (bindResults (D := CoreD Wo X) dA (ps.length + nrA) resVals envA)
                            (bindResults (D := CoreD Wo X) (Radix.depthFor (psB.length + countBlockRes blkB.body)) (psB.length + nrB) resVals envB)
                            known knownMask curInl vis cnt inlOut visOut cntOut s2
                            hGetB hPsBLen hBlkBParams hSufRestB
                            (by rw [hResLenA]; omega)
                            (by rw [hResLenA, ← hTysLenEq]; omega)
                            hSafeAfterA hReachAfterA
                            (by rw [hEnvAIdx, hEnvBIdx]; exact hEnvInv')
                            (by rw [hEnvAIdx]; exact hKnown') hGo'
                          exact ⟨hBeqResB, hSubR, hRunR⟩
                        refine ⟨?_, ?_⟩
                        · simp only [subcallsInstsStep, hEvFnB, hEvArgsB]
                          refine ⟨hReqQG, hSubQG, ?_⟩
                          cases hCallQ : runCore q kSeg (.fun_ gA0 argVals s1) with
                          | none => trivial
                          | some cOut =>
                            cases cOut with
                            | Ret resVals s2 =>
                              have ⟨hBeqB, hSubR, _⟩ := afterRet resVals s2 hCallQ
                              dsimp only; rw [hBeqB]; exact hSubR
                            | _ => trivial
                        · intro oB hRunB
                          rw [run_insts_cons_call_ind, hEvFnB, hEvArgsB] at hRunB
                          dsimp only [CoreD] at hRunB
                          cases hCallQ : run_fun q kSeg gA0 argVals s1 with
                          | none => rw [hCallQ] at hRunB; nomatch hRunB
                          | some cOut =>
                            rw [hCallQ] at hRunB
                            cases cOut with
                            | Ret resVals s2 =>
                              have ⟨hBeqB, _, hRunR⟩ := afterRet resVals s2 hCallQ
                              dsimp only at hRunB; rw [hBeqB] at hRunB
                              exact hRunR oB hRunB
                            | Trapped code =>
                              injection hRunB with hOutEq; subst hOutEq
                              rcases hOutQG (.Trapped code) hCallQ with ⟨mG, hRunPG⟩
                              have hCurA : run_insts p (mG + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA
                                  ((.CallInd fnA argsA, resTysA) :: restA) s1 = some (.Trapped code) := by
                                rw [run_insts_cons_call_ind, hEvFnA, hEvArgsA]; dsimp only [CoreD]; rw [hRunPG]
                              rcases hReachA (mG + 1) _ hCurA with ⟨M, hRunM⟩
                              exact ⟨M, .Trapped code, hRunM, rfl⟩
                            | Exhausted =>
                              rcases hOutQG .Exhausted hCallQ with ⟨mG, hRunPG⟩
                              exact absurd hRunPG (runCore_core_ne_exhausted p mG _)
                            | Stuck =>
                              rcases hOutQG .Stuck hCallQ with ⟨mG, hRunPG⟩
                              exact False.elim (safe_req_not_stuck hSafeG mG hRunPG)
            -- Dispatch `zipCallerSeg.go` between inlined call and `stepNormal`:
            unfold zipCallerSeg.go at hGo; dsimp only at hGo
            cases remInl with
            | nil => exact handleStepNormal [] hGo
            | cons site tailInl =>
              dsimp only at hGo
              cases hMatchSite : (Nat.beq site.srcBlk bSrc && Nat.beq site.srcAt srcAt) with
              | false =>
                simp only [hMatchSite, Bool.false_eq_true, ↓reduceIte] at hGo
                exact handleStepNormal (site :: tailInl) hGo
              | true =>
                simp only [hMatchSite, ↓reduceIte] at hGo
                unfold zipCallerSegInline at hGo
                -- Inlined direct call!
                cases instA with
                | Op _ _ | CallInd _ _ => nomatch hGo
                | Call calleeA callArgsA =>
                  cases calleeA with
                  | Extern _ => nomatch hGo
                  | Direct cid =>
                    cases remB with
                    | cons _ _ => nomatch hGo
                    | nil =>
                      cases hTB : blkB.term with
                      | Branch _ _ _ | Switch _ _ _ | TailCall _ _ | Return _ | Trap _ =>
                        rw [hTB] at hGo; nomatch hGo
                      | Jump jmpEdge =>
                        rw [hTB] at hGo; dsimp only at hGo
                        rcases ite_some_eq hGo with ⟨hInlGuards, hGo1⟩
                        simp only [Bool.and_eq_true, Nat.beq_eq] at hInlGuards
                        rcases hInlGuards with ⟨⟨⟨⟨hCidEq, hValOffEq⟩, hDeadSub⟩, hKnownDisj⟩, _⟩
                        have hCid := FunId.eq_of_beq hCidEq; subst hCid
                        cases hChkInl : checkInlinedCallee inlined fa fb w callees site
                            callArgsA.length resTysA.length vis cnt with
                        | none => simp [hChkInl] at hGo1
                        | some inlTriple =>
                        cases hGetContB : fb.blocks.getNat site.contBlk with
                        | none => simp [hChkInl, hGetContB] at hGo1
                        | some contBlkB =>
                        cases hStripCall : stripCallerPassthrough (npA + rBase) (npA + nrA) site.deadMask (npA + nrA) jmpEdge.args with
                        | none => simp [hChkInl, hGetContB, hStripCall] at hGo1
                        | some remJmpArgsB =>
                        rw [hChkInl, hGetContB, hStripCall] at hGo1
                        rcases inlTriple with ⟨fc, cPtSite, vis1, cnt1⟩
                        dsimp only at hGo1
                        rcases ite_some_eq hGo1 with ⟨hJmpGuards, hGo2⟩
                        simp only [Bool.and_eq_true, Nat.beq_eq] at hJmpGuards
                        rcases hJmpGuards with ⟨⟨⟨_, hJmpTo⟩, hContParamsLen⟩, hCallArgsChk⟩
                        -- Unpack `checkInlinedCallee`
                        unfold checkInlinedCallee at hChkInl
                        cases hInlGet : inlined.get site.calleeId with
                        | none => rw [hInlGet] at hChkInl; nomatch hChkInl
                        | some fc' =>
                        cases hCPtGet : w.calleePtSites.get site.calleeId with
                        | none => rw [hInlGet, hCPtGet] at hChkInl; nomatch hChkInl
                        | some cPtSite' =>
                          rw [hInlGet, hCPtGet] at hChkInl; dsimp only at hChkInl
                          rcases ite_some_eq hChkInl with ⟨_hFcHdr, hChkInl⟩
                          cases hMarkFc : markAndCheckCalleeTree fa fc' fb w callees cPtSite' site resTysA.length fc'.blocks vis cnt with
                          | none => rw [hMarkFc] at hChkInl; nomatch hChkInl
                          | some markPair =>
                            rw [hMarkFc] at hChkInl; injection hChkInl with hEqT
                            rcases markPair with ⟨vis1', cnt1'⟩
                            dsimp only at hEqT
                            injection hEqT with hFcEq hRestT
                            injection hRestT with hCPtEq hPairEq
                            injection hPairEq with hVisEq hCntEq
                            subst fc' cPtSite' vis1' cnt1'
                            have hGetFcP : p.funs.get site.calleeId = some fc := hInlSub site.calleeId fc hInlGet
                            have hCalleeIdx := hInlIdx site.calleeId fc cPtSite hInlGet hCPtGet
                            have hCalleeBlocksOk : ∀ cbId cBlk, fc.blocks.getNat cbId = some cBlk →
                                checkInlinedCalleeBlock fa fc fb w callees cPtSite site resTysA.length cbId cBlk = true :=
                              fun _ _ hG => markAndCheckCalleeTree_of_getNat hMarkFc hG
                            -- Step caller `Call (.Direct site.calleeId) callArgsA` in `p`
                            rcases SafeAllFuel.step_call_direct hSafeA with
                              ⟨callArgVals, hEvArgsA, hSafeCall, hAfterCallA⟩
                            have hEvArgsA' : evalOpnds npA nrA envA callArgsA = some callArgVals := by
                              dsimp [npA]; rw [← hLenPsA]; exact hEvArgsA
                            have hEvRemJmpB := checkSegOpnds_eval hEnvInv hCallArgsChk hEvArgsA'
                            rcases stripCallerPassthrough_eval site.deadMask hEnvInv hDeadSub (npA + nrA)
                                (Nat.le_refl _) hStripCall hEvRemJmpB with
                              ⟨passVals, hPassLen0, hEvJmpAll0, hPassAgree0⟩
                            have hEvJmpAll : evalOpnds (D := CoreD Wo X) psB.length nrB envB jmpEdge.args =
                                some (passVals ++ callArgVals) := by
                              rw [hNpBEq]; exact hEvJmpAll0
                            have hPassLen : passVals.length = site.valOff := by
                              rw [hPassLen0, hValOffEq]
                            have hPassAgree : ∀ s, s < npA + nrA → bitsTest site.deadMask s = false →
                                listNth passVals s = envA.get s := by
                              intro s hs hND
                              have h := hPassAgree0 s hs
                              simp only [Nat.sub_self, Nat.zero_add] at h
                              exact h hND
                            -- Step `fc` from `fun_` to `fc.entry` in `p`
                            rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p site.calleeId callArgVals s1).mp hSafeCall) with
                              ⟨fc2, hGetFc2, hBeqCallArgs, _, hSafeEntryFc⟩
                            rw [hGetFcP] at hGetFc2; injection hGetFc2 with hEqFc2; subst hEqFc2
                            have hReachEntryFc : ReachesFrom p site.calleeId callArgVals s1 (.block site.calleeId fc.entry callArgVals s1) :=
                              ReachesFrom.step_fun hGetFcP hBeqCallArgs (ReachesFrom.refl p site.calleeId callArgVals s1)
                            -- Invoke `sim_inlined_callee` at target fuel `kSeg` (`kSeg ≤ K'`)!
                            have hCallsCallee : calls_refine p q callees kSeg :=
                              calls_refine_anti (Nat.le_succ_of_le hkSeg) hCallsK
                            have hContCallback :
                                ∀ (kCont : Nat) (retVals : List Val) (sRet : CoreTrace),
                                  kCont < kSeg →
                                  Nat.beq retVals.length resTysA.length = true →
                                  (∃ mC, run_fun p mC site.calleeId callArgVals s1 = some (.Ret retVals sRet)) →
                                  subcallsReqCore q (progReq q) kCont (.block fid site.contBlk (passVals ++ retVals) sRet) ∧
                                  ∀ oB : Out (CoreD Wo X),
                                    run_block q kCont fid site.contBlk (passVals ++ retVals) sRet = some oB →
                                    ∃ (M : Nat) (oA : Out (CoreD Wo X)),
                                      run_fun p M fid a0 s0 = some oA ∧
                                      (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi).out fid a0 s0 a0 s0 oA oB := by
                              intro kCont retVals sRet hkLt hRetLenBeq ⟨mC, hRunFcRet⟩
                              cases kCont with
                              | zero => exact ⟨trivial, fun _ h => nomatch h⟩
                              | succ kCont' =>
                                have hkContLe : kCont' ≤ K' := by omega
                                have hRetLen : retVals.length = resTysA.length := Nat.eq_of_beq_eq_true hRetLenBeq
                                have ⟨hBeqResA, hSafeAfterA⟩ := hAfterCallA mC retVals sRet hRunFcRet
                                have hReachAfterA := ReachesFrom.step_call_direct hEvArgsA hRunFcRet hBeqResA hReachA
                                dsimp [countBlockRes] at hFitA
                                have hFitAAfter : npA + (nrA + retVals.length) ≤ capA := by
                                  dsimp [npA]; rw [← hLenPsA, hRetLen]; omega
                                have hContParamsEq : contBlkB.params.length = npA + nrA + retVals.length := by
                                  rw [hContParamsLen, hRetLen]
                                have ⟨hEnvCont, hKnownCont⟩ := contBlk_reestablishes_inv contBlkB passVals retVals
                                  hEnvInv.bdA hEnvInv.capA_p hFitAAfter hEnvInv.popA hPassLen0 hPassAgree
                                  hContParamsEq hKnown hKnownDisj
                                have hPsContLen : (passVals ++ retVals).length = contBlkB.params.length := by
                                  rw [List.length_append, hPassLen0, hContParamsEq]
                                have hBeqPsCont : Nat.beq (passVals ++ retVals).length contBlkB.params.length = true :=
                                  Nat.beq_eq.mpr hPsContLen
                                have hGoCont :
                                    zipCallerSeg.go inlined fa fb fi w callees bSrc dKnown npA blkA.term
                                      restA (srcAt + 1) (nrA + retVals.length) (nrA + retVals.length) site.deadMask
                                      site.contBlk 0 known knownMask contBlkB.term contBlkB.body tailInl
                                      (bitsSet vis1 site.contBlk) (cnt1 + 1) =
                                      some (inlOut, visOut, cntOut) := by
                                  rw [hRetLen]; exact hGo2
                                have hEnvAIdx : bindResults (D := CoreD Wo X) dA (ps.length + nrA) retVals envA =
                                    bindResults (D := CoreD Wo X) dA (npA + nrA) retVals envA := by dsimp [npA]; rw [hLenPsA]
                                have ⟨hSubContBody, hRunContBody⟩ := ihSeg kCont' hkContLe
                                  site.contBlk contBlkB (passVals ++ retVals) contBlkB.body
                                  (srcAt + 1) (nrA + retVals.length) (nrA + retVals.length) 0 site.deadMask 0
                                  (bindResults (D := CoreD Wo X) dA (ps.length + nrA) retVals envA)
                                  (Radix.ofListDepth (Radix.depthFor ((passVals ++ retVals).length + countBlockRes contBlkB.body)) (passVals ++ retVals))
                                  known knownMask tailInl (bitsSet vis1 site.contBlk) (cnt1 + 1)
                                  inlOut visOut cntOut sRet
                                  hGetContB hPsContLen (by rw [hContParamsEq]; omega) ⟨[], rfl⟩
                                  (by rw [hRetLen]; omega)
                                  (by omega)
                                  hSafeAfterA hReachAfterA
                                  (by rw [hEnvAIdx]; exact hEnvCont)
                                  (by rw [hEnvAIdx]; exact hKnownCont)
                                  hGoCont
                                refine ⟨?_, ?_⟩
                                · simp only [subcallsReqCore_succ, subcallsStep, hGetFb, enterBlockSubcallsStep,
                                             hGetContB, hBeqPsCont]
                                  exact hSubContBody
                                · intro oB hRunBlkCont
                                  simp only [run_block_succ, hGetFb, hGetContB, hBeqPsCont] at hRunBlkCont
                                  exact hRunContBody oB hRunBlkCont
                            have hPropTrapCallback :
                                ∀ (mC : Nat) (code : TrapCode),
                                  run_fun p mC site.calleeId callArgVals s1 = some (.Trapped code) →
                                  ∃ M : Nat, run_fun p M fid a0 s0 = some (.Trapped code) := by
                              intro mC code hTrapFc
                              have hCurA : run_insts p (mC + 1) fid fa bSrc blkA srcAt ps.length nrA dA envA
                                  ((.Call (.Direct site.calleeId) callArgsA, resTysA) :: restA) s1 = some (.Trapped code) := by
                                rw [run_insts_cons_call_direct, hEvArgsA]; dsimp only; rw [hTrapFc]
                              exact hReachA (mC + 1) _ hCurA
                            have ⟨hSubCallee, hRunCallee⟩ := sim_inlined_callee p q fid fa fc fb fi w callees
                              site resTysA.length a0 s0 callArgVals s1 passVals
                              hGetFb hGetFcP hExtEq hPassLen cPtSite hCalleeIdx hTgtIdx hCalleeBlocksOk hCalleeFactsHold hSafeCall hIndCov
                              kSeg hCallsCallee hContCallback hPropTrapCallback
                              fc.entry callArgVals s1 hSafeEntryFc hReachEntryFc
                            refine ⟨?_, ?_⟩
                            · simp only [subcallsInstsStep, hTB, subcallsTermStep, hEvJmpAll, hJmpTo]; exact hSubCallee
                            · intro oB hRunB
                              simp only [run_insts, runCore_succ, runStep, runInstsStep, hTB, runTermStep, hEvJmpAll, hJmpTo] at hRunB
                              exact hRunCallee oB hRunB
        -- Instantiate `segSim` at the start of `bSrc` (`kSeg = K'`, `rBase = 0`)!
        have hEnv0 := callerSegEnvInv_entry blkA blkB0 ps hLenPsA hLenPsB
        have hRes0 := segSim blkA.body K' (Nat.le_refl K') bSrc blkB0 ps blkB0.body
          0 0 0 0 0 0
          (Radix.ofListDepth dA ps)
          (Radix.ofListDepth (Radix.depthFor (ps.length + countBlockRes blkB0.body)) ps)
          .empty 0 inl1 (bitsSet vis1 bSrc) (cnt1 + 1) inl2 vis2 cnt2 sCur
          hGetBlkB0 (by exact hLenPsB) (by rw [Nat.add_zero]; exact hParamsLenEq) ⟨[], rfl⟩
          (by dsimp [capA]; omega) (by omega)
          hSafeInstsA0 hReachInstsA0 hEnv0 (knownEnvSound_empty _ _ _) hChkBlk
        have hBeqPsB0 : Nat.beq ps.length blkB0.params.length = true := hBeqPsB
        refine ⟨?_, ?_⟩
        · simp only [subcallsReqCore_succ, subcallsStep, hGetFb, enterBlockSubcallsStep, hGetBlkB0, hBeqPsB0]
          exact hRes0.1
        · intro oB hRunBlkB0
          simp only [run_block_succ, hGetFb, hGetBlkB0, hBeqPsB0] at hRunBlkB0
          exact hRes0.2 oB hRunBlkB0

/-- **`inst_sound_fun`**:
    Per-function refinement theorem for `inst_check`: whenever `inst_check inlined fa fb fi w callees = true`,
    `inlined` is a submap of `p.funs`, and every cited `NoTrap` in `w.calleeFacts` holds in `p`,
    `fa` refines `fb` under `iface_rel fi` up to any fuel bound `n`. -/
theorem inst_sound_fun {Wo : Oracle} {X : Exts}
    (inlined : Tree FunId (Fun (CoreD Wo X)))
    (fa fb : Fun (CoreD Wo X)) (fi : MachIface)
    (w : InstWitness) (callees : Tree FunId MachIface)
    (p q : Prog (CoreD Wo X)) (fid : FunId) (n : Nat)
    (_hMatchA : (coreDialectBoundary Wo X).specMatchesIface fa fi)
    (_hMatchB : (coreDialectBoundary Wo X).specMatchesIface fb fi)
    (hCheck : inst_check inlined fa fb fi w callees = true)
    (hGetFa : p.funs.get fid = some fa)
    (hGetFb : q.funs.get fid = some fb)
    (hInlSub : ∀ cid fc, inlined.get cid = some fc → p.funs.get cid = some fc)
    (hExtEq : p.externs = q.externs)
    (hCalleeFacts : ∀ nt, calleeFactIn w.calleeFacts nt → no_trap p nt)
    (hCalls : calls_refine p q callees n)
    (hIndCov : funHasCallInd fb = true →
      ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi) :
    refines_at_upto p q (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi) fid n := by
  unfold inst_check at hCheck
  simp only [treeGetNatFast_eq, treeGetFunIdFast_eq, Bool.and_eq_true, Nat.beq_eq] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨⟨⟨hArA, hArB⟩, hEntryEq⟩, hSrcIdxBst⟩, hTgtIdxBst⟩, hInlAll⟩, hEntryParams⟩, hWalkOk⟩
  have hSrcIdx : sitesIndexOk fa.sites w.srcPtSite = true := instSitesIndexOkBst_implies fa.sites w.srcPtSite hSrcIdxBst
  have hTgtIdx : sitesIndexOk fb.sites w.tgtPtSite = true := instSitesIndexOkBst_implies fb.sites w.tgtPtSite hTgtIdxBst
  have hInlIdx : ∀ cid fc cIdx, inlined.get cid = some fc → w.calleePtSites.get cid = some cIdx →
      sitesIndexOk fc.sites cIdx = true := by
    intro cid fc cIdx hInlG hCPtG
    have hAt := Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hInlAll hInlG
    rw [hCPtG] at hAt; exact instSitesIndexOkBst_implies fc.sites cIdx hAt
  have hWalkAll : ∃ inlF visF cntF,
      walkCallerBlocks inlined fa fb fi w callees fa.blocks w.inlines 0 0 =
        some (inlF, visF, cntF) := by
    cases hInl : w.inlines with
    | cons _ _ =>
      rw [hInl] at hWalkOk; dsimp only at hWalkOk
      simp only [Bool.and_eq_true] at hWalkOk
      have hWalkOk' := hWalkOk.2
      cases hW : walkCallerBlocks inlined fa fb fi w callees fa.blocks _ 0 0 with
      | none => rw [hW] at hWalkOk'; nomatch hWalkOk'
      | some t => exact ⟨t.1, t.2.1, t.2.2, rfl⟩
    | nil =>
      rw [hInl] at hWalkOk
      cases hDict : w.dictSpecs with
      | node _ _ _ _ =>
        rw [hDict] at hWalkOk; dsimp only at hWalkOk
        simp only [Bool.and_eq_true] at hWalkOk
        have hWalkOk' := hWalkOk.2
        cases hW : walkCallerBlocks inlined fa fb fi w callees fa.blocks [] 0 0 with
        | none => rw [hW] at hWalkOk'; nomatch hWalkOk'
        | some t => exact ⟨t.1, t.2.1, t.2.2, rfl⟩
      | leaf =>
        rw [hDict] at hWalkOk; dsimp only at hWalkOk
        cases hPack16 : checkAndPackTyMap16 fa.spec fb.spec w.paramMap w.tyMap with
        | some tyPack =>
          rw [hPack16] at hWalkOk; dsimp only at hWalkOk
          let ty0Id := Nat.beq (Nat.land tyPack 31) 16
          have hPackEq := checkAndPackTyMap16_eq hPack16
          have hTy0 : ty0Id = true → w.tyMap.get 0 = some 0 := by
            intro h0
            have hSlot := packTyMapFrom_slot w.tyMap 16 0 0 (by decide)
            rw [Nat.zero_add] at hSlot
            have hSr : Nat.shiftRight (packTyMapFrom w.tyMap 16 0) (Nat.mul 5 0) = packTyMapFrom w.tyMap 16 0 := by
              change (packTyMapFrom w.tyMap 16 0) >>> 0 = _; exact Nat.shiftRight_zero
            rw [hSr] at hSlot
            have hEq : Nat.land tyPack 31 = 16 := Nat.eq_of_beq_eq_true h0
            rw [hPackEq, hSlot] at hEq
            exact packTySlot_eq_add16 hEq
          cases hWF : walkCallerBlocksFast ⟨fa, fb, fi, w, callees, 16, tyPack, ty0Id⟩ fa.blocks 0 0 with
          | none => rw [hWF] at hWalkOk; nomatch hWalkOk
          | some p =>
            exact ⟨[], p.1, p.2, walkCallerBlocksFast_implies inlined ⟨fa, fb, fi, w, callees, 16, tyPack, ty0Id⟩ hDict hTgtIdx hPackEq hTy0 hWF⟩
        | none =>
          rw [hPack16] at hWalkOk; dsimp only at hWalkOk
          cases hTy : checkTyMap fa.spec fb.spec w.paramMap w.tyMap with
          | false => rw [hTy] at hWalkOk; nomatch hWalkOk
          | true =>
            rw [hTy] at hWalkOk; dsimp only at hWalkOk
            let tyCap := match Nat.blt fa.spec.types.size 16 with | true => fa.spec.types.size | false => 16
            let tyPack := packTyMapFrom w.tyMap tyCap 0
            let ty0Id := Nat.blt 0 tyCap && Nat.beq (Nat.land tyPack 31) 16
            have hTy0 : ty0Id = true → w.tyMap.get 0 = some 0 := by
              intro h0
              simp only [ty0Id, Bool.and_eq_true] at h0
              have hLt : 0 < tyCap := Nat.le_of_ble_eq_true h0.1
              have hSlot := packTyMapFrom_slot w.tyMap tyCap 0 0 hLt
              rw [Nat.zero_add] at hSlot
              have hSr : Nat.shiftRight tyPack (Nat.mul 5 0) = tyPack := by
                change tyPack >>> 0 = _; exact Nat.shiftRight_zero
              rw [hSr] at hSlot
              have hEq : Nat.land tyPack 31 = 16 := Nat.eq_of_beq_eq_true h0.2
              rw [hSlot] at hEq
              exact packTySlot_eq_add16 hEq
            cases hWF : walkCallerBlocksFast ⟨fa, fb, fi, w, callees, tyCap, tyPack, ty0Id⟩ fa.blocks 0 0 with
            | none => rw [hWF] at hWalkOk; nomatch hWalkOk
            | some p =>
              exact ⟨[], p.1, p.2, walkCallerBlocksFast_implies inlined ⟨fa, fb, fi, w, callees, tyCap, tyPack, ty0Id⟩ hDict hTgtIdx rfl hTy0 hWF⟩
  intro a0 s0 b0 t0 hInit hSafe0
  rcases hInit with ⟨absArgs, tr, hAbsLen, _, ⟨hA0, hS0, _, _⟩, ⟨hB0, hT0, _, _⟩⟩
  subst absArgs; subst tr; subst b0; subst t0
  rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p fid a0 s0).mp hSafe0) with
    ⟨fa', hGetFa', hBeqA0, _, hSafeEntryA⟩
  rw [hGetFa] at hGetFa'; injection hGetFa' with hEqFa; subst hEqFa
  have hBeqB0 : Nat.beq a0.length fb.arity = true := by
    rw [Nat.beq_eq, hAbsLen, hArB]
  have hReachEntryA : ReachesFrom p fid a0 s0 (.block fid fa.entry a0 s0) :=
    ReachesFrom.step_fun hGetFa hBeqA0 (ReachesFrom.refl p fid a0 s0)
  refine ⟨?_, ?_⟩
  · intro _
    cases n with
    | zero => trivial
    | succ n' =>
      have hSim := sim_caller_blocks inlined p q fid fa fb fi w callees a0 s0
        hGetFa hGetFb hInlSub hExtEq hSrcIdx hTgtIdx hInlIdx hWalkAll hCalleeFacts hIndCov
        (n' + 1) hCalls fa.entry a0 s0 hSafeEntryA hReachEntryA
      unfold subcalls_req_upto
      dsimp only [iface_rel]
      simp only [subcallsReqCore_succ, subcallsStep, hGetFb, hBeqB0, ← hEntryEq]
      have hSub := hSim.1
      simp only [subcallsReqCore_succ, subcallsStep, hGetFb] at hSub
      exact hSub
  · intro k hkn oB hRunFunB
    cases k with
    | zero => nomatch hRunFunB
    | succ k' =>
      have hCallsK := calls_refine_anti hkn hCalls
      have hSim := sim_caller_blocks inlined p q fid fa fb fi w callees a0 s0
        hGetFa hGetFb hInlSub hExtEq hSrcIdx hTgtIdx hInlIdx hWalkAll hCalleeFacts hIndCov
        (k' + 1) hCallsK fa.entry a0 s0 hSafeEntryA hReachEntryA
      change run_fun q (k' + 1) fid a0 s0 = some oB at hRunFunB
      simp only [run_fun_succ, hGetFb, hBeqB0, ← hEntryEq] at hRunFunB
      exact hSim.2 oB hRunFunB

/-- Standalone `Checker` packaging for pure monomorphization & dictionary `CallInd` specialization
    (`inlined = .leaf`, zero cross-function body hypotheses). -/
def InstChecker (Wo : Oracle) (X : Exts) : Checker (CoreD Wo X) (CoreD Wo X) where
  W         := InstWitness
  symEnv    := SymEnv.ofExts X
  check_fun := fun fa fb fi w callees =>
    w.inlines.isEmpty && (match w.calleeFacts with | .leaf => true | _ => false) &&
    inst_check .leaf fa fb fi w callees
  cites     := instCites
  sound_fun := by
    intro fa fb fi w callees n hMA hMB hChk _ p q fid hGetA hGetB hExt hCalls hInd
    simp only [Bool.and_eq_true] at hChk
    have hLeaf : w.calleeFacts = .leaf := by
      cases hf : w.calleeFacts with
      | leaf => rfl
      | node _ _ _ _ => rw [hf] at hChk; nomatch hChk.1.2
    exact inst_sound_fun .leaf fa fb fi w callees p q fid n hMA hMB hChk.2
      hGetA hGetB (fun _ _ h => nomatch h) hExt
      (fun _ hMem => by unfold calleeFactIn hasNoTrapInTree at hMem; rw [hLeaf] at hMem; nomatch hMem)
      hCalls hInd

/-! ## 11. Whole-Program `inst_check_prog`, `inst_sound`, `inst_preserves_wf`, and `inst_maps_notrap` -/

/-- Decidable equality on `List Clause` via structural comparison (or exact equality of pre-clause metadata). -/
def checkSpecMatchesIface {Wo : Oracle} {X : Exts} (fd : Fun (CoreD Wo X)) (fi : MachIface) : Bool :=
  Nat.beq fd.arity fi.arity

/-- Program-level instantiation & inlining checker:
    fuses `wfProg q = true` with per-function `inst_check p.funs fa fb fi w ifaces = true`
    across every function `(f, fa)` in `p` and interface `(f, fi)` in `ifaces`. -/
def inst_check_prog {Wo : Oracle} {X : Exts}
    (p q : Prog (CoreD Wo X))
    (ifaces : Tree FunId MachIface)
    (witnesses : Tree FunId InstWitness) : Bool :=
  wfProg q &&
  ifaces.all (fun f _ => (p.funs.get f).isSome) &&
  p.funs.all (fun f fa =>
    match q.funs.get f, ifaces.get f, witnesses.get f with
    | some fb, some fi, some w =>
      inst_check p.funs fa fb fi w ifaces
    | _, _, _ => false)

/-- Propositional boundary-matching & `NoTrap` citation hypotheses for `inst_sound`. -/
structure InstProgCerts {Wo : Oracle} {X : Exts}
    (p q : Prog (CoreD Wo X))
    (ifaces : Tree FunId MachIface)
    (witnesses : Tree FunId InstWitness) : Prop where
  externs_eq : p.externs = q.externs
  spec_match :
    ∀ f fi, ifaces.get f = some fi →
      (∀ fa, p.funs.get f = some fa → (coreDialectBoundary Wo X).specMatchesIface fa fi) ∧
      (∀ fb, q.funs.get f = some fb → (coreDialectBoundary Wo X).specMatchesIface fb fi)
  callee_facts_hold :
    ∀ f w, witnesses.get f = some w → ∀ nt, calleeFactIn w.calleeFacts nt → no_trap p nt

/-- Helper extracting `Tree.all` for `FunId`-keyed `Tree`s. -/
private theorem tree_all_funId {V : Type} {t : Tree FunId V} {pred : FunId → V → Bool}
    {f : FunId} {v : V} (hAll : t.all pred = true) (hGet : t.get f = some v) :
    pred f v = true :=
  Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hAll hGet

/-- **`inst_sound`**:
    Program-level soundness of `inst_check_prog` (type/dictionary substitution, `CallInd`
    specialization, and affine-offset call inlining including `Copy::copy` across mutually
    recursive functions): establishes `refines_bwd p q (iface_rel_prog ifaces)`. -/
theorem inst_sound {Wo : Oracle} {X : Exts}
    (p q : Prog (CoreD Wo X))
    (ifaces : Tree FunId MachIface)
    (witnesses : Tree FunId InstWitness)
    (hCheck : inst_check_prog p q ifaces witnesses = true)
    (hCerts : InstProgCerts p q ifaces witnesses) :
    refines_bwd p q (iface_rel_prog (A := CoreD Wo X) (B := CoreD Wo X) ifaces) := by
  unfold inst_check_prog at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨_, hIfAll⟩, hFunsAll⟩
  have hAtIfaces :
      ∀ (n : Nat) (f : FunId) (fi : MachIface),
        ifaces.get f = some fi →
        refines_at_upto p q (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi) f n := by
    intro n
    -- Strong fuel induction on `n` so `calls_refine p q ifaces n` holds at all `k < n`:
    suffices hStrong :
        ∀ (N n : Nat), n ≤ N →
          ∀ (f : FunId) (fi : MachIface),
            ifaces.get f = some fi →
            refines_at_upto p q (iface_rel (A := CoreD Wo X) (B := CoreD Wo X) fi) f n by
      exact hStrong n n (Nat.le_refl n)
    intro N
    induction N with
    | zero =>
      intro n hn0 f fi _ a0 s0 b0 t0 _ _
      have hn : n = 0 := Nat.eq_zero_of_le_zero hn0; subst hn
      exact ⟨fun _ => trivial, fun k hk0 _ hRun => by
        have hk : k = 0 := Nat.eq_zero_of_le_zero hk0; subst hk; nomatch hRun⟩
    | succ N' ihN =>
      intro n hnLe f fi hIf
      cases Nat.eq_or_lt_of_le hnLe with
      | inr hLt => exact ihN n (Nat.le_of_lt_succ hLt) f fi hIf
      | inl hEqN =>
        subst hEqN
        have hExP := tree_all_funId hIfAll hIf
        cases hGetFa : p.funs.get f with
        | none => rw [hGetFa] at hExP; nomatch hExP
        | some fa =>
          have hPerF := tree_all_funId hFunsAll hGetFa
          cases hGetFb : q.funs.get f <;> cases hIf2 : ifaces.get f <;> cases hGetW : witnesses.get f <;>
            rw [hGetFb, hIf2, hGetW] at hPerF <;> dsimp only at hPerF
          all_goals try contradiction
          next fb fi2 w =>
          rw [hIf] at hIf2; injection hIf2 with hFiEq; subst hFiEq
          have ⟨hMAAll, hMBAll⟩ := hCerts.spec_match f fi hIf
          have hCalls : calls_refine p q ifaces (N' + 1) := by
            intro g gi hGi
            have ⟨hMAG, hMBG⟩ := hCerts.spec_match g gi hGi
            exact ⟨hMAG, hMBG, fun k hkLt => ihN k (Nat.le_of_lt_succ hkLt) g gi hGi⟩
          have hIndCov : funHasCallInd fb = true →
              ∀ g ga, p.funs.get g = some ga → ∃ gi, ifaces.get g = some gi := by
            intro _ g ga hGetGa
            have hPerG := tree_all_funId hFunsAll hGetGa
            cases hQg : q.funs.get g <;> cases hGi : ifaces.get g <;> cases hWg : witnesses.get g <;>
              simp [hQg, hGi, hWg] at hPerG
            exact ⟨_, rfl⟩
          exact inst_sound_fun p.funs fa fb fi w ifaces p q f (N' + 1)
            (hMAAll fa hGetFa) (hMBAll fb hGetFb) hPerF
            hGetFa hGetFb (fun _ _ h => h) hCerts.externs_eq
            (hCerts.callee_facts_hold f w hGetW) hCalls hIndCov
  rw [refines_bwd_iff_forall_upto]
  intro n f a0 s0 b0 t0 ⟨fi, hIf, hInitFi⟩ hSafe0
  have ⟨hSub, hOut⟩ := hAtIfaces n f fi hIf a0 s0 b0 t0 hInitFi hSafe0
  refine ⟨hSub, ?_⟩
  intro k hkn oB hRunB
  rcases hOut k hkn oB hRunB with ⟨m, oA, hRunA, hRelOut⟩
  refine ⟨m, oA, hRunA, ?_⟩
  dsimp only [iface_rel_prog]; rw [hIf]; exact hRelOut

/-- Exported-boundary corollary of `inst_sound`. -/
theorem inst_sound_exported {Wo : Oracle} {X : Exts}
    (p q : Prog (CoreD Wo X))
    (ifaces : Tree FunId MachIface)
    (witnesses : Tree FunId InstWitness)
    (hCheck : inst_check_prog p q ifaces witnesses = true)
    (hCerts : InstProgCerts p q ifaces witnesses) :
    refines_bwd p q (iface_rel_exported (A := CoreD Wo X) (B := CoreD Wo X) ifaces) :=
  refines_bwd_of_implies (iface_rel_prog_implies_exported ifaces)
    (inst_sound p q ifaces witnesses hCheck hCerts)

/-- **`inst_preserves_wf`**:
    `inst_check_prog` preserves whole-program `wfProg` and per-function `wf`. -/
theorem inst_preserves_wf {Wo : Oracle} {X : Exts}
    {p q : Prog (CoreD Wo X)}
    {ifaces : Tree FunId MachIface}
    {witnesses : Tree FunId InstWitness}
    (hCheck : inst_check_prog p q ifaces witnesses = true) :
    wfProg q = true ∧ (∀ f : FunId, wf p f = true → wf q f = true) := by
  unfold inst_check_prog at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨hWfQ, _⟩, hFunsAll⟩
  refine ⟨hWfQ, ?_⟩
  intro f hWfP
  unfold wf at hWfP ⊢
  simp only [Bool.and_eq_true] at hWfP ⊢
  refine ⟨hWfQ, ?_⟩
  cases hGetFa : p.funs.get f with
  | none => rw [hGetFa] at hWfP; nomatch hWfP.2
  | some fa =>
    have hPerF := tree_all_funId hFunsAll hGetFa
    cases hGetFb : q.funs.get f with
    | none => rw [hGetFb] at hPerF; nomatch hPerF
    | some _ => rfl

/-! ### `NoTrap` Site Mapping (`wfProg_trapped_site_exists` & `inst_maps_notrap`) -/

private theorem findSite_not_all_ne {t : Tree Nat Pt} {pt : Pt} {sid : Nat}
    (hFind : findSite t pt = some sid) :
    t.all (fun sId _ => !Nat.beq sId sid) = false := by
  induction t with
  | leaf => nomatch hFind
  | node l k v r ihl ihr =>
    change (match findSite l pt with | some s => some s | none => match Pt.beq v pt with | true => some k | false => findSite r pt) = some sid at hFind
    rw [Tree.all_node]
    cases hFL : findSite l pt with
    | some s =>
      rw [hFL] at hFind; injection hFind with hEq; subst hEq
      rw [ihl hFL]
      cases (!Nat.beq k s) <;> rfl
    | none =>
      rw [hFL] at hFind; dsimp only at hFind
      cases hPt : Pt.beq v pt with
      | true =>
        rw [hPt] at hFind; injection hFind with hEq; subst hEq
        simp [Nat.beq_refl]
      | false =>
        rw [hPt] at hFind; dsimp only at hFind
        rw [ihr hFind]
        cases (!Nat.beq k sid) <;> cases l.all (fun sId _ => !Nat.beq sId sid) <;> rfl

private theorem getNat_not_all_ne {t : Tree Nat Pt} {sid : Nat} {pt : Pt}
    (hGet : t.getNat sid = some pt) :
    t.all (fun sId _ => !Nat.beq sId sid) = false := by
  cases hAll : t.all (fun sId _ => !Nat.beq sId sid) with
  | false => rfl
  | true =>
    have hAt := Tree.all_of_getNat hAll hGet
    simp [Nat.beq_refl] at hAt

private theorem wfInsts_term_ok {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {fid : FunId} {fd : Fun (CoreD Wo X)}
    {sitesMap : Radix Nat} {blkId : Nat} {term : Term (CoreD Wo X)}
    {slotDepth numParams : Nat} :
    ∀ {rem : List (Inst (CoreD Wo X) × List TyIx)}
      {atIdx numRes : Nat} {slotTys : Radix TyIx} {isLin liveLin deadSlots : Nat},
      wfInsts p fid fd sitesMap blkId term slotDepth numParams
        atIdx numRes slotTys isLin liveLin deadSlots rem = true →
      ∃ atF nrF sTysF isLinF liveF deadF,
        wfTerm p fid fd sitesMap blkId atF numParams nrF sTysF isLinF liveF deadF term = true
  | [], atIdx, numRes, slotTys, isLin, liveLin, deadSlots, h =>
    ⟨atIdx, numRes, slotTys, isLin, liveLin, deadSlots, h⟩
  | (inst, resTys) :: rest, atIdx, numRes, slotTys, isLin, liveLin, deadSlots, h => by
    dsimp only [wfInsts] at h
    repeat' split at h
    all_goals (try simp only [Bool.and_false, Bool.false_and] at h)
    all_goals (try contradiction)
    all_goals (
      simp only [Bool.and_eq_true] at h
      first
        | exact wfInsts_term_ok h.2.2.2
        | exact wfInsts_term_ok h.2.2
        | exact wfInsts_term_ok h.2
    )

/-- In any `wfProg p`, every `.Trapped code` outcome produced by `run_fun` names an existing
    function `fd` in `p.funs` whose `fd.sites` contains `code.site`. -/
theorem wfProg_trapped_site_in_fun {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} (hWf : wfProg p = true) :
    ∀ (m : Nat) (f : FunId) (args : List Val) (s : CoreTrace) (code : TrapCode),
      run_fun p m f args s = some (.Trapped code) →
      ∃ fd, p.funs.get code.«fun» = some fd ∧
            fd.sites.all (fun sId _ => !Nat.beq sId code.site) = false := by
  unfold wfProg at hWf
  simp only [Bool.and_eq_true] at hWf
  have hFunsWf := hWf.2
  have termLemma :
      ∀ {prev : RunTag (CoreD Wo X) → Option (Out (CoreD Wo X))},
        (∀ g gas gs c, prev (.fun_ g gas gs) = some (.Trapped c) →
          ∃ gd, p.funs.get c.«fun» = some gd ∧ gd.sites.all (fun sId _ => !Nat.beq sId c.site) = false) →
        (∀ g gb gps gs c, prev (.block g gb gps gs) = some (.Trapped c) →
          ∃ gd, p.funs.get c.«fun» = some gd ∧ gd.sites.all (fun sId _ => !Nat.beq sId c.site) = false) →
        ∀ f fd b blk atIdx np nr env s code,
          p.funs.get f = some fd →
          fd.blocks.getNat b = some blk →
          runTermStep p prev f fd b atIdx np nr env blk.term s = some (.Trapped code) →
          ∃ gd, p.funs.get code.«fun» = some gd ∧ gd.sites.all (fun sId _ => !Nat.beq sId code.site) = false := by
    intro prev hPF hPB f fd b blk atIdx np nr env s code hGetF hGetB hTerm
    dsimp only [runTermStep, CoreD] at hTerm
    cases hT : blk.term <;> rw [hT] at hTerm <;> dsimp only at hTerm
    · repeat' split at hTerm
      all_goals first | (cases hTerm) | exact hPB _ _ _ _ _ hTerm
    · repeat' split at hTerm
      all_goals first | (cases hTerm) | exact hPB _ _ _ _ _ hTerm
    · repeat' split at hTerm
      all_goals first | (cases hTerm) | exact hPB _ _ _ _ _ hTerm
    · repeat' split at hTerm
      all_goals first | (cases hTerm) | exact hPF _ _ _ _ hTerm
    · repeat' split at hTerm
      all_goals (cases hTerm)
    · next tCode =>
      injection hTerm with hOut; injection hOut with hEqC; subst hEqC
      have hWfF := tree_all_funId hFunsWf hGetF
      unfold wfFun at hWfF
      simp only [Bool.and_eq_true] at hWfF
      have hWfB := Tree.all_of_getNat hWfF.2 hGetB
      unfold wfBlock at hWfB; dsimp only at hWfB
      cases hB0 : wfBindResults fd.spec.types fd.spec.linear (Radix.depthFor (blk.params.length + countBlockRes blk.body)) 0 blk.params .empty 0 0 with
      | none => rw [hB0] at hWfB; nomatch hWfB
      | some b0 =>
        rw [hB0] at hWfB
        rcases b0 with ⟨_, sTys0, isLin0, live0⟩
        dsimp only at hWfB
        rcases wfInsts_term_ok hWfB with ⟨atF, nrF, sTysF, isLinF, liveF, deadF, hWfT⟩
        rw [hT] at hWfT
        unfold wfTerm at hWfT
        simp only [Bool.and_eq_true] at hWfT
        have hFunEq := FunId.eq_of_beq hWfT.1.2
        rw [hFunEq]
        cases hSiteG : fd.sites.getNat tCode.site with
        | none => rw [hSiteG] at hWfT; nomatch hWfT.2
        | some pt => exact ⟨fd, hGetF, getNat_not_all_ne hSiteG⟩
  have instsLemma :
      ∀ {prev : RunTag (CoreD Wo X) → Option (Out (CoreD Wo X))},
        (∀ g gas gs c, prev (.fun_ g gas gs) = some (.Trapped c) →
          ∃ gd, p.funs.get c.«fun» = some gd ∧ gd.sites.all (fun sId _ => !Nat.beq sId c.site) = false) →
        (∀ g gb gps gs c, prev (.block g gb gps gs) = some (.Trapped c) →
          ∃ gd, p.funs.get c.«fun» = some gd ∧ gd.sites.all (fun sId _ => !Nat.beq sId c.site) = false) →
        ∀ f fd b blk rem atIdx np nr d (env : Radix Val) s code,
          p.funs.get f = some fd →
          fd.blocks.getNat b = some blk →
          runInstsStep p prev f fd b blk atIdx np nr d env rem s = some (.Trapped code) →
          ∃ gd, p.funs.get code.«fun» = some gd ∧ gd.sites.all (fun sId _ => !Nat.beq sId code.site) = false := by
    intro prev hPF hPB f fd b blk rem
    induction rem with
    | nil =>
      intro atIdx np nr _ env s code hGetF hGetB hR
      exact termLemma hPF hPB f fd b blk atIdx np nr env s code hGetF hGetB hR
    | cons hd tl ih =>
      rcases hd with ⟨inst, resTys⟩
      intro atIdx np nr d env s code hGetF hGetB hR
      unfold runInstsStep at hR
      cases inst with
      | Op o argOpnds =>
        dsimp only [CoreD] at hR
        cases hEv : evalOpnds (D := CoreD Wo X) np nr env argOpnds with
        | none => rw [hEv] at hR; nomatch hR
        | some argVals =>
          rw [hEv] at hR; dsimp only at hR
          cases hOp : coreStepOp X o argVals s with
          | Next resVals s' =>
            rw [hOp] at hR; dsimp only at hR
            cases hB : Nat.beq resVals.length resTys.length with
            | false => rw [hB] at hR; nomatch hR
            | true => rw [hB] at hR; exact ih _ _ _ _ _ _ code hGetF hGetB hR
          | Trap kind =>
            rw [hOp] at hR; dsimp only at hR
            cases hFS : findSite fd.sites { blk := b, «at» := atIdx } with
            | none => rw [hFS] at hR; nomatch hR
            | some sid =>
              rw [hFS] at hR; injection hR with hO; injection hO with hC; subst hC
              exact ⟨fd, hGetF, findSite_not_all_ne hFS⟩
          | Exhausted | Stuck => rw [hOp] at hR; nomatch hR
      | Call callee argOpnds =>
        dsimp only [CoreD] at hR
        cases hEv : evalOpnds (D := CoreD Wo X) np nr env argOpnds with
        | none => rw [hEv] at hR; nomatch hR
        | some argVals =>
          rw [hEv] at hR; dsimp only at hR
          cases callee with
          | Direct g =>
            dsimp only at hR
            cases hC : prev (.fun_ g argVals s) with
            | none => rw [hC] at hR; nomatch hR
            | some cOut =>
              rw [hC] at hR
              cases cOut with
              | Ret resVals s' =>
                dsimp only at hR
                cases hB : Nat.beq resVals.length resTys.length with
                | false => rw [hB] at hR; nomatch hR
                | true => rw [hB] at hR; exact ih _ _ _ _ _ _ code hGetF hGetB hR
              | Trapped c0 =>
                injection hR with hO; injection hO with hEq; subst hEq
                exact hPF g argVals s c0 hC
              | Exhausted | Stuck => nomatch hR
          | Extern eid =>
            dsimp only at hR
            repeat' split at hR
            all_goals first | (cases hR) | exact ih _ _ _ _ _ _ code hGetF hGetB hR
      | CallInd fnOp argOpnds =>
        dsimp only [CoreD] at hR
        cases hEvF : evalOpnd (D := CoreD Wo X) np nr env fnOp with
        | none => rw [hEvF] at hR; nomatch hR
        | some fnVal =>
        cases hEvA : evalOpnds (D := CoreD Wo X) np nr env argOpnds with
        | none => rw [hEvF, hEvA] at hR; nomatch hR
        | some argVals =>
        rw [hEvF, hEvA] at hR; dsimp only at hR
        have ⟨g, hFnEq⟩ : ∃ g0, fnVal = .Fn g0 := by
          cases fnVal with
          | Fn g0 => exact ⟨g0, rfl⟩
          | _ => nomatch hR
        subst hFnEq
        dsimp only at hR
        cases hC : prev (.fun_ g argVals s) with
        | none => rw [hC] at hR; nomatch hR
        | some cOut =>
          rw [hC] at hR
          cases cOut with
          | Ret resVals s' =>
            dsimp only at hR
            cases hB : Nat.beq resVals.length resTys.length with
            | false => rw [hB] at hR; nomatch hR
            | true => rw [hB] at hR; exact ih _ _ _ _ _ _ code hGetF hGetB hR
          | Trapped c0 =>
            injection hR with hO; injection hO with hEq; subst hEq
            exact hPF g argVals s c0 hC
          | Exhausted | Stuck => nomatch hR
  suffices hBoth :
      ∀ (m : Nat),
        (∀ f args s code, runCore p m (.fun_ f args s) = some (.Trapped code) →
          ∃ gd, p.funs.get code.«fun» = some gd ∧ gd.sites.all (fun sId _ => !Nat.beq sId code.site) = false) ∧
        (∀ f b ps s code, runCore p m (.block f b ps s) = some (.Trapped code) →
          ∃ gd, p.funs.get code.«fun» = some gd ∧ gd.sites.all (fun sId _ => !Nat.beq sId code.site) = false) by
    intro m f args s code hRun
    exact (hBoth m).1 f args s code hRun
  intro m
  induction m with
  | zero =>
    exact ⟨(fun _ _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
  | succ m' ihM =>
    refine ⟨?_, ?_⟩
    · intro f args s code hRun
      simp only [runCore_succ, runStep, enterBlockStep] at hRun
      cases hGetF : p.funs.get f with
      | none => rw [hGetF] at hRun; nomatch hRun
      | some fd =>
        rw [hGetF] at hRun; dsimp only at hRun
        cases hB1 : Nat.beq args.length fd.arity with
        | false => rw [hB1] at hRun; nomatch hRun
        | true =>
          rw [hB1] at hRun; dsimp only at hRun
          cases hGetB : fd.blocks.getNat fd.entry with
          | none => rw [hGetB] at hRun; nomatch hRun
          | some blk =>
            rw [hGetB] at hRun; dsimp only at hRun
            cases hB2 : Nat.beq args.length blk.params.length with
            | false => rw [hB2] at hRun; nomatch hRun
            | true =>
              rw [hB2] at hRun
              exact instsLemma ihM.1 ihM.2 f fd fd.entry blk blk.body 0 _ 0 _ _ s code hGetF hGetB hRun
    · intro f b ps s code hRun
      simp only [runCore_succ, runStep, enterBlockStep] at hRun
      cases hGetF : p.funs.get f with
      | none => rw [hGetF] at hRun; nomatch hRun
      | some fd =>
        rw [hGetF] at hRun; dsimp only at hRun
        cases hGetB : fd.blocks.getNat b with
        | none => rw [hGetB] at hRun; nomatch hRun
        | some blk =>
          rw [hGetB] at hRun; dsimp only at hRun
          cases hB2 : Nat.beq ps.length blk.params.length with
          | false => rw [hB2] at hRun; nomatch hRun
          | true =>
            rw [hB2] at hRun
            exact instsLemma ihM.1 ihM.2 f fd b blk blk.body 0 _ 0 _ _ s code hGetF hGetB hRun

/-- **`inst_maps_notrap`**:
    Maps `NoTrap` facts from `p` to `q` across `w.siteOrigins`:
    - If `sB` is a preserved caller site (`srcNt = { «fun» := fid, site := sB }`), `no_trap p srcNt`
      transports directly to `no_trap q { «fun» := fid, site := sB }`;
    - If `sB` is an affine-shifted inlined callee site (`fa.sites.all (fun sId _ => !Nat.beq sId sB) = true`),
      `wfProg p = true` guarantees `p` never produces `.Trapped { kind, «fun» := fid, site := sB }`,
      transporting the cited callee `NoTrap` to `no_trap q { «fun» := fid, site := sB }`! -/
theorem inst_maps_notrap {Wo : Oracle} {X : Exts}
    {p q : Prog (CoreD Wo X)}
    {ifaces : Tree FunId MachIface}
    {witnesses : Tree FunId InstWitness}
    (hWfP : wfProg p = true)
    (hCheck : inst_check_prog p q ifaces witnesses = true)
    (hCerts : InstProgCerts p q ifaces witnesses)
    {fid : FunId} {fa fb : Fun (CoreD Wo X)} {fi : MachIface} {w : InstWitness}
    (hGetFa : p.funs.get fid = some fa)
    (hGetFb : q.funs.get fid = some fb)
    (hIf : ifaces.get fid = some fi)
    (_hGetW : witnesses.get fid = some w)
    (hSafeEqP : core_eq_safe p fid)
    (hAritySafeQ : ∀ a tr, safe_req q fid a tr → a.length = fi.arity)
    {sB : Nat} {srcNt : NoTrap}
    (_hOrigin : w.siteOrigins.getNat sB = some srcNt)
    (hSiteCase : (srcNt = { «fun» := fid, site := sB } ∧ no_trap p srcNt) ∨
                 fa.sites.all (fun sId _ => !Nat.beq sId sB) = true) :
    no_trap q { «fun» := fid, site := sB } := by
  have hRef := inst_sound p q ifaces witnesses hCheck hCerts
  have ⟨hMAAll, hMBAll⟩ := hCerts.spec_match fid fi hIf
  have ⟨hFaArity, hFaPre⟩ := hMAAll fa hGetFa
  have ⟨_, hFbPre⟩ := hMBAll fb hGetFb
  intro a tr n kind hSafeQ hRunQ
  have hPreQ : progReq q fid a tr := safe_req_entry_req hSafeQ
  have hPreFi : evalPreClauses fi.preClauses a tr := by
    rw [progReq_of_get hGetFb] at hPreQ
    change evalPreClauses fb.spec.contract.pre a tr at hPreQ
    rw [← hFbPre]; exact hPreQ
  have hPreP : progReq p fid a tr := by
    rw [progReq_of_get hGetFa]
    change evalPreClauses fa.spec.contract.pre a tr
    rw [hFaPre]; exact hPreFi
  have hLenA : a.length = fi.arity := hAritySafeQ a tr hSafeQ
  have hSafeP : safe_req p fid a tr :=
    core_eq_safe_req_of_safe hSafeEqP hGetFa (by rw [hFaArity]; exact hLenA) hPreP
  have hInit : (iface_rel_prog (A := CoreD Wo X) (B := CoreD Wo X) ifaces).init fid a tr a tr :=
    ⟨fi, hIf, a, tr, hLenA, hPreFi, ⟨rfl, rfl, hLenA, hPreFi⟩, ⟨rfl, rfl, hLenA, hPreFi⟩⟩
  rcases refines_bwd_run hRef hInit hSafeP hRunQ with ⟨m, oA, hRunP, hRelOut⟩
  dsimp only [iface_rel_prog] at hRelOut
  rw [hIf] at hRelOut
  cases oA with
  | Trapped cA =>
    have hc : cA = { kind := kind, «fun» := fid, site := sB } := hRelOut
    subst hc
    rcases hSiteCase with ⟨rfl, hNoTrapP⟩ | hFreshSite
    · exact hNoTrapP a tr m kind hSafeP hRunP
    · rcases wfProg_trapped_site_in_fun hWfP m fid a tr
        { kind := kind, «fun» := fid, site := sB } hRunP with ⟨fd, hGetFd, hNotAll⟩
      rw [hGetFa] at hGetFd; injection hGetFd with hEqFd; subst hEqFd
      rw [hFreshSite] at hNotAll; nomatch hNotAll
  | Ret _ _ | Stuck => exact False.elim hRelOut
  | Exhausted => exact absurd hRunP (runCore_core_ne_exhausted p m _)

end
end Pcb
