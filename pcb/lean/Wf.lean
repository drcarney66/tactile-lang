/-
  pcb/lean/Wf.lean
  Tactile Core Calculus (L2 `pcb`): Kernel-Evaluable Well-Formedness (`wf`)
  and Token Region Disjointness (`wf_tokens_disjoint`).

  1. `contains_token` over literal `Radix TyShape` and consistency with packed `linear: Nat`.
  2. Closed blocks, operand bounds, literal range checks (`n < 2^w`, `p < 2^64`, no literal tokens).
  3. Slot arities and types across all `CoreOp`s, calls, and terminators.
  4. Linear slot single-use (`Take` vs `Get`, consumed `SetField`/`Update`, path-complete `liveLin == 0`).
  5. `(SurfTag, Ty)` -> `PrimKey` derivation and literal verification of folded `Div`/`Rem`/shifts.
  6. `sites` coverage via per-block packed `Nat` bitsets in `Radix Nat` (O(1) per instruction).
  7. Loop `HeadSpec` cut-set acyclicity.
  8. Token-returning extern freshness (`SpecOp.FreshTok`).
  9. `wf_tokens_disjoint`: live tokens in every reachable state of a `wf` Core program
     under `Wo.keepsExt p.externs` are pairwise disjoint.

  Zero nested inductives, zero `sorry`, zero `axiom`, zero `partial`/`unsafe`.
-/

import pcb.lean.Run

namespace Pcb
noncomputable section

/-! ## 1. Type Table & `contains_token` -/

/-- Fuel-bounded structural token containment over topological `types : Radix TyShape`. -/
def containsTokenFuel (fuel : Nat) (types : Radix TyShape) (linear : Nat) (ty : TyIx) : Bool :=
  @Nat.rec (fun _ => TyIx → Bool)
    (fun t => bitsTest linear t)
    (fun _ ih t =>
      match types.get t with
      | none => false
      | some shape =>
        match shape with
        | .Unit | .Bool | .Word _ | .Ptr | .Fn => false
        | .Tok => true
        | .Param _ => bitsTest linear t
        | .Arr elem _ => ih elem
        | .Slice elem => ih elem
        | .Agg fields => fields.any ih)
    fuel ty

/-- Kernel-evaluated linearity test over the literal type table. -/
@[inline] def contains_token (types : Radix TyShape) (linear : Nat) (ty : TyIx) : Bool :=
  containsTokenFuel (ty + 1) types linear ty

/-- Check that every index in `fields : Radix TyIx` is strictly below `ty` (O(|fields|)). -/
@[inline] def allFieldsBelow (ty : TyIx) (fields : Radix TyIx) : Bool :=
  fields.all (fun f => natBlt f ty)

/-- Check whether any `fTy ∈ fields : Radix TyIx` is marked linear in `linear`. -/
@[inline] def anyLinearField (linear : Nat) (fields : Radix TyIx) : Bool :=
  fields.any (fun f => bitsTest linear f)

/-- Validate entry `ty` of `types : Radix TyShape` against topological order and `linear` bitset. -/
def wfTypeEntry (types : Radix TyShape) (linear : Nat) (ty : TyIx) : Bool :=
  match types.get ty with
  | none => false
  | some shape =>
    let linBit := bitsTest linear ty
    let shapeOk :=
      match shape with
      | .Unit | .Bool | .Word _ | .Ptr | .Fn => !linBit
      | .Tok => linBit
      | .Param _ => true
      | .Arr elem _ => natBlt elem ty && !bitsTest linear elem && !linBit
      | .Slice elem => natBlt elem ty && !bitsTest linear elem && !linBit
      | .Agg fields =>
        allFieldsBelow ty fields && Bool.beq linBit (anyLinearField linear fields)
    shapeOk && Bool.beq linBit (contains_token types linear ty)

def wfTypesAux (types : Radix TyShape) (linear : Nat) (n : Nat) : Bool :=
  allNatBelow n (wfTypeEntry types linear)

/-- Check that `types` is dense (`0..types.size-1`), topologically ordered, and agrees with `linear`. -/
def wfTypes (types : Radix TyShape) (linear : Nat) : Bool :=
  wfTypesAux types linear types.size

/-! ### Cross-Function Linear Structural Type Compatibility -/

/-- Check that passing a value of `tyA` (in table `tA, linA`) into a slot of `tyB` (in `tB, linB`)
    preserves recursive non-token typing on all non-linear subfields (direct `@Nat.rec`). -/
def typesCompatibleFuel (fuel : Nat)
    (tA : Radix TyShape) (linA : Nat) (tyA : TyIx)
    (tB : Radix TyShape) (linB : Nat) (tyB : TyIx) : Bool :=
  @Nat.rec (fun _ => TyIx → TyIx → Bool)
    (fun _ _ => false)
    (fun _ ih a b =>
      match natBlt a tA.size && natBlt b tB.size with
      | false => false
      | true =>
        match bitsTest linA a, bitsTest linB b with
        | false, false => true
        | false, true =>
          match tB.get b with
          | some (.Param _) => true
          | _ => false
        | true, false => false
        | true, true =>
          match tA.get a, tB.get b with
          | _, some (.Param _) => true
          | some .Tok, some .Tok => true
          | some (.Agg fsA), some (.Agg fsB) =>
            Nat.beq fsA.size fsB.size && Radix.zipAll ih fsA fsB
          | _, _ => false)
    fuel tyA tyB

@[inline] def typesCompatibleRadix
    (fuel : Nat) (tA : Radix TyShape) (linA : Nat) (fsA : Radix TyIx)
    (tB : Radix TyShape) (linB : Nat) (fsB : Radix TyIx) : Bool :=
  Radix.zipAll (fun a b => typesCompatibleFuel fuel tA linA a tB linB b) fsA fsB

@[inline] def typesCompatible
    (tA : Radix TyShape) (linA : Nat) (tyA : TyIx)
    (tB : Radix TyShape) (linB : Nat) (tyB : TyIx) : Bool :=
  typesCompatibleFuel (tyA + tyB + 1) tA linA tyA tB linB tyB

def typesCompatiblePairwise
    (tA : Radix TyShape) (linA : Nat) : List TyIx → Radix TyShape → Nat → List TyIx → Bool
  | [], _, _, [] => true
  | a :: as_, tB, linB, b :: bs =>
    match typesCompatible tA linA a tB linB b with
    | false => false
    | true => typesCompatiblePairwise tA linA as_ tB linB bs
  | _, _, _, _ => false

/-! ## 2. `(SurfTag, Ty)` -> `PrimKey` Derivation & Folded Literal Checks -/

/-- Derive the unique `PrimKey` from `(SurfTag, primary operand TyShape)`. -/
def t9DeriveKey (tag : SurfTag) (arg0Shape : Option TyShape) : Option PrimKey :=
  match tag, arg0Shape with
  | .OpArith b sg, some (.Word w) => some (.ArithChk b sg w)
  | .FoldedArith b sg, some (.Word w) =>
    match b with
    | .Div | .Rem | .Shl | .Shr => some (.ArithFolded b sg w)
    | _ => none
  | .MethodWrap b sg, some (.Word w) =>
    match b with
    | .Add | .Sub | .Mul | .Shl | .Shr => some (.ArithWrap b sg w)
    | _ => none
  | .OpBitwise b, some (.Word w) =>
    match b with
    | .And | .Or | .Xor => some (.Bitwise b w)
    | _ => none
  | .OpCmp rel sg, some (.Word w) => some (.Cmp rel sg w)
  | .CastAs sg wTo, some (.Word wFrom) =>
    if Nat.ble wFrom.bits wTo.bits then some (.Widen sg wFrom wTo) else none
  | .MethodTrunc wTo, some (.Word wFrom) =>
    if Nat.ble wTo.bits wFrom.bits then some (.Trunc wFrom wTo) else none
  | .MethodNarrow sgFrom sgTo wTo, some (.Word wFrom) =>
    some (.Narrow sgFrom wFrom sgTo wTo)
  | .OpBitNot, some (.Word w) => some (.BitNot w)
  | .OpBoolNot, some .Bool => some .BoolNot
  | .CondSelect, some .Bool => some .Select
  | .AggMake, _ => some .AggMake
  | .AggGet, some (.Agg _) => some .AggGet
  | .AggTake, some (.Agg _) => some .AggTake
  | .AggTag, some (.Agg _) => some .AggTag
  | .AggSetField, some (.Agg _) => some .AggSetField
  | .ArrSplat, _ => some .ArrSplat
  | .SubscriptIdx, some (.Arr _ _) => some .IdxChk
  | .SubscriptIdx, some (.Slice _) => some .IdxChk
  | .SubscriptUpd, some (.Arr _ _) => some .UpdChk
  | .MethodGetUnchecked, some (.Arr _ _) => some .IdxUnchecked
  | .MethodGetUnchecked, some (.Slice _) => some .IdxUnchecked
  | .MethodSetUnchecked, some (.Arr _ _) => some .UpdUnchecked
  | .MethodLen, some (.Arr _ _) => some .SliceLen
  | .MethodLen, some (.Slice _) => some .SliceLen
  | .RangeSubSlice, some (.Arr _ _) => some .SubSlice
  | .RangeSubSlice, some (.Slice _) => some .SubSlice
  | .PtrLoad, some .Ptr => some .PtrLoad
  | .PtrStore, some .Ptr => some .PtrStore
  | .PtrOffset, some .Ptr => some .PtrAdd
  | .TokManip tp, some .Tok => some (.TokManip tp)
  | .TokSliceOf, some .Ptr => some .TokSliceOf
  | .FnVal, none => some .FnVal
  | .ExtCall k, _ => some (.ExtOp k)
  | _, _ => none

/-- Verify that `op: CoreOp` matches the derived `PrimKey`, and that `Wrap`, `Trunc`,
    `IndexU`, and `UpdateU` carry that exact `PrimKey` (pure `Bool` comparison). -/
def opMatchesPrimKey (op : CoreOp) (derived : PrimKey) : Bool :=
  match op, derived with
  | .Wrap b w pk, .ArithWrap b2 _ w2 =>
    Bin.beq b b2 && W.beq w w2 && PrimKey.beq pk derived
  | .Wrap b w pk, .ArithFolded b2 _ w2 =>
    Bin.beq b b2 && W.beq w w2 && PrimKey.beq pk derived
  | .Wrap b w pk, .ArithChk b2 _ w2 =>
    (match b with | .Div | .Rem | .Shl | .Shr => true | _ => false) &&
    Bin.beq b b2 && W.beq w w2 && PrimKey.beq pk derived
  | .Wrap b w pk, .Bitwise b2 w2 =>
    Bin.beq b b2 && W.beq w w2 && PrimKey.beq pk derived
  | .Chk b sg w, .ArithChk b2 sg2 w2 =>
    Bin.beq b b2 && Sg.beq sg sg2 && W.beq w w2
  | .Cmp rel sg w, .Cmp rel2 sg2 w2 =>
    CmpRel.beq rel rel2 && Sg.beq sg sg2 && W.beq w w2
  | .Widen sg w1 w2, .Widen sg' w1' w2' =>
    Sg.beq sg sg' && W.beq w1 w1' && W.beq w2 w2'
  | .Trunc w1 w2 pk, .Trunc w1' w2' =>
    W.beq w1 w1' && W.beq w2 w2' && PrimKey.beq pk derived
  | .Narrow sg1 w1 sg2 w2, .Narrow sg1' w1' sg2' w2' =>
    Sg.beq sg1 sg1' && W.beq w1 w1' && Sg.beq sg2 sg2' && W.beq w2 w2'
  | .Not w, .BitNot w2 => W.beq w w2
  | .BNot, .BoolNot => true
  | .Select, .Select => true
  | .Make _ _, .AggMake => true
  | .Get _, .AggGet => true
  | .Take _, .AggTake => true
  | .Tag, .AggTag => true
  | .SetField _, .AggSetField => true
  | .ArrSplat _, .ArrSplat => true
  | .Index, .IdxChk => true
  | .Update, .UpdChk => true
  | .IndexU pk, .IdxUnchecked => PrimKey.beq pk derived
  | .UpdateU pk, .UpdUnchecked => PrimKey.beq pk derived
  | .Len, .SliceLen => true
  | .SubSlice, .SubSlice => true
  | .Load _, .PtrLoad => true
  | .Store _, .PtrStore => true
  | .PtrAdd _, .PtrAdd => true
  | .TokOp tp, .TokManip tp2 => TokPrim.beq tp tp2
  | .SliceOf _, .TokSliceOf => true
  | .FnRef _, .FnVal => true
  | .Ext k, .ExtOp k2 => OpKey.beq k k2
  | _, _ => false

/-- Re-verify constant-folded `Wrap(Div)`, `Wrap(Rem)`, `Wrap(Shl)`, and `Wrap(Shr)`:
    divisor / shift amount must be a `Lit` that satisfies the check. -/
def wfFoldedWrap {Wo : Oracle} {X : Exts}
    (op : CoreOp) (args : List (Opnd (CoreD Wo X))) : Bool :=
  match op with
  | .Wrap .Div w pk | .Wrap .Rem w pk =>
    match args with
    | [lhs, .Lit (.Word wR rhs)] =>
      W.beq wR w && natBlt rhs w.modulus && !Nat.beq rhs 0 &&
      (match pk.isSigned with
       | false => true
       | true =>
         !Nat.beq rhs (w.modulus - 1) ||
         (match lhs with
          | .Lit (.Word wL lhsN) => W.beq wL w && natBlt lhsN w.modulus && !Nat.beq lhsN w.half
          | _ => false))
    | _ => false
  | .Wrap .Shl w (.ArithFolded _ _ _) | .Wrap .Shr w (.ArithFolded _ _ _)
  | .Wrap .Shl w (.ArithChk _ _ _)    | .Wrap .Shr w (.ArithChk _ _ _) =>
    match args with
    | [_, .Lit (.Word wR amt)] => natBlt amt wR.modulus && natBlt amt w.bits
    | _ => false
  | _ => true

/-! ## 3. Literal Range Checks (`n < 2^w`), Operand Bounds & Linearity -/

/- Literal well-formedness: word values `< 2^w`, pointers `< 2^64`, valid `Fn` targets,
   and ZERO conjured tokens inside `Opnd.Lit`! -/
mutual

def wfLitVal {Wo : Oracle} {X : Exts} (p : Prog (CoreD Wo X)) : Val → Bool
  | .Unit => true
  | .Bool _ => true
  | .Word w n => natBlt n w.modulus
  | .Ptr addr => natBlt addr W.W64.modulus
  | .Fn fid => (p.funs.get fid).isSome
  | .Tok _ => false
  | .Agg _ fields => wfLitValRadix p fields
  | .Arr elems => wfLitValRadix p elems

def wfLitValRadix {Wo : Oracle} {X : Exts} (p : Prog (CoreD Wo X)) : ValRadix → Bool
  | .empty => true
  | .leaf v => wfLitVal p v
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    wfLitValRadix p c0 && wfLitValRadix p c1 && wfLitValRadix p c2 && wfLitValRadix p c3 &&
    wfLitValRadix p c4 && wfLitValRadix p c5 && wfLitValRadix p c6 && wfLitValRadix p c7 &&
    wfLitValRadix p c8 && wfLitValRadix p c9 && wfLitValRadix p c10 && wfLitValRadix p c11 &&
    wfLitValRadix p c12 && wfLitValRadix p c13 && wfLitValRadix p c14 && wfLitValRadix p c15

end

/-- Match a literal `Val` against an expected `TyIx` in `types` (requiring `!bitsTest linear ty`). -/
def litMatchesTy (types : Radix TyShape) (linear : Nat) (v : Val) (ty : TyIx) : Bool :=
  if bitsTest linear ty then false
  else
    match types.get ty, v with
    | some .Unit, .Unit => true
    | some .Bool, .Bool _ => true
    | some (.Word w1), .Word w2 _ => W.beq w1 w2
    | some .Ptr, .Ptr _ => true
    | some .Fn, .Fn _ => true
    | some (.Agg fs), .Agg _ fields => Nat.beq fs.size fields.size
    | some (.Arr _ n), .Arr elems => Nat.beq n elems.size
    | some (.Slice _), .Arr _ => true
    | _, _ => false

/-- Infer primary `TyShape` of a resolved operand for derivation. -/
inductive OpndKind : Type where
  | slot : TyIx → TyShape → OpndKind
  | lit  : Val → OpndKind

def opndPrimaryShape : OpndKind → Option TyShape
  | .slot _ sh => some sh
  | .lit .Unit => some .Unit
  | .lit (.Bool _) => some .Bool
  | .lit (.Word w _) => some (.Word w)
  | .lit (.Ptr _) => some .Ptr
  | .lit (.Fn _) => some .Fn
  | .lit _ => none

def opndMatchesTy (types : Radix TyShape) (linear : Nat) (ok : OpndKind) (ty : TyIx) : Bool :=
  match ok with
  | .slot sTy _ => Nat.beq sTy ty
  | .lit v => litMatchesTy types linear v ty

def opndsMatchTys (types : Radix TyShape) (linear : Nat) : List OpndKind → List TyIx → Bool
  | [], [] => true
  | ok :: oks, ty :: tys =>
    match opndMatchesTy types linear ok ty with
    | false => false
    | true => opndsMatchTys types linear oks tys
  | _, _ => false

/-- Match operand list `argKinds` sequentially against `fieldTys : Radix TyIx` at `idx, idx+1, ...`. -/
def opndsMatchRadixTys (types : Radix TyShape) (linear : Nat) (fieldTys : Radix TyIx)
    (idx : Nat) (oks : List OpndKind) : Bool :=
  @List.rec OpndKind (fun _ => Nat → Bool)
    (fun i => Nat.beq i fieldTys.size)
    (fun ok _ ih i =>
      match fieldTys.get i with
      | none => false
      | some fTy =>
        match opndMatchesTy types linear ok fTy with
        | false => false
        | true => ih (i + 1))
    oks idx

/-- Check one operand against closed-block bounds, `deadSlots` single-use / consumed-update state,
    and update `(liveLin, deadSlots)` (`forceConsume` marks non-linear `SetField`/`Update` targets dead). -/
def wfConsumeOpnd {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (types : Radix TyShape)
    (numParams numRes : Nat) (slotTys : Radix TyIx) (isLin : Nat)
    (forceConsume : Bool) (liveLin deadSlots : Nat)
    (opnd : Opnd (CoreD Wo X)) : Option (OpndKind × Nat × Nat) :=
  match opnd with
  | .Param k =>
    if natBlt k numParams && !bitsTest deadSlots k then
      match slotTys.get k with
      | none => none
      | some ty =>
        match types.get ty with
        | none => none
        | some sh =>
          let lin := bitsTest isLin k
          let liveLin' := match lin with | true => bitsClear liveLin k | false => liveLin
          let dead' := match lin || forceConsume with | true => bitsSet deadSlots k | false => deadSlots
          some (.slot ty sh, liveLin', dead')
    else none
  | .Res k =>
    let slot := numParams + k
    if natBlt k numRes && !bitsTest deadSlots slot then
      match slotTys.get slot with
      | none => none
      | some ty =>
        match types.get ty with
        | none => none
        | some sh =>
          let lin := bitsTest isLin slot
          let liveLin' := match lin with | true => bitsClear liveLin slot | false => liveLin
          let dead' := match lin || forceConsume with | true => bitsSet deadSlots slot | false => deadSlots
          some (.slot ty sh, liveLin', dead')
    else none
  | .Lit v =>
    if wfLitVal p v && !valHasTokBool v then
      some (.lit v, liveLin, deadSlots)
    else none

/-- Consume a list of operands left-to-right (`consumeFirst = true` for `SetField`/`Update`/`UpdateU`). -/
def wfConsumeOpnds {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (types : Radix TyShape)
    (numParams numRes : Nat) (slotTys : Radix TyIx) (isLin : Nat)
    (consumeFirst : Bool) (liveLin deadSlots : Nat) :
    List (Opnd (CoreD Wo X)) → Option (List OpndKind × Nat × Nat)
  | [] => some ([], liveLin, deadSlots)
  | o :: os =>
    match wfConsumeOpnd p types numParams numRes slotTys isLin consumeFirst liveLin deadSlots o with
    | none => none
    | some (ok, live1, dead1) =>
      match wfConsumeOpnds p types numParams numRes slotTys isLin false live1 dead1 os with
      | none => none
      | some (oks, live2, dead2) => some (ok :: oks, live2, dead2)

/-! ## 4. Core Operation Typing & `sites` Coverage -/

/-- Whether a `CoreOp` is a checked trapping operation requiring an entry in `fd.sites`. -/
def coreOpNeedsSite : CoreOp → Bool
  | .Chk _ _ _ => true
  | .Narrow _ _ _ _ => true
  | .Index => true
  | .Update => true
  | .SubSlice => true
  | _ => false

def allNonLinear (types : Radix TyShape) (linear : Nat) : List TyIx → Bool
  | [] => true
  | ty :: tys =>
    if natBlt ty types.size && !bitsTest linear ty then allNonLinear types linear tys else false

def allOpndsNonLinear (types : Radix TyShape) (linear : Nat) : List OpndKind → Bool
  | [] => true
  | .slot ty _ :: rest =>
    if natBlt ty types.size && !bitsTest linear ty then allOpndsNonLinear types linear rest else false
  | .lit _ :: rest => allOpndsNonLinear types linear rest

/-- Check slot arity, operand types, result types, `PrimKey` derivation, and folded literal bounds
    for a single `Tagged` Core operation. -/
def wfCoreOp {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (spec : FunSpec)
    (tagged : Tagged) (rawArgs : List (Opnd (CoreD Wo X)))
    (argKinds : List OpndKind) (resTys : List TyIx) : Bool :=
  let types := spec.types
  let linear := spec.linear
  let arg0Sh := match argKinds with | ok :: _ => opndPrimaryShape ok | [] => none
  match t9DeriveKey tagged.tag arg0Sh with
  | none => false
  | some derivedKey =>
    if !opMatchesPrimKey tagged.op derivedKey || !wfFoldedWrap tagged.op rawArgs then false
    else
      match tagged.op with
      | .Wrap b w _ | .Chk b _ w =>
        match argKinds, resTys with
        | [a1, a2], [rTy] =>
          match types.get rTy, opndPrimaryShape a1, opndPrimaryShape a2 with
          | some (.Word wr), some (.Word w1), some (.Word w2) =>
            W.beq wr w && W.beq w1 w &&
            (match b with | .Shl | .Shr => true | _ => W.beq w2 w)
          | _, _, _ => false
        | _, _ => false
      | .Cmp _ _ w =>
        match argKinds, resTys with
        | [a1, a2], [rTy] =>
          match types.get rTy, opndPrimaryShape a1, opndPrimaryShape a2 with
          | some .Bool, some (.Word w1), some (.Word w2) => W.beq w1 w && W.beq w2 w
          | _, _, _ => false
        | _, _ => false
      | .Widen _ wFrom wTo =>
        match argKinds, resTys with
        | [a1], [rTy] =>
          Nat.ble wFrom.bits wTo.bits &&
          match types.get rTy, opndPrimaryShape a1 with
          | some (.Word wr), some (.Word w1) => W.beq wr wTo && W.beq w1 wFrom
          | _, _ => false
        | _, _ => false
      | .Trunc wFrom wTo _ =>
        match argKinds, resTys with
        | [a1], [rTy] =>
          Nat.ble wTo.bits wFrom.bits &&
          match types.get rTy, opndPrimaryShape a1 with
          | some (.Word wr), some (.Word w1) => W.beq wr wTo && W.beq w1 wFrom
          | _, _ => false
        | _, _ => false
      | .Narrow _ wFrom _ wTo =>
        match argKinds, resTys with
        | [a1], [rTy] =>
          match types.get rTy, opndPrimaryShape a1 with
          | some (.Word wr), some (.Word w1) => W.beq wr wTo && W.beq w1 wFrom
          | _, _ => false
        | _, _ => false
      | .Not w =>
        match argKinds, resTys with
        | [a1], [rTy] =>
          match types.get rTy, opndPrimaryShape a1 with
          | some (.Word wr), some (.Word w1) => W.beq wr w && W.beq w1 w
          | _, _ => false
        | _, _ => false
      | .BNot =>
        match argKinds, resTys with
        | [a1], [rTy] =>
          match types.get rTy, opndPrimaryShape a1 with
          | some .Bool, some .Bool => true
          | _, _ => false
        | _, _ => false
      | .Select =>
        match argKinds, resTys with
        | [ac, av1, av2], [rTy] =>
          natBlt rTy types.size &&
          (match opndPrimaryShape ac with | some .Bool => true | _ => false) &&
          opndMatchesTy types linear av1 rTy &&
          opndMatchesTy types linear av2 rTy
        | _, _ => false
      | .Make aggTy _ =>
        match resTys with
        | [rTy] =>
          Nat.beq aggTy rTy && natBlt aggTy types.size &&
          match types.get aggTy with
          | some (.Agg fieldTys) => opndsMatchRadixTys types linear fieldTys 0 argKinds
          | _ => false
        | _ => false
      | .Get idx =>
        match argKinds, resTys with
        | [.slot aggTy (.Agg fieldTys)], [rTy] =>
          !bitsTest linear aggTy &&
          match fieldTys.get idx with
          | some fTy => Nat.beq fTy rTy
          | none => false
        | _, _ => false
      | .Take idx =>
        match argKinds, resTys with
        | [.slot aggTy (.Agg fieldTys)], [rFieldTy, rAggTy] =>
          bitsTest linear aggTy && Nat.beq aggTy rAggTy &&
          match fieldTys.get idx with
          | some fTy => Nat.beq fTy rFieldTy
          | none => false
        | _, _ => false
      | .Tag =>
        match argKinds, resTys with
        | [a1], [rTy] =>
          match types.get rTy, opndPrimaryShape a1 with
          | some (.Word .W64), some (.Agg _) => true
          | _, _ => false
        | _, _ => false
      | .SetField idx =>
        match argKinds, resTys with
        | [.slot aggTy (.Agg fieldTys), aVal], [rTy] =>
          Nat.beq aggTy rTy &&
          match fieldTys.get idx with
          | some fTy => opndMatchesTy types linear aVal fTy
          | none => false
        | _, _ => false
      | .ArrSplat n =>
        match argKinds, resTys with
        | [aElem], [rTy] =>
          Nat.ble n 16 &&
          match types.get rTy with
          | some (.Arr elemTy arrLen) =>
            Nat.beq arrLen n && !bitsTest linear elemTy && opndMatchesTy types linear aElem elemTy
          | _ => false
        | _, _ => false
      | .Index | .IndexU _ =>
        match argKinds, resTys with
        | [aArr, aIdx], [rTy] =>
          (match opndPrimaryShape aIdx with | some (.Word .W64) => true | _ => false) &&
          match opndPrimaryShape aArr with
          | some (.Arr elemTy _) | some (.Slice elemTy) =>
            !bitsTest linear elemTy && Nat.beq elemTy rTy
          | _ => false
        | _, _ => false
      | .Update | .UpdateU _ =>
        match argKinds, resTys with
        | [.slot arrTy (.Arr elemTy _), aIdx, aVal], [rTy] =>
          Nat.beq arrTy rTy && !bitsTest linear elemTy &&
          (match opndPrimaryShape aIdx with | some (.Word .W64) => true | _ => false) &&
          opndMatchesTy types linear aVal elemTy
        | _, _ => false
      | .Len =>
        match argKinds, resTys with
        | [aArr], [rTy] =>
          (match types.get rTy with | some (.Word .W64) => true | _ => false) &&
          match opndPrimaryShape aArr with
          | some (.Arr _ _) | some (.Slice _) => true
          | _ => false
        | _, _ => false
      | .SubSlice =>
        match argKinds, resTys with
        | [aArr, aLo, aHi], [rTy] =>
          (match opndPrimaryShape aLo, opndPrimaryShape aHi with
           | some (.Word .W64), some (.Word .W64) => true | _, _ => false) &&
          match opndPrimaryShape aArr, types.get rTy with
          | some (.Arr elemTy _), some (.Slice rElem) => Nat.beq elemTy rElem && !bitsTest linear elemTy
          | some (.Slice elemTy), some (.Slice rElem) => Nat.beq elemTy rElem && !bitsTest linear elemTy
          | _, _ => false
        | _, _ => false
      | .Load valTy =>
        match argKinds, resTys with
        | [aPtr, .slot tokTy .Tok], [rValTy, rTokTy] =>
          (match opndPrimaryShape aPtr with | some .Ptr => true | _ => false) &&
          natBlt valTy types.size && !bitsTest linear valTy &&
          Nat.beq valTy rValTy && Nat.beq tokTy rTokTy && bitsTest linear rTokTy
        | _, _ => false
      | .Store valTy =>
        match argKinds, resTys with
        | [aPtr, aVal, .slot tokTy .Tok], [rTokTy] =>
          (match opndPrimaryShape aPtr with | some .Ptr => true | _ => false) &&
          natBlt valTy types.size && opndMatchesTy types linear aVal valTy &&
          Nat.beq tokTy rTokTy && bitsTest linear rTokTy
        | _, _ => false
      | .PtrAdd _ =>
        match argKinds, resTys with
        | [aPtr, aOff], [rTy] =>
          match opndPrimaryShape aPtr, opndPrimaryShape aOff, types.get rTy with
          | some .Ptr, some (.Word .W64), some .Ptr => true
          | _, _, _ => false
        | _, _ => false
      | .TokOp tp =>
        match tp, argKinds, resTys with
        | .Split _, [.slot t1 .Tok], [r1, r2] =>
          Nat.beq t1 r1 && Nat.beq t1 r2 && bitsTest linear r1
        | .Join, [.slot t1 .Tok, .slot t2 .Tok], [r1] =>
          Nat.beq t1 t2 && Nat.beq t1 r1 && bitsTest linear r1
        | .Take _, [.slot t1 .Tok], [r1, r2] =>
          Nat.beq t1 r1 && Nat.beq t1 r2 && bitsTest linear r1
        | .PutElem _, [.slot t1 .Tok, .slot t2 .Tok], [r1] =>
          Nat.beq t1 t2 && Nat.beq t1 r1 && bitsTest linear r1
        | .Freeze, [.slot t1 .Tok], [r1] =>
          Nat.beq t1 r1 && bitsTest linear r1
        | .Thaw, [.slot t1 .Tok], [r1] =>
          Nat.beq t1 r1 && bitsTest linear r1
        | _, _, _ => false
      | .SliceOf elemTy =>
        match argKinds, resTys with
        | [aPtr, .slot tokTy .Tok], [rSliceTy, rTokTy] =>
          (match opndPrimaryShape aPtr with | some .Ptr => true | _ => false) &&
          !bitsTest linear elemTy && Nat.beq tokTy rTokTy && bitsTest linear rTokTy &&
          match types.get rSliceTy with
          | some (.Slice sElem) => Nat.beq sElem elemTy
          | _ => false
        | _, _ => false
      | .FnRef fid =>
        match argKinds, resTys with
        | [], [rTy] =>
          (p.funs.get fid).isSome &&
          match types.get rTy with | some .Fn => true | _ => false
        | _, _ => false
      | .Ext opKey =>
        (spec.exts.get opKey).isSome &&
        allOpndsNonLinear types linear argKinds &&
        allNonLinear types linear resTys

/-! ## 5. Sites Map, Token-Returning Extern Freshness & Call Compatibility -/

/-- Maximum block ID in `blocks` (+ 1) for sizing fixed-depth per-block `Radix` maps. -/
def maxBlockIdPlus1 {D : Dialect} (blocks : Tree Nat (Block D)) : Nat :=
  blocks.fold 0 (fun m blkId _ => if natBlt blkId m then m else blkId + 1)

/-- Verify producer-emitted `fd.spec.sitesMap : Radix Nat` covers every site in `fd.sites`
    in one O(|sites| log |blocks|) pass with zero in-kernel `Radix` construction. -/
def checkSitesMap {Wo : Oracle} {X : Exts} (fd : Fun (CoreD Wo X)) : Bool :=
  fd.sites.all (fun _ pt =>
    match fd.blocks.getNat pt.blk with
    | none => false
    | some blk =>
      Nat.ble pt.«at» blk.body.length &&
      match fd.spec.sitesMap.get pt.blk with
      | none => false
      | some mask => bitsTest mask pt.«at»)

@[inline] def hasSite (sitesMap : Radix Nat) (blkId atIdx : Nat) : Bool :=
  match sitesMap.get blkId with
  | none => false
  | some mask => bitsTest mask atIdx

/- Syntactic check for `SpecOp.FreshTok` in `CoreExpr` / `CoreExprs`. -/
mutual

def exprHasFreshTok : CoreExpr → Bool
  | .Val _ | .Old _ | .Result _ => false
  | .Call _ args => exprsHaveFreshTok args
  | .Op op args =>
    match op with
    | .FreshTok => true
    | _ => exprsHaveFreshTok args

def exprsHaveFreshTok : CoreExprs → Bool
  | .nil => false
  | .cons e es =>
    match exprHasFreshTok e with
    | true => true
    | false => exprsHaveFreshTok es

end

def contractHasFreshness (c : Contract) : Bool :=
  c.post.any (fun cl => exprHasFreshTok cl.expr)

/-- Every token-returning extern must carry a `FreshTok` freshness clause in `post`. -/
def wfExternSig (_ : ExternId) (sig : ExternSig) : Bool :=
  if sig.returnsToken then contractHasFreshness sig.contract else true

def wfExterns (externs : Tree ExternId ExternSig) : Bool :=
  externs.all wfExternSig

/-- Check whether operand list `argKinds` is compatible with callee parameter types `calleeParams`. -/
def callArgsCompatible
    (callerTypes : Radix TyShape) (callerLin : Nat) :
    List OpndKind → Radix TyShape → Nat → List TyIx → Bool
  | [], _, _, [] => true
  | (.slot aTy _) :: as_, cTypes, cLin, pTy :: ps =>
    if typesCompatible callerTypes callerLin aTy cTypes cLin pTy then
      callArgsCompatible callerTypes callerLin as_ cTypes cLin ps
    else false
  | (.lit _) :: as_, cTypes, cLin, pTy :: ps =>
    let ok :=
      if bitsTest cLin pTy then
        match cTypes.get pTy with | some (.Param _) => true | _ => false
      else natBlt pTy cTypes.size
    if ok then callArgsCompatible callerTypes callerLin as_ cTypes cLin ps else false
  | _, _, _, _ => false

/-- Bind instruction result types into `(slotTys, isLin, liveLin)`. -/
def wfBindResults (types : Radix TyShape) (specLin slotDepth : Nat) :
    Nat → List TyIx → Radix TyIx → Nat → Nat → Option (Nat × Radix TyIx × Nat × Nat)
  | slot, [], slotTys, isLin, liveLin => some (slot, slotTys, isLin, liveLin)
  | slot, ty :: tys, slotTys, isLin, liveLin =>
    if natBlt ty types.size then
      let slotTys' := slotTys.putDepth slotDepth slot ty
      let lin := bitsTest specLin ty
      let isLin' := match lin with | true => bitsSet isLin slot | false => isLin
      let liveLin' := match lin with | true => bitsSet liveLin slot | false => liveLin
      wfBindResults types specLin slotDepth (slot + 1) tys slotTys' isLin' liveLin'
    else none

/-- Compute final `(totalSlots, slotTys, isLin)` of `blk` via `wfBindResults` (matching `wfBlock`/`wfInsts`). -/
def blockFinalSlotTysAux {Wo : Oracle} {X : Exts}
    (types : Radix TyShape) (specLin slotDepth : Nat) :
    Nat → Radix TyIx → Nat → List (Inst (CoreD Wo X) × List TyIx) → Option (Nat × Radix TyIx × Nat)
  | cur, sTys, isLin, [] => some (cur, sTys, isLin)
  | cur, sTys, isLin, (_, rTys) :: rest =>
    match wfBindResults types specLin slotDepth cur rTys sTys isLin 0 with
    | none => none
    | some (cur', sTys', isLin', _) => blockFinalSlotTysAux types specLin slotDepth cur' sTys' isLin' rest

def blockFinalSlotTys {Wo : Oracle} {X : Exts}
    (spec : FunSpec) (blk : Block (CoreD Wo X)) : Option (Nat × Radix TyIx × Nat) :=
  let total := blk.params.length + countBlockRes blk.body
  let d := Radix.depthFor total
  match wfBindResults spec.types spec.linear d 0 blk.params .empty 0 0 with
  | none => none
  | some (_, slotTys0, isLin0, _) =>
    blockFinalSlotTysAux spec.types spec.linear d blk.params.length slotTys0 isLin0 blk.body

/-- Check whether a block's `Return` terminator mentions any linear slot. -/
def blockHasLinearReturn {Wo : Oracle} {X : Exts}
    (spec : FunSpec) (blk : Block (CoreD Wo X)) : Bool :=
  match blk.term with
  | .Return retOpnds =>
    match blockFinalSlotTys spec blk with
    | none => true
    | some (_, _, finalIsLin) =>
      retOpnds.any (fun o =>
        match o with
        | .Param k => bitsTest finalIsLin k
        | .Res k => bitsTest finalIsLin (blk.params.length + k)
        | .Lit _ => false)
  | _ => false

/-- Whether any `Return` block in `fd` returns a linear slot. -/
def fnHasLinearReturn {Wo : Oracle} {X : Exts} (fd : Fun (CoreD Wo X)) : Bool :=
  fd.blocks.any (fun _ blk => blockHasLinearReturn fd.spec blk)

def canAcceptNonLinear (types : Radix TyShape) (linear : Nat) (ty : TyIx) : Bool :=
  natBlt ty types.size &&
  if bitsTest linear ty then
    match types.get ty with | some (.Param _) => true | _ => false
  else true

def allCanAcceptNonLinear (types : Radix TyShape) (linear : Nat) : List TyIx → Bool
  | [] => true
  | ty :: tys =>
    if canAcceptNonLinear types linear ty then allCanAcceptNonLinear types linear tys else false

def checkReturnOpndsCompat {Wo : Oracle} {X : Exts}
    (numParams totalSlots : Nat) (sEnv : Radix TyIx)
    (calleeSpec : FunSpec) (callerTypes : Radix TyShape) (callerLin : Nat) :
    List (Opnd (CoreD Wo X)) → List TyIx → Bool
  | [], [] => true
  | o :: os, rTy :: rs =>
    let ok :=
      match o with
      | .Param k =>
        if natBlt k numParams then
          match sEnv.get k with
          | some cTy => typesCompatible calleeSpec.types calleeSpec.linear cTy callerTypes callerLin rTy
          | none => false
        else false
      | .Res k =>
        if natBlt (numParams + k) totalSlots then
          match sEnv.get (numParams + k) with
          | some cTy => typesCompatible calleeSpec.types calleeSpec.linear cTy callerTypes callerLin rTy
          | none => false
        else false
      | .Lit _ => canAcceptNonLinear callerTypes callerLin rTy
    if ok then checkReturnOpndsCompat numParams totalSlots sEnv calleeSpec callerTypes callerLin os rs
    else false
  | _, _ => false

/-- Check that every `Return` (and `TailCall`) of `calleeFun` produces types compatible with `resTys`.
    Evaluated over `calleeFun.blocks` via `Tree.all` (no list lookup). -/
def calleeReturnsCompatible {Wo : Oracle} {X : Exts}
    (calleeFun : Fun (CoreD Wo X))
    (callerTypes : Radix TyShape) (callerLin : Nat) (resTys : List TyIx) : Bool :=
  calleeFun.blocks.all (fun _ blk =>
    match blk.term with
    | .Return retOpnds =>
      match blockFinalSlotTys calleeFun.spec blk with
      | none => false
      | some (total, sEnv, _) =>
        checkReturnOpndsCompat blk.params.length total sEnv calleeFun.spec callerTypes callerLin retOpnds resTys
    | .TailCall _ _ =>
      allCanAcceptNonLinear callerTypes callerLin resTys
    | _ => true)

/-- Check callee compatibility directly against `calleeFun` without re-querying `p.funs`. -/
def wfDirectCallFun {Wo : Oracle} {X : Exts}
    (callerSpec : FunSpec) (calleeFun : Fun (CoreD Wo X))
    (argKinds : List OpndKind) (resTys : List TyIx) : Bool :=
  Nat.beq argKinds.length calleeFun.arity &&
  match calleeFun.blocks.getNat calleeFun.entry with
  | none => false
  | some entryBlk =>
    callArgsCompatible callerSpec.types callerSpec.linear argKinds
      calleeFun.spec.types calleeFun.spec.linear entryBlk.params &&
    calleeReturnsCompatible calleeFun callerSpec.types callerSpec.linear resTys

/-- Check direct callee compatibility for `Call (.Direct fid)` (parameters and return types). -/
def wfDirectCall {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (callerSpec : FunSpec)
    (fid : FunId) (argKinds : List OpndKind) (resTys : List TyIx) : Bool :=
  match p.funs.get fid with
  | none => false
  | some calleeFun => wfDirectCallFun callerSpec calleeFun argKinds resTys

/-! ## 6. Block Body, Terminator & Edge Well-Formedness -/

/-- Validate a control-flow edge `(to, args)` from `(liveLin, deadSlots)`, enforcing that
    every live linear slot is consumed (`liveLin' == 0`) along this path! -/
def wfEdge {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fd : Fun (CoreD Wo X))
    (numParams numRes : Nat) (slotTys : Radix TyIx) (isLin liveLin deadSlots : Nat)
    (edge : Edge (CoreD Wo X)) : Bool :=
  match fd.blocks.getNat edge.to with
  | none => false
  | some dstBlk =>
    match wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots edge.args with
    | none => false
    | some (argKinds, liveLin', _) =>
      Nat.beq liveLin' 0 &&
      opndsMatchTys fd.spec.types fd.spec.linear argKinds dstBlk.params

/-- Validate a block terminator after all straight-line instructions have been checked. -/
def wfTerm {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X))
    (sitesMap : Radix Nat) (blkId atIdx numParams numRes : Nat)
    (slotTys : Radix TyIx) (isLin liveLin deadSlots : Nat)
    (term : Term (CoreD Wo X)) : Bool :=
  match term with
  | .Jump edge =>
    wfEdge p fd numParams numRes slotTys isLin liveLin deadSlots edge
  | .Branch cond tEdge fEdge =>
    match wfConsumeOpnd p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots cond with
    | none => false
    | some (condKind, live0, dead0) =>
      (match opndPrimaryShape condKind with | some .Bool => true | _ => false) &&
      wfEdge p fd numParams numRes slotTys isLin live0 dead0 tEdge &&
      wfEdge p fd numParams numRes slotTys isLin live0 dead0 fEdge
  | .Switch scrut casesTree dflt =>
    match wfConsumeOpnd p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots scrut with
    | none => false
    | some (scrutKind, live0, dead0) =>
      let scrutOk :=
        match opndPrimaryShape scrutKind with
        | some (.Word _) | some (.Agg _) => true
        | _ => false
      scrutOk &&
      wfEdge p fd numParams numRes slotTys isLin live0 dead0 dflt &&
      casesTree.all (fun _ e => wfEdge p fd numParams numRes slotTys isLin live0 dead0 e)
  | .TailCall callee argOpnds =>
    hasSite sitesMap blkId atIdx &&
    !fnHasLinearReturn fd &&
    match wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots argOpnds with
    | none => false
    | some (argKinds, liveLin', _) =>
      Nat.beq liveLin' 0 &&
      match callee with
      | .Direct gFid =>
        match p.funs.get gFid with
        | none => false
        | some calleeFun =>
          !fnHasLinearReturn calleeFun &&
          Nat.beq argKinds.length calleeFun.arity &&
          match calleeFun.blocks.getNat calleeFun.entry with
          | none => false
          | some entryBlk =>
            callArgsCompatible fd.spec.types fd.spec.linear argKinds
              calleeFun.spec.types calleeFun.spec.linear entryBlk.params
      | .Extern eid =>
        match p.externs.get eid with
        | none => false
        | some sig => !sig.returnsToken && Nat.beq argKinds.length sig.arity
  | .Return retOpnds =>
    match wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots retOpnds with
    | none => false
    | some (_, liveLin', _) => Nat.beq liveLin' 0
  | .Trap code =>
    hasSite sitesMap blkId atIdx &&
    FunId.beq code.«fun» fid &&
    match fd.sites.getNat code.site with
    | some pt => Pt.beq pt { blk := blkId, «at» := atIdx }
    | none => false

/-- Validate straight-line instructions and terminator of block `blk` via direct `@List.rec`. -/
def wfInsts {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X))
    (sitesMap : Radix Nat) (blkId : Nat) (term : Term (CoreD Wo X))
    (slotDepth numParams : Nat)
    (atIdx numRes : Nat) (slotTys : Radix TyIx) (isLin liveLin deadSlots : Nat)
    (rem : List (Inst (CoreD Wo X) × List TyIx)) : Bool :=
  @List.rec (Inst (CoreD Wo X) × List TyIx)
    (fun _ => Nat → Nat → Radix TyIx → Nat → Nat → Nat → Bool)
    (fun atIdx numRes slotTys isLin liveLin deadSlots =>
      wfTerm p fid fd sitesMap blkId atIdx numParams numRes slotTys isLin liveLin deadSlots term)
    (fun head _ ih atIdx numRes slotTys isLin liveLin deadSlots =>
      match head with
      | (inst, resTys) =>
        match inst with
        | .Op tagged argOpnds =>
          let consumeFirst :=
            match tagged.op with
            | .SetField _ | .Update | .UpdateU _ => true
            | _ => false
          let siteOk := if coreOpNeedsSite tagged.op then hasSite sitesMap blkId atIdx else true
          siteOk &&
          match wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin consumeFirst liveLin deadSlots argOpnds with
          | none => false
          | some (argKinds, live1, dead1) =>
            wfCoreOp p fd.spec tagged argOpnds argKinds resTys &&
            match wfBindResults fd.spec.types fd.spec.linear slotDepth (numParams + numRes) resTys slotTys isLin live1 with
            | none => false
            | some (_, slotTys', isLin', live2) =>
              ih (atIdx + 1) (numRes + resTys.length) slotTys' isLin' live2 dead1
        | .Call callee argOpnds =>
          hasSite sitesMap blkId atIdx &&
          match wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots argOpnds with
          | none => false
          | some (argKinds, live1, dead1) =>
            let callOk :=
              match callee with
              | .Direct gFid => wfDirectCall p fd.spec gFid argKinds resTys
              | .Extern eid =>
                match p.externs.get eid with
                | none => false
                | some sig =>
                  Nat.beq argKinds.length sig.arity &&
                  (if sig.returnsToken then
                     resTys.all (fun ty =>
                       natBlt ty fd.spec.types.size && bitsTest fd.spec.linear ty &&
                       match fd.spec.types.get ty with
                       | some .Tok | some (.Param _) => true
                       | _ => false)
                   else
                     allCanAcceptNonLinear fd.spec.types fd.spec.linear resTys)
            callOk &&
            match wfBindResults fd.spec.types fd.spec.linear slotDepth (numParams + numRes) resTys slotTys isLin live1 with
            | none => false
            | some (_, slotTys', isLin', live2) =>
              ih (atIdx + 1) (numRes + resTys.length) slotTys' isLin' live2 dead1
        | .CallInd fnOpnd argOpnds =>
          hasSite sitesMap blkId atIdx &&
          match wfConsumeOpnd p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots fnOpnd with
          | none => false
          | some (fnKind, live0, dead0) =>
            (match opndPrimaryShape fnKind with | some .Fn => true | _ => false) &&
            match wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false live0 dead0 argOpnds with
            | none => false
            | some (argKinds, live1, dead1) =>
              let allTargetsCompat :=
                p.funs.all (fun _ gFun =>
                  if Nat.beq gFun.arity argKinds.length then
                    wfDirectCallFun fd.spec gFun argKinds resTys
                  else true)
              allTargetsCompat &&
              match wfBindResults fd.spec.types fd.spec.linear slotDepth (numParams + numRes) resTys slotTys isLin live1 with
              | none => false
              | some (_, slotTys', isLin', live2) =>
                ih (atIdx + 1) (numRes + resTys.length) slotTys' isLin' live2 dead1)
    rem atIdx numRes slotTys isLin liveLin deadSlots

theorem wfInsts_nil {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X))
    (sitesMap : Radix Nat) (blkId : Nat) (term : Term (CoreD Wo X))
    (slotDepth numParams atIdx numRes : Nat) (slotTys : Radix TyIx) (isLin liveLin deadSlots : Nat) :
    wfInsts p fid fd sitesMap blkId term slotDepth numParams atIdx numRes slotTys isLin liveLin deadSlots [] =
      wfTerm p fid fd sitesMap blkId atIdx numParams numRes slotTys isLin liveLin deadSlots term := rfl

theorem wfInsts_cons {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X))
    (sitesMap : Radix Nat) (blkId : Nat) (term : Term (CoreD Wo X))
    (slotDepth numParams atIdx numRes : Nat) (slotTys : Radix TyIx) (isLin liveLin deadSlots : Nat)
    (inst : Inst (CoreD Wo X)) (resTys : List TyIx) (rest : List (Inst (CoreD Wo X) × List TyIx)) :
    wfInsts p fid fd sitesMap blkId term slotDepth numParams atIdx numRes slotTys isLin liveLin deadSlots ((inst, resTys) :: rest) =
      (match inst with
       | .Op tagged argOpnds =>
         let consumeFirst :=
           match tagged.op with
           | .SetField _ | .Update | .UpdateU _ => true
           | _ => false
         let siteOk := if coreOpNeedsSite tagged.op then hasSite sitesMap blkId atIdx else true
         siteOk &&
         match wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin consumeFirst liveLin deadSlots argOpnds with
         | none => false
         | some (argKinds, live1, dead1) =>
           wfCoreOp p fd.spec tagged argOpnds argKinds resTys &&
           match wfBindResults fd.spec.types fd.spec.linear slotDepth (numParams + numRes) resTys slotTys isLin live1 with
           | none => false
           | some (_, slotTys', isLin', live2) =>
             wfInsts p fid fd sitesMap blkId term slotDepth numParams
               (atIdx + 1) (numRes + resTys.length) slotTys' isLin' live2 dead1 rest
       | .Call callee argOpnds =>
         hasSite sitesMap blkId atIdx &&
         match wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots argOpnds with
         | none => false
         | some (argKinds, live1, dead1) =>
           let callOk :=
             match callee with
             | .Direct gFid => wfDirectCall p fd.spec gFid argKinds resTys
             | .Extern eid =>
               match p.externs.get eid with
               | none => false
               | some sig =>
                 Nat.beq argKinds.length sig.arity &&
                 (if sig.returnsToken then
                    resTys.all (fun ty =>
                      natBlt ty fd.spec.types.size && bitsTest fd.spec.linear ty &&
                      match fd.spec.types.get ty with
                      | some .Tok | some (.Param _) => true
                      | _ => false)
                  else
                    allCanAcceptNonLinear fd.spec.types fd.spec.linear resTys)
           callOk &&
           match wfBindResults fd.spec.types fd.spec.linear slotDepth (numParams + numRes) resTys slotTys isLin live1 with
           | none => false
           | some (_, slotTys', isLin', live2) =>
             wfInsts p fid fd sitesMap blkId term slotDepth numParams
               (atIdx + 1) (numRes + resTys.length) slotTys' isLin' live2 dead1 rest
       | .CallInd fnOpnd argOpnds =>
         hasSite sitesMap blkId atIdx &&
         match wfConsumeOpnd p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots fnOpnd with
         | none => false
         | some (fnKind, live0, dead0) =>
           (match opndPrimaryShape fnKind with | some .Fn => true | _ => false) &&
           match wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false live0 dead0 argOpnds with
           | none => false
           | some (argKinds, live1, dead1) =>
             let allTargetsCompat :=
               p.funs.all (fun _ gFun =>
                 if Nat.beq gFun.arity argKinds.length then
                   wfDirectCallFun fd.spec gFun argKinds resTys
                 else true)
             allTargetsCompat &&
             match wfBindResults fd.spec.types fd.spec.linear slotDepth (numParams + numRes) resTys slotTys isLin live1 with
             | none => false
             | some (_, slotTys', isLin', live2) =>
               wfInsts p fid fd sitesMap blkId term slotDepth numParams
                 (atIdx + 1) (numRes + resTys.length) slotTys' isLin' live2 dead1 rest) := rfl

/-- Validate a single closed `Block` in `fd`. -/
def wfBlock {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X))
    (sitesMap : Radix Nat) (blkId : Nat) (blk : Block (CoreD Wo X)) : Bool :=
  let totalSlots := blk.params.length + countBlockRes blk.body
  let slotDepth := Radix.depthFor totalSlots
  match wfBindResults fd.spec.types fd.spec.linear slotDepth 0 blk.params .empty 0 0 with
  | none => false
  | some (_, slotTys0, isLin0, liveLin0) =>
    wfInsts p fid fd sitesMap blkId blk.term slotDepth blk.params.length
      0 0 slotTys0 isLin0 liveLin0 0 blk.body

/-! ## 7. Loop `HeadSpec` Cut-Set Acyclicity (O(|B| log |B|) Topological Rank Check) -/

/-- Test whether every outgoing edge of `term` EITHER targets a cut-point in `heads`
    OR strictly decreases the producer-emitted topological rank `topoRank` (O(deg * log |B|), zero `Radix` builds). -/
def termNonHeadSuccsDecreasing {D : Dialect}
    (heads : Tree Nat HeadSpec) (topoRank : Tree Nat Nat) (srcRank : Nat) (term : Term D) : Bool :=
  let edgeOk (e : Edge D) : Bool :=
    (heads.getNat e.to).isSome ||
    match topoRank.getNat e.to with
    | some dstRank => natBlt dstRank srcRank
    | none => false
  match term with
  | .Jump e => edgeOk e
  | .Branch _ eT eF => edgeOk eT && edgeOk eF
  | .Switch _ casesTree dflt => edgeOk dflt && casesTree.all (fun _ e => edgeOk e)
  | .TailCall _ _ | .Return _ | .Trap _ => true

/-- Verify in ONE O(|B| log |B|) pass (zero in-kernel map building) that every `HeadSpec`
    names an existing block and every cycle of `fd.blocks` passes through at least one `HeadSpec`. -/
def wfCutSetAcyclic {Wo : Oracle} {X : Exts} (fd : Fun (CoreD Wo X)) : Bool :=
  let headsExist := fd.spec.heads.all (fun bId _ => (fd.blocks.getNat bId).isSome)
  let edgesAcyclic := fd.blocks.all (fun bId blk =>
    match fd.spec.topoRank.getNat bId with
    | none => false
    | some r => termNonHeadSuccsDecreasing fd.spec.heads fd.spec.topoRank r blk.term)
  headsExist && edgesAcyclic

/-! ## 8. Top-Level `wfFun`, `wfProg`, and `wf` -/

/-- Well-formedness of one Core function `fd` inside program `p`. -/
def wfFun {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (fid : FunId) (fd : Fun (CoreD Wo X)) : Bool :=
  wfTypes fd.spec.types fd.spec.linear &&
  (match fd.blocks.getNat fd.entry with
   | none => false
   | some entryBlk => Nat.beq entryBlk.params.length fd.arity) &&
  wfCutSetAcyclic fd &&
  checkSitesMap fd &&
  fd.blocks.all (fun blkId blk => wfBlock p fid fd fd.spec.sitesMap blkId blk)

/-- Whole-program Core well-formedness. -/
def wfProg {Wo : Oracle} {X : Exts} (p : Prog (CoreD Wo X)) : Bool :=
  wfExterns p.externs && p.funs.all (wfFun p)

/-- Per-function Core well-formedness predicate `wf(p, f)` required by `no_trap_of_core_eq`
    and `wf_tokens_disjoint`. -/
def wf {Wo : Oracle} {X : Exts} (p : Prog (CoreD Wo X)) (f : FunId) : Bool :=
  wfProg p && (p.funs.get f).isSome

/-! ## 9. Token Region Footprints, Disjointness & `Oracle.keeps` -/

/- Address footprint of runtime `Val` and `Tok` values (including nested tokens inside cells). -/
mutual

def valAddr : Val → Nat → Prop
  | .Unit, _ | .Bool _, _ | .Word _ _, _ | .Ptr _, _ | .Fn _, _ => False
  | .Tok t, a => tokAddr t a
  | .Agg _ fields, a => valRadixAddr fields a
  | .Arr elems, a => valRadixAddr elems a

def valRadixAddr : ValRadix → Nat → Prop
  | .empty, _ => False
  | .leaf v, a => valAddr v a
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, a =>
    valRadixAddr c0 a ∨ valRadixAddr c1 a ∨ valRadixAddr c2 a ∨ valRadixAddr c3 a ∨
    valRadixAddr c4 a ∨ valRadixAddr c5 a ∨ valRadixAddr c6 a ∨ valRadixAddr c7 a ∨
    valRadixAddr c8 a ∨ valRadixAddr c9 a ∨ valRadixAddr c10 a ∨ valRadixAddr c11 a ∨
    valRadixAddr c12 a ∨ valRadixAddr c13 a ∨ valRadixAddr c14 a ∨ valRadixAddr c15 a

def optValAddr : OptVal → Nat → Prop
  | .carved, _ | .none, _ => False
  | .some v, a => valAddr v a

def optValRadixAddr : OptValRadix → Nat → Prop
  | .empty, _ => False
  | .leaf cv, a => optValAddr cv a
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, a =>
    optValRadixAddr c0 a ∨ optValRadixAddr c1 a ∨ optValRadixAddr c2 a ∨ optValRadixAddr c3 a ∨
    optValRadixAddr c4 a ∨ optValRadixAddr c5 a ∨ optValRadixAddr c6 a ∨ optValRadixAddr c7 a ∨
    optValRadixAddr c8 a ∨ optValRadixAddr c9 a ∨ optValRadixAddr c10 a ∨ optValRadixAddr c11 a ∨
    optValRadixAddr c12 a ∨ optValRadixAddr c13 a ∨ optValRadixAddr c14 a ∨ optValRadixAddr c15 a

def tokAddr : Tok → Nat → Prop
  | .Empty, _ => False
  | .Pair t1 t2, a => tokAddr t1 a ∨ tokAddr t2 a
  | .Bytes base bytes, a =>
    ∃ i bc, bytes.get i = some bc ∧ bc ≠ .carved ∧ a = base + i
  | .Cells base _ cells, a =>
    (∃ i cv, cells.toRadix.get i = some cv ∧ cv ≠ .carved ∧ a = base + i) ∨
    optValRadixAddr cells a

end

/-- Selector over 16 `Prop`s used for compact structural 16-way child disjointness. -/
@[inline] def nthProp16 (k : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop) : Prop :=
  dispatch16 k p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15

/- Internal token disjointness of a single `Val` / `Tok` (no self-overlapping sub-tokens). -/
mutual

def valDisjoint : Val → Prop
  | .Unit | .Bool _ | .Word _ _ | .Ptr _ | .Fn _ => True
  | .Tok t => tokDisjoint t
  | .Agg _ fields => valRadixDisjoint fields
  | .Arr elems => valRadixDisjoint elems

def valRadixDisjoint : ValRadix → Prop
  | .empty => True
  | .leaf v => valDisjoint v
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    (valRadixDisjoint c0 ∧ valRadixDisjoint c1 ∧ valRadixDisjoint c2 ∧ valRadixDisjoint c3 ∧
     valRadixDisjoint c4 ∧ valRadixDisjoint c5 ∧ valRadixDisjoint c6 ∧ valRadixDisjoint c7 ∧
     valRadixDisjoint c8 ∧ valRadixDisjoint c9 ∧ valRadixDisjoint c10 ∧ valRadixDisjoint c11 ∧
     valRadixDisjoint c12 ∧ valRadixDisjoint c13 ∧ valRadixDisjoint c14 ∧ valRadixDisjoint c15) ∧
    (∀ k1 k2 a, k1 < 16 → k2 < 16 → k1 ≠ k2 →
      nthProp16 k1
        (valRadixAddr c0 a) (valRadixAddr c1 a) (valRadixAddr c2 a) (valRadixAddr c3 a)
        (valRadixAddr c4 a) (valRadixAddr c5 a) (valRadixAddr c6 a) (valRadixAddr c7 a)
        (valRadixAddr c8 a) (valRadixAddr c9 a) (valRadixAddr c10 a) (valRadixAddr c11 a)
        (valRadixAddr c12 a) (valRadixAddr c13 a) (valRadixAddr c14 a) (valRadixAddr c15 a) →
      ¬ nthProp16 k2
        (valRadixAddr c0 a) (valRadixAddr c1 a) (valRadixAddr c2 a) (valRadixAddr c3 a)
        (valRadixAddr c4 a) (valRadixAddr c5 a) (valRadixAddr c6 a) (valRadixAddr c7 a)
        (valRadixAddr c8 a) (valRadixAddr c9 a) (valRadixAddr c10 a) (valRadixAddr c11 a)
        (valRadixAddr c12 a) (valRadixAddr c13 a) (valRadixAddr c14 a) (valRadixAddr c15 a))

def optValDisjoint : OptVal → Prop
  | .carved | .none => True
  | .some v => valDisjoint v

def optValRadixDisjoint : OptValRadix → Prop
  | .empty => True
  | .leaf cv => optValDisjoint cv
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    (optValRadixDisjoint c0 ∧ optValRadixDisjoint c1 ∧ optValRadixDisjoint c2 ∧ optValRadixDisjoint c3 ∧
     optValRadixDisjoint c4 ∧ optValRadixDisjoint c5 ∧ optValRadixDisjoint c6 ∧ optValRadixDisjoint c7 ∧
     optValRadixDisjoint c8 ∧ optValRadixDisjoint c9 ∧ optValRadixDisjoint c10 ∧ optValRadixDisjoint c11 ∧
     optValRadixDisjoint c12 ∧ optValRadixDisjoint c13 ∧ optValRadixDisjoint c14 ∧ optValRadixDisjoint c15) ∧
    (∀ k1 k2 a, k1 < 16 → k2 < 16 → k1 ≠ k2 →
      nthProp16 k1
        (optValRadixAddr c0 a) (optValRadixAddr c1 a) (optValRadixAddr c2 a) (optValRadixAddr c3 a)
        (optValRadixAddr c4 a) (optValRadixAddr c5 a) (optValRadixAddr c6 a) (optValRadixAddr c7 a)
        (optValRadixAddr c8 a) (optValRadixAddr c9 a) (optValRadixAddr c10 a) (optValRadixAddr c11 a)
        (optValRadixAddr c12 a) (optValRadixAddr c13 a) (optValRadixAddr c14 a) (optValRadixAddr c15 a) →
      ¬ nthProp16 k2
        (optValRadixAddr c0 a) (optValRadixAddr c1 a) (optValRadixAddr c2 a) (optValRadixAddr c3 a)
        (optValRadixAddr c4 a) (optValRadixAddr c5 a) (optValRadixAddr c6 a) (optValRadixAddr c7 a)
        (optValRadixAddr c8 a) (optValRadixAddr c9 a) (optValRadixAddr c10 a) (optValRadixAddr c11 a)
        (optValRadixAddr c12 a) (optValRadixAddr c13 a) (optValRadixAddr c14 a) (optValRadixAddr c15 a))

def tokDisjoint : Tok → Prop
  | .Empty => True
  | .Bytes _ _ => True
  | .Pair t1 t2 => tokDisjoint t1 ∧ tokDisjoint t2 ∧ (∀ a, ¬ (tokAddr t1 a ∧ tokAddr t2 a))
  | .Cells base _ cells =>
    optValRadixDisjoint cells ∧
    (∀ a, optValRadixAddr cells a →
      ∀ i cv, cells.toRadix.get i = some cv → cv ≠ .carved → a ≠ base + i)

end

/-- Two values cover disjoint sets of raw token addresses. -/
def twoValsDisj (v1 v2 : Val) : Prop :=
  ∀ a, ¬ (valAddr v1 a ∧ valAddr v2 a)

/-- Union of token addresses across a list of values. -/
def listValAddr : List Val → Nat → Prop
  | [], _ => False
  | v :: vs, a => valAddr v a ∨ listValAddr vs a

/-- Every value in `vs` is internally disjoint, and distinct elements of `vs` are pairwise disjoint. -/
def valsDisjoint : List Val → Prop
  | [] => True
  | v :: vs =>
    valDisjoint v ∧ (∀ a, valAddr v a → ¬ listValAddr vs a) ∧ valsDisjoint vs

/-- Cumulative address pool allocated up to trace `tr` (initial pool + all earlier extern answers). -/
def poolOf (initPool : Nat → Prop) (tr : CoreTrace) (a : Nat) : Prop :=
  initPool a ∨ ∃ ev ∈ tr, listValAddr ev.answer.toList a

/-- `w.keeps externs initPool`:
    - Non-token-returning externs return token-free values;
    - Externs whose contract carries a `FreshTok` freshness clause return pairwise-disjoint
      tokens disjoint from `poolOf initPool tr` (all previously allocated and initial regions). -/
def Oracle.keeps (w : Oracle) (externs : Tree ExternId ExternSig) (initPool : Nat → Prop) : Prop :=
  ∀ (tr : CoreTrace) (eid : ExternId) (sig : ExternSig) (args : List Val),
    externs.get eid = some sig →
    let ans := w.answer tr eid args
    (if sig.returnsToken then
       contractHasFreshness sig.contract = true →
         valsDisjoint ans ∧
         (∀ v ∈ ans, match v with | .Tok _ => True | _ => valHasTokBool v = false) ∧
         (∀ a, listValAddr ans a → ¬ poolOf initPool tr a)
     else
       ∀ v ∈ ans, valHasTokBool v = false)

/-- Universal oracle contract satisfaction across every initial reserved pool (`w.keeps(ext)`). -/
def Oracle.keepsExt (w : Oracle) (externs : Tree ExternId ExternSig) : Prop :=
  ∀ initPool, w.keeps externs initPool

/-! ## 10. Index-Wise Footprint Characterizations & `coreStepOp` Soundness -/

private theorem wf_nibble_cases (r : Nat) (hr : r < 16) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
  omega

/-! ### Token-Free Values Have Empty Footprint and Are Internally Disjoint -/

mutual

theorem valHasTokBool_false_noAddr :
    (v : Val) → valHasTokBool v = false → ∀ a, ¬ valAddr v a
  | .Unit, _, _, h => h
  | .Bool _, _, _, h => h
  | .Word _ _, _, _, h => h
  | .Ptr _, _, _, h => h
  | .Fn _, _, _, h => h
  | .Tok _, h, _, _ => nomatch h
  | .Agg _ fields, h, a, ha => valRadixHasTokBool_false_noAddr fields h a ha
  | .Arr elems, h, a, ha => valRadixHasTokBool_false_noAddr elems h a ha

theorem valRadixHasTokBool_false_noAddr :
    (r : ValRadix) → valRadixHasTokBool r = false → ∀ a, ¬ valRadixAddr r a
  | .empty, _, _, h => h
  | .leaf v, h, a, ha => valHasTokBool_false_noAddr v h a ha
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, h, a, ha => by
    simp only [valRadixHasTokBool, Bool.or_eq_false_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    rcases ha with a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12 | a13 | a14 | a15
    · exact valRadixHasTokBool_false_noAddr c0 h0 a a0
    · exact valRadixHasTokBool_false_noAddr c1 h1 a a1
    · exact valRadixHasTokBool_false_noAddr c2 h2 a a2
    · exact valRadixHasTokBool_false_noAddr c3 h3 a a3
    · exact valRadixHasTokBool_false_noAddr c4 h4 a a4
    · exact valRadixHasTokBool_false_noAddr c5 h5 a a5
    · exact valRadixHasTokBool_false_noAddr c6 h6 a a6
    · exact valRadixHasTokBool_false_noAddr c7 h7 a a7
    · exact valRadixHasTokBool_false_noAddr c8 h8 a a8
    · exact valRadixHasTokBool_false_noAddr c9 h9 a a9
    · exact valRadixHasTokBool_false_noAddr c10 h10 a a10
    · exact valRadixHasTokBool_false_noAddr c11 h11 a a11
    · exact valRadixHasTokBool_false_noAddr c12 h12 a a12
    · exact valRadixHasTokBool_false_noAddr c13 h13 a a13
    · exact valRadixHasTokBool_false_noAddr c14 h14 a a14
    · exact valRadixHasTokBool_false_noAddr c15 h15 a a15

end

mutual

theorem valHasTokBool_false_disj :
    (v : Val) → valHasTokBool v = false → valDisjoint v
  | .Unit, _ => trivial
  | .Bool _, _ => trivial
  | .Word _ _, _ => trivial
  | .Ptr _, _ => trivial
  | .Fn _, _ => trivial
  | .Tok _, h => nomatch h
  | .Agg _ fields, h => valRadixHasTokBool_false_disj fields h
  | .Arr elems, h => valRadixHasTokBool_false_disj elems h

theorem valRadixHasTokBool_false_disj :
    (r : ValRadix) → valRadixHasTokBool r = false → valRadixDisjoint r
  | .empty, _ => trivial
  | .leaf v, h => valHasTokBool_false_disj v h
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, h => by
    simp only [valRadixHasTokBool, Bool.or_eq_false_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    refine ⟨⟨valRadixHasTokBool_false_disj c0 h0, valRadixHasTokBool_false_disj c1 h1,
             valRadixHasTokBool_false_disj c2 h2, valRadixHasTokBool_false_disj c3 h3,
             valRadixHasTokBool_false_disj c4 h4, valRadixHasTokBool_false_disj c5 h5,
             valRadixHasTokBool_false_disj c6 h6, valRadixHasTokBool_false_disj c7 h7,
             valRadixHasTokBool_false_disj c8 h8, valRadixHasTokBool_false_disj c9 h9,
             valRadixHasTokBool_false_disj c10 h10, valRadixHasTokBool_false_disj c11 h11,
             valRadixHasTokBool_false_disj c12 h12, valRadixHasTokBool_false_disj c13 h13,
             valRadixHasTokBool_false_disj c14 h14, valRadixHasTokBool_false_disj c15 h15⟩, ?_⟩
    intro k1 _ a hk1 _ _ hn1
    rcases wf_nibble_cases k1 hk1 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (valRadixHasTokBool_false_noAddr c0 h0 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c1 h1 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c2 h2 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c3 h3 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c4 h4 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c5 h5 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c6 h6 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c7 h7 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c8 h8 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c9 h9 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c10 h10 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c11 h11 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c12 h12 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c13 h13 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c14 h14 a hn1)
    · exact False.elim (valRadixHasTokBool_false_noAddr c15 h15 a hn1)

end

theorem listNoTok_disjoint {vs : List Val} (h : ∀ v ∈ vs, valHasTokBool v = false) :
    valsDisjoint vs ∧ (∀ a, ¬ listValAddr vs a) := by
  induction vs with
  | nil => exact ⟨trivial, fun _ ha => ha⟩
  | cons v rest ih =>
    have hv : valHasTokBool v = false := h v (.head _)
    have ⟨hRestDisj, hRestNoAddr⟩ := ih (fun x hx => h x (.tail _ hx))
    refine ⟨⟨valHasTokBool_false_disj v hv, ?_, hRestDisj⟩, ?_⟩
    · intro a hva
      exact False.elim (valHasTokBool_false_noAddr v hv a hva)
    · intro a ha
      rcases ha with hva | hra
      · exact valHasTokBool_false_noAddr v hv a hva
      · exact hRestNoAddr a hra

/-! ### Index-Wise Equivalences for `ValRadix` and `OptValRadix` -/

private theorem valRadix_toRadix_dispatch (k : Nat) (hk : k < 16)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : ValRadix) :
    dispatch16 k c0.toRadix c1.toRadix c2.toRadix c3.toRadix
                 c4.toRadix c5.toRadix c6.toRadix c7.toRadix
                 c8.toRadix c9.toRadix c10.toRadix c11.toRadix
                 c12.toRadix c13.toRadix c14.toRadix c15.toRadix =
      (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix := by
  rcases wf_nibble_cases k hk with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem optValRadix_toRadix_dispatch (k : Nat) (hk : k < 16)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : OptValRadix) :
    dispatch16 k c0.toRadix c1.toRadix c2.toRadix c3.toRadix
                 c4.toRadix c5.toRadix c6.toRadix c7.toRadix
                 c8.toRadix c9.toRadix c10.toRadix c11.toRadix
                 c12.toRadix c13.toRadix c14.toRadix c15.toRadix =
      (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix := by
  rcases wf_nibble_cases k hk with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem nthProp16_valRadixAddr (k : Nat) (hk : k < 16) (a : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : ValRadix) :
    nthProp16 k
      (valRadixAddr c0 a) (valRadixAddr c1 a) (valRadixAddr c2 a) (valRadixAddr c3 a)
      (valRadixAddr c4 a) (valRadixAddr c5 a) (valRadixAddr c6 a) (valRadixAddr c7 a)
      (valRadixAddr c8 a) (valRadixAddr c9 a) (valRadixAddr c10 a) (valRadixAddr c11 a)
      (valRadixAddr c12 a) (valRadixAddr c13 a) (valRadixAddr c14 a) (valRadixAddr c15 a) ↔
      valRadixAddr (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a := by
  rcases wf_nibble_cases k hk with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Iff.rfl

private theorem nthProp16_optValRadixAddr (k : Nat) (hk : k < 16) (a : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : OptValRadix) :
    nthProp16 k
      (optValRadixAddr c0 a) (optValRadixAddr c1 a) (optValRadixAddr c2 a) (optValRadixAddr c3 a)
      (optValRadixAddr c4 a) (optValRadixAddr c5 a) (optValRadixAddr c6 a) (optValRadixAddr c7 a)
      (optValRadixAddr c8 a) (optValRadixAddr c9 a) (optValRadixAddr c10 a) (optValRadixAddr c11 a)
      (optValRadixAddr c12 a) (optValRadixAddr c13 a) (optValRadixAddr c14 a) (optValRadixAddr c15 a) ↔
      optValRadixAddr (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a := by
  rcases wf_nibble_cases k hk with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Iff.rfl

private theorem valRadixAddr_node_iff (sz : Nat) (a : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : ValRadix) :
    valRadixAddr (.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a ↔
      ∃ k, k < 16 ∧ valRadixAddr (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a := by
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
    · exact ⟨10, by decide, h⟩
    · exact ⟨11, by decide, h⟩
    · exact ⟨12, by decide, h⟩
    · exact ⟨13, by decide, h⟩
    · exact ⟨14, by decide, h⟩
    · exact ⟨15, by decide, h⟩
  · rintro ⟨k, hk, h⟩
    rcases wf_nibble_cases k hk with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))

private theorem optValRadixAddr_node_iff (sz : Nat) (a : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : OptValRadix) :
    optValRadixAddr (.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a ↔
      ∃ k, k < 16 ∧ optValRadixAddr (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a := by
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
    · exact ⟨10, by decide, h⟩
    · exact ⟨11, by decide, h⟩
    · exact ⟨12, by decide, h⟩
    · exact ⟨13, by decide, h⟩
    · exact ⟨14, by decide, h⟩
    · exact ⟨15, by decide, h⟩
  · rintro ⟨k, hk, h⟩
    rcases wf_nibble_cases k hk with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))

theorem valRadixAddr_iff_get :
    (r : ValRadix) → (a : Nat) →
    (valRadixAddr r a ↔ ∃ idx v, r.toRadix.get idx = some v ∧ valAddr v a)
  | .empty, _ =>
    ⟨fun h => False.elim h, fun ⟨_, _, hg, _⟩ => nomatch hg⟩
  | .leaf v, a =>
    ⟨fun h => ⟨0, v, rfl, h⟩,
     fun ⟨idx, v', hg, ha⟩ => by
       cases idx with
       | zero => injection hg with hEq; subst hEq; exact ha
       | succ _ => nomatch hg⟩
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, a => by
    have ihChild : ∀ k, k < 16 →
        (valRadixAddr (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a ↔
         ∃ q v, (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix.get q = some v ∧ valAddr v a) := by
      intro k hk
      rcases wf_nibble_cases k hk with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact valRadixAddr_iff_get c0 a
      · exact valRadixAddr_iff_get c1 a
      · exact valRadixAddr_iff_get c2 a
      · exact valRadixAddr_iff_get c3 a
      · exact valRadixAddr_iff_get c4 a
      · exact valRadixAddr_iff_get c5 a
      · exact valRadixAddr_iff_get c6 a
      · exact valRadixAddr_iff_get c7 a
      · exact valRadixAddr_iff_get c8 a
      · exact valRadixAddr_iff_get c9 a
      · exact valRadixAddr_iff_get c10 a
      · exact valRadixAddr_iff_get c11 a
      · exact valRadixAddr_iff_get c12 a
      · exact valRadixAddr_iff_get c13 a
      · exact valRadixAddr_iff_get c14 a
      · exact valRadixAddr_iff_get c15 a
    rw [valRadixAddr_node_iff]
    constructor
    · rintro ⟨k, hk, hka⟩
      rw [ihChild k hk] at hka
      rcases hka with ⟨q, v, hq, hva⟩
      refine ⟨16 * q + k, v, ?_, hva⟩
      simp only [ValRadix.toRadix]
      rw [Radix.get_node_eq]
      have hm : (16 * q + k) % 16 = k := by omega
      have hd : (16 * q + k) / 16 = q := by omega
      rw [hm, hd, valRadix_toRadix_dispatch k hk]
      exact hq
    · rintro ⟨idx, v, hg, hva⟩
      simp only [ValRadix.toRadix] at hg
      rw [Radix.get_node_eq] at hg
      have hk : idx % 16 < 16 := Nat.mod_lt idx (by decide)
      rw [valRadix_toRadix_dispatch (idx % 16) hk] at hg
      refine ⟨idx % 16, hk, ?_⟩
      rw [ihChild (idx % 16) hk]
      exact ⟨idx / 16, v, hg, hva⟩

theorem optValRadixAddr_iff_get :
    (r : OptValRadix) → (a : Nat) →
    (optValRadixAddr r a ↔ ∃ idx cv, r.toRadix.get idx = some cv ∧ optValAddr cv a)
  | .empty, _ =>
    ⟨fun h => False.elim h, fun ⟨_, _, hg, _⟩ => nomatch hg⟩
  | .leaf cv, a =>
    ⟨fun h => ⟨0, cv, rfl, h⟩,
     fun ⟨idx, cv', hg, ha⟩ => by
       cases idx with
       | zero => injection hg with hEq; subst hEq; exact ha
       | succ _ => nomatch hg⟩
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, a => by
    have ihChild : ∀ k, k < 16 →
        (optValRadixAddr (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a ↔
         ∃ q cv, (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix.get q = some cv ∧ optValAddr cv a) := by
      intro k hk
      rcases wf_nibble_cases k hk with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact optValRadixAddr_iff_get c0 a
      · exact optValRadixAddr_iff_get c1 a
      · exact optValRadixAddr_iff_get c2 a
      · exact optValRadixAddr_iff_get c3 a
      · exact optValRadixAddr_iff_get c4 a
      · exact optValRadixAddr_iff_get c5 a
      · exact optValRadixAddr_iff_get c6 a
      · exact optValRadixAddr_iff_get c7 a
      · exact optValRadixAddr_iff_get c8 a
      · exact optValRadixAddr_iff_get c9 a
      · exact optValRadixAddr_iff_get c10 a
      · exact optValRadixAddr_iff_get c11 a
      · exact optValRadixAddr_iff_get c12 a
      · exact optValRadixAddr_iff_get c13 a
      · exact optValRadixAddr_iff_get c14 a
      · exact optValRadixAddr_iff_get c15 a
    rw [optValRadixAddr_node_iff]
    constructor
    · rintro ⟨k, hk, hka⟩
      rw [ihChild k hk] at hka
      rcases hka with ⟨q, cv, hq, hva⟩
      refine ⟨16 * q + k, cv, ?_, hva⟩
      simp only [OptValRadix.toRadix]
      rw [Radix.get_node_eq]
      have hm : (16 * q + k) % 16 = k := by omega
      have hd : (16 * q + k) / 16 = q := by omega
      rw [hm, hd, optValRadix_toRadix_dispatch k hk]
      exact hq
    · rintro ⟨idx, cv, hg, hva⟩
      simp only [OptValRadix.toRadix] at hg
      rw [Radix.get_node_eq] at hg
      have hk : idx % 16 < 16 := Nat.mod_lt idx (by decide)
      rw [optValRadix_toRadix_dispatch (idx % 16) hk] at hg
      refine ⟨idx % 16, hk, ?_⟩
      rw [ihChild (idx % 16) hk]
      exact ⟨idx / 16, cv, hg, hva⟩

theorem valRadixDisjoint_iff_get :
    (r : ValRadix) →
    (valRadixDisjoint r ↔
      (∀ i v, r.toRadix.get i = some v → valDisjoint v) ∧
      (∀ i j vi vj, i ≠ j → r.toRadix.get i = some vi → r.toRadix.get j = some vj → twoValsDisj vi vj))
  | .empty =>
    ⟨fun _ => ⟨(fun _ _ hg => nomatch hg), (fun _ _ _ _ _ hg _ => nomatch hg)⟩,
     fun _ => trivial⟩
  | .leaf v =>
    ⟨fun hv =>
      ⟨(fun i v' hg => by
          cases i with
          | zero => injection hg with hEq; subst hEq; exact hv
          | succ _ => nomatch hg),
       (fun i j _ _ hne hgi hgj => by
          cases i with
          | succ _ => nomatch hgi
          | zero =>
            cases j with
            | zero => exact absurd rfl hne
            | succ _ => nomatch hgj)⟩,
     fun ⟨h1, _⟩ => h1 0 v rfl⟩
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 => by
    have ihChild : ∀ k, k < 16 →
        (valRadixDisjoint (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) ↔
          (∀ i v, (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix.get i = some v → valDisjoint v) ∧
          (∀ i j vi vj, i ≠ j →
            (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix.get i = some vi →
            (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix.get j = some vj →
            twoValsDisj vi vj)) := by
      intro k hk
      rcases wf_nibble_cases k hk with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact valRadixDisjoint_iff_get c0
      · exact valRadixDisjoint_iff_get c1
      · exact valRadixDisjoint_iff_get c2
      · exact valRadixDisjoint_iff_get c3
      · exact valRadixDisjoint_iff_get c4
      · exact valRadixDisjoint_iff_get c5
      · exact valRadixDisjoint_iff_get c6
      · exact valRadixDisjoint_iff_get c7
      · exact valRadixDisjoint_iff_get c8
      · exact valRadixDisjoint_iff_get c9
      · exact valRadixDisjoint_iff_get c10
      · exact valRadixDisjoint_iff_get c11
      · exact valRadixDisjoint_iff_get c12
      · exact valRadixDisjoint_iff_get c13
      · exact valRadixDisjoint_iff_get c14
      · exact valRadixDisjoint_iff_get c15
    constructor
    · rintro ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩, hCross⟩
      have hDisjK : ∀ k, k < 16 →
          valRadixDisjoint (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := by
        intro k hk
        rcases wf_nibble_cases k hk with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption
      refine ⟨?_, ?_⟩
      · intro i v hg
        simp only [ValRadix.toRadix] at hg
        rw [Radix.get_node_eq] at hg
        have hk : i % 16 < 16 := Nat.mod_lt i (by decide)
        rw [valRadix_toRadix_dispatch (i % 16) hk] at hg
        exact ((ihChild (i % 16) hk).mp (hDisjK (i % 16) hk)).1 (i / 16) v hg
      · intro i j vi vj hne hgi hgj a ⟨hai, haj⟩
        simp only [ValRadix.toRadix] at hgi hgj
        rw [Radix.get_node_eq] at hgi hgj
        have hki : i % 16 < 16 := Nat.mod_lt i (by decide)
        have hkj : j % 16 < 16 := Nat.mod_lt j (by decide)
        rw [valRadix_toRadix_dispatch (i % 16) hki] at hgi
        rw [valRadix_toRadix_dispatch (j % 16) hkj] at hgj
        cases hModEq : Nat.beq (i % 16) (j % 16) with
        | true =>
          have hm : i % 16 = j % 16 := Nat.eq_of_beq_eq_true hModEq
          have hqNe : i / 16 ≠ j / 16 := by
            intro hq
            apply hne
            have h1 := Nat.div_add_mod i 16
            have h2 := Nat.div_add_mod j 16
            omega
          rw [← hm] at hgj
          exact ((ihChild (i % 16) hki).mp (hDisjK (i % 16) hki)).2 (i / 16) (j / 16) vi vj hqNe hgi hgj a ⟨hai, haj⟩
        | false =>
          have hmNe : i % 16 ≠ j % 16 := by
            intro hm; rw [hm, Nat.beq_refl] at hModEq; contradiction
          have hci : valRadixAddr (dispatch16 (i % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a := by
            rw [valRadixAddr_iff_get]; exact ⟨i / 16, vi, hgi, hai⟩
          have hcj : valRadixAddr (dispatch16 (j % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a := by
            rw [valRadixAddr_iff_get]; exact ⟨j / 16, vj, hgj, haj⟩
          have hn1 := (nthProp16_valRadixAddr (i % 16) hki a c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).mpr hci
          have hn2 := (nthProp16_valRadixAddr (j % 16) hkj a c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).mpr hcj
          exact hCross (i % 16) (j % 16) a hki hkj hmNe hn1 hn2
    · rintro ⟨hEach, hPairs⟩
      have hChildDisj : ∀ k, k < 16 →
          valRadixDisjoint (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := by
        intro k hk
        rw [ihChild k hk]
        refine ⟨?_, ?_⟩
        · intro q v hq
          apply hEach (16 * q + k) v
          simp only [ValRadix.toRadix]
          rw [Radix.get_node_eq]
          have hm : (16 * q + k) % 16 = k := by omega
          have hd : (16 * q + k) / 16 = q := by omega
          rw [hm, hd, valRadix_toRadix_dispatch k hk]; exact hq
        · intro q1 q2 v1 v2 hqNe hq1 hq2
          apply hPairs (16 * q1 + k) (16 * q2 + k) v1 v2 (by omega)
          · simp only [ValRadix.toRadix]; rw [Radix.get_node_eq]
            have hm : (16 * q1 + k) % 16 = k := by omega
            have hd : (16 * q1 + k) / 16 = q1 := by omega
            rw [hm, hd, valRadix_toRadix_dispatch k hk]; exact hq1
          · simp only [ValRadix.toRadix]; rw [Radix.get_node_eq]
            have hm : (16 * q2 + k) % 16 = k := by omega
            have hd : (16 * q2 + k) / 16 = q2 := by omega
            rw [hm, hd, valRadix_toRadix_dispatch k hk]; exact hq2
      refine ⟨⟨hChildDisj 0 (by decide), hChildDisj 1 (by decide), hChildDisj 2 (by decide), hChildDisj 3 (by decide),
               hChildDisj 4 (by decide), hChildDisj 5 (by decide), hChildDisj 6 (by decide), hChildDisj 7 (by decide),
               hChildDisj 8 (by decide), hChildDisj 9 (by decide), hChildDisj 10 (by decide), hChildDisj 11 (by decide),
               hChildDisj 12 (by decide), hChildDisj 13 (by decide), hChildDisj 14 (by decide), hChildDisj 15 (by decide)⟩, ?_⟩
      intro k1 k2 a hk1 hk2 hne hn1 hn2
      rw [nthProp16_valRadixAddr k1 hk1] at hn1
      rw [nthProp16_valRadixAddr k2 hk2] at hn2
      rw [valRadixAddr_iff_get] at hn1 hn2
      rcases hn1 with ⟨q1, v1, hq1, ha1⟩
      rcases hn2 with ⟨q2, v2, hq2, ha2⟩
      apply hPairs (16 * q1 + k1) (16 * q2 + k2) v1 v2 (by omega) _ _ a ⟨ha1, ha2⟩
      · simp only [ValRadix.toRadix]; rw [Radix.get_node_eq]
        have hm : (16 * q1 + k1) % 16 = k1 := by omega
        have hd : (16 * q1 + k1) / 16 = q1 := by omega
        rw [hm, hd, valRadix_toRadix_dispatch k1 hk1]; exact hq1
      · simp only [ValRadix.toRadix]; rw [Radix.get_node_eq]
        have hm : (16 * q2 + k2) % 16 = k2 := by omega
        have hd : (16 * q2 + k2) / 16 = q2 := by omega
        rw [hm, hd, valRadix_toRadix_dispatch k2 hk2]; exact hq2

theorem optValRadixDisjoint_iff_get :
    (r : OptValRadix) →
    (optValRadixDisjoint r ↔
      (∀ i cv, r.toRadix.get i = some cv → optValDisjoint cv) ∧
      (∀ i j ci cj, i ≠ j → r.toRadix.get i = some ci → r.toRadix.get j = some cj →
        ∀ a, ¬ (optValAddr ci a ∧ optValAddr cj a)))
  | .empty =>
    ⟨fun _ => ⟨(fun _ _ hg => nomatch hg), (fun _ _ _ _ _ hg _ => nomatch hg)⟩,
     fun _ => trivial⟩
  | .leaf cv =>
    ⟨fun hcv =>
      ⟨(fun i cv' hg => by
          cases i with
          | zero => injection hg with hEq; subst hEq; exact hcv
          | succ _ => nomatch hg),
       (fun i j _ _ hne hgi hgj => by
          cases i with
          | succ _ => nomatch hgi
          | zero =>
            cases j with
            | zero => exact absurd rfl hne
            | succ _ => nomatch hgj)⟩,
     fun ⟨h1, _⟩ => h1 0 cv rfl⟩
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 => by
    have ihChild : ∀ k, k < 16 →
        (optValRadixDisjoint (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) ↔
          (∀ i cv, (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix.get i = some cv → optValDisjoint cv) ∧
          (∀ i j ci cj, i ≠ j →
            (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix.get i = some ci →
            (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix.get j = some cj →
            ∀ a, ¬ (optValAddr ci a ∧ optValAddr cj a))) := by
      intro k hk
      rcases wf_nibble_cases k hk with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact optValRadixDisjoint_iff_get c0
      · exact optValRadixDisjoint_iff_get c1
      · exact optValRadixDisjoint_iff_get c2
      · exact optValRadixDisjoint_iff_get c3
      · exact optValRadixDisjoint_iff_get c4
      · exact optValRadixDisjoint_iff_get c5
      · exact optValRadixDisjoint_iff_get c6
      · exact optValRadixDisjoint_iff_get c7
      · exact optValRadixDisjoint_iff_get c8
      · exact optValRadixDisjoint_iff_get c9
      · exact optValRadixDisjoint_iff_get c10
      · exact optValRadixDisjoint_iff_get c11
      · exact optValRadixDisjoint_iff_get c12
      · exact optValRadixDisjoint_iff_get c13
      · exact optValRadixDisjoint_iff_get c14
      · exact optValRadixDisjoint_iff_get c15
    constructor
    · rintro ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩, hCross⟩
      have hDisjK : ∀ k, k < 16 →
          optValRadixDisjoint (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := by
        intro k hk
        rcases wf_nibble_cases k hk with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption
      refine ⟨?_, ?_⟩
      · intro i cv hg
        simp only [OptValRadix.toRadix] at hg
        rw [Radix.get_node_eq] at hg
        have hk : i % 16 < 16 := Nat.mod_lt i (by decide)
        rw [optValRadix_toRadix_dispatch (i % 16) hk] at hg
        exact ((ihChild (i % 16) hk).mp (hDisjK (i % 16) hk)).1 (i / 16) cv hg
      · intro i j ci cj hne hgi hgj a ⟨hai, haj⟩
        simp only [OptValRadix.toRadix] at hgi hgj
        rw [Radix.get_node_eq] at hgi hgj
        have hki : i % 16 < 16 := Nat.mod_lt i (by decide)
        have hkj : j % 16 < 16 := Nat.mod_lt j (by decide)
        rw [optValRadix_toRadix_dispatch (i % 16) hki] at hgi
        rw [optValRadix_toRadix_dispatch (j % 16) hkj] at hgj
        cases hModEq : Nat.beq (i % 16) (j % 16) with
        | true =>
          have hm : i % 16 = j % 16 := Nat.eq_of_beq_eq_true hModEq
          have hqNe : i / 16 ≠ j / 16 := by
            intro hq; apply hne
            have h1 := Nat.div_add_mod i 16
            have h2 := Nat.div_add_mod j 16
            omega
          rw [← hm] at hgj
          exact ((ihChild (i % 16) hki).mp (hDisjK (i % 16) hki)).2 (i / 16) (j / 16) ci cj hqNe hgi hgj a ⟨hai, haj⟩
        | false =>
          have hmNe : i % 16 ≠ j % 16 := by
            intro hm; rw [hm, Nat.beq_refl] at hModEq; contradiction
          have hci : optValRadixAddr (dispatch16 (i % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a := by
            rw [optValRadixAddr_iff_get]; exact ⟨i / 16, ci, hgi, hai⟩
          have hcj : optValRadixAddr (dispatch16 (j % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) a := by
            rw [optValRadixAddr_iff_get]; exact ⟨j / 16, cj, hgj, haj⟩
          have hn1 := (nthProp16_optValRadixAddr (i % 16) hki a c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).mpr hci
          have hn2 := (nthProp16_optValRadixAddr (j % 16) hkj a c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).mpr hcj
          exact hCross (i % 16) (j % 16) a hki hkj hmNe hn1 hn2
    · rintro ⟨hEach, hPairs⟩
      have hChildDisj : ∀ k, k < 16 →
          optValRadixDisjoint (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := by
        intro k hk
        rw [ihChild k hk]
        refine ⟨?_, ?_⟩
        · intro q cv hq
          apply hEach (16 * q + k) cv
          simp only [OptValRadix.toRadix]; rw [Radix.get_node_eq]
          have hm : (16 * q + k) % 16 = k := by omega
          have hd : (16 * q + k) / 16 = q := by omega
          rw [hm, hd, optValRadix_toRadix_dispatch k hk]; exact hq
        · intro q1 q2 c1' c2' hqNe hq1 hq2
          apply hPairs (16 * q1 + k) (16 * q2 + k) c1' c2' (by omega)
          · simp only [OptValRadix.toRadix]; rw [Radix.get_node_eq]
            have hm : (16 * q1 + k) % 16 = k := by omega
            have hd : (16 * q1 + k) / 16 = q1 := by omega
            rw [hm, hd, optValRadix_toRadix_dispatch k hk]; exact hq1
          · simp only [OptValRadix.toRadix]; rw [Radix.get_node_eq]
            have hm : (16 * q2 + k) % 16 = k := by omega
            have hd : (16 * q2 + k) / 16 = q2 := by omega
            rw [hm, hd, optValRadix_toRadix_dispatch k hk]; exact hq2
      refine ⟨⟨hChildDisj 0 (by decide), hChildDisj 1 (by decide), hChildDisj 2 (by decide), hChildDisj 3 (by decide),
               hChildDisj 4 (by decide), hChildDisj 5 (by decide), hChildDisj 6 (by decide), hChildDisj 7 (by decide),
               hChildDisj 8 (by decide), hChildDisj 9 (by decide), hChildDisj 10 (by decide), hChildDisj 11 (by decide),
               hChildDisj 12 (by decide), hChildDisj 13 (by decide), hChildDisj 14 (by decide), hChildDisj 15 (by decide)⟩, ?_⟩
      intro k1 k2 a hk1 hk2 hne hn1 hn2
      rw [nthProp16_optValRadixAddr k1 hk1] at hn1
      rw [nthProp16_optValRadixAddr k2 hk2] at hn2
      rw [optValRadixAddr_iff_get] at hn1 hn2
      rcases hn1 with ⟨q1, c1', hq1, ha1⟩
      rcases hn2 with ⟨q2, c2', hq2, ha2⟩
      apply hPairs (16 * q1 + k1) (16 * q2 + k2) c1' c2' (by omega) _ _ a ⟨ha1, ha2⟩
      · simp only [OptValRadix.toRadix]; rw [Radix.get_node_eq]
        have hm : (16 * q1 + k1) % 16 = k1 := by omega
        have hd : (16 * q1 + k1) / 16 = q1 := by omega
        rw [hm, hd, optValRadix_toRadix_dispatch k1 hk1]; exact hq1
      · simp only [OptValRadix.toRadix]; rw [Radix.get_node_eq]
        have hm : (16 * q2 + k2) % 16 = k2 := by omega
        have hd : (16 * q2 + k2) / 16 = q2 := by omega
        rw [hm, hd, optValRadix_toRadix_dispatch k2 hk2]; exact hq2

/-! ## 10b. Structural List/Radix Helpers, `valTokTyped` & `coreStepOp_preserves` -/

/-- Typeclass-free structural `Nat`-indexed list lookup (`0`-based). -/
def listNth {α : Type u} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listNth xs k

theorem listNth_lt_length {α : Type u} {xs : List α} {k : Nat} {x : α}
    (h : listNth xs k = some x) : k < xs.length := by
  induction xs generalizing k with
  | nil => nomatch h
  | cons _ rest ih =>
    cases k with
    | zero => exact Nat.zero_lt_succ _
    | succ k' => exact Nat.succ_lt_succ (ih h)

theorem listNth_of_lt {α : Type u} :
    ∀ (xs : List α) {k : Nat}, k < xs.length → ∃ x, listNth xs k = some x
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: rest, _ + 1, h => listNth_of_lt rest (Nat.lt_of_succ_lt_succ h)

theorem listNth_none_of_ge {α : Type u} :
    ∀ (xs : List α) {k : Nat}, xs.length ≤ k → listNth xs k = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: rest, _ + 1, h => listNth_none_of_ge rest (Nat.le_of_succ_le_succ h)

theorem listValAddr_iff_listNth (vs : List Val) (a : Nat) :
    listValAddr vs a ↔ ∃ i v, listNth vs i = some v ∧ valAddr v a := by
  induction vs with
  | nil =>
    exact ⟨fun h => False.elim h, fun ⟨_, _, hg, _⟩ => nomatch hg⟩
  | cons v rest ih =>
    constructor
    · intro h
      rcases h with hv | hr
      · exact ⟨0, v, rfl, hv⟩
      · rcases (ih.mp hr) with ⟨i, vi, hgi, hai⟩
        exact ⟨i + 1, vi, hgi, hai⟩
    · rintro ⟨i, vi, hgi, hai⟩
      cases i with
      | zero =>
        injection hgi with hEq; subst hEq
        exact Or.inl hai
      | succ k =>
        exact Or.inr (ih.mpr ⟨k, vi, hgi, hai⟩)

theorem valsDisjoint_iff_listNth (vs : List Val) :
    valsDisjoint vs ↔
      (∀ i v, listNth vs i = some v → valDisjoint v) ∧
      (∀ i j vi vj, i ≠ j → listNth vs i = some vi → listNth vs j = some vj → twoValsDisj vi vj) := by
  induction vs with
  | nil =>
    exact ⟨fun _ => ⟨(fun _ _ hg => nomatch hg), (fun _ _ _ _ _ hg _ => nomatch hg)⟩,
           fun _ => trivial⟩
  | cons v rest ih =>
    constructor
    · rintro ⟨hv, hCross, hRest⟩
      have ⟨hEachR, hPairsR⟩ := ih.mp hRest
      refine ⟨?_, ?_⟩
      · intro i vi hgi
        cases i with
        | zero => injection hgi with hEq; subst hEq; exact hv
        | succ k => exact hEachR k vi hgi
      · intro i j vi vj hne hgi hgj a ⟨hai, haj⟩
        cases i with
        | zero =>
          injection hgi with hEq; subst hEq
          cases j with
          | zero => exact hne rfl
          | succ kj =>
            exact hCross a hai ((listValAddr_iff_listNth rest a).mpr ⟨kj, vj, hgj, haj⟩)
        | succ ki =>
          cases j with
          | zero =>
            injection hgj with hEq; subst hEq
            exact hCross a haj ((listValAddr_iff_listNth rest a).mpr ⟨ki, vi, hgi, hai⟩)
          | succ kj =>
            exact hPairsR ki kj vi vj (by omega) hgi hgj a ⟨hai, haj⟩
    · rintro ⟨hEach, hPairs⟩
      refine ⟨hEach 0 v rfl, ?_, ?_⟩
      · intro a hva hra
        rcases (listValAddr_iff_listNth rest a).mp hra with ⟨k, vk, hgk, hvk⟩
        exact hPairs 0 (k + 1) v vk (by omega) rfl hgk a ⟨hva, hvk⟩
      · apply ih.mpr
        exact ⟨fun i vi hgi => hEach (i + 1) vi hgi,
               fun i j vi vj hne hgi hgj => hPairs (i + 1) (j + 1) vi vj (by omega) hgi hgj⟩

theorem Radix.boundedDepth_ofListDepthAux {V : Type u}
    (d : Nat) (xs : List V) (base : Nat) (acc : Radix V)
    (hBd : Radix.BoundedDepth d acc) :
    Radix.BoundedDepth d (Radix.ofListDepthAux d xs base acc) := by
  induction xs generalizing base acc with
  | nil => exact hBd
  | cons x rest ih =>
    exact ih (base + 1) (acc.putDepth d base x) (Radix.boundedDepth_putDepth d acc base x hBd)

private theorem ite_pos_eq {P : Prop} [Decidable P] {α : Type u} (a b : α) (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hnp => exact absurd h hnp

private theorem ite_neg_eq {P : Prop} [Decidable P] {α : Type u} (a b : α) (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

theorem Radix.get_ofListDepthAux {V : Type u}
    (d : Nat) (xs : List V) (base : Nat) (acc : Radix V)
    (hBd : Radix.BoundedDepth d acc) (hFit : base + xs.length ≤ 16 ^ d) (j : Nat) :
    (Radix.ofListDepthAux d xs base acc).get j =
      if base ≤ j ∧ j < base + xs.length then listNth xs (j - base)
      else acc.get j := by
  induction xs generalizing base acc with
  | nil =>
    have hFalse : ¬ (base ≤ j ∧ j < base + ([] : List V).length) := by simp
    rw [ite_neg_eq _ _ hFalse]
    rfl
  | cons x rest ih =>
    have hBase : base < 16 ^ d := by simp at hFit; omega
    have hFit' : (base + 1) + rest.length ≤ 16 ^ d := by simp at hFit; omega
    have hBd' : Radix.BoundedDepth d (acc.putDepth d base x) :=
      Radix.boundedDepth_putDepth d acc base x hBd
    change (Radix.ofListDepthAux d rest (base + 1) (acc.putDepth d base x)).get j = _
    rw [ih (base + 1) (acc.putDepth d base x) hBd' hFit']
    by_cases hlt : j < base
    · have hf1 : ¬ (base + 1 ≤ j ∧ j < (base + 1) + rest.length) := by omega
      have hf2 : ¬ (base ≤ j ∧ j < base + (x :: rest).length) := by simp; omega
      rw [ite_neg_eq _ _ hf1, ite_neg_eq _ _ hf2]
      exact Radix.get_putDepth_ne d acc base j x hBd hBase (by omega)
    · by_cases heq : j = base
      · subst heq
        have hf1 : ¬ (j + 1 ≤ j ∧ j < (j + 1) + rest.length) := by omega
        have ht2 : j ≤ j ∧ j < j + (x :: rest).length := by simp
        rw [ite_neg_eq _ _ hf1, ite_pos_eq _ _ ht2, Nat.sub_self]
        dsimp only [listNth]
        exact Radix.get_putDepth_self d acc j x hBase
      · have hgt : base + 1 ≤ j := by omega
        by_cases hIn : j < (base + 1) + rest.length
        · have ht1 : base + 1 ≤ j ∧ j < (base + 1) + rest.length := ⟨hgt, hIn⟩
          have ht2 : base ≤ j ∧ j < base + (x :: rest).length := ⟨by omega, by simp; omega⟩
          have hSub : j - base = (j - (base + 1)) + 1 := by omega
          rw [ite_pos_eq _ _ ht1, ite_pos_eq _ _ ht2, hSub]
          rfl
        · have hf1 : ¬ (base + 1 ≤ j ∧ j < (base + 1) + rest.length) := by omega
          have hf2 : ¬ (base ≤ j ∧ j < base + (x :: rest).length) := by simp; omega
          rw [ite_neg_eq _ _ hf1, ite_neg_eq _ _ hf2]
          exact Radix.get_putDepth_ne d acc base j x hBd hBase (by omega)

theorem Radix.get_ofList {V : Type u} (xs : List V) (j : Nat) :
    (Radix.ofList xs).get j = listNth xs j := by
  unfold Radix.ofList Radix.ofListDepth
  have hFit : 0 + xs.length ≤ 16 ^ Radix.depthFor xs.length := by
    simpa using Radix.le_pow_depthFor xs.length
  rw [Radix.get_ofListDepthAux (Radix.depthFor xs.length) xs 0 .empty
        (Radix.boundedDepth_empty _) hFit j]
  by_cases hj : j < xs.length
  · have ht : 0 ≤ j ∧ j < 0 + xs.length := ⟨Nat.zero_le j, by omega⟩
    rw [ite_pos_eq _ _ ht, Nat.sub_zero]
  · have hf : ¬ (0 ≤ j ∧ j < 0 + xs.length) := by omega
    rw [ite_neg_eq _ _ hf, Radix.get_empty]
    exact (listNth_none_of_ge xs (by omega)).symm

theorem bindResults_eq_ofListDepthAux {D : Dialect}
    (d slot : Nat) (vs : List D.Val) (env : Radix D.Val) :
    bindResults d slot vs env = Radix.ofListDepthAux d vs slot env := by
  induction vs generalizing slot env with
  | nil => rfl
  | cons v rest ih => exact ih (slot + 1) (env.putDepth d slot v)

/-! ### Token-Free `ValRadix` Characterizations -/

theorem valRadixHasTokBool_eq_false_iff_get :
    (r : ValRadix) →
    (valRadixHasTokBool r = false ↔ ∀ idx v, r.toRadix.get idx = some v → valHasTokBool v = false)
  | .empty =>
    ⟨(fun _ _ _ hg => nomatch hg), fun _ => rfl⟩
  | .leaf v =>
    ⟨(fun hv idx v' hg => by
       cases idx with
       | zero => injection hg with hEq; subst hEq; exact hv
       | succ _ => nomatch hg),
     fun hAll => hAll 0 v rfl⟩
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 => by
    have ihChild : ∀ k, k < 16 →
        (valRadixHasTokBool (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) = false ↔
         ∀ q v, (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).toRadix.get q = some v →
           valHasTokBool v = false) := by
      intro k hk
      rcases wf_nibble_cases k hk with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact valRadixHasTokBool_eq_false_iff_get c0
      · exact valRadixHasTokBool_eq_false_iff_get c1
      · exact valRadixHasTokBool_eq_false_iff_get c2
      · exact valRadixHasTokBool_eq_false_iff_get c3
      · exact valRadixHasTokBool_eq_false_iff_get c4
      · exact valRadixHasTokBool_eq_false_iff_get c5
      · exact valRadixHasTokBool_eq_false_iff_get c6
      · exact valRadixHasTokBool_eq_false_iff_get c7
      · exact valRadixHasTokBool_eq_false_iff_get c8
      · exact valRadixHasTokBool_eq_false_iff_get c9
      · exact valRadixHasTokBool_eq_false_iff_get c10
      · exact valRadixHasTokBool_eq_false_iff_get c11
      · exact valRadixHasTokBool_eq_false_iff_get c12
      · exact valRadixHasTokBool_eq_false_iff_get c13
      · exact valRadixHasTokBool_eq_false_iff_get c14
      · exact valRadixHasTokBool_eq_false_iff_get c15
    constructor
    · intro h idx v hg
      simp only [valRadixHasTokBool, Bool.or_eq_false_iff] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
      simp only [ValRadix.toRadix] at hg
      rw [Radix.get_node_eq] at hg
      have hk : idx % 16 < 16 := Nat.mod_lt idx (by decide)
      rw [valRadix_toRadix_dispatch (idx % 16) hk] at hg
      have hCk : valRadixHasTokBool (dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) = false := by
        rcases wf_nibble_cases (idx % 16) hk with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        · rw [h]; assumption
      exact (ihChild (idx % 16) hk).mp hCk (idx / 16) v hg
    · intro hAll
      have hCk : ∀ k, k < 16 →
          valRadixHasTokBool (dispatch16 k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) = false := by
        intro k hk
        rw [ihChild k hk]
        intro q v hq
        apply hAll (16 * q + k) v
        simp only [ValRadix.toRadix]; rw [Radix.get_node_eq]
        have hm : (16 * q + k) % 16 = k := by omega
        have hd : (16 * q + k) / 16 = q := by omega
        rw [hm, hd, valRadix_toRadix_dispatch k hk]; exact hq
      simp only [valRadixHasTokBool, Bool.or_eq_false_iff]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hCk 0 (by decide), hCk 1 (by decide)⟩, hCk 2 (by decide)⟩, hCk 3 (by decide)⟩,
        hCk 4 (by decide)⟩, hCk 5 (by decide)⟩, hCk 6 (by decide)⟩, hCk 7 (by decide)⟩,
        hCk 8 (by decide)⟩, hCk 9 (by decide)⟩, hCk 10 (by decide)⟩, hCk 11 (by decide)⟩,
        hCk 12 (by decide)⟩, hCk 13 (by decide)⟩, hCk 14 (by decide)⟩, hCk 15 (by decide)⟩

private theorem valRadixHasTokBool_ofRadix_replaceChild16Sz
    (r sz : Nat) (hr : r < 16)
    (newChild c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix Val)
    (hNew : valRadixHasTokBool (ValRadix.ofRadix newChild) = false)
    (hOld : valRadixHasTokBool (ValRadix.ofRadix (.node 0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)) = false) :
    valRadixHasTokBool (ValRadix.ofRadix (replaceChild16Sz r sz newChild c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)) = false := by
  simp only [ValRadix.ofRadix, valRadixHasTokBool, Bool.or_eq_false_iff] at hOld
  rcases hOld with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  rcases wf_nibble_cases r hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [replaceChild16Sz, replaceSet4, ValRadix.ofRadix, valRadixHasTokBool,
          hNew, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem valRadixHasTokBool_ofRadix_putDepth
    (d : Nat) (t : Radix Val) (idx : Nat) (v : Val)
    (hT : valRadixHasTokBool (ValRadix.ofRadix t) = false)
    (hV : valHasTokBool v = false) :
    valRadixHasTokBool (ValRadix.ofRadix (t.putDepth d idx v)) = false := by
  induction d generalizing t idx with
  | zero =>
    cases idx with
    | zero => exact hV
    | succ _ => exact hT
  | succ d ih =>
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    cases t with
    | empty =>
      rw [Radix.putDepth_succ]; dsimp only
      apply valRadixHasTokBool_ofRadix_replaceChild16Sz (idx % 16) _ hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (ih .empty (idx / 16) rfl) rfl
    | leaf v0 =>
      rw [Radix.putDepth_succ]; dsimp only
      have hv0 : valHasTokBool v0 = false := hT
      have hChild : valRadixHasTokBool (ValRadix.ofRadix (match Nat.beq (idx % 16) 0 with | true => .leaf v0 | false => .empty)) = false := by
        cases Nat.beq (idx % 16) 0 <;> simp [ValRadix.ofRadix, valRadixHasTokBool, hv0]
      apply valRadixHasTokBool_ofRadix_replaceChild16Sz (idx % 16) _ hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (ih _ (idx / 16) hChild)
      simp [ValRadix.ofRadix, valRadixHasTokBool, hv0]
    | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.putNode16_eq _ (idx % 16) (idx / 16) sz hr]; dsimp only
      have hOld0 : valRadixHasTokBool (ValRadix.ofRadix (.node 0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)) = false := hT
      have hChild : valRadixHasTokBool (ValRadix.ofRadix (dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)) = false := by
        simp only [ValRadix.ofRadix, valRadixHasTokBool, Bool.or_eq_false_iff] at hT
        rcases hT with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
        rcases wf_nibble_cases (idx % 16) hr with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        · rw [h]; simp [dispatch16, dispatch4, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
      exact valRadixHasTokBool_ofRadix_replaceChild16Sz (idx % 16) _ hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (ih _ (idx / 16) hChild) hOld0

private theorem valRadixHasTokBool_splatAux (d : Nat) (v : Val) (k : Nat) (acc : Radix Val)
    (hV : valHasTokBool v = false)
    (hAcc : valRadixHasTokBool (ValRadix.ofRadix acc) = false) :
    valRadixHasTokBool (ValRadix.ofRadix (Radix.splatAux d v k acc)) = false := by
  induction k generalizing acc with
  | zero => exact hAcc
  | succ k' ih =>
    exact ih (acc.putDepth d k' v) (valRadixHasTokBool_ofRadix_putDepth d acc k' v hAcc hV)

private theorem valRadixHasTokBool_sliceAux (src : ValRadix) (lo d k : Nat) (acc res : Radix Val)
    (hSrc : valRadixHasTokBool src = false)
    (hAcc : valRadixHasTokBool (ValRadix.ofRadix acc) = false)
    (hEq : sliceValRadixAux src lo d k acc = some res) :
    valRadixHasTokBool (ValRadix.ofRadix res) = false := by
  induction k generalizing acc with
  | zero =>
    injection hEq with h1; subst h1; exact hAcc
  | succ k' ih =>
    unfold sliceValRadixAux at hEq
    cases hGet : src.get (lo + k') with
    | none => rw [hGet] at hEq; nomatch hEq
    | some v =>
      rw [hGet] at hEq
      rw [ValRadix.get_eq_toRadix] at hGet
      have hv : valHasTokBool v = false :=
        (valRadixHasTokBool_eq_false_iff_get src).mp hSrc (lo + k') v hGet
      exact ih (acc.putDepth d k' v) (valRadixHasTokBool_ofRadix_putDepth d acc k' v hAcc hv) hEq

private theorem valRadixHasTokBool_freezeAux (cells : OptValRadix) (d k : Nat) (acc res : Radix Val)
    (hAcc : valRadixHasTokBool (ValRadix.ofRadix acc) = false)
    (hEq : freezeCellsToSliceAux cells d k acc = some res) :
    valRadixHasTokBool (ValRadix.ofRadix res) = false := by
  induction k generalizing acc with
  | zero =>
    injection hEq with h1; subst h1; exact hAcc
  | succ k' ih =>
    unfold freezeCellsToSliceAux at hEq
    cases hGet : cells.get k' with
    | none => rw [hGet] at hEq; nomatch hEq
    | some cv =>
      rw [hGet] at hEq
      cases cv with
      | carved => nomatch hEq
      | none => nomatch hEq
      | some v =>
        dsimp only at hEq
        cases hTok : valHasTokBool v with
        | true => try rw [hTok] at hEq; nomatch hEq
        | false =>
          try rw [hTok] at hEq
          simp only [Bool.false_eq_true, ↓reduceIte] at hEq
          exact ih (acc.putDepth d k' v) (valRadixHasTokBool_ofRadix_putDepth d acc k' v hAcc hTok) hEq

private theorem valRadixHasTokBool_upd {r r' : ValRadix} {idx : Nat} {v : Val}
    (hR : valRadixHasTokBool r = false) (hV : valHasTokBool v = false)
    (hUpd : r.upd idx v = some r') :
    valRadixHasTokBool r' = false := by
  rw [ValRadix.upd_eq_toRadix] at hUpd
  cases hT : r.toRadix.upd idx v with
  | none => rw [hT] at hUpd; nomatch hUpd
  | some t' =>
    rw [hT] at hUpd; injection hUpd with hEq; subst hEq
    rw [valRadixHasTokBool_eq_false_iff_get]
    intro j w hj
    rw [ValRadix.toRadix_ofRadix] at hj
    by_cases hji : j = idx
    · subst hji
      rw [Radix.get_upd_self hT] at hj
      injection hj with hEq; subst hEq; exact hV
    · rw [Radix.get_upd_ne hT hji] at hj
      exact (valRadixHasTokBool_eq_false_iff_get r).mp hR j w hj

/-! ### `splitOptValRadixAux` Lookup Characterization -/

private theorem splitOptValRadixAux_get
    (src : OptValRadix) (off d m : Nat) (acc res : Radix OptVal)
    (hBd : Radix.BoundedDepth d acc) (hFit : m ≤ 16 ^ d)
    (hEq : splitOptValRadixAux src off d m acc = some res) :
    (∀ j, j < m → ∃ cv, src.toRadix.get (off + j) = some cv ∧ res.get j = some cv) ∧
    (∀ j, m ≤ j → res.get j = acc.get j) := by
  induction m generalizing acc with
  | zero =>
    injection hEq with h1; subst h1
    exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ i ih =>
    unfold splitOptValRadixAux at hEq
    cases hGet : src.get (off + i) with
    | none => rw [hGet] at hEq; nomatch hEq
    | some cv =>
      rw [hGet] at hEq
      have hiPow : i < 16 ^ d := by omega
      have hBd' : Radix.BoundedDepth d (acc.putDepth d i cv) :=
        Radix.boundedDepth_putDepth d acc i cv hBd
      have ⟨hBelow, hAbove⟩ := ih (acc.putDepth d i cv) hBd' (by omega) hEq
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases hji : j < i
        · exact hBelow j hji
        · have hEqI : j = i := by omega
          subst hEqI
          refine ⟨cv, (OptValRadix.get_eq_toRadix src (off + j)).symm.trans hGet, ?_⟩
          rw [hAbove j (Nat.le_refl j)]
          exact Radix.get_putDepth_self d acc j cv hiPow
      · intro j hj
        rw [hAbove j (by omega)]
        exact Radix.get_putDepth_ne d acc i j cv hBd hiPow (by omega)

private theorem splitOptValRadixAux_some_inv
    (src : OptValRadix) (off m : Nat) (res : Radix OptVal)
    (hEq : splitOptValRadixAux src off (Radix.depthFor m) m .empty = some res)
    {j : Nat} {cv : OptVal} (hGet : res.get j = some cv) :
    j < m ∧ src.toRadix.get (off + j) = some cv := by
  have ⟨hBelow, hAbove⟩ :=
    splitOptValRadixAux_get src off (Radix.depthFor m) m .empty res
      (Radix.boundedDepth_empty _) (Radix.le_pow_depthFor m) hEq
  by_cases hj : j < m
  · rcases hBelow j hj with ⟨cv', hSrc, hRes⟩
    rw [hGet] at hRes; injection hRes with h1; subst h1
    exact ⟨hj, hSrc⟩
  · have hNone : res.get j = none := hAbove j (by omega)
    rw [hGet] at hNone; nomatch hNone

/-! ### Value Token-Typing (`valTokTyped`) & Type Table Soundness -/

/-- Fuel-indexed value token-typing:
    - Non-linear types (`bitsTest linear ty = false`) require `valHasTokBool v = false`;
    - Linear `.Agg fieldTys` values are either token-free (e.g. `.Unit` left by `Take`) or
      `.Agg _ fields` whose populated fields recursively satisfy `valTokTypedFuel`. -/
def valTokTypedFuel : Nat → Radix TyShape → Nat → Val → TyIx → Prop
  | 0, _, linear, v, ty =>
    if bitsTest linear ty then True else valHasTokBool v = false
  | fuel + 1, types, linear, v, ty =>
    if bitsTest linear ty then
      valHasTokBool v = false ∨
      match types.get ty with
      | some .Tok => True
      | some (.Param _) => True
      | some (.Agg fieldTys) =>
        match v with
        | .Agg _ fields =>
          ∀ idx fTy fv,
            fieldTys.get idx = some fTy →
            fields.toRadix.get idx = some fv →
            valTokTypedFuel fuel types linear fv fTy
        | _ => False
      | _ => False
    else
      valHasTokBool v = false

/-- Canonical value token-typing at topological depth `ty + 1`. -/
def valTokTyped (types : Radix TyShape) (linear : Nat) (v : Val) (ty : TyIx) : Prop :=
  valTokTypedFuel (ty + 1) types linear v ty

/-- Pairwise value token-typing of a `List Val` against `List TyIx`. -/
def valsListTokTyped (types : Radix TyShape) (linear : Nat) : List Val → List TyIx → Prop
  | [], [] => True
  | v :: vs, ty :: tys => valTokTyped types linear v ty ∧ valsListTokTyped types linear vs tys
  | _, _ => False

theorem valTokTypedFuel_of_noTok {fuel : Nat} {types : Radix TyShape} {linear : Nat}
    {v : Val} {ty : TyIx} (hv : valHasTokBool v = false) :
    valTokTypedFuel fuel types linear v ty := by
  cases fuel with
  | zero =>
    unfold valTokTypedFuel
    cases bitsTest linear ty <;> simp [hv]
  | succ f =>
    unfold valTokTypedFuel
    cases bitsTest linear ty <;> simp [hv]

theorem valTokTyped_of_noTok {types : Radix TyShape} {linear : Nat}
    {v : Val} {ty : TyIx} (hv : valHasTokBool v = false) :
    valTokTyped types linear v ty :=
  valTokTypedFuel_of_noTok hv

theorem valTokTypedFuel_nonLinear {fuel : Nat} {types : Radix TyShape} {linear : Nat}
    {v : Val} {ty : TyIx} (hLin : bitsTest linear ty = false)
    (h : valTokTypedFuel fuel types linear v ty) :
    valHasTokBool v = false := by
  cases fuel <;> simp [valTokTypedFuel, hLin] at h <;> exact h

theorem valTokTyped_nonLinear {types : Radix TyShape} {linear : Nat}
    {v : Val} {ty : TyIx} (hLin : bitsTest linear ty = false)
    (h : valTokTyped types linear v ty) :
    valHasTokBool v = false :=
  valTokTypedFuel_nonLinear hLin h

theorem wfTypesAux_entry {types : Radix TyShape} {linear bound ty : Nat}
    (h : wfTypesAux types linear bound = true) (hLt : ty < bound) :
    wfTypeEntry types linear ty = true :=
  allNatBelow_get h hLt

theorem wfTypes_entry {types : Radix TyShape} {linear : Nat} {ty : TyIx}
    (h : wfTypes types linear = true) (hLt : ty < types.size) :
    wfTypeEntry types linear ty = true :=
  wfTypesAux_entry h hLt

theorem allFieldsBelow_get {ty : TyIx} {fields : Radix TyIx} {idx : Nat} {fTy : TyIx}
    (hAll : allFieldsBelow ty fields = true) (hGet : fields.get idx = some fTy) :
    fTy < ty :=
  natBlt_eq_true.mp (Radix.all_get (p := fun f => natBlt f ty) hAll hGet)

theorem anyLinearField_false_get {linear : Nat} {fields : Radix TyIx} {idx : Nat} {fTy : TyIx}
    (hNone : anyLinearField linear fields = false) (hGet : fields.get idx = some fTy) :
    bitsTest linear fTy = false :=
  Radix.any_false_get (p := fun f => bitsTest linear f) hNone hGet

private theorem valTokTypedFuel_eq_below (types : Radix TyShape) (linear : Nat)
    (hWf : wfTypes types linear = true) :
    ∀ (bound : Nat) {ty : Nat}, ty < bound → ty < types.size →
      ∀ {fuel : Nat}, ty + 1 ≤ fuel → ∀ (v : Val),
        (valTokTypedFuel fuel types linear v ty ↔ valTokTyped types linear v ty) := by
  intro bound
  induction bound with
  | zero => intro _ hLt; nomatch hLt
  | succ b ih =>
    intro ty hLtB hLtSz fuel hGe v
    by_cases hSub : ty < b
    · exact ih hSub hLtSz hGe v
    · have hEqB : ty = b := by omega
      subst hEqB
      cases fuel with
      | zero => nomatch hGe
      | succ f' =>
        unfold valTokTyped
        simp only [valTokTypedFuel]
        cases hLin : bitsTest linear ty with
        | false => exact Iff.rfl
        | true =>
          simp only [↓reduceIte]
          cases hSh : types.get ty with
          | none => exact Iff.rfl
          | some sh =>
            cases sh with
            | Agg fieldTys =>
              cases v with
              | Agg tag fields =>
                have hEntry := wfTypes_entry hWf hLtSz
                unfold wfTypeEntry at hEntry
                rw [hSh, hLin] at hEntry
                simp only [Bool.and_eq_true] at hEntry
                have hBelow : allFieldsBelow ty fieldTys = true := hEntry.1.1
                constructor
                · intro hL
                  rcases hL with hNo | hFields
                  · exact Or.inl hNo
                  · right
                    intro idx fTy fv hGetF hGetV
                    have hfLt : (fTy : Nat) < ty := allFieldsBelow_get hBelow hGetF
                    have h1 := (ih hfLt (Nat.lt_trans hfLt hLtSz) (Nat.le_trans hfLt (Nat.le_of_succ_le_succ hGe)) fv).mp
                      (hFields idx fTy fv hGetF hGetV)
                    exact (ih hfLt (Nat.lt_trans hfLt hLtSz) hfLt fv).mpr h1
                · intro hR
                  rcases hR with hNo | hFields
                  · exact Or.inl hNo
                  · right
                    intro idx fTy fv hGetF hGetV
                    have hfLt : (fTy : Nat) < ty := allFieldsBelow_get hBelow hGetF
                    have h1 := (ih hfLt (Nat.lt_trans hfLt hLtSz) hfLt fv).mp (hFields idx fTy fv hGetF hGetV)
                    exact (ih hfLt (Nat.lt_trans hfLt hLtSz) (Nat.le_trans hfLt (Nat.le_of_succ_le_succ hGe)) fv).mpr h1
              | _ => exact Iff.rfl
            | _ => exact Iff.rfl

theorem valTokTypedFuel_eq_of_ge {types : Radix TyShape} {linear : Nat}
    (hWf : wfTypes types linear = true) {ty : TyIx} (hLt : ty < types.size)
    {fuel : Nat} (hGe : ty + 1 ≤ fuel) (v : Val) :
    valTokTypedFuel fuel types linear v ty ↔ valTokTyped types linear v ty :=
  valTokTypedFuel_eq_below types linear hWf (ty + 1) (Nat.lt_succ_self ty) hLt hGe v

theorem valTokTyped_agg_field {types : Radix TyShape} {linear : Nat}
    (hWf : wfTypes types linear = true)
    {aggTy : TyIx} {fieldTys : Radix TyIx} {tag : Nat} {fields : ValRadix}
    (hLt : aggTy < types.size)
    (hSh : types.get aggTy = some (.Agg fieldTys))
    (hTyped : valTokTyped types linear (.Agg tag fields) aggTy)
    {idx : Nat} {fTy : TyIx} {fv : Val}
    (hGetF : fieldTys.get idx = some fTy)
    (hGetV : fields.toRadix.get idx = some fv) :
    valTokTyped types linear fv fTy := by
  unfold valTokTyped valTokTypedFuel at hTyped
  cases hLin : bitsTest linear aggTy with
  | false =>
    simp only [hLin, Bool.false_eq_true, ↓reduceIte] at hTyped
    have hfv : valHasTokBool fv = false :=
      (valRadixHasTokBool_eq_false_iff_get fields).mp hTyped idx fv hGetV
    exact valTokTyped_of_noTok hfv
  | true =>
    simp only [hLin, hSh, ↓reduceIte] at hTyped
    rcases hTyped with hNo | hFields
    · have hfv : valHasTokBool fv = false :=
        (valRadixHasTokBool_eq_false_iff_get fields).mp hNo idx fv hGetV
      exact valTokTyped_of_noTok hfv
    · have hEntry := wfTypes_entry hWf hLt
      unfold wfTypeEntry at hEntry
      rw [hSh] at hEntry
      simp only [Bool.and_eq_true] at hEntry
      have hfLt : fTy < aggTy := allFieldsBelow_get hEntry.1.1 hGetF
      exact (valTokTypedFuel_eq_of_ge hWf (Nat.lt_trans hfLt hLt) hfLt fv).mp
        (hFields idx fTy fv hGetF hGetV)

theorem valTokTyped_mk_agg {types : Radix TyShape} {linear : Nat}
    (hWf : wfTypes types linear = true)
    {aggTy : TyIx} {fieldTys : Radix TyIx} {tag : Nat} {fields : ValRadix}
    (hLt : aggTy < types.size)
    (hSh : types.get aggTy = some (.Agg fieldTys))
    (hDom : ∀ idx fv, fields.toRadix.get idx = some fv →
      valHasTokBool fv = false ∨ ∃ fTy, fieldTys.get idx = some fTy)
    (hFields : ∀ idx fTy fv,
      fieldTys.get idx = some fTy →
      fields.toRadix.get idx = some fv →
      valTokTyped types linear fv fTy) :
    valTokTyped types linear (.Agg tag fields) aggTy := by
  have hEntry := wfTypes_entry hWf hLt
  unfold wfTypeEntry at hEntry
  rw [hSh] at hEntry
  simp only [Bool.and_eq_true] at hEntry
  have hBelow : allFieldsBelow aggTy fieldTys = true := hEntry.1.1
  have hBeqLin : Bool.beq (bitsTest linear aggTy) (anyLinearField linear fieldTys) = true := hEntry.1.2
  unfold valTokTyped valTokTypedFuel
  cases hLin : bitsTest linear aggTy with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hLin] at hBeqLin
    have hNoLinField : anyLinearField linear fieldTys = false := by
      cases hA : anyLinearField linear fieldTys with
      | false => rfl
      | true => rw [hA] at hBeqLin; nomatch hBeqLin
    change valRadixHasTokBool fields = false
    rw [valRadixHasTokBool_eq_false_iff_get]
    intro idx fv hGetV
    rcases hDom idx fv hGetV with hNo | ⟨fTy, hGetF⟩
    · exact hNo
    · have hfLin : bitsTest linear fTy = false := anyLinearField_false_get hNoLinField hGetF
      exact valTokTyped_nonLinear hfLin (hFields idx fTy fv hGetF hGetV)
  | true =>
    simp only [↓reduceIte, hSh]
    right
    intro idx fTy fv hGetF hGetV
    have hfLt : fTy < aggTy := allFieldsBelow_get hBelow hGetF
    exact (valTokTypedFuel_eq_of_ge hWf (Nat.lt_trans hfLt hLt) hfLt fv).mpr
      (hFields idx fTy fv hGetF hGetV)

/-! ### Cross-Function `typesCompatible` & Operand Typing Soundness -/

private theorem typesCompatibleRadix_get
    {fuel : Nat} {tA : Radix TyShape} {linA : Nat} {fsA : Radix TyIx}
    {tB : Radix TyShape} {linB : Nat} {fsB : Radix TyIx}
    (hCompat : typesCompatibleRadix fuel tA linA fsA tB linB fsB = true)
    {idx : Nat} {fTyB : TyIx} (hGetB : fsB.get idx = some fTyB) :
    ∃ fTyA, fsA.get idx = some fTyA ∧
      typesCompatibleFuel fuel tA linA fTyA tB linB fTyB = true :=
  Radix.zipAll_get_right hCompat hGetB

theorem typesCompatibleFuel_sound :
    ∀ (fuel : Nat) {tA : Radix TyShape} {linA : Nat} {tyA : TyIx}
      {tB : Radix TyShape} {linB : Nat} {tyB : TyIx} {v : Val},
      wfTypes tA linA = true →
      wfTypes tB linB = true →
      typesCompatibleFuel fuel tA linA tyA tB linB tyB = true →
      valTokTyped tA linA v tyA →
      valTokTyped tB linB v tyB
  | 0, _, _, _, _, _, _, _, _, _, hC, _ => by nomatch hC
  | fuel + 1, tA, linA, tyA, tB, linB, tyB, v, hWfA, hWfB, hC, hTyped => by
    change (match natBlt tyA tA.size && natBlt tyB tB.size with
      | false => false
      | true =>
        match bitsTest linA tyA, bitsTest linB tyB with
        | false, false => true
        | false, true =>
          match tB.get tyB with
          | some (.Param _) => true
          | _ => false
        | true, false => false
        | true, true =>
          match tA.get tyA, tB.get tyB with
          | _, some (.Param _) => true
          | some .Tok, some .Tok => true
          | some (.Agg fsA), some (.Agg fsB) =>
            Nat.beq fsA.size fsB.size && typesCompatibleRadix fuel tA linA fsA tB linB fsB
          | _, _ => false) = true at hC
    cases hBounds : (natBlt tyA tA.size && natBlt tyB tB.size) with
    | false => rw [hBounds] at hC; nomatch hC
    | true =>
      rw [hBounds] at hC; dsimp only at hC
      simp only [Bool.and_eq_true, natBlt_eq_true] at hBounds
      rcases hBounds with ⟨hLtA, hLtB⟩
      cases hLA : bitsTest linA tyA <;> cases hLB : bitsTest linB tyB
      · exact valTokTyped_of_noTok (valTokTyped_nonLinear hLA hTyped)
      · exact valTokTyped_of_noTok (valTokTyped_nonLinear hLA hTyped)
      · simp [hLA, hLB] at hC
      · rw [hLA, hLB] at hC; dsimp only at hC
        cases hShB : tB.get tyB with
        | none =>
          rw [hShB] at hC
          cases tA.get tyA <;> simp at hC
        | some shB =>
          rw [hShB] at hC
          cases shB with
          | Param _ =>
            unfold valTokTyped valTokTypedFuel
            simp [hLB, hShB]
          | Tok =>
            cases hShA : tA.get tyA with
            | none => simp [hShA] at hC
            | some shA =>
              rw [hShA] at hC
              cases shA <;> try (simp at hC)
              unfold valTokTyped valTokTypedFuel
              simp [hLB, hShB]
          | Agg fsB =>
            cases hShA : tA.get tyA with
            | none => simp [hShA] at hC
            | some shA =>
              rw [hShA] at hC
              cases shA with
              | Agg fsA =>
                simp only [Bool.and_eq_true] at hC
                rcases hC with ⟨_, hListC⟩
                unfold valTokTyped valTokTypedFuel at hTyped
                rw [hLA, hShA] at hTyped; simp only [↓reduceIte] at hTyped
                rcases hTyped with hNo | hFieldsA
                · exact valTokTyped_of_noTok hNo
                · cases v with
                  | Agg tag fields =>
                    unfold valTokTyped valTokTypedFuel
                    simp only [hLB, ↓reduceIte, hShB]
                    right
                    intro idx fTyB fv hGetB hGetV
                    rcases typesCompatibleRadix_get hListC hGetB with ⟨fTyA, hGetA, hFieldC⟩
                    have hEA := wfTypes_entry hWfA hLtA
                    unfold wfTypeEntry at hEA; rw [hShA] at hEA
                    simp only [Bool.and_eq_true] at hEA
                    have hfLtA : fTyA < tyA := allFieldsBelow_get hEA.1.1 hGetA
                    have hFieldTypedA : valTokTyped tA linA fv fTyA :=
                      (valTokTypedFuel_eq_of_ge hWfA (Nat.lt_trans hfLtA hLtA) hfLtA fv).mp
                        (hFieldsA idx fTyA fv hGetA hGetV)
                    have hFieldTypedB : valTokTyped tB linB fv fTyB :=
                      typesCompatibleFuel_sound fuel hWfA hWfB hFieldC hFieldTypedA
                    have hEB := wfTypes_entry hWfB hLtB
                    unfold wfTypeEntry at hEB; rw [hShB] at hEB
                    simp only [Bool.and_eq_true] at hEB
                    have hfLtB : fTyB < tyB := allFieldsBelow_get hEB.1.1 hGetB
                    exact (valTokTypedFuel_eq_of_ge hWfB (Nat.lt_trans hfLtB hLtB) hfLtB fv).mpr hFieldTypedB
                  | _ => exact False.elim hFieldsA
              | _ => simp at hC
          | _ =>
            cases hShA : tA.get tyA with
            | none => rw [hShA] at hC; nomatch hC
            | some shA => rw [hShA] at hC; cases shA <;> simp at hC

theorem typesCompatible_sound {tA : Radix TyShape} {linA : Nat} {tyA : TyIx}
    {tB : Radix TyShape} {linB : Nat} {tyB : TyIx} {v : Val}
    (hWfA : wfTypes tA linA = true) (hWfB : wfTypes tB linB = true)
    (hC : typesCompatible tA linA tyA tB linB tyB = true)
    (hTyped : valTokTyped tA linA v tyA) :
    valTokTyped tB linB v tyB :=
  typesCompatibleFuel_sound (tyA + tyB + 1) hWfA hWfB hC hTyped

/-- Semantic connection between an `OpndKind` produced by `wfConsumeOpnd` and its runtime `Val`. -/
def opndKindSound (types : Radix TyShape) (linear : Nat) (ok : OpndKind) (v : Val) : Prop :=
  match ok with
  | .slot sTy sh =>
    sTy < types.size ∧ types.get sTy = some sh ∧ valTokTyped types linear v sTy
  | .lit lv =>
    v = lv ∧ valHasTokBool v = false

def opndKindsSound (types : Radix TyShape) (linear : Nat) : List OpndKind → List Val → Prop
  | [], [] => True
  | ok :: oks, v :: vs => opndKindSound types linear ok v ∧ opndKindsSound types linear oks vs
  | _, _ => False

theorem opndKindsSound_length {types : Radix TyShape} {linear : Nat}
    {oks : List OpndKind} {vs : List Val}
    (h : opndKindsSound types linear oks vs) : oks.length = vs.length := by
  induction oks generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => exact False.elim h
  | cons _ rest ih =>
    cases vs with
    | nil => exact False.elim h
    | cons _ vrest => exact congrArg Nat.succ (ih h.2)

theorem opndMatchesTy_sound {types : Radix TyShape} {linear : Nat}
    {ok : OpndKind} {v : Val} {ty : TyIx}
    (hOk : opndKindSound types linear ok v)
    (hMatch : opndMatchesTy types linear ok ty = true) :
    valTokTyped types linear v ty := by
  cases ok with
  | slot sTy sh =>
    have hEq : sTy = ty := Nat.eq_of_beq_eq_true hMatch
    subst hEq
    exact hOk.2.2
  | lit lv =>
    exact valTokTyped_of_noTok hOk.2

theorem opndsMatchTys_sound {types : Radix TyShape} {linear : Nat}
    {oks : List OpndKind} {vs : List Val} {tys : List TyIx}
    (hOks : opndKindsSound types linear oks vs)
    (hMatch : opndsMatchTys types linear oks tys = true) :
    vs.length = tys.length ∧ valsListTokTyped types linear vs tys := by
  induction oks generalizing vs tys with
  | nil =>
    cases vs with
    | cons _ _ => exact False.elim hOks
    | nil =>
      cases tys with
      | nil => exact ⟨rfl, trivial⟩
      | cons _ _ => nomatch hMatch
  | cons ok orest ih =>
    cases vs with
    | nil => exact False.elim hOks
    | cons v vrest =>
      cases tys with
      | nil => nomatch hMatch
      | cons ty trest =>
        unfold opndsMatchTys at hMatch
        cases hM1 : opndMatchesTy types linear ok ty with
        | false => rw [hM1] at hMatch; nomatch hMatch
        | true =>
          rw [hM1] at hMatch
          have ⟨hLen, hTail⟩ := ih hOks.2 hMatch
          exact ⟨congrArg Nat.succ hLen, opndMatchesTy_sound hOks.1 hM1, hTail⟩

theorem opndPrimaryShape_arr_or_slice_noTok {types : Radix TyShape} {linear : Nat}
    (hWf : wfTypes types linear = true) {ok : OpndKind} {v : Val} {sh : TyShape}
    (hOk : opndKindSound types linear ok v)
    (hPrim : opndPrimaryShape ok = some sh)
    (hArrOrSlice : (∃ e n, sh = .Arr e n) ∨ (∃ e, sh = .Slice e)) :
    valHasTokBool v = false := by
  cases ok with
  | lit _ => exact hOk.2
  | slot sTy sSh =>
    injection hPrim with hEq; subst hEq
    rcases hOk with ⟨hLt, hGet, hTyped⟩
    have hEntry := wfTypes_entry hWf hLt
    unfold wfTypeEntry at hEntry
    rw [hGet] at hEntry
    rcases hArrOrSlice with ⟨e, n, rfl⟩ | ⟨e, rfl⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hEntry
      exact valTokTyped_nonLinear hEntry.1.2 hTyped
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hEntry
      exact valTokTyped_nonLinear hEntry.1.2 hTyped

theorem callArgsCompatible_sound
    {callerTypes : Radix TyShape} {callerLin : Nat}
    {argKinds : List OpndKind} {argVals : List Val}
    {cTypes : Radix TyShape} {cLin : Nat} {cParams : List TyIx}
    (hWfCaller : wfTypes callerTypes callerLin = true)
    (hWfCallee : wfTypes cTypes cLin = true)
    (hKinds : opndKindsSound callerTypes callerLin argKinds argVals)
    (hCompat : callArgsCompatible callerTypes callerLin argKinds cTypes cLin cParams = true) :
    argVals.length = cParams.length ∧ valsListTokTyped cTypes cLin argVals cParams := by
  induction argKinds generalizing argVals cParams with
  | nil =>
    cases argVals with
    | cons _ _ => exact False.elim hKinds
    | nil =>
      cases cParams with
      | nil => exact ⟨rfl, trivial⟩
      | cons _ _ => nomatch hCompat
  | cons ok orest ih =>
    cases argVals with
    | nil => exact False.elim hKinds
    | cons v vrest =>
      cases cParams with
      | nil =>
        cases ok <;> nomatch hCompat
      | cons pTy prest =>
        cases ok with
        | slot aTy aSh =>
          unfold callArgsCompatible at hCompat
          cases hTC : typesCompatible callerTypes callerLin aTy cTypes cLin pTy with
          | false => simp [hTC] at hCompat
          | true =>
            simp only [hTC, ↓reduceIte] at hCompat
            have ⟨hLen, hTail⟩ := ih hKinds.2 hCompat
            exact ⟨congrArg Nat.succ hLen,
                   typesCompatible_sound hWfCaller hWfCallee hTC hKinds.1.2.2,
                   hTail⟩
        | lit lv =>
          unfold callArgsCompatible at hCompat
          dsimp only at hCompat
          cases hOkB : (if bitsTest cLin pTy then
                          match cTypes.get pTy with | some (.Param _) => true | _ => false
                        else natBlt pTy cTypes.size) with
          | false => simp [hOkB] at hCompat
          | true =>
            simp only [hOkB, ↓reduceIte] at hCompat
            have ⟨hLen, hTail⟩ := ih hKinds.2 hCompat
            exact ⟨congrArg Nat.succ hLen, valTokTyped_of_noTok hKinds.1.2, hTail⟩

/-! ### Per-Operation `coreStepOp` Disjointness & Typing Preservation -/

private theorem stepSingleNoTok {types : Radix TyShape} {linear : Nat}
    {argVals : List Val} {v : Val} {resTys : List TyIx} {tr : CoreTrace}
    (hv : valHasTokBool v = false) :
    tr = tr ∧
    valsDisjoint [v] ∧
    (∀ a, listValAddr [v] a → listValAddr argVals a) ∧
    ([v].length = resTys.length → valsListTokTyped types linear [v] resTys) := by
  have ⟨hDisj, hNoAddr⟩ := listNoTok_disjoint (vs := [v]) (by intro x hx; simp at hx; subst hx; exact hv)
  refine ⟨rfl, hDisj, (fun a ha => False.elim (hNoAddr a ha)), ?_⟩
  intro hLen
  cases resTys with
  | nil => nomatch hLen
  | cons rTy rest =>
    cases rest with
    | nil => exact ⟨valTokTyped_of_noTok hv, trivial⟩
    | cons _ _ => nomatch hLen

private theorem evalChkBin_next {b : Bin} {sg : Sg} {w : W} {x y : Nat}
    {st0 : Step Val CoreTrace} {tr tr' : CoreTrace} {resVals : List Val}
    (h : evalChkBin b sg w x y st0 tr = .Next resVals tr') :
    ∃ n, resVals = [.Word w n] ∧ tr' = tr := by
  unfold evalChkBin at h
  cases b <;> cases sg <;> dsimp only at h <;>
  repeat (first
    | contradiction
    | (injection h with h1 h2; exact ⟨_, h1.symm, h2.symm⟩)
    | split at h)

private theorem listAny_false_forall {vs : List Val} (h : vs.any valHasTokBool = false) :
    ∀ v ∈ vs, valHasTokBool v = false := by
  induction vs with
  | nil => intro _ hm; nomatch hm
  | cons x rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    intro v hm
    cases hm with
    | head _ => exact h.1
    | tail _ hTail => exact ih h.2 v hTail

private theorem valsListTokTyped_of_allNoTok {types : Radix TyShape} {linear : Nat}
    {vs : List Val} {tys : List TyIx}
    (hNo : ∀ v ∈ vs, valHasTokBool v = false) (hLen : vs.length = tys.length) :
    valsListTokTyped types linear vs tys := by
  induction vs generalizing tys with
  | nil =>
    cases tys with
    | nil => trivial
    | cons _ _ => nomatch hLen
  | cons v rest ih =>
    cases tys with
    | nil => nomatch hLen
    | cons ty trest =>
      exact ⟨valTokTyped_of_noTok (hNo v (.head _)),
             ih (fun x hx => hNo x (.tail _ hx)) (Nat.succ.inj hLen)⟩

private theorem opndsMatchRadixTys_sound
    {types : Radix TyShape} {linear : Nat} {fieldTys : Radix TyIx}
    {oks : List OpndKind} {vs : List Val} {base : Nat}
    (hKinds : opndKindsSound types linear oks vs)
    (hMatch : opndsMatchRadixTys types linear fieldTys base oks = true) :
    ∀ k fv, listNth vs k = some fv →
      ∃ fTy, fieldTys.get (base + k) = some fTy ∧ valTokTyped types linear fv fTy := by
  induction oks generalizing vs base with
  | nil =>
    cases vs with
    | nil => intro _ _ hg; nomatch hg
    | cons _ _ => exact False.elim hKinds
  | cons ok rest ih =>
    cases vs with
    | nil => exact False.elim hKinds
    | cons v vsRest =>
      change (match fieldTys.get base with
              | none => false
              | some fTy =>
                match opndMatchesTy types linear ok fTy with
                | false => false
                | true => opndsMatchRadixTys types linear fieldTys (base + 1) rest) = true at hMatch
      cases hGet : fieldTys.get base with
      | none => rw [hGet] at hMatch; nomatch hMatch
      | some fTy =>
        rw [hGet] at hMatch; dsimp only at hMatch
        cases hOk : opndMatchesTy types linear ok fTy with
        | false => rw [hOk] at hMatch; nomatch hMatch
        | true =>
          rw [hOk] at hMatch; dsimp only at hMatch
          intro k fv hgv
          cases k with
          | zero =>
            injection hgv with hv; subst hv
            exact ⟨fTy, by simpa using hGet, opndMatchesTy_sound hKinds.1 hOk⟩
          | succ k' =>
            have ⟨fTy', hG', hT'⟩ := ih hKinds.2 hMatch k' fv hgv
            have hIdxEq : base + 1 + k' = base + (k' + 1) := by omega
            rw [hIdxEq] at hG'
            exact ⟨fTy', hG', hT'⟩

private theorem coreStepOp_make_preserves
    {types : Radix TyShape} {linear : Nat} (hWfTypes : wfTypes types linear = true)
    {aggTy : TyIx} (tag : Nat) {argKinds : List OpndKind} {resTys : List TyIx}
    {argVals : List Val}
    (hMakeWf : (match resTys with
      | [rTy] =>
        Nat.beq aggTy rTy && natBlt aggTy types.size &&
        match types.get aggTy with
        | some (.Agg fieldTys) => opndsMatchRadixTys types linear fieldTys 0 argKinds
        | _ => false
      | _ => false) = true)
    (hKinds : opndKindsSound types linear argKinds argVals)
    (hDisj : valsDisjoint argVals) :
    let fields := ValRadix.ofRadix (Radix.ofList argVals)
    valsDisjoint [.Agg tag fields] ∧
    (∀ a, listValAddr [.Agg tag fields] a → listValAddr argVals a) ∧
    ([Val.Agg tag fields].length = resTys.length →
      valsListTokTyped types linear [.Agg tag fields] resTys) := by
  cases resTys with
  | nil => nomatch hMakeWf
  | cons rTy rRest =>
    cases rRest with
    | cons _ _ => nomatch hMakeWf
    | nil =>
      dsimp only at hMakeWf
      simp only [Bool.and_eq_true, natBlt_eq_true] at hMakeWf
      rcases hMakeWf with ⟨⟨hEqTyB, hLtSz⟩, hShMatch⟩
      have hEqTy : aggTy = rTy := Nat.eq_of_beq_eq_true hEqTyB
      subst hEqTy
      cases hSh : types.get aggTy with
      | none => rw [hSh] at hShMatch; nomatch hShMatch
      | some sh =>
        rw [hSh] at hShMatch
        cases sh with
        | Agg fieldTys =>
          have hRadixMatch := opndsMatchRadixTys_sound hKinds hShMatch
          have ⟨hEachDisj, hPairsDisj⟩ := (valsDisjoint_iff_listNth argVals).mp hDisj
          let fields := ValRadix.ofRadix (Radix.ofList argVals)
          have hFieldsGet : ∀ idx, fields.toRadix.get idx = listNth argVals idx := by
            intro idx
            show (ValRadix.ofRadix (Radix.ofList argVals)).toRadix.get idx = listNth argVals idx
            rw [ValRadix.toRadix_ofRadix, Radix.get_ofList]
          have hAggDisj : valDisjoint (.Agg tag fields) := by
            show valRadixDisjoint fields
            rw [valRadixDisjoint_iff_get]
            refine ⟨?_, ?_⟩
            · intro i vi hgi
              rw [hFieldsGet i] at hgi
              exact hEachDisj i vi hgi
            · intro i j vi vj hne hgi hgj
              rw [hFieldsGet i] at hgi; rw [hFieldsGet j] at hgj
              exact hPairsDisj i j vi vj hne hgi hgj
          refine ⟨⟨hAggDisj, (fun _ _ h => h), trivial⟩, ?_, ?_⟩
          · intro a ha
            rcases ha with hAggA | hNil
            · show listValAddr argVals a
              change valRadixAddr fields a at hAggA
              rw [valRadixAddr_iff_get] at hAggA
              rcases hAggA with ⟨idx, vi, hgi, hai⟩
              rw [hFieldsGet idx] at hgi
              exact (listValAddr_iff_listNth argVals a).mpr ⟨idx, vi, hgi, hai⟩
            · exact False.elim hNil
          · intro _
            refine ⟨valTokTyped_mk_agg hWfTypes hLtSz hSh ?_ ?_, trivial⟩
            · intro idx fv hgv
              rw [hFieldsGet idx] at hgv
              rcases hRadixMatch idx fv hgv with ⟨fTy, hf, _⟩
              rw [Nat.zero_add] at hf
              exact Or.inr ⟨fTy, hf⟩
            · intro idx fTy fv hgt hgv
              rw [hFieldsGet idx] at hgv
              rcases hRadixMatch idx fv hgv with ⟨fTy0, hf0, hT0⟩
              rw [Nat.zero_add] at hf0
              rw [hf0] at hgt; injection hgt with hEqF; subst hEqF
              exact hT0
        | _ => nomatch hShMatch

private theorem coreStepOp_take_preserves
    {types : Radix TyShape} {linear : Nat} (hWfTypes : wfTypes types linear = true)
    {idx : Nat} {argKinds : List OpndKind} {resTys : List TyIx}
    {tag : Nat} {fields fields' : ValRadix} {v : Val}
    (hTakeWf : (match argKinds, resTys with
      | [.slot aggTy (.Agg fieldTys)], [rFieldTy, rAggTy] =>
        bitsTest linear aggTy && Nat.beq aggTy rAggTy &&
        match fieldTys.get idx with
        | some fTy => Nat.beq fTy rFieldTy
        | none => false
      | _, _ => false) = true)
    (hKinds : opndKindsSound types linear argKinds [.Agg tag fields])
    (hDisj : valsDisjoint [.Agg tag fields])
    (hGet : fields.get idx = some v)
    (hUpd : fields.upd idx .Unit = some fields') :
    valsDisjoint [v, .Agg tag fields'] ∧
    (∀ a, listValAddr [v, .Agg tag fields'] a → listValAddr [.Agg tag fields] a) ∧
    ([v, Val.Agg tag fields'].length = resTys.length →
      valsListTokTyped types linear [v, .Agg tag fields'] resTys) := by
  cases argKinds with
  | nil => simp at hTakeWf
  | cons ok0 okRest =>
    cases okRest with
    | cons _ _ => simp at hTakeWf
    | nil =>
      cases ok0 with
      | lit _ => simp at hTakeWf
      | slot aggTy sh0 =>
        cases sh0 with
        | Agg fieldTys =>
          cases resTys with
          | nil => simp at hTakeWf
          | cons rFieldTy rRest =>
            cases rRest with
            | nil => simp at hTakeWf
            | cons rAggTy rRest2 =>
              cases rRest2 with
              | cons _ _ => simp at hTakeWf
              | nil =>
                dsimp only at hTakeWf
                simp only [Bool.and_eq_true] at hTakeWf
                rcases hTakeWf with ⟨⟨_, hAggEqB⟩, hFieldMatch⟩
                have hAggEq : aggTy = rAggTy := Nat.eq_of_beq_eq_true hAggEqB
                subst hAggEq
                cases hGetFTy : fieldTys.get idx with
                | none => rw [hGetFTy] at hFieldMatch; nomatch hFieldMatch
                | some fTy =>
                  rw [hGetFTy] at hFieldMatch
                  have hFEq : fTy = rFieldTy := Nat.eq_of_beq_eq_true hFieldMatch
                  subst hFEq
                  rw [ValRadix.get_eq_toRadix] at hGet
                  rw [ValRadix.upd_eq_toRadix] at hUpd
                  cases hT : fields.toRadix.upd idx .Unit with
                  | none => rw [hT] at hUpd; nomatch hUpd
                  | some t' =>
                    rw [hT] at hUpd; injection hUpd with hEqF; subst hEqF
                    have ⟨hEachD, hPairsD⟩ := (valRadixDisjoint_iff_get fields).mp hDisj.1
                    have hvDisj : valDisjoint v := hEachD idx v hGet
                    have hFields'Disj : valRadixDisjoint (ValRadix.ofRadix t') := by
                      rw [valRadixDisjoint_iff_get]
                      refine ⟨?_, ?_⟩
                      · intro i vi hgi
                        rw [ValRadix.toRadix_ofRadix] at hgi
                        by_cases hii : i = idx
                        · subst hii; rw [Radix.get_upd_self hT] at hgi
                          injection hgi with h1; subst h1; trivial
                        · rw [Radix.get_upd_ne hT hii] at hgi
                          exact hEachD i vi hgi
                      · intro i j vi vj hne hgi hgj
                        rw [ValRadix.toRadix_ofRadix] at hgi hgj
                        by_cases hii : i = idx
                        · subst hii; rw [Radix.get_upd_self hT] at hgi
                          injection hgi with h1; subst h1
                          intro a ⟨ha, _⟩; exact ha
                        · by_cases hji : j = idx
                          · subst hji; rw [Radix.get_upd_self hT] at hgj
                            injection hgj with h1; subst h1
                            intro a ⟨_, ha⟩; exact ha
                          · rw [Radix.get_upd_ne hT hii] at hgi
                            rw [Radix.get_upd_ne hT hji] at hgj
                            exact hPairsD i j vi vj hne hgi hgj
                    have hCrossV : ∀ a, valAddr v a → ¬ listValAddr [.Agg tag (ValRadix.ofRadix t')] a := by
                      intro a hva hListA
                      rcases hListA with hAgg'A | hNil
                      · change valRadixAddr (ValRadix.ofRadix t') a at hAgg'A
                        rw [valRadixAddr_iff_get] at hAgg'A
                        rcases hAgg'A with ⟨j, vj, hgj, hvj⟩
                        rw [ValRadix.toRadix_ofRadix] at hgj
                        by_cases hji : j = idx
                        · subst hji; rw [Radix.get_upd_self hT] at hgj
                          injection hgj with h1; subst h1; exact hvj
                        · rw [Radix.get_upd_ne hT hji] at hgj
                          exact hPairsD idx j v vj (Ne.symm hji) hGet hgj a ⟨hva, hvj⟩
                      · exact hNil
                    refine ⟨⟨hvDisj, hCrossV, hFields'Disj, (fun _ _ h => h), trivial⟩, ?_, ?_⟩
                    · intro a ha
                      left
                      change valRadixAddr fields a
                      rw [valRadixAddr_iff_get]
                      rcases ha with hva | hRestA
                      · exact ⟨idx, v, hGet, hva⟩
                      · rcases hRestA with hAgg'A | hNil
                        · change valRadixAddr (ValRadix.ofRadix t') a at hAgg'A
                          rw [valRadixAddr_iff_get] at hAgg'A
                          rcases hAgg'A with ⟨j, vj, hgj, hvj⟩
                          rw [ValRadix.toRadix_ofRadix] at hgj
                          by_cases hji : j = idx
                          · subst hji; rw [Radix.get_upd_self hT] at hgj
                            injection hgj with h1; subst h1; exact False.elim hvj
                          · rw [Radix.get_upd_ne hT hji] at hgj
                            exact ⟨j, vj, hgj, hvj⟩
                        · exact False.elim hNil
                    · intro _
                      rcases hKinds.1 with ⟨hLtSz, hSh, hAggTyped⟩
                      have hvTyped : valTokTyped types linear v fTy :=
                        valTokTyped_agg_field hWfTypes hLtSz hSh hAggTyped hGetFTy hGet
                      have hRemTyped : valTokTyped types linear (.Agg tag (ValRadix.ofRadix t')) aggTy := by
                        unfold valTokTyped valTokTypedFuel at hAggTyped ⊢
                        cases hLin : bitsTest linear aggTy with
                        | false =>
                          simp only [hLin, Bool.false_eq_true, ↓reduceIte] at hAggTyped
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          have hUpdOrig : fields.upd idx .Unit = some (ValRadix.ofRadix t') := by
                            rw [ValRadix.upd_eq_toRadix, hT]
                          exact valRadixHasTokBool_upd hAggTyped rfl hUpdOrig
                        | true =>
                          simp only [hLin, hSh, ↓reduceIte] at hAggTyped
                          simp only [hSh, ↓reduceIte]
                          rcases hAggTyped with hNo | hFields
                          · left
                            have hUpdOrig : fields.upd idx .Unit = some (ValRadix.ofRadix t') := by
                              rw [ValRadix.upd_eq_toRadix, hT]
                            exact valRadixHasTokBool_upd hNo rfl hUpdOrig
                          · right
                            intro j fTyJ fvJ hGetFJ hGetVJ
                            rw [ValRadix.toRadix_ofRadix] at hGetVJ
                            by_cases hji : j = idx
                            · subst hji; rw [Radix.get_upd_self hT] at hGetVJ
                              injection hGetVJ with h1; subst h1
                              exact valTokTypedFuel_of_noTok rfl
                            · rw [Radix.get_upd_ne hT hji] at hGetVJ
                              exact hFields j fTyJ fvJ hGetFJ hGetVJ
                      exact ⟨hvTyped, hRemTyped, trivial⟩
        | _ => simp at hTakeWf

private theorem coreStepOp_setField_preserves
    {types : Radix TyShape} {linear : Nat} (hWfTypes : wfTypes types linear = true)
    {idx : Nat} {argKinds : List OpndKind} {resTys : List TyIx}
    {tag : Nat} {fields fields' : ValRadix} {v : Val}
    (hSetWf : (match argKinds, resTys with
      | [.slot aggTy (.Agg fieldTys), aVal], [rTy] =>
        Nat.beq aggTy rTy &&
        match fieldTys.get idx with
        | some fTy => opndMatchesTy types linear aVal fTy
        | none => false
      | _, _ => false) = true)
    (hKinds : opndKindsSound types linear argKinds [.Agg tag fields, v])
    (hDisj : valsDisjoint [.Agg tag fields, v])
    (hUpd : fields.upd idx v = some fields') :
    valsDisjoint [.Agg tag fields'] ∧
    (∀ a, listValAddr [.Agg tag fields'] a → listValAddr [.Agg tag fields, v] a) ∧
    ([Val.Agg tag fields'].length = resTys.length →
      valsListTokTyped types linear [.Agg tag fields'] resTys) := by
  cases argKinds with
  | nil => simp at hSetWf
  | cons ok0 okRest =>
    cases okRest with
    | nil => simp at hSetWf
    | cons aVal okRest2 =>
      cases okRest2 with
      | cons _ _ => simp at hSetWf
      | nil =>
        cases ok0 with
        | lit _ => simp at hSetWf
        | slot aggTy sh0 =>
          cases sh0 with
          | Agg fieldTys =>
            cases resTys with
            | nil => simp at hSetWf
            | cons rTy rRest =>
              cases rRest with
              | cons _ _ => simp at hSetWf
              | nil =>
                dsimp only at hSetWf
                simp only [Bool.and_eq_true] at hSetWf
                rcases hSetWf with ⟨hAggEqB, hFieldMatch⟩
                have hAggEq : aggTy = rTy := Nat.eq_of_beq_eq_true hAggEqB
                subst hAggEq
                cases hGetFTy : fieldTys.get idx with
                | none => rw [hGetFTy] at hFieldMatch; nomatch hFieldMatch
                | some fTy =>
                  rw [hGetFTy] at hFieldMatch
                  rw [ValRadix.upd_eq_toRadix] at hUpd
                  cases hT : fields.toRadix.upd idx v with
                  | none => rw [hT] at hUpd; nomatch hUpd
                  | some t' =>
                    rw [hT] at hUpd; injection hUpd with hEqF; subst hEqF
                    rcases hDisj with ⟨hAggDisj, hCrossAV, hvDisj, _, _⟩
                    have ⟨hEachD, hPairsD⟩ := (valRadixDisjoint_iff_get fields).mp hAggDisj
                    have hFields'Disj : valRadixDisjoint (ValRadix.ofRadix t') := by
                      rw [valRadixDisjoint_iff_get]
                      refine ⟨?_, ?_⟩
                      · intro i vi hgi
                        rw [ValRadix.toRadix_ofRadix] at hgi
                        by_cases hii : i = idx
                        · subst hii; rw [Radix.get_upd_self hT] at hgi
                          injection hgi with h1; subst h1; exact hvDisj
                        · rw [Radix.get_upd_ne hT hii] at hgi
                          exact hEachD i vi hgi
                      · intro i j vi vj hne hgi hgj
                        rw [ValRadix.toRadix_ofRadix] at hgi hgj
                        by_cases hii : i = idx
                        · rw [hii, Radix.get_upd_self hT] at hgi
                          injection hgi with h1; rw [← h1]
                          have hji : j ≠ idx := fun h => hne (hii.trans h.symm)
                          rw [Radix.get_upd_ne hT hji] at hgj
                          intro a ⟨hva, hvj⟩
                          have hInAgg : valAddr (.Agg tag fields) a :=
                            (valRadixAddr_iff_get fields a).mpr ⟨j, vj, hgj, hvj⟩
                          exact hCrossAV a hInAgg (Or.inl hva)
                        · by_cases hji : j = idx
                          · rw [hji, Radix.get_upd_self hT] at hgj
                            injection hgj with h1; rw [← h1]
                            rw [Radix.get_upd_ne hT hii] at hgi
                            intro a ⟨hvi, hva⟩
                            have hInAgg : valAddr (.Agg tag fields) a :=
                              (valRadixAddr_iff_get fields a).mpr ⟨i, vi, hgi, hvi⟩
                            exact hCrossAV a hInAgg (Or.inl hva)
                          · rw [Radix.get_upd_ne hT hii] at hgi
                            rw [Radix.get_upd_ne hT hji] at hgj
                            exact hPairsD i j vi vj hne hgi hgj
                    refine ⟨⟨hFields'Disj, (fun _ _ h => h), trivial⟩, ?_, ?_⟩
                    · intro a ha
                      rcases ha with hAgg'A | hNil
                      · change valRadixAddr (ValRadix.ofRadix t') a at hAgg'A
                        rw [valRadixAddr_iff_get] at hAgg'A
                        rcases hAgg'A with ⟨j, vj, hgj, hvj⟩
                        rw [ValRadix.toRadix_ofRadix] at hgj
                        by_cases hji : j = idx
                        · subst hji; rw [Radix.get_upd_self hT] at hgj
                          injection hgj with h1; subst h1
                          exact Or.inr (Or.inl hvj)
                        · rw [Radix.get_upd_ne hT hji] at hgj
                          exact Or.inl ((valRadixAddr_iff_get fields a).mpr ⟨j, vj, hgj, hvj⟩)
                      · exact False.elim hNil
                    · intro _
                      rcases hKinds.1 with ⟨hLtSz, hSh, hAggTyped⟩
                      have hvTyped : valTokTyped types linear v fTy :=
                        opndMatchesTy_sound hKinds.2.1 hFieldMatch
                      have hEntry := wfTypes_entry hWfTypes hLtSz
                      unfold wfTypeEntry at hEntry; rw [hSh] at hEntry
                      simp only [Bool.and_eq_true] at hEntry
                      have hBelow : allFieldsBelow aggTy fieldTys = true := hEntry.1.1
                      have hBeqLin : Bool.beq (bitsTest linear aggTy) (anyLinearField linear fieldTys) = true := hEntry.1.2
                      have hResTyped : valTokTyped types linear (.Agg tag (ValRadix.ofRadix t')) aggTy := by
                        unfold valTokTyped valTokTypedFuel at hAggTyped ⊢
                        cases hLin : bitsTest linear aggTy with
                        | false =>
                          simp only [hLin, Bool.false_eq_true, ↓reduceIte] at hAggTyped
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [hLin] at hBeqLin
                          have hNoLinF : anyLinearField linear fieldTys = false := by
                            cases hA : anyLinearField linear fieldTys with
                            | false => rfl
                            | true => rw [hA] at hBeqLin; nomatch hBeqLin
                          have hfLin : bitsTest linear fTy = false := anyLinearField_false_get hNoLinF hGetFTy
                          have hvNoTok : valHasTokBool v = false := valTokTyped_nonLinear hfLin hvTyped
                          have hUpdOrig : fields.upd idx v = some (ValRadix.ofRadix t') := by
                            rw [ValRadix.upd_eq_toRadix, hT]
                          exact valRadixHasTokBool_upd hAggTyped hvNoTok hUpdOrig
                        | true =>
                          simp only [hLin, hSh, ↓reduceIte] at hAggTyped
                          simp only [hSh, ↓reduceIte]
                          right
                          intro j fTyJ fvJ hGetFJ hGetVJ
                          rw [ValRadix.toRadix_ofRadix] at hGetVJ
                          have hfLtJ : fTyJ < aggTy := allFieldsBelow_get hBelow hGetFJ
                          by_cases hji : j = idx
                          · rw [hji] at hGetVJ hGetFJ
                            rw [Radix.get_upd_self hT] at hGetVJ
                            injection hGetVJ with h1; rw [← h1]
                            rw [hGetFTy] at hGetFJ; injection hGetFJ with h2; rw [h2] at hvTyped
                            exact (valTokTypedFuel_eq_of_ge hWfTypes (Nat.lt_trans hfLtJ hLtSz) hfLtJ v).mpr hvTyped
                          · rw [Radix.get_upd_ne hT hji] at hGetVJ
                            rcases hAggTyped with hNo | hFields
                            · have hfvNo : valHasTokBool fvJ = false :=
                                (valRadixHasTokBool_eq_false_iff_get fields).mp hNo j fvJ hGetVJ
                              exact valTokTypedFuel_of_noTok hfvNo
                            · exact hFields j fTyJ fvJ hGetFJ hGetVJ
                      exact ⟨hResTyped, trivial⟩
          | _ => simp at hSetWf

private theorem coreStepOp_store_preserves
    {types : Radix TyShape} {linear : Nat}
    {valTy : TyIx} {argKinds : List OpndKind} {resTys : List TyIx}
    {ptrAddr base : Nat} {elemTy : TyIx} {v : Val} {cells cells' : OptValRadix}
    {oldCv : OptVal}
    (hStoreWf : (match argKinds, resTys with
      | [aPtr, aVal, .slot tokTy .Tok], [rTokTy] =>
        (match opndPrimaryShape aPtr with | some .Ptr => true | _ => false) &&
        natBlt valTy types.size && opndMatchesTy types linear aVal valTy &&
        Nat.beq tokTy rTokTy && bitsTest linear rTokTy
      | _, _ => false) = true)
    (hKinds : opndKindsSound types linear argKinds [.Ptr ptrAddr, v, .Tok (.Cells base elemTy cells)])
    (hDisj : valsDisjoint [.Ptr ptrAddr, v, .Tok (.Cells base elemTy cells)])
    (hOldGet : cells.get (ptrAddr - base) = some oldCv)
    (hOldNotCarved : oldCv ≠ .carved)
    (hUpd : cells.upd (ptrAddr - base) (.some v) = some cells') :
    valsDisjoint [.Tok (.Cells base elemTy cells')] ∧
    (∀ a, listValAddr [.Tok (.Cells base elemTy cells')] a →
      listValAddr [.Ptr ptrAddr, v, .Tok (.Cells base elemTy cells)] a) ∧
    ([Val.Tok (.Cells base elemTy cells')].length = resTys.length →
      valsListTokTyped types linear [.Tok (.Cells base elemTy cells')] resTys) := by
  cases argKinds with
  | nil => simp at hStoreWf
  | cons aPtr rest1 =>
    cases rest1 with
    | nil => simp at hStoreWf
    | cons aVal rest2 =>
      cases rest2 with
      | nil => simp at hStoreWf
      | cons okTok rest3 =>
        cases rest3 with
        | cons _ _ => simp at hStoreWf
        | nil =>
          cases okTok with
          | lit _ => simp at hStoreWf
          | slot tokTy shTok =>
            cases shTok <;> try (simp at hStoreWf)
            cases resTys with
            | nil => simp at hStoreWf
            | cons rTokTy rRest =>
              cases rRest with
              | cons _ _ => simp at hStoreWf
              | nil =>
                dsimp only at hStoreWf
                simp only [Bool.and_eq_true] at hStoreWf
                rcases hStoreWf with ⟨⟨_, hTokEqB⟩, hLinRTok⟩
                have hTokEq : tokTy = rTokTy := Nat.eq_of_beq_eq_true hTokEqB
                subst hTokEq
                let idx := ptrAddr - base
                rw [OptValRadix.get_eq_toRadix] at hOldGet
                rw [OptValRadix.upd_eq_toRadix] at hUpd
                cases hT : cells.toRadix.upd idx (.some v) with
                | none => rw [hT] at hUpd; nomatch hUpd
                | some t' =>
                  rw [hT] at hUpd; injection hUpd with hEqC; subst hEqC
                  rcases hDisj with ⟨_, _, hvDisj, hCrossVT, ⟨hCellsDisj, hNoSelfOverlap⟩, _, _⟩
                  have ⟨hEachC, hPairsC⟩ := (optValRadixDisjoint_iff_get cells).mp hCellsDisj
                  have hVDisjTok : ∀ a, valAddr v a → ¬ tokAddr (.Cells base elemTy cells) a :=
                    fun a hva hta => hCrossVT a hva (Or.inl hta)
                  have hNewCellsDisj : optValRadixDisjoint (OptValRadix.ofRadix t') := by
                    rw [optValRadixDisjoint_iff_get]
                    refine ⟨?_, ?_⟩
                    · intro j cj hgj
                      rw [OptValRadix.toRadix_ofRadix] at hgj
                      by_cases hji : j = idx
                      · subst hji; rw [Radix.get_upd_self hT] at hgj
                        injection hgj with h1; subst h1; exact hvDisj
                      · rw [Radix.get_upd_ne hT hji] at hgj
                        exact hEachC j cj hgj
                    · intro i j ci cj hne hgi hgj
                      rw [OptValRadix.toRadix_ofRadix] at hgi hgj
                      by_cases hii : i = idx
                      · subst hii; rw [Radix.get_upd_self hT] at hgi
                        injection hgi with h1; subst h1
                        have hji : j ≠ idx := Ne.symm hne
                        rw [Radix.get_upd_ne hT hji] at hgj
                        intro a ⟨hva, hcja⟩
                        have hInTok : tokAddr (.Cells base elemTy cells) a :=
                          Or.inr ((optValRadixAddr_iff_get cells a).mpr ⟨j, cj, hgj, hcja⟩)
                        exact hVDisjTok a hva hInTok
                      · by_cases hji : j = idx
                        · subst hji; rw [Radix.get_upd_self hT] at hgj
                          injection hgj with h1; subst h1
                          rw [Radix.get_upd_ne hT hii] at hgi
                          intro a ⟨hcia, hva⟩
                          have hInTok : tokAddr (.Cells base elemTy cells) a :=
                            Or.inr ((optValRadixAddr_iff_get cells a).mpr ⟨i, ci, hgi, hcia⟩)
                          exact hVDisjTok a hva hInTok
                        · rw [Radix.get_upd_ne hT hii] at hgi
                          rw [Radix.get_upd_ne hT hji] at hgj
                          exact hPairsC i j ci cj hne hgi hgj
                  have hOwnedSame : ∀ j cj, (OptValRadix.ofRadix t').toRadix.get j = some cj → cj ≠ .carved →
                      ∃ origCv, cells.toRadix.get j = some origCv ∧ origCv ≠ .carved := by
                    intro j cj hgj hnc
                    rw [OptValRadix.toRadix_ofRadix] at hgj
                    by_cases hji : j = idx
                    · subst hji; exact ⟨oldCv, hOldGet, hOldNotCarved⟩
                    · rw [Radix.get_upd_ne hT hji] at hgj
                      exact ⟨cj, hgj, hnc⟩
                  have hTokDisj' : tokDisjoint (.Cells base elemTy (OptValRadix.ofRadix t')) := by
                    refine ⟨hNewCellsDisj, ?_⟩
                    intro a hSubAddr j cj hgj hnc hEqAddr
                    rcases hOwnedSame j cj hgj hnc with ⟨origCv, hOrigG, hOrigNC⟩
                    rw [optValRadixAddr_iff_get] at hSubAddr
                    rcases hSubAddr with ⟨k, ck, hgk, hcka⟩
                    rw [OptValRadix.toRadix_ofRadix] at hgk
                    by_cases hki : k = idx
                    · subst hki; rw [Radix.get_upd_self hT] at hgk
                      injection hgk with h1; subst h1
                      exact hVDisjTok a hcka (Or.inl ⟨j, origCv, hOrigG, hOrigNC, hEqAddr⟩)
                    · rw [Radix.get_upd_ne hT hki] at hgk
                      exact hNoSelfOverlap a ((optValRadixAddr_iff_get cells a).mpr ⟨k, ck, hgk, hcka⟩)
                        j origCv hOrigG hOrigNC hEqAddr
                  refine ⟨⟨hTokDisj', (fun _ _ h => h), trivial⟩, ?_, ?_⟩
                  · intro a ha
                    rcases ha with hTokA | hNil
                    · rcases hTokA with ⟨j, cj, hgj, hnc, hEqAddr⟩ | hSubA
                      · rcases hOwnedSame j cj hgj hnc with ⟨origCv, hOrigG, hOrigNC⟩
                        exact Or.inr (Or.inr (Or.inl (Or.inl ⟨j, origCv, hOrigG, hOrigNC, hEqAddr⟩)))
                      · rw [optValRadixAddr_iff_get] at hSubA
                        rcases hSubA with ⟨k, ck, hgk, hcka⟩
                        rw [OptValRadix.toRadix_ofRadix] at hgk
                        by_cases hki : k = idx
                        · subst hki; rw [Radix.get_upd_self hT] at hgk
                          injection hgk with h1; subst h1
                          exact Or.inr (Or.inl hcka)
                        · rw [Radix.get_upd_ne hT hki] at hgk
                          exact Or.inr (Or.inr (Or.inl (Or.inr ((optValRadixAddr_iff_get cells a).mpr ⟨k, ck, hgk, hcka⟩))))
                    · exact False.elim hNil
                  · intro _
                    have hTokSh : types.get tokTy = some .Tok := hKinds.2.2.1.2.1
                    refine ⟨?_, trivial⟩
                    unfold valTokTyped valTokTypedFuel
                    simp [hLinRTok, hTokSh]

private theorem tokTyped_of_tokSlot {types : Radix TyShape} {linear : Nat}
    {tokTy : TyIx} (hSh : types.get tokTy = some .Tok) (hLin : bitsTest linear tokTy = true)
    (t : Tok) : valTokTyped types linear (.Tok t) tokTy := by
  unfold valTokTyped valTokTypedFuel
  simp [hLin, hSh]

private theorem coreStepOp_tokOp_preserves {X : Exts}
    {types : Radix TyShape} {linear : Nat}
    {tp : TokPrim} {tag : SurfTag} {argKinds : List OpndKind} {resTys : List TyIx}
    {argVals resVals : List Val} {tr tr' : CoreTrace}
    (hTokWf : (match tp, argKinds, resTys with
      | .Split _, [.slot t1 .Tok], [r1, r2] =>
        Nat.beq t1 r1 && Nat.beq t1 r2 && bitsTest linear r1
      | .Join, [.slot t1 .Tok, .slot t2 .Tok], [r1] =>
        Nat.beq t1 t2 && Nat.beq t1 r1 && bitsTest linear r1
      | .Take _, [.slot t1 .Tok], [r1, r2] =>
        Nat.beq t1 r1 && Nat.beq t1 r2 && bitsTest linear r1
      | .PutElem _, [.slot t1 .Tok, .slot t2 .Tok], [r1] =>
        Nat.beq t1 t2 && Nat.beq t1 r1 && bitsTest linear r1
      | .Freeze, [.slot t1 .Tok], [r1] =>
        Nat.beq t1 r1 && bitsTest linear r1
      | .Thaw, [.slot t1 .Tok], [r1] =>
        Nat.beq t1 r1 && bitsTest linear r1
      | _, _, _ => false) = true)
    (hKinds : opndKindsSound types linear argKinds argVals)
    (hDisj : valsDisjoint argVals)
    (hStep : coreStepOp X { op := .TokOp tp, tag := tag } argVals tr = .Next resVals tr') :
    tr' = tr ∧
    valsDisjoint resVals ∧
    (∀ a, listValAddr resVals a → listValAddr argVals a) ∧
    (resVals.length = resTys.length → valsListTokTyped types linear resVals resTys) := by
  cases tp with
  | Freeze =>
    cases argKinds with | nil => simp at hTokWf | cons ok1 okR =>
    cases okR with | cons _ _ => simp at hTokWf | nil =>
    cases ok1 with | lit _ => simp at hTokWf | slot t1 sh1 =>
    cases sh1 <;> try (simp at hTokWf)
    cases resTys with | nil => simp at hTokWf | cons r1 rR =>
    cases rR with | cons _ _ => simp at hTokWf | nil =>
    simp only [Bool.and_eq_true] at hTokWf
    have hEq1 : t1 = r1 := Nat.eq_of_beq_eq_true hTokWf.1; subst hEq1
    cases argVals with | nil => exact False.elim hKinds | cons v1 vR =>
    cases vR with | cons _ _ => exact False.elim hKinds.2 | nil =>
    unfold coreStepOp at hStep; dsimp only at hStep
    cases v1 with
    | Tok t =>
      injection hStep with hRes hTr; subst hRes; subst hTr
      exact ⟨rfl, hDisj, (fun _ h => h), fun _ => ⟨tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _, trivial⟩⟩
    | _ => nomatch hStep
  | Thaw =>
    cases argKinds with | nil => simp at hTokWf | cons ok1 okR =>
    cases okR with | cons _ _ => simp at hTokWf | nil =>
    cases ok1 with | lit _ => simp at hTokWf | slot t1 sh1 =>
    cases sh1 <;> try (simp at hTokWf)
    cases resTys with | nil => simp at hTokWf | cons r1 rR =>
    cases rR with | cons _ _ => simp at hTokWf | nil =>
    simp only [Bool.and_eq_true] at hTokWf
    have hEq1 : t1 = r1 := Nat.eq_of_beq_eq_true hTokWf.1; subst hEq1
    cases argVals with | nil => exact False.elim hKinds | cons v1 vR =>
    cases vR with | cons _ _ => exact False.elim hKinds.2 | nil =>
    unfold coreStepOp at hStep; dsimp only at hStep
    cases v1 with
    | Tok t =>
      injection hStep with hRes hTr; subst hRes; subst hTr
      exact ⟨rfl, hDisj, (fun _ h => h), fun _ => ⟨tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _, trivial⟩⟩
    | _ => nomatch hStep
  | Join =>
    cases argKinds with | nil => simp at hTokWf | cons ok1 okR =>
    cases okR with | nil => simp at hTokWf | cons ok2 okR2 =>
    cases okR2 with | cons _ _ => simp at hTokWf | nil =>
    cases ok1 with | lit _ => simp at hTokWf | slot t1 sh1 =>
    cases sh1 <;> try (simp at hTokWf)
    cases ok2 with | lit _ => simp at hTokWf | slot t2 sh2 =>
    cases sh2 <;> try (simp at hTokWf)
    cases resTys with | nil => simp at hTokWf | cons r1 rR =>
    cases rR with | cons _ _ => simp at hTokWf | nil =>
    simp only [Bool.and_eq_true] at hTokWf
    have hEqR : t1 = r1 := Nat.eq_of_beq_eq_true hTokWf.1.2; subst hEqR
    cases argVals with | nil => exact False.elim hKinds | cons v1 vR =>
    cases vR with | nil => exact False.elim hKinds.2 | cons v2 vR2 =>
    cases vR2 with | cons _ _ => exact False.elim hKinds.2.2 | nil =>
    unfold coreStepOp at hStep; dsimp only at hStep
    cases v1 with
    | Tok tok1 =>
      cases v2 with
      | Tok tok2 =>
        injection hStep with hRes hTr; subst hRes; subst hTr
        rcases hDisj with ⟨ht1, hCross, ht2, _, _⟩
        have hPairD : tokDisjoint (.Pair tok1 tok2) :=
          ⟨ht1, ht2, fun a ⟨ha1, ha2⟩ => hCross a ha1 (Or.inl ha2)⟩
        refine ⟨rfl, ⟨hPairD, (fun _ _ h => h), trivial⟩, ?_,
                fun _ => ⟨tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _, trivial⟩⟩
        intro a ha
        rcases ha with hPa | hNil
        · rcases hPa with ha1 | ha2
          · exact Or.inl ha1
          · exact Or.inr (Or.inl ha2)
        · exact False.elim hNil
      | _ => nomatch hStep
    | _ => nomatch hStep
  | Split k =>
    cases argKinds with | nil => simp at hTokWf | cons ok1 okR =>
    cases okR with | cons _ _ => simp at hTokWf | nil =>
    cases ok1 with | lit _ => simp at hTokWf | slot t1 sh1 =>
    cases sh1 <;> try (simp at hTokWf)
    cases resTys with | nil => simp at hTokWf | cons r1 rR =>
    cases rR with | nil => simp at hTokWf | cons r2 rR2 =>
    cases rR2 with | cons _ _ => simp at hTokWf | nil =>
    simp only [Bool.and_eq_true] at hTokWf
    have hEq1 : t1 = r1 := Nat.eq_of_beq_eq_true hTokWf.1.1
    have hEq2 : t1 = r2 := Nat.eq_of_beq_eq_true hTokWf.1.2
    subst hEq1; subst hEq2
    cases argVals with | nil => exact False.elim hKinds | cons v1 vR =>
    cases vR with | cons _ _ => exact False.elim hKinds.2 | nil =>
    unfold coreStepOp at hStep; dsimp only at hStep
    cases v1 with
    | Tok tok0 =>
      cases tok0 with
      | Pair ta tb =>
        dsimp only at hStep
        cases hK0 : Nat.beq k 0 with
        | false => rw [hK0] at hStep; nomatch hStep
        | true =>
          rw [hK0] at hStep; injection hStep with hRes hTr; subst hRes; subst hTr
          rcases hDisj.1 with ⟨hta, htb, hNoAB⟩
          refine ⟨rfl, ⟨hta, (fun a ha hL => by rcases hL with hb | hN; exact hNoAB a ⟨ha, hb⟩; exact hN),
                        htb, (fun _ _ h => h), trivial⟩,
                  ?_,
                  fun _ => ⟨tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _,
                            tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _, trivial⟩⟩
          intro a ha
          rcases ha with ha1 | hR1
          · exact Or.inl (Or.inl ha1)
          · rcases hR1 with ha2 | hN
            · exact Or.inl (Or.inr ha2)
            · exact False.elim hN
      | Cells base elemTy cells =>
        dsimp only at hStep
        cases hSp : splitOptValRadix cells k with
        | none => rw [hSp] at hStep; nomatch hStep
        | some lr =>
          rw [hSp] at hStep
          rcases lr with ⟨lCells, rCells⟩
          injection hStep with hRes hTr; subst hRes; subst hTr
          unfold splitOptValRadix at hSp; dsimp only at hSp
          cases hBle : Nat.ble k cells.size with
          | false => simp [hBle] at hSp
          | true =>
            simp only [hBle, ↓reduceIte] at hSp
            cases hLAux : splitOptValRadixAux cells 0 (Radix.depthFor k) k .empty with
            | none => rw [hLAux] at hSp; nomatch hSp
            | some lRad =>
              rw [hLAux] at hSp
              cases hRAux : splitOptValRadixAux cells k (Radix.depthFor (cells.size - k)) (cells.size - k) .empty with
              | none => rw [hRAux] at hSp; nomatch hSp
              | some rRad =>
                rw [hRAux] at hSp
                injection hSp with hPairEq
                injection hPairEq with hLEq hREq
                subst hLEq; subst hREq
                rcases hDisj.1 with ⟨hCellsDisj, hNoSelf⟩
                have ⟨hEachC, hPairsC⟩ := (optValRadixDisjoint_iff_get cells).mp hCellsDisj
                have hLGet : ∀ j cv, (OptValRadix.ofRadix lRad).toRadix.get j = some cv →
                    j < k ∧ cells.toRadix.get j = some cv := by
                  intro j cv hgj
                  rw [OptValRadix.toRadix_ofRadix] at hgj
                  have ⟨hjk, hSrc⟩ := splitOptValRadixAux_some_inv cells 0 k lRad hLAux hgj
                  rw [Nat.zero_add] at hSrc; exact ⟨hjk, hSrc⟩
                have hRGet : ∀ j cv, (OptValRadix.ofRadix rRad).toRadix.get j = some cv →
                    j < cells.size - k ∧ cells.toRadix.get (k + j) = some cv := by
                  intro j cv hgj
                  rw [OptValRadix.toRadix_ofRadix] at hgj
                  exact splitOptValRadixAux_some_inv cells k (cells.size - k) rRad hRAux hgj
                have hLTokDisj : tokDisjoint (.Cells base elemTy (OptValRadix.ofRadix lRad)) := by
                  refine ⟨(optValRadixDisjoint_iff_get _).mpr ⟨?_, ?_⟩, ?_⟩
                  · intro j cv hgj; exact hEachC j cv (hLGet j cv hgj).2
                  · intro i j ci cj hne hgi hgj
                    exact hPairsC i j ci cj hne (hLGet i ci hgi).2 (hLGet j cj hgj).2
                  · intro a hSubL j cj hgj hnc
                    rw [optValRadixAddr_iff_get] at hSubL
                    rcases hSubL with ⟨i, ci, hgi, hcia⟩
                    exact hNoSelf a ((optValRadixAddr_iff_get cells a).mpr ⟨i, ci, (hLGet i ci hgi).2, hcia⟩)
                      j cj (hLGet j cj hgj).2 hnc
                have hRTokDisj : tokDisjoint (.Cells (base + k) elemTy (OptValRadix.ofRadix rRad)) := by
                  refine ⟨(optValRadixDisjoint_iff_get _).mpr ⟨?_, ?_⟩, ?_⟩
                  · intro j cv hgj; exact hEachC (k + j) cv (hRGet j cv hgj).2
                  · intro i j ci cj hne hgi hgj
                    exact hPairsC (k + i) (k + j) ci cj (by omega) (hRGet i ci hgi).2 (hRGet j cj hgj).2
                  · intro a hSubR j cj hgj hnc hEqA
                    rw [optValRadixAddr_iff_get] at hSubR
                    rcases hSubR with ⟨i, ci, hgi, hcia⟩
                    have hEqBase : a = base + (k + j) := by omega
                    exact hNoSelf a ((optValRadixAddr_iff_get cells a).mpr ⟨k + i, ci, (hRGet i ci hgi).2, hcia⟩)
                      (k + j) cj (hRGet j cj hgj).2 hnc hEqBase
                have hCrossLR : ∀ a, tokAddr (.Cells base elemTy (OptValRadix.ofRadix lRad)) a →
                    ¬ listValAddr [.Tok (.Cells (base + k) elemTy (OptValRadix.ofRadix rRad))] a := by
                  intro a haL hListR
                  rcases hListR with haR | hNil
                  · rcases haL with ⟨i, ci, hgi, hnci, hEqL⟩ | hSubL
                    · have hiLt : i < k := (hLGet i ci hgi).1
                      rcases haR with ⟨j, cj, hgj, _, hEqR⟩ | hSubR
                      · omega
                      · rw [optValRadixAddr_iff_get] at hSubR
                        rcases hSubR with ⟨j, cj, hgj, hcja⟩
                        exact hNoSelf a ((optValRadixAddr_iff_get cells a).mpr ⟨k + j, cj, (hRGet j cj hgj).2, hcja⟩)
                          i ci (hLGet i ci hgi).2 hnci hEqL
                    · rw [optValRadixAddr_iff_get] at hSubL
                      rcases hSubL with ⟨i, ci, hgi, hcia⟩
                      have ⟨hiLt, hSrcI⟩ := hLGet i ci hgi
                      rcases haR with ⟨j, cj, hgj, hncj, hEqR⟩ | hSubR
                      · have hEqBase : a = base + (k + j) := by omega
                        exact hNoSelf a ((optValRadixAddr_iff_get cells a).mpr ⟨i, ci, hSrcI, hcia⟩)
                          (k + j) cj (hRGet j cj hgj).2 hncj hEqBase
                      · rw [optValRadixAddr_iff_get] at hSubR
                        rcases hSubR with ⟨j, cj, hgj, hcja⟩
                        exact hPairsC i (k + j) ci cj (by omega) hSrcI (hRGet j cj hgj).2 a ⟨hcia, hcja⟩
                  · exact hNil
                refine ⟨rfl, ⟨hLTokDisj, hCrossLR, hRTokDisj, (fun _ _ h => h), trivial⟩, ?_,
                        fun _ => ⟨tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _,
                                  tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _, trivial⟩⟩
                intro a ha
                left
                rcases ha with haL | hRest
                · rcases haL with ⟨i, ci, hgi, hnci, hEqL⟩ | hSubL
                  · exact Or.inl ⟨i, ci, (hLGet i ci hgi).2, hnci, hEqL⟩
                  · rw [optValRadixAddr_iff_get] at hSubL
                    rcases hSubL with ⟨i, ci, hgi, hcia⟩
                    exact Or.inr ((optValRadixAddr_iff_get cells a).mpr ⟨i, ci, (hLGet i ci hgi).2, hcia⟩)
                · rcases hRest with haR | hNil
                  · rcases haR with ⟨j, cj, hgj, hncj, hEqR⟩ | hSubR
                    · exact Or.inl ⟨k + j, cj, (hRGet j cj hgj).2, hncj, by omega⟩
                    · rw [optValRadixAddr_iff_get] at hSubR
                      rcases hSubR with ⟨j, cj, hgj, hcja⟩
                      exact Or.inr ((optValRadixAddr_iff_get cells a).mpr ⟨k + j, cj, (hRGet j cj hgj).2, hcja⟩)
                  · exact False.elim hNil
      | _ => nomatch hStep
    | _ => nomatch hStep
  | Take i =>
    cases argKinds with | nil => simp at hTokWf | cons ok1 okR =>
    cases okR with | cons _ _ => simp at hTokWf | nil =>
    cases ok1 with | lit _ => simp at hTokWf | slot t1 sh1 =>
    cases sh1 <;> try (simp at hTokWf)
    cases resTys with | nil => simp at hTokWf | cons r1 rR =>
    cases rR with | nil => simp at hTokWf | cons r2 rR2 =>
    cases rR2 with | cons _ _ => simp at hTokWf | nil =>
    simp only [Bool.and_eq_true] at hTokWf
    have hEq1 : t1 = r1 := Nat.eq_of_beq_eq_true hTokWf.1.1
    have hEq2 : t1 = r2 := Nat.eq_of_beq_eq_true hTokWf.1.2
    subst hEq1; subst hEq2
    cases argVals with | nil => exact False.elim hKinds | cons v1 vR =>
    cases vR with | cons _ _ => exact False.elim hKinds.2 | nil =>
    unfold coreStepOp at hStep; dsimp only at hStep
    cases v1 with
    | Tok tok0 =>
      cases tok0 with
      | Cells base elemTy cells =>
        dsimp only at hStep
        cases hLt : natBlt i cells.size with
        | false => try rw [hLt] at hStep; simp at hStep
        | true =>
          try rw [hLt] at hStep
          simp only [↓reduceIte] at hStep
          have hTakeCell : ∀ (cv : OptVal) (cells' : OptValRadix),
              cv ≠ .carved →
              cells.toRadix.get i = some cv →
              cells.upd i .carved = some cells' →
              valsDisjoint [.Tok (.Cells (base + i) elemTy (.leaf cv)),
                            .Tok (.Cells base elemTy cells')] ∧
              (∀ a, listValAddr [.Tok (.Cells (base + i) elemTy (.leaf cv)),
                                 .Tok (.Cells base elemTy cells')] a →
                listValAddr [.Tok (.Cells base elemTy cells)] a) := by
            intro cv cells' hcvNC hGetI hUpdC
            rw [OptValRadix.upd_eq_toRadix] at hUpdC
            cases hT : cells.toRadix.upd i .carved with
            | none => rw [hT] at hUpdC; nomatch hUpdC
            | some t' =>
              rw [hT] at hUpdC; injection hUpdC with hEqC; subst hEqC
              rcases hDisj.1 with ⟨hCellsDisj, hNoSelf⟩
              have ⟨hEachC, hPairsC⟩ := (optValRadixDisjoint_iff_get cells).mp hCellsDisj
              have hLeafDisj : tokDisjoint (.Cells (base + i) elemTy (.leaf cv)) := by
                refine ⟨hEachC i cv hGetI, ?_⟩
                intro a hSub j cj hgj hnc
                cases j with
                | succ _ => nomatch hgj
                | zero =>
                  have hSubAll : optValRadixAddr cells a :=
                    (optValRadixAddr_iff_get cells a).mpr ⟨i, cv, hGetI, hSub⟩
                  have hNe := hNoSelf a hSubAll i cv hGetI hcvNC
                  omega
              have hRemDisj : tokDisjoint (.Cells base elemTy (OptValRadix.ofRadix t')) := by
                refine ⟨(optValRadixDisjoint_iff_get _).mpr ⟨?_, ?_⟩, ?_⟩
                · intro j cj hgj
                  rw [OptValRadix.toRadix_ofRadix] at hgj
                  by_cases hji : j = i
                  · subst hji; rw [Radix.get_upd_self hT] at hgj
                    injection hgj with h1; subst h1; trivial
                  · rw [Radix.get_upd_ne hT hji] at hgj; exact hEachC j cj hgj
                · intro j1 j2 c1 c2 hne hg1 hg2
                  rw [OptValRadix.toRadix_ofRadix] at hg1 hg2
                  by_cases h1 : j1 = i
                  · subst h1; rw [Radix.get_upd_self hT] at hg1
                    injection hg1 with hc; subst hc; intro _ ⟨ha, _⟩; exact ha
                  · by_cases h2 : j2 = i
                    · subst h2; rw [Radix.get_upd_self hT] at hg2
                      injection hg2 with hc; subst hc; intro _ ⟨_, ha⟩; exact ha
                    · rw [Radix.get_upd_ne hT h1] at hg1
                      rw [Radix.get_upd_ne hT h2] at hg2
                      exact hPairsC j1 j2 c1 c2 hne hg1 hg2
                · intro a hSub j cj hgj hnc
                  rw [OptValRadix.toRadix_ofRadix] at hgj
                  by_cases hji : j = i
                  · subst hji; rw [Radix.get_upd_self hT] at hgj
                    injection hgj with hc; subst hc; exact absurd rfl hnc
                  · rw [Radix.get_upd_ne hT hji] at hgj
                    rw [optValRadixAddr_iff_get] at hSub
                    rcases hSub with ⟨k, ck, hgk, hcka⟩
                    rw [OptValRadix.toRadix_ofRadix] at hgk
                    by_cases hki : k = i
                    · subst hki; rw [Radix.get_upd_self hT] at hgk
                      injection hgk with hc; subst hc; exact False.elim hcka
                    · rw [Radix.get_upd_ne hT hki] at hgk
                      exact hNoSelf a ((optValRadixAddr_iff_get cells a).mpr ⟨k, ck, hgk, hcka⟩)
                        j cj hgj hnc
              have hCross : ∀ a, tokAddr (.Cells (base + i) elemTy (.leaf cv)) a →
                  ¬ listValAddr [.Tok (.Cells base elemTy (OptValRadix.ofRadix t'))] a := by
                intro a ha1 hList2
                rcases hList2 with ha2 | hNil
                · have ha1' : a = base + i ∨ optValAddr cv a := by
                    rcases ha1 with ⟨j, cj, hgj, _, hEqA⟩ | hSub
                    · cases j with | zero => left; omega | succ _ => nomatch hgj
                    · exact Or.inr hSub
                  rcases ha2 with ⟨j, cj, hgj, hncj, hEqJ⟩ | hSub2
                  · rw [OptValRadix.toRadix_ofRadix] at hgj
                    by_cases hji : j = i
                    · subst hji; rw [Radix.get_upd_self hT] at hgj
                      injection hgj with hc; subst hc; exact hncj rfl
                    · rw [Radix.get_upd_ne hT hji] at hgj
                      rcases ha1' with hEqI | hCvA
                      · omega
                      · exact hNoSelf a ((optValRadixAddr_iff_get cells a).mpr ⟨i, cv, hGetI, hCvA⟩)
                          j cj hgj hncj hEqJ
                  · rw [optValRadixAddr_iff_get] at hSub2
                    rcases hSub2 with ⟨k, ck, hgk, hcka⟩
                    rw [OptValRadix.toRadix_ofRadix] at hgk
                    by_cases hki : k = i
                    · subst hki; rw [Radix.get_upd_self hT] at hgk
                      injection hgk with hc; subst hc; exact hcka
                    · rw [Radix.get_upd_ne hT hki] at hgk
                      rcases ha1' with hEqI | hCvA
                      · exact hNoSelf a ((optValRadixAddr_iff_get cells a).mpr ⟨k, ck, hgk, hcka⟩)
                          i cv hGetI hcvNC hEqI
                      · exact hPairsC i k cv ck (Ne.symm hki) hGetI hgk a ⟨hCvA, hcka⟩
                · exact hNil
              refine ⟨⟨hLeafDisj, hCross, hRemDisj, (fun _ _ h => h), trivial⟩, ?_⟩
              intro a ha
              left
              rcases ha with ha1 | hRest
              · rcases ha1 with ⟨j, cj, hgj, _, hEqA⟩ | hSub1
                · cases j with
                  | zero => exact Or.inl ⟨i, cv, hGetI, hcvNC, by omega⟩
                  | succ _ => nomatch hgj
                · exact Or.inr ((optValRadixAddr_iff_get cells a).mpr ⟨i, cv, hGetI, hSub1⟩)
              · rcases hRest with ha2 | hNil
                · rcases ha2 with ⟨j, cj, hgj, hncj, hEqJ⟩ | hSub2
                  · rw [OptValRadix.toRadix_ofRadix] at hgj
                    by_cases hji : j = i
                    · subst hji; rw [Radix.get_upd_self hT] at hgj
                      injection hgj with hc; subst hc; exact absurd rfl hncj
                    · rw [Radix.get_upd_ne hT hji] at hgj
                      exact Or.inl ⟨j, cj, hgj, hncj, hEqJ⟩
                  · rw [optValRadixAddr_iff_get] at hSub2
                    rcases hSub2 with ⟨k, ck, hgk, hcka⟩
                    rw [OptValRadix.toRadix_ofRadix] at hgk
                    by_cases hki : k = i
                    · subst hki; rw [Radix.get_upd_self hT] at hgk
                      injection hgk with hc; subst hc; exact False.elim hcka
                    · rw [Radix.get_upd_ne hT hki] at hgk
                      exact Or.inr ((optValRadixAddr_iff_get cells a).mpr ⟨k, ck, hgk, hcka⟩)
                · exact False.elim hNil
          cases hGetI : cells.get i with
          | none => rw [hGetI] at hStep; nomatch hStep
          | some cv =>
            rw [hGetI] at hStep
            cases cv with
            | carved => nomatch hStep
            | none =>
              dsimp only at hStep
              cases hUpdC : cells.upd i .carved with
              | none => rw [hUpdC] at hStep; nomatch hStep
              | some cells' =>
                rw [hUpdC] at hStep; injection hStep with hRes hTr; subst hRes; subst hTr
                have ⟨hD, hSub⟩ := hTakeCell .none cells' (fun h => nomatch h) ((OptValRadix.get_eq_toRadix cells i).symm.trans hGetI) hUpdC
                exact ⟨rfl, hD, hSub,
                       fun _ => ⟨tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _,
                                 tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _, trivial⟩⟩
            | some v =>
              dsimp only at hStep
              cases hUpdC : cells.upd i .carved with
              | none => rw [hUpdC] at hStep; nomatch hStep
              | some cells' =>
                rw [hUpdC] at hStep; injection hStep with hRes hTr; subst hRes; subst hTr
                have ⟨hD, hSub⟩ := hTakeCell (.some v) cells' (fun h => nomatch h) ((OptValRadix.get_eq_toRadix cells i).symm.trans hGetI) hUpdC
                exact ⟨rfl, hD, hSub,
                       fun _ => ⟨tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _,
                                 tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _, trivial⟩⟩
      | _ => nomatch hStep
    | _ => nomatch hStep
  | PutElem i =>
    cases argKinds with | nil => simp at hTokWf | cons ok1 okR =>
    cases okR with | nil => simp at hTokWf | cons ok2 okR2 =>
    cases okR2 with | cons _ _ => simp at hTokWf | nil =>
    cases ok1 with | lit _ => simp at hTokWf | slot t1 sh1 =>
    cases sh1 <;> try (simp at hTokWf)
    cases ok2 with | lit _ => simp at hTokWf | slot t2 sh2 =>
    cases sh2 <;> try (simp at hTokWf)
    cases resTys with | nil => simp at hTokWf | cons r1 rR =>
    cases rR with | cons _ _ => simp at hTokWf | nil =>
    simp only [Bool.and_eq_true] at hTokWf
    have hEqR : t1 = r1 := Nat.eq_of_beq_eq_true hTokWf.1.2; subst hEqR
    cases argVals with | nil => exact False.elim hKinds | cons v1 vR =>
    cases vR with | nil => exact False.elim hKinds.2 | cons v2 vR2 =>
    cases vR2 with | cons _ _ => exact False.elim hKinds.2.2 | nil =>
    unfold coreStepOp at hStep; dsimp only at hStep
    cases v1 with
    | Tok tok1 =>
      cases tok1 with
      | Cells base elemTy cells =>
        cases v2 with
        | Tok tok2 =>
          cases tok2 with
          | Cells eBase eTy elemRad =>
            cases elemRad with
            | leaf cv =>
              dsimp only at hStep
              have hPut : ∀ (hcvNC : cv ≠ .carved),
                  (if Nat.beq eBase (base + i) && Nat.beq eTy elemTy && natBlt i cells.size then
                    match cells.get i with
                    | some .carved =>
                      match cells.upd i cv with
                      | some cells' => Step.Next [Val.Tok (.Cells base elemTy cells')] tr
                      | none => .Stuck
                    | _ => .Stuck
                   else .Stuck) = .Next resVals tr' →
                  ∃ cells', resVals = [Val.Tok (.Cells base elemTy cells')] ∧
                  tr' = tr ∧
                  valsDisjoint resVals ∧
                  (∀ a, listValAddr resVals a →
                    listValAddr [Val.Tok (.Cells base elemTy cells),
                                 Val.Tok (.Cells eBase eTy (.leaf cv))] a) := by
                intro hcvNC hSt
                cases hCond : (Nat.beq eBase (base + i) && Nat.beq eTy elemTy && natBlt i cells.size) with
                | false => simp [hCond] at hSt
                | true =>
                  simp only [hCond, ↓reduceIte] at hSt
                  simp only [Bool.and_eq_true] at hCond
                  have hBaseEq : eBase = base + i := Nat.eq_of_beq_eq_true hCond.1.1
                  subst hBaseEq
                  cases hGetI : cells.get i with
                  | none => rw [hGetI] at hSt; nomatch hSt
                  | some oldC =>
                    rw [hGetI] at hSt
                    cases oldC with
                    | none => nomatch hSt
                    | some _ => nomatch hSt
                    | carved =>
                    dsimp only at hSt
                    cases hUpdC : cells.upd i cv with
                    | none => rw [hUpdC] at hSt; nomatch hSt
                    | some cells' =>
                      rw [hUpdC] at hSt; injection hSt with hRes hTr; subst hRes; subst hTr
                      rw [OptValRadix.upd_eq_toRadix] at hUpdC
                      cases hT : cells.toRadix.upd i cv with
                      | none => rw [hT] at hUpdC; nomatch hUpdC
                      | some t' =>
                        rw [hT] at hUpdC; injection hUpdC with hEqC; subst hEqC
                        rcases hDisj with ⟨⟨hCellsDisj, hNoSelf1⟩, hCross12, ⟨hCvDisj, hNoSelf2⟩, _, _⟩
                        have ⟨hEachC, hPairsC⟩ := (optValRadixDisjoint_iff_get cells).mp hCellsDisj
                        have hDisj12 : ∀ a, tokAddr (.Cells base elemTy cells) a →
                            ¬ tokAddr (.Cells (base + i) elemTy (.leaf cv)) a :=
                          fun a ha1 ha2 => hCross12 a ha1 (Or.inl ha2)
                        have hBaseI_in2 : tokAddr (.Cells (base + i) elemTy (.leaf cv)) (base + i) :=
                          Or.inl ⟨0, cv, rfl, hcvNC, by omega⟩
                        have hNewDisj : tokDisjoint (.Cells base elemTy (OptValRadix.ofRadix t')) := by
                          refine ⟨(optValRadixDisjoint_iff_get _).mpr ⟨?_, ?_⟩, ?_⟩
                          · intro j cj hgj
                            rw [OptValRadix.toRadix_ofRadix] at hgj
                            by_cases hji : j = i
                            · subst hji; rw [Radix.get_upd_self hT] at hgj
                              injection hgj with h1; subst h1; exact hCvDisj
                            · rw [Radix.get_upd_ne hT hji] at hgj; exact hEachC j cj hgj
                          · intro j1 j2 c1 c2 hne hg1 hg2
                            rw [OptValRadix.toRadix_ofRadix] at hg1 hg2
                            by_cases h1 : j1 = i
                            · rw [h1, Radix.get_upd_self hT] at hg1
                              injection hg1 with hc; rw [← hc]
                              have h2 : j2 ≠ i := fun h => hne (h1.trans h.symm)
                              rw [Radix.get_upd_ne hT h2] at hg2
                              intro a ⟨hcva, hc2a⟩
                              exact hDisj12 a (Or.inr ((optValRadixAddr_iff_get cells a).mpr ⟨j2, c2, hg2, hc2a⟩))
                                (Or.inr hcva)
                            · by_cases h2 : j2 = i
                              · rw [h2, Radix.get_upd_self hT] at hg2
                                injection hg2 with hc; rw [← hc]
                                rw [Radix.get_upd_ne hT h1] at hg1
                                intro a ⟨hc1a, hcva⟩
                                exact hDisj12 a (Or.inr ((optValRadixAddr_iff_get cells a).mpr ⟨j1, c1, hg1, hc1a⟩))
                                  (Or.inr hcva)
                              · rw [Radix.get_upd_ne hT h1] at hg1
                                rw [Radix.get_upd_ne hT h2] at hg2
                                exact hPairsC j1 j2 c1 c2 hne hg1 hg2
                          · intro a hSub j cj hgj hnc hEqA
                            rw [OptValRadix.toRadix_ofRadix] at hgj
                            rw [optValRadixAddr_iff_get] at hSub
                            rcases hSub with ⟨k, ck, hgk, hcka⟩
                            rw [OptValRadix.toRadix_ofRadix] at hgk
                            by_cases hki : k = i
                            · rw [hki, Radix.get_upd_self hT] at hgk
                              injection hgk with hc; rw [← hc] at hcka
                              by_cases hji : j = i
                              · rw [hji] at hEqA
                                exact hNoSelf2 a hcka 0 cv rfl hcvNC (by omega)
                              · rw [Radix.get_upd_ne hT hji] at hgj
                                exact hDisj12 a (Or.inl ⟨j, cj, hgj, hnc, hEqA⟩) (Or.inr hcka)
                            · rw [Radix.get_upd_ne hT hki] at hgk
                              by_cases hji : j = i
                              · rw [hji] at hEqA; subst hEqA
                                exact hDisj12 (base + i)
                                  (Or.inr ((optValRadixAddr_iff_get cells (base + i)).mpr ⟨k, ck, hgk, hcka⟩))
                                  hBaseI_in2
                              · rw [Radix.get_upd_ne hT hji] at hgj
                                exact hNoSelf1 a ((optValRadixAddr_iff_get cells a).mpr ⟨k, ck, hgk, hcka⟩)
                                  j cj hgj hnc hEqA
                        refine ⟨_, rfl, rfl, ⟨hNewDisj, (fun _ _ h => h), trivial⟩, ?_⟩
                        intro a ha
                        rcases ha with hTokA | hNil
                        · rcases hTokA with ⟨j, cj, hgj, hnc, hEqA⟩ | hSubA
                          · rw [OptValRadix.toRadix_ofRadix] at hgj
                            by_cases hji : j = i
                            · subst hji; subst hEqA
                              exact Or.inr (Or.inl hBaseI_in2)
                            · rw [Radix.get_upd_ne hT hji] at hgj
                              exact Or.inl (Or.inl ⟨j, cj, hgj, hnc, hEqA⟩)
                          · rw [optValRadixAddr_iff_get] at hSubA
                            rcases hSubA with ⟨k, ck, hgk, hcka⟩
                            rw [OptValRadix.toRadix_ofRadix] at hgk
                            by_cases hki : k = i
                            · subst hki; rw [Radix.get_upd_self hT] at hgk
                              injection hgk with hc; subst hc
                              exact Or.inr (Or.inl (Or.inr hcka))
                            · rw [Radix.get_upd_ne hT hki] at hgk
                              exact Or.inl (Or.inr ((optValRadixAddr_iff_get cells a).mpr ⟨k, ck, hgk, hcka⟩))
                        · exact False.elim hNil
              cases cv with
              | carved => nomatch hStep
              | none =>
                rcases hPut (fun h => nomatch h) hStep with ⟨_, rfl, hTr, hD, hSub⟩
                exact ⟨hTr, hD, hSub, fun _ => ⟨tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _, trivial⟩⟩
              | some v =>
                rcases hPut (fun h => nomatch h) hStep with ⟨_, rfl, hTr, hD, hSub⟩
                exact ⟨hTr, hD, hSub, fun _ => ⟨tokTyped_of_tokSlot hKinds.1.2.1 hTokWf.2 _, trivial⟩⟩
            | _ => nomatch hStep
          | _ => nomatch hStep
        | _ => nomatch hStep
      | _ => nomatch hStep
    | _ => nomatch hStep

/-- Every `wfCoreOp`-validated Core operation that steps to `.Next resVals tr'` leaves `CoreTrace`
    unchanged (`tr' = tr`), preserves `valsDisjoint`, never invents new token addresses, and
    produces values matching `resTys` under `valsListTokTyped`. -/
theorem coreStepOp_preserves {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {spec : FunSpec}
    {tagged : Tagged} {rawArgs : List (Opnd (CoreD Wo X))}
    {argKinds : List OpndKind} {resTys : List TyIx}
    {argVals resVals : List Val} {tr tr' : CoreTrace}
    (hWfTypes : wfTypes spec.types spec.linear = true)
    (hWfOp : wfCoreOp p spec tagged rawArgs argKinds resTys = true)
    (hKinds : opndKindsSound spec.types spec.linear argKinds argVals)
    (hDisj : valsDisjoint argVals)
    (hStep : coreStepOp X tagged argVals tr = .Next resVals tr') :
    tr' = tr ∧
    valsDisjoint resVals ∧
    (∀ a, listValAddr resVals a → listValAddr argVals a) ∧
    (resVals.length = resTys.length → valsListTokTyped spec.types spec.linear resVals resTys) := by
  rcases tagged with ⟨op, tag⟩
  unfold wfCoreOp at hWfOp
  dsimp only at hWfOp
  split at hWfOp
  · nomatch hWfOp
  · split at hWfOp
    · nomatch hWfOp
    · cases op with
      | Wrap b w pk =>
        unfold coreStepOp at hStep; cases b <;> dsimp only at hStep <;>
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | Chk b sg w =>
        unfold coreStepOp at hStep; dsimp only at hStep
        cases argVals with | nil => nomatch hStep | cons v1 r1 =>
        cases v1 with
        | Word w1 x =>
          cases r1 with | nil => nomatch hStep | cons v2 r2 =>
          cases v2 with
          | Word w2 y =>
            cases r2 with | cons _ _ => nomatch hStep | nil =>
            cases b <;> dsimp only at hStep <;> split at hStep
            all_goals (first
              | (rcases evalChkBin_next hStep with ⟨n, rfl, rfl⟩; exact stepSingleNoTok rfl)
              | cases hStep)
          | _ => nomatch hStep
        | _ => nomatch hStep
      | Cmp rel sg w =>
        unfold coreStepOp at hStep; dsimp only at hStep
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | Widen sg wFrom wTo =>
        unfold coreStepOp at hStep; dsimp only at hStep
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | Trunc wFrom wTo pk =>
        unfold coreStepOp at hStep; dsimp only at hStep
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | Narrow sgFrom wFrom sgTo wTo =>
        unfold coreStepOp at hStep; dsimp only at hStep
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | Not w =>
        unfold coreStepOp at hStep; dsimp only at hStep
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | BNot =>
        unfold coreStepOp at hStep; dsimp only at hStep
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | Select =>
        dsimp only at hWfOp
        cases argKinds with | nil => simp at hWfOp | cons ac r1 =>
        cases r1 with | nil => simp at hWfOp | cons av1 r2 =>
        cases r2 with | nil => simp at hWfOp | cons av2 r3 =>
        cases r3 with | cons _ _ => simp at hWfOp | nil =>
        cases resTys with | nil => simp at hWfOp | cons rTy rR =>
        cases rR with | cons _ _ => simp at hWfOp | nil =>
        simp only [Bool.and_eq_true] at hWfOp
        rcases hWfOp with ⟨⟨_, hM1⟩, hM2⟩
        cases argVals with | nil => exact False.elim hKinds | cons vc vr1 =>
        cases vr1 with | nil => exact False.elim hKinds.2 | cons v1 vr2 =>
        cases vr2 with | nil => exact False.elim hKinds.2.2 | cons v2 vr3 =>
        cases vr3 with | cons _ _ => exact False.elim hKinds.2.2.2 | nil =>
        unfold coreStepOp at hStep; dsimp only at hStep
        cases vc with
        | Bool cBool =>
          injection hStep with hRes hTr; subst hRes; subst hTr
          rcases hDisj with ⟨_, _, hv1D, _, hv2D, _, _⟩
          cases cBool with
          | true =>
            exact ⟨rfl, ⟨hv1D, (fun _ _ h => h), trivial⟩,
                   (fun _ ha => by rcases ha with h1 | hN; exact Or.inr (Or.inl h1); exact False.elim hN),
                   fun _ => ⟨opndMatchesTy_sound hKinds.2.1 hM1, trivial⟩⟩
          | false =>
            exact ⟨rfl, ⟨hv2D, (fun _ _ h => h), trivial⟩,
                   (fun _ ha => by rcases ha with h2 | hN; exact Or.inr (Or.inr (Or.inl h2)); exact False.elim hN),
                   fun _ => ⟨opndMatchesTy_sound hKinds.2.2.1 hM2, trivial⟩⟩
        | _ => nomatch hStep
      | Make aggTy tagVal =>
        dsimp only at hWfOp
        unfold coreStepOp at hStep; dsimp only at hStep
        injection hStep with hRes hTr; subst hRes; subst hTr
        have ⟨hD, hSub, hTy⟩ := coreStepOp_make_preserves hWfTypes tagVal hWfOp hKinds hDisj
        exact ⟨rfl, hD, hSub, hTy⟩
      | Get idx =>
        unfold coreStepOp at hStep; dsimp only at hStep
        cases argVals with | nil => nomatch hStep | cons v1 r1 =>
        cases v1 with
        | Agg _ fields =>
          cases r1 with | cons _ _ => nomatch hStep | nil =>
          dsimp only at hStep
          cases hG : fields.get idx with
          | none => simp [hG] at hStep
          | some v =>
            rw [hG] at hStep; dsimp only at hStep
            cases hTok : valHasTokBool v with
            | true => simp [hTok] at hStep
            | false =>
              simp only [hTok, Bool.false_eq_true, ↓reduceIte] at hStep
              injection hStep with h1 h2; subst h1; subst h2
              exact stepSingleNoTok hTok
        | _ => nomatch hStep
      | Take idx =>
        dsimp only at hWfOp
        unfold coreStepOp at hStep; dsimp only at hStep
        cases argVals with | nil => nomatch hStep | cons v1 r1 =>
        cases v1 with
        | Agg tagVal fields =>
          cases r1 with | cons _ _ => nomatch hStep | nil =>
          dsimp only at hStep
          cases hG : fields.get idx with
          | none => simp [hG] at hStep
          | some v =>
            rw [hG] at hStep
            cases hU : fields.upd idx .Unit with
            | none => simp [hU] at hStep
            | some fields' =>
              rw [hU] at hStep; dsimp only at hStep
              injection hStep with h1 h2; subst h1; subst h2
              have ⟨hD, hSub, hTy⟩ := coreStepOp_take_preserves hWfTypes hWfOp hKinds hDisj hG hU
              exact ⟨rfl, hD, hSub, hTy⟩
        | _ => nomatch hStep
      | Tag =>
        unfold coreStepOp at hStep; dsimp only at hStep
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | SetField idx =>
        dsimp only at hWfOp
        unfold coreStepOp at hStep; dsimp only at hStep
        cases argVals with | nil => nomatch hStep | cons v1 r1 =>
        cases v1 with
        | Agg tagVal fields =>
          cases r1 with | nil => nomatch hStep | cons v r2 =>
          cases r2 with | cons _ _ => nomatch hStep | nil =>
          dsimp only at hStep
          cases hG : fields.get idx with
          | none => simp [hG] at hStep
          | some oldV =>
            rw [hG] at hStep
            cases hU : fields.upd idx v with
            | none => simp [hU] at hStep
            | some fields' =>
              rw [hU] at hStep; dsimp only at hStep
              cases hOldTok : valHasTokBool oldV with
              | true => simp [hOldTok] at hStep
              | false =>
                simp only [hOldTok, Bool.false_eq_true, ↓reduceIte] at hStep
                injection hStep with h1 h2; subst h1; subst h2
                have ⟨hD, hSub, hTy⟩ := coreStepOp_setField_preserves hWfTypes hWfOp hKinds hDisj hU
                exact ⟨rfl, hD, hSub, hTy⟩
        | _ => nomatch hStep
      | ArrSplat n =>
        unfold coreStepOp at hStep; dsimp only at hStep
        cases argVals with | nil => nomatch hStep | cons v r1 =>
        cases r1 with | cons _ _ => nomatch hStep | nil =>
        dsimp only at hStep
        cases hTok : valHasTokBool v with
        | true => simp [hTok] at hStep
        | false =>
          simp only [hTok, Bool.false_eq_true, ↓reduceIte] at hStep
          injection hStep with h1 h2; subst h1; subst h2
          have hArrNo : valHasTokBool (.Arr (ValRadix.ofRadix (Radix.splat n v))) = false :=
            valRadixHasTokBool_splatAux (Radix.depthFor n) v n .empty hTok rfl
          exact stepSingleNoTok hArrNo
      | Index =>
        unfold coreStepOp at hStep; dsimp only at hStep
        cases argVals with | nil => nomatch hStep | cons v1 r1 =>
        cases v1 with
        | Arr elems =>
          cases r1 with | nil => nomatch hStep | cons v2 r2 =>
          cases v2 with
          | Word wIdx idx =>
            cases wIdx with
            | W64 =>
              cases r2 with | cons _ _ => nomatch hStep | nil =>
              dsimp only at hStep
              cases hB : natBlt idx elems.size with
              | false => simp [hB] at hStep
              | true =>
                simp only [hB, ↓reduceIte] at hStep
                cases hG : elems.get idx with
                | none => simp [hG] at hStep
                | some v =>
                  rw [hG] at hStep; dsimp only at hStep
                  cases hTok : valHasTokBool v with
                  | true => simp [hTok] at hStep
                  | false =>
                    simp only [hTok, Bool.false_eq_true, ↓reduceIte] at hStep
                    injection hStep with h1 h2; subst h1; subst h2
                    exact stepSingleNoTok hTok
            | _ => nomatch hStep
          | _ => nomatch hStep
        | _ => nomatch hStep
      | IndexU _ =>
        unfold coreStepOp at hStep; dsimp only at hStep
        cases argVals with | nil => nomatch hStep | cons v1 r1 =>
        cases v1 with
        | Arr elems =>
          cases r1 with | nil => nomatch hStep | cons v2 r2 =>
          cases v2 with
          | Word wIdx idx =>
            cases wIdx with
            | W64 =>
              cases r2 with | cons _ _ => nomatch hStep | nil =>
              dsimp only at hStep
              cases hB : natBlt idx elems.size with
              | false => simp [hB] at hStep
              | true =>
                simp only [hB, ↓reduceIte] at hStep
                cases hG : elems.get idx with
                | none => simp [hG] at hStep
                | some v =>
                  rw [hG] at hStep; dsimp only at hStep
                  cases hTok : valHasTokBool v with
                  | true => simp [hTok] at hStep
                  | false =>
                    simp only [hTok, Bool.false_eq_true, ↓reduceIte] at hStep
                    injection hStep with h1 h2; subst h1; subst h2
                    exact stepSingleNoTok hTok
            | _ => nomatch hStep
          | _ => nomatch hStep
        | _ => nomatch hStep
      | Update =>
        dsimp only at hWfOp
        cases argKinds with | nil => simp at hWfOp | cons okArr okR =>
        cases okR with | nil => simp at hWfOp | cons aIdx okR2 =>
        cases okR2 with | nil => simp at hWfOp | cons aVal okR3 =>
        cases okR3 with | cons _ _ => simp at hWfOp | nil =>
        cases okArr with | lit _ => simp at hWfOp | slot arrTy shArr =>
        cases shArr with
        | Arr elemTy arrLen =>
          cases argVals with | nil => exact False.elim hKinds | cons vArr vr1 =>
          cases vr1 with | nil => exact False.elim hKinds.2 | cons vIdx vr2 =>
          cases vr2 with | nil => exact False.elim hKinds.2.2 | cons v vr3 =>
          cases vr3 with | cons _ _ => exact False.elim hKinds.2.2.2 | nil =>
          have hArrNoTok : valHasTokBool vArr = false :=
            opndPrimaryShape_arr_or_slice_noTok hWfTypes hKinds.1 rfl (Or.inl ⟨elemTy, arrLen, rfl⟩)
          unfold coreStepOp at hStep; dsimp only at hStep
          cases vArr with
          | Arr elems =>
            cases vIdx with
            | Word wIdx idx =>
              cases wIdx with
              | W64 =>
                dsimp only at hStep
                cases hVTok : valHasTokBool v with
                | true => simp [hVTok] at hStep
                | false =>
                  simp only [hVTok, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases hB : natBlt idx elems.size with
                  | false => simp [hB] at hStep
                  | true =>
                    simp only [hB, ↓reduceIte] at hStep
                    cases hU : elems.upd idx v with
                    | none => simp [hU] at hStep
                    | some elems' =>
                      rw [hU] at hStep; dsimp only at hStep
                      injection hStep with h1 h2; subst h1; subst h2
                      exact stepSingleNoTok (valRadixHasTokBool_upd hArrNoTok hVTok hU)
              | _ => nomatch hStep
            | _ => nomatch hStep
          | _ => nomatch hStep
        | _ => simp at hWfOp
      | UpdateU _ =>
        dsimp only at hWfOp
        cases argKinds with | nil => simp at hWfOp | cons okArr okR =>
        cases okR with | nil => simp at hWfOp | cons aIdx okR2 =>
        cases okR2 with | nil => simp at hWfOp | cons aVal okR3 =>
        cases okR3 with | cons _ _ => simp at hWfOp | nil =>
        cases okArr with | lit _ => simp at hWfOp | slot arrTy shArr =>
        cases shArr with
        | Arr elemTy arrLen =>
          cases argVals with | nil => exact False.elim hKinds | cons vArr vr1 =>
          cases vr1 with | nil => exact False.elim hKinds.2 | cons vIdx vr2 =>
          cases vr2 with | nil => exact False.elim hKinds.2.2 | cons v vr3 =>
          cases vr3 with | cons _ _ => exact False.elim hKinds.2.2.2 | nil =>
          have hArrNoTok : valHasTokBool vArr = false :=
            opndPrimaryShape_arr_or_slice_noTok hWfTypes hKinds.1 rfl (Or.inl ⟨elemTy, arrLen, rfl⟩)
          unfold coreStepOp at hStep; dsimp only at hStep
          cases vArr with
          | Arr elems =>
            cases vIdx with
            | Word wIdx idx =>
              cases wIdx with
              | W64 =>
                dsimp only at hStep
                cases hVTok : valHasTokBool v with
                | true => simp [hVTok] at hStep
                | false =>
                  simp only [hVTok, Bool.false_eq_true, ↓reduceIte] at hStep
                  cases hB : natBlt idx elems.size with
                  | false => simp [hB] at hStep
                  | true =>
                    simp only [hB, ↓reduceIte] at hStep
                    cases hU : elems.upd idx v with
                    | none => simp [hU] at hStep
                    | some elems' =>
                      rw [hU] at hStep; dsimp only at hStep
                      injection hStep with h1 h2; subst h1; subst h2
                      exact stepSingleNoTok (valRadixHasTokBool_upd hArrNoTok hVTok hU)
              | _ => nomatch hStep
            | _ => nomatch hStep
          | _ => nomatch hStep
        | _ => simp at hWfOp
      | Len =>
        unfold coreStepOp at hStep; dsimp only at hStep
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | SubSlice =>
        dsimp only at hWfOp
        cases argKinds with | nil => simp at hWfOp | cons aArr okR =>
        cases okR with | nil => simp at hWfOp | cons aLo okR2 =>
        cases okR2 with | nil => simp at hWfOp | cons aHi okR3 =>
        cases okR3 with | cons _ _ => simp at hWfOp | nil =>
        cases resTys with | nil => simp at hWfOp | cons rTy rR =>
        cases rR with | cons _ _ => simp at hWfOp | nil =>
        simp only [Bool.and_eq_true] at hWfOp
        have hArrOrSlice : ∃ sh, opndPrimaryShape aArr = some sh ∧
            ((∃ e n, sh = .Arr e n) ∨ (∃ e, sh = .Slice e)) := by
          rcases hWfOp with ⟨_, hM⟩
          cases hP : opndPrimaryShape aArr with
          | none => simp [hP] at hM
          | some sh =>
            rw [hP] at hM
            cases sh with
            | Arr e n => exact ⟨_, rfl, Or.inl ⟨e, n, rfl⟩⟩
            | Slice e => exact ⟨_, rfl, Or.inr ⟨e, rfl⟩⟩
            | _ => simp at hM
        cases argVals with | nil => exact False.elim hKinds | cons vArr vr1 =>
        cases vr1 with | nil => exact False.elim hKinds.2 | cons vLo vr2 =>
        cases vr2 with | nil => exact False.elim hKinds.2.2 | cons vHi vr3 =>
        cases vr3 with | cons _ _ => exact False.elim hKinds.2.2.2 | nil =>
        rcases hArrOrSlice with ⟨sh, hPrim, hKindSh⟩
        have hArrNoTok : valHasTokBool vArr = false :=
          opndPrimaryShape_arr_or_slice_noTok hWfTypes hKinds.1 hPrim hKindSh
        unfold coreStepOp at hStep; dsimp only at hStep
        cases vArr with
        | Arr elems =>
          cases vLo with
          | Word wLo lo =>
            cases wLo with
            | W64 =>
              cases vHi with
              | Word wHi hi =>
                cases wHi with
                | W64 =>
                  dsimp only at hStep
                  cases hCond : (Nat.ble lo hi && Nat.ble hi elems.size) with
                  | false => simp [hCond] at hStep
                  | true =>
                    simp only [hCond, ↓reduceIte] at hStep
                    cases hSl : sliceValRadix elems lo (hi - lo) with
                    | none => simp [hSl] at hStep
                    | some sub =>
                      rw [hSl] at hStep; dsimp only at hStep
                      injection hStep with h1 h2; subst h1; subst h2
                      unfold sliceValRadix at hSl
                      cases hAux : sliceValRadixAux elems lo (Radix.depthFor (hi - lo)) (hi - lo) .empty with
                      | none => simp [hAux] at hSl
                      | some r =>
                        rw [hAux] at hSl; dsimp only at hSl
                        injection hSl with hSubEq; subst hSubEq
                        exact stepSingleNoTok (valRadixHasTokBool_sliceAux elems lo _ _ .empty r hArrNoTok rfl hAux)
                | _ => nomatch hStep
              | _ => nomatch hStep
            | _ => nomatch hStep
          | _ => nomatch hStep
        | _ => nomatch hStep
      | Load valTy =>
        dsimp only at hWfOp
        cases argKinds with | nil => simp at hWfOp | cons aPtr okR =>
        cases okR with | nil => simp at hWfOp | cons okTok okR2 =>
        cases okR2 with | cons _ _ => simp at hWfOp | nil =>
        cases okTok with | lit _ => simp at hWfOp | slot tokTy shTok =>
        cases shTok <;> try (simp at hWfOp)
        cases resTys with | nil => simp at hWfOp | cons rValTy rR =>
        cases rR with | nil => simp at hWfOp | cons rTokTy rR2 =>
        cases rR2 with | cons _ _ => simp at hWfOp | nil =>
        simp only [Bool.and_eq_true] at hWfOp
        have hTokEq : tokTy = rTokTy := Nat.eq_of_beq_eq_true hWfOp.1.2; subst hTokEq
        cases argVals with | nil => exact False.elim hKinds | cons vPtr vr1 =>
        cases vr1 with | nil => exact False.elim hKinds.2 | cons vTok vr2 =>
        cases vr2 with | cons _ _ => exact False.elim hKinds.2.2 | nil =>
        unfold coreStepOp at hStep; dsimp only at hStep
        cases vPtr with
        | Ptr ptrAddr =>
          cases vTok with
          | Tok tok0 =>
            cases tok0 with
            | Cells base elemTy cells =>
              dsimp only at hStep
              cases hC : (Nat.beq valTy elemTy && Nat.ble base ptrAddr && natBlt (ptrAddr - base) cells.size) with
              | false => simp [hC] at hStep
              | true =>
                simp only [hC, ↓reduceIte] at hStep
                cases hG : cells.get (ptrAddr - base) with
                | none => simp [hG] at hStep
                | some cv =>
                  rw [hG] at hStep
                  cases cv with
                  | carved => simp at hStep
                  | none => simp at hStep
                  | some v =>
                    dsimp only at hStep
                    cases hVTok : valHasTokBool v with
                    | true => simp [hVTok] at hStep
                    | false =>
                      simp only [hVTok, Bool.false_eq_true, ↓reduceIte] at hStep
                      injection hStep with h1 h2; subst h1; subst h2
                      have hTokD : valDisjoint (.Tok (.Cells base elemTy cells)) := hDisj.2.2.1
                      refine ⟨rfl,
                              ⟨valHasTokBool_false_disj v hVTok,
                               (fun a hva _ => valHasTokBool_false_noAddr v hVTok a hva),
                               hTokD, (fun _ _ h => h), trivial⟩,
                              ?_,
                              fun _ => ⟨valTokTyped_of_noTok hVTok,
                                        tokTyped_of_tokSlot hKinds.2.1.2.1 hWfOp.2 _, trivial⟩⟩
                      intro a ha
                      rcases ha with hva | hR
                      · exact False.elim (valHasTokBool_false_noAddr v hVTok a hva)
                      · rcases hR with hta | hN
                        · exact Or.inr (Or.inl hta)
                        · exact False.elim hN
            | _ => nomatch hStep
          | _ => nomatch hStep
        | _ => nomatch hStep
      | Store valTy =>
        dsimp only at hWfOp
        unfold coreStepOp at hStep; dsimp only at hStep
        cases argVals with | nil => nomatch hStep | cons v1 r1 =>
        cases v1 with
        | Ptr ptrAddr =>
          cases r1 with | nil => nomatch hStep | cons v r2 =>
          cases r2 with | nil => nomatch hStep | cons v3 r3 =>
          cases v3 with
          | Tok tok0 =>
            cases tok0 with
            | Cells base elemTy cells =>
              cases r3 with | cons _ _ => nomatch hStep | nil =>
              dsimp only at hStep
              cases hC : (Nat.beq valTy elemTy && Nat.ble base ptrAddr && natBlt (ptrAddr - base) cells.size) with
              | false => simp [hC] at hStep
              | true =>
                simp only [hC, ↓reduceIte] at hStep
                cases hG : cells.get (ptrAddr - base) with
                | none => simp [hG] at hStep
                | some cv =>
                  rw [hG] at hStep
                  cases cv with
                  | carved => simp at hStep
                  | none =>
                    dsimp only at hStep
                    cases hU : cells.upd (ptrAddr - base) (.some v) with
                    | none => simp [hU] at hStep
                    | some cells' =>
                      rw [hU] at hStep; dsimp only at hStep
                      injection hStep with h1 h2; subst h1; subst h2
                      have ⟨hD, hSub, hTy⟩ :=
                        coreStepOp_store_preserves hWfOp hKinds hDisj hG (fun h => nomatch h) hU
                      exact ⟨rfl, hD, hSub, hTy⟩
                  | some oldV =>
                    dsimp only at hStep
                    cases hOldTok : valHasTokBool oldV with
                    | true => simp [hOldTok] at hStep
                    | false =>
                      simp only [hOldTok, Bool.false_eq_true, ↓reduceIte] at hStep
                      cases hU : cells.upd (ptrAddr - base) (.some v) with
                      | none => simp [hU] at hStep
                      | some cells' =>
                        rw [hU] at hStep; dsimp only at hStep
                        injection hStep with h1 h2; subst h1; subst h2
                        have ⟨hD, hSub, hTy⟩ :=
                          coreStepOp_store_preserves hWfOp hKinds hDisj hG (fun h => nomatch h) hU
                        exact ⟨rfl, hD, hSub, hTy⟩
            | _ => nomatch hStep
          | _ => nomatch hStep
        | _ => nomatch hStep
      | PtrAdd _ =>
        unfold coreStepOp at hStep; dsimp only at hStep
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | TokOp tp =>
        dsimp only at hWfOp
        exact coreStepOp_tokOp_preserves hWfOp hKinds hDisj hStep
      | SliceOf reqTy =>
        dsimp only at hWfOp
        cases argKinds with | nil => simp at hWfOp | cons aPtr okR =>
        cases okR with | nil => simp at hWfOp | cons okTok okR2 =>
        cases okR2 with | cons _ _ => simp at hWfOp | nil =>
        cases okTok with | lit _ => simp at hWfOp | slot tokTy shTok =>
        cases shTok <;> try (simp at hWfOp)
        cases resTys with | nil => simp at hWfOp | cons rSliceTy rR =>
        cases rR with | nil => simp at hWfOp | cons rTokTy rR2 =>
        cases rR2 with | cons _ _ => simp at hWfOp | nil =>
        simp only [Bool.and_eq_true] at hWfOp
        have hTokEq : tokTy = rTokTy := Nat.eq_of_beq_eq_true hWfOp.1.1.2; subst hTokEq
        cases argVals with | nil => exact False.elim hKinds | cons vPtr vr1 =>
        cases vr1 with | nil => exact False.elim hKinds.2 | cons vTok vr2 =>
        cases vr2 with | cons _ _ => exact False.elim hKinds.2.2 | nil =>
        unfold coreStepOp at hStep; dsimp only at hStep
        cases vPtr with
        | Ptr ptrAddr =>
          cases vTok with
          | Tok tok0 =>
            cases tok0 with
            | Cells base elemTy cells =>
              dsimp only at hStep
              cases hC : (Nat.beq reqTy elemTy && Nat.beq ptrAddr base) with
              | false => simp [hC] at hStep
              | true =>
                simp only [hC, ↓reduceIte] at hStep
                cases hFr : freezeCellsToSliceAux cells (Radix.depthFor cells.size) cells.size .empty with
                | none => simp [hFr] at hStep
                | some rad =>
                  rw [hFr] at hStep; dsimp only at hStep
                  injection hStep with h1 h2; subst h1; subst h2
                  have hArrNo : valHasTokBool (.Arr (ValRadix.ofRadix rad)) = false :=
                    valRadixHasTokBool_freezeAux cells _ _ .empty rad rfl hFr
                  have hTokD : valDisjoint (.Tok (.Cells base elemTy cells)) := hDisj.2.2.1
                  refine ⟨rfl,
                          ⟨valHasTokBool_false_disj _ hArrNo,
                           (fun a hva _ => valHasTokBool_false_noAddr _ hArrNo a hva),
                           hTokD, (fun _ _ h => h), trivial⟩,
                          ?_,
                          fun _ => ⟨valTokTyped_of_noTok hArrNo,
                                    tokTyped_of_tokSlot hKinds.2.1.2.1 hWfOp.1.2 _, trivial⟩⟩
                  intro a ha
                  rcases ha with hva | hR
                  · exact False.elim (valHasTokBool_false_noAddr _ hArrNo a hva)
                  · rcases hR with hta | hN
                    · exact Or.inr (Or.inl hta)
                    · exact False.elim hN
            | _ => nomatch hStep
          | _ => nomatch hStep
        | _ => nomatch hStep
      | FnRef fid =>
        unfold coreStepOp at hStep; dsimp only at hStep
        repeat (split at hStep)
        all_goals (cases hStep <;> exact stepSingleNoTok rfl)
      | Ext opKey =>
        unfold coreStepOp at hStep; dsimp only at hStep
        cases hInAny : argVals.any valHasTokBool with
        | true => simp [hInAny] at hStep
        | false =>
          simp only [hInAny, Bool.false_eq_true, ↓reduceIte] at hStep
          cases hEv : X.eval opKey argVals with
          | none => simp [hEv] at hStep
          | some outs =>
            rw [hEv] at hStep; dsimp only at hStep
            cases hOutAny : outs.any valHasTokBool with
            | true => simp [hOutAny] at hStep
            | false =>
              simp only [hOutAny, Bool.false_eq_true, ↓reduceIte] at hStep
              injection hStep with h1 h2; subst h1; subst h2
              have hAllNo := listAny_false_forall hOutAny
              have ⟨hOutDisj, hOutNoAddr⟩ := listNoTok_disjoint hAllNo
              exact ⟨rfl, hOutDisj,
                     (fun a ha => False.elim (hOutNoAddr a ha)),
                     valsListTokTyped_of_allNoTok hAllNo⟩

/-! ## 11. Block Environment Invariant, Return Disjointness & `wf_tokens_disjoint` -/

/-! ### Pool Monotonicity & Tree Validation Helpers -/

theorem poolOf_append_left {initPool : Nat → Prop} {tr ext : CoreTrace} {a : Nat}
    (h : poolOf initPool tr a) : poolOf initPool (tr ++ ext) a := by
  rcases h with hInit | ⟨ev, hMem, hAddr⟩
  · exact Or.inl hInit
  · exact Or.inr ⟨ev, List.mem_append_left ext hMem, hAddr⟩

theorem poolOf_single_ans {initPool : Nat → Prop} {tr : CoreTrace}
    {eid : ExternId} {args ans : List Val} {a : Nat}
    (h : listValAddr ans a) :
    poolOf initPool (tr ++ [{ ext := eid, args := Vals.ofList args, answer := Vals.ofList ans }]) a := by
  refine Or.inr ⟨{ ext := eid, args := Vals.ofList args, answer := Vals.ofList ans }, ?_, ?_⟩
  · exact List.mem_append_right tr (.head _)
  · simpa using h

theorem Tree.any_false_of_getBy {K : Type u} {V : Type v}
    {lt eq : K → K → Bool} {t : Tree K V} {p : K → V → Bool} {key : K} {val : V}
    (hEq : ∀ a b, eq a b = true → a = b)
    (hNone : t.any p = false)
    (hGet : t.getBy lt eq key = some val) :
    p key val = false := by
  induction t with
  | leaf => nomatch hGet
  | node l k v r ihl ihr =>
    change (match p k v with | true => true | false => match l.any p with | true => true | false => r.any p) = false at hNone
    cases hPkv : p k v with
    | true => rw [hPkv] at hNone; nomatch hNone
    | false =>
      rw [hPkv] at hNone; dsimp only at hNone
      cases hLA : l.any p with
      | true => rw [hLA] at hNone; nomatch hNone
      | false =>
        rw [hLA] at hNone; dsimp only at hNone
        rw [Tree.getBy_node] at hGet
        cases hEqK : eq key k with
        | true =>
          rw [hEqK] at hGet; injection hGet with hV
          have hk := hEq key k hEqK
          subst hk; subst hV; exact hPkv
        | false =>
          rw [hEqK] at hGet
          cases hLtK : lt key k with
          | true => rw [hLtK] at hGet; exact ihl hLA hGet
          | false => rw [hLtK] at hGet; exact ihr hNone hGet

theorem Tree.any_false_of_getNat {V : Type v}
    {t : Tree Nat V} (p : Nat → V → Bool) {key : Nat} {val : V}
    (hNone : t.any p = false)
    (hGet : t.getNat key = some val) :
    p key val = false :=
  Tree.any_false_of_getBy (fun _ _ h => Nat.eq_of_beq_eq_true h) hNone hGet

private theorem coreD_test_bool {Wo : Oracle} {X : Exts} (b : Bool) :
    (CoreD Wo X).test (.Bool b) = some b := rfl

private theorem coreD_fnTarget_fn {Wo : Oracle} {X : Exts} (fid : FunId) :
    (CoreD Wo X).fnTarget (.Fn fid) = some fid := rfl

theorem listAll_forall {α : Type u} {p : α → Bool} {xs : List α}
    (h : xs.all p = true) : ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => intro _ hm; nomatch hm
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    intro x hm
    cases hm with
    | head _ => exact h.1
    | tail _ hTail => exact ih h.2 x hTail

theorem listAny_false {α : Type u} {p : α → Bool} {xs : List α}
    (h : xs.any p = false) : ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => intro _ hm; nomatch hm
  | cons a rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    intro x hm
    cases hm with
    | head _ => exact h.1
    | tail _ hTail => exact ih h.2 x hTail

theorem wf_getFun {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {fid : FunId} {fd : Fun (CoreD Wo X)}
    (hProg : wfProg p = true) (hGet : p.funs.get fid = some fd) :
    wfFun p fid fd = true := by
  simp only [wfProg, Bool.and_eq_true] at hProg
  exact Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hProg.2 hGet

theorem wf_getExtern {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {eid : ExternId} {sig : ExternSig}
    (hProg : wfProg p = true) (hGet : p.externs.get eid = some sig) :
    wfExternSig eid sig = true := by
  simp only [wfProg, wfExterns, Bool.and_eq_true] at hProg
  exact Tree.all_of_getBy (fun _ _ h => ExternId.eq_of_beq h) hProg.1 hGet

/-! ### Token Provenance & Block Environment Invariant (`EnvInv`) -/

/-- Token address provenance inside a call `f(fnArgs)` started at `tr0` and currently at `tr`:
    every token address in `v` either entered via `fnArgs` or was freshly allocated after `tr0`. -/
def valProv (initPool : Nat → Prop) (fnArgs : List Val) (tr0 tr : CoreTrace) (v : Val) : Prop :=
  ∀ a, valAddr v a → listValAddr fnArgs a ∨ (poolOf initPool tr a ∧ ¬ poolOf initPool tr0 a)

theorem valProv_of_noTok {initPool : Nat → Prop} {fnArgs : List Val} {tr0 tr : CoreTrace}
    {v : Val} (h : valHasTokBool v = false) :
    valProv initPool fnArgs tr0 tr v :=
  fun a ha => False.elim (valHasTokBool_false_noAddr v h a ha)

theorem valProv_mono_trace {initPool : Nat → Prop} {fnArgs : List Val} {tr0 tr : CoreTrace}
    (ext : CoreTrace) {v : Val} (h : valProv initPool fnArgs tr0 tr v) :
    valProv initPool fnArgs tr0 (tr ++ ext) v := by
  intro a ha
  rcases h a ha with hArg | ⟨hInTr, hNot0⟩
  · exact Or.inl hArg
  · exact Or.inr ⟨poolOf_append_left hInTr, hNot0⟩

theorem valProv_in_pool {initPool : Nat → Prop} {fnArgs : List Val} {tr0 pre : CoreTrace}
    (hArgsPool : ∀ a, listValAddr fnArgs a → poolOf initPool tr0 a)
    {v : Val} (hProv : valProv initPool fnArgs tr0 (tr0 ++ pre) v) :
    ∀ a, valAddr v a → poolOf initPool (tr0 ++ pre) a := by
  intro a ha
  rcases hProv a ha with hArg | ⟨hInTr, _⟩
  · exact poolOf_append_left (hArgsPool a hArg)
  · exact hInTr

/-- Per-block slot environment invariant at `bound = numParams + numRes`. -/
structure EnvInv
    (spec : FunSpec) (slotDepth bound : Nat)
    (slotTys : Radix TyIx) (isLin deadSlots : Nat)
    (env : Radix Val)
    (prov : Val → Prop) (reserved : Nat → Prop) : Prop where
  bdTys     : Radix.BoundedDepth slotDepth slotTys
  bdEnv     : Radix.BoundedDepth slotDepth env
  linAbove  : ∀ s, bound ≤ s → bitsTest isLin s = false
  deadAbove : ∀ s, bound ≤ s → bitsTest deadSlots s = false
  slotSound : ∀ s, s < bound →
    ∃ ty sh v,
      slotTys.get s = some ty ∧
      ty < spec.types.size ∧
      spec.types.get ty = some sh ∧
      bitsTest isLin s = bitsTest spec.linear ty ∧
      env.get s = some v ∧
      (bitsTest deadSlots s = false →
        valTokTyped spec.types spec.linear v ty ∧
        valDisjoint v ∧
        prov v ∧
        (∀ a, valAddr v a → ¬ reserved a))
  pairDisj  : ∀ s1 s2 v1 v2,
    s1 < bound → s2 < bound → s1 ≠ s2 →
    bitsTest deadSlots s1 = false →
    bitsTest deadSlots s2 = false →
    env.get s1 = some v1 →
    env.get s2 = some v2 →
    twoValsDisj v1 v2

theorem EnvInv.empty (spec : FunSpec) (slotDepth : Nat) (prov : Val → Prop) :
    EnvInv spec slotDepth 0 .empty 0 0 .empty prov (fun _ => False) where
  bdTys := Radix.boundedDepth_empty slotDepth
  bdEnv := Radix.boundedDepth_empty slotDepth
  linAbove := fun s _ => bitsTest_empty s
  deadAbove := fun s _ => bitsTest_empty s
  slotSound := fun _ h => absurd h (Nat.not_lt_zero _)
  pairDisj := fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)

theorem EnvInv.clearReserved
    {spec : FunSpec} {slotDepth bound : Nat}
    {slotTys : Radix TyIx} {isLin deadSlots : Nat}
    {env : Radix Val} {prov : Val → Prop} {reserved : Nat → Prop}
    (h : EnvInv spec slotDepth bound slotTys isLin deadSlots env prov reserved) :
    EnvInv spec slotDepth bound slotTys isLin deadSlots env prov (fun _ => False) where
  bdTys := h.bdTys
  bdEnv := h.bdEnv
  linAbove := h.linAbove
  deadAbove := h.deadAbove
  slotSound := fun s hs => by
    rcases h.slotSound s hs with ⟨ty, sh, v, h1, h2, h3, h4, h5, hAct⟩
    refine ⟨ty, sh, v, h1, h2, h3, h4, h5, fun hd => ?_⟩
    rcases hAct hd with ⟨ht, hdj, hp, _⟩
    exact ⟨ht, hdj, hp, fun _ _ hf => hf⟩
  pairDisj := h.pairDisj

theorem EnvInv.monoProv
    {spec : FunSpec} {slotDepth bound : Nat}
    {slotTys : Radix TyIx} {isLin deadSlots : Nat}
    {env : Radix Val} {prov1 prov2 : Val → Prop} {reserved : Nat → Prop}
    (hImp : ∀ v, prov1 v → prov2 v)
    (h : EnvInv spec slotDepth bound slotTys isLin deadSlots env prov1 reserved) :
    EnvInv spec slotDepth bound slotTys isLin deadSlots env prov2 reserved where
  bdTys := h.bdTys
  bdEnv := h.bdEnv
  linAbove := h.linAbove
  deadAbove := h.deadAbove
  slotSound := fun s hs => by
    rcases h.slotSound s hs with ⟨ty, sh, v, h1, h2, h3, h4, h5, hAct⟩
    refine ⟨ty, sh, v, h1, h2, h3, h4, h5, fun hd => ?_⟩
    rcases hAct hd with ⟨ht, hdj, hp, hr⟩
    exact ⟨ht, hdj, hImp v hp, hr⟩
  pairDisj := h.pairDisj

theorem EnvInv.mapReserved
    {spec : FunSpec} {slotDepth bound : Nat}
    {slotTys : Radix TyIx} {isLin deadSlots : Nat}
    {env : Radix Val} {prov : Val → Prop} {res1 res2 : Nat → Prop}
    (hImp : ∀ a, res2 a → res1 a)
    (h : EnvInv spec slotDepth bound slotTys isLin deadSlots env prov res1) :
    EnvInv spec slotDepth bound slotTys isLin deadSlots env prov res2 where
  bdTys := h.bdTys
  bdEnv := h.bdEnv
  linAbove := h.linAbove
  deadAbove := h.deadAbove
  slotSound := fun s hs => by
    rcases h.slotSound s hs with ⟨ty, sh, v, h1, h2, h3, h4, h5, hAct⟩
    refine ⟨ty, sh, v, h1, h2, h3, h4, h5, fun hd => ?_⟩
    rcases hAct hd with ⟨ht, hdj, hp, hr⟩
    exact ⟨ht, hdj, hp, fun a ha hr2 => hr a ha (hImp a hr2)⟩
  pairDisj := h.pairDisj

/-! ### Soundness of `wfConsumeOpnd`, `wfConsumeOpnds`, and `wfBindResults` -/

private theorem wfConsumeSlot_sound
    {spec : FunSpec} {slotDepth bound : Nat}
    {slotTys : Radix TyIx} {isLin deadSlots : Nat}
    {env : Radix Val} {prov : Val → Prop} {reserved : Nat → Prop}
    (hEnv : EnvInv spec slotDepth bound slotTys isLin deadSlots env prov reserved)
    {slot : Nat} (hSlotLt : slot < bound)
    (hNotDead : bitsTest deadSlots slot = false)
    {ty : TyIx} {sh : TyShape}
    (hGetTy : slotTys.get slot = some ty)
    (hGetSh : spec.types.get ty = some sh)
    (forceConsume : Bool) :
    ∃ v,
      env.get slot = some v ∧
      opndKindSound spec.types spec.linear (.slot ty sh) v ∧
      valDisjoint v ∧
      prov v ∧
      (∀ a, valAddr v a → ¬ reserved a) ∧
      EnvInv spec slotDepth bound slotTys isLin
        (match bitsTest isLin slot || forceConsume with | true => bitsSet deadSlots slot | false => deadSlots)
        env prov (fun a => reserved a ∨ valAddr v a) := by
  rcases hEnv.slotSound slot hSlotLt with ⟨ty0, sh0, v, hGT0, hTyLt, hGS0, hLinEq, hEnvG, hAct0⟩
  rw [hGetTy] at hGT0; injection hGT0 with hEqT; subst hEqT
  rw [hGetSh] at hGS0; injection hGS0 with hEqS; subst hEqS
  rcases hAct0 hNotDead with ⟨hVTyped, hVDisj, hVProv, hVRes⟩
  refine ⟨v, hEnvG, ⟨hTyLt, hGetSh, hVTyped⟩, hVDisj, hVProv, hVRes, ?_⟩
  have hDeadMono : ∀ s,
      bitsTest (match bitsTest isLin slot || forceConsume with
                | true => bitsSet deadSlots slot | false => deadSlots) s = false →
      bitsTest deadSlots s = false := by
    intro s hd1
    cases hLC : (bitsTest isLin slot || forceConsume) with
    | false =>
      rw [hLC] at hd1; exact hd1
    | true =>
      rw [hLC] at hd1; dsimp only at hd1
      by_cases hEq : s = slot
      · subst s; rw [bitsTest_set_self] at hd1; nomatch hd1
      · rw [bitsTest_set_ne deadSlots slot s hEq] at hd1; exact hd1
  refine
    { bdTys := hEnv.bdTys
      bdEnv := hEnv.bdEnv
      linAbove := hEnv.linAbove
      deadAbove := fun s hs => by
        have hne : s ≠ slot := by omega
        cases hLC : (bitsTest isLin slot || forceConsume) with
        | false => exact hEnv.deadAbove s hs
        | true => dsimp only; rw [bitsTest_set_ne deadSlots slot s hne]; exact hEnv.deadAbove s hs
      slotSound := fun s hs => by
        rcases hEnv.slotSound s hs with ⟨sTy, sSh, sv, h1, h2, h3, h4, h5, hActS⟩
        refine ⟨sTy, sSh, sv, h1, h2, h3, h4, h5, fun hd1 => ?_⟩
        have hd0 := hDeadMono s hd1
        rcases hActS hd0 with ⟨hST, hSD, hSP, hSR⟩
        refine ⟨hST, hSD, hSP, fun a hsva hOr => ?_⟩
        rcases hOr with hInRes | hva
        · exact hSR a hsva hInRes
        · cases hLinB : bitsTest isLin slot with
          | false =>
            have hSpecLinF : bitsTest spec.linear ty = false := hLinEq.symm.trans hLinB
            have hvNo : valHasTokBool v = false := valTokTyped_nonLinear hSpecLinF hVTyped
            exact valHasTokBool_false_noAddr v hvNo a hva
          | true =>
            have hne : s ≠ slot := by
              intro hEq; subst s
              simp only [hLinB, Bool.true_or, bitsTest_set_self] at hd1
              nomatch hd1
            exact hEnv.pairDisj s slot sv v hs hSlotLt hne hd0 hNotDead h5 hEnvG a ⟨hsva, hva⟩
      pairDisj := fun s1 s2 v1 v2 hs1 hs2 hne hd1 hd2 hg1 hg2 =>
        hEnv.pairDisj s1 s2 v1 v2 hs1 hs2 hne (hDeadMono s1 hd1) (hDeadMono s2 hd2) hg1 hg2 }

theorem wfConsumeOpnd_sound {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {spec : FunSpec} {slotDepth numParams numRes : Nat}
    {slotTys : Radix TyIx} {isLin liveLin deadSlots : Nat}
    {env : Radix Val} {prov : Val → Prop} {reserved : Nat → Prop}
    (hNoTokProv : ∀ w, valHasTokBool w = false → prov w)
    (hEnv : EnvInv spec slotDepth (numParams + numRes) slotTys isLin deadSlots env prov reserved)
    {forceConsume : Bool} {opnd : Opnd (CoreD Wo X)}
    {ok : OpndKind} {live1 dead1 : Nat}
    (hWf : wfConsumeOpnd p spec.types numParams numRes slotTys isLin forceConsume liveLin deadSlots opnd =
             some (ok, live1, dead1)) :
    ∃ (v : Val),
      evalOpnd numParams numRes env opnd = some v ∧
      opndKindSound spec.types spec.linear ok v ∧
      valDisjoint v ∧
      prov v ∧
      (∀ a, valAddr v a → ¬ reserved a) ∧
      EnvInv spec slotDepth (numParams + numRes) slotTys isLin dead1 env prov
        (fun a => reserved a ∨ valAddr v a) := by
  cases opnd with
  | Param k =>
    unfold wfConsumeOpnd at hWf
    cases hC : (natBlt k numParams && !bitsTest deadSlots k) with
    | false => simp [hC] at hWf
    | true =>
      simp only [hC, ↓reduceIte] at hWf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
      rcases hC with ⟨hkB, hNotDead⟩
      have hkLt : k < numParams := natBlt_eq_true.mp hkB
      cases hGT : slotTys.get k with
      | none => rw [hGT] at hWf; nomatch hWf
      | some ty =>
        rw [hGT] at hWf; dsimp only at hWf
        cases hGS : spec.types.get ty with
        | none => rw [hGS] at hWf; nomatch hWf
        | some sh =>
          rw [hGS] at hWf; dsimp only at hWf
          injection hWf with hTuple
          injection hTuple with hOk hRest
          injection hRest with _ hDeadEq
          subst hOk; subst hDeadEq
          rcases wfConsumeSlot_sound hEnv (by omega) hNotDead hGT hGS forceConsume with
            ⟨v, hEG, hKS, hVD, hVP, hVR, hEnv1⟩
          refine ⟨v, ?_, hKS, hVD, hVP, hVR, hEnv1⟩
          unfold evalOpnd; simp only [hkB, ↓reduceIte]; exact hEG
  | Res k =>
    unfold wfConsumeOpnd at hWf; dsimp only at hWf
    cases hC : (natBlt k numRes && !bitsTest deadSlots (numParams + k)) with
    | false => simp [hC] at hWf
    | true =>
      simp only [hC, ↓reduceIte] at hWf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
      rcases hC with ⟨hkB, hNotDead⟩
      have hkLt : k < numRes := natBlt_eq_true.mp hkB
      cases hGT : slotTys.get (numParams + k) with
      | none => rw [hGT] at hWf; nomatch hWf
      | some ty =>
        rw [hGT] at hWf; dsimp only at hWf
        cases hGS : spec.types.get ty with
        | none => rw [hGS] at hWf; nomatch hWf
        | some sh =>
          rw [hGS] at hWf; dsimp only at hWf
          injection hWf with hTuple
          injection hTuple with hOk hRest
          injection hRest with _ hDeadEq
          subst hOk; subst hDeadEq
          rcases wfConsumeSlot_sound hEnv (by omega) hNotDead hGT hGS forceConsume with
            ⟨v, hEG, hKS, hVD, hVP, hVR, hEnv1⟩
          refine ⟨v, ?_, hKS, hVD, hVP, hVR, hEnv1⟩
          unfold evalOpnd; simp only [hkB, ↓reduceIte]; exact hEG
  | Lit lv =>
    unfold wfConsumeOpnd at hWf
    cases hC : (wfLitVal p lv && !valHasTokBool lv) with
    | false => simp [hC] at hWf
    | true =>
      simp only [hC, ↓reduceIte] at hWf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
      rcases hC with ⟨_, hNoTok⟩
      injection hWf with hTuple
      injection hTuple with hOk hRest
      injection hRest with _ hDeadEq
      subst hOk; subst hDeadEq
      refine ⟨lv, rfl, ⟨rfl, hNoTok⟩, valHasTokBool_false_disj lv hNoTok,
              hNoTokProv lv hNoTok,
              (fun a ha => False.elim (valHasTokBool_false_noAddr lv hNoTok a ha)),
              ?_⟩
      refine
        { bdTys := hEnv.bdTys
          bdEnv := hEnv.bdEnv
          linAbove := hEnv.linAbove
          deadAbove := hEnv.deadAbove
          slotSound := fun s hs => by
            rcases hEnv.slotSound s hs with ⟨ty, sh, sv, h1, h2, h3, h4, h5, hAct⟩
            refine ⟨ty, sh, sv, h1, h2, h3, h4, h5, fun hd => ?_⟩
            rcases hAct hd with ⟨ht, hdj, hp, hr⟩
            refine ⟨ht, hdj, hp, fun a ha hOr => ?_⟩
            rcases hOr with hInR | hLvA
            · exact hr a ha hInR
            · exact valHasTokBool_false_noAddr lv hNoTok a hLvA
          pairDisj := hEnv.pairDisj }

theorem wfConsumeOpnds_sound {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {spec : FunSpec} {slotDepth numParams numRes : Nat}
    {slotTys : Radix TyIx} {isLin : Nat}
    {env : Radix Val} {prov : Val → Prop}
    (hNoTokProv : ∀ w, valHasTokBool w = false → prov w) :
    ∀ {consumeFirst : Bool} {liveLin deadSlots : Nat} {reserved : Nat → Prop}
      {opnds : List (Opnd (CoreD Wo X))} {oks : List OpndKind} {live2 dead2 : Nat},
      EnvInv spec slotDepth (numParams + numRes) slotTys isLin deadSlots env prov reserved →
      wfConsumeOpnds p spec.types numParams numRes slotTys isLin consumeFirst liveLin deadSlots opnds =
        some (oks, live2, dead2) →
      ∃ (vs : List Val),
        evalOpnds numParams numRes env opnds = some vs ∧
        opndKindsSound spec.types spec.linear oks vs ∧
        valsDisjoint vs ∧
        (∀ v ∈ vs, prov v) ∧
        (∀ a, listValAddr vs a → ¬ reserved a) ∧
        EnvInv spec slotDepth (numParams + numRes) slotTys isLin dead2 env prov
          (fun a => reserved a ∨ listValAddr vs a) := by
  intro consumeFirst liveLin deadSlots reserved opnds
  induction opnds generalizing consumeFirst liveLin deadSlots reserved with
  | nil =>
    intro oks live2 dead2 hEnv hWf
    injection hWf with hT
    injection hT with hOks hR
    injection hR with _ hDead
    subst hOks; subst hDead
    refine ⟨[], rfl, trivial, trivial, (fun _ hm => nomatch hm), (fun _ ha => False.elim ha), ?_⟩
    refine
      { bdTys := hEnv.bdTys
        bdEnv := hEnv.bdEnv
        linAbove := hEnv.linAbove
        deadAbove := hEnv.deadAbove
        slotSound := fun s hs => by
          rcases hEnv.slotSound s hs with ⟨ty, sh, sv, h1, h2, h3, h4, h5, hAct⟩
          refine ⟨ty, sh, sv, h1, h2, h3, h4, h5, fun hd => ?_⟩
          rcases hAct hd with ⟨ht, hdj, hp, hr⟩
          exact ⟨ht, hdj, hp, fun a ha hOr => by rcases hOr with h1 | h2; exact hr a ha h1; exact h2⟩
        pairDisj := hEnv.pairDisj }
  | cons o os ih =>
    intro oks live2 dead2 hEnv hWf
    unfold wfConsumeOpnds at hWf
    cases h1 : wfConsumeOpnd p spec.types numParams numRes slotTys isLin consumeFirst liveLin deadSlots o with
    | none => rw [h1] at hWf; nomatch hWf
    | some tup1 =>
      rw [h1] at hWf; rcases tup1 with ⟨ok, live1, dead1⟩; dsimp only at hWf
      cases h2 : wfConsumeOpnds p spec.types numParams numRes slotTys isLin false live1 dead1 os with
      | none => rw [h2] at hWf; nomatch hWf
      | some tup2 =>
        rw [h2] at hWf; rcases tup2 with ⟨oksRest, live2', dead2'⟩; dsimp only at hWf
        injection hWf with hT
        injection hT with hOksEq hR
        injection hR with hLEq hDEq
        subst hOksEq; subst hLEq; subst hDEq
        rcases wfConsumeOpnd_sound hNoTokProv hEnv h1 with
          ⟨v, hEv1, hKS1, hVD1, hVP1, hVR1, hEnv1⟩
        rcases ih hEnv1 h2 with
          ⟨vs, hEvRest, hKSRest, hVDRest, hVPRest, hVRRest, hEnv2⟩
        refine ⟨v :: vs, ?_, ⟨hKS1, hKSRest⟩, ?_, ?_, ?_, ?_⟩
        · dsimp only [evalOpnds]; rw [hEv1, hEvRest]
        · refine ⟨hVD1, (fun a hva hRestA => hVRRest a hRestA (Or.inr hva)), hVDRest⟩
        · intro x hx
          cases hx with
          | head _ => exact hVP1
          | tail _ hTail => exact hVPRest x hTail
        · intro a ha
          rcases ha with hva | hRestA
          · exact hVR1 a hva
          · exact fun hRes => hVRRest a hRestA (Or.inl hRes)
        · refine
            { bdTys := hEnv2.bdTys
              bdEnv := hEnv2.bdEnv
              linAbove := hEnv2.linAbove
              deadAbove := hEnv2.deadAbove
              slotSound := fun s hs => by
                rcases hEnv2.slotSound s hs with ⟨ty, sh, sv, g1, g2, g3, g4, g5, hAct⟩
                refine ⟨ty, sh, sv, g1, g2, g3, g4, g5, fun hd => ?_⟩
                rcases hAct hd with ⟨ht, hdj, hp, hr⟩
                refine ⟨ht, hdj, hp, fun a ha hOr => hr a ha ?_⟩
                rcases hOr with hR0 | hConsA
                · exact Or.inl (Or.inl hR0)
                · rcases hConsA with hva | hRestA
                  · exact Or.inl (Or.inr hva)
                  · exact Or.inr hRestA
              pairDisj := hEnv2.pairDisj }

private theorem wfBindResults_step_sound
    {spec : FunSpec} {slotDepth bound : Nat}
    {slotTys : Radix TyIx} {isLin deadSlots : Nat}
    {env : Radix Val} {prov : Val → Prop}
    (hWfTypes : wfTypes spec.types spec.linear = true)
    (hBoundPow : bound < 16 ^ slotDepth)
    (hEnv : EnvInv spec slotDepth bound slotTys isLin deadSlots env prov (fun _ => False))
    {ty : TyIx} (hTyLt : ty < spec.types.size)
    {v : Val} (hVTyped : valTokTyped spec.types spec.linear v ty)
    (hVDisj : valDisjoint v) (hVProv : prov v)
    (hDisjOld : ∀ s sv, s < bound → bitsTest deadSlots s = false → env.get s = some sv → twoValsDisj sv v) :
    EnvInv spec slotDepth (bound + 1)
      (slotTys.putDepth slotDepth bound ty)
      (match bitsTest spec.linear ty with | true => bitsSet isLin bound | false => isLin)
      deadSlots (env.putDepth slotDepth bound v) prov (fun _ => False) := by
  have hEntry := wfTypes_entry hWfTypes hTyLt
  unfold wfTypeEntry at hEntry
  cases hSh : spec.types.get ty with
  | none => rw [hSh] at hEntry; nomatch hEntry
  | some sh =>
    refine
      { bdTys := Radix.boundedDepth_putDepth slotDepth slotTys bound ty hEnv.bdTys
        bdEnv := Radix.boundedDepth_putDepth slotDepth env bound v hEnv.bdEnv
        linAbove := fun s hs => by
          have hne : s ≠ bound := by omega
          cases bitsTest spec.linear ty with
          | false => exact hEnv.linAbove s (by omega)
          | true => dsimp only; rw [bitsTest_set_ne isLin bound s hne]; exact hEnv.linAbove s (by omega)
        deadAbove := fun s hs => hEnv.deadAbove s (by omega)
        slotSound := fun s hs => by
          by_cases hEq : s = bound
          · subst s
            refine ⟨ty, sh, v,
                    Radix.get_putDepth_self slotDepth slotTys bound ty hBoundPow,
                    hTyLt, hSh, ?_,
                    Radix.get_putDepth_self slotDepth env bound v hBoundPow,
                    fun _ => ⟨hVTyped, hVDisj, hVProv, fun _ _ hf => hf⟩⟩
            cases hL : bitsTest spec.linear ty with
            | false => exact hEnv.linAbove bound (Nat.le_refl bound)
            | true => exact bitsTest_set_self isLin bound
          · have hsLt : s < bound := by omega
            rcases hEnv.slotSound s hsLt with ⟨sTy, sSh, sv, g1, g2, g3, g4, g5, hAct⟩
            refine ⟨sTy, sSh, sv, ?_, g2, g3, ?_, ?_, hAct⟩
            · rw [Radix.get_putDepth_ne slotDepth slotTys bound s ty hEnv.bdTys hBoundPow hEq]
              exact g1
            · cases bitsTest spec.linear ty with
              | false => exact g4
              | true => dsimp only; rw [bitsTest_set_ne isLin bound s hEq]; exact g4
            · rw [Radix.get_putDepth_ne slotDepth env bound s v hEnv.bdEnv hBoundPow hEq]
              exact g5
        pairDisj := fun s1 s2 v1 v2 hs1 hs2 hne hd1 hd2 hg1 hg2 => by
          by_cases h1 : s1 = bound
          · subst s1
            have hs2Lt : s2 < bound := by omega
            rw [Radix.get_putDepth_self slotDepth env bound v hBoundPow] at hg1
            injection hg1 with hv1; subst v1
            rw [Radix.get_putDepth_ne slotDepth env bound s2 v hEnv.bdEnv hBoundPow (Ne.symm hne)] at hg2
            intro a ⟨ha1, ha2⟩
            exact hDisjOld s2 v2 hs2Lt hd2 hg2 a ⟨ha2, ha1⟩
          · by_cases h2 : s2 = bound
            · subst s2
              have hs1Lt : s1 < bound := by omega
              rw [Radix.get_putDepth_self slotDepth env bound v hBoundPow] at hg2
              injection hg2 with hv2; subst v2
              rw [Radix.get_putDepth_ne slotDepth env bound s1 v hEnv.bdEnv hBoundPow h1] at hg1
              exact hDisjOld s1 v1 hs1Lt hd1 hg1
            · have hs1Lt : s1 < bound := by omega
              have hs2Lt : s2 < bound := by omega
              rw [Radix.get_putDepth_ne slotDepth env bound s1 v hEnv.bdEnv hBoundPow h1] at hg1
              rw [Radix.get_putDepth_ne slotDepth env bound s2 v hEnv.bdEnv hBoundPow h2] at hg2
              exact hEnv.pairDisj s1 s2 v1 v2 hs1Lt hs2Lt hne hd1 hd2 hg1 hg2 }

theorem wfBindResults_sound {Wo : Oracle} {X : Exts}
    {spec : FunSpec} {slotDepth : Nat}
    (hWfTypes : wfTypes spec.types spec.linear = true) :
    ∀ {bound : Nat} {tys : List TyIx} {vs : List Val}
      {slotTys slotTys' : Radix TyIx} {isLin isLin' liveLin liveLin' deadSlots finalSlot : Nat}
      {env : Radix Val} {prov : Val → Prop},
      bound + vs.length ≤ 16 ^ slotDepth →
      valsListTokTyped spec.types spec.linear vs tys →
      valsDisjoint vs →
      (∀ v ∈ vs, prov v) →
      EnvInv spec slotDepth bound slotTys isLin deadSlots env prov (listValAddr vs) →
      wfBindResults spec.types spec.linear slotDepth bound tys slotTys isLin liveLin =
        some (finalSlot, slotTys', isLin', liveLin') →
      finalSlot = bound + vs.length ∧
      EnvInv spec slotDepth (bound + vs.length) slotTys' isLin' deadSlots
        (@bindResults (CoreD Wo X) slotDepth bound vs env) prov (fun _ => False) := by
  intro bound tys
  induction tys generalizing bound with
  | nil =>
    intro vs slotTys slotTys' isLin isLin' liveLin liveLin' deadSlots finalSlot env prov
          _ hTyped _ _ hEnv hWf
    cases vs with
    | cons _ _ => exact False.elim hTyped
    | nil =>
      injection hWf with hT
      injection hT with hS hR
      injection hR with hST hR2
      injection hR2 with hIL _
      subst hS; subst hST; subst hIL
      exact ⟨by simp, by simpa [bindResults] using hEnv.clearReserved⟩
  | cons ty restTys ih =>
    intro vs slotTys slotTys' isLin isLin' liveLin liveLin' deadSlots finalSlot env prov
          hFit hTyped hDisj hProv hEnv hWf
    cases vs with
    | nil => exact False.elim hTyped
    | cons v restVs =>
      unfold wfBindResults at hWf
      cases hTyB : natBlt ty spec.types.size with
      | false => simp [hTyB] at hWf
      | true =>
        simp only [hTyB, ↓reduceIte] at hWf
        have hTyLt : ty < spec.types.size := natBlt_eq_true.mp hTyB
        have hBoundPow : bound < 16 ^ slotDepth := by simp at hFit; omega
        rcases hDisj with ⟨hVD, hVCross, hRestDisj⟩
        have hDisjOld : ∀ s sv, s < bound → bitsTest deadSlots s = false → env.get s = some sv →
            twoValsDisj sv v := by
          intro s sv hs hd hg a ⟨hsva, hva⟩
          rcases hEnv.slotSound s hs with ⟨_, _, sv0, _, _, _, _, hg0, hAct⟩
          rw [hg] at hg0; injection hg0 with hEq; subst hEq
          exact (hAct hd).2.2.2 a hsva (Or.inl hva)
        have hEnvStep0 :=
          wfBindResults_step_sound hWfTypes hBoundPow hEnv.clearReserved
            hTyLt hTyped.1 hVD (hProv v (.head _)) hDisjOld
        have hEnvStepRes :
            EnvInv spec slotDepth (bound + 1)
              (slotTys.putDepth slotDepth bound ty)
              (match bitsTest spec.linear ty with | true => bitsSet isLin bound | false => isLin)
              deadSlots (env.putDepth slotDepth bound v) prov (listValAddr restVs) := by
          refine
            { bdTys := hEnvStep0.bdTys
              bdEnv := hEnvStep0.bdEnv
              linAbove := hEnvStep0.linAbove
              deadAbove := hEnvStep0.deadAbove
              slotSound := fun s hs => by
                rcases hEnvStep0.slotSound s hs with ⟨sTy, sSh, sv, g1, g2, g3, g4, g5, hAct⟩
                refine ⟨sTy, sSh, sv, g1, g2, g3, g4, g5, fun hd => ?_⟩
                rcases hAct hd with ⟨ht, hdj, hp, _⟩
                refine ⟨ht, hdj, hp, fun a hsva hInRest => ?_⟩
                by_cases hEq : s = bound
                · subst hEq
                  rw [Radix.get_putDepth_self slotDepth env s v hBoundPow] at g5
                  injection g5 with hvEq; subst hvEq
                  exact hVCross a hsva hInRest
                · have hsLt : s < bound := by omega
                  rw [Radix.get_putDepth_ne slotDepth env bound s v hEnv.bdEnv hBoundPow hEq] at g5
                  rcases hEnv.slotSound s hsLt with ⟨_, _, sv0, _, _, _, _, hg0, hAct0⟩
                  rw [g5] at hg0; injection hg0 with hvEq; subst hvEq
                  exact (hAct0 hd).2.2.2 a hsva (Or.inr hInRest)
              pairDisj := hEnvStep0.pairDisj }
        have hFit' : (bound + 1) + restVs.length ≤ 16 ^ slotDepth := by simp at hFit; omega
        have ⟨hFinalEq, hEnvFinal⟩ :=
          ih hFit' hTyped.2 hRestDisj (fun x hx => hProv x (.tail _ hx)) hEnvStepRes hWf
        have hAddAssoc : (bound + 1) + restVs.length = bound + (v :: restVs).length := by simp; omega
        rw [hAddAssoc] at hFinalEq hEnvFinal
        exact ⟨hFinalEq, hEnvFinal⟩

/-! ### `blockFinalSlotTys` Invariance & Return Compatibility Soundness -/

private theorem wfBindResults_live_irrel
    {types : Radix TyShape} {specLin slotDepth slot : Nat} {tys : List TyIx}
    {slotTys slotTys' : Radix TyIx} {isLin isLin' live1 live1' : Nat} {finalSlot : Nat}
    (h : wfBindResults types specLin slotDepth slot tys slotTys isLin live1 =
           some (finalSlot, slotTys', isLin', live1'))
    (live2 : Nat) :
    ∃ live2', wfBindResults types specLin slotDepth slot tys slotTys isLin live2 =
      some (finalSlot, slotTys', isLin', live2') := by
  induction tys generalizing slot slotTys isLin live1 live2 with
  | nil =>
    injection h with hT
    injection hT with h1 hR
    injection hR with h2 hR2
    injection hR2 with h3 _
    subst h1; subst h2; subst h3
    exact ⟨live2, rfl⟩
  | cons ty rest ih =>
    unfold wfBindResults at h ⊢
    cases hB : natBlt ty types.size with
    | false => simp [hB] at h
    | true =>
      simp only [hB, ↓reduceIte] at h ⊢
      exact ih h _

private theorem blockFinalSlotTysAux_step {Wo : Oracle} {X : Exts}
    {types : Radix TyShape} {specLin slotDepth cur : Nat}
    {slotTys slotTys' : Radix TyIx} {isLin isLin' live1 live2 : Nat} {cur' : Nat}
    {inst : Inst (CoreD Wo X)} {resTys : List TyIx}
    {rest : List (Inst (CoreD Wo X) × List TyIx)}
    (hBind : wfBindResults types specLin slotDepth cur resTys slotTys isLin live1 =
               some (cur', slotTys', isLin', live2)) :
    blockFinalSlotTysAux types specLin slotDepth cur slotTys isLin ((inst, resTys) :: rest) =
      blockFinalSlotTysAux types specLin slotDepth cur' slotTys' isLin' rest := by
  conv => lhs; unfold blockFinalSlotTysAux
  rcases wfBindResults_live_irrel hBind 0 with ⟨_, hBind0⟩
  rw [hBind0]

private theorem wfBindResults_slot_eq
    {types : Radix TyShape} {specLin slotDepth slot : Nat} {tys : List TyIx}
    {slotTys slotTys' : Radix TyIx} {isLin isLin' live live' finalSlot : Nat}
    (h : wfBindResults types specLin slotDepth slot tys slotTys isLin live =
           some (finalSlot, slotTys', isLin', live')) :
    finalSlot = slot + tys.length := by
  induction tys generalizing slot slotTys isLin live with
  | nil =>
    injection h with hT; injection hT with h1 _; simp [h1.symm]
  | cons ty rest ih =>
    unfold wfBindResults at h
    cases hB : natBlt ty types.size with
    | false => simp [hB] at h
    | true =>
      simp only [hB, ↓reduceIte] at h
      have hSub := ih h
      simp; omega

private theorem checkReturnOpndsCompat_sound {Wo : Oracle} {X : Exts}
    {numParams numRes slotDepth : Nat} {slotTys : Radix TyIx} {isLin deadSlots : Nat}
    {env : Radix Val} {prov : Val → Prop} {reserved : Nat → Prop}
    {calleeSpec : FunSpec} {callerTypes : Radix TyShape} {callerLin : Nat}
    (hWfCallee : wfTypes calleeSpec.types calleeSpec.linear = true)
    (hWfCaller : wfTypes callerTypes callerLin = true)
    (_hEnv : EnvInv calleeSpec slotDepth (numParams + numRes) slotTys isLin deadSlots env prov reserved) :
    ∀ {retOpnds : List (Opnd (CoreD Wo X))} {retKinds : List OpndKind} {retVals : List Val}
      {callerResTys : List TyIx},
      evalOpnds numParams numRes env retOpnds = some retVals →
      opndKindsSound calleeSpec.types calleeSpec.linear retKinds retVals →
      (∀ i o ok, listNth retOpnds i = some o → listNth retKinds i = some ok →
        match o with
        | .Param k => ∃ ty sh, ok = .slot ty sh ∧ slotTys.get k = some ty
        | .Res k => ∃ ty sh, ok = .slot ty sh ∧ slotTys.get (numParams + k) = some ty
        | .Lit lv => ok = .lit lv) →
      checkReturnOpndsCompat numParams (numParams + numRes) slotTys calleeSpec
        callerTypes callerLin retOpnds callerResTys = true →
      valsListTokTyped callerTypes callerLin retVals callerResTys := by
  intro retOpnds
  induction retOpnds with
  | nil =>
    intro retKinds retVals callerResTys hEv _ _ hCompat
    injection hEv with hV; subst hV
    cases callerResTys with
    | nil => trivial
    | cons _ _ => nomatch hCompat
  | cons o os ih =>
    intro retKinds retVals callerResTys hEv hKinds hShape hCompat
    cases retKinds with
    | nil =>
      cases retVals with
      | nil =>
        dsimp only [evalOpnds] at hEv
        cases h1 : evalOpnd numParams numRes env o with
        | none => rw [h1] at hEv; nomatch hEv
        | some _ =>
          rw [h1] at hEv; dsimp only at hEv
          cases h2 : evalOpnds numParams numRes env os <;> rw [h2] at hEv <;> nomatch hEv
      | cons _ _ => exact False.elim hKinds
    | cons ok oks =>
      cases retVals with
      | nil => exact False.elim hKinds
      | cons v vs =>
        cases callerResTys with
        | nil => nomatch hCompat
        | cons rTy rs =>
          dsimp only [evalOpnds] at hEv
          cases hEv1 : evalOpnd numParams numRes env o with
          | none => rw [hEv1] at hEv; nomatch hEv
          | some v0 =>
            rw [hEv1] at hEv
            cases hEvR : evalOpnds numParams numRes env os with
            | none => rw [hEvR] at hEv; nomatch hEv
            | some vs0 =>
              rw [hEvR] at hEv
              injection hEv with hConsEq
              injection hConsEq with hvEq hvsEq
              subst hvEq; subst hvsEq
              have hHeadSh := hShape 0 o ok rfl rfl
              have hTailSh : ∀ i o' ok', listNth os i = some o' → listNth oks i = some ok' → _ :=
                fun i o' ok' ho hok => hShape (i + 1) o' ok' ho hok
              unfold checkReturnOpndsCompat at hCompat; dsimp only at hCompat
              cases o with
              | Param k =>
                rcases hHeadSh with ⟨ty, sh, rfl, hGT⟩
                cases hB : natBlt k numParams with
                | false => simp [hB] at hCompat
                | true =>
                  simp only [hB, ↓reduceIte, hGT] at hCompat
                  cases hTC : typesCompatible calleeSpec.types calleeSpec.linear ty callerTypes callerLin rTy with
                  | false => simp [hTC] at hCompat
                  | true =>
                    simp only [hTC, ↓reduceIte] at hCompat
                    exact ⟨typesCompatible_sound hWfCallee hWfCaller hTC hKinds.1.2.2,
                           ih hEvR hKinds.2 hTailSh hCompat⟩
              | Res k =>
                rcases hHeadSh with ⟨ty, sh, rfl, hGT⟩
                cases hB : natBlt (numParams + k) (numParams + numRes) with
                | false => simp [hB] at hCompat
                | true =>
                  simp only [hB, ↓reduceIte, hGT] at hCompat
                  cases hTC : typesCompatible calleeSpec.types calleeSpec.linear ty callerTypes callerLin rTy with
                  | false => simp [hTC] at hCompat
                  | true =>
                    simp only [hTC, ↓reduceIte] at hCompat
                    exact ⟨typesCompatible_sound hWfCallee hWfCaller hTC hKinds.1.2.2,
                           ih hEvR hKinds.2 hTailSh hCompat⟩
              | Lit lv =>
                subst hHeadSh
                cases hC1 : canAcceptNonLinear callerTypes callerLin rTy with
                | false => simp [hC1] at hCompat
                | true =>
                  simp only [hC1, ↓reduceIte] at hCompat
                  exact ⟨valTokTyped_of_noTok hKinds.1.2, ih hEvR hKinds.2 hTailSh hCompat⟩

private theorem wfConsumeOpnds_shapes {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {types : Radix TyShape} {numParams numRes : Nat}
    {slotTys : Radix TyIx} {isLin : Nat} :
    ∀ {consumeFirst : Bool} {liveLin deadSlots : Nat}
      {opnds : List (Opnd (CoreD Wo X))} {oks : List OpndKind} {live2 dead2 : Nat},
      wfConsumeOpnds p types numParams numRes slotTys isLin consumeFirst liveLin deadSlots opnds =
        some (oks, live2, dead2) →
      ∀ i o ok, listNth opnds i = some o → listNth oks i = some ok →
        match o with
        | .Param k => ∃ ty sh, ok = .slot ty sh ∧ slotTys.get k = some ty ∧
            (bitsTest isLin k = false → bitsTest deadSlots k = false)
        | .Res k => ∃ ty sh, ok = .slot ty sh ∧ slotTys.get (numParams + k) = some ty ∧
            (bitsTest isLin (numParams + k) = false → bitsTest deadSlots (numParams + k) = false)
        | .Lit lv => ok = .lit lv := by
  intro consumeFirst liveLin deadSlots opnds
  induction opnds generalizing consumeFirst liveLin deadSlots with
  | nil => intro _ _ _ _ _ _ _ ho _; nomatch ho
  | cons o os ih =>
    intro oks live2 dead2 hWf i o' ok' ho hok
    unfold wfConsumeOpnds at hWf
    cases h1 : wfConsumeOpnd p types numParams numRes slotTys isLin consumeFirst liveLin deadSlots o with
    | none => rw [h1] at hWf; nomatch hWf
    | some t1 =>
      rw [h1] at hWf; rcases t1 with ⟨ok1, l1, d1⟩; dsimp only at hWf
      cases h2 : wfConsumeOpnds p types numParams numRes slotTys isLin false l1 d1 os with
      | none => rw [h2] at hWf; nomatch hWf
      | some t2 =>
        rw [h2] at hWf; rcases t2 with ⟨oksR, l2, d2⟩; dsimp only at hWf
        injection hWf with hT; injection hT with hOks _
        subst hOks
        cases i with
        | zero =>
          injection ho with hoEq; injection hok with hokEq
          subst hoEq; subst hokEq
          cases o with
          | Param k =>
            unfold wfConsumeOpnd at h1
            cases hC : (natBlt k numParams && !bitsTest deadSlots k) with
            | false => simp [hC] at h1
            | true =>
              simp only [hC, ↓reduceIte] at h1
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
              cases hGT : slotTys.get k with
              | none => rw [hGT] at h1; nomatch h1
              | some ty =>
                rw [hGT] at h1; dsimp only at h1
                cases hGS : types.get ty with
                | none => rw [hGS] at h1; nomatch h1
                | some sh =>
                  rw [hGS] at h1; dsimp only at h1
                  injection h1 with hT1; injection hT1 with hOkEq _
                  exact ⟨ty, sh, hOkEq.symm, hGT, fun _ => hC.2⟩
          | Res k =>
            unfold wfConsumeOpnd at h1; dsimp only at h1
            cases hC : (natBlt k numRes && !bitsTest deadSlots (numParams + k)) with
            | false => simp [hC] at h1
            | true =>
              simp only [hC, ↓reduceIte] at h1
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
              cases hGT : slotTys.get (numParams + k) with
              | none => rw [hGT] at h1; nomatch h1
              | some ty =>
                rw [hGT] at h1; dsimp only at h1
                cases hGS : types.get ty with
                | none => rw [hGS] at h1; nomatch h1
                | some sh =>
                  rw [hGS] at h1; dsimp only at h1
                  injection h1 with hT1; injection hT1 with hOkEq _
                  exact ⟨ty, sh, hOkEq.symm, hGT, fun _ => hC.2⟩
          | Lit lv =>
            unfold wfConsumeOpnd at h1
            cases hC : (wfLitVal p lv && !valHasTokBool lv) with
            | false => simp [hC] at h1
            | true =>
              simp only [hC, ↓reduceIte] at h1
              injection h1 with hT1; injection hT1 with hOkEq _
              exact hOkEq.symm
        | succ k =>
          have hDeadSub : ∀ s, bitsTest d1 s = false → bitsTest deadSlots s = false := by
            intro s hd1
            cases o with
            | Lit lv =>
              dsimp only [wfConsumeOpnd] at h1
              split at h1
              · injection h1 with hT1; injection hT1 with _ hR1; injection hR1 with _ hDEq
                rw [hDEq]; exact hd1
              · nomatch h1
            | Param pk =>
              unfold wfConsumeOpnd at h1
              cases hC : (natBlt pk numParams && !bitsTest deadSlots pk) with
              | false => simp [hC] at h1
              | true =>
                simp only [hC, ↓reduceIte] at h1
                cases hGT : slotTys.get pk with | none => rw [hGT] at h1; nomatch h1 | some ty =>
                rw [hGT] at h1; dsimp only at h1
                cases hGS : types.get ty with | none => rw [hGS] at h1; nomatch h1 | some sh =>
                rw [hGS] at h1; dsimp only at h1
                injection h1 with hT1; injection hT1 with _ hR1; injection hR1 with _ hDEq
                rw [← hDEq] at hd1
                cases hLC : (bitsTest isLin pk || consumeFirst) with
                | false => rw [hLC] at hd1; exact hd1
                | true =>
                  rw [hLC] at hd1; dsimp only at hd1
                  by_cases hEq : s = pk
                  · subst s; rw [bitsTest_set_self] at hd1; nomatch hd1
                  · rw [bitsTest_set_ne deadSlots pk s hEq] at hd1; exact hd1
            | Res rk =>
              unfold wfConsumeOpnd at h1; dsimp only at h1
              cases hC : (natBlt rk numRes && !bitsTest deadSlots (numParams + rk)) with
              | false => simp [hC] at h1
              | true =>
                simp only [hC, ↓reduceIte] at h1
                cases hGT : slotTys.get (numParams + rk) with | none => rw [hGT] at h1; nomatch h1 | some ty =>
                rw [hGT] at h1; dsimp only at h1
                cases hGS : types.get ty with | none => rw [hGS] at h1; nomatch h1 | some sh =>
                rw [hGS] at h1; dsimp only at h1
                injection h1 with hT1; injection hT1 with _ hR1; injection hR1 with _ hDEq
                rw [← hDEq] at hd1
                cases hLC : (bitsTest isLin (numParams + rk) || consumeFirst) with
                | false => rw [hLC] at hd1; exact hd1
                | true =>
                  rw [hLC] at hd1; dsimp only at hd1
                  by_cases hEq : s = numParams + rk
                  · subst s; rw [bitsTest_set_self] at hd1; nomatch hd1
                  · rw [bitsTest_set_ne deadSlots (numParams + rk) s hEq] at hd1; exact hd1
          have hSub := ih h2 k o' ok' ho hok
          cases o' with
          | Lit _ => exact hSub
          | Param pk =>
            rcases hSub with ⟨ty, sh, hOkEq, hGT, hND⟩
            exact ⟨ty, sh, hOkEq, hGT, fun hNL => hDeadSub pk (hND hNL)⟩
          | Res rk =>
            rcases hSub with ⟨ty, sh, hOkEq, hGT, hND⟩
            exact ⟨ty, sh, hOkEq, hGT, fun hNL => hDeadSub (numParams + rk) (hND hNL)⟩

private theorem externTokTyped_of_all {types : Radix TyShape} {linear : Nat}
    {ans : List Val} {resTys : List TyIx}
    (hAll : resTys.all (fun ty =>
      natBlt ty types.size && bitsTest linear ty &&
      match types.get ty with
      | some .Tok | some (.Param _) => true
      | _ => false) = true)
    (hLen : ans.length = resTys.length) :
    valsListTokTyped types linear ans resTys := by
  induction ans generalizing resTys with
  | nil =>
    cases resTys with
    | nil => trivial
    | cons _ _ => nomatch hLen
  | cons v vs ih =>
    cases resTys with
    | nil => nomatch hLen
    | cons ty tys =>
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      rcases hAll with ⟨⟨⟨_, hLin⟩, hShOk⟩, hTailAll⟩
      refine ⟨?_, ih hTailAll (Nat.succ.inj hLen)⟩
      unfold valTokTyped valTokTypedFuel
      simp only [hLin, ↓reduceIte]
      right
      cases hSh : types.get ty with
      | none => rw [hSh] at hShOk; nomatch hShOk
      | some sh =>
        rw [hSh] at hShOk
        cases sh <;> first | trivial | nomatch hShOk

/-! ### Fuel-Indexed Return Disjointness & Provenance (`wf_run_ret_sound`) -/

/-- Return value contract proved inductively across `run_fun`, `run_block`, and `run_insts`. -/
structure RetSound {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (initPool : Nat → Prop)
    (fd : Fun (CoreD Wo X)) (fnArgs : List Val) (tr0 : CoreTrace)
    (retVals : List Val) (tr1 : CoreTrace) : Prop where
  disj      : valsDisjoint retVals
  traceExt  : ∃ ext, tr1 = tr0 ++ ext
  prov      : ∀ a, listValAddr retVals a →
                listValAddr fnArgs a ∨ (poolOf initPool tr1 a ∧ ¬ poolOf initPool tr0 a)
  noLinRet  : fnHasLinearReturn fd = false → ∀ v ∈ retVals, valHasTokBool v = false
  compatRet : ∀ (callerTypes : Radix TyShape) (callerLin : Nat) (callerResTys : List TyIx),
                wfTypes callerTypes callerLin = true →
                calleeReturnsCompatible fd callerTypes callerLin callerResTys = true →
                retVals.length = callerResTys.length →
                valsListTokTyped callerTypes callerLin retVals callerResTys

/-- Entry arguments `args` match function `f`'s entry block parameter types. -/
def fnArgsTokTyped {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (args : List Val) : Prop :=
  match p.funs.get f with
  | none => True
  | some fd =>
    match fd.blocks.getNat fd.entry with
    | none => True
    | some entryBlk =>
      args.length = entryBlk.params.length →
      valsListTokTyped fd.spec.types fd.spec.linear args entryBlk.params

private theorem listMem_of_listNth {α : Type u} :
    ∀ {xs : List α} {i : Nat} {x : α}, listNth xs i = some x → x ∈ xs
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by injection h with h1; subst h1; exact .head _
  | _ :: _, _ + 1, _, h => .tail _ (listMem_of_listNth h)

private theorem listNth_of_listMem {α : Type u} :
    ∀ {xs : List α} {x : α}, x ∈ xs → ∃ i, listNth xs i = some x
  | [], _, h => nomatch h
  | _ :: _, _, .head _ => ⟨0, rfl⟩
  | _ :: rest, _, .tail _ hT =>
    let ⟨i, hi⟩ := listNth_of_listMem (xs := rest) hT
    ⟨i + 1, hi⟩

private theorem listValAddr_of_mem :
    ∀ {vs : List Val} {v : Val} {a : Nat}, v ∈ vs → valAddr v a → listValAddr vs a
  | [], _, _, h, _ => nomatch h
  | _ :: _, _, _, .head _, ha => Or.inl ha
  | _ :: rest, _, _, .tail _ hT, ha => Or.inr (listValAddr_of_mem (vs := rest) hT ha)

private theorem evalOpnds_some_nth {D : Dialect} {numParams numRes : Nat} {env : Radix D.Val} :
    ∀ {os : List (Opnd D)} {vs : List D.Val} {i : Nat} {o : Opnd D},
      evalOpnds numParams numRes env os = some vs →
      listNth os i = some o →
      ∃ w, evalOpnd numParams numRes env o = some w
  | [], _, _, _, _, ho => nomatch ho
  | x :: xs, _, i, o, hEv, ho => by
    dsimp only [evalOpnds] at hEv
    cases hx : evalOpnd numParams numRes env x with
    | none => rw [hx] at hEv; nomatch hEv
    | some wx =>
      rw [hx] at hEv; dsimp only at hEv
      cases hxs : evalOpnds numParams numRes env xs with
      | none => rw [hxs] at hEv; nomatch hEv
      | some _ =>
        cases i with
        | zero => injection ho with h1; subst h1; exact ⟨wx, hx⟩
        | succ m => exact evalOpnds_some_nth hxs ho

private theorem wfConsumeOpnds_length {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {types : Radix TyShape} {numParams numRes : Nat}
    {slotTys : Radix TyIx} {isLin : Nat} :
    ∀ {consumeFirst : Bool} {liveLin deadSlots : Nat}
      {opnds : List (Opnd (CoreD Wo X))} {oks : List OpndKind} {live2 dead2 : Nat},
      wfConsumeOpnds p types numParams numRes slotTys isLin consumeFirst liveLin deadSlots opnds =
        some (oks, live2, dead2) →
      opnds.length = oks.length
  | _, _, _, [], _, _, _, h => by
    unfold wfConsumeOpnds at h
    injection h with hT; injection hT with hK _; subst hK; rfl
  | cf, ll, ds, o0 :: os0, _, _, _, h => by
    unfold wfConsumeOpnds at h
    cases hc1 : wfConsumeOpnd p types numParams numRes slotTys isLin cf ll ds o0 with
    | none => rw [hc1] at h; nomatch h
    | some t1 =>
      rw [hc1] at h; rcases t1 with ⟨ok0, l1, d1⟩; dsimp only at h
      cases hc2 : wfConsumeOpnds p types numParams numRes slotTys isLin false l1 d1 os0 with
      | none => rw [hc2] at h; nomatch h
      | some t2 =>
        rw [hc2] at h; rcases t2 with ⟨oks0, _, _⟩; dsimp only at h
        injection h with hT; injection hT with hK _; subst hK
        exact congrArg Nat.succ (wfConsumeOpnds_length hc2)

private theorem opndKindsSound_nth {types : Radix TyShape} {lin : Nat} :
    ∀ {oks : List OpndKind} {vs : List Val} {i : Nat} {ok : OpndKind} {v : Val},
      opndKindsSound types lin oks vs →
      listNth oks i = some ok →
      listNth vs i = some v →
      opndKindSound types lin ok v
  | [], _, _, _, _, _, hok, _ => nomatch hok
  | _ :: _, [], _, _, _, hKS, _, _ => False.elim hKS
  | _ :: _, _ :: _, 0, _, _, hKS, hok, hv => by
    injection hok with h1; injection hv with h2; subst h1; subst h2; exact hKS.1
  | _ :: _, _ :: _, _ + 1, _, _, hKS, hok, hv =>
    opndKindsSound_nth hKS.2 hok hv

private theorem wf_runTerm_ret_sound {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {initPool : Nat → Prop} {n : Nat}
    (hProg : wfProg p = true)
    (hKeeps : Wo.keeps p.externs initPool)
    (ihFun : ∀ (g : FunId) (gFun : Fun (CoreD Wo X)) (gArgs : List Val) (gTr0 : CoreTrace)
               (gRets : List Val) (gTr1 : CoreTrace),
               p.funs.get g = some gFun →
               valsDisjoint gArgs →
               fnArgsTokTyped p g gArgs →
               (∀ a, listValAddr gArgs a → poolOf initPool gTr0 a) →
               runCore p n (.fun_ g gArgs gTr0) = some (.Ret gRets gTr1) →
               RetSound p initPool gFun gArgs gTr0 gRets gTr1)
    (ihBlk : ∀ (b' : Nat) (fd' : Fun (CoreD Wo X)) (f' : FunId) (fnArgs' : List Val)
               (tr0' pre' : CoreTrace) (ps' : List Val) (blk' : Block (CoreD Wo X))
               (rets' : List Val) (tr1' : CoreTrace),
               p.funs.get f' = some fd' →
               fd'.blocks.getNat b' = some blk' →
               valsDisjoint ps' →
               valsListTokTyped fd'.spec.types fd'.spec.linear ps' blk'.params →
               (∀ a, listValAddr fnArgs' a → poolOf initPool tr0' a) →
               (∀ v ∈ ps', valProv initPool fnArgs' tr0' (tr0' ++ pre') v) →
               runCore p n (.block f' b' ps' (tr0' ++ pre')) = some (.Ret rets' tr1') →
               RetSound p initPool fd' fnArgs' tr0' rets' tr1')
    {f : FunId} {fd : Fun (CoreD Wo X)} (hGetF : p.funs.get f = some fd)
    (hWfTypes : wfTypes fd.spec.types fd.spec.linear = true)
    {sitesMap : Radix Nat} {b : Nat} {blk : Block (CoreD Wo X)}
    (hGetBlk : fd.blocks.getNat b = some blk)
    {fnArgs : List Val} {tr0 pre : CoreTrace}
    (hArgsPool : ∀ a, listValAddr fnArgs a → poolOf initPool tr0 a)
    {atIdx numParams numRes slotDepth : Nat}
    (hNumParams : numParams = blk.params.length)
    {slotTys : Radix TyIx} {isLin liveLin deadSlots : Nat} {env : Radix Val}
    (hFinalEq : blockFinalSlotTys fd.spec blk = some (numParams + numRes, slotTys, isLin))
    (hEnv : EnvInv fd.spec slotDepth (numParams + numRes) slotTys isLin deadSlots env
              (valProv initPool fnArgs tr0 (tr0 ++ pre)) (fun _ => False))
    (hWfT : wfTerm p f fd sitesMap b atIdx numParams numRes slotTys isLin liveLin deadSlots blk.term = true)
    {retVals : List Val} {tr1 : CoreTrace}
    (hRun : runTermStep p (runCore p n) f fd b atIdx numParams numRes env blk.term (tr0 ++ pre) =
              some (.Ret retVals tr1)) :
    RetSound p initPool fd fnArgs tr0 retVals tr1 := by
  have hEdgeTransfer :
      ∀ {l0 d0 : Nat} {res0 : Nat → Prop} {edge : Edge (CoreD Wo X)},
        EnvInv fd.spec slotDepth (numParams + numRes) slotTys isLin d0 env
          (valProv initPool fnArgs tr0 (tr0 ++ pre)) res0 →
        wfEdge p fd numParams numRes slotTys isLin l0 d0 edge = true →
        (∀ (edgeVals : List Val),
           evalOpnds numParams numRes env edge.args = some edgeVals →
           runCore p n (.block f edge.to edgeVals (tr0 ++ pre)) = some (.Ret retVals tr1)) →
        RetSound p initPool fd fnArgs tr0 retVals tr1 := by
    intro l0 d0 res0 edge hEnv0 hWfE hRunE
    unfold wfEdge at hWfE
    cases hDst : fd.blocks.getNat edge.to with
    | none => rw [hDst] at hWfE; nomatch hWfE
    | some dstBlk =>
      rw [hDst] at hWfE; dsimp only at hWfE
      cases hCons : wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false l0 d0 edge.args with
      | none => rw [hCons] at hWfE; nomatch hWfE
      | some tup =>
        rw [hCons] at hWfE; rcases tup with ⟨argKinds, _, _⟩; dsimp only at hWfE
        simp only [Bool.and_eq_true] at hWfE
        rcases wfConsumeOpnds_sound (fun _ hw => valProv_of_noTok hw) hEnv0.clearReserved hCons with
          ⟨edgeVals, hEv, hKS, hDisjE, hProvE, _, _⟩
        have ⟨_, hTypedE⟩ := opndsMatchTys_sound hKS hWfE.2
        exact ihBlk edge.to fd f fnArgs tr0 pre edgeVals dstBlk retVals tr1
          hGetF hDst hDisjE hTypedE hArgsPool hProvE (hRunE edgeVals hEv)
  cases hTerm : blk.term with
  | Trap code =>
    rw [hTerm] at hRun; dsimp only [runTermStep] at hRun; nomatch hRun
  | Jump edge =>
    rw [hTerm] at hWfT hRun
    dsimp only [wfTerm, runTermStep] at hWfT hRun
    exact hEdgeTransfer hEnv hWfT (fun edgeVals hEv => by rw [hEv] at hRun; exact hRun)
  | Branch cond tEdge fEdge =>
    rw [hTerm] at hWfT hRun
    dsimp only [wfTerm] at hWfT; dsimp only [runTermStep] at hRun
    cases hC : wfConsumeOpnd p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots cond with
    | none => rw [hC] at hWfT; nomatch hWfT
    | some tup =>
      rw [hC] at hWfT; rcases tup with ⟨condKind, l0, d0⟩; dsimp only at hWfT
      simp only [Bool.and_eq_true] at hWfT
      rcases hWfT with ⟨⟨_, hWfTE⟩, hWfFE⟩
      rcases wfConsumeOpnd_sound (fun _ hw => valProv_of_noTok hw) hEnv hC with
        ⟨cv, hEvC, _, _, _, _, hEnv0⟩
      rw [hEvC] at hRun; dsimp only at hRun
      cases cv with
      | Bool bVal =>
        cases bVal with
        | true =>
          dsimp only at hRun
          exact hEdgeTransfer hEnv0 hWfTE (fun edgeVals hEv => by rw [hEv] at hRun; exact hRun)
        | false =>
          dsimp only at hRun
          exact hEdgeTransfer hEnv0 hWfFE (fun edgeVals hEv => by rw [hEv] at hRun; exact hRun)
      | _ => nomatch hRun
  | Switch scrut casesTree dflt =>
    rw [hTerm] at hWfT hRun
    dsimp only [wfTerm] at hWfT; dsimp only [runTermStep] at hRun
    cases hS : wfConsumeOpnd p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots scrut with
    | none => rw [hS] at hWfT; nomatch hWfT
    | some tup =>
      rw [hS] at hWfT; rcases tup with ⟨scrutKind, l0, d0⟩; dsimp only at hWfT
      simp only [Bool.and_eq_true] at hWfT
      rcases hWfT with ⟨⟨_, hWfDflt⟩, hWfCases⟩
      rcases wfConsumeOpnd_sound (fun _ hw => valProv_of_noTok hw) hEnv hS with
        ⟨sv, hEvS, _, _, _, _, hEnv0⟩
      rw [hEvS] at hRun; dsimp only at hRun
      have hSwitchKey :
          ∀ (k : Nat),
            (∀ (edgeVals : List Val),
               casesTree.getNat k = none →
               evalOpnds numParams numRes env dflt.args = some edgeVals →
               runCore p n (.block f dflt.to edgeVals (tr0 ++ pre)) = some (.Ret retVals tr1)) →
            (∀ (e : Edge (CoreD Wo X)) (edgeVals : List Val),
               casesTree.getNat k = some e →
               evalOpnds numParams numRes env e.args = some edgeVals →
               runCore p n (.block f e.to edgeVals (tr0 ++ pre)) = some (.Ret retVals tr1)) →
            RetSound p initPool fd fnArgs tr0 retVals tr1 := by
        intro k hNone hSome
        cases hCaseGet : casesTree.getNat k with
        | none =>
          exact hEdgeTransfer hEnv0 hWfDflt (fun edgeVals hEv => hNone edgeVals hCaseGet hEv)
        | some e =>
          have hWfE : wfEdge p fd numParams numRes slotTys isLin l0 d0 e = true :=
            Tree.all_of_getNat (p := fun _ e0 => wfEdge p fd numParams numRes slotTys isLin l0 d0 e0)
              hWfCases hCaseGet
          exact hEdgeTransfer hEnv0 hWfE (fun edgeVals hEv => hSome e edgeVals hCaseGet hEv)
      cases sv with
      | Word _ k =>
        dsimp only at hRun
        exact hSwitchKey k
          (fun edgeVals hCG hEv => by rw [hCG] at hRun; dsimp only at hRun; rw [hEv] at hRun; exact hRun)
          (fun e edgeVals hCG hEv => by rw [hCG] at hRun; dsimp only at hRun; rw [hEv] at hRun; exact hRun)
      | Agg k _ =>
        dsimp only at hRun
        exact hSwitchKey k
          (fun edgeVals hCG hEv => by rw [hCG] at hRun; dsimp only at hRun; rw [hEv] at hRun; exact hRun)
          (fun e edgeVals hCG hEv => by rw [hCG] at hRun; dsimp only at hRun; rw [hEv] at hRun; exact hRun)
      | _ => nomatch hRun
  | TailCall callee argOpnds =>
    rw [hTerm] at hWfT hRun
    dsimp only [wfTerm] at hWfT; dsimp only [runTermStep] at hRun
    simp only [Bool.and_eq_true] at hWfT
    rcases hWfT with ⟨⟨_, _⟩, hConsMatch⟩
    cases hCons : wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots argOpnds with
    | none => rw [hCons] at hConsMatch; nomatch hConsMatch
    | some tup =>
      rw [hCons] at hConsMatch; rcases tup with ⟨argKinds, _, _⟩; dsimp only at hConsMatch
      simp only [Bool.and_eq_true] at hConsMatch
      rcases hConsMatch with ⟨_, hCalleeWf⟩
      rcases wfConsumeOpnds_sound (fun _ hw => valProv_of_noTok hw) hEnv hCons with
        ⟨callArgs, hEvArgs, hKS, hDisjArgs, hProvArgs, _, _⟩
      rw [hEvArgs] at hRun; dsimp only at hRun
      cases callee with
      | Direct gFid =>
        dsimp only at hCalleeWf hRun
        cases hGetG : p.funs.get gFid with
        | none => rw [hGetG] at hCalleeWf; nomatch hCalleeWf
        | some calleeFun =>
          rw [hGetG] at hCalleeWf; dsimp only at hCalleeWf
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCalleeWf
          rcases hCalleeWf with ⟨⟨hNoLinG, _⟩, hEntryMatch⟩
          cases hEntryG : calleeFun.blocks.getNat calleeFun.entry with
          | none => rw [hEntryG] at hEntryMatch; nomatch hEntryMatch
          | some entryBlk =>
            rw [hEntryG] at hEntryMatch; dsimp only at hEntryMatch
            have hWfFunG := wf_getFun hProg hGetG
            simp only [wfFun, Bool.and_eq_true] at hWfFunG
            have hWfTypesG : wfTypes calleeFun.spec.types calleeFun.spec.linear = true :=
              hWfFunG.1.1.1.1
            have ⟨_, hTypedArgsG⟩ := callArgsCompatible_sound hWfTypes hWfTypesG hKS hEntryMatch
            have hFnTypedG : fnArgsTokTyped p gFid callArgs := by
              unfold fnArgsTokTyped
              rw [hGetG]; dsimp only
              rw [hEntryG]; dsimp only
              exact fun _ => hTypedArgsG
            have hCallArgsPool : ∀ a, listValAddr callArgs a → poolOf initPool (tr0 ++ pre) a := by
              intro a ha
              rcases (listValAddr_iff_listNth callArgs a).mp ha with ⟨i, vi, hgi, hai⟩
              exact valProv_in_pool hArgsPool (hProvArgs vi (listMem_of_listNth hgi)) a hai
            have hSub := ihFun gFid calleeFun callArgs (tr0 ++ pre) retVals tr1
              hGetG hDisjArgs hFnTypedG hCallArgsPool hRun
            have hAllRetNoTok : ∀ v ∈ retVals, valHasTokBool v = false := hSub.noLinRet hNoLinG
            rcases hSub.traceExt with ⟨ext2, hTr1Eq⟩
            refine
              { disj := hSub.disj
                traceExt := ⟨pre ++ ext2, by rw [hTr1Eq, List.append_assoc]⟩
                prov := fun a ha => by
                  have ⟨_, hNoA⟩ := listNoTok_disjoint hAllRetNoTok
                  exact False.elim (hNoA a ha)
                noLinRet := fun _ => hAllRetNoTok
                compatRet := fun cT cL cR _ _ hLen => valsListTokTyped_of_allNoTok hAllRetNoTok hLen }
      | Extern eid =>
        dsimp only at hCalleeWf hRun
        cases hGetE : p.externs.get eid with
        | none => rw [hGetE] at hCalleeWf; nomatch hCalleeWf
        | some sig =>
          rw [hGetE] at hCalleeWf hRun; dsimp only at hCalleeWf hRun
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCalleeWf
          rcases hCalleeWf with ⟨hNoTokSig, _⟩
          cases hAr : Nat.beq callArgs.length sig.arity with
          | false => rw [hAr] at hRun; nomatch hRun
          | true =>
            rw [hAr] at hRun; dsimp only at hRun
            injection hRun with hOutEq
            injection hOutEq with hAnsEq hTr1Eq
            subst hAnsEq; subst hTr1Eq
            have hKeepsE := hKeeps (tr0 ++ pre) eid sig callArgs hGetE
            simp only [hNoTokSig, Bool.false_eq_true, ↓reduceIte] at hKeepsE
            have ⟨hAnsDisj, hAnsNoAddr⟩ := listNoTok_disjoint hKeepsE
            refine
              { disj := hAnsDisj
                traceExt := ⟨pre ++ [_], List.append_assoc tr0 pre _⟩
                prov := fun a ha => False.elim (hAnsNoAddr a ha)
                noLinRet := fun _ => hKeepsE
                compatRet := fun _ _ _ _ _ hLen => valsListTokTyped_of_allNoTok hKeepsE hLen }
  | Return retOpnds =>
    rw [hTerm] at hWfT hRun
    dsimp only [wfTerm] at hWfT; dsimp only [runTermStep] at hRun
    cases hCons : wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots retOpnds with
    | none => rw [hCons] at hWfT; nomatch hWfT
    | some tup =>
      rw [hCons] at hWfT; rcases tup with ⟨retKinds, _, _⟩; dsimp only at hWfT
      rcases wfConsumeOpnds_sound (fun _ hw => valProv_of_noTok hw) hEnv hCons with
        ⟨rets0, hEvRets, hKSRets, hDisjRets, hProvRets, _, _⟩
      rw [hEvRets] at hRun; dsimp only at hRun
      injection hRun with hOutEq
      injection hOutEq with hRetsEq hTr1Eq
      subst rets0; subst hTr1Eq
      have hShapesFull := wfConsumeOpnds_shapes hCons
      refine
        { disj := hDisjRets
          traceExt := ⟨pre, rfl⟩
          prov := fun a ha => by
            rcases (listValAddr_iff_listNth retVals a).mp ha with ⟨i, vi, hgi, hai⟩
            exact hProvRets vi (listMem_of_listNth hgi) a hai
          noLinRet := fun hFnNoLin => by
            unfold fnHasLinearReturn at hFnNoLin
            have hBlkNoLin : blockHasLinearReturn fd.spec blk = false :=
              Tree.any_false_of_getNat (fun _ b0 => blockHasLinearReturn fd.spec b0) hFnNoLin hGetBlk
            unfold blockHasLinearReturn at hBlkNoLin
            rw [hTerm, hFinalEq] at hBlkNoLin; dsimp only at hBlkNoLin
            rw [← hNumParams] at hBlkNoLin
            have hEachOpndNoLin := listAny_false hBlkNoLin
            have hNthNoTok : ∀ i v, listNth retVals i = some v → valHasTokBool v = false := by
              intro i v hgv
              have hiLtV : i < retVals.length := listNth_lt_length hgv
              have hLenKV : retKinds.length = retVals.length := opndKindsSound_length hKSRets
              have hLenOK : retOpnds.length = retKinds.length := wfConsumeOpnds_length hCons
              rcases listNth_of_lt retKinds (k := i) (by omega) with ⟨ok, hgok⟩
              rcases listNth_of_lt retOpnds (k := i) (by omega) with ⟨o, hgo⟩
              have hOpNoLin := hEachOpndNoLin o (listMem_of_listNth hgo)
              have hKS_i : opndKindSound fd.spec.types fd.spec.linear ok v :=
                opndKindsSound_nth hKSRets hgok hgv
              have hSh_i := hShapesFull i o ok hgo hgok
              cases o with
              | Lit lv =>
                subst hSh_i; exact hKS_i.2
              | Param pk =>
                dsimp only at hOpNoLin
                rcases hSh_i with ⟨ty, sh, rfl, hGT, _⟩
                have hPkLt : pk < numParams + numRes := by
                  rcases evalOpnds_some_nth hEvRets hgo with ⟨_, hEvPk⟩
                  dsimp only [evalOpnd] at hEvPk
                  cases hB : natBlt pk numParams with
                  | false => rw [hB] at hEvPk; nomatch hEvPk
                  | true => have := natBlt_eq_true.mp hB; omega
                rcases hEnv.slotSound pk hPkLt with ⟨ty0, _, _, hGT0, _, _, hLinEq, _, _⟩
                rw [hGT] at hGT0; injection hGT0 with hEq; subst hEq
                have hSpecLinF : bitsTest fd.spec.linear ty = false := hLinEq.symm.trans hOpNoLin
                exact valTokTyped_nonLinear hSpecLinF hKS_i.2.2
              | Res rk =>
                dsimp only at hOpNoLin
                rcases hSh_i with ⟨ty, sh, rfl, hGT, _⟩
                have hRkLt : numParams + rk < numParams + numRes := by
                  rcases evalOpnds_some_nth hEvRets hgo with ⟨_, hEvRk⟩
                  dsimp only [evalOpnd] at hEvRk
                  cases hB : natBlt rk numRes with
                  | false => rw [hB] at hEvRk; nomatch hEvRk
                  | true => have := natBlt_eq_true.mp hB; omega
                rcases hEnv.slotSound (numParams + rk) hRkLt with ⟨ty0, _, _, hGT0, _, _, hLinEq, _, _⟩
                rw [hGT] at hGT0; injection hGT0 with hEq; subst hEq
                have hSpecLinF : bitsTest fd.spec.linear ty = false := hLinEq.symm.trans hOpNoLin
                exact valTokTyped_nonLinear hSpecLinF hKS_i.2.2
            intro v hMemV
            rcases listNth_of_listMem hMemV with ⟨i, hi⟩
            exact hNthNoTok i v hi
          compatRet := fun callerTypes callerLin callerResTys hWfCaller hCalleeCompat _ => by
            unfold calleeReturnsCompatible at hCalleeCompat
            have hBlkCompat := Tree.all_of_getNat
              (p := fun _ b0 =>
                match b0.term with
                | .Return retOpnds =>
                  match blockFinalSlotTys fd.spec b0 with
                  | none => false
                  | some (total, sEnv, _) =>
                    checkReturnOpndsCompat b0.params.length total sEnv fd.spec callerTypes callerLin retOpnds callerResTys
                | .TailCall _ _ => allCanAcceptNonLinear callerTypes callerLin callerResTys
                | _ => true)
              hCalleeCompat hGetBlk
            rw [hTerm, hFinalEq] at hBlkCompat; dsimp only at hBlkCompat
            rw [← hNumParams] at hBlkCompat
            apply checkReturnOpndsCompat_sound hWfTypes hWfCaller hEnv hEvRets hKSRets _ hBlkCompat
            intro i o ok hgo hgok
            have hS := hShapesFull i o ok hgo hgok
            cases o with
            | Lit _ => exact hS
            | Param _ => rcases hS with ⟨ty, sh, h1, h2, _⟩; exact ⟨ty, sh, h1, h2⟩
            | Res _ => rcases hS with ⟨ty, sh, h1, h2, _⟩; exact ⟨ty, sh, h1, h2⟩ }

private theorem wf_runInsts_ret_sound {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {initPool : Nat → Prop} {n : Nat}
    (hProg : wfProg p = true)
    (hKeeps : Wo.keeps p.externs initPool)
    (ihFun : ∀ (g : FunId) (gFun : Fun (CoreD Wo X)) (gArgs : List Val) (gTr0 : CoreTrace)
               (gRets : List Val) (gTr1 : CoreTrace),
               p.funs.get g = some gFun →
               valsDisjoint gArgs →
               fnArgsTokTyped p g gArgs →
               (∀ a, listValAddr gArgs a → poolOf initPool gTr0 a) →
               runCore p n (.fun_ g gArgs gTr0) = some (.Ret gRets gTr1) →
               RetSound p initPool gFun gArgs gTr0 gRets gTr1)
    (ihBlk : ∀ (b' : Nat) (fd' : Fun (CoreD Wo X)) (f' : FunId) (fnArgs' : List Val)
               (tr0' pre' : CoreTrace) (ps' : List Val) (blk' : Block (CoreD Wo X))
               (rets' : List Val) (tr1' : CoreTrace),
               p.funs.get f' = some fd' →
               fd'.blocks.getNat b' = some blk' →
               valsDisjoint ps' →
               valsListTokTyped fd'.spec.types fd'.spec.linear ps' blk'.params →
               (∀ a, listValAddr fnArgs' a → poolOf initPool tr0' a) →
               (∀ v ∈ ps', valProv initPool fnArgs' tr0' (tr0' ++ pre') v) →
               runCore p n (.block f' b' ps' (tr0' ++ pre')) = some (.Ret rets' tr1') →
               RetSound p initPool fd' fnArgs' tr0' rets' tr1')
    {f : FunId} {fd : Fun (CoreD Wo X)} (hGetF : p.funs.get f = some fd)
    (hWfTypes : wfTypes fd.spec.types fd.spec.linear = true)
    {sitesMap : Radix Nat} {b : Nat} {blk : Block (CoreD Wo X)}
    (hGetBlk : fd.blocks.getNat b = some blk)
    {fnArgs : List Val} {tr0 : CoreTrace}
    (hArgsPool : ∀ a, listValAddr fnArgs a → poolOf initPool tr0 a)
    {numParams slotDepth : Nat} (hNumParams : numParams = blk.params.length) :
    ∀ (rem : List (Inst (CoreD Wo X) × List TyIx))
      {atIdx numRes : Nat} {slotTys : Radix TyIx} {isLin liveLin deadSlots : Nat}
      {env : Radix Val} {pre : CoreTrace} {retVals : List Val} {tr1 : CoreTrace},
      numParams + numRes + countBlockRes rem ≤ 16 ^ slotDepth →
      blockFinalSlotTys fd.spec blk =
        blockFinalSlotTysAux fd.spec.types fd.spec.linear slotDepth (numParams + numRes) slotTys isLin rem →
      EnvInv fd.spec slotDepth (numParams + numRes) slotTys isLin deadSlots env
        (valProv initPool fnArgs tr0 (tr0 ++ pre)) (fun _ => False) →
      wfInsts p f fd sitesMap b blk.term slotDepth numParams
        atIdx numRes slotTys isLin liveLin deadSlots rem = true →
      runInstsStep p (runCore p n) f fd b blk atIdx numParams numRes slotDepth env rem (tr0 ++ pre) =
        some (.Ret retVals tr1) →
      RetSound p initPool fd fnArgs tr0 retVals tr1 := by
  intro rem
  induction rem with
  | nil =>
    intro atIdx numRes slotTys isLin liveLin deadSlots env pre retVals tr1
          _ hFinalEq hEnv hWfI hRunI
    exact wf_runTerm_ret_sound hProg hKeeps ihFun ihBlk hGetF hWfTypes hGetBlk hArgsPool
      hNumParams hFinalEq hEnv hWfI hRunI
  | cons head rest ih =>
    rcases head with ⟨inst, resTys⟩
    intro atIdx numRes slotTys isLin liveLin deadSlots env pre retVals tr1
          hDepthFit hFinalEq hEnv hWfI hRunI
    have hCallDirectCont :
        ∀ {gFid : FunId} {argKinds : List OpndKind} {argVals : List Val}
          {live1 dead1 : Nat} {resVals : List Val} {s' : CoreTrace},
          wfDirectCall p fd.spec gFid argKinds resTys = true →
          opndKindsSound fd.spec.types fd.spec.linear argKinds argVals →
          valsDisjoint argVals →
          (∀ v ∈ argVals, valProv initPool fnArgs tr0 (tr0 ++ pre) v) →
          EnvInv fd.spec slotDepth (numParams + numRes) slotTys isLin dead1 env
            (valProv initPool fnArgs tr0 (tr0 ++ pre)) (listValAddr argVals) →
          (match wfBindResults fd.spec.types fd.spec.linear slotDepth (numParams + numRes) resTys slotTys isLin live1 with
           | none => false
           | some (_, slotTys', isLin', live2) =>
             wfInsts p f fd sitesMap b blk.term slotDepth numParams
               (atIdx + 1) (numRes + resTys.length) slotTys' isLin' live2 dead1 rest) = true →
          runCore p n (.fun_ gFid argVals (tr0 ++ pre)) = some (.Ret resVals s') →
          resVals.length = resTys.length →
          runInstsStep p (runCore p n) f fd b blk (atIdx + 1) numParams
            (numRes + resVals.length) slotDepth
            (bindResults slotDepth (numParams + numRes) resVals env) rest s' =
            some (.Ret retVals tr1) →
          RetSound p initPool fd fnArgs tr0 retVals tr1 := by
      intro gFid argKinds argVals live1 dead1 resVals s'
            hWfDC hKS hDisjA hProvA hEnv1 hWfBindCont hSubOut hLenEq hRunCall
      unfold wfDirectCall at hWfDC
      cases hGetG : p.funs.get gFid with
      | none => rw [hGetG] at hWfDC; nomatch hWfDC
      | some calleeFun =>
        rw [hGetG] at hWfDC; unfold wfDirectCallFun at hWfDC; dsimp only at hWfDC
        simp only [Bool.and_eq_true] at hWfDC
        rcases hWfDC with ⟨_, hEntryMatch⟩
        cases hEntryG : calleeFun.blocks.getNat calleeFun.entry with
        | none => rw [hEntryG] at hEntryMatch; nomatch hEntryMatch
        | some entryBlk =>
          rw [hEntryG] at hEntryMatch; dsimp only at hEntryMatch
          simp only [Bool.and_eq_true] at hEntryMatch
          rcases hEntryMatch with ⟨hArgsCompat, hRetsCompat⟩
          have hWfFunG := wf_getFun hProg hGetG
          simp only [wfFun, Bool.and_eq_true] at hWfFunG
          have hWfTypesG : wfTypes calleeFun.spec.types calleeFun.spec.linear = true := hWfFunG.1.1.1.1
          have ⟨_, hTypedArgsG⟩ := callArgsCompatible_sound hWfTypes hWfTypesG hKS hArgsCompat
          have hFnTypedG : fnArgsTokTyped p gFid argVals := by
            unfold fnArgsTokTyped
            rw [hGetG]; dsimp only
            rw [hEntryG]; dsimp only
            exact fun _ => hTypedArgsG
          have hArgsPoolG : ∀ a, listValAddr argVals a → poolOf initPool (tr0 ++ pre) a := by
            intro a ha
            rcases (listValAddr_iff_listNth argVals a).mp ha with ⟨i, vi, hgi, hai⟩
            exact valProv_in_pool hArgsPool (hProvA vi (listMem_of_listNth hgi)) a hai
          have hSub := ihFun gFid calleeFun argVals (tr0 ++ pre) resVals s'
            hGetG hDisjA hFnTypedG hArgsPoolG hSubOut
          rcases hSub.traceExt with ⟨extG, hs'Eq⟩
          rw [hs'Eq, List.append_assoc] at hRunCall
          have hResTyped : valsListTokTyped fd.spec.types fd.spec.linear resVals resTys :=
            hSub.compatRet fd.spec.types fd.spec.linear resTys hWfTypes hRetsCompat hLenEq
          have hResProv : ∀ v ∈ resVals, valProv initPool fnArgs tr0 (tr0 ++ (pre ++ extG)) v := by
            intro v hvMem a hva
            have hInList : listValAddr resVals a := listValAddr_of_mem hvMem hva
            rcases hSub.prov a hInList with hInArgs | ⟨hInS', hNotMid⟩
            · rcases (listValAddr_iff_listNth argVals a).mp hInArgs with ⟨i, vi, hgi, hai⟩
              have hP := valProv_mono_trace extG (hProvA vi (listMem_of_listNth hgi)) a hai
              rw [List.append_assoc] at hP
              exact hP
            · rw [hs'Eq, List.append_assoc] at hInS'
              exact Or.inr ⟨hInS', fun hIn0 => hNotMid (poolOf_append_left hIn0)⟩
          have hEnvForBind :
              EnvInv fd.spec slotDepth (numParams + numRes) slotTys isLin dead1 env
                (valProv initPool fnArgs tr0 (tr0 ++ (pre ++ extG))) (listValAddr resVals) := by
            refine
              { bdTys := hEnv1.bdTys
                bdEnv := hEnv1.bdEnv
                linAbove := hEnv1.linAbove
                deadAbove := hEnv1.deadAbove
                slotSound := fun s hs => by
                  rcases hEnv1.slotSound s hs with ⟨ty, sh, sv, g1, g2, g3, g4, g5, hAct⟩
                  refine ⟨ty, sh, sv, g1, g2, g3, g4, g5, fun hd => ?_⟩
                  rcases hAct hd with ⟨ht, hdj, hp, hNotArg⟩
                  refine ⟨ht, hdj, ?_, fun a hsva hInRes => ?_⟩
                  · rw [← List.append_assoc]; exact valProv_mono_trace extG hp
                  · rcases hSub.prov a hInRes with hInArg | ⟨_, hNotMid⟩
                    · exact hNotArg a hsva hInArg
                    · exact hNotMid (valProv_in_pool hArgsPool hp a hsva)
                pairDisj := hEnv1.pairDisj }
          cases hBind : wfBindResults fd.spec.types fd.spec.linear slotDepth
                          (numParams + numRes) resTys slotTys isLin live1 with
          | none => rw [hBind] at hWfBindCont; nomatch hWfBindCont
          | some bTup =>
            rw [hBind] at hWfBindCont; rcases bTup with ⟨finalS, slotTys', isLin', live2⟩; dsimp only at hWfBindCont
            have hDepthFit' : numParams + numRes + (resTys.length + countBlockRes rest) ≤ 16 ^ slotDepth := hDepthFit
            have hFitBind : (numParams + numRes) + resVals.length ≤ 16 ^ slotDepth := by omega
            have ⟨hFinalSEq, hEnvNext⟩ :=
              wfBindResults_sound (Wo := Wo) (X := X) hWfTypes hFitBind
                hResTyped hSub.disj hResProv hEnvForBind hBind
            have hFinalEqNext :
                blockFinalSlotTys fd.spec blk =
                  blockFinalSlotTysAux fd.spec.types fd.spec.linear slotDepth
                    (numParams + (numRes + resVals.length)) slotTys' isLin' rest := by
              rw [hFinalEq, blockFinalSlotTysAux_step hBind, hFinalSEq, Nat.add_assoc]
            have hDepthNext : numParams + (numRes + resVals.length) + countBlockRes rest ≤ 16 ^ slotDepth := by
              omega
            rw [← hLenEq] at hWfBindCont
            rw [Nat.add_assoc] at hEnvNext
            exact ih hDepthNext hFinalEqNext hEnvNext hWfBindCont hRunCall
    cases inst with
    | Op tagged argOpnds =>
      dsimp only [wfInsts] at hWfI; dsimp only [runInstsStep] at hRunI
      simp only [Bool.and_eq_true] at hWfI
      rcases hWfI with ⟨_, hConsMatch⟩
      cases hCons : wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin
                      (match tagged.op with | .SetField _ | .Update | .UpdateU _ => true | _ => false)
                      liveLin deadSlots argOpnds with
      | none => rw [hCons] at hConsMatch; nomatch hConsMatch
      | some tup =>
        rw [hCons] at hConsMatch; rcases tup with ⟨argKinds, live1, dead1⟩; dsimp only at hConsMatch
        simp only [Bool.and_eq_true] at hConsMatch
        rcases hConsMatch with ⟨hWfOp, hBindCont⟩
        rcases wfConsumeOpnds_sound (fun _ hw => valProv_of_noTok hw) hEnv hCons with
          ⟨argVals, hEvArgs, hKS, hDisjArgs, hProvArgs, _, hEnv1⟩
        rw [hEvArgs] at hRunI; dsimp only at hRunI
        cases hStep : coreStepOp X tagged argVals (tr0 ++ pre) with
        | Trap _ =>
          rw [hStep] at hRunI; dsimp only at hRunI
          cases hFS : findSite fd.sites { blk := b, «at» := atIdx } <;> rw [hFS] at hRunI <;> nomatch hRunI
        | Exhausted => rw [hStep] at hRunI; nomatch hRunI
        | Stuck => rw [hStep] at hRunI; nomatch hRunI
        | Next resVals s' =>
          rw [hStep] at hRunI; dsimp only at hRunI
          cases hLenB : Nat.beq resVals.length resTys.length with
          | false => rw [hLenB] at hRunI; nomatch hRunI
          | true =>
            rw [hLenB] at hRunI; dsimp only at hRunI
            have hLenEq : resVals.length = resTys.length := Nat.eq_of_beq_eq_true hLenB
            have ⟨hs'Eq, hResDisj, hResSub, hResTypedFn⟩ :=
              coreStepOp_preserves hWfTypes hWfOp hKS hDisjArgs hStep
            subst hs'Eq
            have hRunI' := hRunI
            have hResTyped := hResTypedFn hLenEq
            have hResProv : ∀ v ∈ resVals, valProv initPool fnArgs tr0 (tr0 ++ pre) v := by
              intro v hvMem a hva
              have hInRes : listValAddr resVals a := listValAddr_of_mem hvMem hva
              rcases (listValAddr_iff_listNth argVals a).mp (hResSub a hInRes) with ⟨i, vi, hgi, hai⟩
              exact hProvArgs vi (listMem_of_listNth hgi) a hai
            have hEnvForBind :
                EnvInv fd.spec slotDepth (numParams + numRes) slotTys isLin dead1 env
                  (valProv initPool fnArgs tr0 (tr0 ++ pre)) (listValAddr resVals) :=
              hEnv1.mapReserved (fun a hInRes => Or.inr (hResSub a hInRes))
            cases hBind : wfBindResults fd.spec.types fd.spec.linear slotDepth
                            (numParams + numRes) resTys slotTys isLin live1 with
            | none => rw [hBind] at hBindCont; nomatch hBindCont
            | some bTup =>
              rw [hBind] at hBindCont; rcases bTup with ⟨finalS, slotTys', isLin', live2⟩; dsimp only at hBindCont
              have hDepthFit' : numParams + numRes + (resTys.length + countBlockRes rest) ≤ 16 ^ slotDepth := hDepthFit
              have hFitBind : (numParams + numRes) + resVals.length ≤ 16 ^ slotDepth := by omega
              have ⟨hFinalSEq, hEnvNext⟩ :=
                wfBindResults_sound (Wo := Wo) (X := X) hWfTypes hFitBind
                  hResTyped hResDisj hResProv hEnvForBind hBind
              have hFinalEqNext :
                  blockFinalSlotTys fd.spec blk =
                    blockFinalSlotTysAux fd.spec.types fd.spec.linear slotDepth
                      (numParams + (numRes + resVals.length)) slotTys' isLin' rest := by
                rw [hFinalEq, blockFinalSlotTysAux_step hBind, hFinalSEq, Nat.add_assoc]
              have hDepthNext : numParams + (numRes + resVals.length) + countBlockRes rest ≤ 16 ^ slotDepth := by
                omega
              rw [← hLenEq] at hBindCont
              rw [Nat.add_assoc] at hEnvNext
              exact ih hDepthNext hFinalEqNext hEnvNext hBindCont hRunI'
    | Call callee argOpnds =>
      dsimp only [wfInsts] at hWfI; dsimp only [runInstsStep] at hRunI
      simp only [Bool.and_eq_true] at hWfI
      rcases hWfI with ⟨_, hConsMatch⟩
      cases hCons : wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots argOpnds with
      | none => rw [hCons] at hConsMatch; nomatch hConsMatch
      | some tup =>
        rw [hCons] at hConsMatch; rcases tup with ⟨argKinds, live1, dead1⟩; dsimp only at hConsMatch
        simp only [Bool.and_eq_true] at hConsMatch
        rcases hConsMatch with ⟨hCallOk, hBindCont⟩
        rcases wfConsumeOpnds_sound (fun _ hw => valProv_of_noTok hw) hEnv hCons with
          ⟨argVals, hEvArgs, hKS, hDisjArgs, hProvArgs, _, hEnv1⟩
        rw [hEvArgs] at hRunI; dsimp only at hRunI
        cases callee with
        | Direct gFid =>
          dsimp only at hCallOk hRunI
          cases hSubOut : runCore p n (.fun_ gFid argVals (tr0 ++ pre)) with
          | none => rw [hSubOut] at hRunI; nomatch hRunI
          | some outG =>
            rw [hSubOut] at hRunI
            cases outG with
            | Trapped _ => nomatch hRunI
            | Exhausted => nomatch hRunI
            | Stuck => nomatch hRunI
            | Ret resVals s' =>
              dsimp only at hRunI
              cases hLenB : Nat.beq resVals.length resTys.length with
              | false => rw [hLenB] at hRunI; nomatch hRunI
              | true =>
                rw [hLenB] at hRunI; dsimp only at hRunI
                exact hCallDirectCont hCallOk hKS hDisjArgs hProvArgs
                  (hEnv1.mapReserved (fun _ h => Or.inr h)) hBindCont hSubOut
                  (Nat.eq_of_beq_eq_true hLenB) hRunI
        | Extern eid =>
          dsimp only at hCallOk hRunI
          cases hGetE : p.externs.get eid with
          | none => rw [hGetE] at hCallOk; nomatch hCallOk
          | some sig =>
            rw [hGetE] at hCallOk hRunI; dsimp only at hCallOk hRunI
            simp only [Bool.and_eq_true] at hCallOk
            rcases hCallOk with ⟨_, hSigTysOk⟩
            cases hAr : Nat.beq argVals.length sig.arity with
            | false => rw [hAr] at hRunI; nomatch hRunI
            | true =>
              rw [hAr] at hRunI; dsimp only at hRunI
              let ans : List Val := Wo.answer (tr0 ++ pre) eid argVals
              let ev : TraceEvent := { ext := eid, args := Vals.ofList argVals, answer := Vals.ofList ans }
              cases hLenB : Nat.beq ans.length resTys.length with
              | false => rw [hLenB] at hRunI; nomatch hRunI
              | true =>
                rw [hLenB] at hRunI; dsimp only at hRunI
                have hLenEq : ans.length = resTys.length := Nat.eq_of_beq_eq_true hLenB
                have hKeepsE := hKeeps (tr0 ++ pre) eid sig argVals hGetE
                have hWfSig := wf_getExtern hProg hGetE
                unfold wfExternSig at hWfSig
                have hAnsFacts :
                    valsDisjoint ans ∧
                    valsListTokTyped fd.spec.types fd.spec.linear ans resTys ∧
                    (∀ a, listValAddr ans a → ¬ poolOf initPool (tr0 ++ pre) a) := by
                  cases hRT : sig.returnsToken with
                  | false =>
                    simp only [hRT, Bool.false_eq_true, ↓reduceIte] at hKeepsE
                    have ⟨hD, hNoA⟩ := listNoTok_disjoint hKeepsE
                    exact ⟨hD, valsListTokTyped_of_allNoTok hKeepsE hLenEq,
                           fun a ha => False.elim (hNoA a ha)⟩
                  | true =>
                    simp only [hRT, ↓reduceIte] at hWfSig hSigTysOk hKeepsE
                    rcases hKeepsE hWfSig with ⟨hD, _, hFresh⟩
                    exact ⟨hD, externTokTyped_of_all hSigTysOk hLenEq, hFresh⟩
                rcases hAnsFacts with ⟨hAnsDisj, hAnsTyped, hAnsFresh⟩
                have hAnsProv : ∀ v ∈ ans, valProv initPool fnArgs tr0 (tr0 ++ (pre ++ [ev])) v := by
                  intro v hvMem a hva
                  have hInAns : listValAddr ans a := listValAddr_of_mem hvMem hva
                  have hInNewPool : poolOf initPool ((tr0 ++ pre) ++ [ev]) a :=
                    poolOf_single_ans hInAns
                  rw [List.append_assoc] at hInNewPool
                  exact Or.inr ⟨hInNewPool, fun hIn0 => hAnsFresh a hInAns (poolOf_append_left hIn0)⟩
                have hEnvForBind :
                    EnvInv fd.spec slotDepth (numParams + numRes) slotTys isLin dead1 env
                      (valProv initPool fnArgs tr0 (tr0 ++ (pre ++ [ev]))) (listValAddr ans) := by
                  refine
                    { bdTys := hEnv1.bdTys
                      bdEnv := hEnv1.bdEnv
                      linAbove := hEnv1.linAbove
                      deadAbove := hEnv1.deadAbove
                      slotSound := fun s hs => by
                        rcases hEnv1.slotSound s hs with ⟨ty, sh, sv, g1, g2, g3, g4, g5, hAct⟩
                        refine ⟨ty, sh, sv, g1, g2, g3, g4, g5, fun hd => ?_⟩
                        rcases hAct hd with ⟨ht, hdj, hp, _⟩
                        refine ⟨ht, hdj, ?_, fun a hsva hInAns => ?_⟩
                        · rw [← List.append_assoc]; exact valProv_mono_trace [ev] hp
                        · exact hAnsFresh a hInAns (valProv_in_pool hArgsPool hp a hsva)
                      pairDisj := hEnv1.pairDisj }
                cases hBind : wfBindResults fd.spec.types fd.spec.linear slotDepth
                                (numParams + numRes) resTys slotTys isLin live1 with
                | none => rw [hBind] at hBindCont; nomatch hBindCont
                | some bTup =>
                  rw [hBind] at hBindCont; rcases bTup with ⟨finalS, slotTys', isLin', live2⟩; dsimp only at hBindCont
                  have hDepthFit' : numParams + numRes + (resTys.length + countBlockRes rest) ≤ 16 ^ slotDepth := hDepthFit
                  have hFitBind : (numParams + numRes) + ans.length ≤ 16 ^ slotDepth := by omega
                  have ⟨hFinalSEq, hEnvNext⟩ :=
                    wfBindResults_sound (Wo := Wo) (X := X) hWfTypes hFitBind
                      hAnsTyped hAnsDisj hAnsProv hEnvForBind hBind
                  have hFinalEqNext :
                      blockFinalSlotTys fd.spec blk =
                        blockFinalSlotTysAux fd.spec.types fd.spec.linear slotDepth
                          (numParams + (numRes + ans.length)) slotTys' isLin' rest := by
                    rw [hFinalEq, blockFinalSlotTysAux_step hBind, hFinalSEq, Nat.add_assoc]
                  have hDepthNext : numParams + (numRes + ans.length) + countBlockRes rest ≤ 16 ^ slotDepth := by
                    omega
                  rw [← hLenEq] at hBindCont
                  rw [Nat.add_assoc] at hEnvNext
                  have hRunI' :
                      runInstsStep p (runCore p n) f fd b blk (atIdx + 1) numParams
                        (numRes + ans.length) slotDepth
                        (bindResults slotDepth (numParams + numRes) ans env) rest
                        (tr0 ++ (pre ++ [ev])) =
                        some (.Ret retVals tr1) := by
                    rw [← List.append_assoc]; exact hRunI
                  exact ih hDepthNext hFinalEqNext hEnvNext hBindCont hRunI'
    | CallInd fnOpnd argOpnds =>
      dsimp only [wfInsts] at hWfI; dsimp only [runInstsStep] at hRunI
      simp only [Bool.and_eq_true] at hWfI
      rcases hWfI with ⟨_, hFnConsMatch⟩
      cases hConsFn : wfConsumeOpnd p fd.spec.types numParams numRes slotTys isLin false liveLin deadSlots fnOpnd with
      | none => rw [hConsFn] at hFnConsMatch; nomatch hFnConsMatch
      | some fTup =>
        rw [hConsFn] at hFnConsMatch; rcases fTup with ⟨fnKind, live0, dead0⟩; dsimp only at hFnConsMatch
        simp only [Bool.and_eq_true] at hFnConsMatch
        rcases hFnConsMatch with ⟨_, hArgsConsMatch⟩
        cases hConsArgs : wfConsumeOpnds p fd.spec.types numParams numRes slotTys isLin false live0 dead0 argOpnds with
        | none => rw [hConsArgs] at hArgsConsMatch; nomatch hArgsConsMatch
        | some aTup =>
          rw [hConsArgs] at hArgsConsMatch; rcases aTup with ⟨argKinds, live1, dead1⟩; dsimp only at hArgsConsMatch
          simp only [Bool.and_eq_true] at hArgsConsMatch
          rcases hArgsConsMatch with ⟨hAllTargets, hBindCont⟩
          rcases wfConsumeOpnd_sound (fun _ hw => valProv_of_noTok hw) hEnv hConsFn with
            ⟨fnVal, hEvFn, _, _, _, _, hEnv0⟩
          rcases wfConsumeOpnds_sound (fun _ hw => valProv_of_noTok hw) hEnv0 hConsArgs with
            ⟨argVals, hEvArgs, hKS, hDisjArgs, hProvArgs, _, hEnv1⟩
          rw [hEvFn, hEvArgs] at hRunI; dsimp only at hRunI
          cases fnVal with
          | Fn gFid =>
            dsimp only at hRunI
            have hTargetWf :
                (∃ resVals s', runCore p n (.fun_ gFid argVals (tr0 ++ pre)) = some (.Ret resVals s')) →
                wfDirectCall p fd.spec gFid argKinds resTys = true := by
              rintro ⟨resVals, s', hRetN⟩
              cases n with
              | zero => nomatch hRetN
              | succ n' =>
                simp only [runCore_succ, runStep] at hRetN
                cases hGetG : p.funs.get gFid with
                | none => rw [hGetG] at hRetN; nomatch hRetN
                | some gFun =>
                  rw [hGetG] at hRetN; dsimp only at hRetN
                  cases hAr : Nat.beq argVals.length gFun.arity with
                  | false => rw [hAr] at hRetN; nomatch hRetN
                  | true =>
                    have hEntryAll :=
                      Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hAllTargets hGetG
                    have hLenKV : argKinds.length = argVals.length := opndKindsSound_length hKS
                    have hArEq : gFun.arity = argKinds.length := by
                      have h1 : argVals.length = gFun.arity := Nat.eq_of_beq_eq_true hAr
                      omega
                    have hArB : Nat.beq gFun.arity argKinds.length = true := by
                      rw [hArEq]; exact Nat.beq_refl _
                    rw [hArB] at hEntryAll; simp only [↓reduceIte] at hEntryAll
                    unfold wfDirectCall; rw [hGetG]; exact hEntryAll
            cases hSubOut : runCore p n (.fun_ gFid argVals (tr0 ++ pre)) with
            | none => rw [hSubOut] at hRunI; nomatch hRunI
            | some outG =>
              rw [hSubOut] at hRunI
              cases outG with
              | Trapped _ => nomatch hRunI
              | Exhausted => nomatch hRunI
              | Stuck => nomatch hRunI
              | Ret resVals s' =>
                dsimp only at hRunI
                cases hLenB : Nat.beq resVals.length resTys.length with
                | false => rw [hLenB] at hRunI; nomatch hRunI
                | true =>
                  rw [hLenB] at hRunI; dsimp only at hRunI
                  exact hCallDirectCont (hTargetWf ⟨resVals, s', hSubOut⟩) hKS hDisjArgs hProvArgs
                    (hEnv1.mapReserved (fun _ h => Or.inr h)) hBindCont hSubOut
                    (Nat.eq_of_beq_eq_true hLenB) hRunI
          | _ => nomatch hRunI

private theorem wf_enterBlock_ret_sound {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {initPool : Nat → Prop} {n : Nat}
    (hProg : wfProg p = true)
    (hKeeps : Wo.keeps p.externs initPool)
    (ihFun : ∀ (g : FunId) (gFun : Fun (CoreD Wo X)) (gArgs : List Val) (gTr0 : CoreTrace)
               (gRets : List Val) (gTr1 : CoreTrace),
               p.funs.get g = some gFun →
               valsDisjoint gArgs →
               fnArgsTokTyped p g gArgs →
               (∀ a, listValAddr gArgs a → poolOf initPool gTr0 a) →
               runCore p n (.fun_ g gArgs gTr0) = some (.Ret gRets gTr1) →
               RetSound p initPool gFun gArgs gTr0 gRets gTr1)
    (ihBlk : ∀ (b' : Nat) (fd' : Fun (CoreD Wo X)) (f' : FunId) (fnArgs' : List Val)
               (tr0' pre' : CoreTrace) (ps' : List Val) (blk' : Block (CoreD Wo X))
               (rets' : List Val) (tr1' : CoreTrace),
               p.funs.get f' = some fd' →
               fd'.blocks.getNat b' = some blk' →
               valsDisjoint ps' →
               valsListTokTyped fd'.spec.types fd'.spec.linear ps' blk'.params →
               (∀ a, listValAddr fnArgs' a → poolOf initPool tr0' a) →
               (∀ v ∈ ps', valProv initPool fnArgs' tr0' (tr0' ++ pre') v) →
               runCore p n (.block f' b' ps' (tr0' ++ pre')) = some (.Ret rets' tr1') →
               RetSound p initPool fd' fnArgs' tr0' rets' tr1')
    {f : FunId} {fd : Fun (CoreD Wo X)} (hGetF : p.funs.get f = some fd)
    {b : Nat} {blk : Block (CoreD Wo X)} (hGetBlk : fd.blocks.getNat b = some blk)
    {fnArgs : List Val} {tr0 pre : CoreTrace} {ps : List Val}
    (hDisjPs : valsDisjoint ps)
    (hTypedPs : valsListTokTyped fd.spec.types fd.spec.linear ps blk.params)
    (hArgsPool : ∀ a, listValAddr fnArgs a → poolOf initPool tr0 a)
    (hProvPs : ∀ v ∈ ps, valProv initPool fnArgs tr0 (tr0 ++ pre) v)
    {retVals : List Val} {tr1 : CoreTrace}
    (hRun : enterBlockStep p (runCore p n) f fd b ps (tr0 ++ pre) = some (.Ret retVals tr1)) :
    RetSound p initPool fd fnArgs tr0 retVals tr1 := by
  have hWfF := wf_getFun hProg hGetF
  unfold wfFun at hWfF
  simp only [Bool.and_eq_true] at hWfF
  rcases hWfF with ⟨⟨⟨⟨hWfTypes, _⟩, _⟩, _⟩, hBlocksWf⟩
  let sitesMap := fd.spec.sitesMap
  have hWfB : wfBlock p f fd sitesMap b blk = true :=
    Tree.all_of_getNat (p := fun bId b0 => wfBlock p f fd sitesMap bId b0) hBlocksWf hGetBlk
  unfold enterBlockStep at hRun
  rw [hGetBlk] at hRun; dsimp only at hRun
  cases hLenB : Nat.beq ps.length blk.params.length with
  | false => rw [hLenB] at hRun; nomatch hRun
  | true =>
    rw [hLenB] at hRun; dsimp only at hRun
    have hLenEq : ps.length = blk.params.length := Nat.eq_of_beq_eq_true hLenB
    unfold wfBlock at hWfB; dsimp only at hWfB
    let totalSlots := blk.params.length + countBlockRes blk.body
    let slotDepth := Radix.depthFor totalSlots
    rw [hLenEq] at hRun
    cases hBind0 : wfBindResults fd.spec.types fd.spec.linear slotDepth 0 blk.params .empty 0 0 with
    | none => rw [hBind0] at hWfB; nomatch hWfB
    | some bTup0 =>
      rw [hBind0] at hWfB; rcases bTup0 with ⟨final0, slotTys0, isLin0, liveLin0⟩; dsimp only at hWfB
      have hEnvEmpty :
          EnvInv fd.spec slotDepth 0 .empty 0 0 .empty
            (valProv initPool fnArgs tr0 (tr0 ++ pre)) (listValAddr ps) :=
        { bdTys := Radix.boundedDepth_empty slotDepth
          bdEnv := Radix.boundedDepth_empty slotDepth
          linAbove := fun s _ => bitsTest_empty s
          deadAbove := fun s _ => bitsTest_empty s
          slotSound := fun _ h => absurd h (Nat.not_lt_zero _)
          pairDisj := fun _ _ _ _ h => absurd h (Nat.not_lt_zero _) }
      have hFit0 : 0 + ps.length ≤ 16 ^ slotDepth := by
        have := Radix.le_pow_depthFor totalSlots
        dsimp only [totalSlots, slotDepth] at this ⊢; omega
      have ⟨_, hEnv0⟩ :=
        wfBindResults_sound (Wo := Wo) (X := X) hWfTypes hFit0
          hTypedPs hDisjPs hProvPs hEnvEmpty hBind0
      rw [Nat.zero_add, hLenEq] at hEnv0
      have hBindEqOfList :
          @bindResults (CoreD Wo X) slotDepth 0 ps .empty = Radix.ofListDepth slotDepth ps :=
        bindResults_eq_ofListDepthAux (D := CoreD Wo X) slotDepth 0 ps .empty
      rw [hBindEqOfList] at hEnv0
      have hFinal0 :
          blockFinalSlotTys fd.spec blk =
            blockFinalSlotTysAux fd.spec.types fd.spec.linear slotDepth
              (blk.params.length + 0) slotTys0 isLin0 blk.body := by
        unfold blockFinalSlotTys; dsimp only
        rcases wfBindResults_live_irrel hBind0 0 with ⟨_, hB00⟩
        -- `hBind0` already had `liveLin = 0`!
        change (match wfBindResults fd.spec.types fd.spec.linear slotDepth 0 blk.params .empty 0 0 with
                | none => none
                | some (_, s0, i0, _) =>
                  blockFinalSlotTysAux fd.spec.types fd.spec.linear slotDepth blk.params.length s0 i0 blk.body) = _
        rw [hBind0, Nat.add_zero]
      have hDepthFit0 : blk.params.length + 0 + countBlockRes blk.body ≤ 16 ^ slotDepth := by
        have := Radix.le_pow_depthFor totalSlots
        dsimp only [totalSlots, slotDepth] at this ⊢; omega
      rw [← Nat.add_zero blk.params.length] at hEnv0
      rw [← hLenEq] at hEnv0 hFinal0 hDepthFit0
      have hWfB' :
          wfInsts p f fd sitesMap b blk.term slotDepth ps.length 0 0
            slotTys0 isLin0 liveLin0 0 blk.body = true := by
        dsimp only [slotDepth, totalSlots]
        simpa [hLenEq] using hWfB
      have hRun' :
          runInstsStep p (runCore p n) f fd b blk 0 ps.length 0 slotDepth
            (Radix.ofListDepth slotDepth ps) blk.body (tr0 ++ pre) =
            some (.Ret retVals tr1) := by
        dsimp only [slotDepth, totalSlots]
        simpa [hLenEq] using hRun
      exact wf_runInsts_ret_sound hProg hKeeps ihFun ihBlk hGetF hWfTypes hGetBlk
        hArgsPool hLenEq blk.body hDepthFit0 hFinal0 hEnv0 hWfB' hRun'

private theorem wf_runCore_ret_sound {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {initPool : Nat → Prop}
    (hProg : wfProg p = true) (hKeeps : Wo.keeps p.externs initPool) :
    ∀ (n : Nat),
      (∀ (g : FunId) (gFun : Fun (CoreD Wo X)) (gArgs : List Val) (gTr0 : CoreTrace)
         (gRets : List Val) (gTr1 : CoreTrace),
         p.funs.get g = some gFun →
         valsDisjoint gArgs →
         fnArgsTokTyped p g gArgs →
         (∀ a, listValAddr gArgs a → poolOf initPool gTr0 a) →
         runCore p n (.fun_ g gArgs gTr0) = some (.Ret gRets gTr1) →
         RetSound p initPool gFun gArgs gTr0 gRets gTr1) ∧
      (∀ (b' : Nat) (fd' : Fun (CoreD Wo X)) (f' : FunId) (fnArgs' : List Val)
         (tr0' pre' : CoreTrace) (ps' : List Val) (blk' : Block (CoreD Wo X))
         (rets' : List Val) (tr1' : CoreTrace),
         p.funs.get f' = some fd' →
         fd'.blocks.getNat b' = some blk' →
         valsDisjoint ps' →
         valsListTokTyped fd'.spec.types fd'.spec.linear ps' blk'.params →
         (∀ a, listValAddr fnArgs' a → poolOf initPool tr0' a) →
         (∀ v ∈ ps', valProv initPool fnArgs' tr0' (tr0' ++ pre') v) →
         runCore p n (.block f' b' ps' (tr0' ++ pre')) = some (.Ret rets' tr1') →
         RetSound p initPool fd' fnArgs' tr0' rets' tr1') := by
  intro n
  induction n with
  | zero =>
    exact ⟨(fun _ _ _ _ _ _ _ _ _ _ h => nomatch h),
           (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h)⟩
  | succ n ih =>
    rcases ih with ⟨ihFun, ihBlk⟩
    refine ⟨?_, ?_⟩
    · intro g gFun gArgs gTr0 gRets gTr1 hGetG hDisjG hFnTypedG hPoolG hRunG
      simp only [runCore_succ, runStep] at hRunG
      rw [hGetG] at hRunG; dsimp only at hRunG
      cases hAr : Nat.beq (@List.length (CoreD Wo X).Val gArgs) gFun.arity with
      | false => rw [hAr] at hRunG; nomatch hRunG
      | true =>
        rw [hAr] at hRunG; dsimp only at hRunG
        have hWfG := wf_getFun hProg hGetG
        unfold wfFun at hWfG; simp only [Bool.and_eq_true] at hWfG
        rcases hWfG with ⟨⟨⟨⟨_, hEntryOk⟩, _⟩, _⟩, _⟩
        cases hEntryG : gFun.blocks.getNat gFun.entry with
        | none => rw [hEntryG] at hEntryOk; nomatch hEntryOk
        | some entryBlk =>
          rw [hEntryG] at hEntryOk; dsimp only at hEntryOk
          have hParamsEq : entryBlk.params.length = gFun.arity := Nat.eq_of_beq_eq_true hEntryOk
          have hArgsEq : gArgs.length = entryBlk.params.length := by
            have h1 : gArgs.length = gFun.arity := Nat.eq_of_beq_eq_true hAr
            omega
          unfold fnArgsTokTyped at hFnTypedG
          rw [hGetG] at hFnTypedG; dsimp only at hFnTypedG
          rw [hEntryG] at hFnTypedG; dsimp only at hFnTypedG
          have hTypedEntry := hFnTypedG hArgsEq
          have hRunG' : enterBlockStep p (runCore p n) g gFun gFun.entry gArgs (gTr0 ++ []) =
              some (.Ret gRets gTr1) := by
            rw [List.append_nil]; exact hRunG
          have hProvG : ∀ v ∈ gArgs, valProv initPool gArgs gTr0 (gTr0 ++ []) v :=
            fun _ hvMem _ hva => Or.inl (listValAddr_of_mem hvMem hva)
          exact wf_enterBlock_ret_sound hProg hKeeps ihFun ihBlk hGetG hEntryG
            hDisjG hTypedEntry hPoolG hProvG hRunG'
    · intro b' fd' f' fnArgs' tr0' pre' ps' blk' rets' tr1'
            hGetF' hGetB' hDisj' hTyped' hPool' hProv' hRunB'
      simp only [runCore_succ, runStep] at hRunB'
      rw [hGetF'] at hRunB'; dsimp only at hRunB'
      exact wf_enterBlock_ret_sound hProg hKeeps ihFun ihBlk hGetF' hGetB'
        hDisj' hTyped' hPool' hProv' hRunB'

/-- Every returning run of a well-formed Core function under `Wo.keepsExt p.externs`
    returns pairwise-disjoint tokens (`valsDisjoint rets`). -/
theorem wf_tokens_disjoint_ret {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {f : FunId} {n : Nat}
    {args rets : List Val} {tr0 tr1 : CoreTrace}
    (hWf : wf p f = true)
    (hKeeps : Wo.keepsExt p.externs)
    (hTyped : fnArgsTokTyped p f args)
    (hDisj : valsDisjoint args)
    (hRun : run_fun p n f args tr0 = some (.Ret rets tr1)) :
    valsDisjoint rets := by
  simp only [wf, Bool.and_eq_true] at hWf
  rcases hWf with ⟨hProg, hSomeF⟩
  cases hGetF : p.funs.get f with
  | none => rw [hGetF] at hSomeF; nomatch hSomeF
  | some fd =>
    let initPool := listValAddr args
    have hArgsPool : ∀ a, listValAddr args a → poolOf initPool tr0 a :=
      fun _ ha => Or.inl ha
    exact ((wf_runCore_ret_sound hProg (hKeeps initPool) n).1
      f fd args tr0 rets tr1 hGetF hDisj hTyped hArgsPool hRun).disj

/-! ## 11b. Reachable Program Configurations & Live-Set Token Disjointness (`wf_tokens_disjoint`) -/

/-- Mark `slot` as consumed at runtime when its value carries a token (`valHasTokBool v`)
    or when the operation consumes its target slot unconditionally (`forceConsume`, e.g.
    `SetField` / `Update`). -/
def rtConsumeSlot (env : Radix Val) (forceConsume : Bool) (rtDead : Nat) (slot : Nat) : Nat :=
  match env.get slot with
  | none => rtDead
  | some v =>
    match valHasTokBool v || forceConsume with
    | true => bitsSet rtDead slot
    | false => rtDead

/-- Runtime operand consumption mirror of `wfConsumeOpnd` (purely operational, zero static types). -/
def rtConsumeOpnd {Wo : Oracle} {X : Exts}
    (numParams : Nat) (env : Radix Val) (forceConsume : Bool) (rtDead : Nat) :
    Opnd (CoreD Wo X) → Nat
  | .Param k => rtConsumeSlot env forceConsume rtDead k
  | .Res k   => rtConsumeSlot env forceConsume rtDead (numParams + k)
  | .Lit _   => rtDead

/-- Runtime left-to-right operand list consumption mirror of `wfConsumeOpnds`. -/
def rtConsumeOpnds {Wo : Oracle} {X : Exts}
    (numParams : Nat) (env : Radix Val) :
    Bool → Nat → List (Opnd (CoreD Wo X)) → Nat
  | _, rtDead, [] => rtDead
  | consumeFirst, rtDead, o :: os =>
    rtConsumeOpnds numParams env false (rtConsumeOpnd numParams env consumeFirst rtDead o) os

/-- Collect all live (unconsumed) slot values in `[start, start + cnt)` from `env`. -/
def collectLiveSlotsAux (rtDead : Nat) (env : Radix Val) : Nat → Nat → List Val
  | _, 0 => []
  | start, cnt + 1 =>
    let tail := collectLiveSlotsAux rtDead env (start + 1) cnt
    if bitsTest rtDead start then tail
    else
      match env.get start with
      | some v => v :: tail
      | none => tail

/-- Collect all live (unconsumed) slot values in `[0, bound)` from `env`. -/
def collectLiveSlots (bound rtDead : Nat) (env : Radix Val) : List Val :=
  collectLiveSlotsAux rtDead env 0 bound

/-- Operational `rtDead` stays synchronized with static `wfDead` on every token-bearing slot. -/
def DeadSync (bound : Nat) (env : Radix Val) (rtDead wfDead : Nat) : Prop :=
  (∀ s, bound ≤ s → bitsTest rtDead s = false) ∧
  (∀ s v, s < bound → env.get s = some v → valHasTokBool v = true →
    bitsTest wfDead s = true → bitsTest rtDead s = true)

private theorem DeadSync_zero (bound : Nat) (env : Radix Val) :
    DeadSync bound env 0 0 :=
  ⟨fun s _ => bitsTest_empty s,
   fun s _ _ _ _ hWf => by rw [show (0 : Nat) = bitsEmpty from rfl, bitsTest_empty] at hWf; nomatch hWf⟩

private theorem bitsTest_rtConsumeSlot_ne
    (env : Radix Val) (fc : Bool) (rtDead slot s : Nat) (hne : s ≠ slot) :
    bitsTest (rtConsumeSlot env fc rtDead slot) s = bitsTest rtDead s := by
  unfold rtConsumeSlot
  cases hEG : env.get slot with
  | none => rfl
  | some v =>
    dsimp only
    cases hB : (valHasTokBool v || fc) with
    | false => rfl
    | true => exact bitsTest_set_ne rtDead slot s hne

private theorem DeadSync_consumeSlot
    {bound : Nat} {env : Radix Val} {rtDead wfDead slot : Nat}
    {isLin : Nat} {fc : Bool}
    (hSlotLt : slot < bound)
    (hSync : DeadSync bound env rtDead wfDead) :
    DeadSync bound env
      (rtConsumeSlot env fc rtDead slot)
      (match bitsTest isLin slot || fc with | true => bitsSet wfDead slot | false => wfDead) := by
  refine ⟨fun s hs => ?_, fun s v hs hEG hTok hWf1 => ?_⟩
  · have hne : s ≠ slot := by omega
    rw [bitsTest_rtConsumeSlot_ne env fc rtDead slot s hne]
    exact hSync.1 s hs
  · by_cases hEq : s = slot
    · subst s
      unfold rtConsumeSlot
      rw [hEG]; dsimp only
      rw [hTok]
      exact bitsTest_set_self rtDead slot
    · rw [bitsTest_rtConsumeSlot_ne env fc rtDead slot s hEq]
      have hWf0 : bitsTest wfDead s = true := by
        cases hLC : (bitsTest isLin slot || fc) with
        | false => rw [hLC] at hWf1; exact hWf1
        | true =>
          rw [hLC] at hWf1; dsimp only at hWf1
          rw [bitsTest_set_ne wfDead slot s hEq] at hWf1
          exact hWf1
      exact hSync.2 s v hs hEG hTok hWf0

private theorem DeadSync_consumeOpnd {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {types : Radix TyShape} {numParams numRes : Nat}
    {slotTys : Radix TyIx} {isLin liveLin : Nat}
    {env : Radix Val} {rtDead wfDead : Nat} {fc : Bool}
    {o : Opnd (CoreD Wo X)} {ok : OpndKind} {live1 wfDead1 : Nat}
    (hSync : DeadSync (numParams + numRes) env rtDead wfDead)
    (hWf : wfConsumeOpnd p types numParams numRes slotTys isLin fc liveLin wfDead o =
             some (ok, live1, wfDead1)) :
    DeadSync (numParams + numRes) env (rtConsumeOpnd numParams env fc rtDead o) wfDead1 := by
  cases o with
  | Lit lv =>
    unfold wfConsumeOpnd at hWf
    cases hC : (wfLitVal p lv && !valHasTokBool lv) with
    | false => simp [hC] at hWf
    | true =>
      simp only [hC, ↓reduceIte] at hWf
      injection hWf with hT; injection hT with _ hR; injection hR with _ hDEq
      subst wfDead1
      exact hSync
  | Param k =>
    unfold wfConsumeOpnd at hWf
    cases hC : (natBlt k numParams && !bitsTest wfDead k) with
    | false => simp [hC] at hWf
    | true =>
      simp only [hC, ↓reduceIte] at hWf
      simp only [Bool.and_eq_true] at hC
      have hkLt : k < numParams := natBlt_eq_true.mp hC.1
      cases hGT : slotTys.get k with | none => rw [hGT] at hWf; nomatch hWf | some ty =>
      rw [hGT] at hWf; dsimp only at hWf
      cases hGS : types.get ty with | none => rw [hGS] at hWf; nomatch hWf | some sh =>
      rw [hGS] at hWf; dsimp only at hWf
      injection hWf with hT; injection hT with _ hR; injection hR with _ hDEq
      subst wfDead1
      exact DeadSync_consumeSlot (by omega) hSync
  | Res k =>
    unfold wfConsumeOpnd at hWf; dsimp only at hWf
    cases hC : (natBlt k numRes && !bitsTest wfDead (numParams + k)) with
    | false => simp [hC] at hWf
    | true =>
      simp only [hC, ↓reduceIte] at hWf
      simp only [Bool.and_eq_true] at hC
      have hkLt : k < numRes := natBlt_eq_true.mp hC.1
      cases hGT : slotTys.get (numParams + k) with | none => rw [hGT] at hWf; nomatch hWf | some ty =>
      rw [hGT] at hWf; dsimp only at hWf
      cases hGS : types.get ty with | none => rw [hGS] at hWf; nomatch hWf | some sh =>
      rw [hGS] at hWf; dsimp only at hWf
      injection hWf with hT; injection hT with _ hR; injection hR with _ hDEq
      subst wfDead1
      exact DeadSync_consumeSlot (by omega) hSync

private theorem DeadSync_consumeOpnds {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {types : Radix TyShape} {numParams numRes : Nat}
    {slotTys : Radix TyIx} {isLin : Nat} {env : Radix Val} :
    ∀ {cf : Bool} {liveLin rtDead wfDead : Nat}
      {os : List (Opnd (CoreD Wo X))} {oks : List OpndKind} {live2 wfDead2 : Nat},
      DeadSync (numParams + numRes) env rtDead wfDead →
      wfConsumeOpnds p types numParams numRes slotTys isLin cf liveLin wfDead os =
        some (oks, live2, wfDead2) →
      DeadSync (numParams + numRes) env (rtConsumeOpnds numParams env cf rtDead os) wfDead2 := by
  intro cf liveLin rtDead wfDead os
  induction os generalizing cf liveLin rtDead wfDead with
  | nil =>
    intro oks live2 wfDead2 hSync hWf
    unfold wfConsumeOpnds at hWf
    injection hWf with hT; injection hT with _ hR; injection hR with _ hDEq
    subst wfDead2; exact hSync
  | cons o os ih =>
    intro oks live2 wfDead2 hSync hWf
    unfold wfConsumeOpnds at hWf
    cases h1 : wfConsumeOpnd p types numParams numRes slotTys isLin cf liveLin wfDead o with
    | none => rw [h1] at hWf; nomatch hWf
    | some t1 =>
      rw [h1] at hWf; rcases t1 with ⟨ok1, l1, d1⟩; dsimp only at hWf
      cases h2 : wfConsumeOpnds p types numParams numRes slotTys isLin false l1 d1 os with
      | none => rw [h2] at hWf; nomatch hWf
      | some t2 =>
        rw [h2] at hWf; rcases t2 with ⟨oksR, l2, d2⟩; dsimp only at hWf
        injection hWf with hT; injection hT with _ hR; injection hR with _ hDEq
        subst wfDead2
        exact ih (DeadSync_consumeOpnd hSync h1) h2

private theorem DeadSync_bindResults {Wo : Oracle} {X : Exts}
    {slotDepth : Nat} {rtDead wfDead : Nat} :
    ∀ {bound : Nat} (vs : List Val) {env : Radix Val},
      bound + vs.length ≤ 16 ^ slotDepth →
      Radix.BoundedDepth slotDepth env →
      (∀ s, bound ≤ s → bitsTest wfDead s = false) →
      DeadSync bound env rtDead wfDead →
      DeadSync (bound + vs.length) (@bindResults (CoreD Wo X) slotDepth bound vs env) rtDead wfDead
  | bound, [], env, _, _, _, hSync => by
    simpa [bindResults] using hSync
  | bound, v :: vs, env, hFit, hBd, hDeadAbove, hSync => by
    have hBoundPow : bound < 16 ^ slotDepth := by simp at hFit; omega
    have hBd' := Radix.boundedDepth_putDepth slotDepth env bound v hBd
    have hSyncStep : DeadSync (bound + 1) (env.putDepth slotDepth bound v) rtDead wfDead := by
      refine ⟨fun s hs => hSync.1 s (by omega), fun s sv hs hEG hTok hWf => ?_⟩
      by_cases hEq : s = bound
      · subst s
        have hF := hDeadAbove bound (Nat.le_refl bound)
        rw [hF] at hWf; nomatch hWf
      · have hsLt : s < bound := by omega
        rw [Radix.get_putDepth_ne slotDepth env bound s v hBd hBoundPow hEq] at hEG
        exact hSync.2 s sv hsLt hEG hTok hWf
    have hFit' : (bound + 1) + vs.length ≤ 16 ^ slotDepth := by simp at hFit; omega
    have hSub := DeadSync_bindResults (Wo := Wo) (X := X) vs hFit' hBd'
      (fun s hs => hDeadAbove s (by omega)) hSyncStep
    have hAssoc : (bound + 1) + vs.length = bound + (v :: vs).length := by simp; omega
    rw [hAssoc] at hSub
    exact hSub

private theorem collectLiveSlotsAux_sound
    {spec : FunSpec} {slotDepth bound : Nat}
    {slotTys : Radix TyIx} {isLin rtDead wfDead : Nat}
    {env : Radix Val} {prov : Val → Prop} {reserved : Nat → Prop}
    (hEnv : EnvInv spec slotDepth bound slotTys isLin wfDead env prov reserved)
    (hSync : DeadSync bound env rtDead wfDead) :
    ∀ (cnt start : Nat),
      start + cnt ≤ bound →
      valsDisjoint (collectLiveSlotsAux rtDead env start cnt) ∧
      (∀ a, listValAddr (collectLiveSlotsAux rtDead env start cnt) a →
        ∃ s sv, start ≤ s ∧ s < start + cnt ∧ bitsTest wfDead s = false ∧
                env.get s = some sv ∧ valAddr sv a) := by
  intro cnt
  induction cnt with
  | zero =>
    intro start _
    exact ⟨trivial, fun _ ha => False.elim ha⟩
  | succ cnt ih =>
    intro start hBound
    have ⟨hTailDisj, hTailAddr⟩ := ih (start + 1) (by omega)
    unfold collectLiveSlotsAux
    cases hRtB : bitsTest rtDead start with
    | true =>
      simp only [↓reduceIte]
      refine ⟨hTailDisj, fun a ha => ?_⟩
      rcases hTailAddr a ha with ⟨s, sv, hsLo, hsHi, hWfF, hEG, hsva⟩
      exact ⟨s, sv, by omega, by omega, hWfF, hEG, hsva⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hStartLt : start < bound := by omega
      rcases hEnv.slotSound start hStartLt with ⟨_, _, v, _, _, _, _, hEG, hAct⟩
      rw [hEG]; dsimp only
      cases hTok : valHasTokBool v with
      | false =>
        have hVD := valHasTokBool_false_disj v hTok
        have hNoA := valHasTokBool_false_noAddr v hTok
        refine ⟨⟨hVD, (fun a hva => False.elim (hNoA a hva)), hTailDisj⟩, fun a ha => ?_⟩
        rcases ha with hva | hTa
        · exact False.elim (hNoA a hva)
        · rcases hTailAddr a hTa with ⟨s, sv, hsLo, hsHi, hWfF, hEGs, hsva⟩
          exact ⟨s, sv, by omega, by omega, hWfF, hEGs, hsva⟩
      | true =>
        have hWfF : bitsTest wfDead start = false := by
          cases hWfB : bitsTest wfDead start with
          | false => rfl
          | true =>
            have hRtT := hSync.2 start v hStartLt hEG hTok hWfB
            rw [hRtB] at hRtT; nomatch hRtT
        have hVD := (hAct hWfF).1 |> fun _ => (hAct hWfF).2.1
        refine ⟨⟨hVD, ?_, hTailDisj⟩, fun a ha => ?_⟩
        · intro a hva hTa
          rcases hTailAddr a hTa with ⟨s, sv, hsLo, hsHi, hWfFs, hEGs, hsva⟩
          have hne : start ≠ s := by omega
          have hsLt : s < bound := by omega
          exact hEnv.pairDisj start s v sv hStartLt hsLt hne hWfF hWfFs hEG hEGs a ⟨hva, hsva⟩
        · rcases ha with hva | hTa
          · exact ⟨start, v, Nat.le_refl start, by omega, hWfF, hEG, hva⟩
          · rcases hTailAddr a hTa with ⟨s, sv, hsLo, hsHi, hWfFs, hEGs, hsva⟩
            exact ⟨s, sv, by omega, by omega, hWfFs, hEGs, hsva⟩

theorem collectLiveSlots_disjoint
    {spec : FunSpec} {slotDepth bound : Nat}
    {slotTys : Radix TyIx} {isLin rtDead wfDead : Nat}
    {env : Radix Val} {prov : Val → Prop} {reserved : Nat → Prop}
    (hEnv : EnvInv spec slotDepth bound slotTys isLin wfDead env prov reserved)
    (hSync : DeadSync bound env rtDead wfDead) :
    valsDisjoint (collectLiveSlots bound rtDead env) :=
  (collectLiveSlotsAux_sound hEnv hSync bound 0 (by omega)).1

/-- Operational runtime configuration of a Core program execution:
    - `call g gArgs tr`: entry to function `g` with argument vector `gArgs` and trace `tr`
    - `block g b ps tr`: entry to block `b` of function `g` with block parameters `ps`
    - `insts g b atIdx numParams numRes slotDepth rtDead env rem tr`:
      before executing remaining instructions `rem` (at index `atIdx`) of block `b` in `g`,
      with `Radix` slot environment `env` and runtime consumed-slot bitset `rtDead`. -/
inductive Cfg (Wo : Oracle) (X : Exts) : Type where
  | call  : FunId → List Val → CoreTrace → Cfg Wo X
  | block : FunId → Nat → List Val → CoreTrace → Cfg Wo X
  | insts : FunId → Nat → Nat → Nat → Nat → Nat → Nat →
            Radix Val → List (Inst (CoreD Wo X) × List TyIx) → CoreTrace → Cfg Wo X

/-- Small-step / big-step-subcall reachable operational configurations starting from
    `(f, args, tr0)` (including descending into diverging or trapping subcalls as well as
    stepping past returning subcalls). -/
inductive ReachableCfg {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (args : List Val) (tr0 : CoreTrace) :
    Cfg Wo X → Prop where
  | root :
      ReachableCfg p f args tr0 (.call f args tr0)
  | enterFun {g : FunId} {gFun : Fun (CoreD Wo X)} {gArgs : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.call g gArgs tr) →
      p.funs.get g = some gFun →
      gArgs.length = gFun.arity →
      ReachableCfg p f args tr0 (.block g gFun.entry gArgs tr)
  | enterBlock {g : FunId} {gFun : Fun (CoreD Wo X)} {b : Nat} {blk : Block (CoreD Wo X)}
      {ps : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.block g b ps tr) →
      p.funs.get g = some gFun →
      gFun.blocks.getNat b = some blk →
      ps.length = blk.params.length →
      ReachableCfg p f args tr0
        (.insts g b 0 ps.length 0
          (Radix.depthFor (ps.length + countBlockRes blk.body))
          0 (Radix.ofListDepth (Radix.depthFor (ps.length + countBlockRes blk.body)) ps)
          blk.body tr)
  | stepOp {g : FunId} {b atIdx np nr d rtDead : Nat} {env : Radix Val}
      {tagged : Tagged} {argOpnds : List (Opnd (CoreD Wo X))} {resTys : List TyIx}
      {rest : List (Inst (CoreD Wo X) × List TyIx)}
      {tr tr' : CoreTrace} {argVals resVals : List Val} :
      ReachableCfg p f args tr0
        (.insts g b atIdx np nr d rtDead env ((.Op tagged argOpnds, resTys) :: rest) tr) →
      evalOpnds np nr env argOpnds = some argVals →
      coreStepOp X tagged argVals tr = .Next resVals tr' →
      resVals.length = resTys.length →
      ReachableCfg p f args tr0
        (.insts g b (atIdx + 1) np (nr + resVals.length) d
          (rtConsumeOpnds np env
            (match tagged.op with | .SetField _ | .Update | .UpdateU _ => true | _ => false)
            rtDead argOpnds)
          (bindResults (D := CoreD Wo X) d (np + nr) resVals env) rest tr')
  | enterCallDirect {g hFid : FunId} {b atIdx np nr d rtDead : Nat} {env : Radix Val}
      {argOpnds : List (Opnd (CoreD Wo X))} {resTys : List TyIx}
      {rest : List (Inst (CoreD Wo X) × List TyIx)}
      {tr : CoreTrace} {argVals : List Val} :
      ReachableCfg p f args tr0
        (.insts g b atIdx np nr d rtDead env ((.Call (.Direct hFid) argOpnds, resTys) :: rest) tr) →
      evalOpnds np nr env argOpnds = some argVals →
      ReachableCfg p f args tr0 (.call hFid argVals tr)
  | stepCallDirect {g hFid : FunId} {b atIdx np nr d rtDead fuel : Nat} {env : Radix Val}
      {argOpnds : List (Opnd (CoreD Wo X))} {resTys : List TyIx}
      {rest : List (Inst (CoreD Wo X) × List TyIx)}
      {tr tr' : CoreTrace} {argVals resVals : List Val} :
      ReachableCfg p f args tr0
        (.insts g b atIdx np nr d rtDead env ((.Call (.Direct hFid) argOpnds, resTys) :: rest) tr) →
      evalOpnds np nr env argOpnds = some argVals →
      run_fun p fuel hFid argVals tr = some (.Ret resVals tr') →
      resVals.length = resTys.length →
      ReachableCfg p f args tr0
        (.insts g b (atIdx + 1) np (nr + resVals.length) d
          (rtConsumeOpnds np env false rtDead argOpnds)
          (bindResults (D := CoreD Wo X) d (np + nr) resVals env) rest tr')
  | stepCallExtern {g : FunId} {eid : ExternId} {sig : ExternSig}
      {b atIdx np nr d rtDead : Nat} {env : Radix Val}
      {argOpnds : List (Opnd (CoreD Wo X))} {resTys : List TyIx}
      {rest : List (Inst (CoreD Wo X) × List TyIx)}
      {tr : CoreTrace} {argVals : List Val} :
      ReachableCfg p f args tr0
        (.insts g b atIdx np nr d rtDead env ((.Call (.Extern eid) argOpnds, resTys) :: rest) tr) →
      evalOpnds np nr env argOpnds = some argVals →
      p.externs.get eid = some sig →
      argVals.length = sig.arity →
      (Wo.answer tr eid argVals).length = resTys.length →
      ReachableCfg p f args tr0
        (.insts g b (atIdx + 1) np (nr + (Wo.answer tr eid argVals).length) d
          (rtConsumeOpnds np env false rtDead argOpnds)
          (bindResults (D := CoreD Wo X) d (np + nr) (Wo.answer tr eid argVals) env) rest
          (tr ++ [{ ext := eid, args := Vals.ofList argVals,
                    answer := Vals.ofList (Wo.answer tr eid argVals) }]))
  | enterCallInd {g hFid : FunId} {hFun : Fun (CoreD Wo X)}
      {b atIdx np nr d rtDead : Nat} {env : Radix Val}
      {fnOpnd : Opnd (CoreD Wo X)} {argOpnds : List (Opnd (CoreD Wo X))} {resTys : List TyIx}
      {rest : List (Inst (CoreD Wo X) × List TyIx)}
      {tr : CoreTrace} {argVals : List Val} :
      ReachableCfg p f args tr0
        (.insts g b atIdx np nr d rtDead env ((.CallInd fnOpnd argOpnds, resTys) :: rest) tr) →
      evalOpnd np nr env fnOpnd = some (.Fn hFid) →
      evalOpnds np nr env argOpnds = some argVals →
      p.funs.get hFid = some hFun →
      argVals.length = hFun.arity →
      ReachableCfg p f args tr0 (.call hFid argVals tr)
  | stepCallInd {g hFid : FunId} {b atIdx np nr d rtDead fuel : Nat} {env : Radix Val}
      {fnOpnd : Opnd (CoreD Wo X)} {argOpnds : List (Opnd (CoreD Wo X))} {resTys : List TyIx}
      {rest : List (Inst (CoreD Wo X) × List TyIx)}
      {tr tr' : CoreTrace} {argVals resVals : List Val} :
      ReachableCfg p f args tr0
        (.insts g b atIdx np nr d rtDead env ((.CallInd fnOpnd argOpnds, resTys) :: rest) tr) →
      evalOpnd np nr env fnOpnd = some (.Fn hFid) →
      evalOpnds np nr env argOpnds = some argVals →
      run_fun p fuel hFid argVals tr = some (.Ret resVals tr') →
      resVals.length = resTys.length →
      ReachableCfg p f args tr0
        (.insts g b (atIdx + 1) np (nr + resVals.length) d
          (rtConsumeOpnds np env false (rtConsumeOpnd np env false rtDead fnOpnd) argOpnds)
          (bindResults (D := CoreD Wo X) d (np + nr) resVals env) rest tr')
  | termJump {g : FunId} {gFun : Fun (CoreD Wo X)} {b atIdx np nr d rtDead : Nat}
      {blk : Block (CoreD Wo X)} {env : Radix Val} {edge : Edge (CoreD Wo X)}
      {edgeVals : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.insts g b atIdx np nr d rtDead env [] tr) →
      p.funs.get g = some gFun →
      gFun.blocks.getNat b = some blk →
      blk.term = .Jump edge →
      evalOpnds np nr env edge.args = some edgeVals →
      ReachableCfg p f args tr0 (.block g edge.to edgeVals tr)
  | termBranchTrue {g : FunId} {gFun : Fun (CoreD Wo X)} {b atIdx np nr d rtDead : Nat}
      {blk : Block (CoreD Wo X)} {env : Radix Val}
      {cond : Opnd (CoreD Wo X)} {tEdge fEdge : Edge (CoreD Wo X)}
      {edgeVals : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.insts g b atIdx np nr d rtDead env [] tr) →
      p.funs.get g = some gFun →
      gFun.blocks.getNat b = some blk →
      blk.term = .Branch cond tEdge fEdge →
      evalOpnd np nr env cond = some (.Bool true) →
      evalOpnds np nr env tEdge.args = some edgeVals →
      ReachableCfg p f args tr0 (.block g tEdge.to edgeVals tr)
  | termBranchFalse {g : FunId} {gFun : Fun (CoreD Wo X)} {b atIdx np nr d rtDead : Nat}
      {blk : Block (CoreD Wo X)} {env : Radix Val}
      {cond : Opnd (CoreD Wo X)} {tEdge fEdge : Edge (CoreD Wo X)}
      {edgeVals : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.insts g b atIdx np nr d rtDead env [] tr) →
      p.funs.get g = some gFun →
      gFun.blocks.getNat b = some blk →
      blk.term = .Branch cond tEdge fEdge →
      evalOpnd np nr env cond = some (.Bool false) →
      evalOpnds np nr env fEdge.args = some edgeVals →
      ReachableCfg p f args tr0 (.block g fEdge.to edgeVals tr)
  | termSwitchCase {g : FunId} {gFun : Fun (CoreD Wo X)} {b atIdx np nr d rtDead k : Nat}
      {blk : Block (CoreD Wo X)} {env : Radix Val}
      {scrut : Opnd (CoreD Wo X)} {casesTree : Tree Nat (Edge (CoreD Wo X))}
      {dflt edge : Edge (CoreD Wo X)} {sv : Val} {edgeVals : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.insts g b atIdx np nr d rtDead env [] tr) →
      p.funs.get g = some gFun →
      gFun.blocks.getNat b = some blk →
      blk.term = .Switch scrut casesTree dflt →
      evalOpnd np nr env scrut = some sv →
      (CoreD Wo X).key sv = some k →
      casesTree.getNat k = some edge →
      evalOpnds np nr env edge.args = some edgeVals →
      ReachableCfg p f args tr0 (.block g edge.to edgeVals tr)
  | termSwitchDflt {g : FunId} {gFun : Fun (CoreD Wo X)} {b atIdx np nr d rtDead k : Nat}
      {blk : Block (CoreD Wo X)} {env : Radix Val}
      {scrut : Opnd (CoreD Wo X)} {casesTree : Tree Nat (Edge (CoreD Wo X))}
      {dflt : Edge (CoreD Wo X)} {sv : Val} {edgeVals : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.insts g b atIdx np nr d rtDead env [] tr) →
      p.funs.get g = some gFun →
      gFun.blocks.getNat b = some blk →
      blk.term = .Switch scrut casesTree dflt →
      evalOpnd np nr env scrut = some sv →
      (CoreD Wo X).key sv = some k →
      casesTree.getNat k = none →
      evalOpnds np nr env dflt.args = some edgeVals →
      ReachableCfg p f args tr0 (.block g dflt.to edgeVals tr)
  | termTailCallDirect {g hFid : FunId} {gFun : Fun (CoreD Wo X)} {b atIdx np nr d rtDead : Nat}
      {blk : Block (CoreD Wo X)} {env : Radix Val}
      {argOpnds : List (Opnd (CoreD Wo X))} {callArgs : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.insts g b atIdx np nr d rtDead env [] tr) →
      p.funs.get g = some gFun →
      gFun.blocks.getNat b = some blk →
      blk.term = .TailCall (.Direct hFid) argOpnds →
      evalOpnds np nr env argOpnds = some callArgs →
      ReachableCfg p f args tr0 (.call hFid callArgs tr)

/-- Every live value vector observable at any reachable program point of `(p, f, args, tr0)`:
    function entry arguments, block entry parameters, live unconsumed environment slots before
    every instruction and terminator, evaluated instruction operand lists, `Return` vectors,
    and extern `TailCall` answer vectors. -/
inductive ReachableLive {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (f : FunId) (args : List Val) (tr0 : CoreTrace) :
    List Val → Prop where
  | atCall {g : FunId} {gArgs : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.call g gArgs tr) →
      ReachableLive p f args tr0 gArgs
  | atBlock {g : FunId} {b : Nat} {ps : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.block g b ps tr) →
      ReachableLive p f args tr0 ps
  | atInstsEnv {g : FunId} {b atIdx np nr d rtDead : Nat} {env : Radix Val}
      {rem : List (Inst (CoreD Wo X) × List TyIx)} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.insts g b atIdx np nr d rtDead env rem tr) →
      ReachableLive p f args tr0 (collectLiveSlots (np + nr) rtDead env)
  | atOpArgs {g : FunId} {b atIdx np nr d rtDead : Nat} {env : Radix Val}
      {tagged : Tagged} {argOpnds : List (Opnd (CoreD Wo X))} {resTys : List TyIx}
      {rest : List (Inst (CoreD Wo X) × List TyIx)} {tr : CoreTrace} {argVals : List Val} :
      ReachableCfg p f args tr0
        (.insts g b atIdx np nr d rtDead env ((.Op tagged argOpnds, resTys) :: rest) tr) →
      evalOpnds np nr env argOpnds = some argVals →
      ReachableLive p f args tr0 argVals
  | atCallArgs {g : FunId} {b atIdx np nr d rtDead : Nat} {env : Radix Val}
      {callee : Callee} {argOpnds : List (Opnd (CoreD Wo X))} {resTys : List TyIx}
      {rest : List (Inst (CoreD Wo X) × List TyIx)} {tr : CoreTrace} {argVals : List Val} :
      ReachableCfg p f args tr0
        (.insts g b atIdx np nr d rtDead env ((.Call callee argOpnds, resTys) :: rest) tr) →
      evalOpnds np nr env argOpnds = some argVals →
      ReachableLive p f args tr0 argVals
  | atCallIndArgs {g : FunId} {b atIdx np nr d rtDead : Nat} {env : Radix Val}
      {fnOpnd : Opnd (CoreD Wo X)} {argOpnds : List (Opnd (CoreD Wo X))} {resTys : List TyIx}
      {rest : List (Inst (CoreD Wo X) × List TyIx)} {tr : CoreTrace} {argVals : List Val} :
      ReachableCfg p f args tr0
        (.insts g b atIdx np nr d rtDead env ((.CallInd fnOpnd argOpnds, resTys) :: rest) tr) →
      evalOpnds np nr env argOpnds = some argVals →
      ReachableLive p f args tr0 argVals
  | atReturn {g : FunId} {gFun : Fun (CoreD Wo X)} {b atIdx np nr d rtDead : Nat}
      {blk : Block (CoreD Wo X)} {env : Radix Val}
      {retOpnds : List (Opnd (CoreD Wo X))} {retVals : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.insts g b atIdx np nr d rtDead env [] tr) →
      p.funs.get g = some gFun →
      gFun.blocks.getNat b = some blk →
      blk.term = .Return retOpnds →
      evalOpnds np nr env retOpnds = some retVals →
      ReachableLive p f args tr0 retVals
  | atTailExtern {g : FunId} {gFun : Fun (CoreD Wo X)} {eid : ExternId} {sig : ExternSig}
      {b atIdx np nr d rtDead : Nat} {blk : Block (CoreD Wo X)} {env : Radix Val}
      {argOpnds : List (Opnd (CoreD Wo X))} {callArgs : List Val} {tr : CoreTrace} :
      ReachableCfg p f args tr0 (.insts g b atIdx np nr d rtDead env [] tr) →
      p.funs.get g = some gFun →
      gFun.blocks.getNat b = some blk →
      blk.term = .TailCall (.Extern eid) argOpnds →
      evalOpnds np nr env argOpnds = some callArgs →
      p.externs.get eid = some sig →
      callArgs.length = sig.arity →
      ReachableLive p f args tr0 (Wo.answer tr eid callArgs)

/-- Inductive configuration invariant preserved across all reachable program configurations. -/
private def CfgInv {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (initPool : Nat → Prop) : Cfg Wo X → Prop
  | .call g gArgs tr =>
    valsDisjoint gArgs ∧
    fnArgsTokTyped p g gArgs ∧
    (∀ a, listValAddr gArgs a → poolOf initPool tr a)
  | .block g b ps tr =>
    ∃ gFun blk,
      p.funs.get g = some gFun ∧
      gFun.blocks.getNat b = some blk ∧
      valsDisjoint ps ∧
      valsListTokTyped gFun.spec.types gFun.spec.linear ps blk.params ∧
      (∀ a, listValAddr ps a → poolOf initPool tr a)
  | .insts g b atIdx np nr d rtDead env rem tr =>
    ∃ gFun sitesMap blk slotTys isLin liveLin wfDead,
      p.funs.get g = some gFun ∧
      sitesMap = gFun.spec.sitesMap ∧
      gFun.blocks.getNat b = some blk ∧
      wfTypes gFun.spec.types gFun.spec.linear = true ∧
      np = blk.params.length ∧
      np + nr + countBlockRes rem ≤ 16 ^ d ∧
      EnvInv gFun.spec d (np + nr) slotTys isLin wfDead env
        (fun v => ∀ a, valAddr v a → poolOf initPool tr a) (fun _ => False) ∧
      DeadSync (np + nr) env rtDead wfDead ∧
      wfInsts p g gFun sitesMap b blk.term d np atIdx nr slotTys isLin liveLin wfDead rem = true

private theorem poolProv_of_noTok {initPool : Nat → Prop} {tr : CoreTrace}
    {w : Val} (h : valHasTokBool w = false) :
    ∀ a, valAddr w a → poolOf initPool tr a :=
  fun a ha => False.elim (valHasTokBool_false_noAddr w h a ha)

private theorem listPool_of_elemProv {initPool : Nat → Prop} {tr : CoreTrace}
    {vs : List Val} (h : ∀ v ∈ vs, ∀ a, valAddr v a → poolOf initPool tr a) :
    ∀ a, listValAddr vs a → poolOf initPool tr a := by
  intro a ha
  rcases (listValAddr_iff_listNth vs a).mp ha with ⟨i, vi, hgi, hai⟩
  exact h vi (listMem_of_listNth hgi) a hai

private theorem elemProv_of_listPool {initPool : Nat → Prop} {tr : CoreTrace}
    {vs : List Val} (h : ∀ a, listValAddr vs a → poolOf initPool tr a) :
    ∀ v ∈ vs, ∀ a, valAddr v a → poolOf initPool tr a :=
  fun _ hvMem a hva => h a (listValAddr_of_mem hvMem hva)

private theorem wfEdge_cfgInv {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {initPool : Nat → Prop}
    {g : FunId} {gFun : Fun (CoreD Wo X)}
    {np nr d : Nat} {slotTys : Radix TyIx} {isLin l0 d0 : Nat}
    {env : Radix Val} {tr : CoreTrace} {res0 : Nat → Prop}
    {edge : Edge (CoreD Wo X)} {edgeVals : List Val}
    (hGetG : p.funs.get g = some gFun)
    (hEnv0 : EnvInv gFun.spec d (np + nr) slotTys isLin d0 env
               (fun v => ∀ a, valAddr v a → poolOf initPool tr a) res0)
    (hWfE : wfEdge p gFun np nr slotTys isLin l0 d0 edge = true)
    (hEv : evalOpnds np nr env edge.args = some edgeVals) :
    CfgInv p initPool (.block g edge.to edgeVals tr) := by
  unfold wfEdge at hWfE
  cases hDst : gFun.blocks.getNat edge.to with
  | none => rw [hDst] at hWfE; nomatch hWfE
  | some dstBlk =>
    rw [hDst] at hWfE; dsimp only at hWfE
    cases hCons : wfConsumeOpnds p gFun.spec.types np nr slotTys isLin false l0 d0 edge.args with
    | none => rw [hCons] at hWfE; nomatch hWfE
    | some tup =>
      rw [hCons] at hWfE; rcases tup with ⟨argKinds, _, _⟩; dsimp only at hWfE
      simp only [Bool.and_eq_true] at hWfE
      rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv0.clearReserved hCons with
        ⟨vs0, hEv0, hKS, hDisjE, hProvE, _, _⟩
      rw [hEv] at hEv0; injection hEv0 with hEq; subst vs0
      have ⟨_, hTypedE⟩ := opndsMatchTys_sound hKS hWfE.2
      exact ⟨gFun, dstBlk, hGetG, hDst, hDisjE, hTypedE, listPool_of_elemProv hProvE⟩

private theorem wfDirectCall_step_cfgInv {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {initPool : Nat → Prop}
    (hProg : wfProg p = true) (hKeeps : Wo.keeps p.externs initPool)
    {g hFid : FunId} {gFun : Fun (CoreD Wo X)} {sitesMap : Radix Nat}
    {b : Nat} {blk : Block (CoreD Wo X)}
    {atIdx np nr d : Nat} {slotTys : Radix TyIx} {isLin live1 wfDead1 rtDead1 fuel : Nat}
    {env : Radix Val} {resTys : List TyIx} {rest : List (Inst (CoreD Wo X) × List TyIx)}
    {tr tr' : CoreTrace} {argKinds : List OpndKind} {argVals resVals : List Val}
    (hGetG : p.funs.get g = some gFun)
    (hSites : sitesMap = gFun.spec.sitesMap)
    (hGetBlk : gFun.blocks.getNat b = some blk)
    (hWfTypes : wfTypes gFun.spec.types gFun.spec.linear = true)
    (hNp : np = blk.params.length)
    (hDepthFit : np + nr + (resTys.length + countBlockRes rest) ≤ 16 ^ d)
    (hWfDC : wfDirectCall p gFun.spec hFid argKinds resTys = true)
    (hKS : opndKindsSound gFun.spec.types gFun.spec.linear argKinds argVals)
    (hDisjA : valsDisjoint argVals)
    (hProvA : ∀ v ∈ argVals, ∀ a, valAddr v a → poolOf initPool tr a)
    (hEnv1 : EnvInv gFun.spec d (np + nr) slotTys isLin wfDead1 env
               (fun v => ∀ a, valAddr v a → poolOf initPool tr a) (listValAddr argVals))
    (hSync1 : DeadSync (np + nr) env rtDead1 wfDead1)
    (hBindCont :
      (match wfBindResults gFun.spec.types gFun.spec.linear d (np + nr) resTys slotTys isLin live1 with
       | none => false
       | some (_, slotTys', isLin', live2) =>
         wfInsts p g gFun sitesMap b blk.term d np (atIdx + 1) (nr + resTys.length)
           slotTys' isLin' live2 wfDead1 rest) = true)
    (hRun : run_fun p fuel hFid argVals tr = some (.Ret resVals tr'))
    (hLenEq : resVals.length = resTys.length) :
    CfgInv p initPool
      (.insts g b (atIdx + 1) np (nr + resVals.length) d rtDead1
        (bindResults (D := CoreD Wo X) d (np + nr) resVals env) rest tr') := by
  unfold wfDirectCall at hWfDC
  cases hGetH : p.funs.get hFid with
  | none => rw [hGetH] at hWfDC; nomatch hWfDC
  | some hFun =>
    rw [hGetH] at hWfDC; unfold wfDirectCallFun at hWfDC; dsimp only at hWfDC
    simp only [Bool.and_eq_true] at hWfDC
    rcases hWfDC with ⟨_, hEntryMatch⟩
    cases hEntryH : hFun.blocks.getNat hFun.entry with
    | none => rw [hEntryH] at hEntryMatch; nomatch hEntryMatch
    | some entryBlk =>
      rw [hEntryH] at hEntryMatch; dsimp only at hEntryMatch
      simp only [Bool.and_eq_true] at hEntryMatch
      rcases hEntryMatch with ⟨hArgsCompat, hRetsCompat⟩
      have hWfFunH := wf_getFun hProg hGetH
      simp only [wfFun, Bool.and_eq_true] at hWfFunH
      have hWfTypesH : wfTypes hFun.spec.types hFun.spec.linear = true := hWfFunH.1.1.1.1
      have ⟨_, hTypedArgsH⟩ := callArgsCompatible_sound hWfTypes hWfTypesH hKS hArgsCompat
      have hFnTypedH : fnArgsTokTyped p hFid argVals := by
        unfold fnArgsTokTyped; rw [hGetH]; dsimp only; rw [hEntryH]; dsimp only
        exact fun _ => hTypedArgsH
      have hPoolA := listPool_of_elemProv hProvA
      have hSub := (wf_runCore_ret_sound hProg hKeeps fuel).1
        hFid hFun argVals tr resVals tr' hGetH hDisjA hFnTypedH hPoolA hRun
      rcases hSub.traceExt with ⟨extH, hTr'Eq⟩
      have hResTyped : valsListTokTyped gFun.spec.types gFun.spec.linear resVals resTys :=
        hSub.compatRet gFun.spec.types gFun.spec.linear resTys hWfTypes hRetsCompat hLenEq
      have hResProv : ∀ v ∈ resVals, ∀ a, valAddr v a → poolOf initPool tr' a := by
        intro v hvMem a hva
        rcases hSub.prov a (listValAddr_of_mem hvMem hva) with hInArg | ⟨hInTr', _⟩
        · rw [hTr'Eq]; exact poolOf_append_left (hPoolA a hInArg)
        · exact hInTr'
      have hEnvForBind :
          EnvInv gFun.spec d (np + nr) slotTys isLin wfDead1 env
            (fun v => ∀ a, valAddr v a → poolOf initPool tr' a) (listValAddr resVals) := by
        refine
          { bdTys := hEnv1.bdTys
            bdEnv := hEnv1.bdEnv
            linAbove := hEnv1.linAbove
            deadAbove := hEnv1.deadAbove
            slotSound := fun s hs => by
              rcases hEnv1.slotSound s hs with ⟨ty, sh, sv, g1, g2, g3, g4, g5, hAct⟩
              refine ⟨ty, sh, sv, g1, g2, g3, g4, g5, fun hd => ?_⟩
              rcases hAct hd with ⟨ht, hdj, hp, hNotArg⟩
              refine ⟨ht, hdj, (fun a ha => by rw [hTr'Eq]; exact poolOf_append_left (hp a ha)),
                      fun a hsva hInRes => ?_⟩
              rcases hSub.prov a hInRes with hInArg | ⟨_, hNotTr⟩
              · exact hNotArg a hsva hInArg
              · exact hNotTr (hp a hsva)
            pairDisj := hEnv1.pairDisj }
      cases hBind : wfBindResults gFun.spec.types gFun.spec.linear d (np + nr) resTys slotTys isLin live1 with
      | none => rw [hBind] at hBindCont; nomatch hBindCont
      | some bTup =>
        rw [hBind] at hBindCont; rcases bTup with ⟨finalS, slotTys', isLin', live2⟩; dsimp only at hBindCont
        have hFitBind : (np + nr) + resVals.length ≤ 16 ^ d := by omega
        have ⟨_, hEnvNext⟩ :=
          wfBindResults_sound (Wo := Wo) (X := X) hWfTypes hFitBind
            hResTyped hSub.disj hResProv hEnvForBind hBind
        have hSyncNext :=
          DeadSync_bindResults (Wo := Wo) (X := X) resVals hFitBind hEnv1.bdEnv hEnv1.deadAbove hSync1
        rw [Nat.add_assoc] at hEnvNext hSyncNext
        rw [← hLenEq] at hBindCont
        exact ⟨gFun, sitesMap, blk, slotTys', isLin', live2, wfDead1,
               hGetG, hSites, hGetBlk, hWfTypes, hNp, by omega, hEnvNext, hSyncNext, hBindCont⟩

private theorem ReachableCfg_inv {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {f : FunId} {args : List Val} {tr0 : CoreTrace}
    (hWf : wf p f = true)
    (hKeeps : Wo.keepsExt p.externs)
    (hTyped : fnArgsTokTyped p f args)
    (hDisj : valsDisjoint args) :
    ∀ {cfg : Cfg Wo X},
      ReachableCfg p f args tr0 cfg →
      CfgInv p (listValAddr args) cfg := by
  have hProg : wfProg p = true := by
    simp only [wf, Bool.and_eq_true] at hWf; exact hWf.1
  let initPool := listValAddr args
  have hKeepsPool : Wo.keeps p.externs initPool := hKeeps initPool
  intro cfg hReach
  induction hReach with
  | root =>
    exact ⟨hDisj, hTyped, fun _ ha => Or.inl ha⟩
  | @enterFun g gFun gArgs tr _ hGetG hAr ih =>
    rcases ih with ⟨hDisjG, hFnTypedG, hPoolG⟩
    have hWfG := wf_getFun hProg hGetG
    unfold wfFun at hWfG; simp only [Bool.and_eq_true] at hWfG
    rcases hWfG with ⟨⟨⟨⟨_, hEntryOk⟩, _⟩, _⟩, _⟩
    cases hEntryG : gFun.blocks.getNat gFun.entry with
    | none => rw [hEntryG] at hEntryOk; nomatch hEntryOk
    | some entryBlk =>
      rw [hEntryG] at hEntryOk; dsimp only at hEntryOk
      have hParamsEq : entryBlk.params.length = gFun.arity := Nat.eq_of_beq_eq_true hEntryOk
      unfold fnArgsTokTyped at hFnTypedG
      rw [hGetG] at hFnTypedG; dsimp only at hFnTypedG
      rw [hEntryG] at hFnTypedG; dsimp only at hFnTypedG
      exact ⟨gFun, entryBlk, hGetG, hEntryG, hDisjG, hFnTypedG (by omega), hPoolG⟩
  | @enterBlock g gFun b blk ps tr _ hGetG hGetBlk hLenEq ih =>
    rcases ih with ⟨gFun0, blk0, hGetG0, hGetBlk0, hDisjPs, hTypedPs, hPoolPs⟩
    rw [hGetG] at hGetG0; injection hGetG0 with hEqG; subst gFun0
    rw [hGetBlk] at hGetBlk0; injection hGetBlk0 with hEqB; subst blk0
    have hWfG := wf_getFun hProg hGetG
    unfold wfFun at hWfG; simp only [Bool.and_eq_true] at hWfG
    rcases hWfG with ⟨⟨⟨⟨hWfTypes, _⟩, _⟩, _⟩, hBlocksWf⟩
    let sitesMap := gFun.spec.sitesMap
    have hSites : sitesMap = gFun.spec.sitesMap := rfl
    have hWfB :=
      Tree.all_of_getNat (p := fun bId b0 => wfBlock p g gFun sitesMap bId b0) hBlocksWf hGetBlk
    unfold wfBlock at hWfB; dsimp only at hWfB
    rw [← hLenEq] at hWfB
    let d := Radix.depthFor (ps.length + countBlockRes blk.body)
    cases hBind0 : wfBindResults gFun.spec.types gFun.spec.linear d 0 blk.params .empty 0 0 with
    | none => rw [hBind0] at hWfB; nomatch hWfB
    | some bTup0 =>
      rw [hBind0] at hWfB; rcases bTup0 with ⟨_, slotTys0, isLin0, liveLin0⟩; dsimp only at hWfB
      have hEnvEmpty :
          EnvInv gFun.spec d 0 .empty 0 0 .empty
            (fun v => ∀ a, valAddr v a → poolOf initPool tr a) (listValAddr ps) :=
        { bdTys := Radix.boundedDepth_empty d
          bdEnv := Radix.boundedDepth_empty d
          linAbove := fun s _ => bitsTest_empty s
          deadAbove := fun s _ => bitsTest_empty s
          slotSound := fun _ h => absurd h (Nat.not_lt_zero _)
          pairDisj := fun _ _ _ _ h => absurd h (Nat.not_lt_zero _) }
      have hDepthFit := Radix.le_pow_depthFor (ps.length + countBlockRes blk.body)
      have hFit0 : 0 + ps.length ≤ 16 ^ d := by dsimp only [d]; omega
      have ⟨_, hEnv0⟩ :=
        wfBindResults_sound (Wo := Wo) (X := X) hWfTypes hFit0
          hTypedPs hDisjPs (elemProv_of_listPool hPoolPs) hEnvEmpty hBind0
      have hSync0 :=
        DeadSync_bindResults (Wo := Wo) (X := X) ps hFit0
          (Radix.boundedDepth_empty d) (fun s _ => bitsTest_empty s) (DeadSync_zero 0 .empty)
      have hBindEq := bindResults_eq_ofListDepthAux (D := CoreD Wo X) d 0 ps .empty
      rw [hBindEq] at hEnv0 hSync0
      rw [Nat.zero_add, ← Nat.add_zero ps.length] at hEnv0 hSync0
      exact ⟨gFun, sitesMap, blk, slotTys0, isLin0, liveLin0, 0,
             hGetG, hSites, hGetBlk, hWfTypes, hLenEq,
             by omega, hEnv0, hSync0, hWfB⟩
  | @stepOp g b atIdx np nr d rtDead env tagged argOpnds resTys rest tr tr' argVals resVals
      _ hEv hStep hLenEq ih =>
    rcases ih with ⟨gFun, sitesMap, blk, slotTys, isLin, liveLin, wfDead,
                    hGetG, hSites, hGetBlk, hWfTypes, hNp, hDepthFit, hEnv, hSync, hWfI⟩
    dsimp only [wfInsts] at hWfI
    simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨_, hConsMatch⟩
    cases hCons : wfConsumeOpnds p gFun.spec.types _ _ slotTys isLin _ liveLin wfDead _ with
    | none => rw [hCons] at hConsMatch; nomatch hConsMatch
    | some tup =>
      rw [hCons] at hConsMatch; rcases tup with ⟨argKinds, live1, wfDead1⟩; dsimp only at hConsMatch
      simp only [Bool.and_eq_true] at hConsMatch
      rcases hConsMatch with ⟨hWfOp, hBindCont⟩
      rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv hCons with
        ⟨argVals0, hEv0, hKS, hDisjA, hProvA, _, hEnv1⟩
      rw [hEv] at hEv0; injection hEv0 with hEqA; subst argVals0
      have hSync1 := DeadSync_consumeOpnds hSync hCons
      have ⟨hs'Eq, hResDisj, hResSub, hResTypedFn⟩ :=
        coreStepOp_preserves hWfTypes hWfOp hKS hDisjA hStep
      subst hs'Eq
      have hResTyped := hResTypedFn hLenEq
      have hPoolA := listPool_of_elemProv hProvA
      have hResProv : ∀ v ∈ _, ∀ a, valAddr v a → poolOf initPool _ a :=
        fun _ hvMem a hva => hPoolA a (hResSub a (listValAddr_of_mem hvMem hva))
      have hEnvForBind := hEnv1.mapReserved (fun a hInRes => Or.inr (hResSub a hInRes))
      cases hBind : wfBindResults gFun.spec.types gFun.spec.linear _ _ _ slotTys isLin live1 with
      | none => rw [hBind] at hBindCont; nomatch hBindCont
      | some bTup =>
        rw [hBind] at hBindCont; rcases bTup with ⟨_, slotTys', isLin', live2⟩; dsimp only at hBindCont
        dsimp only [countBlockRes] at hDepthFit
        have ⟨_, hEnvNext⟩ :=
          wfBindResults_sound (Wo := Wo) (X := X) hWfTypes (by omega)
            hResTyped hResDisj hResProv hEnvForBind hBind
        have hSyncNext :=
          DeadSync_bindResults (Wo := Wo) (X := X) resVals (by omega) hEnv1.bdEnv hEnv1.deadAbove hSync1
        rw [Nat.add_assoc] at hEnvNext hSyncNext
        rw [← hLenEq] at hBindCont
        exact ⟨gFun, sitesMap, blk, slotTys', isLin', live2, wfDead1,
               hGetG, hSites, hGetBlk, hWfTypes, hNp, by omega, hEnvNext, hSyncNext, hBindCont⟩
  | enterCallDirect _ hEv ih =>
    rcases ih with ⟨gFun, sitesMap, blk, slotTys, isLin, liveLin, wfDead,
                    _, _, _, hWfTypes, _, _, hEnv, _, hWfI⟩
    dsimp only [wfInsts] at hWfI; simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨_, hConsMatch⟩
    cases hCons : wfConsumeOpnds p gFun.spec.types _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hCons] at hConsMatch; nomatch hConsMatch
    | some tup =>
      rw [hCons] at hConsMatch; rcases tup with ⟨argKinds, _, _⟩; dsimp only at hConsMatch
      simp only [Bool.and_eq_true] at hConsMatch
      rcases hConsMatch with ⟨hWfDC, _⟩
      rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv hCons with
        ⟨argVals0, hEv0, hKS, hDisjA, hProvA, _, _⟩
      rw [hEv] at hEv0; injection hEv0 with hEqA; subst argVals0
      unfold wfDirectCall at hWfDC
      cases hGetH : p.funs.get _ with
      | none => rw [hGetH] at hWfDC; nomatch hWfDC
      | some hFun =>
        rw [hGetH] at hWfDC; unfold wfDirectCallFun at hWfDC; dsimp only at hWfDC; simp only [Bool.and_eq_true] at hWfDC
        rcases hWfDC with ⟨_, hEntryM⟩
        cases hEntryH : hFun.blocks.getNat hFun.entry with
        | none => rw [hEntryH] at hEntryM; nomatch hEntryM
        | some entryBlk =>
          rw [hEntryH] at hEntryM; dsimp only at hEntryM; simp only [Bool.and_eq_true] at hEntryM
          have hWfFunH := wf_getFun hProg hGetH
          simp only [wfFun, Bool.and_eq_true] at hWfFunH
          have ⟨_, hTypedH⟩ := callArgsCompatible_sound hWfTypes hWfFunH.1.1.1.1 hKS hEntryM.1
          refine ⟨hDisjA, ?_, listPool_of_elemProv hProvA⟩
          unfold fnArgsTokTyped; rw [hGetH]; dsimp only; rw [hEntryH]; dsimp only
          exact fun _ => hTypedH
  | stepCallDirect _ hEv hRun hLenEq ih =>
    rcases ih with ⟨gFun, sitesMap, blk, slotTys, isLin, liveLin, wfDead,
                    hGetG, hSites, hGetBlk, hWfTypes, hNp, hDepthFit, hEnv, hSync, hWfI⟩
    dsimp only [wfInsts] at hWfI; simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨_, hConsMatch⟩
    cases hCons : wfConsumeOpnds p gFun.spec.types _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hCons] at hConsMatch; nomatch hConsMatch
    | some tup =>
      rw [hCons] at hConsMatch; rcases tup with ⟨argKinds, live1, wfDead1⟩; dsimp only at hConsMatch
      simp only [Bool.and_eq_true] at hConsMatch
      rcases hConsMatch with ⟨hWfDC, hBindCont⟩
      rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv hCons with
        ⟨argVals0, hEv0, hKS, hDisjA, hProvA, _, hEnv1⟩
      rw [hEv] at hEv0; injection hEv0 with hEqA; subst argVals0
      have hSync1 := DeadSync_consumeOpnds hSync hCons
      dsimp only [countBlockRes] at hDepthFit
      exact wfDirectCall_step_cfgInv hProg hKeepsPool hGetG hSites hGetBlk hWfTypes hNp
        hDepthFit hWfDC hKS hDisjA hProvA (hEnv1.mapReserved (fun _ h => Or.inr h))
        hSync1 hBindCont hRun hLenEq
  | @stepCallExtern g eid sig b atIdx np nr d rtDead env argOpnds resTys rest tr argVals
      _ hEv hGetE hArEq hLenEq ih =>
    rcases ih with ⟨gFun, sitesMap, blk, slotTys, isLin, liveLin, wfDead,
                    hGetG, hSites, hGetBlk, hWfTypes, hNp, hDepthFit, hEnv, hSync, hWfI⟩
    dsimp only [wfInsts] at hWfI; simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨_, hConsMatch⟩
    cases hCons : wfConsumeOpnds p gFun.spec.types np nr slotTys isLin false liveLin wfDead argOpnds with
    | none => rw [hCons] at hConsMatch; nomatch hConsMatch
    | some tup =>
      rw [hCons] at hConsMatch; rcases tup with ⟨argKinds, live1, wfDead1⟩; dsimp only at hConsMatch
      simp only [Bool.and_eq_true] at hConsMatch
      rcases hConsMatch with ⟨hCallOk, hBindCont⟩
      rw [hGetE] at hCallOk; dsimp only at hCallOk
      simp only [Bool.and_eq_true] at hCallOk
      rcases hCallOk with ⟨_, hSigTysOk⟩
      rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv hCons with
        ⟨argVals0, hEv0, _, _, _, _, hEnv1⟩
      rw [hEv] at hEv0; injection hEv0 with hEqA; subst argVals0
      have hSync1 := DeadSync_consumeOpnds hSync hCons
      have hKeepsE := hKeepsPool tr eid sig argVals hGetE
      have hWfSig := wf_getExtern hProg hGetE
      unfold wfExternSig at hWfSig
      let ans := Wo.answer tr eid argVals
      let ev : TraceEvent := { ext := eid, args := Vals.ofList argVals, answer := Vals.ofList ans }
      have hAnsFacts :
          valsDisjoint ans ∧
          valsListTokTyped gFun.spec.types gFun.spec.linear ans resTys ∧
          (∀ a, listValAddr ans a → ¬ poolOf initPool tr a) := by
        cases hRT : sig.returnsToken with
        | false =>
          simp only [hRT, Bool.false_eq_true, ↓reduceIte] at hKeepsE
          have ⟨hD, hNoA⟩ := listNoTok_disjoint hKeepsE
          exact ⟨hD, valsListTokTyped_of_allNoTok hKeepsE hLenEq,
                 fun a ha => False.elim (hNoA a ha)⟩
        | true =>
          simp only [hRT, ↓reduceIte] at hWfSig hSigTysOk hKeepsE
          rcases hKeepsE hWfSig with ⟨hD, _, hFresh⟩
          exact ⟨hD, externTokTyped_of_all hSigTysOk hLenEq, hFresh⟩
      rcases hAnsFacts with ⟨hAnsDisj, hAnsTyped, hAnsFresh⟩
      have hAnsProv : ∀ v ∈ ans, ∀ a, valAddr v a → poolOf initPool (tr ++ [ev]) a :=
        fun _ hvMem _ hva => poolOf_single_ans (tr := tr) (listValAddr_of_mem hvMem hva)
      have hEnvForBind :
          EnvInv gFun.spec d (np + nr) slotTys isLin wfDead1 env
            (fun v => ∀ a, valAddr v a → poolOf initPool (tr ++ [ev]) a) (listValAddr ans) :=
        { bdTys := hEnv1.bdTys
          bdEnv := hEnv1.bdEnv
          linAbove := hEnv1.linAbove
          deadAbove := hEnv1.deadAbove
          slotSound := fun s hs => by
            rcases hEnv1.slotSound s hs with ⟨ty, sh, sv, g1, g2, g3, g4, g5, hAct⟩
            refine ⟨ty, sh, sv, g1, g2, g3, g4, g5, fun hd => ?_⟩
            rcases hAct hd with ⟨ht, hdj, hp, _⟩
            exact ⟨ht, hdj, (fun a ha => poolOf_append_left (hp a ha)),
                   fun a hsva hInAns => hAnsFresh a hInAns (hp a hsva)⟩
          pairDisj := hEnv1.pairDisj }
      cases hBind : wfBindResults gFun.spec.types gFun.spec.linear d (np + nr) resTys slotTys isLin live1 with
      | none => rw [hBind] at hBindCont; nomatch hBindCont
      | some bTup =>
        rw [hBind] at hBindCont; rcases bTup with ⟨_, slotTys', isLin', live2⟩; dsimp only at hBindCont
        dsimp only [countBlockRes] at hDepthFit
        have hFitBind : (np + nr) + ans.length ≤ 16 ^ d := by dsimp only [ans]; omega
        have ⟨_, hEnvNext⟩ :=
          wfBindResults_sound (Wo := Wo) (X := X) hWfTypes hFitBind
            hAnsTyped hAnsDisj hAnsProv hEnvForBind hBind
        have hSyncNext :=
          DeadSync_bindResults (Wo := Wo) (X := X) ans hFitBind hEnv1.bdEnv hEnv1.deadAbove hSync1
        rw [Nat.add_assoc] at hEnvNext hSyncNext
        rw [← hLenEq] at hBindCont
        exact ⟨gFun, sitesMap, blk, slotTys', isLin', live2, wfDead1,
               hGetG, hSites, hGetBlk, hWfTypes, hNp, by omega,
               hEnvNext, hSyncNext, hBindCont⟩
  | @enterCallInd g hFid hFun b atIdx np nr d rtDead env fnOpnd argOpnds resTys rest tr argVals
      _ hEvFn hEvArgs hGetH hArEq ih =>
    rcases ih with ⟨gFun, sitesMap, blk, slotTys, isLin, liveLin, wfDead,
                    _, _, _, hWfTypes, _, _, hEnv, _, hWfI⟩
    dsimp only [wfInsts] at hWfI; simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨_, hFnMatch⟩
    cases hConsFn : wfConsumeOpnd p gFun.spec.types np nr slotTys isLin false liveLin wfDead fnOpnd with
    | none => rw [hConsFn] at hFnMatch; nomatch hFnMatch
    | some fTup =>
      rw [hConsFn] at hFnMatch; rcases fTup with ⟨_, live0, dead0⟩; dsimp only at hFnMatch
      simp only [Bool.and_eq_true] at hFnMatch
      rcases hFnMatch with ⟨_, hArgsMatch⟩
      cases hConsArgs : wfConsumeOpnds p gFun.spec.types np nr slotTys isLin false live0 dead0 argOpnds with
      | none => rw [hConsArgs] at hArgsMatch; nomatch hArgsMatch
      | some aTup =>
        rw [hConsArgs] at hArgsMatch; rcases aTup with ⟨argKinds, _, _⟩; dsimp only at hArgsMatch
        simp only [Bool.and_eq_true] at hArgsMatch
        rcases hArgsMatch with ⟨hAllTargets, _⟩
        rcases wfConsumeOpnd_sound (fun _ hw => poolProv_of_noTok hw) hEnv hConsFn with
          ⟨_, _, _, _, _, _, hEnv0⟩
        rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv0 hConsArgs with
          ⟨argVals0, hEv0, hKS, hDisjA, hProvA, _, _⟩
        rw [hEvArgs] at hEv0; injection hEv0 with hEqA; subst argVals0
        have hEntryAll := Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hAllTargets hGetH
        have hLenKV := opndKindsSound_length hKS
        have hArB : Nat.beq hFun.arity argKinds.length = true := by
          have : hFun.arity = argKinds.length := by omega
          rw [this]; exact Nat.beq_refl _
        rw [hArB] at hEntryAll; simp only [↓reduceIte] at hEntryAll
        unfold wfDirectCallFun at hEntryAll
        simp only [Bool.and_eq_true] at hEntryAll
        rcases hEntryAll with ⟨_, hEntryM⟩
        cases hEntryH : hFun.blocks.getNat hFun.entry with
        | none => rw [hEntryH] at hEntryM; nomatch hEntryM
        | some entryBlk =>
          rw [hEntryH] at hEntryM; dsimp only at hEntryM; simp only [Bool.and_eq_true] at hEntryM
          have hWfFunH := wf_getFun hProg hGetH
          simp only [wfFun, Bool.and_eq_true] at hWfFunH
          have ⟨_, hTypedH⟩ := callArgsCompatible_sound hWfTypes hWfFunH.1.1.1.1 hKS hEntryM.1
          refine ⟨hDisjA, ?_, listPool_of_elemProv hProvA⟩
          unfold fnArgsTokTyped; rw [hGetH]; dsimp only; rw [hEntryH]; dsimp only
          exact fun _ => hTypedH
  | @stepCallInd g hFid b atIdx np nr d rtDead fuel env fnOpnd argOpnds resTys rest tr tr' argVals resVals
      _ hEvFn hEvArgs hRun hLenEq ih =>
    rcases ih with ⟨gFun, sitesMap, blk, slotTys, isLin, liveLin, wfDead,
                    hGetG, hSites, hGetBlk, hWfTypes, hNp, hDepthFit, hEnv, hSync, hWfI⟩
    dsimp only [wfInsts] at hWfI; simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨_, hFnMatch⟩
    cases hConsFn : wfConsumeOpnd p gFun.spec.types np nr slotTys isLin false liveLin wfDead fnOpnd with
    | none => rw [hConsFn] at hFnMatch; nomatch hFnMatch
    | some fTup =>
      rw [hConsFn] at hFnMatch; rcases fTup with ⟨_, live0, dead0⟩; dsimp only at hFnMatch
      simp only [Bool.and_eq_true] at hFnMatch
      rcases hFnMatch with ⟨_, hArgsMatch⟩
      cases hConsArgs : wfConsumeOpnds p gFun.spec.types np nr slotTys isLin false live0 dead0 argOpnds with
      | none => rw [hConsArgs] at hArgsMatch; nomatch hArgsMatch
      | some aTup =>
        rw [hConsArgs] at hArgsMatch; rcases aTup with ⟨argKinds, live1, wfDead1⟩; dsimp only at hArgsMatch
        simp only [Bool.and_eq_true] at hArgsMatch
        rcases hArgsMatch with ⟨hAllTargets, hBindCont⟩
        rcases wfConsumeOpnd_sound (fun _ hw => poolProv_of_noTok hw) hEnv hConsFn with
          ⟨_, _, _, _, _, _, hEnv0⟩
        rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv0 hConsArgs with
          ⟨argVals0, hEv0, hKS, hDisjA, hProvA, _, hEnv1⟩
        rw [hEvArgs] at hEv0; injection hEv0 with hEqA; subst argVals0
        have hSync0 := DeadSync_consumeOpnd hSync hConsFn
        have hSync1 := DeadSync_consumeOpnds hSync0 hConsArgs
        have hWfDC : wfDirectCall p gFun.spec hFid argKinds resTys = true := by
          cases hFuel : fuel with
          | zero => rw [hFuel] at hRun; nomatch hRun
          | succ n' =>
            have hRun' := hRun
            rw [hFuel] at hRun'
            unfold run_fun at hRun'
            simp only [runCore_succ, runStep] at hRun'
            cases hGetH : p.funs.get hFid with
            | none => rw [hGetH] at hRun'; nomatch hRun'
            | some hFun =>
              rw [hGetH] at hRun'; dsimp only at hRun'
              cases hAr : Nat.beq argVals.length hFun.arity with
              | false => rw [hAr] at hRun'; nomatch hRun'
              | true =>
                have hEntryAll := Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hAllTargets hGetH
                have hLenKV := opndKindsSound_length hKS
                have hArEq : hFun.arity = argKinds.length := by
                  have := Nat.eq_of_beq_eq_true hAr; omega
                have hArB : Nat.beq hFun.arity argKinds.length = true := by
                  rw [hArEq]; exact Nat.beq_refl _
                rw [hArB] at hEntryAll; simp only [↓reduceIte] at hEntryAll
                unfold wfDirectCall; rw [hGetH]; exact hEntryAll
        dsimp only [countBlockRes] at hDepthFit
        exact wfDirectCall_step_cfgInv hProg hKeepsPool hGetG hSites hGetBlk hWfTypes hNp
          hDepthFit hWfDC hKS hDisjA hProvA (hEnv1.mapReserved (fun _ h => Or.inr h))
          hSync1 hBindCont hRun hLenEq
  | termJump _ hGetG hGetBlk hTerm hEv ih =>
    rcases ih with ⟨gFun0, _, blk0, slotTys, isLin, liveLin, wfDead,
                    hGetG0, _, hGetBlk0, _, _, _, hEnv, _, hWfI⟩
    rw [hGetG] at hGetG0; injection hGetG0 with h1; subst gFun0
    rw [hGetBlk] at hGetBlk0; injection hGetBlk0 with h2; subst blk0
    dsimp only [wfInsts] at hWfI; rw [hTerm] at hWfI; dsimp only [wfTerm] at hWfI
    exact wfEdge_cfgInv hGetG hEnv hWfI hEv
  | termBranchTrue _ hGetG hGetBlk hTerm hEvC hEvE ih =>
    rcases ih with ⟨gFun0, _, blk0, slotTys, isLin, liveLin, wfDead,
                    hGetG0, _, hGetBlk0, _, _, _, hEnv, _, hWfI⟩
    rw [hGetG] at hGetG0; injection hGetG0 with h1; subst gFun0
    rw [hGetBlk] at hGetBlk0; injection hGetBlk0 with h2; subst blk0
    dsimp only [wfInsts] at hWfI; rw [hTerm] at hWfI; dsimp only [wfTerm] at hWfI
    cases hC : wfConsumeOpnd p _ _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hC] at hWfI; nomatch hWfI
    | some tup =>
      rw [hC] at hWfI; rcases tup with ⟨_, l0, d0⟩; dsimp only at hWfI
      simp only [Bool.and_eq_true] at hWfI
      rcases wfConsumeOpnd_sound (fun _ hw => poolProv_of_noTok hw) hEnv hC with
        ⟨_, _, _, _, _, _, hEnv0⟩
      exact wfEdge_cfgInv hGetG hEnv0 hWfI.1.2 hEvE
  | termBranchFalse _ hGetG hGetBlk hTerm hEvC hEvE ih =>
    rcases ih with ⟨gFun0, _, blk0, slotTys, isLin, liveLin, wfDead,
                    hGetG0, _, hGetBlk0, _, _, _, hEnv, _, hWfI⟩
    rw [hGetG] at hGetG0; injection hGetG0 with h1; subst gFun0
    rw [hGetBlk] at hGetBlk0; injection hGetBlk0 with h2; subst blk0
    dsimp only [wfInsts] at hWfI; rw [hTerm] at hWfI; dsimp only [wfTerm] at hWfI
    cases hC : wfConsumeOpnd p _ _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hC] at hWfI; nomatch hWfI
    | some tup =>
      rw [hC] at hWfI; rcases tup with ⟨_, l0, d0⟩; dsimp only at hWfI
      simp only [Bool.and_eq_true] at hWfI
      rcases wfConsumeOpnd_sound (fun _ hw => poolProv_of_noTok hw) hEnv hC with
        ⟨_, _, _, _, _, _, hEnv0⟩
      exact wfEdge_cfgInv hGetG hEnv0 hWfI.2 hEvE
  | termSwitchCase _ hGetG hGetBlk hTerm hEvS _ hCaseGet hEvE ih =>
    rcases ih with ⟨gFun0, _, blk0, slotTys, isLin, liveLin, wfDead,
                    hGetG0, _, hGetBlk0, _, _, _, hEnv, _, hWfI⟩
    rw [hGetG] at hGetG0; injection hGetG0 with h1; subst gFun0
    rw [hGetBlk] at hGetBlk0; injection hGetBlk0 with h2; subst blk0
    dsimp only [wfInsts] at hWfI; rw [hTerm] at hWfI; dsimp only [wfTerm] at hWfI
    cases hS : wfConsumeOpnd p _ _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hS] at hWfI; nomatch hWfI
    | some tup =>
      rw [hS] at hWfI; rcases tup with ⟨_, l0, d0⟩; dsimp only at hWfI
      simp only [Bool.and_eq_true] at hWfI
      rcases wfConsumeOpnd_sound (fun _ hw => poolProv_of_noTok hw) hEnv hS with
        ⟨_, _, _, _, _, _, hEnv0⟩
      have hWfE := Tree.all_of_getNat
        (p := fun _ e0 => wfEdge p _ _ _ slotTys isLin l0 d0 e0) hWfI.2 hCaseGet
      exact wfEdge_cfgInv hGetG hEnv0 hWfE hEvE
  | termSwitchDflt _ hGetG hGetBlk hTerm hEvS _ _ hEvE ih =>
    rcases ih with ⟨gFun0, _, blk0, slotTys, isLin, liveLin, wfDead,
                    hGetG0, _, hGetBlk0, _, _, _, hEnv, _, hWfI⟩
    rw [hGetG] at hGetG0; injection hGetG0 with h1; subst gFun0
    rw [hGetBlk] at hGetBlk0; injection hGetBlk0 with h2; subst blk0
    dsimp only [wfInsts] at hWfI; rw [hTerm] at hWfI; dsimp only [wfTerm] at hWfI
    cases hS : wfConsumeOpnd p _ _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hS] at hWfI; nomatch hWfI
    | some tup =>
      rw [hS] at hWfI; rcases tup with ⟨_, l0, d0⟩; dsimp only at hWfI
      simp only [Bool.and_eq_true] at hWfI
      rcases wfConsumeOpnd_sound (fun _ hw => poolProv_of_noTok hw) hEnv hS with
        ⟨_, _, _, _, _, _, hEnv0⟩
      exact wfEdge_cfgInv hGetG hEnv0 hWfI.1.2 hEvE
  | termTailCallDirect _ hGetG hGetBlk hTerm hEv ih =>
    rcases ih with ⟨gFun0, _, blk0, slotTys, isLin, liveLin, wfDead,
                    hGetG0, _, hGetBlk0, hWfTypes, _, _, hEnv, _, hWfI⟩
    rw [hGetG] at hGetG0; injection hGetG0 with h1; subst gFun0
    rw [hGetBlk] at hGetBlk0; injection hGetBlk0 with h2; subst blk0
    dsimp only [wfInsts] at hWfI; rw [hTerm] at hWfI; dsimp only [wfTerm] at hWfI
    simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨⟨_, _⟩, hConsMatch⟩
    cases hCons : wfConsumeOpnds p _ _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hCons] at hConsMatch; nomatch hConsMatch
    | some tup =>
      rw [hCons] at hConsMatch; rcases tup with ⟨argKinds, _, _⟩; dsimp only at hConsMatch
      simp only [Bool.and_eq_true] at hConsMatch
      rcases hConsMatch with ⟨_, hCalleeWf⟩
      rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv hCons with
        ⟨callArgs0, hEv0, hKS, hDisjA, hProvA, _, _⟩
      rw [hEv] at hEv0; injection hEv0 with hEqA; subst callArgs0
      cases hGetH : p.funs.get _ with
      | none => rw [hGetH] at hCalleeWf; nomatch hCalleeWf
      | some hFun =>
        rw [hGetH] at hCalleeWf; dsimp only at hCalleeWf
        simp only [Bool.and_eq_true] at hCalleeWf
        rcases hCalleeWf with ⟨⟨_, _⟩, hEntryM⟩
        cases hEntryH : hFun.blocks.getNat hFun.entry with
        | none => rw [hEntryH] at hEntryM; nomatch hEntryM
        | some entryBlk =>
          rw [hEntryH] at hEntryM; dsimp only at hEntryM
          have hWfFunH := wf_getFun hProg hGetH
          simp only [wfFun, Bool.and_eq_true] at hWfFunH
          have ⟨_, hTypedH⟩ := callArgsCompatible_sound hWfTypes hWfFunH.1.1.1.1 hKS hEntryM
          refine ⟨hDisjA, ?_, listPool_of_elemProv hProvA⟩
          unfold fnArgsTokTyped; rw [hGetH]; dsimp only; rw [hEntryH]; dsimp only
          exact fun _ => hTypedH

/-- **Token Disjointness Theorem (`wf_tokens_disjoint`)**:
    For every well-formed Core function `wf p f = true` under any token-respecting world
    oracle `Wo.keepsExt p.externs`, starting from any token-typed, pairwise-disjoint entry
    arguments `args`, every live value set `liveVals` at every reachable program point
    (`ReachableLive p f args tr0 liveVals`) has pairwise-disjoint token footprints
    (`valsDisjoint liveVals`). -/
theorem wf_tokens_disjoint {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {f : FunId}
    {args : List Val} {tr0 : CoreTrace}
    (hWf : wf p f = true)
    (hKeeps : Wo.keepsExt p.externs)
    (hTyped : fnArgsTokTyped p f args)
    (hDisj : valsDisjoint args) :
    ∀ {liveVals : List Val},
      ReachableLive p f args tr0 liveVals →
      valsDisjoint liveVals := by
  intro liveVals hLive
  cases hLive with
  | atCall hR =>
    exact (ReachableCfg_inv hWf hKeeps hTyped hDisj hR).1
  | atBlock hR =>
    rcases ReachableCfg_inv hWf hKeeps hTyped hDisj hR with ⟨_, _, _, _, hD, _, _⟩
    exact hD
  | atInstsEnv hR =>
    rcases ReachableCfg_inv hWf hKeeps hTyped hDisj hR with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hEnv, hSync, _⟩
    exact collectLiveSlots_disjoint hEnv hSync
  | atOpArgs hR hEv =>
    rcases ReachableCfg_inv hWf hKeeps hTyped hDisj hR with
      ⟨gFun, _, _, slotTys, isLin, liveLin, wfDead, _, _, _, _, _, _, hEnv, _, hWfI⟩
    dsimp only [wfInsts] at hWfI; simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨_, hConsMatch⟩
    cases hCons : wfConsumeOpnds p gFun.spec.types _ _ slotTys isLin _ liveLin wfDead _ with
    | none => rw [hCons] at hConsMatch; nomatch hConsMatch
    | some tup =>
      rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv hCons with
        ⟨vs0, hEv0, _, hD, _, _, _⟩
      rw [hEv] at hEv0; injection hEv0 with hEq; subst vs0; exact hD
  | atCallArgs hR hEv =>
    rcases ReachableCfg_inv hWf hKeeps hTyped hDisj hR with
      ⟨gFun, _, _, slotTys, isLin, liveLin, wfDead, _, _, _, _, _, _, hEnv, _, hWfI⟩
    dsimp only [wfInsts] at hWfI; simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨_, hConsMatch⟩
    cases hCons : wfConsumeOpnds p gFun.spec.types _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hCons] at hConsMatch; nomatch hConsMatch
    | some tup =>
      rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv hCons with
        ⟨vs0, hEv0, _, hD, _, _, _⟩
      rw [hEv] at hEv0; injection hEv0 with hEq; subst vs0; exact hD
  | atCallIndArgs hR hEv =>
    rcases ReachableCfg_inv hWf hKeeps hTyped hDisj hR with
      ⟨gFun, _, _, slotTys, isLin, liveLin, wfDead, _, _, _, _, _, _, hEnv, _, hWfI⟩
    dsimp only [wfInsts] at hWfI; simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨_, hFnMatch⟩
    cases hConsFn : wfConsumeOpnd p gFun.spec.types _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hConsFn] at hFnMatch; nomatch hFnMatch
    | some fTup =>
      rw [hConsFn] at hFnMatch; rcases fTup with ⟨_, live0, dead0⟩; dsimp only at hFnMatch
      simp only [Bool.and_eq_true] at hFnMatch
      rcases hFnMatch with ⟨_, hArgsMatch⟩
      cases hConsArgs : wfConsumeOpnds p gFun.spec.types _ _ slotTys isLin false live0 dead0 _ with
      | none => rw [hConsArgs] at hArgsMatch; nomatch hArgsMatch
      | some aTup =>
        rcases wfConsumeOpnd_sound (fun _ hw => poolProv_of_noTok hw) hEnv hConsFn with
          ⟨_, _, _, _, _, _, hEnv0⟩
        rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv0 hConsArgs with
          ⟨vs0, hEv0, _, hD, _, _, _⟩
        rw [hEv] at hEv0; injection hEv0 with hEq; subst vs0; exact hD
  | atReturn hR hGetG hGetBlk hTerm hEv =>
    rcases ReachableCfg_inv hWf hKeeps hTyped hDisj hR with
      ⟨gFun0, _, blk0, slotTys, isLin, liveLin, wfDead, hGetG0, _, hGetBlk0, _, _, _, hEnv, _, hWfI⟩
    rw [hGetG] at hGetG0; injection hGetG0 with h1; subst gFun0
    rw [hGetBlk] at hGetBlk0; injection hGetBlk0 with h2; subst blk0
    dsimp only [wfInsts] at hWfI; rw [hTerm] at hWfI; dsimp only [wfTerm] at hWfI
    cases hCons : wfConsumeOpnds p _ _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hCons] at hWfI; nomatch hWfI
    | some tup =>
      rcases wfConsumeOpnds_sound (fun _ hw => poolProv_of_noTok hw) hEnv hCons with
        ⟨vs0, hEv0, _, hD, _, _, _⟩
      rw [hEv] at hEv0; injection hEv0 with hEq; subst vs0; exact hD
  | @atTailExtern g gFun eid sig b atIdx np nr d rtDead blk env argOpnds callArgs tr
      hR hGetG hGetBlk hTerm _ hGetE _ =>
    rcases ReachableCfg_inv hWf hKeeps hTyped hDisj hR with
      ⟨gFun0, _, blk0, slotTys, isLin, liveLin, wfDead, hGetG0, _, hGetBlk0, _, _, _, _, _, hWfI⟩
    rw [hGetG] at hGetG0; injection hGetG0 with h1; subst gFun0
    rw [hGetBlk] at hGetBlk0; injection hGetBlk0 with h2; subst blk0
    dsimp only [wfInsts] at hWfI; rw [hTerm] at hWfI; dsimp only [wfTerm] at hWfI
    simp only [Bool.and_eq_true] at hWfI
    rcases hWfI with ⟨⟨_, _⟩, hConsMatch⟩
    cases hCons : wfConsumeOpnds p _ _ _ slotTys isLin false liveLin wfDead _ with
    | none => rw [hCons] at hConsMatch; nomatch hConsMatch
    | some tup =>
      rw [hCons] at hConsMatch; rcases tup with ⟨_, _, _⟩; dsimp only at hConsMatch
      simp only [Bool.and_eq_true] at hConsMatch
      rcases hConsMatch with ⟨_, hCalleeWf⟩
      rw [hGetE] at hCalleeWf; dsimp only at hCalleeWf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCalleeWf
      have hKeepsE := hKeeps (listValAddr args) tr eid sig callArgs hGetE
      simp only [hCalleeWf.1, Bool.false_eq_true, ↓reduceIte] at hKeepsE
      exact (listNoTok_disjoint hKeepsE).1

/-- Specialization of `wf_tokens_disjoint` for token-free initial entry arguments
    (e.g. `main` or pure scalar entry points). -/
theorem wf_tokens_disjoint_noTokArgs {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {f : FunId}
    {args : List Val} {tr0 : CoreTrace}
    (hWf : wf p f = true)
    (hKeeps : Wo.keepsExt p.externs)
    (hNoTok : ∀ v ∈ args, valHasTokBool v = false) :
    ∀ {liveVals : List Val},
      ReachableLive p f args tr0 liveVals →
      valsDisjoint liveVals := by
  intro liveVals hLive
  have hTyped : fnArgsTokTyped p f args := by
    unfold fnArgsTokTyped
    cases hGF : p.funs.get f with
    | none => trivial
    | some fd =>
      dsimp only
      cases hGB : fd.blocks.getNat fd.entry with
      | none => trivial
      | some entryBlk =>
        dsimp only
        exact fun hLen => valsListTokTyped_of_allNoTok hNoTok hLen
  exact wf_tokens_disjoint hWf hKeeps hTyped (listNoTok_disjoint hNoTok).1 hLive

end
end Pcb
