/-
  machine/lean/CoreMir.lean
  Tactile Machine Dialect-Pair Proofs (L6 `machine/lean`):
  MIR Dialect Semantics & `SymCorr (CoreD Wo X) (MirD Wo X)` Memory Bridge.:


  1. MIR dialect (`MirD Wo X`): 64-bit canonical machine words (`MirVal`), pointers,
     flat memory (`MirSt.mem`) + world trace (`CoreTrace`), region metadata, frozen bitset,
     and LIR-style register-type side table (`MirRegTy`, `MirFunSpec`).
  2. `DialectBoundary (MirD Wo X)` & `Composes (MirD Wo X)` (`compose_canonical`).
  3. Full `SymCorr (CoreD Wo X) (MirD Wo X)` (`corr_core_mir`) with machine-checked
     `sym_a_sound`, `sym_b_sound`, `repr_sound`, and `SimCoreMir: Checker (CoreD Wo X) (MirD Wo X)`.
  4. Memory bridge soundness theorems:
     - Loads from packed `RegionFacts` bit tests (`mir_load_region_fact_sound`);
     - Stores clearing kill-mask overlapping facts while verifying post-fixpoint `LiveSet`
       liveness (`mir_store_kill_mask_sound`, `mir_store_live_safe_sound`);
     - In-place `SetField`/`Update` and `&mut` calls via `Pcb.wf_tokens_disjoint`
       (`mir_inplace_setfield_sound`, `mir_inplace_update_sound`, `mir_mut_call_disjoint_sound`);
     - `SliceOf` with `Freeze`/`Thaw` token discipline (`mir_freeze_sliceof_thaw_sound`,
       `mir_frozen_write_refused`);
     - Calls with `MachIface` footprint frames (`mir_call_footprint_frame_sound`);
     - `NoTrap`-cited check dropping (`mir_notrap_drop_chk_sound`, `mir_notrap_drop_index_sound`,
       `mir_notrap_drop_update_sound`, `mir_notrap_sim_sound`).

  All definitions obey the kernel data rules, `numNested = 0`, zero `sorry`, zero `axiom`,
  zero `Classical`, zero `partial`/`unsafe`.
-/
import pcb.lean.Top

open Pcb

namespace Machine

noncomputable section

/-! ## 1. MIR Register Types Side Table, Values, Regions & State -/

/-- LIR-style MIR virtual-register type side table:
    keeps pointers apart from integers and records canonical word widths inside 64-bit registers. -/
inductive MirRegTy : Type where
  | UnitTy  : MirRegTy
  | BoolTy  : MirRegTy
  | Word    : W → MirRegTy
  | Ptr     : MirRegTy
  | FnPtr   : MirRegTy
  | Slice   : MirRegTy
  | AggSlot : Nat → MirRegTy   -- frame/aggregate slot byte size
  | ArrSlot : Nat → MirRegTy   -- array slot byte size
  | Erased  : MirRegTy         -- erased linear ghost token
  deriving DecidableEq, Repr

@[inline] def MirRegTy.beq : MirRegTy → MirRegTy → Bool
  | .UnitTy, .UnitTy | .BoolTy, .BoolTy | .Ptr, .Ptr | .FnPtr, .FnPtr
  | .Slice, .Slice | .Erased, .Erased => true
  | .Word w1, .Word w2 => W.beq w1 w2
  | .AggSlot s1, .AggSlot s2 | .ArrSlot s1, .ArrSlot s2 => Nat.beq s1 s2
  | _, _ => false

theorem MirRegTy.eq_of_beq {a b : MirRegTy} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> simp [MirRegTy.beq] at h ⊢
  · exact W.eq_of_beq h
  · exact h
  · exact h

/-- 64-bit canonical MIR values (`numNested = 0`).
    Scalar integers live in 64-bit words tagged by logical width `w`; pointers carry 64-bit
    addresses; frozen slices carry `(ptr, len)` fat pairs backed by token regions; linear
    tokens erase to `TokRef`. -/
inductive MirVal : Type where
  | Unit   : MirVal
  | Bool   : Bool → MirVal
  | Word64 : W → Nat → MirVal              -- 64-bit word holding logical `w`-bit value
  | Ptr    : Nat → MirVal                  -- 64-bit address
  | Fn     : FunId → MirVal                -- code symbol pointer
  | Agg    : Nat → ValRadix → MirVal       -- aggregate slot value
  | Arr    : ValRadix → MirVal             -- array / slice value
  | Slice  : Nat → Nat → ValRadix → MirVal -- `(ptr, len)` fat slice into a frozen token region
  | TokRef : Tok → MirVal                  -- erased runtime token carrying ghost region info

/-- Exact embedding of Core `Val` into `MirVal`. -/
@[inline] def embedCoreVal : Val → MirVal
  | .Unit      => .Unit
  | .Bool b    => .Bool b
  | .Word w n  => .Word64 w n
  | .Ptr p     => .Ptr p
  | .Fn fid    => .Fn fid
  | .Agg tg fs => .Agg tg fs
  | .Arr es    => .Arr es
  | .Tok t     => .TokRef t

/-- Exact projection from `MirVal` to Core `Val`. -/
@[inline] def projectMirVal : MirVal → Val
  | .Unit          => .Unit
  | .Bool b        => .Bool b
  | .Word64 w n    => .Word w n
  | .Ptr p         => .Ptr p
  | .Fn fid        => .Fn fid
  | .Agg tg fs     => .Agg tg fs
  | .Arr es        => .Arr es
  | .Slice _ _ es  => .Arr es
  | .TokRef t      => .Tok t

/-- Canonical value correspondence between Core `Val` and `MirVal`. -/
def mirValMatchesCore : Val → MirVal → Prop
  | .Unit, .Unit => True
  | .Bool b1, .Bool b2 => b1 = b2
  | .Word w1 n1, .Word64 w2 n2 => w1 = w2 ∧ n1 = n2
  | .Ptr p1, .Ptr p2 => p1 = p2
  | .Fn f1, .Fn f2 => f1 = f2
  | .Agg tg1 fs1, .Agg tg2 fs2 => tg1 = tg2 ∧ fs1 = fs2
  | .Arr es1, .Arr es2 => es1 = es2
  | .Arr es1, .Slice _ len es2 => es1 = es2 ∧ len = es1.size
  | .Tok t1, .TokRef t2 => t1 = t2
  | _, _ => False

theorem mirValMatchesCore_embed (v : Val) : mirValMatchesCore v (embedCoreVal v) := by
  cases v <;> simp [embedCoreVal, mirValMatchesCore]

theorem projectMirVal_embed (v : Val) : projectMirVal (embedCoreVal v) = v := by
  cases v <;> rfl

theorem projectMirVal_eq_of_matches {vA : Val} {vB : MirVal}
    (h : mirValMatchesCore vA vB) : projectMirVal vB = vA := by
  cases vA <;> cases vB <;> simp [mirValMatchesCore, projectMirVal] at h ⊢
  · exact h.symm
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact h.symm
  · exact h.1.symm
  · exact h.symm
  · exact h.symm
  · exact h.symm

theorem listProject_eq_of_matches :
    ∀ {as_ : List Val} {bs : List MirVal},
      ListRel2 mirValMatchesCore as_ bs → bs.map projectMirVal = as_
  | [], [], _ => rfl
  | _ :: _, [], h => False.elim h
  | [], _ :: _, h => False.elim h
  | a :: as_, b :: bs, ⟨hHead, hTail⟩ => by
    simp [projectMirVal_eq_of_matches hHead, listProject_eq_of_matches hTail]

theorem listMatches_embed :
    ∀ (vs : List Val), ListRel2 mirValMatchesCore vs (vs.map embedCoreVal)
  | [] => trivial
  | v :: vs => ⟨mirValMatchesCore_embed v, listMatches_embed vs⟩

theorem listMatches_det {as1 as2 : List Val} {bs : List MirVal}
    (h1 : ListRel2 mirValMatchesCore as1 bs)
    (h2 : ListRel2 mirValMatchesCore as2 bs) :
    as1 = as2 := by
  have e1 := listProject_eq_of_matches h1
  have e2 := listProject_eq_of_matches h2
  exact Eq.trans e1.symm e2

/-- Region descriptor in MIR memory: `(base, len, elemBytes)` for a linear token or frame slot. -/
structure MirRegion : Type where
  base      : Nat
  len       : Nat
  elemBytes : Nat := 8
  deriving DecidableEq, Repr

/-- Half-open address membership `addr ∈ [r.base, r.base + r.len)`. -/
@[inline] def MirRegion.contains (r : MirRegion) (addr : Nat) : Bool :=
  Nat.ble r.base addr && natBlt addr (r.base + r.len)

/-- Two regions overlap iff their half-open address intervals intersect. -/
@[inline] def MirRegion.overlaps (r1 r2 : MirRegion) : Bool :=
  natBlt 0 r1.len && natBlt 0 r2.len &&
  natBlt r1.base (r2.base + r2.len) && natBlt r2.base (r1.base + r1.len)

theorem MirRegion.disjoint_of_overlaps_false {r1 r2 : MirRegion}
    (hNo : r1.overlaps r2 = false) (addr : Nat)
    (h1 : r1.contains addr = true) : r2.contains addr = false := by
  unfold MirRegion.contains at h1 ⊢
  simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true] at h1
  unfold MirRegion.overlaps at hNo
  cases h2 : (Nat.ble r2.base addr && natBlt addr (r2.base + r2.len)) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true] at h2
    have hL1 : natBlt 0 r1.len = true := natBlt_eq_true.mpr (by omega)
    have hL2 : natBlt 0 r2.len = true := natBlt_eq_true.mpr (by omega)
    have hO1 : natBlt r1.base (r2.base + r2.len) = true := natBlt_eq_true.mpr (by omega)
    have hO2 : natBlt r2.base (r1.base + r1.len) = true := natBlt_eq_true.mpr (by omega)
    rw [hL1, hL2, hO1, hO2] at hNo
    nomatch hNo

/-- Flat MIR cell memory backed by a total address-to-value map plus O(log_16 N) `Radix`
    region descriptors, logical region values, packed `Nat` frozen-token bitset, and `CoreTrace`. -/
structure MirSt : Type where
  mem       : Nat → Option Val       -- flat memory cells indexed by address
  regions   : Radix MirRegion        -- token/slot region descriptors indexed by region bit
  regionVal : Nat → Option Val       -- tracked logical Core value per region bit
  frozen    : Nat := 0               -- packed `Nat` bitset of currently frozen token regions
  trace     : CoreTrace := []        -- world interaction trace matching Core's `CoreTrace`

/-- Initial empty MIR state with trace `tr`. -/
@[inline] def MirSt.ofTrace (tr : CoreTrace) : MirSt :=
  { mem := fun _ => none, regions := .empty, regionVal := fun _ => none, frozen := 0, trace := tr }

/-- Update a single memory address in `MirSt`. -/
@[inline] def MirSt.writeCell (st : MirSt) (addr : Nat) (v : Val) : MirSt :=
  { st with mem := fun a => if Nat.beq a addr then some v else st.mem a }

theorem MirSt.writeCell_self (st : MirSt) (addr : Nat) (v : Val) :
    (st.writeCell addr v).mem addr = some v := by
  simp [MirSt.writeCell]

theorem MirSt.writeCell_ne (st : MirSt) {addr a : Nat} (v : Val) (hne : a ≠ addr) :
    (st.writeCell addr v).mem a = st.mem a := by
  unfold MirSt.writeCell; dsimp only
  have hFalse : Nat.beq a addr = false := by
    cases h : Nat.beq a addr with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true h) hne
  rw [hFalse]; rfl

/-- MIR function specification carrying the LIR register-type side table and `MachIface` metadata. -/
structure MirFunSpec : Type where
  arity      : Nat
  retArity   : Nat
  regTys     : Radix MirRegTy
  preClauses : List Clause := []
  footprint  : Nat := 0
  stackBytes : Nat := 0

/-! ## 2. MIR Operations & Dialect (`MirD Wo X`) -/

/-- MIR operations: 64-bit word ops, checked/wrapping arithmetic, comparisons, conversions,
    memory loads/stores, in-place aggregate/array updates, frozen slices, token ops, and ext-ops. -/
inductive MirOp : Type where
  | Wrap      : Bin → W → PrimKey → MirOp
  | Chk       : Bin → Sg → W → MirOp
  | Cmp       : CmpRel → Sg → W → MirOp
  | Widen     : Sg → W → W → MirOp
  | Trunc     : W → W → MirOp
  | Narrow    : Sg → W → Sg → W → MirOp
  | Not       : W → MirOp
  | BNot      : MirOp
  | Select    : MirOp
  | Make      : Nat → Nat → MirOp
  | Get       : Nat → MirOp
  | Take      : Nat → MirOp
  | Tag       : MirOp
  | SetField  : Nat → MirOp
  | ArrSplat  : Nat → MirOp
  | Index     : MirOp
  | IndexU    : MirOp
  | Update    : MirOp
  | UpdateU   : MirOp
  | Len       : MirOp
  | SubSlice  : MirOp
  | Load      : Nat → MirOp
  | Store     : Nat → MirOp
  | PtrAdd    : Nat → MirOp
  | TokOp     : TokPrim → MirOp
  | SliceOf   : Nat → MirOp
  | FnRef     : FunId → MirOp
  | Ext       : OpKey → MirOp
  deriving DecidableEq, Repr

/-- Direct flat single-level structural equality on `MirOp` (zero `.match_1`, zero `decide`). -/
def MirOp.beq (a b : MirOp) : Bool :=
  match a with
  | .Wrap b1 w1 pk1 => match b with | .Wrap b2 w2 pk2 => Bin.beq b1 b2 && W.beq w1 w2 && PrimKey.beq pk1 pk2 | _ => false
  | .Chk b1 sg1 w1 => match b with | .Chk b2 sg2 w2 => Bin.beq b1 b2 && Sg.beq sg1 sg2 && W.beq w1 w2 | _ => false
  | .Cmp r1 sg1 w1 => match b with | .Cmp r2 sg2 w2 => CmpRel.beq r1 r2 && Sg.beq sg1 sg2 && W.beq w1 w2 | _ => false
  | .Widen sg1 f1 t1 => match b with | .Widen sg2 f2 t2 => Sg.beq sg1 sg2 && W.beq f1 f2 && W.beq t1 t2 | _ => false
  | .Trunc f1 t1 => match b with | .Trunc f2 t2 => W.beq f1 f2 && W.beq t1 t2 | _ => false
  | .Narrow sf1 wf1 st1 wt1 => match b with | .Narrow sf2 wf2 st2 wt2 => Sg.beq sf1 sf2 && W.beq wf1 wf2 && Sg.beq st1 st2 && W.beq wt1 wt2 | _ => false
  | .Not w1 => match b with | .Not w2 => W.beq w1 w2 | _ => false
  | .BNot => match b with | .BNot => true | _ => false
  | .Select => match b with | .Select => true | _ => false
  | .Make ty1 tg1 => match b with | .Make ty2 tg2 => Nat.beq ty1 ty2 && Nat.beq tg1 tg2 | _ => false
  | .Get i1 => match b with | .Get i2 => Nat.beq i1 i2 | _ => false
  | .Take i1 => match b with | .Take i2 => Nat.beq i1 i2 | _ => false
  | .Tag => match b with | .Tag => true | _ => false
  | .SetField i1 => match b with | .SetField i2 => Nat.beq i1 i2 | _ => false
  | .ArrSplat i1 => match b with | .ArrSplat i2 => Nat.beq i1 i2 | _ => false
  | .Index => match b with | .Index => true | _ => false
  | .IndexU => match b with | .IndexU => true | _ => false
  | .Update => match b with | .Update => true | _ => false
  | .UpdateU => match b with | .UpdateU => true | _ => false
  | .Len => match b with | .Len => true | _ => false
  | .SubSlice => match b with | .SubSlice => true | _ => false
  | .Load i1 => match b with | .Load i2 => Nat.beq i1 i2 | _ => false
  | .Store i1 => match b with | .Store i2 => Nat.beq i1 i2 | _ => false
  | .PtrAdd i1 => match b with | .PtrAdd i2 => Nat.beq i1 i2 | _ => false
  | .TokOp tp1 => match b with | .TokOp tp2 => TokPrim.beq tp1 tp2 | _ => false
  | .SliceOf i1 => match b with | .SliceOf i2 => Nat.beq i1 i2 | _ => false
  | .FnRef f1 => match b with | .FnRef f2 => FunId.beq f1 f2 | _ => false
  | .Ext k1 => match b with | .Ext k2 => OpKey.beq k1 k2 | _ => false

theorem MirOp.eq_of_beq {a b : MirOp} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> simp only [MirOp.beq, Bool.and_eq_true, Nat.beq_eq] at h ⊢
  all_goals try contradiction
  all_goals try rfl
  · rw [Bin.eq_of_beq h.1.1, W.eq_of_beq h.1.2, PrimKey.eq_of_beq h.2]
  · rw [Bin.eq_of_beq h.1.1, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [CmpRel.eq_of_beq h.1.1, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [Sg.eq_of_beq h.1.1, W.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [W.eq_of_beq h.1, W.eq_of_beq h.2]
  · rw [Sg.eq_of_beq h.1.1.1, W.eq_of_beq h.1.1.2, Sg.eq_of_beq h.1.2, W.eq_of_beq h.2]
  · rw [W.eq_of_beq h]
  · rw [h.1, h.2]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [TokPrim.eq_of_beq h]
  · rw [h]
  · rw [FunId.eq_of_beq h]
  · rw [OpKey.eq_of_beq h]

/-- Map every `MirOp` into its corresponding Core operation kernel semantics. -/
@[inline] def mirOpToCoreOp : MirOp → CoreOp
  | .Wrap b w pk          => .Wrap b w pk
  | .Chk b sg w           => .Chk b sg w
  | .Cmp rel sg w         => .Cmp rel sg w
  | .Widen sg w1 w2       => .Widen sg w1 w2
  | .Trunc w1 w2          => .Trunc w1 w2 (.ArithWrap .Add .U w2)
  | .Narrow sf wf st wt   => .Narrow sf wf st wt
  | .Not w                => .Not w
  | .BNot                 => .BNot
  | .Select               => .Select
  | .Make ty tg           => .Make ty tg
  | .Get idx              => .Get idx
  | .Take idx             => .Take idx
  | .Tag                  => .Tag
  | .SetField idx         => .SetField idx
  | .ArrSplat n           => .ArrSplat n
  | .Index                => .Index
  | .IndexU               => .IndexU (.ArithWrap .Add .U .W64)
  | .Update               => .Update
  | .UpdateU              => .UpdateU (.ArithWrap .Add .U .W64)
  | .Len                  => .Len
  | .SubSlice             => .SubSlice
  | .Load ty              => .Load ty
  | .Store ty             => .Store ty
  | .PtrAdd ty            => .PtrAdd ty
  | .TokOp tp             => .TokOp tp
  | .SliceOf ty           => .SliceOf ty
  | .FnRef fid            => .FnRef fid
  | .Ext k                => .Ext k

/-- Direct flat mapping from `MirOp` into `Pcb.SymOp` (zero `CoreOp` allocation). -/
def mirOpToSymOp : MirOp → SymOp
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
  | .Trunc w1 w2 => .Trunc w1 w2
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
  | .Index | .IndexU => .Elem
  | .Update | .UpdateU => .ElemUpd
  | .Len => .Len
  | .SubSlice => .SubSlice
  | .Load ty => .Load ty
  | .Store ty => .Store ty
  | .PtrAdd ty => .PtrAdd ty
  | .TokOp tp => .TokOp tp
  | .SliceOf ty => .SliceOf ty
  | .FnRef fid => .FnRef fid
  | .Ext k => .Ext k

theorem mirOpToSymOp_eq_core (op : MirOp) : mirOpToSymOp op = coreOpToSymOp (mirOpToCoreOp op) := by
  cases op <;> rfl

/-- Operational step of one MIR instruction over `MirVal` and `MirSt`.
    - `Store` writes directly to `st.mem` in place while preserving `st.trace`;
    - `SliceOf` creates a zero-copy fat `(ptr, len)` slice view of a frozen token region;
    - Every other MIR op evaluates its 64-bit word/aggregate semantics cleanly in place. -/
def mirStepOp (X : Exts) (op : MirOp) (args : List MirVal) (st : MirSt) : Step MirVal MirSt :=
  match op with
  | .Store reqTy =>
    match args with
    | [.Ptr p, v, .TokRef (.Cells base elemTy cells)] =>
      let cv := projectMirVal v
      if Nat.beq reqTy elemTy && Nat.ble base p && natBlt (p - base) cells.size then
        match cells.get (p - base) with
        | some .none =>
          match cells.upd (p - base) (.some cv) with
          | some cells' => .Next [.TokRef (.Cells base elemTy cells')] (st.writeCell p cv)
          | none => .Stuck
        | some (.some oldV) =>
          if valHasTokBool oldV then .Stuck
          else match cells.upd (p - base) (.some cv) with
               | some cells' => .Next [.TokRef (.Cells base elemTy cells')] (st.writeCell p cv)
               | none => .Stuck
        | _ => .Stuck
      else .Stuck
    | _ => .Stuck
  | .SliceOf reqTy =>
    match args with
    | [.Ptr p, .TokRef (.Cells base elemTy cells)] =>
      if Nat.beq reqTy elemTy && Nat.beq p base then
        match freezeCellsToSliceAux cells (Radix.depthFor cells.size) cells.size .empty with
        | some rad =>
          let vr := ValRadix.ofRadix rad
          .Next [.Slice p vr.size vr, .TokRef (.Cells base elemTy cells)] st
        | none => .Stuck
      else .Stuck
    | _ => .Stuck
  | _ =>
    match coreStepOp X { op := mirOpToCoreOp op, tag := .AggMake } (args.map projectMirVal) st.trace with
    | .Next outs _ => .Next (outs.map embedCoreVal) st
    | .Trap k      => .Trap k
    | .Exhausted   => .Exhausted
    | .Stuck       => .Stuck

/-- The MIR dialect (`MirD Wo X`):
    64-bit `MirVal`s, flat memory + trace `MirSt`, `MirOp`, `MirRegTy`, `MirFunSpec`. -/
@[reducible] def MirD (Wo : Oracle) (X : Exts) : Dialect where
  Val      := MirVal
  St       := MirSt
  Op       := MirOp
  Ty       := MirRegTy
  Spec     := MirFunSpec
  op       := mirStepOp X
  test     := fun v => match v with | .Bool b => some b | _ => none
  key      := fun v => match v with | .Word64 _ n => some n | .Agg tg _ => some tg | _ => none
  fnTarget := fun v => match v with | .Fn fid => some fid | _ => none
  extCall  := fun eid args st =>
    let cArgs := args.map projectMirVal
    let ans := Wo.answer st.trace eid cArgs
    let ev : TraceEvent := { ext := eid, args := Vals.ofList cArgs, answer := Vals.ofList ans }
    .Next (ans.map embedCoreVal) { st with trace := st.trace ++ [ev] }

/-! ## 3. `DialectBoundary (MirD Wo X)` & `Composes (MirD Wo X)` -/

/-- Footprint-frame preservation between entry state `st0` and return state `st1`:
    every memory region bit `r` outside `footprint` keeps its backing cells unchanged. -/
def MirFootprintFrame (footprint : Nat) (st0 st1 : MirSt) : Prop :=
  ∀ (rBit : Nat) (reg : MirRegion),
    bitsTest footprint rBit = false →
    st0.regions.get rBit = some reg →
    ∀ addr, reg.contains addr = true → st1.mem addr = st0.mem addr

theorem MirFootprintFrame.refl (fp : Nat) (st : MirSt) : MirFootprintFrame fp st st :=
  fun _ _ _ _ _ _ => rfl

theorem MirFootprintFrame.trans {fp : Nat} {s0 s1 s2 : MirSt}
    (h01 : MirFootprintFrame fp s0 s1)
    (h12 : MirFootprintFrame fp s1 s2)
    (hRegEq : ∀ rBit, bitsTest fp rBit = false → s1.regions.get rBit = s0.regions.get rBit) :
    MirFootprintFrame fp s0 s2 := by
  intro rBit reg hOut hGet0 addr hIn
  have hGet1 : s1.regions.get rBit = some reg := by rw [hRegEq rBit hOut]; exact hGet0
  exact Eq.trans (h12 rBit reg hOut hGet1 addr hIn) (h01 rBit reg hOut hGet0 addr hIn)

/-- Canonical `DialectBoundary` instance for `MirD Wo X`. -/
instance mirDialectBoundary (Wo : Oracle) (X : Exts) : DialectBoundary (MirD Wo X) where
  req := fun spec args st => evalPreClauses spec.preClauses (args.map projectMirVal) st.trace
  entryRepr := fun i _ args st absArgs absTr =>
    ListRel2 mirValMatchesCore absArgs args ∧
    st.trace = absTr ∧
    args.length = i.arity ∧
    evalPreClauses i.preClauses absArgs absTr
  retRepr := fun i _ _ _ retVals st1 absRet absTr' =>
    ListRel2 mirValMatchesCore absRet retVals ∧
    st1.trace = absTr' ∧
    retVals.length = i.retArity
  mayExhaust := false
  specMatchesIface := fun fd fi =>
    fd.arity = fi.arity ∧ fd.spec.preClauses = fi.preClauses
  entry_implies_req := by
    intro fd fi _ args st absArgs tr ⟨_, hPreEq⟩ ⟨hRel, hTr, _, hPre⟩
    have hProj : args.map projectMirVal = absArgs := listProject_eq_of_matches hRel
    change evalPreClauses fd.spec.preClauses (args.map projectMirVal) st.trace
    rw [hPreEq, hProj, hTr]
    exact hPre

/-- **`Composes (MirD Wo X)` (`compose_canonical`)**:
    Proved once for MIR so any chain `Core -> MIR -> Target` composes canonically across `iface_rel`. -/
instance mirComposes (Wo : Oracle) (X : Exts) : Composes (MirD Wo X) :=
  Composes.ofRealizableDet (MirD Wo X)
    rfl
    (fun i _ absArgs tr hLen hPre =>
      ⟨absArgs.map embedCoreVal, MirSt.ofTrace tr,
        listMatches_embed absArgs, rfl, by simp [hLen], hPre⟩)
    (fun _ _ _ _ _ _ _ _ _ _ ⟨hR1, hT1, _⟩ ⟨hR2, hT2, _⟩ =>
      ⟨listMatches_det hR1 hR2, Eq.trans hT1.symm hT2⟩)

/-! ## 4. `SymCorr (CoreD Wo X) (MirD Wo X)` (`corr_core_mir`) -/

/-- Structural correspondence between Core `CoreOp` and lowered `MirOp`. -/
def coreMirOpMatch : CoreOp → MirOp → Bool
  | .Wrap b1 w1 pk1, .Wrap b2 w2 pk2 =>
    Bin.beq b1 b2 && W.beq w1 w2 && Bool.beq pk1.isSigned pk2.isSigned
  | .Chk b1 sg1 w1, .Chk b2 sg2 w2 => Bin.beq b1 b2 && Sg.beq sg1 sg2 && W.beq w1 w2
  | .Cmp r1 sg1 w1, .Cmp r2 sg2 w2 => CmpRel.beq r1 r2 && Sg.beq sg1 sg2 && W.beq w1 w2
  | .Widen sg1 f1 t1, .Widen sg2 f2 t2 => Sg.beq sg1 sg2 && W.beq f1 f2 && W.beq t1 t2
  | .Trunc f1 t1 _, .Trunc f2 t2 => W.beq f1 f2 && W.beq t1 t2
  | .Narrow sf1 wf1 st1 wt1, .Narrow sf2 wf2 st2 wt2 =>
    Sg.beq sf1 sf2 && W.beq wf1 wf2 && Sg.beq st1 st2 && W.beq wt1 wt2
  | .Not w1, .Not w2 => W.beq w1 w2
  | .BNot, .BNot | .Select, .Select | .Tag, .Tag
  | .Index, .Index | .IndexU _, .IndexU | .Update, .Update | .UpdateU _, .UpdateU
  | .Len, .Len | .SubSlice, .SubSlice => true
  | .Make ty1 tg1, .Make ty2 tg2 => Nat.beq ty1 ty2 && Nat.beq tg1 tg2
  | .Get i1, .Get i2 | .Take i1, .Take i2 | .SetField i1, .SetField i2
  | .ArrSplat i1, .ArrSplat i2 | .Load i1, .Load i2 | .Store i1, .Store i2
  | .PtrAdd i1, .PtrAdd i2 | .SliceOf i1, .SliceOf i2 => Nat.beq i1 i2
  | .TokOp tp1, .TokOp tp2 => TokPrim.beq tp1 tp2
  | .FnRef f1, .FnRef f2 => FunId.beq f1 f2
  | .Ext k1, .Ext k2 => OpKey.beq k1 k2
  | _, _ => false

def mirIsPureB : MirOp → Bool
  | .Wrap _ _ _ | .Cmp _ _ _ | .Widen _ _ _ | .Trunc _ _ | .Not _ | .BNot | .Select
  | .Make _ _ | .Get _ | .Tag | .SetField _ | .ArrSplat _
  | .IndexU | .UpdateU | .Len | .PtrAdd _ | .FnRef _ => true
  | _ => false

/-- Pure pair check for Core→MIR: exact pure lowering plus `NoTrap`-cited check dropping
    (`Chk` → `Wrap`, `Index` → `IndexU`, `Update` → `UpdateU`). -/
def coreMirCheckPurePair (oA : Tagged) (oB : MirOp) : Bool :=
  mirIsPureB oB &&
  (coreMirOpMatch oA.op oB ||
   match oA.op, oB with
   | .Chk b sg w, .Wrap b' w' pk =>
     Bin.beq b b' && W.beq w w' && Bool.beq pk.isSigned (Sg.beq sg .S)
   | .Index, .IndexU => true
   | .Update, .UpdateU => true
   | _, _ => false)

/-- Synchronized (stateful / multi-result / memory / token) pair check for Core→MIR. -/
def coreMirCheckSyncPair (oA : Tagged) (oB : MirOp) : Bool :=
  coreMirOpMatch oA.op oB

/-- Single-match flat pair classifier for Core→MIR (1 outer + 1 inner match on hot ops;
    zero `.match_1`, falls back to `defaultClassifyPair` on rare ops). -/
def coreMirClassifyPair (oA : Tagged) (oB : MirOp) : PairKind :=
  match oA.op with
  | .Wrap b1 w1 pk1 =>
    match oB with
    | .Wrap b2 w2 pk2 =>
      match Bin.beq b1 b2 && W.beq w1 w2 && Bool.beq pk1.isSigned pk2.isSigned with
      | true => .pureTotal | false => .bad
    | _ => .bad
  | .Chk b1 sg1 w1 =>
    match oB with
    | .Wrap b2 w2 pk2 =>
      match Bin.beq b1 b2 && W.beq w1 w2 && Bool.beq pk2.isSigned (Sg.beq sg1 .S) with
      | true => .pureMayTrap | false => .bad
    | .Chk b2 sg2 w2 =>
      match Bin.beq b1 b2 && Sg.beq sg1 sg2 && W.beq w1 w2 with
      | true => .sync | false => .bad
    | _ => .bad
  | .Cmp r1 sg1 w1 =>
    match oB with
    | .Cmp r2 sg2 w2 =>
      match CmpRel.beq r1 r2 && Sg.beq sg1 sg2 && W.beq w1 w2 with
      | true => .pureTotal | false => .bad
    | _ => .bad
  | .Widen sg1 f1 t1 =>
    match oB with
    | .Widen sg2 f2 t2 =>
      match Sg.beq sg1 sg2 && W.beq f1 f2 && W.beq t1 t2 with
      | true => .pureTotal | false => .bad
    | _ => .bad
  | .Trunc f1 t1 _ =>
    match oB with
    | .Trunc f2 t2 =>
      match W.beq f1 f2 && W.beq t1 t2 with
      | true => .pureTotal | false => .bad
    | _ => .bad
  | .Not w1 =>
    match oB with | .Not w2 => (match W.beq w1 w2 with | true => .pureTotal | false => .bad) | _ => .bad
  | .BNot => match oB with | .BNot => .pureTotal | _ => .bad
  | .Select => match oB with | .Select => .pureTotal | _ => .bad
  | .Get i1 => match oB with | .Get i2 => (match Nat.beq i1 i2 with | true => .pureTotal | false => .bad) | _ => .bad
  | .SetField i1 => match oB with | .SetField i2 => (match Nat.beq i1 i2 with | true => .pureTotal | false => .bad) | _ => .bad
  | .Make ty1 tg1 => match oB with | .Make ty2 tg2 => (match Nat.beq ty1 ty2 && Nat.beq tg1 tg2 with | true => .pureTotal | false => .bad) | _ => .bad
  | .Load i1 => match oB with | .Load i2 => (match Nat.beq i1 i2 with | true => .sync | false => .bad) | _ => .bad
  | .Store i1 => match oB with | .Store i2 => (match Nat.beq i1 i2 with | true => .sync | false => .bad) | _ => .bad
  | _ =>
    if mirIsPureB oB then
      if coreMirCheckPurePair oA oB then
        match coreSrcOpKind oA with
        | .pureTotal => .pureTotal
        | .pureMayTrap => .pureMayTrap
        | .sync => .bad
      else .bad
    else if coreMirCheckSyncPair oA oB then .sync else .bad

private theorem coreMirClassifyPair_sound (oA : Tagged) (oB : MirOp) :
    (coreMirClassifyPair oA oB = .pureTotal → mirIsPureB oB = true ∧ coreSrcOpKind oA = .pureTotal ∧ coreMirCheckPurePair oA oB = true) ∧
    (coreMirClassifyPair oA oB = .pureMayTrap → mirIsPureB oB = true ∧ coreSrcOpKind oA = .pureMayTrap ∧ coreMirCheckPurePair oA oB = true) ∧
    (coreMirClassifyPair oA oB = .sync → mirIsPureB oB = false ∧ coreMirCheckSyncPair oA oB = true) := by
  rcases oA with ⟨opA, tagA⟩
  cases opA with
  | Wrap b1 w1 pk1 =>
    cases oB with
    | Wrap b2 w2 pk2 =>
      unfold coreMirClassifyPair
      cases hc : (Bin.beq b1 b2 && W.beq w1 w2 && Bool.beq pk1.isSigned pk2.isSigned) <;>
        simp [hc, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | Chk b1 sg1 w1 =>
    cases oB with
    | Wrap b2 w2 pk2 =>
      unfold coreMirClassifyPair
      cases hc : (Bin.beq b1 b2 && W.beq w1 w2 && Bool.beq pk2.isSigned (Sg.beq sg1 .S)) <;>
        simp [hc, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
    | Chk b2 sg2 w2 =>
      unfold coreMirClassifyPair
      cases hc : (Bin.beq b1 b2 && Sg.beq sg1 sg2 && W.beq w1 w2) <;>
        simp [hc, mirIsPureB, coreMirCheckSyncPair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | Cmp r1 sg1 w1 =>
    cases oB with
    | Cmp r2 sg2 w2 =>
      unfold coreMirClassifyPair
      cases hc : (CmpRel.beq r1 r2 && Sg.beq sg1 sg2 && W.beq w1 w2) <;>
        simp [hc, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | Widen sg1 f1 t1 =>
    cases oB with
    | Widen sg2 f2 t2 =>
      unfold coreMirClassifyPair
      cases hc : (Sg.beq sg1 sg2 && W.beq f1 f2 && W.beq t1 t2) <;>
        simp [hc, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | Trunc f1 t1 _ =>
    cases oB with
    | Trunc f2 t2 =>
      unfold coreMirClassifyPair
      cases hc : (W.beq f1 f2 && W.beq t1 t2) <;>
        simp [hc, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | Not w1 =>
    cases oB with
    | Not w2 =>
      unfold coreMirClassifyPair
      cases hc : W.beq w1 w2 <;>
        simp [hc, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | BNot =>
    cases oB <;> simp [coreMirClassifyPair, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
  | Select =>
    cases oB <;> simp [coreMirClassifyPair, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
  | Get i1 =>
    cases oB with
    | Get i2 =>
      unfold coreMirClassifyPair
      cases hc : Nat.beq i1 i2 <;>
        simp [hc, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | SetField i1 =>
    cases oB with
    | SetField i2 =>
      unfold coreMirClassifyPair
      cases hc : Nat.beq i1 i2 <;>
        simp [hc, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | Make ty1 tg1 =>
    cases oB with
    | Make ty2 tg2 =>
      unfold coreMirClassifyPair
      cases hc : (Nat.beq ty1 ty2 && Nat.beq tg1 tg2) <;>
        simp [hc, mirIsPureB, coreSrcOpKind, coreMirCheckPurePair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | Load i1 =>
    cases oB with
    | Load i2 =>
      unfold coreMirClassifyPair
      cases hc : Nat.beq i1 i2 <;>
        simp [hc, mirIsPureB, coreMirCheckSyncPair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | Store i1 =>
    cases oB with
    | Store i2 =>
      unfold coreMirClassifyPair
      cases hc : Nat.beq i1 i2 <;>
        simp [hc, mirIsPureB, coreMirCheckSyncPair, coreMirOpMatch]
    | _ => simp [coreMirClassifyPair]
  | _ =>
    unfold coreMirClassifyPair; dsimp only
    cases hp : mirIsPureB oB <;> cases hcp : coreMirCheckPurePair _ oB <;>
      cases hcs : coreMirCheckSyncPair _ oB <;> cases hk : coreSrcOpKind _ <;> simp

def mirSupportsRuleB : MirOp → Bool
  | .Wrap b _ _ => match b with | .Div | .Rem => false | _ => true
  | .Cmp _ _ _ => true
  | .Widen _ wFrom wTo => Nat.ble wFrom.bits wTo.bits
  | .Trunc wFrom wTo => Nat.ble wTo.bits wFrom.bits
  | .Not _ | .BNot => true
  | _ => false

def mirLitSym : MirVal → Option Nat
  | .Word64 _ n => some n
  | .Bool b => some (if b then 1 else 0)
  | _ => none

def mirCheckLitSortB : ScalarSort → MirVal → Nat → Bool
  | .word w, .Word64 w' n, c => W.beq w w' && Nat.beq n c
  | .anyWord, .Word64 _ n, c => Nat.beq n c
  | .bool, .Bool true, c => Nat.beq c 1
  | .bool, .Bool false, c => Nat.beq c 0
  | _, _, _ => false

def mirValSym : ScalarSort → MirVal → Nat → Prop
  | .word w, v, n => v = .Word64 w n
  | .anyWord, v, n => ∃ w2 : W, v = .Word64 w2 n
  | .bool, v, n => (v = .Bool true ∧ n = 1) ∨ (v = .Bool false ∧ n = 0)

def coreMirLitEq (vA : Val) (vB : MirVal) : Bool :=
  match vA with
  | .Word w1 n1 => match vB with | .Word64 w2 n2 => W.beq w1 w2 && Nat.beq n1 n2 | _ => false
  | .Bool a => match vB with | .Bool b => Bool.beq a b | _ => false
  | .Unit => match vB with | .Unit => true | _ => false
  | .Ptr p1 => match vB with | .Ptr p2 => Nat.beq p1 p2 | _ => false
  | .Fn f1 => match vB with | .Fn f2 => FunId.beq f1 f2 | _ => false
  | _ => false

theorem coreMirLitEq_sound {vA : Val} {vB : MirVal} (h : coreMirLitEq vA vB = true) :
    mirValMatchesCore vA vB := by
  cases vA <;> cases vB <;> simp [coreMirLitEq, mirValMatchesCore] at h ⊢
  · next a b => cases a <;> cases b <;> first | rfl | contradiction
  · exact ⟨W.eq_of_beq h.1, h.2⟩
  · exact h
  · exact FunId.eq_of_beq h

/-- Interior invariant for Core→MIR (`CoreD Wo X` to `MirD Wo X`). -/
def coreMirInterior (Wo : Oracle) (X : Exts) (_w : SimWitness) :
    Interior (CoreD Wo X) (MirD Wo X) where
  valRel := fun vA vB _ => mirValMatchesCore vA vB
  stRel  := fun _ _ _ _ _ _ s t => t.trace = s
  entry_sound := by
    intro fi fid a0 s0 b0 t0 ⟨absArgs, tr, _, _, hEA, hEB⟩
    simp only [DialectBoundary.entryRepr] at hEA hEB
    rcases hEA with ⟨rfl, rfl, _, _⟩
    rcases hEB with ⟨hRel, hTr, _, _⟩
    exact ⟨hTr, hRel⟩
  return_sound := by
    intro fi fid a0 s0 b0 t0 rA s rB t hLenA hLenB hTr hRel
    exact ⟨rA, s, hLenA, ⟨rfl, rfl, hLenA⟩, ⟨hRel, hTr, hLenB⟩⟩
  call_init_sound := by
    intro fi gi fid g ga a0 s0 b0 t0 argsA s argsB t hMatch hReq hLenA hLenB hTr hRel
    rcases hMatch with ⟨hArEq, hPreEq⟩
    refine ⟨argsA, s, by rw [← hArEq]; exact hLenA, ?_, ⟨rfl, rfl, by rw [← hArEq]; exact hLenA, ?_⟩,
      ⟨hRel, hTr, by rw [← hArEq]; exact hLenB, ?_⟩⟩
    · change evalPreClauses ga.spec.contract.pre argsA s at hReq; rw [← hPreEq]; exact hReq
    · change evalPreClauses ga.spec.contract.pre argsA s at hReq; rw [← hPreEq]; exact hReq
    · change evalPreClauses ga.spec.contract.pre argsA s at hReq; rw [← hPreEq]; exact hReq
  call_ret_sound := by
    intro fi gi fid g a0 s0 b0 t0 argsA s argsB t resA s' resB t' _ hOut
    rcases hOut with ⟨absRet, tr', _, ⟨hRA, hTA, _⟩, ⟨hRelB, hTB, _⟩⟩
    subst hRA; subst hTA
    exact ⟨hTB, hRelB, fun _ _ h => h⟩
  tailcall_ret_sound := by
    intro fi gi fid g a0 s0 b0 t0 argsA s argsB t oA oB hRetEq _ hOut
    cases oA <;> cases oB <;> simp only [iface_rel] at hOut ⊢
    · rcases hOut with ⟨absRet, tr', hLen, ⟨hRA, hTA, hLenA⟩, ⟨hRelB, hTB, hLenB⟩⟩
      exact ⟨absRet, tr', by rw [← hRetEq]; exact hLen,
        ⟨hRA, hTA, by rw [← hRetEq]; exact hLenA⟩,
        ⟨hRelB, hTB, by rw [← hRetEq]; exact hLenB⟩⟩
    all_goals exact hOut
  extCall_sound := by
    intro fi fid eid a0 s0 b0 t0 argsA s argsB t _ hTr hRel
    have hProj : argsB.map projectMirVal = argsA := listProject_eq_of_matches hRel
    left
    let ans := Wo.answer s eid argsA
    let ev : TraceEvent := { ext := eid, args := Vals.ofList argsA, answer := Vals.ofList ans }
    refine ⟨ans, s ++ [ev], ans.map embedCoreVal, { t with trace := t.trace ++ [ev] }, rfl, ?_,
      by simp, by simp [hTr], listMatches_embed ans, fun _ _ h => h⟩
    change (MirD Wo X).extCall eid argsB t = _
    simp only [MirD, hProj, hTr]
    rfl
  test_sound := by
    intro vA vB _ b hRel hT
    cases vA <;> cases vB <;> simp [mirValMatchesCore] at hRel hT ⊢
    subst hRel; exact hT
  key_sound := by
    intro vA vB _ k hRel hK
    cases vA <;> cases vB <;> simp [mirValMatchesCore] at hRel hK ⊢
    · rcases hRel with ⟨rfl, rfl⟩; exact hK
    · rcases hRel with ⟨rfl, rfl⟩; exact hK
  fnTarget_sound := by
    intro vA vB _ g hRel hF
    cases vA <;> cases vB <;> simp [mirValMatchesCore] at hRel hF ⊢
    subst hRel; exact hF

private theorem w_beq_refl (w : W) : W.beq w w = true := by cases w <;> rfl

/-- Helper: `coreStepOp` is identical for `oA` and `mirOpToCoreOp oB` whenever `coreMirOpMatch oA.op oB = true`. -/
private theorem coreStepOp_eq_of_mirMatch (X : Exts) {oA : Tagged} {oB : MirOp}
    (hMatch : coreMirOpMatch oA.op oB = true) (args : List Val) (s : CoreTrace) :
    coreStepOp X oA args s = coreStepOp X { op := mirOpToCoreOp oB, tag := .AggMake } args s := by
  cases oA with | mk opA tagA =>
  cases opA <;> cases oB <;> simp only [coreMirOpMatch, Bool.and_eq_true] at hMatch
  all_goals try contradiction
  · next b1 w1 pk1 b2 w2 pk2 =>
    rcases hMatch with ⟨⟨hb, hw⟩, hsg⟩
    have hb' := Bin.eq_of_beq hb; have hw' := W.eq_of_beq hw; subst hb'; subst hw'
    have hPk : pk1.isSigned = pk2.isSigned := by
      cases h1 : pk1.isSigned <;> cases h2 : pk2.isSigned <;> rw [h1, h2] at hsg <;> first | rfl | contradiction
    have hEv : ∀ x y, evalWrapBin b1 w1 pk1 x y = evalWrapBin b1 w1 pk2 x y := by
      intro x y; cases b1 <;> simp [evalWrapBin, hPk]
    simp [coreStepOp, mirOpToCoreOp, hEv]
  · rcases hMatch with ⟨⟨hb, hsg⟩, hw⟩
    rw [Bin.eq_of_beq hb, Sg.eq_of_beq hsg, W.eq_of_beq hw]; rfl
  · rcases hMatch with ⟨⟨hr, hsg⟩, hw⟩
    rw [CmpRel.eq_of_beq hr, Sg.eq_of_beq hsg, W.eq_of_beq hw]; rfl
  · rcases hMatch with ⟨⟨hsg, hf⟩, ht⟩
    rw [Sg.eq_of_beq hsg, W.eq_of_beq hf, W.eq_of_beq ht]; rfl
  · rcases hMatch with ⟨hf, ht⟩
    rw [W.eq_of_beq hf, W.eq_of_beq ht]; rfl
  · rcases hMatch with ⟨⟨⟨hsf, hwf⟩, hst⟩, hwt⟩
    rw [Sg.eq_of_beq hsf, W.eq_of_beq hwf, Sg.eq_of_beq hst, W.eq_of_beq hwt]; rfl
  · rw [W.eq_of_beq hMatch]; rfl
  · rfl
  · rfl
  · rcases hMatch with ⟨_, htg⟩; rw [Nat.eq_of_beq_eq_true htg]; rfl
  · rw [Nat.eq_of_beq_eq_true hMatch]; rfl
  · rw [Nat.eq_of_beq_eq_true hMatch]; rfl
  · rfl
  · rw [Nat.eq_of_beq_eq_true hMatch]; rfl
  · rw [Nat.eq_of_beq_eq_true hMatch]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [Nat.eq_of_beq_eq_true hMatch]; rfl
  · rw [Nat.eq_of_beq_eq_true hMatch]; rfl
  · rfl
  · rw [TokPrim.eq_of_beq hMatch]; rfl
  · rw [Nat.eq_of_beq_eq_true hMatch]; rfl
  · rw [FunId.eq_of_beq hMatch]; rfl
  · rw [OpKey.eq_of_beq hMatch]; rfl

/-- Helper: `coreStepOp` is trace-independent (produces identical outputs/traps on any trace `t`). -/
private theorem coreStepOp_trace_indep (X : Exts) (o : Tagged) (args : List Val)
    (s t : CoreTrace) :
    (coreStepOp X o args s = .Stuck ∧ coreStepOp X o args t = .Stuck) ∨
    (∃ vs, coreStepOp X o args s = .Next vs s ∧ coreStepOp X o args t = .Next vs t) ∨
    (∃ k, coreStepOp X o args s = .Trap k ∧ coreStepOp X o args t = .Trap k) := by
  cases o with | mk op tag =>
  cases op with
  | Chk b sg w =>
    cases args with
    | cons v1 r1 =>
      cases r1 with
      | cons v2 r2 =>
        cases r2 with
        | nil =>
          cases v1 <;> cases v2 <;> try (left; simp [coreStepOp]; done)
          cases b <;> cases sg <;> simp only [coreStepOp, evalChkBin] <;>
            repeat (first | split | (left; exact ⟨rfl, rfl⟩) | (right; left; exact ⟨_, rfl, rfl⟩) | (right; right; exact ⟨_, rfl, rfl⟩))
        | cons _ _ => left; simp [coreStepOp]
      | nil => left; simp [coreStepOp]
    | nil => left; simp [coreStepOp]
  | _ =>
    simp only [coreStepOp]
    repeat (first
      | split
      | (left; exact ⟨rfl, rfl⟩)
      | (right; left; exact ⟨_, rfl, rfl⟩)
      | (right; right; exact ⟨_, rfl, rfl⟩))

/-- Helper: `coreStepOp` preserves `CoreTrace` unchanged on `.Next`. -/
private theorem coreStepOp_preserves_trace (X : Exts) (o : Tagged) (args : List Val)
    (s s' : CoreTrace) (outs : List Val)
    (h : coreStepOp X o args s = .Next outs s') : s' = s := by
  rcases coreStepOp_trace_indep X o args s s with ⟨hS, _⟩ | ⟨vs, hS, _⟩ | ⟨k, hS, _⟩
  · rw [hS] at h; nomatch h
  · rw [hS] at h; injection h with _ hs; exact hs.symm
  · rw [hS] at h; nomatch h

/-- Helper: `mirStepOp` preserves every outcome of `coreStepOp` whenever `coreMirOpMatch oA.op oB = true`. -/
private theorem mir_step_match (X : Exts) {oA : Tagged} {oB : MirOp}
    {argsA : List Val} {argsB : List MirVal} {s : CoreTrace} {t : MirSt}
    (hMatch : coreMirOpMatch oA.op oB = true)
    (hTr : t.trace = s)
    (hRel : ListRel2 mirValMatchesCore argsA argsB) :
    (∀ resA s', coreStepOp X oA argsA s = .Next resA s' →
      ∃ resB t', mirStepOp X oB argsB t = .Next resB t' ∧
        resA.length = resB.length ∧ t'.trace = s' ∧ ListRel2 mirValMatchesCore resA resB) ∧
    (∀ kind, coreStepOp X oA argsA s = .Trap kind → mirStepOp X oB argsB t = .Trap kind) ∧
    (coreStepOp X oA argsA s = .Exhausted → mirStepOp X oB argsB t = .Exhausted) := by
  have hProj : argsB.map projectMirVal = argsA := listProject_eq_of_matches hRel
  have hEqCore := coreStepOp_eq_of_mirMatch X hMatch argsA s
  cases oB with
  | Store ty2 =>
    cases oA with | mk opA tagA =>
    cases opA <;> try (simp [coreMirOpMatch] at hMatch; done)
    next ty1 =>
    have hty := Nat.eq_of_beq_eq_true hMatch; subst hty
    cases argsA <;> cases argsB <;> try exact False.elim hRel
    · simp [coreStepOp, mirStepOp]
    · next a1 rA1 b1v rB1 =>
      cases rA1 <;> cases rB1 <;> try exact False.elim hRel.2
      · simp [coreStepOp, mirStepOp]
      · next a2 rA2 b2v rB2 =>
        cases rA2 <;> cases rB2 <;> try exact False.elim hRel.2.2
        · simp [coreStepOp, mirStepOp]
        · next a3 rA3 b3v rB3 =>
          cases rA3 <;> cases rB3 <;> try exact False.elim hRel.2.2.2
          · rcases hRel with ⟨hR1, hR2, hR3, _⟩
            have hP2 := projectMirVal_eq_of_matches hR2
            cases a1 <;> cases b1v <;> try exact False.elim hR1
            all_goals try (simp [coreStepOp, mirStepOp]; done)
            cases a3 <;> cases b3v <;> try exact False.elim hR3
            all_goals try (simp [coreStepOp, mirStepOp]; done)
            subst hR1; subst hR3
            next p tok =>
            cases tok <;> try (simp [coreStepOp, mirStepOp]; done)
            next base elemTy cells =>
            simp only [coreStepOp, mirStepOp, hP2]
            cases hCond : (Nat.beq ty1 elemTy && Nat.ble base p && natBlt (p - base) cells.size)
            · simp
            · simp only [↓reduceIte]
              cases hGet : cells.get (p - base) with
              | none => simp
              | some ov =>
                cases ov with
                | carved => simp
                | none =>
                  dsimp only
                  cases hUpd : cells.upd (p - base) (.some a2) with
                  | none => simp
                  | some cells' =>
                    dsimp only
                    refine ⟨?_, (fun _ h => nomatch h), (fun h => nomatch h)⟩
                    intro resA s' hN; injection hN with h1 h2; subst h1; subst h2
                    exact ⟨_, t.writeCell p a2, rfl, rfl, hTr, ⟨rfl, trivial⟩⟩
                | some oldV =>
                  dsimp only
                  cases hTok : valHasTokBool oldV
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hUpd : cells.upd (p - base) (.some a2) with
                    | none => simp
                    | some cells' =>
                      dsimp only
                      refine ⟨?_, (fun _ h => nomatch h), (fun h => nomatch h)⟩
                      intro resA s' hN; injection hN with h1 h2; subst h1; subst h2
                      exact ⟨_, t.writeCell p a2, rfl, rfl, hTr, ⟨rfl, trivial⟩⟩
                  · simp
          · simp [coreStepOp, mirStepOp]
  | SliceOf ty2 =>
    cases oA with | mk opA tagA =>
    cases opA <;> try (simp [coreMirOpMatch] at hMatch; done)
    next ty1 =>
    have hty := Nat.eq_of_beq_eq_true hMatch; subst hty
    cases argsA <;> cases argsB <;> try exact False.elim hRel
    · simp [coreStepOp, mirStepOp]
    · next a1 rA1 b1v rB1 =>
      cases rA1 <;> cases rB1 <;> try exact False.elim hRel.2
      · simp [coreStepOp, mirStepOp]
      · next a2 rA2 b2v rB2 =>
        cases rA2 <;> cases rB2 <;> try exact False.elim hRel.2.2
        · rcases hRel with ⟨hR1, hR2, _⟩
          cases a1 <;> cases b1v <;> try exact False.elim hR1
          all_goals try (simp [coreStepOp, mirStepOp]; done)
          cases a2 <;> cases b2v <;> try exact False.elim hR2
          all_goals try (simp [coreStepOp, mirStepOp]; done)
          subst hR1; subst hR2
          next p tok =>
          cases tok <;> try (simp [coreStepOp, mirStepOp]; done)
          next base elemTy cells =>
          simp only [coreStepOp, mirStepOp]
          cases hCond : (Nat.beq ty1 elemTy && Nat.beq p base)
          · simp
          · simp only [↓reduceIte]
            cases hFr : freezeCellsToSliceAux cells (Radix.depthFor cells.size) cells.size .empty with
            | none => simp
            | some rad =>
              dsimp only
              refine ⟨?_, (fun _ h => nomatch h), (fun h => nomatch h)⟩
              intro resA s' hN; injection hN with h1 h2; subst h1; subst h2
              exact ⟨_, t, rfl, rfl, hTr, ⟨⟨rfl, rfl⟩, rfl, trivial⟩⟩
        · simp [coreStepOp, mirStepOp]
  | _ =>
    refine ⟨?_, ?_, ?_⟩
    · intro resA s' hStep
      have hTrEq : s' = s := coreStepOp_preserves_trace X oA argsA s s' resA hStep
      subst hTrEq
      rw [hEqCore] at hStep
      refine ⟨resA.map embedCoreVal, t, ?_, by simp, hTr, listMatches_embed resA⟩
      simp only [mirStepOp, hProj, hTr, hStep]
    · intro kind hTrap
      rw [hEqCore] at hTrap
      simp only [mirStepOp, hProj, hTr, hTrap]
    · intro hEx
      rw [hEqCore] at hEx
      simp only [mirStepOp, hProj, hTr, hEx]

/-- Helper: `mirValSym` projects to `coreValSym` via `projectMirVal`. -/
private theorem listRel3_projectMirVal :
    ∀ {scs : List ScalarSort} {bs : List MirVal} {ns : List Nat},
      ListRel3 mirValSym scs bs ns →
      ListRel3 coreValSym scs (bs.map projectMirVal) ns
  | [], [], [], _ => trivial
  | sc :: scs, b :: bs, n :: ns, ⟨hHead, hTail⟩ => by
    refine ⟨?_, listRel3_projectMirVal hTail⟩
    cases sc with
    | word w => simp only [mirValSym] at hHead; subst hHead; rfl
    | anyWord => rcases hHead with ⟨w2, rfl⟩; exact ⟨w2, rfl⟩
    | bool =>
      rcases hHead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  | [], _ :: _, _, h | _ :: _, [], _, h | [], [], _ :: _, h | _ :: _, _ :: _, [], h => False.elim h

/-- Helper: `embedCoreVal` maps `coreValSym` to `mirValSym`. -/
private theorem mirValSym_embed {sc : ScalarSort} {v : Val} {n : Nat}
    (h : coreValSym sc v n) : mirValSym sc (embedCoreVal v) n := by
  cases sc with
  | word w => simp only [coreValSym] at h; subst h; rfl
  | anyWord => rcases h with ⟨w2, rfl⟩; exact ⟨w2, rfl⟩
  | bool =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Law 2 (`sym_b_sound`) for MIR: every rule-supported `MirOp` computes `symEvalOp` cleanly,
    proved directly via `Pcb.corr_core.sym_b_sound`! -/
theorem mir_sym_b_sound (Wo : Oracle) (X : Exts) :
    ∀ (oB : MirOp) (argsB : List MirVal) (t : MirSt)
      (argSorts : List ScalarSort) (outSort : ScalarSort)
      (rawArgs : List Nat) (resNat : Nat),
      mirSupportsRuleB oB = true →
      symOpSorts (SymEnv.ofExts X) (mirOpToSymOp oB) = some (argSorts, outSort) →
      ListRel3 mirValSym argSorts argsB rawArgs →
      symEvalOp (SymEnv.ofExts X) (mirOpToSymOp oB) rawArgs = some resNat →
      ∃ vB : MirVal,
        (MirD Wo X).op oB argsB t = .Next [vB] t ∧
        mirValSym outSort vB resNat := by
  intro oB argsB t argSorts outSort rawArgs resNat hSup hSorts hRel3 hEvalOp
  have hSupCore : coreSupportsRuleB { op := mirOpToCoreOp oB, tag := .AggMake } = true := by
    cases oB <;> simp [mirSupportsRuleB, coreSupportsRuleB, mirOpToCoreOp] at hSup ⊢
    all_goals exact hSup
  have hCoreRel3 := listRel3_projectMirVal hRel3
  rw [mirOpToSymOp_eq_core] at hSorts hEvalOp
  rcases (corr_core Wo X).sym_b_sound { op := mirOpToCoreOp oB, tag := .AggMake }
      (argsB.map projectMirVal) t.trace argSorts outSort rawArgs resNat
      hSupCore hSorts hCoreRel3 hEvalOp with ⟨vCore, hStepCore, hSymCore⟩
  refine ⟨embedCoreVal vCore, ?_, mirValSym_embed hSymCore⟩
  change coreStepOp X { op := mirOpToCoreOp oB, tag := .AggMake } (argsB.map projectMirVal) t.trace =
    .Next [vCore] t.trace at hStepCore
  cases oB <;> try (simp [mirSupportsRuleB] at hSup)
  all_goals simp only [MirD, mirStepOp, hStepCore]; rfl

/-- Law 3 (`repr_sound`) for Core→MIR: covers pure DAG ops, `NoTrap`-dropped checks (`Chk`→`Wrap`,
    `Index`→`IndexU`, `Update`→`UpdateU`), synchronized memory/token ops, and literals. -/
theorem coreMir_repr_sound (Wo : Oracle) (X : Exts) :
    ∀ (w : SimWitness),
      ReprLaw (A := CoreD Wo X) (B := MirD Wo X)
        (coreMirInterior Wo X) coreSrcOpKind coreMirCheckPurePair coreMirCheckSyncPair coreMirLitEq w := by
  intro w
  refine
    { pure_src_step := (corr_core Wo X).repr_sound w |>.pure_src_step
      pure_pair_sound := ?_
      sync_pair_sound := ?_
      lit_eq_sound := fun _ _ _ hEq => coreMirLitEq_sound hEq }
  · -- pure_pair_sound: delegates directly to `corr_core.repr_sound.pure_pair_sound`!
    intro oA oB argsA argsB vA s t hChk hArgsRel hStepA
    have hProj : argsB.map projectMirVal = argsA := listProject_eq_of_matches hArgsRel
    unfold coreMirCheckPurePair at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨hPureB, hPair⟩
    have hCorePure :
        coreStepOp X { op := mirOpToCoreOp oB, tag := .AggMake } argsA t.trace = .Next [vA] t.trace := by
      cases hM : coreMirOpMatch oA.op oB with
      | true =>
        change coreStepOp X oA argsA s = .Next [vA] s at hStepA
        rw [← coreStepOp_eq_of_mirMatch X hM argsA t.trace]
        rcases coreStepOp_trace_indep X oA argsA s t.trace with ⟨hS, _⟩ | ⟨vs, hS, hT⟩ | ⟨k, hS, _⟩
        · rw [hS] at hStepA; nomatch hStepA
        · rw [hS] at hStepA; injection hStepA with hVs _; subst hVs; exact hT
        · rw [hS] at hStepA; nomatch hStepA
      | false =>
        rw [hM] at hPair; simp only [Bool.false_or] at hPair
        have hCorePair : coreCheckPureOpPair oA { op := mirOpToCoreOp oB, tag := .AggMake } = true := by
          cases oA with | mk opA tagA =>
          cases opA <;> cases oB <;> simp only [coreCheckPureOpPair, mirOpToCoreOp, Bool.or_eq_true] at hPair ⊢
          all_goals try contradiction
          all_goals exact Or.inr hPair
        rcases ((corr_core Wo X).repr_sound w).pure_pair_sound oA { op := mirOpToCoreOp oB, tag := .AggMake }
            argsA argsA vA s t.trace hCorePair ((ListRel2.eq_iff argsA argsA).mpr rfl) hStepA with
          ⟨v', hSt', hEq⟩
        subst hEq; exact hSt'
    refine ⟨embedCoreVal vA, ?_, mirValMatchesCore_embed vA⟩
    cases oB <;> try (simp [mirIsPureB] at hPureB)
    all_goals
      simp only [MirD, mirStepOp, hProj, hCorePure]; rfl
  · -- sync_pair_sound
    intro fi fid a0 s0 b0 t0 oA oB argsA argsB s t hSync hTr hArgsRel hNotStuck
    have hM := mir_step_match X hSync hTr hArgsRel
    cases hStep : coreStepOp X oA argsA s with
    | Stuck => exact absurd hStep hNotStuck
    | Next resA s' =>
      rcases hM.1 resA s' hStep with ⟨resB, t', hMir, hLen, hTr', hResRel⟩
      exact Or.inl ⟨resA, s', resB, t', hStep, hMir, hLen, hTr', hResRel, fun _ _ h => h⟩
    | Trap kind =>
      exact Or.inr (Or.inl ⟨kind, hStep, hM.2.1 kind hStep⟩)
    | Exhausted =>
      exact Or.inr (Or.inr ⟨hStep, hM.2.2 hStep⟩)

/-- Pure computational data for Core→MIR (`SymCorrData`, zero proof closure in certificates). -/
def corr_core_mir_data (Wo : Oracle) (X : Exts) : SymCorrData (CoreD Wo X) (MirD Wo X) where
  symEnvData      := {}
  sym_a           := fun t => coreOpToSymOp t.op
  sym_b           := mirOpToSymOp
  opKindA         := coreSrcOpKind
  isPureB         := mirIsPureB
  supportsRuleA   := coreSupportsRuleA
  supportsRuleB   := mirSupportsRuleB
  checkPureOpPair := coreMirCheckPurePair
  checkSyncOpPair := coreMirCheckSyncPair
  classifyPair    := coreMirClassifyPair
  litSymA         := coreLitSym
  litSymB         := mirLitSym
  litEq           := coreMirLitEq
  checkLitSortB   := mirCheckLitSortB
  mayExhaustB     := false

/-- Pure-data Core→MIR certificate checker entry point (`rfl`-equal to `(SimCoreMir Wo X).check_fun`). -/
def sim_check_core_mir (Wo : Oracle) (X : Exts)
    (fa : Fun (CoreD Wo X)) (fb : Fun (MirD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) : Bool :=
  sim_check_fun (corr_core_mir_data Wo X) fa fb fi w callees

/-- Lockstep-only Core→MIR certificate checker (omits general DAG path from closed-stream export,
    passes `coreMirClassifyPair` & `coreMirLitEq` directly to avoid unfolding `corr_core_mir_data` per op;
    definitionally equal to `sim_check_fun_lockstep (corr_core_mir_data Wo X)`). -/
def sim_check_core_mir_lockstep (Wo : Oracle) (X : Exts)
    (fa : Fun (CoreD Wo X)) (fb : Fun (MirD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) : Bool :=
  sim_check_fun_lockstep_with (corr_core_mir_data Wo X) coreMirClassifyPair coreMirLitEq fa fb fi w callees

/-- **`corr_core_mir`**:
    Machine-checked `SymCorr (CoreD Wo X) (MirD Wo X)` connecting Core values/tokens to
    64-bit MIR words, memory, region facts, kill masks, and `NoTrap`-cited check elision. -/
def corr_core_mir (Wo : Oracle) (X : Exts) : SymCorr (CoreD Wo X) (MirD Wo X) where
  data := corr_core_mir_data Wo X
  proof :=
    { symEnv             := SymEnv.ofExts X
      symEnv_eq          := rfl
      mayExhaust_eq      := rfl
      classifyPair_sound := coreMirClassifyPair_sound
      inv                := coreMirInterior Wo X
      valSymA       := coreValSym
      valSymB       := mirValSym
      valSymA_det   := (corr_core Wo X).valSymA_det
      valSymA_sub   := (corr_core Wo X).valSymA_sub
      litSymA_sound := (corr_core Wo X).litSymA_sound
      litSymB_sound := by
        intro sc v c hChk
        cases sc <;> cases v <;> simp [corr_core_mir_data, mirCheckLitSortB, mirValSym] at hChk ⊢
        · rcases hChk with ⟨hw, hn⟩; exact ⟨(W.eq_of_beq hw).symm, hn⟩
        · exact hChk
        · next b =>
          cases b <;> simp at hChk
          · exact Or.inr ⟨rfl, hChk⟩
          · exact Or.inl ⟨rfl, hChk⟩
      valRel_sym    := by
        intro _ sc vA vB _ n hRel hSymA
        change mirValMatchesCore vA vB at hRel
        cases sc <;> cases vA <;> cases vB <;> simp [coreValSym, mirValSym, mirValMatchesCore] at hRel hSymA ⊢
        · rcases hSymA with ⟨rfl, rfl⟩; exact ⟨hRel.1.symm, hRel.2.symm⟩
        · subst hSymA; exact hRel.2.symm
        · rcases hSymA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hRel.symm, rfl⟩
          · exact Or.inr ⟨hRel.symm, rfl⟩
      valRel_of_sym := by
        intro _ sc vA vB _ n hConc hSymA hSymB
        cases sc <;> simp [ScalarSort.isConcrete] at hConc
        · simp only [coreValSym, mirValSym] at hSymA hSymB; subst hSymA; subst hSymB; exact ⟨rfl, rfl⟩
        · rcases hSymA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hSymB with ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩ <;>
            first | rfl | contradiction
      sym_a_sound   := (corr_core Wo X).sym_a_sound
      sym_b_sound   := mir_sym_b_sound Wo X
      repr_sound    := coreMir_repr_sound Wo X }

/-- Canonical Core→MIR `Checker` instantiated from `Pcb.Sim` and `corr_core_mir`. -/
def SimCoreMir (Wo : Oracle) (X : Exts) : Checker (CoreD Wo X) (MirD Wo X) :=
  Sim (corr_core_mir Wo X)

/-! ## 5. Core→MIR Memory Bridge Soundness Theorems -/

/-! ### 5.1. Packed `RegionFacts` Bit-Test Loads & Kill-Mask Stores with Post-Fixpoint `LiveSet` -/

/-- Packed `RegionFacts` memory agreement invariant: every region bit `r` set in `mask`
    (`bitsTest mask r = true`) has a registered region `reg` and tracked logical value `v`
    whose backing address `reg.base` in `st.mem` holds `v`. -/
def MirMemAgreesRegions (st : MirSt) (mask : Nat) : Prop :=
  ∀ r : Nat, bitsTest mask r = true →
    ∃ (reg : MirRegion) (v : Val),
      st.regions.get r = some reg ∧
      st.regionVal r = some v ∧
      st.mem reg.base = some v

/-- **Memory Bridge 1 — Loads from packed `RegionFacts` bit tests**:
    If the checker's O(1) packed bit test `bitsTest mask r = true` passes under
    `MirMemAgreesRegions st mask`, then loading at `reg.base` in MIR memory returns the
    exact Core value `v` tracked for region `r`, with zero search. -/
theorem mir_load_region_fact_sound {st : MirSt} {mask r : Nat}
    (hAgree : MirMemAgreesRegions st mask)
    (hTest : bitsTest mask r = true) :
    ∃ (reg : MirRegion) (v : Val),
      st.regions.get r = some reg ∧
      st.regionVal r = some v ∧
      st.mem reg.base = some v :=
  hAgree r hTest

/-- Connection to `SymCorr.checkLoadRegion`: a `.Region r` placement passes `checkLoadRegion`
    iff `bitsTest mask r = true`, immediately yielding `mir_load_region_fact_sound`. -/
theorem mir_checkLoadRegion_sound {Wo : Oracle} {X : Exts}
    {st : MirSt} {sop : SymOp} {srcNode r mask : Nat}
    (hAgree : MirMemAgreesRegions st mask)
    (hChk : (corr_core_mir Wo X).checkLoadRegion sop { srcNode := srcNode, placement := .Region r } mask = true) :
    ∃ (reg : MirRegion) (v : Val),
      st.regions.get r = some reg ∧
      st.regionVal r = some v ∧
      st.mem reg.base = some v :=
  mir_load_region_fact_sound hAgree hChk

/-- Helper: bit test on `bitsDiff mask kill`. -/
theorem bitsTest_bitsDiff (mask kill i : Nat) :
    bitsTest (bitsDiff mask kill) i = (bitsTest mask i && !(bitsTest kill i)) := by
  rw [bitsTest_eq_testBit, bitsTest_eq_testBit, bitsTest_eq_testBit]
  unfold bitsDiff
  change (mask ^^^ (mask &&& kill)).testBit i = (mask.testBit i && !(kill.testBit i))
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases mask.testBit i <;> cases kill.testBit i <;> rfl

/-- Helper: `bitsDisjoint a b = true` means no bit `i` is set in both `a` and `b`. -/
theorem bitsDisjoint_spec {a b : Nat} (h : bitsDisjoint a b = true) (i : Nat) :
    bitsTest a i = true → bitsTest b i = false := by
  intro ha
  have hZero : (a &&& b) = 0 := Nat.eq_of_beq_eq_true h
  have hTb : (a &&& b).testBit i = false := by rw [hZero]; exact Nat.zero_testBit i
  rw [Nat.testBit_and] at hTb
  rw [bitsTest_eq_testBit] at ha ⊢
  rw [ha, Bool.true_and] at hTb
  exact hTb

/-- Kill-mask soundness predicate: `kill` includes every region bit `r'` whose region
    contains the written address `addr`. -/
def KillMaskCoversAddr (st : MirSt) (addr : Nat) (kill : Nat) : Prop :=
  ∀ (r' : Nat) (reg' : MirRegion),
    st.regions.get r' = some reg' →
    reg'.contains addr = true →
    bitsTest kill r' = true

/-- **Memory Bridge 2a — Stores clearing kill-mask overlapping facts**:
    A store writing `newVal` to `addr` clears `kill` (`bitsDiff mask kill`). Whenever
    `KillMaskCoversAddr st addr kill` holds, `MirMemAgreesRegions (st.writeCell addr newVal) (bitsDiff mask kill)`
    holds for all surviving region facts. -/
theorem mir_store_kill_mask_sound {st : MirSt} {mask kill addr : Nat} {newVal : Val}
    (hAgree : MirMemAgreesRegions st mask)
    (hCovers : KillMaskCoversAddr st addr kill)
    (hNonEmpty : ∀ r reg, st.regions.get r = some reg → 0 < reg.len) :
    MirMemAgreesRegions (st.writeCell addr newVal) (bitsDiff mask kill) := by
  intro r hAlive
  rw [bitsTest_bitsDiff] at hAlive
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAlive
  rcases hAlive with ⟨hInMask, hNotKilled⟩
  rcases hAgree r hInMask with ⟨reg, v, hReg, hVal, hMem⟩
  refine ⟨reg, v, hReg, hVal, ?_⟩
  have hNe : reg.base ≠ addr := by
    intro hEq
    subst hEq
    have hPos : 0 < reg.len := hNonEmpty r reg hReg
    have hContains : reg.contains reg.base = true := by
      unfold MirRegion.contains
      simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true]
      exact ⟨Nat.le_refl _, by omega⟩
    have hKilled := hCovers r reg hReg hContains
    rw [hKilled] at hNotKilled
    nomatch hNotKilled
  rw [MirSt.writeCell_ne st newVal hNe]
  exact hMem

/-- Checker predicate: a store with kill mask `kill` never kills any value live after the store
    (`liveAfter` from a verified post-fixpoint `LiveSet`). -/
@[inline] def checkStoreLiveSafe (liveAfter kill : Nat) : Bool :=
  bitsDisjoint liveAfter kill

/-- **Memory Bridge 2b — Post-fixpoint `LiveSet` liveness check on stores**:
    If `checkStoreLiveSafe liveAfter kill = true`, then no region fact whose bit is set in
    `liveAfter` is cleared by `bitsDiff mask kill`, and every live fact survives the store intact. -/
theorem mir_store_live_safe_sound {st : MirSt} {mask liveAfter kill addr : Nat} {newVal : Val}
    (hAgree : MirMemAgreesRegions st mask)
    (hCovers : KillMaskCoversAddr st addr kill)
    (hNonEmpty : ∀ r reg, st.regions.get r = some reg → 0 < reg.len)
    (hLiveSafe : checkStoreLiveSafe liveAfter kill = true)
    {r : Nat} (hInMask : bitsTest mask r = true) (hLive : bitsTest liveAfter r = true) :
    bitsTest (bitsDiff mask kill) r = true ∧
    ∃ (reg : MirRegion) (v : Val),
      st.regions.get r = some reg ∧
      st.regionVal r = some v ∧
      (st.writeCell addr newVal).mem reg.base = some v := by
  have hNotKill : bitsTest kill r = false := bitsDisjoint_spec hLiveSafe r hLive
  have hSurv : bitsTest (bitsDiff mask kill) r = true := by
    rw [bitsTest_bitsDiff, hInMask, hNotKill]; rfl
  exact ⟨hSurv, mir_store_kill_mask_sound hAgree hCovers hNonEmpty r hSurv⟩

/-! ### 5.2. In-Place `SetField` / `Update` & `&mut` Calls via `wf_tokens_disjoint` -/

/-- Address membership helper for a `Tok.Cells` token in `Pcb.Wf`. -/
theorem cells_tok_contains_addr {base elemTy : Nat} {cells : OptValRadix} {i : Nat} {cv : OptVal}
    (hGet : cells.toRadix.get i = some cv) (hNotCarved : cv ≠ .carved) :
    valAddr (.Tok (.Cells base elemTy cells)) (base + i) := by
  simp only [valAddr, tokAddr]
  left
  exact ⟨i, cv, hGet, hNotCarved, rfl⟩

/-- **Memory Bridge 3a — In-place `SetField` via consumed aggregate ownership**. -/
theorem mir_inplace_setfield_sound {st : MirSt} {aggAddr otherAddr : Nat} {newField : Val}
    (hDisj : otherAddr ≠ aggAddr) :
    (st.writeCell aggAddr newField).mem aggAddr = some newField ∧
    (st.writeCell aggAddr newField).mem otherAddr = st.mem otherAddr :=
  ⟨MirSt.writeCell_self st aggAddr newField, MirSt.writeCell_ne st newField hDisj⟩

/-- **Memory Bridge 3b — In-place `Update` via consumed array ownership**. -/
theorem mir_inplace_update_sound {st : MirSt} {arrBase idx j : Nat} {newElem : Val}
    (hNe : j ≠ idx) :
    (st.writeCell (arrBase + idx) newElem).mem (arrBase + idx) = some newElem ∧
    (st.writeCell (arrBase + idx) newElem).mem (arrBase + j) = st.mem (arrBase + j) :=
  ⟨MirSt.writeCell_self st (arrBase + idx) newElem,
   MirSt.writeCell_ne st newElem (by omega)⟩

/-- **Memory Bridge 3c — `&mut` Calls & Disjoint Token Writes via `Pcb.wf_tokens_disjoint`**:
    In any `wf` Core program under a token-respecting oracle `Wo.keepsExt p.externs`, for ANY
    reachable live value set `liveVals` containing two distinct live token values `v1` and `v2`
    at positions `i ≠ j` (e.g. an outer container and a split-out `&mut` element `groups[i].push(x)`),
    `Pcb.wf_tokens_disjoint` guarantees every address `a1` owned by `v1` is strictly distinct
    from every address `a2` owned by `v2`, so storing through `v1` at `a1` never alters `st.mem a2`. -/
theorem mir_mut_call_disjoint_sound {Wo : Oracle} {X : Exts}
    {p : Prog (CoreD Wo X)} {f : FunId}
    {args : List Val} {tr0 : CoreTrace}
    (hWf : wf p f = true)
    (hKeeps : Wo.keepsExt p.externs)
    (hTyped : fnArgsTokTyped p f args)
    (hDisj : valsDisjoint args)
    {liveVals : List Val} (hLive : ReachableLive p f args tr0 liveVals)
    {i j : Nat} {v1 v2 : Val}
    (hi : listNth liveVals i = some v1) (hj : listNth liveVals j = some v2) (hne : i ≠ j)
    {a1 a2 : Nat} (ha1 : valAddr v1 a1) (ha2 : valAddr v2 a2)
    (st : MirSt) (newVal : Val) :
    a1 ≠ a2 ∧ (st.writeCell a1 newVal).mem a2 = st.mem a2 := by
  have hLiveDisj : valsDisjoint liveVals :=
    wf_tokens_disjoint hWf hKeeps hTyped hDisj hLive
  have hIff := (valsDisjoint_iff_listNth liveVals).mp hLiveDisj
  have hPair : twoValsDisj v1 v2 := hIff.2 i j v1 v2 hne hi hj
  have hAddrNe : a1 ≠ a2 := by
    intro hEq; subst hEq
    exact hPair a1 ⟨ha1, ha2⟩
  exact ⟨hAddrNe, MirSt.writeCell_ne st newVal (Ne.symm hAddrNe)⟩

/-! ### 5.3. `SliceOf` with `Freeze` / `Thaw` Token Discipline -/

/-- Mark token region `rBit` as frozen (shared read-only) in `MirSt.frozen`. -/
@[inline] def MirSt.freezeRegion (st : MirSt) (rBit : Nat) : MirSt :=
  { st with frozen := bitsSet st.frozen rBit }

/-- Thaw token region `rBit` back to exclusive mutable access in `MirSt.frozen`,
    permitted only when all slices derived from `rBit` are dead (`bitsDisjoint liveAfter derivedSlices`). -/
@[inline] def MirSt.thawRegion (st : MirSt) (rBit : Nat) (liveAfter derivedSlices : Nat) : Option MirSt :=
  if bitsDisjoint liveAfter derivedSlices then
    some { st with frozen := bitsClear st.frozen rBit }
  else none

/-- Guard checked before mutating region `rBit`: refuses any write while `rBit` is frozen. -/
@[inline] def mirWriteAllowed (st : MirSt) (rBit : Nat) : Bool :=
  !(bitsTest st.frozen rBit)

/-- **Memory Bridge 4a — Writes to frozen regions are refused**. -/
theorem mir_frozen_write_refused (st : MirSt) (rBit : Nat) :
    mirWriteAllowed (st.freezeRegion rBit) rBit = false := by
  unfold mirWriteAllowed MirSt.freezeRegion
  dsimp only
  rw [bitsTest_set_self]
  rfl

/-- **Memory Bridge 4b — `Freeze` → `SliceOf` → `Thaw` Token Discipline**. -/
theorem mir_freeze_sliceof_thaw_sound {X : Exts}
    (st : MirSt) (rBit base elemTy : Nat) (cells : OptValRadix) (rad : Radix Val)
    (liveAfter derivedSlices : Nat)
    (hFreezeCells : freezeCellsToSliceAux cells (Radix.depthFor cells.size) cells.size .empty = some rad)
    (hDerivedDead : bitsDisjoint liveAfter derivedSlices = true) :
    let stF := st.freezeRegion rBit
    let vr := ValRadix.ofRadix rad
    mirWriteAllowed stF rBit = false ∧
    mirStepOp X (.SliceOf elemTy) [.Ptr base, .TokRef (.Cells base elemTy cells)] stF =
      .Next [.Slice base vr.size vr, .TokRef (.Cells base elemTy cells)] stF ∧
    mirValMatchesCore (.Arr vr) (.Slice base vr.size vr) ∧
    ∃ stT : MirSt,
      stF.thawRegion rBit liveAfter derivedSlices = some stT ∧
      mirWriteAllowed stT rBit = true ∧
      stT.mem = st.mem ∧
      (∀ r' : Nat, r' ≠ rBit → bitsTest stT.frozen r' = bitsTest st.frozen r') := by
  dsimp only
  refine ⟨mir_frozen_write_refused st rBit, ?_, ⟨rfl, rfl⟩, ?_⟩
  · simp [mirStepOp, hFreezeCells]
  · refine ⟨{ st.freezeRegion rBit with frozen := bitsClear (st.freezeRegion rBit).frozen rBit }, ?_, ?_, rfl, ?_⟩
    · simp [MirSt.thawRegion, hDerivedDead]
    · unfold mirWriteAllowed; dsimp only; rw [bitsTest_clear_self]; rfl
    · intro r' hne
      dsimp only [MirSt.freezeRegion]
      rw [bitsTest_clear_ne _ rBit r' hne, bitsTest_set_ne _ rBit r' hne]

/-! ### 5.4. Calls with `MachIface` Footprint Frames -/

/-- **Memory Bridge 5 — Calls with `MachIface` Footprint Frames**:
    Every caller region fact whose bit `r` is outside `gi.footprint` survives a callee
    satisfying `MirFootprintFrame gi.footprint st0 st1`. -/
theorem mir_call_footprint_frame_sound {gi : MachIface} {st0 st1 : MirSt} {mask : Nat}
    (hAgree0 : MirMemAgreesRegions st0 mask)
    (hFrame : MirFootprintFrame gi.footprint st0 st1)
    (hNonEmpty : ∀ r reg, st0.regions.get r = some reg → 0 < reg.len)
    (hRegPres : ∀ r, bitsTest gi.footprint r = false →
      st1.regions.get r = st0.regions.get r ∧ st1.regionVal r = st0.regionVal r) :
    MirMemAgreesRegions st1 (bitsDiff mask gi.footprint) := by
  intro r hAlive
  rw [bitsTest_bitsDiff] at hAlive
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hAlive
  rcases hAlive with ⟨hInMask, hOutFp⟩
  rcases hAgree0 r hInMask with ⟨reg, v, hReg0, hVal0, hMem0⟩
  rcases hRegPres r hOutFp with ⟨hRegEq, hValEq⟩
  have hPos : 0 < reg.len := hNonEmpty r reg hReg0
  have hContains : reg.contains reg.base = true := by
    unfold MirRegion.contains
    simp only [Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true]
    exact ⟨Nat.le_refl _, by omega⟩
  refine ⟨reg, v, by rw [hRegEq]; exact hReg0, by rw [hValEq]; exact hVal0, ?_⟩
  rw [hFrame r reg hOutFp hReg0 reg.base hContains]
  exact hMem0

/-! ### 5.5. `NoTrap`-Cited Check Dropping -/

/-- **Memory Bridge 6a — `NoTrap`-cited `Chk` → `Wrap` elision**. -/
theorem mir_notrap_drop_chk_sound (b : Bin) (sg : Sg) (w : W) (pk : PrimKey) (tag : SurfTag)
    (hSign : pk.isSigned = Sg.beq sg .S) :
    coreMirCheckPurePair { op := .Chk b sg w, tag := tag } (.Wrap b w pk) = true := by
  unfold coreMirCheckPurePair mirIsPureB
  simp only [Bool.true_and, Bool.or_eq_true]
  right
  have hB : Bin.beq b b = true := by cases b <;> rfl
  have hW : W.beq w w = true := w_beq_refl w
  have hS : Bool.beq pk.isSigned (Sg.beq sg .S) = true := by rw [hSign]; cases Sg.beq sg .S <;> rfl
  simp [hB, hW, hS]

/-- **Memory Bridge 6b — `NoTrap`-cited `Index` → `IndexU` & `Update` → `UpdateU` elision**. -/
theorem mir_notrap_drop_index_sound (tag : SurfTag) :
    coreMirCheckPurePair { op := .Index, tag := tag } .IndexU = true := by
  rfl

theorem mir_notrap_drop_update_sound (tag : SurfTag) :
    coreMirCheckPurePair { op := .Update, tag := tag } .UpdateU = true := by
  rfl

/-- **Memory Bridge 6c — End-to-End `NoTrap` + `SimCoreMir` Soundness**:
    Combining `Pcb.no_trap_of_core_eq` with `Pcb.Sim.sound_prog` on `corr_core_mir` delivers
    full `refines_at_upto` refinement from Core to MIR with all cited `NoTrap` checks elided. -/
theorem mir_notrap_sim_sound {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (q : Prog (MirD Wo X))
    (fid : FunId) (fa : Fun (CoreD Wo X)) (fb : Fun (MirD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) (n : Nat)
    (hWf : wf p fid = true)
    (hNoTrapRow : ∀ fd, p.funs.get fid = some fd → fd.spec.contract.rows.has_trap = false)
    (hSafeEq : core_eq_safe p fid)
    (hRules : (simCites w).rules.all rule_check = true)
    (hMatchA : (coreDialectBoundary Wo X).specMatchesIface fa fi)
    (hMatchB : (mirDialectBoundary Wo X).specMatchesIface fb fi)
    (hCheck : sim_check_core_mir Wo X fa fb fi w callees = true)
    (hGetFa : p.funs.get fid = some fa)
    (hGetFb : q.funs.get fid = some fb)
    (hExtEq : p.externs = q.externs)
    (hCalls : calls_refine p q callees n)
    (hIndCov : funHasCallInd fb = true → ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi) :
    refines_at_upto p q (iface_rel (A := CoreD Wo X) (B := MirD Wo X) fi) fid n := by
  have hCites : cites_hold_prog (A := CoreD Wo X) (corr_core_mir Wo X).symEnv p fid (simCites w) :=
    cites_hold_prog_of_core_eq (corr_core_mir Wo X).symEnv p fid (simCites w) hWf hNoTrapRow hSafeEq hRules
  exact Sim.sound_prog (corr_core_mir Wo X) fa fb fi w callees p q fid n
    hMatchA hMatchB hCheck hGetFa hGetFb hExtEq hCites hCalls hIndCov

/-- End-to-end `NoTrap` + lockstep `SimCoreMir` soundness (`sim_check_core_mir_lockstep` -> `refines_at_upto`). -/
theorem mir_notrap_sim_lockstep_sound {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (q : Prog (MirD Wo X))
    (fid : FunId) (fa : Fun (CoreD Wo X)) (fb : Fun (MirD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) (n : Nat)
    (hWf : wf p fid = true)
    (hNoTrapRow : ∀ fd, p.funs.get fid = some fd → fd.spec.contract.rows.has_trap = false)
    (hSafeEq : core_eq_safe p fid)
    (hRules : (simCites w).rules.all rule_check = true)
    (hMatchA : (coreDialectBoundary Wo X).specMatchesIface fa fi)
    (hMatchB : (mirDialectBoundary Wo X).specMatchesIface fb fi)
    (hCheck : sim_check_core_mir_lockstep Wo X fa fb fi w callees = true)
    (hGetFa : p.funs.get fid = some fa)
    (hGetFb : q.funs.get fid = some fb)
    (hExtEq : p.externs = q.externs)
    (hCalls : calls_refine p q callees n)
    (hIndCov : funHasCallInd fb = true → ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi) :
    refines_at_upto p q (iface_rel (A := CoreD Wo X) (B := MirD Wo X) fi) fid n :=
  mir_notrap_sim_sound p q fid fa fb fi w callees n hWf hNoTrapRow hSafeEq hRules
    hMatchA hMatchB (sim_check_fun_of_lockstep _ _ _ _ _ _ hCheck) hGetFa hGetFb hExtEq hCalls hIndCov

/-- Monomorphic Core→MIR operand-list matcher (zero `Dialect` / `litEq` params, zero `ite`). -/
def opndsMatchCM {Wo : Oracle} {X : Exts}
    (as_ : List (Opnd (CoreD Wo X))) (bs : List (Opnd (MirD Wo X))) : Bool :=
  match as_ with
  | [] => match bs with | [] => true | _ => false
  | a0 :: as1 =>
    match bs with
    | [] => false
    | b0 :: bs1 =>
      match (match a0 with
             | .Res k1 => match b0 with | .Res k2 => Nat.beq k1 k2 | _ => false
             | .Param k1 => match b0 with | .Param k2 => Nat.beq k1 k2 | _ => false
             | .Lit vA => match b0 with | .Lit vB => coreMirLitEq vA vB | _ => false) with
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
                   | .Lit vA => match b1 with | .Lit vB => coreMirLitEq vA vB | _ => false) with
            | false => false
            | true =>
              match as2 with
              | [] => match bs2 with | [] => true | _ => false
              | _ => opndsMatchLockstepLoop coreMirLitEq as2 bs2

private theorem opndsMatchCM_eq {Wo : Oracle} {X : Exts}
    (as_ : List (Opnd (CoreD Wo X))) (bs : List (Opnd (MirD Wo X))) :
    opndsMatchCM as_ bs = opndsMatchLockstep coreMirLitEq as_ bs := by
  cases as_ with
  | nil => cases bs <;> rfl
  | cons a0 as1 =>
    cases bs with
    | nil => rfl
    | cons b0 bs1 =>
      unfold opndsMatchCM opndsMatchLockstep
      cases a0 <;> cases b0 <;> dsimp only <;> try rfl
      all_goals
        cases as1 with
        | nil => cases bs1 <;> rfl
        | cons a1 as2 =>
          cases bs1 with
          | nil => rfl
          | cons b1 bs2 =>
            cases a1 <;> cases b1 <;> dsimp only <;> try rfl
            all_goals (cases as2 <;> cases bs2 <;> rfl)

/-- Flat 1-scrutinee monomorphic direct-call fast path for Core→MIR (zero `match_1`, zero `ite`, `treeGetFunIdFast`). -/
def checkCallCMFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (CoreD Wo X) (MirD Wo X)) (bSrc bTgt atIdx : Nat)
    (calleeA calleeB : Callee) (argsA : List (Opnd (CoreD Wo X))) (argsB : List (Opnd (MirD Wo X)))
    (resTysA : List TyIx) (resTysB : List MirRegTy) : Bool :=
  match calleeA with
  | .Direct gA =>
    match calleeB with
    | .Direct gB =>
      FunId.beq gA gB &&
      (match treeGetFunIdFast ctx.callees gA with
       | some gi => Nat.beq argsA.length gi.arity && Nat.beq resTysA.length gi.retArity && Nat.beq resTysB.length gi.retArity
       | none => false) &&
      opndsMatchCM argsA argsB
    | .Extern _ => false
  | .Extern _ =>
    checkLockstepCallCold coreMirLitEq ctx.fa ctx.fb ctx.w ctx.callees bSrc bTgt atIdx calleeA calleeB argsA argsB resTysA resTysB

private theorem checkCallCMFast_implies {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (CoreD Wo X) (MirD Wo X)) (bSrc bTgt atIdx : Nat)
    (calleeA calleeB : Callee) (argsA : List (Opnd (CoreD Wo X))) (argsB : List (Opnd (MirD Wo X)))
    (resTysA : List TyIx) (resTysB : List MirRegTy)
    (h : checkCallCMFast ctx bSrc bTgt atIdx calleeA calleeB argsA argsB resTysA resTysB = true) :
    checkLockstepCallCold coreMirLitEq ctx.fa ctx.fb ctx.w ctx.callees bSrc bTgt atIdx calleeA calleeB argsA argsB resTysA resTysB = true := by
  cases calleeA with
  | Extern _ => exact h
  | Direct gA =>
    cases calleeB with
    | Extern _ => nomatch h
    | Direct gB =>
      unfold checkCallCMFast at h; dsimp only at h
      simp only [treeGetFunIdFast_eq, Bool.and_eq_true] at h
      rcases h with ⟨⟨hF, hGi⟩, hArgs⟩
      rw [opndsMatchCM_eq] at hArgs
      have hGeq := FunId.eq_of_beq hF; subst hGeq
      have hLenAB : argsA.length = argsB.length := by
        have hLoop : ∀ (xs : List (Opnd (CoreD Wo X))) (ys : List (Opnd (MirD Wo X))),
            opndsMatchLockstepLoop coreMirLitEq xs ys = true → xs.length = ys.length := by
          intro xs; induction xs with
          | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => nomatch h
          | cons x xs ih =>
            intro ys h; cases ys with | nil => nomatch h | cons y ys =>
              change (match opndMatchLockstep coreMirLitEq x y with | true => opndsMatchLockstepLoop coreMirLitEq xs ys | false => false) = true at h
              cases h1 : opndMatchLockstep coreMirLitEq x y with
              | false => rw [h1] at h; nomatch h
              | true => rw [h1] at h; dsimp only at h; simp [ih ys h]
        have hMT : ∀ {c t : Bool}, (match c with | false => false | true => t) = true → t = true := by
          intro c t; cases c <;> simp
        clear hGi hF
        cases argsA with
        | nil => cases argsB with | nil => rfl | cons _ _ => nomatch hArgs
        | cons a0 as1 =>
          cases argsB with | nil => nomatch hArgs | cons b0 bs1 =>
          unfold opndsMatchLockstep at hArgs; dsimp only at hArgs
          have h1 := hMT hArgs
          cases as1 with
          | nil => cases bs1 with | nil => rfl | cons _ _ => nomatch h1
          | cons a1 as2 =>
            cases bs1 with | nil => nomatch h1 | cons b1 bs2 =>
            dsimp only at h1
            have h2 := hMT h1
            cases as2 with
            | nil => cases bs2 with | nil => rfl | cons _ _ => nomatch h2
            | cons a2 as3 => simp [hLoop (a2 :: as3) bs2 h2]
      unfold checkLockstepCallCold; dsimp only [Callee.beq]
      cases hG : ctx.callees.get gA with
      | none => rw [hG] at hGi; nomatch hGi
      | some gi =>
        rw [hG] at hGi; simp only [Bool.and_eq_true, Nat.beq_eq] at hGi
        rcases hGi with ⟨⟨hAr, hRA⟩, hRB⟩
        simp only [hF, hArgs, ← hLenAB, hAr, hRA, hRB, Nat.beq_refl, Bool.and_true]

/-- Monomorphic 4-arg region-free lockstep step for Core→MIR (zero `ite`, zero `match_1`). -/
def walkCMStepFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (CoreD Wo X) (MirD Wo X)) (bSrc bTgt : Nat)
    (hdB : Inst (MirD Wo X) × List MirRegTy)
    (ih : Nat → List (Inst (CoreD Wo X) × List TyIx) → List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (atIdx : Nat) (remA : List (Inst (CoreD Wo X) × List TyIx))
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
            match coreMirClassifyPair oA oB with
            | .pureTotal =>
              match opndsMatchCM argOpndsA argOpndsB with
              | false => none
              | true =>
                match hdA.2 with
                | [_] => match hdB.2 with | [_] => ih (Nat.add atIdx 1) restA restWalk remFacts | _ => none
                | _ => none
            | .pureMayTrap =>
              match checkLockstepNoTrap ctx.fa bSrc bTgt atIdx remFacts with
              | none => none
              | some rf' =>
                match opndsMatchCM argOpndsA argOpndsB with
                | false => none
                | true =>
                  match hdA.2 with
                  | [_] => match hdB.2 with | [_] => ih (Nat.add atIdx 1) restA restWalk rf' | _ => none
                  | _ => none
            | .sync =>
              match checkLockstepSyncCold ctx.K coreMirLitEq ctx.fa ctx.fb ctx.w bSrc bTgt atIdx oB argOpndsA argOpndsB hdA.2 hdB.2 entry 0 [] with
              | some (rm', []) =>
                match Nat.beq rm' 0 with
                | true => ih (Nat.add atIdx 1) restA restWalk remFacts
                | false => none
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
        match checkCallCMFast ctx bSrc bTgt atIdx calleeA calleeB argOpndsA argOpndsB hdA.2 hdB.2 with
        | true => ih (Nat.add atIdx 1) restA remWalk remFacts
        | false => none
      | _ => none
    | .CallInd fnOpndB argOpndsB =>
      match hdA.1 with
      | .CallInd fnOpndA argOpndsA =>
        match checkLockstepCallIndCold coreMirLitEq fnOpndA argOpndsA fnOpndB argOpndsB hdA.2 hdB.2 with
        | true => ih (Nat.add atIdx 1) restA remWalk remFacts
        | false => none
      | _ => none

def walkCMInstsFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (CoreD Wo X) (MirD Wo X)) (bSrc bTgt : Nat)
    (termA : Term (CoreD Wo X)) (termB : Term (MirD Wo X))
    (atIdx : Nat) (remA : List (Inst (CoreD Wo X) × List TyIx))
    (remWalk : List WalkEntry) (remFacts : List FactUse)
    (remB : List (Inst (MirD Wo X) × List MirRegTy)) :
    Option (List WalkEntry × List FactUse) :=
  @List.rec (Inst (MirD Wo X) × List MirRegTy)
    (fun _ =>
      Nat → List (Inst (CoreD Wo X) × List TyIx) → List WalkEntry → List FactUse →
      Option (List WalkEntry × List FactUse))
    (fun _ remA remWalk remFacts =>
      match remA with
      | [] =>
        match checkLockstepTerm coreMirLitEq ctx.fa ctx.fb ctx.fi ctx.w.heads ctx.callees termA termB with
        | true => some (remWalk, remFacts)
        | false => none
      | _ => none)
    (fun headB _ ih atIdx remA remWalk remFacts =>
      walkCMStepFast ctx bSrc bTgt headB ih atIdx remA remWalk remFacts)
    remB atIdx remA remWalk remFacts

def checkCMBlockFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (CoreD Wo X) (MirD Wo X)) (bTgt : Nat) (blkB : Block (MirD Wo X))
    (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  match treeGetNatFast ctx.w.heads bTgt with
  | none => none
  | some hm =>
    match hm.lockstep with
    | false => none
    | true =>
      match treeGetNatFast ctx.fa.blocks hm.srcBlk with
      | none => none
      | some blkA =>
        let np := blkA.params.length
        match Nat.beq blkB.params.length np && isIdentityNodes 0 np hm.paramNodes with
        | true => walkCMInstsFast ctx hm.srcBlk bTgt blkA.term blkB.term 0 blkA.body remWalk remFacts blkB.body
        | false => none

def walkCMBlocksFast {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (CoreD Wo X) (MirD Wo X))
    (t : Tree Nat (Block (MirD Wo X))) (remWalk : List WalkEntry) (remFacts : List FactUse) :
    Option (List WalkEntry × List FactUse) :=
  @Tree.rec Nat (Block (MirD Wo X))
    (fun _ => List WalkEntry → List FactUse → Option (List WalkEntry × List FactUse))
    (fun rw rf => some (rw, rf))
    (fun _ bTgt blkB _ ihL ihR rw rf =>
      match ihL rw rf with
      | none => none
      | some (w1, f1) =>
        match checkCMBlockFast ctx bTgt blkB w1 f1 with
        | none => none
        | some (w2, f2) => ihR w2 f2)
    t remWalk remFacts

/-- Monomorphic 4-arg region-free lockstep Core→MIR checker:
    omits `checkFunctionLiveness`, `checkTermRegionFacts`, stateful region tracking,
    and polymorphic `Dialect`/`SymCorrData` dispatch on pure ops, 2-var rules, and direct calls. -/
def sim_check_core_mir_fast (Wo : Oracle) (X : Exts)
    (fa : Fun (CoreD Wo X)) (fb : Fun (MirD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) : Bool :=
  match w.regions, w.live, w.srcCutSet with
  | .empty, .empty, .leaf =>
    match Nat.beq fa.arity fi.arity &&
          Nat.beq fb.arity fi.arity &&
          sitesIndexOkBst fa.sites w.srcPtSite &&
          sitesIndexOkBst fb.sites w.tgtPtSite &&
          (match simGetNatFast w.heads fb.entry, simGetNatFast fa.blocks fa.entry, simGetNatFast fb.blocks fb.entry with
           | some entryHm, some entryBlkA, some entryBlkB =>
             Nat.beq entryHm.srcBlk fa.entry &&
             Nat.beq entryBlkA.params.length fi.arity &&
             Nat.beq entryBlkB.params.length fi.arity &&
             isIdentityNodes 0 fi.arity entryHm.paramNodes
           | _, _, _ => false) with
    | false => false
    | true =>
      match walkCMBlocksFast ⟨corr_core_mir_data Wo X, fa, fb, fi, w, callees⟩ fb.blocks w.walk w.facts with
      | some ([], []) => true
      | _ => false
  | _, _, _ => false

private theorem walkCMInstsFast_implies {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (CoreD Wo X) (MirD Wo X)) (hK : ctx.K = corr_core_mir_data Wo X)
    (hReg : ctx.w.regions = .empty)
    (bSrc bTgt : Nat) (termA : Term (CoreD Wo X)) (termB : Term (MirD Wo X)) :
    ∀ (remB : List (Inst (MirD Wo X) × List MirRegTy))
      (atIdx : Nat) (remA : List (Inst (CoreD Wo X) × List TyIx))
      (remWalk : List WalkEntry) (remFacts : List FactUse) (res : List WalkEntry × List FactUse),
      walkCMInstsFast ctx bSrc bTgt termA termB atIdx remA remWalk remFacts remB = some res →
      walkLockstepInstsFast coreMirClassifyPair coreMirLitEq ctx bSrc bTgt 0
        termA termB atIdx remA remWalk remFacts remB = some res
  | [], _, remA, remWalk, remFacts, res, h => by
    unfold walkCMInstsFast at h; unfold walkLockstepInstsFast
    cases remA with
    | nil =>
      dsimp only at h ⊢
      cases hT : checkLockstepTerm coreMirLitEq ctx.fa ctx.fb ctx.fi ctx.w.heads ctx.callees termA termB with
      | false => rw [hT] at h; nomatch h
      | true => rw [hT] at h; simp only [hReg, checkTermRegionFacts, Bool.and_true, ↓reduceIte]; exact h
    | cons _ _ => nomatch h
  | hdB :: restB, atIdx, remA, remWalk, remFacts, res, h => by
    change walkCMStepFast ctx bSrc bTgt hdB
        (fun a rA rw rf => walkCMInstsFast ctx bSrc bTgt termA termB a rA rw rf restB)
        atIdx remA remWalk remFacts = some res at h
    change walkLockstepStepFast coreMirClassifyPair coreMirLitEq ctx bSrc bTgt 0 hdB
        (fun a rA rw rf => walkLockstepInstsFast coreMirClassifyPair coreMirLitEq ctx bSrc bTgt 0
          termA termB a rA rw rf restB)
        atIdx remA remWalk remFacts = some res
    cases remA with
    | nil => nomatch h
    | cons hdA restA =>
      rcases hdB with ⟨iB, tB⟩; rcases hdA with ⟨iA, tA⟩
      unfold walkCMStepFast at h; unfold walkLockstepStepFast
      dsimp only at h ⊢
      cases iB with
      | Op oB argOpndsB =>
        cases iA with
        | Call _ _ | CallInd _ _ => nomatch h
        | Op oA argOpndsA =>
          cases remWalk with
          | nil => nomatch h
          | cons entry restWalk =>
            dsimp only at h ⊢
            cases hER : entry.rule with
            | some r =>
              rw [hER] at h; dsimp only at h ⊢
              cases hRule : checkLockstepRuleOpCold ctx.K ctx.fa bSrc bTgt atIdx oA argOpndsA oB argOpndsB tA tB r remFacts with
              | none => rw [hRule] at h; nomatch h
              | some rf' =>
                rw [hRule] at h; dsimp only at h ⊢
                exact walkCMInstsFast_implies ctx hK hReg bSrc bTgt termA termB restB (Nat.add atIdx 1) restA restWalk rf' res h
            | none =>
              rw [hER] at h; dsimp only at h
              cases hCls : coreMirClassifyPair oA oB with
              | bad => rw [hCls] at h; nomatch h
              | pureTotal =>
                rw [hCls] at h; dsimp only at h
                rw [opndsMatchCM_eq] at h
                cases hOps : opndsMatchLockstep coreMirLitEq argOpndsA argOpndsB with
                | false => rw [hOps] at h; nomatch h
                | true =>
                  rw [hOps] at h; dsimp only at h; simp only [↓reduceIte]
                  cases tA with | nil => nomatch h | cons tA0 tAs => cases tAs with | cons _ _ => nomatch h | nil =>
                  cases tB with | nil => nomatch h | cons tB0 tBs => cases tBs with | cons _ _ => nomatch h | nil =>
                  exact walkCMInstsFast_implies ctx hK hReg bSrc bTgt termA termB restB (Nat.add atIdx 1) restA restWalk remFacts res h
              | pureMayTrap =>
                rw [hCls] at h; dsimp only at h
                cases hNT : checkLockstepNoTrap ctx.fa bSrc bTgt atIdx remFacts with
                | none => rw [hNT] at h; nomatch h
                | some rf' =>
                  rw [hNT] at h; dsimp only at h
                  rw [opndsMatchCM_eq] at h
                  cases hOps : opndsMatchLockstep coreMirLitEq argOpndsA argOpndsB with
                  | false => rw [hOps] at h; nomatch h
                  | true =>
                    rw [hOps] at h; dsimp only at h; simp only [↓reduceIte]
                    cases tA with | nil => nomatch h | cons tA0 tAs => cases tAs with | cons _ _ => nomatch h | nil =>
                    cases tB with | nil => nomatch h | cons tB0 tBs => cases tBs with | cons _ _ => nomatch h | nil =>
                    exact walkCMInstsFast_implies ctx hK hReg bSrc bTgt termA termB restB (Nat.add atIdx 1) restA restWalk rf' res h
              | sync =>
                rw [hCls] at h; dsimp only at h
                cases hSy : checkLockstepSyncCold ctx.K coreMirLitEq ctx.fa ctx.fb ctx.w bSrc bTgt atIdx oB argOpndsA argOpndsB tA tB entry 0 [] with
                | none => rw [hSy] at h; nomatch h
                | some p =>
                  rcases p with ⟨rm', ks⟩
                  rw [hSy] at h
                  cases ks with
                  | cons _ _ => nomatch h
                  | nil =>
                    dsimp only at h ⊢
                    cases hZ : Nat.beq rm' 0 with
                    | false => rw [hZ] at h; nomatch h
                    | true =>
                      rw [hZ] at h; dsimp only at h; simp only [↓reduceIte]
                      exact walkCMInstsFast_implies ctx hK hReg bSrc bTgt termA termB restB (Nat.add atIdx 1) restA restWalk remFacts res h
      | Call calleeB argOpndsB =>
        cases iA with
        | Op _ _ | CallInd _ _ => nomatch h
        | Call calleeA argOpndsA =>
          dsimp only at h ⊢
          cases hC : checkCallCMFast ctx bSrc bTgt atIdx calleeA calleeB argOpndsA argOpndsB tA tB with
          | false => rw [hC] at h; nomatch h
          | true =>
            rw [hC] at h; dsimp only at h
            rw [checkCallCMFast_implies ctx bSrc bTgt atIdx calleeA calleeB argOpndsA argOpndsB tA tB hC]
            simp only [↓reduceIte]
            exact walkCMInstsFast_implies ctx hK hReg bSrc bTgt termA termB restB (Nat.add atIdx 1) restA remWalk remFacts res h
      | CallInd fnOpndB argOpndsB =>
        cases iA with
        | Op _ _ | Call _ _ => nomatch h
        | CallInd fnOpndA argOpndsA =>
          dsimp only at h ⊢
          cases hCI : checkLockstepCallIndCold coreMirLitEq fnOpndA argOpndsA fnOpndB argOpndsB tA tB with
          | false => rw [hCI] at h; nomatch h
          | true =>
            rw [hCI] at h; dsimp only at h; simp only [↓reduceIte]
            exact walkCMInstsFast_implies ctx hK hReg bSrc bTgt termA termB restB (Nat.add atIdx 1) restA remWalk remFacts res h

private theorem walkCMBlocksFast_implies {Wo : Oracle} {X : Exts}
    (ctx : LockCtx (CoreD Wo X) (MirD Wo X)) (hK : ctx.K = corr_core_mir_data Wo X)
    (hReg : ctx.w.regions = .empty) :
    ∀ (t : Tree Nat (Block (MirD Wo X))) (rw : List WalkEntry) (rf : List FactUse) (res : List WalkEntry × List FactUse),
      walkCMBlocksFast ctx t rw rf = some res →
      walkBlocksTreeLockstepWith coreMirClassifyPair coreMirLitEq ctx t rw rf = some res
  | .leaf, _, _, _, h => h
  | .node l bTgt blkB r, rw, rf, res, h => by
    change (match walkCMBlocksFast ctx l rw rf with
      | none => none
      | some (w1, f1) =>
        match checkCMBlockFast ctx bTgt blkB w1 f1 with
        | none => none
        | some (w2, f2) => walkCMBlocksFast ctx r w2 f2) = some res at h
    change (match walkBlocksTreeLockstepWith coreMirClassifyPair coreMirLitEq ctx l rw rf with
      | none => none
      | some (w1, f1) =>
        match checkSimBlockLockstepOnly coreMirClassifyPair coreMirLitEq ctx bTgt blkB w1 f1 with
        | none => none
        | some (w2, f2) => walkBlocksTreeLockstepWith coreMirClassifyPair coreMirLitEq ctx r w2 f2) = some res
    cases hL : walkCMBlocksFast ctx l rw rf with
    | none => rw [hL] at h; nomatch h
    | some p1 =>
      rcases p1 with ⟨w1, f1⟩
      rw [hL] at h; dsimp only at h
      rw [walkCMBlocksFast_implies ctx hK hReg l rw rf (w1, f1) hL]; dsimp only
      cases hB : checkCMBlockFast ctx bTgt blkB w1 f1 with
      | none => rw [hB] at h; nomatch h
      | some p2 =>
        rcases p2 with ⟨w2, f2⟩
        rw [hB] at h; dsimp only at h
        have hB' : checkSimBlockLockstepOnly coreMirClassifyPair coreMirLitEq ctx bTgt blkB w1 f1 = some (w2, f2) := by
          unfold checkCMBlockFast at hB; unfold checkSimBlockLockstepOnly checkLockstepBlockWith
          rw [treeGetNatFast_eq] at hB
          cases hHm : ctx.w.heads.getNat bTgt with
          | none => rw [hHm] at hB; nomatch hB
          | some hm =>
            rw [hHm] at hB; dsimp only at hB ⊢
            cases hLs : hm.lockstep with
            | false => rw [hLs] at hB; nomatch hB
            | true =>
              rw [hLs] at hB; dsimp only at hB; simp only [↓reduceIte]
              rw [treeGetNatFast_eq] at hB
              cases hA : ctx.fa.blocks.getNat hm.srcBlk with
              | none => rw [hA] at hB; nomatch hB
              | some blkA =>
                rw [hA] at hB; simp only [hReg, Radix.get] at hB ⊢
                cases hPar : (Nat.beq blkB.params.length blkA.params.length && isIdentityNodes 0 blkA.params.length hm.paramNodes) with
                | false => rw [hPar] at hB; nomatch hB
                | true =>
                  rw [hPar] at hB; dsimp only at hB; simp only [↓reduceIte]
                  exact walkCMInstsFast_implies ctx hK hReg hm.srcBlk bTgt blkA.term blkB.term blkB.body 0 blkA.body w1 f1 (w2, f2) hB
        rw [hB']; dsimp only
        exact walkCMBlocksFast_implies ctx hK hReg r w2 f2 res h

theorem sim_check_core_mir_fast_implies_lockstep (Wo : Oracle) (X : Exts)
    (fa : Fun (CoreD Wo X)) (fb : Fun (MirD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface)
    (h : sim_check_core_mir_fast Wo X fa fb fi w callees = true) :
    sim_check_core_mir_lockstep Wo X fa fb fi w callees = true := by
  unfold sim_check_core_mir_fast at h
  unfold sim_check_core_mir_lockstep sim_check_fun_lockstep_with
  cases hReg : w.regions with
  | leaf _ | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hReg] at h; nomatch h
  | empty =>
    rw [hReg] at h
    cases hLiv : w.live with
    | leaf _ | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [hLiv] at h; nomatch h
    | empty =>
      rw [hLiv] at h
      cases hCut : w.srcCutSet with
      | node _ _ _ _ => rw [hCut] at h; nomatch h
      | leaf =>
        rw [hCut] at h; dsimp only at h
        have hM : ∀ {c t : Bool}, (match c with | false => false | true => t) = true → c = true ∧ t = true := by
          intro c t; cases c <;> simp
        rcases hM h with ⟨hCond, hWalk⟩
        cases hWB : walkCMBlocksFast ⟨corr_core_mir_data Wo X, fa, fb, fi, w, callees⟩ fb.blocks w.walk w.facts with
        | none => rw [hWB] at hWalk; nomatch hWalk
        | some res =>
          rcases res with ⟨rw', rf'⟩
          rw [hWB] at hWalk
          cases rw' with | cons _ _ => nomatch hWalk | nil =>
          cases rf' with | cons _ _ => nomatch hWalk | nil =>
          have hWB' := walkCMBlocksFast_implies ⟨corr_core_mir_data Wo X, fa, fb, fi, w, callees⟩ rfl hReg fb.blocks w.walk w.facts ([], []) hWB
          have hMIntro : ∀ {c t : Bool}, c = true → t = true → (match c with | false => false | true => t) = true := by
            intro c t hc ht; rw [hc, ht]
          apply hMIntro
          · have hMay : (!(corr_core_mir_data Wo X).mayExhaustB) = true := rfl
            simp only [Bool.and_eq_true] at hCond ⊢
            rcases hCond with ⟨⟨⟨⟨hA1, hA2⟩, hS1⟩, hS2⟩, hEnt⟩
            refine ⟨⟨⟨⟨⟨⟨⟨hMay, hA1⟩, hA2⟩, sitesIndexOkBst_implies _ _ hS1⟩, sitesIndexOkBst_implies _ _ hS2⟩, ?_⟩, trivial⟩, trivial⟩
            cases h1 : simGetNatFast w.heads fb.entry <;> cases h2 : simGetNatFast fa.blocks fa.entry <;>
              cases h3 : simGetNatFast fb.blocks fb.entry <;> rw [h1, h2, h3] at hEnt <;> exact hEnt
          · rw [hWB']

/-- End-to-end `NoTrap` + fast monomorphic lockstep `SimCoreMir` soundness
    (`sim_check_core_mir_fast` -> `refines_at_upto` on `{propext, Quot.sound}` only!). -/
theorem mir_notrap_sim_fast_sound {Wo : Oracle} {X : Exts}
    (p : Prog (CoreD Wo X)) (q : Prog (MirD Wo X))
    (fid : FunId) (fa : Fun (CoreD Wo X)) (fb : Fun (MirD Wo X))
    (fi : MachIface) (w : SimWitness) (callees : Tree FunId MachIface) (n : Nat)
    (hWf : wf p fid = true)
    (hNoTrapRow : ∀ fd, p.funs.get fid = some fd → fd.spec.contract.rows.has_trap = false)
    (hSafeEq : core_eq_safe p fid)
    (hRules : (simCites w).rules.all rule_check = true)
    (hMatchA : (coreDialectBoundary Wo X).specMatchesIface fa fi)
    (hMatchB : (mirDialectBoundary Wo X).specMatchesIface fb fi)
    (hCheck : sim_check_core_mir_fast Wo X fa fb fi w callees = true)
    (hGetFa : p.funs.get fid = some fa)
    (hGetFb : q.funs.get fid = some fb)
    (hExtEq : p.externs = q.externs)
    (hCalls : calls_refine p q callees n)
    (hIndCov : funHasCallInd fb = true → ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi) :
    refines_at_upto p q (iface_rel (A := CoreD Wo X) (B := MirD Wo X) fi) fid n :=
  mir_notrap_sim_lockstep_sound p q fid fa fb fi w callees n hWf hNoTrapRow hSafeEq hRules
    hMatchA hMatchB (sim_check_core_mir_fast_implies_lockstep Wo X fa fb fi w callees hCheck)
    hGetFa hGetFb hExtEq hCalls hIndCov

end
end Machine
