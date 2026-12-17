/-
  pcb/lean/Blk.lean
  Tactile Core Calculus (L2 `pcb`): Block IR Syntax, Contracts, Core Dialect & `word_view`.

  - `Dialect`, `Step`, `TrapKind`, `TrapCode`, `FunId`, `ExternId`, `OpKey`, `ExtRef`
  - Closed-block IR: `Opnd`, `Callee`, `Inst`, `Edge`, `Term`, `Block`, `Fun`, `Prog`, `Pt`
  - Core word/value types: `W`, `Sg`, `Bin`, `CmpRel`, `TyIx`, `TyShape`, `TokPrim`,
    `PrimKey`, `SurfTag`, `CoreOp`, `Tagged`
  - Unnested mutual inductives (`numNested = 0`): `Val` / `Vals` / `ValRadix` /
    `OptVal` / `OptValRadix` / `Tok`, and `CoreExpr` / `CoreExprs`
  - Specifications: `Clause`, `Contract`, `HeadSpec`, `FunSpec`, `ExternSig`, `NoTrap`
  - World & extensions: `CoreTrace`, `Oracle`, `Exts`, `CoreD`
  - `word_view` relating masked `Nat` `Word(w, n)` (`n < 2^w`) to `UInt8`..`UInt64`.

  Zero nested inductives, zero `sorry`, zero `axiom`, zero `partial`/`unsafe`.
-/

import pcb.lean.Radix

namespace Pcb
noncomputable section

/-! ## Identifiers, Traps & Points -/

/-- Built-in and user trap kinds (shared with `lang::TrapKind`). -/
inductive TrapKind : Type where
  | Overflow    : TrapKind
  | Bounds      : TrapKind
  | DivZero     : TrapKind
  | Narrow      : TrapKind
  | Unreachable : TrapKind
  | Requires    : TrapKind
  | Abort       : UInt16 → TrapKind
  deriving DecidableEq, Repr

/-- Stable 64-bit symbol hash: `(crate, item path, instance arguments)`. -/
structure FunId : Type where
  raw : UInt64
  deriving DecidableEq, Repr

@[inline] def FunId.lt (a b : FunId) : Bool := natBlt a.raw.toNat b.raw.toNat
@[inline] def FunId.beq (a b : FunId) : Bool := Nat.beq a.raw.toNat b.raw.toNat

theorem FunId.eq_of_beq {a b : FunId} (h : FunId.beq a b = true) : a = b := by
  cases a with | mk ra =>
  cases b with | mk rb =>
  have hn : ra.toNat = rb.toNat := Nat.eq_of_beq_eq_true h
  have hu : ra = rb := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  subst hu; rfl

instance : KeyOrd FunId where
  lt := FunId.lt
  eq := FunId.beq

/-- Foreign / syscall extern identifier. -/
structure ExternId : Type where
  raw : UInt64
  deriving DecidableEq, Repr

@[inline] def ExternId.lt (a b : ExternId) : Bool := natBlt a.raw.toNat b.raw.toNat
@[inline] def ExternId.beq (a b : ExternId) : Bool := Nat.beq a.raw.toNat b.raw.toNat

theorem ExternId.eq_of_beq {a b : ExternId} (h : ExternId.beq a b = true) : a = b := by
  cases a with | mk ra =>
  cases b with | mk rb =>
  have hn : ra.toNat = rb.toNat := Nat.eq_of_beq_eq_true h
  have hu : ra = rb := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  subst hu; rfl

instance : KeyOrd ExternId where
  lt := ExternId.lt
  eq := ExternId.beq

/-- Content hash key of a userland `#[ext_op(def)]` ghost definition. -/
structure OpKey : Type where
  raw : UInt64
  deriving DecidableEq, Repr

@[inline] def OpKey.lt (a b : OpKey) : Bool := natBlt a.raw.toNat b.raw.toNat
@[inline] def OpKey.beq (a b : OpKey) : Bool := Nat.beq a.raw.toNat b.raw.toNat

theorem OpKey.eq_of_beq {a b : OpKey} (h : OpKey.beq a b = true) : a = b := by
  cases a with | mk ra =>
  cases b with | mk rb =>
  have hn : ra.toNat = rb.toNat := Nat.eq_of_beq_eq_true h
  have hu : ra = rb := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  subst hu; rfl

instance : KeyOrd OpKey where
  lt := OpKey.lt
  eq := OpKey.beq

/-- Reference to a ghost kernel constant (answer function, extension op, spec helper). -/
structure ExtRef : Type where
  raw : UInt64
  deriving DecidableEq, Repr

/-- Interned identifier for clause labels. -/
structure Name : Type where
  raw : UInt64
  deriving DecidableEq, Repr

/-- Source span metadata attached to contract clauses (outside semantic hashes). -/
structure Span : Type where
  file : Nat
  lo   : Nat
  hi   : Nat
  deriving DecidableEq, Repr

/-- Located trap observation carrying kind, function, and site index. -/
structure TrapCode : Type where
  kind  : TrapKind
  «fun» : FunId
  site  : Nat
  deriving DecidableEq, Repr

/-- Program point within a function: block index and 0-based instruction index
    (`at == body.length` denotes the block's terminator). -/
structure Pt : Type where
  blk  : Nat
  «at» : Nat
  deriving DecidableEq, Repr

@[inline] def Pt.beq (a b : Pt) : Bool :=
  match Nat.beq a.blk b.blk with
  | false => false
  | true => Nat.beq a.«at» b.«at»

theorem Pt.eq_of_beq {a b : Pt} (h : Pt.beq a b = true) : a = b := by
  cases a with | mk ab aa =>
  cases b with | mk bb ba =>
  unfold Pt.beq at h
  cases hb : Nat.beq ab bb with
  | false => simp [hb] at h
  | true =>
    simp [hb] at h
    have h1 := Nat.eq_of_beq_eq_true hb
    subst h1; subst h; rfl

/-- Proved safety fact at a numbered site: no run from `pre` traps there. -/
structure NoTrap : Type where
  «fun» : FunId
  site  : Nat
  deriving DecidableEq, Repr

/-! ## Dialect Interface & Closed-Block IR Syntax -/

/-- Outcome of executing one dialect operation (`Exhausted`: `a64.phys` only). -/
inductive Step (V : Type u) (S : Type v) : Type (max u v) where
  | Next      : List V → S → Step V S
  | Trap      : TrapKind → Step V S
  | Exhausted : Step V S
  | Stuck     : Step V S
  deriving DecidableEq, Repr

/-- A dialect of the proof-carrying block calculus. -/
structure Dialect : Type 1 where
  Val      : Type
  St       : Type
  Op       : Type
  Ty       : Type
  Spec     : Type
  op       : Op → List Val → St → Step Val St
  test     : Val → Option Bool
  key      : Val → Option Nat
  fnTarget : Val → Option FunId := fun _ => none
  extCall  : ExternId → List Val → St → Step Val St := fun _ _ _ => .Stuck

/-- Block-local operand: block parameter, earlier instruction result, or literal. -/
inductive Opnd (D : Dialect) : Type where
  | Param : Nat → Opnd D
  | Res   : Nat → Opnd D
  | Lit   : D.Val → Opnd D

/-- Direct function or extern call target. -/
inductive Callee : Type where
  | Direct : FunId → Callee
  | Extern : ExternId → Callee
  deriving DecidableEq, Repr

/-- Straight-line instruction inside a closed block. -/
inductive Inst (D : Dialect) : Type where
  | Op      : D.Op → List (Opnd D) → Inst D
  | Call    : Callee → List (Opnd D) → Inst D
  | CallInd : Opnd D → List (Opnd D) → Inst D

/-- Control-flow edge passing arguments to target block `to`'s parameters. -/
structure Edge (D : Dialect) : Type where
  to   : Nat
  args : List (Opnd D)

/-- Block terminator: all real control flow splits here. -/
inductive Term (D : Dialect) : Type where
  | Jump     : Edge D → Term D
  | Branch   : Opnd D → Edge D → Edge D → Term D
  | Switch   : Opnd D → Tree Nat (Edge D) → Edge D → Term D
  | TailCall : Callee → List (Opnd D) → Term D
  | Return   : List (Opnd D) → Term D
  | Trap     : TrapCode → Term D

/-- Closed basic block: reads only `params` and `body`'s own sequentially-numbered results. -/
structure Block (D : Dialect) : Type where
  params : List D.Ty
  body   : List (Inst D × List D.Ty)
  term   : Term D

/-- Function in dialect `D` with literal `Tree` maps for blocks and trap/call sites. -/
structure Fun (D : Dialect) : Type where
  arity  : Nat
  blocks : Tree Nat (Block D)
  entry  : Nat
  sites  : Tree Nat Pt
  spec   : D.Spec

/-! ## Core Word Widths, Arithmetic Operators & `word_view` -/

/-- Machine word widths in Core. -/
inductive W : Type where
  | W8  : W
  | W16 : W
  | W32 : W
  | W64 : W
  deriving DecidableEq, Repr

/-- Signedness of a Core operation (values themselves are signless bit patterns). -/
inductive Sg : Type where
  | U : Sg
  | S : Sg
  deriving DecidableEq, Repr

/-- Binary word operations. -/
inductive Bin : Type where
  | Add : Bin
  | Sub : Bin
  | Mul : Bin
  | Div : Bin
  | Rem : Bin
  | And : Bin
  | Or  : Bin
  | Xor : Bin
  | Shl : Bin
  | Shr : Bin
  deriving DecidableEq, Repr

/-- Word comparison relations. -/
inductive CmpRel : Type where
  | Eq : CmpRel
  | Ne : CmpRel
  | Lt : CmpRel
  | Le : CmpRel
  deriving DecidableEq, Repr

/-- Bit width `8`, `16`, `32`, or `64`. -/
@[inline] def W.bits : W → Nat
  | .W8  => 8
  | .W16 => 16
  | .W32 => 32
  | .W64 => 64

/-- Word modulus `2^w` as a pre-folded `Nat` constant for fast GMP masking. -/
@[inline] def W.modulus : W → Nat
  | .W8  => 256
  | .W16 => 65536
  | .W32 => 4294967296
  | .W64 => 18446744073709551616

/-- Signed sign-bit weight `2^(w - 1)`. -/
@[inline] def W.half : W → Nat
  | .W8  => 128
  | .W16 => 32768
  | .W32 => 2147483648
  | .W64 => 9223372036854775808

/-- All-ones mask `2^w - 1`. -/
@[inline] def W.maxVal : W → Nat
  | .W8  => 255
  | .W16 => 65535
  | .W32 => 4294967295
  | .W64 => 18446744073709551615

theorem W.modulus_eq_pow (w : W) : w.modulus = 2 ^ w.bits := by
  cases w <;> rfl

theorem W.modulus_pos (w : W) : 0 < w.modulus := by
  cases w <;> decide

@[inline] def W.beq (a b : W) : Bool :=
  match a, b with
  | .W8, .W8 | .W16, .W16 | .W32, .W32 | .W64, .W64 => true
  | _, _ => false

@[inline] def Sg.beq (a b : Sg) : Bool :=
  match a, b with
  | .U, .U | .S, .S => true
  | _, _ => false

@[inline] def Bin.beq (a b : Bin) : Bool :=
  match a, b with
  | .Add, .Add | .Sub, .Sub | .Mul, .Mul | .Div, .Div | .Rem, .Rem
  | .And, .And | .Or, .Or | .Xor, .Xor | .Shl, .Shl | .Shr, .Shr => true
  | _, _ => false

@[inline] def CmpRel.beq (a b : CmpRel) : Bool :=
  match a, b with
  | .Eq, .Eq | .Ne, .Ne | .Lt, .Lt | .Le, .Le => true
  | _, _ => false

theorem W.eq_of_beq {a b : W} (h : W.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Corresponding Lean statement-level `UIntN` type for width `w`. -/
@[reducible] def W.WordTy : W → Type
  | .W8  => UInt8
  | .W16 => UInt16
  | .W32 => UInt32
  | .W64 => UInt64

/-- Bridge from masked `Nat` word `Word(w, n)` to Lean's `UInt8`/`UInt16`/`UInt32`/`UInt64`.
     -/
def word_view : (w : W) → Nat → w.WordTy
  | .W8,  n => UInt8.ofNat n
  | .W16, n => UInt16.ofNat n
  | .W32, n => UInt32.ofNat n
  | .W64, n => UInt64.ofNat n

/-- Underlying `Nat` bit pattern of a Lean `UIntN` value. -/
def W.fromUInt : (w : W) → w.WordTy → Nat
  | .W8,  u => u.toNat
  | .W16, u => u.toNat
  | .W32, u => u.toNat
  | .W64, u => u.toNat

theorem word_view_toNat_mod (w : W) (n : Nat) :
    w.fromUInt (word_view w n) = n % w.modulus := by
  cases w
  · exact UInt8.toNat_ofNat
  · exact UInt16.toNat_ofNat
  · exact UInt32.toNat_ofNat
  · exact UInt64.toNat_ofNat

/-- For well-formed `Word(w, n)` (`n < 2^w`), `word_view` preserves `n` losslessly. -/
theorem word_view_toNat (w : W) (n : Nat) (h : n < w.modulus) :
    w.fromUInt (word_view w n) = n := by
  rw [word_view_toNat_mod]
  exact Nat.mod_eq_of_lt h

theorem word_view_lt (w : W) (u : w.WordTy) :
    w.fromUInt u < w.modulus := by
  cases w
  · exact UInt8.toNat_lt u
  · exact UInt16.toNat_lt u
  · exact UInt32.toNat_lt u
  · exact UInt64.toNat_lt u

theorem word_view_fromUInt (w : W) (u : w.WordTy) :
    word_view w (w.fromUInt u) = u := by
  cases w
  · exact UInt8.ofNat_toNat
  · exact UInt16.ofNat_toNat
  · exact UInt32.ofNat_toNat
  · exact UInt64.ofNat_toNat

theorem word_view_mask (w : W) (n : Nat) :
    word_view w (n % w.modulus) = word_view w n := by
  cases w
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (n % 256) % 256 = n % 256; exact Nat.mod_mod n 256
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (n % 65536) % 65536 = n % 65536; exact Nat.mod_mod n 65536
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (n % 4294967296) % 4294967296 = n % 4294967296; exact Nat.mod_mod n 4294967296
  · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (n % 18446744073709551616) % 18446744073709551616 = n % 18446744073709551616
    exact Nat.mod_mod n 18446744073709551616

theorem word_view_u64_add (a b : Nat) :
    word_view .W64 ((a + b) % W.W64.modulus) = word_view .W64 a + word_view .W64 b := by
  rw [word_view_mask]
  exact UInt64.ofNat_add a b

theorem word_view_u64_mul (a b : Nat) :
    word_view .W64 ((a * b) % W.W64.modulus) = word_view .W64 a * word_view .W64 b := by
  rw [word_view_mask]
  exact UInt64.ofNat_mul a b

/-! ## Core Types, Tokens, Mutual `Val`/`Vals` & Operations -/

/-- Dense index into `FunSpec.types` in topological (components-first) order. -/
abbrev TyIx : Type := Nat

/-- Structural type shapes in a Core function's literal type table. -/
inductive TyShape : Type where
  | Unit  : TyShape
  | Bool  : TyShape
  | Word  : W → TyShape
  | Agg   : Radix TyIx → TyShape
  | Arr   : TyIx → Nat → TyShape
  | Slice : TyIx → TyShape
  | Ptr   : TyShape
  | Fn    : TyShape
  | Tok   : TyShape
  | Param : Nat → TyShape
  deriving DecidableEq, Repr

/-- Ownership & initialization state of a byte in `Tok.Bytes`. -/
inductive ByteCell : Type where
  | carved : ByteCell         -- split/taken out; not owned by this token
  | uninit : ByteCell         -- owned, uninitialized
  | init   : Nat → ByteCell   -- owned, initialized with byte `b < 256`
  deriving DecidableEq, Repr

/-
  Mutual inductive family for `Val`, `Vals`, `ValRadix`, `OptVal`, `OptValRadix`, and `Tok`.
  Specializes sequences and 16-way radix trees mutually so that `numNested = 0` for every
  inductive in `Pcb`.
-/
mutual

inductive Val : Type where
  | Unit : Val
  | Bool : Bool → Val
  | Word : W → Nat → Val
  | Agg  : Nat → ValRadix → Val
  | Arr  : ValRadix → Val
  | Ptr  : Nat → Val
  | Fn   : FunId → Val
  | Tok  : Tok → Val

inductive Vals : Type where
  | nil  : Vals
  | cons : Val → Vals → Vals

inductive ValRadix : Type where
  | empty : ValRadix
  | leaf  : Val → ValRadix
  | node  : Nat →
      ValRadix → ValRadix → ValRadix → ValRadix →
      ValRadix → ValRadix → ValRadix → ValRadix →
      ValRadix → ValRadix → ValRadix → ValRadix →
      ValRadix → ValRadix → ValRadix → ValRadix →
      ValRadix

inductive OptVal : Type where
  | carved : OptVal
  | none   : OptVal
  | some   : Val → OptVal

inductive OptValRadix : Type where
  | empty : OptValRadix
  | leaf  : OptVal → OptValRadix
  | node  : Nat →
      OptValRadix → OptValRadix → OptValRadix → OptValRadix →
      OptValRadix → OptValRadix → OptValRadix → OptValRadix →
      OptValRadix → OptValRadix → OptValRadix → OptValRadix →
      OptValRadix → OptValRadix → OptValRadix → OptValRadix →
      OptValRadix

inductive Tok : Type where
  | Cells : Nat → TyIx → OptValRadix → Tok
  | Bytes : Nat → Radix ByteCell → Tok
  | Pair  : Tok → Tok → Tok
  | Empty : Tok

end

/-! ### Lossless Structural Conversions for `Vals`, `ValRadix`, `OptValRadix` -/

def Vals.toList : Vals → List Val
  | .nil => []
  | .cons v vs => v :: vs.toList

def Vals.ofList : List Val → Vals
  | [] => .nil
  | v :: vs => .cons v (Vals.ofList vs)

@[simp] theorem Vals.toList_ofList (xs : List Val) : (Vals.ofList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Vals.ofList, Vals.toList, ih]

def ValRadix.toRadix : ValRadix → Radix Val
  | .empty => .empty
  | .leaf v => .leaf v
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    .node sz
      c0.toRadix c1.toRadix c2.toRadix c3.toRadix
      c4.toRadix c5.toRadix c6.toRadix c7.toRadix
      c8.toRadix c9.toRadix c10.toRadix c11.toRadix
      c12.toRadix c13.toRadix c14.toRadix c15.toRadix

def ValRadix.ofRadix : Radix Val → ValRadix
  | .empty => .empty
  | .leaf v => .leaf v
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    .node sz
      (ofRadix c0) (ofRadix c1) (ofRadix c2) (ofRadix c3)
      (ofRadix c4) (ofRadix c5) (ofRadix c6) (ofRadix c7)
      (ofRadix c8) (ofRadix c9) (ofRadix c10) (ofRadix c11)
      (ofRadix c12) (ofRadix c13) (ofRadix c14) (ofRadix c15)

@[inline] def ValRadix.size (r : ValRadix) : Nat :=
  match r with
  | .empty => 0
  | .leaf _ => 1
  | .node sz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sz

/-- Binary-factored 4-child replacement helper for `ValRadix`. -/
def ValRadix.replaceSet4 (r : Nat) (c' a0 a1 a2 a3 : ValRadix)
    (mk : ValRadix → ValRadix → ValRadix → ValRadix → ValRadix) : ValRadix :=
  match Nat.ble r 1 with
  | true => match Nat.beq r 0 with | true => mk c' a1 a2 a3 | false => mk a0 c' a2 a3
  | false => match Nat.beq r 2 with | true => mk a0 a1 c' a3 | false => mk a0 a1 a2 c'

/-- Factored 16-way path-copying update helper for `ValRadix` preserving `sz` in O(1). -/
def ValRadix.updNode16 (r q sz : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : ValRadix)
    (ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 : Nat → Option ValRadix) :
    Option ValRadix :=
  match Nat.ble r 7 with
  | true =>
    match Nat.ble r 3 with
    | true =>
      match getApply4 r q ih0 ih1 ih2 ih3 with
      | none => none
      | some c' => some (ValRadix.replaceSet4 r c' c0 c1 c2 c3
          (fun a0 a1 a2 a3 => .node sz a0 a1 a2 a3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15))
    | false =>
      let r' := Nat.sub r 4
      match getApply4 r' q ih4 ih5 ih6 ih7 with
      | none => none
      | some c' => some (ValRadix.replaceSet4 r' c' c4 c5 c6 c7
          (fun a4 a5 a6 a7 => .node sz c0 c1 c2 c3 a4 a5 a6 a7 c8 c9 c10 c11 c12 c13 c14 c15))
  | false =>
    match Nat.ble r 11 with
    | true =>
      let r' := Nat.sub r 8
      match getApply4 r' q ih8 ih9 ih10 ih11 with
      | none => none
      | some c' => some (ValRadix.replaceSet4 r' c' c8 c9 c10 c11
          (fun a8 a9 a10 a11 => .node sz c0 c1 c2 c3 c4 c5 c6 c7 a8 a9 a10 a11 c12 c13 c14 c15))
    | false =>
      let r' := Nat.sub r 12
      match getApply4 r' q ih12 ih13 ih14 ih15 with
      | none => none
      | some c' => some (ValRadix.replaceSet4 r' c' c12 c13 c14 c15
          (fun a12 a13 a14 a15 => .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a12 a13 a14 a15))

/-- O(log_16 N) direct `@ValRadix.rec` lookup (zero `brecOn`, zero `.toRadix`). -/
def ValRadix.get (r : ValRadix) (idx : Nat) : Option Val :=
  @ValRadix.rec
    (fun _ => PUnit) (fun _ => PUnit) (fun _ => Nat → Option Val)
    (fun _ => PUnit) (fun _ => PUnit) (fun _ => PUnit)
    PUnit.unit (fun _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun _ _ _ => PUnit.unit) (fun _ _ => PUnit.unit) (fun _ => PUnit.unit)
    (fun _ => PUnit.unit) (fun _ _ => PUnit.unit)
    PUnit.unit (fun _ _ _ _ => PUnit.unit)
    (fun _ => none)
    (fun v _ i => match i with | 0 => some v | _ + 1 => none)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 i =>
      getApply16 (Nat.mod i 16) (Nat.div i 16)
        ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15)
    PUnit.unit PUnit.unit (fun _ _ => PUnit.unit)
    PUnit.unit (fun _ _ => PUnit.unit)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => PUnit.unit)
    (fun _ _ _ _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun _ _ _ _ => PUnit.unit) PUnit.unit
    r idx

/-- O(log_16 N) direct `@ValRadix.rec` path-copying update (zero `brecOn`, zero `.toRadix`/`.ofRadix`). -/
def ValRadix.upd (r : ValRadix) (idx : Nat) (v : Val) : Option ValRadix :=
  @ValRadix.rec
    (fun _ => PUnit) (fun _ => PUnit) (fun _ => Nat → Option ValRadix)
    (fun _ => PUnit) (fun _ => PUnit) (fun _ => PUnit)
    PUnit.unit (fun _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun _ _ _ => PUnit.unit) (fun _ _ => PUnit.unit) (fun _ => PUnit.unit)
    (fun _ => PUnit.unit) (fun _ _ => PUnit.unit)
    PUnit.unit (fun _ _ _ _ => PUnit.unit)
    (fun _ => none)
    (fun _ _ i => match i with | 0 => some (.leaf v) | _ + 1 => none)
    (fun sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
      ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 i =>
      ValRadix.updNode16 (Nat.mod i 16) (Nat.div i 16) sz
        c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
        ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15)
    PUnit.unit PUnit.unit (fun _ _ => PUnit.unit)
    PUnit.unit (fun _ _ => PUnit.unit)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => PUnit.unit)
    (fun _ _ _ _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun _ _ _ _ => PUnit.unit) PUnit.unit
    r idx

def OptValRadix.toRadix : OptValRadix → Radix OptVal
  | .empty => .empty
  | .leaf v => .leaf v
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    .node sz
      c0.toRadix c1.toRadix c2.toRadix c3.toRadix
      c4.toRadix c5.toRadix c6.toRadix c7.toRadix
      c8.toRadix c9.toRadix c10.toRadix c11.toRadix
      c12.toRadix c13.toRadix c14.toRadix c15.toRadix

def OptValRadix.ofRadix : Radix OptVal → OptValRadix
  | .empty => .empty
  | .leaf v => .leaf v
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    .node sz
      (ofRadix c0) (ofRadix c1) (ofRadix c2) (ofRadix c3)
      (ofRadix c4) (ofRadix c5) (ofRadix c6) (ofRadix c7)
      (ofRadix c8) (ofRadix c9) (ofRadix c10) (ofRadix c11)
      (ofRadix c12) (ofRadix c13) (ofRadix c14) (ofRadix c15)

@[inline] def OptValRadix.size (r : OptValRadix) : Nat :=
  match r with
  | .empty => 0
  | .leaf _ => 1
  | .node sz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sz

/-- Binary-factored 4-child replacement helper for `OptValRadix`. -/
def OptValRadix.replaceSet4 (r : Nat) (c' a0 a1 a2 a3 : OptValRadix)
    (mk : OptValRadix → OptValRadix → OptValRadix → OptValRadix → OptValRadix) : OptValRadix :=
  match Nat.ble r 1 with
  | true => match Nat.beq r 0 with | true => mk c' a1 a2 a3 | false => mk a0 c' a2 a3
  | false => match Nat.beq r 2 with | true => mk a0 a1 c' a3 | false => mk a0 a1 a2 c'

/-- Factored 16-way path-copying update helper for `OptValRadix` preserving `sz` in O(1). -/
def OptValRadix.updNode16 (r q sz : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : OptValRadix)
    (ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 : Nat → Option OptValRadix) :
    Option OptValRadix :=
  match Nat.ble r 7 with
  | true =>
    match Nat.ble r 3 with
    | true =>
      match getApply4 r q ih0 ih1 ih2 ih3 with
      | none => none
      | some c' => some (OptValRadix.replaceSet4 r c' c0 c1 c2 c3
          (fun a0 a1 a2 a3 => .node sz a0 a1 a2 a3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15))
    | false =>
      let r' := Nat.sub r 4
      match getApply4 r' q ih4 ih5 ih6 ih7 with
      | none => none
      | some c' => some (OptValRadix.replaceSet4 r' c' c4 c5 c6 c7
          (fun a4 a5 a6 a7 => .node sz c0 c1 c2 c3 a4 a5 a6 a7 c8 c9 c10 c11 c12 c13 c14 c15))
  | false =>
    match Nat.ble r 11 with
    | true =>
      let r' := Nat.sub r 8
      match getApply4 r' q ih8 ih9 ih10 ih11 with
      | none => none
      | some c' => some (OptValRadix.replaceSet4 r' c' c8 c9 c10 c11
          (fun a8 a9 a10 a11 => .node sz c0 c1 c2 c3 c4 c5 c6 c7 a8 a9 a10 a11 c12 c13 c14 c15))
    | false =>
      let r' := Nat.sub r 12
      match getApply4 r' q ih12 ih13 ih14 ih15 with
      | none => none
      | some c' => some (OptValRadix.replaceSet4 r' c' c12 c13 c14 c15
          (fun a12 a13 a14 a15 => .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a12 a13 a14 a15))

/-- O(log_16 N) direct `@OptValRadix.rec` lookup (zero `brecOn`, zero `.toRadix`). -/
def OptValRadix.get (r : OptValRadix) (idx : Nat) : Option OptVal :=
  @OptValRadix.rec
    (fun _ => PUnit) (fun _ => PUnit) (fun _ => PUnit)
    (fun _ => PUnit) (fun _ => Nat → Option OptVal) (fun _ => PUnit)
    PUnit.unit (fun _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun _ _ _ => PUnit.unit) (fun _ _ => PUnit.unit) (fun _ => PUnit.unit)
    (fun _ => PUnit.unit) (fun _ _ => PUnit.unit)
    PUnit.unit (fun _ _ _ _ => PUnit.unit)
    PUnit.unit (fun _ _ => PUnit.unit)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => PUnit.unit)
    PUnit.unit PUnit.unit (fun _ _ => PUnit.unit)
    (fun _ => none)
    (fun v _ i => match i with | 0 => some v | _ + 1 => none)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 i =>
      getApply16 (Nat.mod i 16) (Nat.div i 16)
        ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15)
    (fun _ _ _ _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun _ _ _ _ => PUnit.unit) PUnit.unit
    r idx

/-- O(log_16 N) direct `@OptValRadix.rec` path-copying update (zero `brecOn`, zero `.toRadix`/`.ofRadix`). -/
def OptValRadix.upd (r : OptValRadix) (idx : Nat) (v : OptVal) : Option OptValRadix :=
  @OptValRadix.rec
    (fun _ => PUnit) (fun _ => PUnit) (fun _ => PUnit)
    (fun _ => PUnit) (fun _ => Nat → Option OptValRadix) (fun _ => PUnit)
    PUnit.unit (fun _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun _ _ _ => PUnit.unit) (fun _ _ => PUnit.unit) (fun _ => PUnit.unit)
    (fun _ => PUnit.unit) (fun _ _ => PUnit.unit)
    PUnit.unit (fun _ _ _ _ => PUnit.unit)
    PUnit.unit (fun _ _ => PUnit.unit)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => PUnit.unit)
    PUnit.unit PUnit.unit (fun _ _ => PUnit.unit)
    (fun _ => none)
    (fun _ _ i => match i with | 0 => some (.leaf v) | _ + 1 => none)
    (fun sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
      ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 i =>
      OptValRadix.updNode16 (Nat.mod i 16) (Nat.div i 16) sz
        c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
        ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15)
    (fun _ _ _ _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun _ _ _ _ => PUnit.unit) PUnit.unit
    r idx

@[simp] theorem ValRadix.toRadix_ofRadix (t : Radix Val) :
    (ValRadix.ofRadix t).toRadix = t := by
  induction t with
  | empty => rfl
  | leaf _ => rfl
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 =>
    simp [ValRadix.ofRadix, ValRadix.toRadix,
          ih0, ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8, ih9, ih10, ih11, ih12, ih13, ih14, ih15]

@[simp] theorem ValRadix.ofRadix_toRadix : (r : ValRadix) → ValRadix.ofRadix r.toRadix = r
  | .empty => rfl
  | .leaf _ => rfl
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 => by
    simp [ValRadix.ofRadix, ValRadix.toRadix,
          ofRadix_toRadix c0, ofRadix_toRadix c1, ofRadix_toRadix c2, ofRadix_toRadix c3,
          ofRadix_toRadix c4, ofRadix_toRadix c5, ofRadix_toRadix c6, ofRadix_toRadix c7,
          ofRadix_toRadix c8, ofRadix_toRadix c9, ofRadix_toRadix c10, ofRadix_toRadix c11,
          ofRadix_toRadix c12, ofRadix_toRadix c13, ofRadix_toRadix c14, ofRadix_toRadix c15]

theorem ValRadix.get_eq_toRadix : (r : ValRadix) → (idx : Nat) → r.get idx = r.toRadix.get idx
  | .empty, _ => rfl
  | .leaf _, idx => by cases idx <;> rfl
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, idx => by
    change getApply16 (Nat.mod idx 16) (Nat.div idx 16)
      c0.get c1.get c2.get c3.get c4.get c5.get c6.get c7.get
      c8.get c9.get c10.get c11.get c12.get c13.get c14.get c15.get =
      getApply16 (Nat.mod idx 16) (Nat.div idx 16)
        c0.toRadix.get c1.toRadix.get c2.toRadix.get c3.toRadix.get
        c4.toRadix.get c5.toRadix.get c6.toRadix.get c7.toRadix.get
        c8.toRadix.get c9.toRadix.get c10.toRadix.get c11.toRadix.get
        c12.toRadix.get c13.toRadix.get c14.toRadix.get c15.toRadix.get
    have h0 := funext (get_eq_toRadix c0)
    have h1 := funext (get_eq_toRadix c1)
    have h2 := funext (get_eq_toRadix c2)
    have h3 := funext (get_eq_toRadix c3)
    have h4 := funext (get_eq_toRadix c4)
    have h5 := funext (get_eq_toRadix c5)
    have h6 := funext (get_eq_toRadix c6)
    have h7 := funext (get_eq_toRadix c7)
    have h8 := funext (get_eq_toRadix c8)
    have h9 := funext (get_eq_toRadix c9)
    have h10 := funext (get_eq_toRadix c10)
    have h11 := funext (get_eq_toRadix c11)
    have h12 := funext (get_eq_toRadix c12)
    have h13 := funext (get_eq_toRadix c13)
    have h14 := funext (get_eq_toRadix c14)
    have h15 := funext (get_eq_toRadix c15)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem blk_nibble_cases (r : Nat) (hr : r < 16) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
  omega

theorem ValRadix.upd_eq_toRadix : (r : ValRadix) → (idx : Nat) → (v : Val) →
    r.upd idx v = match r.toRadix.upd idx v with
      | none => none
      | some t' => some (ValRadix.ofRadix t')
  | .empty, _, _ => rfl
  | .leaf _, idx, _ => by cases idx <;> rfl
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, idx, v => by
    have hi : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    change ValRadix.updNode16 (idx % 16) (idx / 16) sz
      c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
      (fun q => c0.upd q v) (fun q => c1.upd q v) (fun q => c2.upd q v) (fun q => c3.upd q v)
      (fun q => c4.upd q v) (fun q => c5.upd q v) (fun q => c6.upd q v) (fun q => c7.upd q v)
      (fun q => c8.upd q v) (fun q => c9.upd q v) (fun q => c10.upd q v) (fun q => c11.upd q v)
      (fun q => c12.upd q v) (fun q => c13.upd q v) (fun q => c14.upd q v) (fun q => c15.upd q v) =
      match Pcb.updNode16 (idx % 16) (idx / 16) sz
        c0.toRadix c1.toRadix c2.toRadix c3.toRadix c4.toRadix c5.toRadix c6.toRadix c7.toRadix
        c8.toRadix c9.toRadix c10.toRadix c11.toRadix c12.toRadix c13.toRadix c14.toRadix c15.toRadix
        (fun q => c0.toRadix.upd q v) (fun q => c1.toRadix.upd q v) (fun q => c2.toRadix.upd q v) (fun q => c3.toRadix.upd q v)
        (fun q => c4.toRadix.upd q v) (fun q => c5.toRadix.upd q v) (fun q => c6.toRadix.upd q v) (fun q => c7.toRadix.upd q v)
        (fun q => c8.toRadix.upd q v) (fun q => c9.toRadix.upd q v) (fun q => c10.toRadix.upd q v) (fun q => c11.toRadix.upd q v)
        (fun q => c12.toRadix.upd q v) (fun q => c13.toRadix.upd q v) (fun q => c14.toRadix.upd q v) (fun q => c15.toRadix.upd q v) with
      | none => none
      | some t' => some (ValRadix.ofRadix t')
    rcases blk_nibble_cases (idx % 16) hi with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · rw [h]
      dsimp only [ValRadix.updNode16, Pcb.updNode16, getApply4, ValRadix.replaceSet4, Pcb.updSet4]
      first
        | rw [upd_eq_toRadix c0 (idx / 16) v]
        | rw [upd_eq_toRadix c1 (idx / 16) v]
        | rw [upd_eq_toRadix c2 (idx / 16) v]
        | rw [upd_eq_toRadix c3 (idx / 16) v]
        | rw [upd_eq_toRadix c4 (idx / 16) v]
        | rw [upd_eq_toRadix c5 (idx / 16) v]
        | rw [upd_eq_toRadix c6 (idx / 16) v]
        | rw [upd_eq_toRadix c7 (idx / 16) v]
        | rw [upd_eq_toRadix c8 (idx / 16) v]
        | rw [upd_eq_toRadix c9 (idx / 16) v]
        | rw [upd_eq_toRadix c10 (idx / 16) v]
        | rw [upd_eq_toRadix c11 (idx / 16) v]
        | rw [upd_eq_toRadix c12 (idx / 16) v]
        | rw [upd_eq_toRadix c13 (idx / 16) v]
        | rw [upd_eq_toRadix c14 (idx / 16) v]
        | rw [upd_eq_toRadix c15 (idx / 16) v]
      cases Radix.upd _ (idx / 16) v with
      | none => rfl
      | some c' => simp only [ValRadix.ofRadix, ValRadix.ofRadix_toRadix]

@[simp] theorem OptValRadix.toRadix_ofRadix (t : Radix OptVal) :
    (OptValRadix.ofRadix t).toRadix = t := by
  induction t with
  | empty => rfl
  | leaf _ => rfl
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 =>
    simp [OptValRadix.ofRadix, OptValRadix.toRadix,
          ih0, ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8, ih9, ih10, ih11, ih12, ih13, ih14, ih15]

@[simp] theorem OptValRadix.ofRadix_toRadix : (r : OptValRadix) → OptValRadix.ofRadix r.toRadix = r
  | .empty => rfl
  | .leaf _ => rfl
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 => by
    simp [OptValRadix.ofRadix, OptValRadix.toRadix,
          ofRadix_toRadix c0, ofRadix_toRadix c1, ofRadix_toRadix c2, ofRadix_toRadix c3,
          ofRadix_toRadix c4, ofRadix_toRadix c5, ofRadix_toRadix c6, ofRadix_toRadix c7,
          ofRadix_toRadix c8, ofRadix_toRadix c9, ofRadix_toRadix c10, ofRadix_toRadix c11,
          ofRadix_toRadix c12, ofRadix_toRadix c13, ofRadix_toRadix c14, ofRadix_toRadix c15]

theorem OptValRadix.get_eq_toRadix : (r : OptValRadix) → (idx : Nat) → r.get idx = r.toRadix.get idx
  | .empty, _ => rfl
  | .leaf _, idx => by cases idx <;> rfl
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, idx => by
    change getApply16 (Nat.mod idx 16) (Nat.div idx 16)
      c0.get c1.get c2.get c3.get c4.get c5.get c6.get c7.get
      c8.get c9.get c10.get c11.get c12.get c13.get c14.get c15.get =
      getApply16 (Nat.mod idx 16) (Nat.div idx 16)
        c0.toRadix.get c1.toRadix.get c2.toRadix.get c3.toRadix.get
        c4.toRadix.get c5.toRadix.get c6.toRadix.get c7.toRadix.get
        c8.toRadix.get c9.toRadix.get c10.toRadix.get c11.toRadix.get
        c12.toRadix.get c13.toRadix.get c14.toRadix.get c15.toRadix.get
    have h0 := funext (get_eq_toRadix c0)
    have h1 := funext (get_eq_toRadix c1)
    have h2 := funext (get_eq_toRadix c2)
    have h3 := funext (get_eq_toRadix c3)
    have h4 := funext (get_eq_toRadix c4)
    have h5 := funext (get_eq_toRadix c5)
    have h6 := funext (get_eq_toRadix c6)
    have h7 := funext (get_eq_toRadix c7)
    have h8 := funext (get_eq_toRadix c8)
    have h9 := funext (get_eq_toRadix c9)
    have h10 := funext (get_eq_toRadix c10)
    have h11 := funext (get_eq_toRadix c11)
    have h12 := funext (get_eq_toRadix c12)
    have h13 := funext (get_eq_toRadix c13)
    have h14 := funext (get_eq_toRadix c14)
    have h15 := funext (get_eq_toRadix c15)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem OptValRadix.upd_eq_toRadix : (r : OptValRadix) → (idx : Nat) → (v : OptVal) →
    r.upd idx v = match r.toRadix.upd idx v with
      | none => none
      | some t' => some (OptValRadix.ofRadix t')
  | .empty, _, _ => rfl
  | .leaf _, idx, _ => by cases idx <;> rfl
  | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15, idx, v => by
    have hi : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    change OptValRadix.updNode16 (idx % 16) (idx / 16) sz
      c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
      (fun q => c0.upd q v) (fun q => c1.upd q v) (fun q => c2.upd q v) (fun q => c3.upd q v)
      (fun q => c4.upd q v) (fun q => c5.upd q v) (fun q => c6.upd q v) (fun q => c7.upd q v)
      (fun q => c8.upd q v) (fun q => c9.upd q v) (fun q => c10.upd q v) (fun q => c11.upd q v)
      (fun q => c12.upd q v) (fun q => c13.upd q v) (fun q => c14.upd q v) (fun q => c15.upd q v) =
      match Pcb.updNode16 (idx % 16) (idx / 16) sz
        c0.toRadix c1.toRadix c2.toRadix c3.toRadix c4.toRadix c5.toRadix c6.toRadix c7.toRadix
        c8.toRadix c9.toRadix c10.toRadix c11.toRadix c12.toRadix c13.toRadix c14.toRadix c15.toRadix
        (fun q => c0.toRadix.upd q v) (fun q => c1.toRadix.upd q v) (fun q => c2.toRadix.upd q v) (fun q => c3.toRadix.upd q v)
        (fun q => c4.toRadix.upd q v) (fun q => c5.toRadix.upd q v) (fun q => c6.toRadix.upd q v) (fun q => c7.toRadix.upd q v)
        (fun q => c8.toRadix.upd q v) (fun q => c9.toRadix.upd q v) (fun q => c10.toRadix.upd q v) (fun q => c11.toRadix.upd q v)
        (fun q => c12.toRadix.upd q v) (fun q => c13.toRadix.upd q v) (fun q => c14.toRadix.upd q v) (fun q => c15.toRadix.upd q v) with
      | none => none
      | some t' => some (OptValRadix.ofRadix t')
    rcases blk_nibble_cases (idx % 16) hi with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · rw [h]
      dsimp only [OptValRadix.updNode16, Pcb.updNode16, getApply4, OptValRadix.replaceSet4, Pcb.updSet4]
      first
        | rw [upd_eq_toRadix c0 (idx / 16) v]
        | rw [upd_eq_toRadix c1 (idx / 16) v]
        | rw [upd_eq_toRadix c2 (idx / 16) v]
        | rw [upd_eq_toRadix c3 (idx / 16) v]
        | rw [upd_eq_toRadix c4 (idx / 16) v]
        | rw [upd_eq_toRadix c5 (idx / 16) v]
        | rw [upd_eq_toRadix c6 (idx / 16) v]
        | rw [upd_eq_toRadix c7 (idx / 16) v]
        | rw [upd_eq_toRadix c8 (idx / 16) v]
        | rw [upd_eq_toRadix c9 (idx / 16) v]
        | rw [upd_eq_toRadix c10 (idx / 16) v]
        | rw [upd_eq_toRadix c11 (idx / 16) v]
        | rw [upd_eq_toRadix c12 (idx / 16) v]
        | rw [upd_eq_toRadix c13 (idx / 16) v]
        | rw [upd_eq_toRadix c14 (idx / 16) v]
        | rw [upd_eq_toRadix c15 (idx / 16) v]
      cases Radix.upd _ (idx / 16) v with
      | none => rfl
      | some c' => simp only [OptValRadix.ofRadix, OptValRadix.ofRadix_toRadix]

/-! ### Token Primitives, `PrimKey`, `SurfTag`, and `CoreOp` -/

/-- Linear permission token operations. -/
inductive TokPrim : Type where
  | Split   : Nat → TokPrim
  | Join    : TokPrim
  | Take    : Nat → TokPrim
  | PutElem : Nat → TokPrim
  | Freeze  : TokPrim
  | Thaw    : TokPrim
  deriving DecidableEq, Repr

/-- Closed primitive key table entries. -/
inductive PrimKey : Type where
  | ArithChk     : Bin → Sg → W → PrimKey
  | ArithWrap    : Bin → Sg → W → PrimKey
  | ArithFolded  : Bin → Sg → W → PrimKey
  | Bitwise      : Bin → W → PrimKey
  | Cmp          : CmpRel → Sg → W → PrimKey
  | Widen        : Sg → W → W → PrimKey
  | Trunc        : W → W → PrimKey
  | Narrow       : Sg → W → Sg → W → PrimKey
  | BitNot       : W → PrimKey
  | BoolNot      : PrimKey
  | Select       : PrimKey
  | AggMake      : PrimKey
  | AggGet       : PrimKey
  | AggTake      : PrimKey
  | AggTag       : PrimKey
  | AggSetField  : PrimKey
  | ArrSplat     : PrimKey
  | IdxChk       : PrimKey
  | UpdChk       : PrimKey
  | IdxUnchecked : PrimKey
  | UpdUnchecked : PrimKey
  | SliceLen     : PrimKey
  | SubSlice     : PrimKey
  | PtrLoad      : PrimKey
  | PtrStore     : PrimKey
  | PtrAdd       : PrimKey
  | TokManip     : TokPrim → PrimKey
  | TokSliceOf   : PrimKey
  | FnVal        : PrimKey
  | ExtOp        : OpKey → PrimKey
  deriving DecidableEq, Repr

@[inline] def TokPrim.beq (a b : TokPrim) : Bool :=
  match a, b with
  | .Split k1, .Split k2 => Nat.beq k1 k2
  | .Join, .Join => true
  | .Take k1, .Take k2 => Nat.beq k1 k2
  | .PutElem k1, .PutElem k2 => Nat.beq k1 k2
  | .Freeze, .Freeze => true
  | .Thaw, .Thaw => true
  | _, _ => false

@[inline] def PrimKey.isSigned : PrimKey → Bool
  | .ArithChk _ .S _ => true
  | .ArithWrap _ .S _ => true
  | .ArithFolded _ .S _ => true
  | _ => false

def PrimKey.beq (a b : PrimKey) : Bool :=
  match a, b with
  | .ArithChk b1 s1 w1, .ArithChk b2 s2 w2 => Bin.beq b1 b2 && Sg.beq s1 s2 && W.beq w1 w2
  | .ArithWrap b1 s1 w1, .ArithWrap b2 s2 w2 => Bin.beq b1 b2 && Sg.beq s1 s2 && W.beq w1 w2
  | .ArithFolded b1 s1 w1, .ArithFolded b2 s2 w2 => Bin.beq b1 b2 && Sg.beq s1 s2 && W.beq w1 w2
  | .Bitwise b1 w1, .Bitwise b2 w2 => Bin.beq b1 b2 && W.beq w1 w2
  | .Cmp r1 s1 w1, .Cmp r2 s2 w2 => CmpRel.beq r1 r2 && Sg.beq s1 s2 && W.beq w1 w2
  | .Widen s1 wf1 wt1, .Widen s2 wf2 wt2 => Sg.beq s1 s2 && W.beq wf1 wf2 && W.beq wt1 wt2
  | .Trunc wf1 wt1, .Trunc wf2 wt2 => W.beq wf1 wf2 && W.beq wt1 wt2
  | .Narrow sf1 wf1 st1 wt1, .Narrow sf2 wf2 st2 wt2 =>
    Sg.beq sf1 sf2 && W.beq wf1 wf2 && Sg.beq st1 st2 && W.beq wt1 wt2
  | .BitNot w1, .BitNot w2 => W.beq w1 w2
  | .BoolNot, .BoolNot | .Select, .Select
  | .AggMake, .AggMake | .AggGet, .AggGet | .AggTake, .AggTake | .AggTag, .AggTag | .AggSetField, .AggSetField
  | .ArrSplat, .ArrSplat | .IdxChk, .IdxChk | .UpdChk, .UpdChk
  | .IdxUnchecked, .IdxUnchecked | .UpdUnchecked, .UpdUnchecked
  | .SliceLen, .SliceLen | .SubSlice, .SubSlice
  | .PtrLoad, .PtrLoad | .PtrStore, .PtrStore | .PtrAdd, .PtrAdd
  | .TokSliceOf, .TokSliceOf | .FnVal, .FnVal => true
  | .TokManip t1, .TokManip t2 => TokPrim.beq t1 t2
  | .ExtOp k1, .ExtOp k2 => OpKey.beq k1 k2
  | _, _ => false

/-- Parser-recorded surface form tag on every Core operation. -/
inductive SurfTag : Type where
  | OpArith            : Bin → Sg → SurfTag        -- surface `+`, `-`, `*`, `/`, `%`, `<<`, `>>`
  | FoldedArith        : Bin → Sg → SurfTag        -- constant-folded `/`, `%`, `<<`, `>>` (re-verified by `wf`)
  | MethodWrap         : Bin → Sg → SurfTag        -- `wrapping_add`, `wrapping_sub`, `wrapping_mul`, `wrapping_shl`, `wrapping_shr`
  | OpBitwise          : Bin → SurfTag             -- `&`, `|`, `^`
  | OpCmp              : CmpRel → Sg → SurfTag     -- `==`, `!=`, `<`, `<=`
  | CastAs             : Sg → W → SurfTag          -- lossless `as` widening
  | MethodTrunc        : W → SurfTag               -- `u8::truncate(x)`
  | MethodNarrow       : Sg → Sg → W → SurfTag     -- `u8::narrow(x)`
  | OpBitNot           : SurfTag                   -- `!x` on words
  | OpBoolNot          : SurfTag                   -- `!b` on `bool`
  | CondSelect         : SurfTag                   -- `Select`
  | AggMake            : SurfTag
  | AggGet             : SurfTag
  | AggTake            : SurfTag
  | AggTag             : SurfTag
  | AggSetField        : SurfTag
  | ArrSplat           : SurfTag
  | SubscriptIdx       : SurfTag                   -- `a[i]` (checked)
  | SubscriptUpd       : SurfTag                   -- `a[i] = v` (checked)
  | MethodGetUnchecked : SurfTag                   -- `get_unchecked`
  | MethodSetUnchecked : SurfTag                   -- `set_unchecked`
  | MethodLen          : SurfTag
  | RangeSubSlice      : SurfTag                   -- `a[lo..hi]`
  | PtrLoad            : SurfTag
  | PtrStore           : SurfTag
  | PtrOffset          : SurfTag
  | TokManip           : TokPrim → SurfTag
  | TokSliceOf         : SurfTag
  | FnVal              : SurfTag
  | ExtCall            : OpKey → SurfTag
  deriving DecidableEq, Repr

/-- Core operations. -/
inductive CoreOp : Type where
  | Wrap     : Bin → W → PrimKey → CoreOp
  | Chk      : Bin → Sg → W → CoreOp
  | Cmp      : CmpRel → Sg → W → CoreOp
  | Widen    : Sg → W → W → CoreOp
  | Trunc    : W → W → PrimKey → CoreOp
  | Narrow   : Sg → W → Sg → W → CoreOp
  | Not      : W → CoreOp
  | BNot     : CoreOp
  | Select   : CoreOp
  | Make     : TyIx → Nat → CoreOp
  | Get      : Nat → CoreOp
  | Take     : Nat → CoreOp
  | Tag      : CoreOp
  | SetField : Nat → CoreOp
  | ArrSplat : Nat → CoreOp
  | Index    : CoreOp
  | Update   : CoreOp
  | IndexU   : PrimKey → CoreOp
  | UpdateU  : PrimKey → CoreOp
  | Len      : CoreOp
  | SubSlice : CoreOp
  | Load     : TyIx → CoreOp
  | Store    : TyIx → CoreOp
  | PtrAdd   : TyIx → CoreOp
  | TokOp    : TokPrim → CoreOp
  | SliceOf  : TyIx → CoreOp
  | FnRef    : FunId → CoreOp
  | Ext      : OpKey → CoreOp
  deriving DecidableEq, Repr

/-- Core operation paired with the surface syntax form it elaborated from. -/
structure Tagged : Type where
  op  : CoreOp
  tag : SurfTag
  deriving DecidableEq, Repr

/-! ## Contracts, Clauses, Loop Heads & `Prog` -/

/-- Core operand inside specification `CoreExpr` (independent of `Oracle`/`Exts` parameters). -/
inductive CoreOpnd : Type where
  | Param : Nat → CoreOpnd
  | Res   : Nat → CoreOpnd
  | Lit   : Val → CoreOpnd

/-- Specification operators in `CoreExpr` (exact `Int` arithmetic + token freshness). -/
inductive SpecOp : Type where
  | IntAdd    : SpecOp
  | IntSub    : SpecOp
  | IntMul    : SpecOp
  | IntTDiv   : SpecOp
  | IntTMod   : SpecOp
  | IntEDiv   : SpecOp
  | IntEMod   : SpecOp
  | IntNeg    : SpecOp
  | Eq        : SpecOp
  | Ne        : SpecOp
  | Lt        : SpecOp
  | Le        : SpecOp
  | And       : SpecOp
  | Or        : SpecOp
  | Not       : SpecOp
  | Implies   : SpecOp
  | Iff       : SpecOp
  | WordOp    : CoreOp → SpecOp
  | FreshTok: SpecOp   -- trace-level disjoint freshness clause for token-returning externs
  deriving DecidableEq, Repr

/-
  Mutual inductive pair `CoreExpr` / `CoreExprs` avoiding `List CoreExpr` nesting (`numNested = 0`).
-/
mutual

inductive CoreExpr : Type where
  | Val    : CoreOpnd → CoreExpr
  | Op     : SpecOp → CoreExprs → CoreExpr
  | Call   : ExtRef → CoreExprs → CoreExpr
  | Old    : Nat → CoreExpr
  | Result : Nat → CoreExpr

inductive CoreExprs : Type where
  | nil  : CoreExprs
  | cons : CoreExpr → CoreExprs → CoreExprs

end

/-- Named or anonymous specification clause with source span. -/
structure Clause : Type where
  name : Option Name
  span : Span
  expr : CoreExpr

/-- Effect row summary attached to a Core contract (`div`, `trap`, plus user/std capability keys). -/
structure Row : Type where
  hasDiv  : Bool
  hasTrap : Bool
  caps    : List UInt64
  deriving DecidableEq, Repr

@[inline] def Row.has_trap (r : Row) : Bool := r.hasTrap
@[inline] def Row.has_div (r : Row) : Bool := r.hasDiv

/-- Function or extern contract. -/
structure Contract : Type where
  pre   : List Clause
  post  : List Clause
  exits : List Clause := []
  okIf  : List Clause := []
  rows  : Row

/-- Loop-head annotation (`cut`): written invariants, framed clauses, optional measure. -/
structure HeadSpec : Type where
  inv       : List Clause
  framed    : List Clause
  decreases : Option CoreExpr

/-- Core-specific function metadata attached as `Fun.spec`. -/
structure FunSpec : Type where
  contract : Contract
  heads    : Tree Nat HeadSpec
  types    : Radix TyShape
  linear   : Nat
  exts     : Tree OpKey ExtRef
  topoRank : Tree Nat Nat := .leaf
  sitesMap : Radix Nat := .empty

/-- Imported extern signature with arity, contract, token-return flag, and answer ref. -/
structure ExternSig : Type where
  arity        : Nat
  returnsToken : Bool := false
  contract     : Contract
  answer       : ExtRef

/-- Proof-carrying block program: function table and extern signature table. -/
structure Prog (D : Dialect) : Type where
  funs    : Tree FunId (Fun D)
  externs : Tree ExternId ExternSig

/-! ## World `Oracle`, `CoreTrace`, `Exts`, and `CoreD` Semantics -/

/-- One world interaction `(ext, args, answer)` recorded in `CoreTrace`. -/
structure TraceEvent : Type where
  ext    : ExternId
  args   : Vals
  answer : Vals

/-- Core's state is the chronological world trace only (no ambient heap in Core). -/
abbrev CoreTrace : Type := List TraceEvent

/-- World oracle trait (`Oracle`, renamed from `World`). -/
structure Oracle : Type where
  answer : CoreTrace → ExternId → List Val → List Val

/-- Table of userland `#[ext_op(def)]` ghost definitions over `Val` shapes. -/
structure Exts : Type where
  eval : OpKey → List Val → Option (List Val)

/-! ### Masked `Nat` Arithmetic & Core Operation Helpers -/

/- Whether a runtime `Val` (or `Tok` / `OptVal`) contains any `Val.Tok`. -/
mutual

def valHasTokBool : Val → Bool
  | .Unit | .Bool _ | .Word _ _ | .Ptr _ | .Fn _ => false
  | .Tok _ => true
  | .Agg _ fields => valRadixHasTokBool fields
  | .Arr elems => valRadixHasTokBool elems

def valRadixHasTokBool : ValRadix → Bool
  | .empty => false
  | .leaf v => valHasTokBool v
  | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
    valRadixHasTokBool c0 || valRadixHasTokBool c1 ||
    valRadixHasTokBool c2 || valRadixHasTokBool c3 ||
    valRadixHasTokBool c4 || valRadixHasTokBool c5 ||
    valRadixHasTokBool c6 || valRadixHasTokBool c7 ||
    valRadixHasTokBool c8 || valRadixHasTokBool c9 ||
    valRadixHasTokBool c10 || valRadixHasTokBool c11 ||
    valRadixHasTokBool c12 || valRadixHasTokBool c13 ||
    valRadixHasTokBool c14 || valRadixHasTokBool c15

end

def optValHasTokBool : OptVal → Bool
  | .carved | .none => false
  | .some v => valHasTokBool v

/-- Pure masked-`Nat` signed/unsigned division and remainder (truncating toward zero). -/
def evalSignedDivRem (isRem : Bool) (w : W) (a b : Nat) : Option Nat :=
  if Nat.beq b 0 then none
  else
    let m := w.modulus
    let h := w.half
    if Nat.beq a h && Nat.beq b (m - 1) then none
    else
      let negA := Nat.ble h a
      let negB := Nat.ble h b
      let absA := match negA with | true => m - a | false => a
      let absB := match negB with | true => m - b | false => b
      match isRem with
      | false =>
        let q := absA / absB
        if Nat.beq q 0 then some 0
        else match !(Bool.beq negA negB) with
             | true => some (m - q)
             | false => some q
      | true =>
        let r := absA % absB
        if Nat.beq r 0 then some 0
        else match negA with
             | true => some (m - r)
             | false => some r

/-- Arithmetic or logical right shift on a `w`-bit masked `Nat` (`k < w.bits`). -/
@[inline] def evalShr (isSigned : Bool) (w : W) (a k : Nat) : Nat :=
  match isSigned with
  | false => Nat.shiftRight a k
  | true =>
    match natBlt a w.half with
    | true => Nat.shiftRight a k
    | false =>
      match Nat.beq k 0 with
      | true => a
      | false => Nat.lor (Nat.shiftRight a k) (w.modulus - Nat.shiftLeft 1 (w.bits - k))

/-- Wrapping word binary operations in masked `Nat`. -/
def evalWrapBin (b : Bin) (w : W) (pk : PrimKey) (x y : Nat) : Option Nat :=
  let m := w.modulus
  let a := x % m
  let b' := y % m
  match b with
  | .Add => some ((a + b') % m)
  | .Sub => some ((a + m - b') % m)
  | .Mul => some ((a * b') % m)
  | .And => some (Nat.land a b')
  | .Or  => some (Nat.lor a b')
  | .Xor => some (Nat.xor a b')
  | .Shl =>
    let k := y % w.bits
    some ((Nat.shiftLeft a k) % m)
  | .Shr =>
    let k := y % w.bits
    some (evalShr pk.isSigned w a k)
  | .Div =>
    match pk.isSigned with
    | false => if Nat.beq b' 0 then none else some (a / b')
    | true => evalSignedDivRem false w a b'
  | .Rem =>
    match pk.isSigned with
    | false => if Nat.beq b' 0 then none else some (a % b')
    | true => evalSignedDivRem true w a b'

/-- Checked word binary operations in masked `Nat`, returning either `Next` or `Trap`. -/
def evalChkBin (b : Bin) (sg : Sg) (w : W) (x y : Nat) : Step Val CoreTrace → CoreTrace → Step Val CoreTrace :=
  fun _ s =>
    let m := w.modulus
    let h := w.half
    let a := x % m
    let b' := y % m
    match b with
    | .Add =>
      match sg with
      | .U =>
        if natBlt (a + b') m then .Next [.Word w (a + b')] s else .Trap .Overflow
      | .S =>
        let sx := (a + h) % m
        let sy := (b' + h) % m
        if Nat.ble h (sx + sy) && natBlt (sx + sy) (h + m) then
          .Next [.Word w ((a + b') % m)] s
        else .Trap .Overflow
    | .Sub =>
      match sg with
      | .U =>
        if Nat.ble b' a then .Next [.Word w (a - b')] s else .Trap .Overflow
      | .S =>
        let sx := (a + h) % m
        let sy := (b' + h) % m
        if Nat.ble sy (sx + h) && natBlt (sx + h) (sy + m) then
          .Next [.Word w ((a + m - b') % m)] s
        else .Trap .Overflow
    | .Mul =>
      match sg with
      | .U =>
        if natBlt (a * b') m then .Next [.Word w (a * b')] s else .Trap .Overflow
      | .S =>
        let negA := Nat.ble h a
        let negB := Nat.ble h b'
        let absA := match negA with | true => m - a | false => a
        let absB := match negB with | true => m - b' | false => b'
        let prod := absA * absB
        if Nat.beq prod 0 then .Next [.Word w 0] s
        else match !(Bool.beq negA negB) with
             | true =>
               if Nat.ble prod h then .Next [.Word w (m - prod)] s else .Trap .Overflow
             | false =>
               if natBlt prod h then .Next [.Word w prod] s else .Trap .Overflow
    | .Div =>
      if Nat.beq b' 0 then .Trap .DivZero
      else match sg with
           | .U => .Next [.Word w (a / b')] s
           | .S =>
             match evalSignedDivRem false w a b' with
             | some q => .Next [.Word w q] s
             | none => .Trap .Overflow
    | .Rem =>
      if Nat.beq b' 0 then .Trap .DivZero
      else match sg with
           | .U => .Next [.Word w (a % b')] s
           | .S =>
             match evalSignedDivRem true w a b' with
             | some r => .Next [.Word w r] s
             | none => .Trap .Overflow
    | .And => .Next [.Word w (Nat.land a b')] s
    | .Or  => .Next [.Word w (Nat.lor a b')] s
    | .Xor => .Next [.Word w (Nat.xor a b')] s
    | .Shl =>
      if natBlt y w.bits then .Next [.Word w ((Nat.shiftLeft a y) % m)] s else .Trap .Overflow
    | .Shr =>
      if natBlt y w.bits then
        .Next [.Word w (evalShr (match sg with | .S => true | .U => false) w a y)] s
      else .Trap .Overflow

/-- Word comparison in masked `Nat`. -/
def evalCmp (rel : CmpRel) (sg : Sg) (w : W) (x y : Nat) : Bool :=
  let m := w.modulus
  let h := w.half
  let a := match sg with | .U => x % m | .S => ((x % m) + h) % m
  let b := match sg with | .U => y % m | .S => ((y % m) + h) % m
  match rel with
  | .Eq => Nat.beq a b
  | .Ne => !(Nat.beq a b)
  | .Lt => natBlt a b
  | .Le => Nat.ble a b

/-- Lossless zero/sign extension (`Widen`). -/
def evalWiden (sg : Sg) (wFrom wTo : W) (x : Nat) : Option Nat :=
  if Nat.ble wFrom.bits wTo.bits then
    let a := x % wFrom.modulus
    match sg with
    | .U => some a
    | .S =>
      if natBlt a wFrom.half then some a
      else some (a + (wTo.modulus - wFrom.modulus))
  else none

/-- Checked narrowing (`Narrow`), returning `some res` if value fits, else `none` (traps `.Narrow`). -/
def evalNarrow (sgFrom : Sg) (wFrom : W) (sgTo : Sg) (wTo : W) (x : Nat) : Option Nat :=
  let a := x % wFrom.modulus
  match sgFrom, sgTo with
  | .U, .U => if natBlt a wTo.modulus then some a else none
  | .U, .S => if natBlt a wTo.half then some a else none
  | .S, .U => if natBlt a wFrom.half && natBlt a wTo.modulus then some a else none
  | .S, .S =>
    if natBlt a wFrom.half then
      if natBlt a wTo.half then some a else none
    else
      let mag := wFrom.modulus - a
      if Nat.ble mag wTo.half then some (wTo.modulus - mag) else none

/-- Extract contiguous sub-slice `[lo .. lo + count)` from a `ValRadix` into a fresh `ValRadix`. -/
def sliceValRadixAux (src : ValRadix) (lo : Nat) (d : Nat) : Nat → Radix Val → Option (Radix Val)
  | 0, acc => some acc
  | k + 1, acc =>
    match src.get (lo + k) with
    | none => none
    | some v => sliceValRadixAux src lo d k (acc.putDepth d k v)

def sliceValRadix (src : ValRadix) (lo count : Nat) : Option ValRadix :=
  match sliceValRadixAux src lo (Radix.depthFor count) count .empty with
  | none => none
  | some r => some (ValRadix.ofRadix r)

/-- Split `OptValRadix` of length `total` at index `k ≤ total` into `[0..k)` and `[k..total)`. -/
def splitOptValRadixAux (src : OptValRadix) (off d : Nat) : Nat → Radix OptVal → Option (Radix OptVal)
  | 0, acc => some acc
  | i + 1, acc =>
    match src.get (off + i) with
    | none => none
    | some cv => splitOptValRadixAux src off d i (acc.putDepth d i cv)

def splitOptValRadix (src : OptValRadix) (k : Nat) : Option (OptValRadix × OptValRadix) :=
  let total := src.size
  if Nat.ble k total then
    let rLen := total - k
    match splitOptValRadixAux src 0 (Radix.depthFor k) k .empty,
          splitOptValRadixAux src k (Radix.depthFor rLen) rLen .empty with
    | some lRad, some rRad => some (OptValRadix.ofRadix lRad, OptValRadix.ofRadix rRad)
    | _, _ => none
  else none

/-- Concatenate two `OptValRadix` maps of sizes `n1`, `n2` into one of size `n1 + n2`. -/
def copyOptValRadixAux (src : OptValRadix) (dstOff d : Nat) : Nat → Radix OptVal → Option (Radix OptVal)
  | 0, acc => some acc
  | i + 1, acc =>
    match src.get i with
    | none => none
    | some cv => copyOptValRadixAux src dstOff d i (acc.putDepth d (dstOff + i) cv)

def joinOptValRadix (a b : OptValRadix) : Option OptValRadix :=
  let n1 := a.size
  let n2 := b.size
  let d := Radix.depthFor (n1 + n2)
  match copyOptValRadixAux a 0 d n1 .empty with
  | none => none
  | some acc1 =>
    match copyOptValRadixAux b n1 d n2 acc1 with
    | none => none
    | some acc2 => some (OptValRadix.ofRadix acc2)

/-- Read all cells of a `Tok.Cells` token as a frozen `ValRadix` slice when all cells are initialized
    with token-free values. -/
def freezeCellsToSliceAux (cells : OptValRadix) (d : Nat) : Nat → Radix Val → Option (Radix Val)
  | 0, acc => some acc
  | i + 1, acc =>
    match cells.get i with
    | some (.some v) =>
      if valHasTokBool v then none
      else freezeCellsToSliceAux cells d i (acc.putDepth d i v)
    | _ => none

/-- Semantics of a single `Tagged` Core operation under extension table `X`. -/
def coreStepOp (X : Exts) (tagged : Tagged) (args : List Val) (s : CoreTrace) : Step Val CoreTrace :=
  match tagged.op with
  | .Wrap b w pk =>
    match args with
    | [.Word w1 x, .Word w2 y] =>
      let okWidth :=
        match b with
        | .Shl | .Shr => W.beq w1 w
        | _ => W.beq w1 w && W.beq w2 w
      if okWidth then
        match evalWrapBin b w pk x y with
        | some res => .Next [.Word w res] s
        | none => .Stuck
      else .Stuck
    | _ => .Stuck
  | .Chk b sg w =>
    match args with
    | [.Word w1 x, .Word w2 y] =>
      let okWidth :=
        match b with
        | .Shl | .Shr => W.beq w1 w
        | _ => W.beq w1 w && W.beq w2 w
      if okWidth then evalChkBin b sg w x y .Stuck s else .Stuck
    | _ => .Stuck
  | .Cmp rel sg w =>
    match args with
    | [.Word w1 x, .Word w2 y] =>
      if W.beq w1 w && W.beq w2 w then .Next [.Bool (evalCmp rel sg w x y)] s else .Stuck
    | _ => .Stuck
  | .Widen sg wFrom wTo =>
    match args with
    | [.Word w1 x] =>
      if W.beq w1 wFrom then
        match evalWiden sg wFrom wTo x with
        | some res => .Next [.Word wTo res] s
        | none => .Stuck
      else .Stuck
    | _ => .Stuck
  | .Trunc wFrom wTo _ =>
    match args with
    | [.Word w1 x] =>
      if W.beq w1 wFrom && Nat.ble wTo.bits wFrom.bits then
        .Next [.Word wTo ((x % wFrom.modulus) % wTo.modulus)] s
      else .Stuck
    | _ => .Stuck
  | .Narrow sgFrom wFrom sgTo wTo =>
    match args with
    | [.Word w1 x] =>
      if W.beq w1 wFrom then
        match evalNarrow sgFrom wFrom sgTo wTo x with
        | some res => .Next [.Word wTo res] s
        | none => .Trap .Narrow
      else .Stuck
    | _ => .Stuck
  | .Not w =>
    match args with
    | [.Word w1 x] =>
      if W.beq w1 w then .Next [.Word w (w.maxVal - (x % w.modulus))] s else .Stuck
    | _ => .Stuck
  | .BNot =>
    match args with
    | [.Bool b] => .Next [.Bool (!b)] s
    | _ => .Stuck
  | .Select =>
    match args with
    | [.Bool c, v1, v2] => .Next [match c with | true => v1 | false => v2] s
    | _ => .Stuck
  | .Make _ tag =>
    .Next [.Agg tag (ValRadix.ofRadix (Radix.ofList args))] s
  | .Get idx =>
    match args with
    | [.Agg _ fields] =>
      match fields.get idx with
      | some v =>
        if valHasTokBool v then .Stuck else .Next [v] s
      | none => .Stuck
    | _ => .Stuck
  | .Take idx =>
    match args with
    | [.Agg tag fields] =>
      match fields.get idx, fields.upd idx .Unit with
      | some v, some fields' => .Next [v, .Agg tag fields'] s
      | _, _ => .Stuck
    | _ => .Stuck
  | .Tag =>
    match args with
    | [.Agg tag _] => .Next [.Word .W64 (tag % W.W64.modulus)] s
    | _ => .Stuck
  | .SetField idx =>
    match args with
    | [.Agg tag fields, v] =>
      match fields.get idx, fields.upd idx v with
      | some oldV, some fields' =>
        if valHasTokBool oldV then .Stuck else .Next [.Agg tag fields'] s
      | _, _ => .Stuck
    | _ => .Stuck
  | .ArrSplat n =>
    match args with
    | [v] =>
      if valHasTokBool v then .Stuck
      else .Next [.Arr (ValRadix.ofRadix (Radix.splat n v))] s
    | _ => .Stuck
  | .Index =>
    match args with
    | [.Arr elems, .Word .W64 idx] =>
      if natBlt idx elems.size then
        match elems.get idx with
        | some v => if valHasTokBool v then .Stuck else .Next [v] s
        | none => .Stuck
      else .Trap .Bounds
    | _ => .Stuck
  | .IndexU _ =>
    match args with
    | [.Arr elems, .Word .W64 idx] =>
      if natBlt idx elems.size then
        match elems.get idx with
        | some v => if valHasTokBool v then .Stuck else .Next [v] s
        | none => .Stuck
      else .Stuck
    | _ => .Stuck
  | .Update =>
    match args with
    | [.Arr elems, .Word .W64 idx, v] =>
      if valHasTokBool v then .Stuck
      else if natBlt idx elems.size then
        match elems.upd idx v with
        | some elems' => .Next [.Arr elems'] s
        | none => .Stuck
      else .Trap .Bounds
    | _ => .Stuck
  | .UpdateU _ =>
    match args with
    | [.Arr elems, .Word .W64 idx, v] =>
      if valHasTokBool v then .Stuck
      else if natBlt idx elems.size then
        match elems.upd idx v with
        | some elems' => .Next [.Arr elems'] s
        | none => .Stuck
      else .Stuck
    | _ => .Stuck
  | .Len =>
    match args with
    | [.Arr elems] => .Next [.Word .W64 (elems.size % W.W64.modulus)] s
    | _ => .Stuck
  | .SubSlice =>
    match args with
    | [.Arr elems, .Word .W64 lo, .Word .W64 hi] =>
      if Nat.ble lo hi && Nat.ble hi elems.size then
        match sliceValRadix elems lo (hi - lo) with
        | some sub => .Next [.Arr sub] s
        | none => .Stuck
      else .Trap .Bounds
    | _ => .Stuck
  | .Load reqTy =>
    match args with
    | [.Ptr p, .Tok (.Cells base elemTy cells)] =>
      if Nat.beq reqTy elemTy && Nat.ble base p && natBlt (p - base) cells.size then
        match cells.get (p - base) with
        | some (.some v) =>
          if valHasTokBool v then .Stuck
          else .Next [v, .Tok (.Cells base elemTy cells)] s
        | _ => .Stuck
      else .Stuck
    | _ => .Stuck
  | .Store reqTy =>
    match args with
    | [.Ptr p, v, .Tok (.Cells base elemTy cells)] =>
      if Nat.beq reqTy elemTy && Nat.ble base p && natBlt (p - base) cells.size then
        match cells.get (p - base) with
        | some .none =>
          match cells.upd (p - base) (.some v) with
          | some cells' => .Next [.Tok (.Cells base elemTy cells')] s
          | none => .Stuck
        | some (.some oldV) =>
          if valHasTokBool oldV then .Stuck
          else match cells.upd (p - base) (.some v) with
               | some cells' => .Next [.Tok (.Cells base elemTy cells')] s
               | none => .Stuck
        | _ => .Stuck
      else .Stuck
    | _ => .Stuck
  | .PtrAdd _ =>
    match args with
    | [.Ptr p, .Word .W64 off] => .Next [.Ptr ((p + off) % W.W64.modulus)] s
    | _ => .Stuck
  | .TokOp tp =>
    match tp, args with
    | .Split k, [.Tok (.Pair t1 t2)] =>
      if Nat.beq k 0 then .Next [.Tok t1, .Tok t2] s else .Stuck
    | .Split k, [.Tok (.Cells base elemTy cells)] =>
      match splitOptValRadix cells k with
      | some (lCells, rCells) =>
        .Next [.Tok (.Cells base elemTy lCells), .Tok (.Cells (base + k) elemTy rCells)] s
      | none => .Stuck
    | .Join, [.Tok t1, .Tok t2] =>
      .Next [.Tok (.Pair t1 t2)] s
    | .Take i, [.Tok (.Cells base elemTy cells)] =>
      if natBlt i cells.size then
        match cells.get i with
        | some .none =>
          match cells.upd i .carved with
          | some cells' =>
            .Next [.Tok (.Cells (base + i) elemTy (.leaf .none)),
                   .Tok (.Cells base elemTy cells')] s
          | none => .Stuck
        | some (.some v) =>
          match cells.upd i .carved with
          | some cells' =>
            .Next [.Tok (.Cells (base + i) elemTy (.leaf (.some v))),
                   .Tok (.Cells base elemTy cells')] s
          | none => .Stuck
        | _ => .Stuck
      else .Stuck
    | .PutElem i, [.Tok (.Cells base elemTy cells), .Tok (.Cells eBase eTy (.leaf cv))] =>
      match cv with
      | .carved => .Stuck
      | _ =>
        if Nat.beq eBase (base + i) && Nat.beq eTy elemTy && natBlt i cells.size then
          match cells.get i with
          | some .carved =>
            match cells.upd i cv with
            | some cells' => .Next [.Tok (.Cells base elemTy cells')] s
            | none => .Stuck
          | _ => .Stuck
        else .Stuck
    | .Freeze, [.Tok t] => .Next [.Tok t] s
    | .Thaw, [.Tok t] => .Next [.Tok t] s
    | _, _ => .Stuck
  | .SliceOf reqTy =>
    match args with
    | [.Ptr p, .Tok (.Cells base elemTy cells)] =>
      if Nat.beq reqTy elemTy && Nat.beq p base then
        match freezeCellsToSliceAux cells (Radix.depthFor cells.size) cells.size .empty with
        | some rad => .Next [.Arr (ValRadix.ofRadix rad), .Tok (.Cells base elemTy cells)] s
        | none => .Stuck
      else .Stuck
    | _ => .Stuck
  | .FnRef fid =>
    match args with
    | [] => .Next [.Fn fid] s
    | _ => .Stuck
  | .Ext opKey =>
    if args.any valHasTokBool then .Stuck
    else
      match X.eval opKey args with
      | some outs =>
        if outs.any valHasTokBool then .Stuck else .Next outs s
      | none => .Stuck

/-- The Core dialect parameterized by world `Oracle` `Wo` and extension table `X`.
     -/
@[reducible] def CoreD (Wo : Oracle) (X : Exts) : Dialect where
  Val := Val
  St  := CoreTrace
  Op  := Tagged
  Ty  := TyIx
  Spec := FunSpec
  op := coreStepOp X
  test := fun v =>
    match v with
    | .Bool b => some b
    | _ => none
  key := fun v =>
    match v with
    | .Word _ n => some n
    | .Agg tag _ => some tag
    | _ => none
  fnTarget := fun v =>
    match v with
    | .Fn fid => some fid
    | _ => none
  extCall := fun eid args trace =>
    let ans := Wo.answer trace eid args
    let ev : TraceEvent := { ext := eid, args := Vals.ofList args, answer := Vals.ofList ans }
    .Next ans (trace ++ [ev])

end
end Pcb
